//! Register allocation and EE code generation for straight-line functions.
use crate::containers::ArrayVec;
use crate::ee::{Gpr, Immediate, Opcode, OpcodeTable, Operand, Register, gprr};
use crate::intern::{SymId, SymbolTable};
use crate::ir::{Function, Ir, IrReg};
use crate::objectfile::*;
use crate::regalloc::*;
use crate::type_system::{FUNCTION_ALIGNMENT, OBJECT_METHOD_COUNT};
use std::collections::BTreeMap;

impl Ir {
    fn reg_info(&self) -> RaInstruction {
        use IrReg::VReg;
        let mut src = ArrayVec::new();
        let mut kind = RaInstructionKind::Normal;
        let dst = match self {
            Ir::Copy(dst, from) => {
                kind = RaInstructionKind::Copy;
                src.push(from.clone());
                Some(dst.clone())
            }
            Ir::Integer(dst, _)
            | Ir::Symbol(dst, _)
            | Ir::LoadGlobal(dst, _)
            | Ir::FunctionHi(dst, _) => Some(VReg(*dst)),
            Ir::StoreGlobal(_, value) => {
                src.push(VReg(*value));
                None
            }
            Ir::FunctionLo(dst, hi) => {
                src.push(VReg(*hi));
                Some(VReg(*dst))
            }
        };
        RaInstruction { src, dst, kind }
    }
}

impl RaInstructionOut {
    fn src(&self, i: usize) -> Operand {
        Operand::Register(self.src[i].clone().expect("missing source register"))
    }

    fn dst(&self) -> Operand {
        Operand::Register(self.dst.clone().expect("missing destination register"))
    }
}

fn reg(r: Gpr) -> Operand {
    Operand::Register(gprr(r))
}

struct SegmentBuilder<'a> {
    segment: &'a mut Segment,
    st: &'a SymbolTable,
    function_links: Vec<(u32, usize)>,
    types: BTreeMap<&'static str, usize>,
    symbols: BTreeMap<SymId, usize>,
}

impl<'a> SegmentBuilder<'a> {
    fn new(seg: &'a mut Segment, st: &'a SymbolTable) -> Self {
        Self {
            segment: seg,
            st,
            function_links: Vec::new(),
            types: BTreeMap::new(),
            symbols: BTreeMap::new(),
        }
    }

    fn offset(&self) -> u32 {
        self.segment.data.len() as u32
    }

    fn type_tag(&mut self, name: &'static str, methods: u8) {
        let offset = self.offset();
        let groups = &mut self.segment.types;
        let index = self.types.entry(name).or_insert_with(|| {
            groups.push(TypeLinks {
                name: name.into(),
                offsets: Vec::new(),
                num_methods: methods,
            });
            groups.len() - 1
        });
        let group = &mut groups[*index];
        assert_eq!(group.num_methods, methods);
        group.offsets.push(offset);
        self.segment.data.extend_from_slice(&0u32.to_le_bytes());
    }

    fn symbol_link(&mut self, id: SymId, offset_from_st: bool) -> Result<(), String> {
        let offset = self.offset();
        let name = self.st.lookup(id);
        if name.is_empty() || !name.is_ascii() || name.contains('\0') {
            return Err(format!("invalid link symbol: {name}"));
        }
        let groups = &mut self.segment.symbols;
        let index = self.symbols.entry(id).or_insert_with(|| {
            groups.push(SymbolLinks {
                name: name.into(),
                links: Vec::new(),
            });
            groups.len() - 1
        });
        groups[*index].links.push(SymbolLink {
            offset,
            offset_from_st,
        });
        Ok(())
    }

    fn finish(self, function_offsets: &[u32]) {
        for (src_offset, id) in self.function_links {
            self.segment.split_pointers.push(SplitPointerLink {
                src_offset,
                dst_offset: function_offsets[id],
                dst_seg: MAIN_SEGMENT as u8,
                lo_hi_word_offset: 1,
            });
        }
        if !self.segment.data.is_empty() {
            self.segment.data.extend_from_slice(&[0; 8]);
        }
    }
}

pub struct Codegen {
    alloc: RegisterAllocator,
    ops: OpcodeTable,
}

impl Codegen {
    pub fn new() -> Self {
        Self {
            alloc: RegisterAllocator::new(&default_regmap()),
            ops: OpcodeTable::new(),
        }
    }

    fn emit(&self, seg: &mut SegmentBuilder, op: Opcode, args: &[Operand]) -> Result<(), String> {
        let word = self.ops.encode(op, args)?;
        seg.segment.data.extend_from_slice(&word.to_le_bytes());
        Ok(())
    }

    fn start_function(&self, seg: &mut SegmentBuilder) -> u32 {
        let data = &mut seg.segment.data;
        data.resize(data.len().next_multiple_of(FUNCTION_ALIGNMENT), 0);
        seg.type_tag("function", OBJECT_METHOD_COUNT);
        seg.offset()
    }

    fn copy(&self, seg: &mut SegmentBuilder, inst: &RaInstructionOut) -> Result<(), String> {
        match (&inst.dst, &inst.src[0]) {
            (Some(Register::Gpr(_)), Some(Register::Gpr(_))) => {
                self.emit(seg, Opcode::Or, &[inst.dst(), inst.src(0), reg(Gpr::R0)])
            }
            _ => Err("unsupported register kinds for copy".into()),
        }
    }

    /// Return the byte offset of the function's first instruction in its segment.
    fn function(&self, seg: &mut SegmentBuilder, function: &Function) -> Result<u32, String> {
        use Operand::Immediate as Imm;
        let instructions: Vec<_> = function.code.iter().map(Ir::reg_info).collect();
        // TODO: find basic blocks
        let block = BasicBlock {
            instructions: 0..instructions.len(),
            successors: ArrayVec::new(),
        };
        let input = RegisterAllocationInput {
            instructions: &instructions,
            vregs: &function.regs,
            blocks: &[block],
        };
        let allocated = allocate_registers(&input, &self.alloc)?;
        // TODO: save and restore callee-saved registers in the stack frame.
        assert_eq!(allocated.saved, 0);

        let entry = self.start_function(seg);
        assert_eq!(function.code.len(), allocated.instructions.len());
        for (ir, inst) in function.code.iter().zip(&allocated.instructions) {
            if inst.eliminated {
                continue;
            }
            match ir {
                Ir::Copy(..) => self.copy(seg, inst)?,
                Ir::Integer(_, n) => {
                    self.emit(
                        seg,
                        Opcode::Daddiu,
                        &[inst.dst(), reg(Gpr::R0), Imm(Immediate::I16(*n))],
                    )?;
                }
                Ir::Symbol(_, name) => {
                    seg.symbol_link(*name, true)?;
                    self.emit(
                        seg,
                        Opcode::Daddiu,
                        &[inst.dst(), reg(Gpr::S7), Imm(Immediate::I16(0))],
                    )?;
                }
                Ir::LoadGlobal(_, name) => {
                    seg.symbol_link(*name, true)?;
                    self.emit(
                        seg,
                        Opcode::Lw,
                        &[inst.dst(), Imm(Immediate::AddrOffsetI16(0)), reg(Gpr::S7)],
                    )?;
                }
                Ir::StoreGlobal(name, _) => {
                    seg.symbol_link(*name, true)?;
                    self.emit(
                        seg,
                        Opcode::Sw,
                        &[inst.src(0), Imm(Immediate::AddrOffsetI16(0)), reg(Gpr::S7)],
                    )?;
                }
                Ir::FunctionHi(_, id) => {
                    seg.function_links.push((seg.offset(), *id));
                    self.emit(seg, Opcode::Lui, &[inst.dst(), Imm(Immediate::I16(0))])?;
                }
                Ir::FunctionLo(..) => {
                    self.emit(
                        seg,
                        Opcode::Ori,
                        &[inst.dst(), inst.src(0), Imm(Immediate::U16(0))],
                    )?;
                }
            }
        }
        self.emit(seg, Opcode::Jr, &[reg(Gpr::RA)])?;
        self.emit(seg, Opcode::Daddu, &[reg(Gpr::SP), reg(Gpr::SP), reg(Gpr::R0)])?;
        Ok(entry)
    }

    pub fn generate(
        &self,
        name: &str,
        st: &SymbolTable,
        top_level: &Function,
        functions: &[Function],
    ) -> Result<Vec<u8>, String> {
        if name.len() >= 64 {
            return Err("object name too long".into());
        }
        let mut object = ObjectFile::new(name);
        let mut offsets = vec![0; functions.len()];
        let mut main = SegmentBuilder::new(&mut object.segments[MAIN_SEGMENT], st);
        for (i, function) in functions.iter().enumerate().rev() {
            offsets[i] = self.function(&mut main, function)?;
        }
        main.finish(&offsets);
        let mut top = SegmentBuilder::new(&mut object.segments[TOP_LEVEL_SEGMENT], st);
        self.function(&mut top, top_level)?;
        top.finish(&offsets);
        Ok(object.write())
    }
}
