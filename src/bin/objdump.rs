use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::{env, fs, process::ExitCode};

use goalc::Gpr;
use goalc::Opcode;
use goalc::OpcodeTable;
use goalc::{Immediate, Instruction, Operand, Register, Segment};

/// A Label points to a 4-byte word in a specific segment.
/// Non-word-aligned addresses are written like (L123 + 2)
type Label = (u8, u32); // segment index, word offset

/// Link data associated with a word. For valid object files,
/// each word is involved in at most one link. This includes
/// things like branch targets which aren't patched by the
/// linker, but are logically references to labels.
enum WordLink {
    None,
    /// Word is replaced by a pointer to a type
    Type(usize),
    /// Word is replaced with a pointer to (segment, byte offset)
    Pointer((u8, u32)),
    /// The low 16-bits of this word are replaced with the low 16 bits of the address
    /// of the (segment index, byte offset), used to fill instruction immediates.
    Lo16Pointer((u8, u32)),
    /// The low 16-bits of this word are replaced with the high 16 bits of the address
    /// of the (segment index, byte offset), used to fill instruction immediates.
    Hi16Pointer((u8, u32)),
    /// The low 16-bits of this word are replaced with the offset between the symbol
    /// table pointer and the symbol, used to fill instruction immediates.
    SymOffset(usize),
    /// Word is replaced by a pointer to symbol
    Symbol(usize),
    /// Low 16-bits of the word are the offset between the function
    /// body and the byte-offset into the current segment. Used to fill instruction
    /// immediates.
    Fp(u32),
    /// Branch to the given word index in the segment.
    Bt(u32),
}

enum FunctionId {
    Global { symbol_idx: usize },
    Method { type_symbol_idx: usize, slot: u16 },
}

/// A word appearing in the object file data, with all the metadata needed
/// for printing it with linker/symbolic information.
struct LinkedWord {
    value: u32,
    link: WordLink,
    label_id: Option<u32>,
    in_function: Option<u32>, // word index of fp register in function.
    function_start: Option<FunctionId>, // symbol index of function name.
}

fn get_top_level_instrs(
    top_level_words: &Vec<LinkedWord>,
    op_table: &OpcodeTable,
) -> Vec<(usize, Instruction)> {
    top_level_words
        .iter()
        .enumerate()
        .filter(|x| x.1.in_function.is_some())
        .map(|(idx, x)| (idx, op_table.decode(x.value).unwrap()))
        .collect()
}

fn lui_ori_label_sw(
    (lui, ori, sw): (&Instruction, &Instruction, &Instruction),
    (hi_word, lo_word, store_word): (&LinkedWord, &LinkedWord, &LinkedWord),
) -> Option<(Label, usize)> {
    // check opcodes
    let (Opcode::Lui, Opcode::Ori, Opcode::Sw) = (lui.opcode, ori.opcode, sw.opcode) else {
        return None;
    };

    use Operand::Register as R;
    use Register::Gpr as G;

    let (
        [R(G(lui_reg)), _],
        [R(G(ori_dest)), R(G(ori_src)), _],
        [R(G(store_src)), _, R(G(Gpr::S7))],
    ) = (lui.operands.as_slice(), ori.operands.as_slice(), sw.operands.as_slice())
    else {
        return None;
    };

    if (lui_reg != ori_src) || (ori_dest != store_src) {
        return None;
    }

    match (&hi_word.link, &lo_word.link, &store_word.link) {
        (WordLink::Hi16Pointer(hi), WordLink::Lo16Pointer(lo), WordLink::SymOffset(symbol))
            if hi == lo && hi.1 % 4 == 0 =>
        {
            Some(((hi.0, hi.1 / 4), *symbol))
        }
        _ => None,
    }
}

fn detect_method_set(
    instrs: [&Instruction; 6],
    words: [&LinkedWord; 6],
    top: &Segment,
) -> Option<(Label, usize, u16)> {
    use Operand::{Immediate as Imm, Register as Reg};
    use Register::Gpr as G;

    let [
        (Opcode::Lw, [Reg(G(Gpr::T9)), _, Reg(G(Gpr::S7))]),
        (Opcode::Lw, [Reg(G(Gpr::A0)), _, Reg(G(Gpr::S7))]),
        (Opcode::Addiu, [Reg(G(Gpr::A1)), Reg(G(Gpr::R0)), Imm(Immediate::I16(slot))]),
        (Opcode::Lui, [Reg(G(lui_dst)), _]),
        (Opcode::Ori, [Reg(G(Gpr::A2)), Reg(G(ori_src)), _]),
        (Opcode::Jalr, [Reg(G(Gpr::RA)), Reg(G(Gpr::T9))]),
    ] = instrs.map(|i| (i.opcode, i.operands.as_slice()))
    else {
        return None;
    };

    if lui_dst != ori_src {
        return None;
    }

    let [
        WordLink::SymOffset(func_sym),
        WordLink::SymOffset(type_sym),
        WordLink::None,
        WordLink::Hi16Pointer(hi),
        WordLink::Lo16Pointer(lo),
        WordLink::None,
    ] = words.map(|w| &w.link)
    else {
        return None;
    };

    if top.symbols.get(*func_sym)?.name != "method-set!" || hi != lo {
        return None;
    }

    let (segment, byte_offset) = *hi;
    if byte_offset % 4 != 0 {
        return None;
    }

    let method_slot = u16::try_from(*slot).unwrap();
    Some(((segment, byte_offset / 4), *type_sym, method_slot))
}

fn set_global_functions(
    top_level_instructions: &Vec<(usize, Instruction)>,
    words: &mut Vec<Vec<LinkedWord>>,
    top_segment: &Segment,
) {
    for [(i, a), (j, b), (k, c)] in top_level_instructions.array_windows() {
        let matched = {
            let top = &words[goalc::TOP_LEVEL_SEGMENT];
            lui_ori_label_sw((a, b, c), (&top[*i], &top[*j], &top[*k]))
        };

        if let Some(((segment, word_idx), symbol_idx)) = matched {
            words[segment as usize][word_idx as usize].function_start =
                Some(FunctionId::Global { symbol_idx });
        }
    }

    for window in top_level_instructions.array_windows::<6>() {
        if window[5].0 - window[0].0 != 5 {
            continue; // skip windows crossing gap
        }

        let top_words = &words[goalc::TOP_LEVEL_SEGMENT];
        let instrs = window.each_ref().map(|(_, instr)| instr);
        let linked = window.each_ref().map(|(i, _)| &top_words[*i]);

        if let Some(((segment, word_idx), type_symbol_idx, slot)) =
            detect_method_set(instrs, linked, top_segment)
        {
            words[segment as usize][word_idx as usize].function_start = Some(FunctionId::Method {
                type_symbol_idx,
                slot,
            });
        }
    }
}

/// Create the initial vector of LinkedWord, without linking data filled in.
fn make_data_words(seg: &goalc::Segment) -> Vec<LinkedWord> {
    seg.data
        .chunks_exact(4)
        .map(|x| LinkedWord {
            value: u32::from_le_bytes(x.try_into().unwrap()),
            link: WordLink::None,
            label_id: None,
            in_function: None,
            function_start: None,
        })
        .collect()
}

/// If this decoded instruction is an fp-relative load, store, or address calculation,
/// return the fp-relative offset.
fn get_fp_relative(instr: &goalc::Instruction) -> Option<u32> {
    match (instr.opcode, instr.operands.as_slice()) {
        (
            Opcode::Ld | Opcode::Lwc1,
            [
                _,
                Operand::Immediate(Immediate::AddrOffsetI16(offset)),
                Operand::Register(Register::Gpr(Gpr::FP)),
            ],
        )
        | (
            Opcode::Daddiu,
            [
                _,
                Operand::Register(Register::Gpr(Gpr::FP)),
                Operand::Immediate(Immediate::I16(offset)),
            ],
        ) => {
            assert!(*offset >= 0);
            Some(*offset as u32)
        }
        _ => None,
    }
}

/// If this decoded is a branch instruction, return the MIPS-style
/// branch target: an offset in words from the delay slot.
fn get_branch_target(instr: &goalc::Instruction) -> Option<i32> {
    for op in instr.operands.iter() {
        match op {
            Operand::Immediate(Immediate::BranchTarget(bt)) => return Some(*bt as i32),
            _ => (),
        }
    }
    None
}

/// Get the name for a label given a mapping from _word_ labels to label numbers.
/// Note that non-word aligned labels will appear as (L<word_aligned_label> + <offset>)
fn label_name(label: Label, label_ids: &BTreeMap<Label, u32>) -> String {
    let word_idx = label.1 / 4;
    let byte_offset = label.1 & 3;
    let label_id = *label_ids.get(&(label.0, word_idx)).unwrap();
    if byte_offset == 0 {
        format!("L{}", label_id)
    } else {
        format!("(L{} + {})", label_id, byte_offset)
    }
}

/// A GOAL string stores its capacity followed by null-terminated bytes.
fn string_contents(data: &[u8]) -> Option<&[u8]> {
    let (size, bytes) = data.split_first_chunk::<4>()?;
    let capacity = u32::from_le_bytes(*size) as usize;
    let storage = bytes.get(..=capacity)?;
    let end = storage.iter().position(|&b| b == 0)?;
    Some(&storage[..end])
}

/// Write the disassembly for a word in the data section.
fn disasm_data_word(
    word: &LinkedWord,
    word_idx: usize,
    out: &mut String,
    segment: &Segment,
    label_ids: &BTreeMap<Label, u32>,
) {
    match word.link {
        WordLink::None => writeln!(out, "  .word 0x{:08x}", word.value),
        WordLink::Type(i) => {
            let name = &segment.types[i].name;
            write!(out, "  .type {name}").unwrap();
            if name == "string"
                && let Some(text) = string_contents(&segment.data[(word_idx + 1) * 4..])
            {
                write!(out, "  ;; \"{}\"", text.escape_ascii()).unwrap();
            }
            writeln!(out)
        }
        WordLink::Symbol(i) => writeln!(out, "  .symbol {}", segment.symbols[i].name),
        WordLink::Bt(_) => writeln!(out, "unexpected bt in data"),
        WordLink::Fp(_) => writeln!(out, "unexpected fp in data"),
        WordLink::SymOffset(_) => writeln!(out, "unexpected symoffset in data"),
        WordLink::Pointer(label) => writeln!(out, "  .word {}", label_name(label, label_ids)),
        WordLink::Lo16Pointer(_) => writeln!(out, "unexpected lo16 in data"),
        WordLink::Hi16Pointer(_) => writeln!(out, "unexpected hi16 in data"),
    }
    .unwrap()
}

/// Write the disassembly for a word in the function section.
fn disasm_func_word(
    word: &LinkedWord,
    out: &mut String,
    segment: &Segment,
    label_ids: &BTreeMap<Label, u32>,
    op_table: &OpcodeTable,
    seg_idx: usize,
) {
    // decode the mips instruction
    let instr = match op_table.decode(word.value) {
        Ok(instr) => instr,
        Err(err) => {
            writeln!(out, "unexpected decode err: {}", err).unwrap();
            return;
        }
    };

    // print the instruction, but override operand printers with symbol/label info
    // if applicable.
    match word.link {
        WordLink::None => writeln!(out, "  {}", op_table.disasm_instr(&instr)),
        WordLink::Type(_) => writeln!(out, "unexpected type link in function"),
        WordLink::Symbol(_) => writeln!(out, "unexpected symbol in function"),
        WordLink::Bt(word_offset) => writeln!(
            out,
            "  {}",
            op_table.disasm_with_printer(&instr, |op| match op {
                Operand::Immediate(Immediate::BranchTarget(_)) =>
                    label_name((seg_idx as u8, word_offset * 4), &label_ids),
                _ => op.to_string(),
            })
        ),
        WordLink::Fp(byte_offset) => writeln!(
            out,
            "  {}",
            op_table.disasm_with_printer(&instr, |op| match op {
                Operand::Immediate(Immediate::I16(_) | Immediate::AddrOffsetI16(_)) =>
                    label_name((seg_idx as u8, byte_offset), &label_ids),
                _ => op.to_string(),
            })
        ),
        WordLink::SymOffset(sym_idx) => writeln!(
            out,
            "  {}",
            op_table.disasm_with_printer(&instr, |op| match op {
                Operand::Immediate(Immediate::I16(_) | Immediate::AddrOffsetI16(_)) =>
                    segment.symbols[sym_idx].name.clone(),
                _ => op.to_string(),
            })
        ),
        WordLink::Pointer(_) => writeln!(out, "unexpected pointer in function"),
        WordLink::Lo16Pointer(label) | WordLink::Hi16Pointer(label) => writeln!(
            out,
            "  {}",
            op_table.disasm_with_printer(&instr, |op| match op {
                Operand::Immediate(Immediate::U16(_) | Immediate::I16(_)) =>
                    label_name(label, &label_ids),
                _ => op.to_string(),
            })
        ),
    }
    .unwrap()
}

fn objdump(obj: &goalc::ObjectFile) {
    let op_table = goalc::OpcodeTable::new();
    let mut out = String::new();

    // A single collection of word-aligned labels for the entire object file.
    let mut labels = BTreeSet::<Label>::new();

    // create the initial vector of words for each segment
    let mut segment_words: Vec<Vec<LinkedWord>> =
        obj.segments.iter().map(make_data_words).collect();

    // fill out type and symbol links first.
    for (i, segment) in obj.segments.iter().enumerate() {
        let words = &mut segment_words[i];
        for (j, links) in segment.types.iter().enumerate() {
            for offset in &links.offsets {
                let word = &mut words[*offset as usize / 4];
                assert!(matches!(word.link, WordLink::None));
                word.link = WordLink::Type(j);
            }
        }
        for (j, symbollink) in segment.symbols.iter().enumerate() {
            for link in &symbollink.links {
                assert!((link.offset & 3) == 0);
                let word = &mut words[link.offset as usize / 4];
                assert!(matches!(word.link, WordLink::None));
                if link.offset_from_st {
                    word.link = WordLink::SymOffset(j);
                } else {
                    word.link = WordLink::Symbol(j);
                }
            }
        }
    }

    // find functions (depends on type links to find function starts),
    // allows us to find instructions that reference data and need
    // labels created.
    for (seg_idx, segment) in segment_words.iter_mut().enumerate() {
        let mut in_func: Option<u32> = None;
        let mut last_target = 0;
        let mut got_jr_ra = false;
        for word_idx in 0..segment.len() {
            let word = &mut segment[word_idx];
            if in_func.is_some() {
                word.in_function = in_func;
                // A forward branch may skip an early return in hand-written assembly.
                if let Ok(instr) = op_table.decode(word.value)
                    && let Some(offset) = get_branch_target(&instr)
                {
                    last_target = last_target.max((word_idx + 1).saturating_add_signed(offset as isize));
                }
            }
            match word.link {
                WordLink::Type(type_idx) => {
                    if obj.segments[seg_idx].types[type_idx].name == "function" {
                        in_func = Some(word_idx as u32 + 1);
                        last_target = word_idx;
                    }
                }
                _ => (),
            }

            // be sure to include the delay-slot instruction after jr ra.
            if got_jr_ra {
                in_func = None;
                got_jr_ra = false;
            }
            if word.value == 0x03e00008 && word_idx >= last_target {
                got_jr_ra = true;
            }
        }
    }

    // add labels for pointers and split-pointers.
    for (seg_idx, segment) in obj.segments.iter().enumerate() {
        let words = &mut segment_words[seg_idx];
        for link in &segment.pointers {
            labels.insert((seg_idx as u8, link.dst_offset / 4));
            assert_eq!((link.src_offset & 3), 0);
            let word = &mut words[link.src_offset as usize / 4];
            assert!(matches!(word.link, WordLink::None));
            word.link = WordLink::Pointer((seg_idx as u8, link.dst_offset));
        }
        for link in &segment.split_pointers {
            labels.insert((link.dst_seg, link.dst_offset / 4));
            assert_eq!((link.src_offset & 3), 0);
            let word_idx = link.src_offset as usize / 4;
            let word = &mut words[word_idx];
            assert!(matches!(word.link, WordLink::None));
            word.link = WordLink::Hi16Pointer((link.dst_seg, link.dst_offset));
            words[word_idx + link.lo_hi_word_offset as usize].link =
                WordLink::Lo16Pointer((link.dst_seg, link.dst_offset));
        }

        // add labels for instructions (branch targets + fp-relative)
        for (word_idx, word) in words.iter_mut().enumerate() {
            match word.in_function {
                Some(fp) => {
                    let Ok(instr) = op_table.decode(word.value) else {
                        continue;
                    };
                    match get_fp_relative(&instr) {
                        Some(offset) => {
                            let total_byte_offset = offset + fp * 4;
                            labels.insert((seg_idx as u8, total_byte_offset / 4));
                            assert!(matches!(word.link, WordLink::None));
                            word.link = WordLink::Fp(total_byte_offset);
                        }
                        _ => (),
                    }
                    match get_branch_target(&instr) {
                        Some(offset) => {
                            let word_offset = word_idx as i64 + 1 + offset as i64;
                            assert!(word_offset >= 0);
                            labels.insert((seg_idx as u8, word_offset as u32));
                            assert!(matches!(word.link, WordLink::None));
                            word.link = WordLink::Bt(word_offset as u32);
                        }
                        _ => (),
                    }
                }
                None => (),
            }
        }
    }

    // Create label mapping
    let label_ids: BTreeMap<Label, u32> = labels
        .into_iter()
        .enumerate()
        .map(|(i, loc)| (loc, (i + 1) as u32))
        .collect();

    // insert labels
    for (&(segment, word_idx), &label_id) in &label_ids {
        segment_words[segment as usize][word_idx as usize].label_id = Some(label_id);
    }

    // insert function names
    set_global_functions(
        &get_top_level_instrs(&segment_words[goalc::TOP_LEVEL_SEGMENT], &op_table),
        &mut segment_words,
        &obj.segments[goalc::TOP_LEVEL_SEGMENT],
    );

    // order of segments to display
    const SEG_ORDER: &'static [usize] = &[
        goalc::TOP_LEVEL_SEGMENT,
        goalc::DEBUG_SEGMENT,
        goalc::MAIN_SEGMENT,
    ];

    // Loop over segments and print each word.
    for &seg_idx in SEG_ORDER {
        let segment = &obj.segments[seg_idx];
        // segment name
        writeln!(out, ".segment {}", goalc::segment_nickname(seg_idx).unwrap()).unwrap();
        // type method counts - metadata associated with type-links
        for x in &segment.types {
            writeln!(out, ".type-methods {}, {}", x.name, x.num_methods).unwrap();
        }

        // write words
        for (word_idx, word) in segment_words[seg_idx].iter().enumerate() {
            if let Some(i) = word.label_id {
                writeln!(out, "L{}:", i).unwrap();
            }

            if let Some(function_start) = &word.function_start {
                match function_start {
                    FunctionId::Global { symbol_idx } => writeln!(
                        out,
                        ".function {}",
                        obj.segments[goalc::TOP_LEVEL_SEGMENT].symbols[*symbol_idx].name
                    ),
                    FunctionId::Method {
                        type_symbol_idx,
                        slot,
                    } => writeln!(
                        out,
                        ".method {} {}",
                        obj.segments[goalc::TOP_LEVEL_SEGMENT].symbols[*type_symbol_idx].name,
                        slot
                    ),
                }
                .unwrap();
            }

            if word.in_function.is_some() {
                disasm_func_word(word, &mut out, segment, &label_ids, &op_table, seg_idx);
            } else {
                disasm_data_word(word, word_idx, &mut out, segment, &label_ids);
            }
        }

        writeln!(out, "").unwrap();
    }

    println!("{}", out);
}

fn run() -> Result<(), String> {
    let mut args = env::args_os().skip(1);
    let mut input = None;
    let mut rewrite = false;

    while let Some(arg) = args.next() {
        let arg_string = arg.to_string_lossy();
        if arg_string.starts_with("-") {
            match arg_string.as_ref() {
                "--rewrite" => {
                    rewrite = true;
                }
                _ => return Err(format!("unknown option {}", arg.to_string_lossy())),
            }
        } else if input.is_some() {
            return Err("expected only one input file.".into());
        } else {
            input = Some(PathBuf::from(arg));
        }
    }

    let input = input.ok_or("usage: objdump INPUT.o [--rewrite OUT.o]")?;
    let bytes =
        fs::read(&input).map_err(|e| format!("Failed to read {}: {e}", input.to_string_lossy()))?;

    let mut input = bytes.as_slice();
    let file = goalc::ObjectFile::read(&mut input)?;

    let mut ret: Result<(), String> = Ok(());

    if rewrite {
        let bytes_out = file.write();
        if bytes_out != bytes {
            eprintln!("verification failed {} / {} bytes", bytes_out.len(), bytes.len());
            ret = Err("verification failed".to_owned());
        } else {
            println!("[PASS] {} bytes", bytes_out.len());
        }
    }

    objdump(&file);
    ret
}

fn main() -> ExitCode {
    match run() {
        Ok(_) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{}", e);
            ExitCode::FAILURE
        }
    }
}
