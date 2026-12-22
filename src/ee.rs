//! This file defines the EE register, instructions, encoders, and decoders.
use core::fmt;
use std::{collections::BTreeMap, fmt::Write};

use crate::ImmediateKind::AddrOffsetI16;

/// EE Opcodes. These are _all_ the opcodes recognized by the EE.
#[derive(Debug, Clone, Copy)]
pub enum Opcode {
    Add,
    Addi,
    Addiu,
    Addu,
    And,
    Andi,

    Beq,
    Beql,
    Bgez,
    Bgezal,
    Bgezall,
    Bgezl,
    Bgtz,
    Bgtzl,
    Blez,
    Blezl,
    Bltz,
    Bltzal,
    Bltzall,
    Bltzl,
    Bne,
    Bnel,
    Break,

    Dadd,
    Daddi,
    Daddiu,
    Daddu,
    Div,
    Divu,
    Dsll,
    Dsll32,
    Dsllv,
    Dsra,
    Dsra32,
    Dsrav,
    Dsrl,
    Dsrl32,
    Dsrlv,
    Dsub,
    Dsubu,

    J,
    Jal,
    Jalr,
    Jr,

    Lb,
    Lbu,
    Ld,
    Ldl,
    Ldr,
    Lh,
    Lhu,
    Lui,
    Lw,
    Lwl,
    Lwr,
    Lwu,

    Mfhi,
    Mflo,
    Movn,
    Movz,
    Mthi,
    Mtlo,

    // Mult,
    // Multu,
    Nor,

    Or,
    Ori,

    Pref,

    Sb,
    Sd,
    Sdl,
    Sdr,
    Sh,
    Sll,
    Sllv,
    Slt,
    Slti,
    Sltiu,
    Sltu,
    Sra,
    Srav,
    Srl,
    Srlv,
    Sub,
    Subu,
    Sw,
    Swl,
    Swr,
    Syncl,
    Syncp,
    Syscall,

    Teq,
    Teqi,
    Tge,
    Tgei,
    Tgeiu,
    Tgeu,
    Tlt,
    Tlti,
    Tltiu,
    Tltu,
    Tne,
    Tnei,

    Xor,
    Xori,

    Div1,
    Divu1,

    Lq,

    Madd,
    Madd1,
    Maddu,
    Maddu1,
    Mfhi1,
    Mflo1,
    Mfsa,
    Mthi1,
    Mtlo1,
    Mtsa,
    Mtsab,
    Mtsah,
    Mult,
    Mult1,
    Multu,
    Multu1,

    Pabsh,
    Pabsw,
    Paddb,
    Paddh,
    Paddsb,
    Paddsh,
    Paddsw,
    Paddub,
    Padduh,
    Padduw,
    Paddw,
    Padsbh,
    Pand,

    Pceqb,
    Pceqh,
    Pceqw,
    Pcgtb,
    Pcgth,
    Pcgtw,
    Pcpyh,
    Pcpyld,
    Pcpyud,

    Pdivbw,
    Pdivuw,
    Pdivw,

    Pexch,
    Pexcw,
    Pexeh,
    Pexew,
    Pext5,
    Pextlb,
    Pextlh,
    Pextlw,
    Pextub,
    Pextuh,
    Pextuw,

    Phmadh,
    Phmsbh,
    Pinteh,
    Pinth,
    Plzcw,

    Pmaddh,
    Pmadduw,
    Pmaddw,
    Pmaxh,
    Pmaxw,
    Pmfhi,
    PmfhlLh,
    PmfhlLw,
    PmfhlSh,
    PmfhlSlw,
    PmfhlUw,
    Pmflo,
    Pminh,
    Pminw,
    Pmsubh,
    Pmsubw,
    Pmthi,
    PmthlLw,
    Pmtlo,
    Pmulth,
    Pmultuw,
    Pmultw,

    Pnor,
    Por,
    Ppac5,
    Ppacb,
    Ppach,
    Ppacw,
    Prevh,
    Prot3w,

    Psllh,
    Psllvw,
    Psllw,
    Psrah,
    Psravw,
    Psraw,
    Psrlh,
    Psrlvw,
    Psrlw,
    Psubb,
    Psubh,
    Psubsb,
    Psubsh,
    Psubsw,
    Psubub,
    Psubuh,
    Psubuw,
    Psubw,
    Pxor,

    Qfsrv,
    Sq,

    Bc0f,
    Bc0fl,
    Bc0t,
    Bc0tl,

    CacheBfh,
    CacheBhinbt,
    CacheBxlbt,
    CacheBxsbt,
    CacheDhin,
    CacheDhwbin,
    CacheDhwoin,
    CacheDxin,
    CacheDxldt,
    CacheDxltg,
    CacheDxsdt,
    CacheDxstg,
    CacheDxwbin,
    CacheIfl,
    CacheIhin,
    CacheIxin,
    CacheIxldt,
    CacheIxltg,
    CacheIxsdt,
    CacheIxstg,

    Di,
    Ei,
    Eret,

    Mfbpc,
    Mfc0,
    Mfdab,
    Mfdabm,
    Mfdvb,
    Mfdvbm,
    Mfiab,
    Mfiabm,
    Mfpc,
    Mfps,
    Mtbpc,
    Mtc0,
    Mtdab,
    Mtdabm,
    Mtdvb,
    Mtdvbm,
    Mtiab,
    Mtiabm,
    Mtpc,
    Mtps,

    Tlbp,
    Tlbr,
    Tlbwi,
    Tlbwr,

    Abss,
    Adds,
    Addas,

    Bc1f,
    Bc1fl,
    Bc1t,
    Bc1tl,

    Ceqs,
    Cfs,
    Cles,
    Clts,
    Cfc1,
    Ctc1,
    Cvtsw,
    Cvtws,

    Divs,
    Lwc1,

    Madds,
    Maddas,
    Maxs,
    Mfc1,
    Mins,
    Movs,
    Msubs,
    Msubas,
    Mtc1,
    Muls,
    Mulas,
    Negs,
    Rsqrts,
    Sqrts,
    Subs,
    Subas,
    Swc1,

    Bc2f,
    Bc2fl,
    Bc2t,
    Bc2tl,

    Cfc2ni,
    Cfc2i,
    Ctc2ni,
    Ctc2i,

    Lqc2,

    Qmfc2ni,
    Qmfc2i,
    Qmtc2ni,
    Qmtc2i,

    Sqc2,

    Vabs,
    Vadd,
    Vaddi,
    Vaddq,
    Vaddbc,
    Vadda,
    Vaddai,
    Vaddaq,
    Vaddabc,
    Vcallms,
    Vcallmsr,
    Vclip,
    Vdiv,
    Vftoi0,
    Vftoi4,
    Vftoi12,
    Vftoi15,
    Viadd,
    Viaddi,
    Viand,
    Vilwr,
    Vior,
    Visub,
    Viswr,
    Vitof0,
    Vitof4,
    Vitof12,
    Vitof15,
    Vlqd,
    Vlqi,
    Vmadd,
    Vmaddi,
    Vmaddq,
    Vmaddbc,
    Vmadda,
    Vmaddai,
    Vmaddaq,
    Vmaddabc,
    Vmax,
    Vmaxi,
    Vmaxbc,
    Vmfir,
    Vmini,
    Vminii,
    Vminibc,
    Vmove,
    Vmr32,
    Vmsub,
    Vmsubi,
    Vmsubq,
    Vmsubbc,
    Vmsuba,
    Vmsubai,
    Vmsubaq,
    Vmsubabc,
    Vmtir,
    Vmul,
    Vmuli,
    Vmulq,
    Vmulbc,
    Vmula,
    Vmulai,
    Vmulaq,
    Vmulabc,
    Vnop,
    Vopmula,
    Vopmsub,
    Vrget,
    Vrinit,
    Vrnext,
    Vrsqrt,
    Vrxor,
    Vsqd,
    Vsqi,
    Vsqrt,
    Vsub,
    Vsubi,
    Vsubq,
    Vsubbc,
    Vsuba,
    Vsubai,
    Vsubaq,
    Vsubabc,
    Vwaitq,
}

/// Reference to a group of consecutive bits in a 32-bit instruction.
#[derive(Debug, Clone, Copy)]
pub struct Bitfield {
    pub offset: u8,
    pub length: u8,
}

/// EE Register kinds
#[derive(Debug, PartialEq)]
pub enum RegKind {
    /// General purpose register, also 128-bit integer registers
    Gpr,
    /// Single-precision floating point registers
    Fpr,
    /// Coprocessor 0 (system control) registers
    Cop0,
    /// Performance counters
    Pc,
    /// Floating point control registers
    Fpc,
    /// Vector Unit integer and control registers.
    Vi,
    /// Vector floating point (4x float) registers.
    Vf,
}

/// EE General Purpose registers. These are typically used as 64-bit registers for most standard
/// MIPS operations, but are actually 128-bit registers used by the "multimedia" integer instructions.
/// These have nicknames shared between GOAL and MIPS assembly, although we suspect that original GOAL
/// may have renamed t0-t3 to a4-a7 and shuffled other names around.
#[derive(PartialEq, Eq, Debug, Clone, Copy)]
pub struct Gpr(u8);

impl Gpr {
    pub const R0: Gpr = Gpr(0);
    pub const AT: Gpr = Gpr(1);
    pub const V0: Gpr = Gpr(2);
    pub const V1: Gpr = Gpr(3);
    pub const A0: Gpr = Gpr(4);
    pub const A1: Gpr = Gpr(5);
    pub const A2: Gpr = Gpr(6);
    pub const A3: Gpr = Gpr(7);
    pub const T0: Gpr = Gpr(8);
    pub const T1: Gpr = Gpr(9);
    pub const T2: Gpr = Gpr(10);
    pub const T3: Gpr = Gpr(11);
    pub const T4: Gpr = Gpr(12);
    pub const T5: Gpr = Gpr(13);
    pub const T6: Gpr = Gpr(14);
    pub const T7: Gpr = Gpr(15);
    pub const S0: Gpr = Gpr(16);
    pub const S1: Gpr = Gpr(17);
    pub const S2: Gpr = Gpr(18);
    pub const S3: Gpr = Gpr(19);
    pub const S4: Gpr = Gpr(20);
    pub const S5: Gpr = Gpr(21);
    pub const S6: Gpr = Gpr(22);
    pub const S7: Gpr = Gpr(23);
    pub const T8: Gpr = Gpr(24);
    pub const T9: Gpr = Gpr(25);
    pub const K0: Gpr = Gpr(26);
    pub const K1: Gpr = Gpr(27);
    pub const GP: Gpr = Gpr(28);
    pub const SP: Gpr = Gpr(29);
    pub const FP: Gpr = Gpr(30);
    pub const RA: Gpr = Gpr(31);
    pub const COUNT: usize = 32;
    pub const NAMES: &'static [&'static str] = &[
        "r0", "at", "v0", "v1", "a0", "a1", "a2", "a3", "t0", "t1", "t2", "t3", "t4", "t5", "t6",
        "t7", "s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "t8", "t9", "k0", "k1", "gp", "sp",
        "fp", "ra",
    ];

    pub fn from_index(idx: usize) -> Result<Gpr, String> {
        if idx < Self::COUNT {
            Ok(Gpr(idx as u8))
        } else {
            Err(format!("GPR index {} is out of bounds.", idx))
        }
    }

    pub fn from_name(name: &str) -> Option<Self> {
        Self::NAMES
            .iter()
            .position(|&x| x == name)
            .map(|x| Self(x as u8))
    }

    pub fn index(&self) -> u8 {
        self.0
    }

    fn name(&self) -> &'static str {
        Self::NAMES[self.0 as usize]
    }
}

pub fn gprr(reg: Gpr) -> Register {
    Register::Gpr(reg)
}

impl fmt::Display for Gpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// Single precision floating point registers. These are 32-bits.
#[derive(PartialEq, Eq, Debug, Clone)]
pub struct Fpr(u8);

impl Fpr {
    pub const COUNT: usize = 32;
    pub const NAMES: &'static [&'static str] = &[
        "f0", "f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8", "f9", "f10", "f11", "f12", "f13",
        "f14", "f15", "f16", "f17", "f18", "f19", "f20", "f21", "f22", "f23", "f24", "f25", "f26",
        "f27", "f28", "f29", "f30", "f31",
    ];

    pub fn from_index(idx: usize) -> Result<Fpr, String> {
        if idx < Self::COUNT {
            Ok(Fpr(idx as u8))
        } else {
            Err(format!("FPR index {} is out of bounds.", idx))
        }
    }

    fn name(&self) -> &'static str {
        Self::NAMES[self.0 as usize]
    }

    pub fn from_name(name: &str) -> Option<Self> {
        Self::NAMES
            .iter()
            .position(|&x| x == name)
            .map(|x| Self(x as u8))
    }

    pub fn index(&self) -> u8 {
        self.0
    }
}

pub fn fprr(idx: u8) -> Register {
    assert!(idx < 32);
    Register::Fpr(Fpr(idx))
}

impl fmt::Display for Fpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// Coprocessor 0 registers. These are "system control" registers for processor state, exceptions,
/// virtual memory, and configuration. These are used by debuggers, operating systems, etc.
#[derive(PartialEq, Eq, Debug, Clone)]
pub struct Cop0Reg(u8);

impl Cop0Reg {
    pub const COUNT: usize = 32;
    pub const INFO: &'static [Option<&'static str>] = &[
        Some("Index"),
        Some("Random"),
        Some("EntryLo0"),
        Some("EntryLo1"),
        Some("Context"),
        Some("PageMask"),
        Some("Wired"),
        None,
        Some("BadVAddr"),
        Some("Count"),
        Some("EntryHi"),
        Some("Compare"),
        Some("Status"),
        Some("Cause"),
        Some("EPC"),
        Some("PRId"),
        Some("Config"),
        None,
        None,
        None,
        None,
        None,
        None,
        Some("BadPAddr"),
        None, //Some("Debug"),
        None, //Some("Perf"),
        None,
        None,
        Some("TagLo"),
        Some("TagHi"),
        Some("ErrorEPC"),
        None,
    ];

    pub fn from_name(name: &str) -> Option<Self> {
        Self::INFO
            .iter()
            .position(|r| *r == Some(name))
            .map(|i| Self(i as u8))
    }

    pub fn from_index(idx: usize) -> Result<Cop0Reg, String> {
        if idx < Self::COUNT {
            let info = Self::INFO[idx];
            match info {
                Some(_) => Ok(Cop0Reg(idx as u8)),
                None => Err(format!("COP0 register index {} is not valid.", idx)),
            }
        } else {
            Err(format!("COP0 register index {} is out of bounds.", idx))
        }
    }

    pub fn name(&self) -> &'static str {
        Self::INFO[self.0 as usize].unwrap()
    }
}

impl fmt::Display for Cop0Reg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// Performance counter registers. There are only 2, and they count "events" like
/// cache misses, cycle counts, retired instructions, etc.
#[derive(PartialEq, Eq, Debug, Clone)]
pub struct PcReg(u8);

impl PcReg {
    pub const COUNT: usize = 2;
    pub const NAMES: &'static [&'static str] = &["PCR0", "PCR1"];

    pub fn from_name(name: &str) -> Option<Self> {
        Self::NAMES.iter().position(|&n| n == name).map(|i| Self(i as u8))
    }

    pub fn from_index(idx: usize) -> Result<PcReg, String> {
        if idx < Self::COUNT {
            Ok(PcReg(idx as u8))
        } else {
            Err(format!("PcReg index {} is out of bounds.", idx))
        }
    }

    pub fn name(&self) -> &'static str {
        Self::NAMES[self.0 as usize]
    }
}

impl fmt::Display for PcReg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// Floating-point control registers. Configuration of floating-point unit.
#[derive(PartialEq, Eq, Debug, Clone)]
pub struct FpcReg(u8);

impl FpcReg {
    pub fn from_index(idx: usize) -> Result<FpcReg, String> {
        if idx == 0 || idx == 31 {
            Ok(FpcReg(idx as u8))
        } else {
            Err(format!("FpcReg index {} is invalid", idx))
        }
    }

    pub fn name(&self) -> &'static str {
        match self.0 {
            0 => "FCR0",
            31 => "FCR31",
            _ => panic!(),
        }
    }
}

impl fmt::Display for FpcReg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// Vector Unit 0's integer registers, accessible from the EE.
/// The first 16 are 16-bit integers and are used as normal integer
/// regsiters on VU, working with operations like `add`, `load`, etc.
/// The remaining 16 are weird and can only be access through CFC2/CTC2,
/// and may be up to 32-bits in length.
#[derive(PartialEq, Eq, Debug, Clone)]
pub struct ViReg(u8);

impl ViReg {
    pub fn index(&self) -> u8 {
        self.0
    }

    pub const CLIPPING: Self = Self(18);
    pub const R: Self = Self(20);
    pub const Q: Self = Self(22);

    pub const COUNT: usize = 32;
    pub const INFO: &'static [Option<&'static str>] = &[
        Some("vi00"),
        Some("vi01"),
        Some("vi02"),
        Some("vi03"),
        Some("vi04"),
        Some("vi05"),
        Some("vi06"),
        Some("vi07"),
        Some("vi08"),
        Some("vi09"),
        Some("vi10"),
        Some("vi11"),
        Some("vi12"),
        Some("vi13"),
        Some("vi14"),
        Some("vi15"),
        Some("Status"),
        Some("MAC"),
        Some("Clipping"),
        None,
        Some("R"),
        Some("I"),
        Some("Q"),
        None,
        None,
        None,
        Some("TPC"),
        Some("CMSAR0"),
        Some("FBRST"),
        Some("VPU-STAT"),
        None,
        Some("CMSAR1"),
    ];
    pub fn from_index(idx: usize) -> Result<ViReg, String> {
        if idx < Self::COUNT {
            let info = Self::INFO[idx];
            match info {
                Some(_) => Ok(ViReg(idx as u8)),
                None => Err(format!("Vi register index {} is not valid.", idx)),
            }
        } else {
            Err(format!("Vi register index {} is out of bounds.", idx))
        }
    }

    pub fn name(&self) -> &'static str {
        Self::INFO[self.0 as usize].unwrap()
    }
}

impl fmt::Display for ViReg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// Vector Unit 0's vector float registers, accessible from EE.
/// These store 4 floats: x, y, z, w (in that order).
/// VF0 is hard-wired to [0, 0, 0, 1.0]
#[derive(PartialEq, Eq, Debug, Clone)]
pub struct VfReg(u8);

impl VfReg {
    pub fn index(&self) -> u8 {
        self.0
    }

    pub const ZERO: Self = Self(0);

    pub const COUNT: usize = 32;
    pub const NAMES: &'static [&'static str] = &[
        "vf00", "vf01", "vf02", "vf03", "vf04", "vf05", "vf06", "vf07", "vf08", "vf09", "vf10",
        "vf11", "vf12", "vf13", "vf14", "vf15", "vf16", "vf17", "vf18", "vf19", "vf20", "vf21",
        "vf22", "vf23", "vf24", "vf25", "vf26", "vf27", "vf28", "vf29", "vf30", "vf31",
    ];

    pub fn from_index(idx: usize) -> Result<VfReg, String> {
        if idx < Self::COUNT {
            Ok(VfReg(idx as u8))
        } else {
            Err(format!("VF register index {} is out of bounds.", idx))
        }
    }

    fn name(&self) -> &'static str {
        Self::NAMES[self.0 as usize]
    }
}

impl fmt::Display for VfReg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// Specifier for an EE register.
#[derive(Debug, Clone, PartialEq)]
pub enum Register {
    Gpr(Gpr),
    Fpr(Fpr),
    Hi,
    Lo,
    Cop0(Cop0Reg),
    Pc(PcReg),
    Fpc(FpcReg),
    Vi(ViReg),
    Vf(VfReg),
}

impl fmt::Display for Register {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Register::Gpr(r) => fmt::Display::fmt(r, f),
            Register::Fpr(r) => fmt::Display::fmt(r, f),
            Register::Hi => f.write_str("hi"),
            Register::Lo => f.write_str("lo"),
            Register::Cop0(r) => fmt::Display::fmt(r, f),
            Register::Pc(r) => fmt::Display::fmt(r, f),
            Register::Fpc(r) => fmt::Display::fmt(r, f),
            Register::Vi(r) => fmt::Display::fmt(r, f),
            Register::Vf(r) => fmt::Display::fmt(r, f),
        }
    }
}

/// How an instruction accesses a register: read, write, read/write.
#[derive(Debug)]
pub enum RegAccess {
    Read,
    Write,
    ReadWrite,
}

/// Format of an immediate value contained in an instruction itself.
#[derive(Debug)]
pub enum ImmediateKind {
    /// 16-bit value treated as a signed 16-bit integer.
    I16,
    /// 16-bit value treated as a signed 16-bit address offset.
    AddrOffsetI16,
    /// 16-bit value treated as a unsigned 16-bit integer.
    U16,
    /// MIPS branch target: word offset from instruction in delay slot.
    BranchTarget,
    /// 20-bit unsigned integer.
    U20,
    /// 5-bit shift amount (unsigned)
    ShiftAmount,
    /// MIPS-format for jump address (words relative to 256 MB page)
    JumpAddress,
    /// Mask for vector float lanes (4-bits)
    LaneMask,
    /// Specifier for a single vector float lane
    Lane,
    /// Unsigned 15-bit integer
    U15,
    /// Signed 5-bit integer
    I5,
}

/// Vector floating point lane
#[derive(Debug, Clone)]
pub enum Lane {
    X,
    Y,
    Z,
    W,
}

/// An actual immediate value contained in an instruction.
#[derive(Debug, Clone)]
pub enum Immediate {
    /// 16-bit value treated as a signed 16-bit integer.
    I16(i16),
    /// 16-bit value treated as a signed 16-bit address offset.
    AddrOffsetI16(i16),
    /// 16-bit value treated as a unsigned 16-bit integer.
    U16(u16),
    /// MIPS branch target: word offset from instruction in delay slot.
    BranchTarget(i16),
    /// 20-bit unsigned integer.
    U20(u32),
    /// 5-bit shift amount (unsigned)
    ShiftAmount(u8),
    /// MIPS-format for jump address (words relative to 256 MB page)
    JumpAddress(u32),
    /// Mask for vector float lanes (4-bits)
    LaneMask {
        x: bool,
        y: bool,
        z: bool,
        w: bool,
    },
    /// Specifier for a single vector float lane
    Lane(Lane),
    U15(u16),
    I5(i8),
}

impl fmt::Display for Immediate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Immediate::I16(x) => write!(f, "{}", x),
            Immediate::I5(x) => write!(f, "{}", x),
            Immediate::AddrOffsetI16(x) => write!(f, "{}", x),
            Immediate::U16(x) | Immediate::U15(x) => write!(f, "{}", x),
            Immediate::BranchTarget(x) => write!(f, "{}", x),
            Immediate::U20(x) => write!(f, "{}", x),
            Immediate::ShiftAmount(x) => write!(f, "{}", x),
            Immediate::JumpAddress(x) => write!(f, "{}", x),
            Immediate::LaneMask { x, y, z, w } => {
                if *x {
                    f.write_char('x')?;
                }
                if *y {
                    f.write_char('y')?;
                }
                if *z {
                    f.write_char('z')?;
                }
                if *w {
                    f.write_char('w')?;
                }
                fmt::Result::Ok(())
            }
            Immediate::Lane(l) => match l {
                Lane::X => f.write_char('x'),
                Lane::Y => f.write_char('y'),
                Lane::Z => f.write_char('z'),
                Lane::W => f.write_char('w'),
            },
        }
    }
}

/// A "fixed" operand in an instruction -- an instruction which implicitly uses a
/// fixed-function CPU register (eg: accumulator).
/// These appear in the decoder simply to get these implicit operands to appear
/// in assembly and don't participate in encoding/decoding.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum FixedKind {
    I,
    Q,
    Acc,
    R,
}

impl fmt::Display for FixedKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Acc => f.write_str("acc"),
            Self::I => f.write_char('I'),
            Self::Q => f.write_char('Q'),
            Self::R => f.write_char('R'),
        }
    }
}

/// Format of an operand used in instruction encoding/decoding.
#[derive(Debug)]
pub enum OperandKind {
    Register { kind: RegKind, access: RegAccess },
    Immediate(ImmediateKind),
    Fixed(FixedKind),
}

/// Contents of an operand used in instruction encoding/decoding.
#[derive(Debug, Clone)]
pub enum Operand {
    Register(Register),
    Immediate(Immediate),
    Fixed(FixedKind),
}

impl fmt::Display for Operand {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Fixed(r) => fmt::Display::fmt(r, f),
            Self::Immediate(r) => fmt::Display::fmt(r, f),
            Self::Register(r) => fmt::Display::fmt(r, f),
        }
    }
}

/// Format of an operand and where it appears in an instruction.
#[derive(Debug)]
pub struct OperandInfo {
    pub kind: OperandKind,
    pub field: Bitfield,
}

/// Specification for how to encode an instruction
/// If (instr & encoding_mask) == encoding, then instr
/// is an instruction using this opcode.
pub struct OpcodeInfo {
    pub mips_name: &'static str,
    encoding_mask: u32,
    encoding: u32,
    pub operands: Vec<OperandInfo>,
}

/// A decoded instruction, broken down into opcode + operands
pub struct Instruction {
    pub opcode: Opcode,
    pub operands: Vec<Operand>,
}

// Encoding helpers

const RS_FIELD: Bitfield = Bitfield {
    offset: 21,
    length: 5,
};

const RT_FIELD: Bitfield = Bitfield {
    offset: 16,
    length: 5,
};

const RI_OP_FIELD: Bitfield = RT_FIELD;
const COP_OP_FIELD: Bitfield = RS_FIELD;

const RD_FIELD: Bitfield = Bitfield {
    offset: 11,
    length: 5,
};

const SA_FIELD: Bitfield = Bitfield {
    offset: 6,
    length: 5,
};

const FD_FIELD: Bitfield = SA_FIELD;
const FS_FIELD: Bitfield = RD_FIELD;
const FT_FIELD: Bitfield = RT_FIELD;

pub const OP_FIELD: Bitfield = Bitfield {
    offset: 26,
    length: 6,
};

const SPECIAL_OP_FIELD: Bitfield = Bitfield {
    offset: 0,
    length: 6,
};

const LOW16_FIELD: Bitfield = Bitfield {
    offset: 0,
    length: 16,
};

const U20_FIELD: Bitfield = Bitfield {
    offset: 6,
    length: 20,
};

const JUMP_ADDRESS_FIELD: Bitfield = Bitfield {
    offset: 0,
    length: 26,
};

const COP2_DEST_FIELD: Bitfield = Bitfield {
    offset: 21,
    length: 4,
};

const COP2_BC_FIELD: Bitfield = Bitfield {
    offset: 0,
    length: 2,
};

const COP2_FTF_FIELD: Bitfield = Bitfield {
    offset: 23,
    length: 2,
};

const COP2_FSF_FIELD: Bitfield = Bitfield {
    offset: 21,
    length: 2,
};

const COP2_0_FIELD: Bitfield = Bitfield {
    offset: 2,
    length: 4,
};

const COP2_2_FIELD: Bitfield = Bitfield {
    offset: 2,
    length: 9,
};

const COP2_34_FIELD: Bitfield = Bitfield {
    offset: 0,
    length: 11,
};

const COP2_IMM15_FIELD: Bitfield = Bitfield {
    offset: 6,
    length: 15,
};

const COP2_156_FIELD: Bitfield = SPECIAL_OP_FIELD;

pub const fn mask(field: &Bitfield) -> u32 {
    ((1u32 << field.length) - 1) << field.offset
}

const fn encode(field: &Bitfield, value: u32) -> u32 {
    let max_value = (1u32 << field.length) - 1;
    assert!(value <= max_value);
    value << field.offset
}

const fn decode(instr: u32, field: &Bitfield) -> u32 {
    (mask(field) & instr) >> field.offset
}

const fn reg(access: RegAccess, kind: RegKind, field: Bitfield) -> OperandInfo {
    OperandInfo {
        kind: OperandKind::Register {
            kind: kind,
            access: access,
        },
        field,
    }
}

const fn src_reg(kind: RegKind, field: Bitfield) -> OperandInfo {
    reg(RegAccess::Read, kind, field)
}

const fn dst_reg(kind: RegKind, field: Bitfield) -> OperandInfo {
    reg(RegAccess::Write, kind, field)
}

const fn src_gpr(field: Bitfield) -> OperandInfo {
    src_reg(RegKind::Gpr, field)
}

const fn src_fpr(field: Bitfield) -> OperandInfo {
    src_reg(RegKind::Fpr, field)
}

const fn dst_gpr(field: Bitfield) -> OperandInfo {
    dst_reg(RegKind::Gpr, field)
}

const fn dst_fpr(field: Bitfield) -> OperandInfo {
    dst_reg(RegKind::Fpr, field)
}

const fn dst_vf(field: Bitfield) -> OperandInfo {
    dst_reg(RegKind::Vf, field)
}

const fn src_vf(field: Bitfield) -> OperandInfo {
    src_reg(RegKind::Vf, field)
}

const fn dst_vi(field: Bitfield) -> OperandInfo {
    dst_reg(RegKind::Vi, field)
}

const fn src_vi(field: Bitfield) -> OperandInfo {
    src_reg(RegKind::Vi, field)
}

const fn sa() -> OperandInfo {
    OperandInfo {
        kind: OperandKind::Immediate(ImmediateKind::ShiftAmount),
        field: SA_FIELD,
    }
}

const fn fixed(x: FixedKind) -> OperandInfo {
    OperandInfo {
        kind: OperandKind::Fixed(x),
        field: Bitfield {
            offset: 0,
            length: 0,
        },
    }
}

#[repr(u8)]
#[derive(PartialEq, Eq)]
enum Op {
    Special = 0b000000,
    Regimm = 0b000001,
    J = 0b000010,
    Jal = 0b000011,
    Beq = 0b000100,
    Bne = 0b000101,
    Blez = 0b000110,
    Bgtz = 0b000111,
    Addi = 0b001000,
    Addiu = 0b001001,
    Slti = 0b001010,
    Sltiu = 0b001011,
    Andi = 0b001100,
    Ori = 0b001101,
    Xori = 0b001110,
    Lui = 0b001111,
    Cop0 = 0b010000,
    Cop1 = 0b010001,
    Cop2 = 0b010010,
    Beql = 0b010100,
    Bnel = 0b010101,
    Blezl = 0b010110,
    Bgtzl = 0b010111,
    Daddi = 0b011000,
    Daddiu = 0b011001,
    Ldl = 0b011010,
    Ldr = 0b011011,
    Mmi = 0b011100,
    Lq = 0b011110,
    Sq = 0b011111,
    Lb = 0b100000,
    Lh = 0b100001,
    Lwl = 0b100010,
    Lw = 0b100011,
    Lbu = 0b100100,
    Lhu = 0b100101,
    Lwr = 0b100110,
    Lwu = 0b100111,
    Sb = 0b101000,
    Sh = 0b101001,
    Swl = 0b101010,
    Sw = 0b101011,
    Sdl = 0b101100,
    Sdr = 0b101101,
    Swr = 0b101110,
    Cache = 0b101111,
    Lwc1 = 0b110001,
    Pref = 0b110011,
    Lqc2 = 0b110110,
    Ld = 0b110111,
    Swc1 = 0b111001,
    Sqc2 = 0b111110,
    Sd = 0b111111,
}

#[repr(u8)]
enum CacheOp {
    Ixltg = 0b00000,
    Ixldt = 0b00001,
    Bxlbt = 0b00010,
    Ixstg = 0b00100,
    Ixsdt = 0b00101,
    Bxsbt = 0b00110,
    Ixin = 0b00111,
    Bhinbt = 0b01010,
    Ihin = 0b01011,
    Bfh = 0b01100,
    Ifl = 0b01110,
    Dxltg = 0b10000,
    Dxldt = 0b10001,
    Dxstg = 0b10010,
    Dxsdt = 0b10011,
    Dxwbin = 0b10100,
    Dxin = 0b10110,
    Dhwbin = 0b11000,
    Dhin = 0b11010,
    Dhwoin = 0b11100,
}

#[repr(u8)]
enum CopOp {
    Mf = 0b00000,
    Qmf = 0b00001,
    Mfc = 0b00010,
    Mt = 0b00100,
    Qmt = 0b00101,
    Mtc = 0b00110,
    Bc = 0b01000,
    CS = 0b10000,
    W = 0b10100,
}

#[repr(u8)]
enum Cop1S {
    Add = 0b000000,
    Sub = 0b000001,
    Mul = 0b000010,
    Div = 0b000011,
    Sqrt = 0b000100,
    Abs = 0b000101,
    Mov = 0b000110,
    Neg = 0b000111,
    Rsqrt = 0b010110,
    Adda = 0b011000,
    Suba = 0b011001,
    Mula = 0b011010,
    Madd = 0b011100,
    Msub = 0b011101,
    Madda = 0b011110,
    Msuba = 0b011111,
    Cvtw = 0b100100,
    Max = 0b101000,
    Min = 0b101001,
    Cf = 0b110000,
    Ceq = 0b110010,
    Clt = 0b110100,
    Cle = 0b110110,
}

#[repr(u8)]
enum Cop1W {
    Cvts = 0b100000,
}

#[repr(u8)]
enum Bc {
    Bcf = 0b00000,
    Bct = 0b00001,
    Bcfl = 0b00010,
    Bctl = 0b00011,
}

#[repr(u8)]
enum CoOp {
    Eret = 0b011000,
    Di = 0b111001,
    Ei = 0b111000,
}

#[repr(u8)]
enum SpOp {
    Sll = 0b000000,
    Srl = 0b000010,
    Sra = 0b000011,
    Sllv = 0b000100,
    Srlv = 0b000110,
    Srav = 0b000111,
    Jr = 0b001000,
    Jalr = 0b001001,
    Movz = 0b001010,
    Movn = 0b001011,
    Syscall = 0b001100,
    Break = 0b001101,
    Sync = 0b001111,
    Mfhi = 0b010000,
    Mthi = 0b010001,
    Mflo = 0b010010,
    Mtlo = 0b010011,
    Dsllv = 0b010100,
    Dsrlv = 0b010110,
    Dsrav = 0b010111,
    Mult = 0b011000,
    Multu = 0b011001,
    Div = 0b011010,
    Divu = 0b011011,
    Add = 0b100000,
    Addu = 0b100001,
    Sub = 0b100010,
    Subu = 0b100011,
    And = 0b100100,
    Or = 0b100101,
    Xor = 0b100110,
    Nor = 0b100111,
    Mfsa = 0b101000,
    Mtsa = 0b101001,
    Slt = 0b101010,
    Sltu = 0b101011,
    Dadd = 0b101100,
    Daddu = 0b101101,
    Dsub = 0b101110,
    Dsubu = 0b101111,
    Tge = 0b110000,
    Tgeu = 0b110001,
    Tlt = 0b110010,
    Tltu = 0b110011,
    Teq = 0b110100,
    Tne = 0b110110,
    Dsll = 0b111000,
    Dsrl = 0b111010,
    Dsra = 0b111011,
    Dsll32 = 0b111100,
    Dsrl32 = 0b111110,
    Dsra32 = 0b111111,
}

#[repr(u8)]
enum RiOp {
    Bltz = 0b00000,
    Bgez = 0b00001,
    Bltzl = 0b00010,
    Bgezl = 0b00011,
    Tgei = 0b01000,
    Tgeiu = 0b01001,
    Tlti = 0b01010,
    Tltiu = 0b01011,
    Teqi = 0b01100,
    Tnei = 0b01110,
    Bltzal = 0b10000,
    Bgezal = 0b10001,
    Bltzall = 0b10010,
    Bgezall = 0b10011,
    Mtsab = 0b11000,
    Mtsah = 0b11001,
}

#[repr(u8)]
enum MmiOp {
    Madd = 0b000000,
    Maddu = 0b000001,
    Plzcw = 0b00100,
    Mmi0 = 0b001000,
    Mmi2 = 0b001001,
    Mfhi1 = 0b010000,
    Mthi1 = 0b010001,
    Mflo1 = 0b010010,
    Mtlo1 = 0b010011,
    Mult1 = 0b011000,
    Multu1 = 0b011001,
    Div1 = 0b011010,
    Divu1 = 0b011011,
    Madd1 = 0b100000,
    Maddu1 = 0b100001,
    Mmi1 = 0b101000,
    Mmi3 = 0b101001,
    Pmfhl = 0b110000,
    Pmthl = 0b110001,
    Psllh = 0b110100,
    Psrlh = 0b110110,
    Psrah = 0b110111,
    Psllw = 0b111100,
    Psrlw = 0b111110,
    Psraw = 0b111111,
}

#[repr(u8)]
enum Mmi3Op {
    Pmadduw = 0b00000,
    Psravw = 0b00011,
    Pmthi = 0b01000,
    Pmtlo = 0b01001,
    Pinteh = 0b01010,
    Pmultuw = 0b01100,
    Pdivuw = 0b01101,
    Pcpyud = 0b01110,
    Por = 0b10010,
    Pnor = 0b10011,
    Pexch = 0b11010,
    Pcpyh = 0b11011,
    Pexcw = 0b11110,
}

#[repr(u8)]
enum Mmi2Op {
    Pmaddw = 0b00000,
    Psllvw = 0b00010,
    Psrlvw = 0b00011,
    Pmsubw = 0b00100,
    Pmfhi = 0b01000,
    Pmflo = 0b01001,
    Pinth = 0b01010,
    Pmultw = 0b01100,
    Pdivw = 0b01101,
    Pcpyld = 0b01110,
    Pmaddh = 0b10000,
    Phmadh = 0b10001,
    Pand = 0b10010,
    Pxor = 0b10011,
    Pmsubh = 0b10100,
    Phmsbh = 0b10101,
    Pexeh = 0b11010,
    Prevh = 0b11011,
    Pmulth = 0b11100,
    Pdivbw = 0b11101,
    Pexew = 0b11110,
    Prot3w = 0b11111,
}

#[repr(u8)]
enum Mmi1Op {
    Pabsw = 0b00001,
    Pceqw = 0b00010,
    Pminw = 0b00011,
    Padsbh = 0b00100,
    Pabsh = 0b00101,
    Pceqh = 0b00110,
    Pminh = 0b00111,
    Pceqb = 0b01010,
    Padduw = 0b10000,
    Psubuw = 0b10001,
    Pextuw = 0b10010,
    Padduh = 0b10100,
    Psubuh = 0b10101,
    Pextuh = 0b10110,
    Paddub = 0b11000,
    Psubub = 0b11001,
    Pextub = 0b11010,
    Qfsrv = 0b11011,
}

#[repr(u8)]
enum Mmi0Op {
    Paddw = 0b00000,
    Psubw = 0b00001,
    Pcgtw = 0b00010,
    Pmaxw = 0b00011,
    Paddh = 0b00100,
    Psubh = 0b00101,
    Pcgth = 0b00110,
    Pmaxh = 0b00111,
    Paddb = 0b01000,
    Psubb = 0b01001,
    Pcgtb = 0b01010,
    Paddsw = 0b10000,
    Psubsw = 0b10001,
    Pextlw = 0b10010,
    Ppacw = 0b10011,
    Paddsh = 0b10100,
    Psubsh = 0b10101,
    Pextlh = 0b10110,
    Ppach = 0b10111,
    Paddsb = 0b11000,
    Psubsb = 0b11001,
    Pextlb = 0b11010,
    Ppacb = 0b11011,
    Pext5 = 0b11110,
    Ppac5 = 0b11111,
}

#[repr(u8)]
enum Cop0Special {
    Bpc = 0,
    Iab = 0b010,
    Iabm = 0b011,
    Dab = 0b100,
    Dabm = 0b101,
    Dvb = 0b110,
    Dvbm = 0b111,
}

/// 4 bits, followed by 2-bit broadcast.
#[repr(u8)]
enum MacF0Op {
    Vaddbc = 0b0000,
    Vsubbc = 0b0001,
    Vmaddbc = 0b0010,
    Vmsubbc = 0b0011,
    Vmaxbc = 0b0100,
    Vminibc = 0b0101,
    Vmulbc = 0b0110,
}

/// 6 bits
#[repr(u8)]
enum MacF156Op {
    Vmulq = 0b011100,
    Vmaxi = 0b011101,
    Vmuli = 0b011110,
    Vminii = 0b011111,
    Vaddq = 0b100000,
    Vmaddq = 0b100001,
    Vaddi = 0b100010,
    Vsubq = 0b100100,
    Vmsubq = 0b100101,
    Vmaddi = 0b100011,
    Vsubi = 0b100110,
    Vmsubi = 0b100111,
    Vadd = 0b101000,
    Vmadd = 0b101001,
    Vmul = 0b101010,
    Vmax = 0b101011,
    Vsub = 0b101100,
    Vmsub = 0b101101,
    Vopmsub = 0b101110,
    Vmini = 0b101111,
    Viadd = 0b110000,
    Visub = 0b110001,
    Viaddi = 0b110010,
    Viand = 0b110100,
    Vior = 0b110101,
    Vcallms = 0b111000,
    Vcallmsr = 0b111001,
}

/// 9 bits, followed by 2-bit broadcast
#[repr(u16)]
enum MacF2Op {
    Vaddabc = 0b000001111,
    Vsubabc = 0b000011111,
    Vmaddabc = 0b000101111,
    Vmsubabc = 0b000111111,
    Vmulabc = 0b001101111,
}

/// 11 bits
#[repr(u16)]
enum MacF34Op {
    Vitof0 = 0b00100111100,
    Vitof4 = 0b00100111101,
    Vitof12 = 0b00100111110,
    Vitof15 = 0b00100111111,
    Vftoi0 = 0b00101111100,
    Vftoi4 = 0b00101111101,
    Vftoi12 = 0b00101111110,
    Vftoi15 = 0b00101111111,
    Vmulaq = 0b00111111100,
    Vabs = 0b00111111101,
    Vmulai = 0b00111111110,
    Vclip = 0b00111111111,
    Vaddaq = 0b01000111100,
    Vmaddaq = 0b01000111101,
    Vaddai = 0b01000111110,
    Vmaddai = 0b01000111111,
    Vsubaq = 0b01001111100,
    Vmsubaq = 0b01001111101,
    Vsubai = 0b01001111110,
    Vmsubai = 0b01001111111,
    Vadda = 0b01010111100,
    Vmula = 0b01010111110,
    Vmadda = 0b01010111101,
    Vsuba = 0b01011111100,
    Vmsuba = 0b01011111101,
    Vopmula = 0b01011111110,
    Vnop = 0b01011111111,
    Vmove = 0b01100111100,
    Vmr32 = 0b01100111101,
    Vlqi = 0b01101111100,
    Vsqi = 0b01101111101,
    Vlqd = 0b01101111110,
    Vsqd = 0b01101111111,
    Vdiv = 0b01110111100,
    Vsqrt = 0b01110111101,
    Vrsqrt = 0b01110111110,
    Vwaitq = 0b01110111111,
    Vmtir = 0b01111111100,
    Vmfir = 0b01111111101,
    Vilwr = 0b01111111110,
    Viswr = 0b01111111111,
    Vrnext = 0b10000111100,
    Vrget = 0b10000111101,
    Vrinit = 0b10000111110,
    Vrxor = 0b10000111111,
}

fn drd_srs_srt(
    mips_name: &'static str,
    code: Op,
    special: u32,
    sa: u32,
    flip_source: bool,
) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD) | mask(&SA_FIELD) | mask(&SPECIAL_OP_FIELD),
        encoding: encode(&OP_FIELD, code as u32)
            | encode(&SPECIAL_OP_FIELD, special)
            | encode(&SA_FIELD, sa),
        operands: if flip_source {
            vec![dst_gpr(RD_FIELD), src_gpr(RT_FIELD), src_gpr(RS_FIELD)]
        } else {
            vec![dst_gpr(RD_FIELD), src_gpr(RS_FIELD), src_gpr(RT_FIELD)]
        },
    }
}

fn dfd_sfs_sft(mips_name: &'static str, op: Cop1S) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD) | mask(&COP_OP_FIELD) | mask(&SPECIAL_OP_FIELD),
        encoding: encode(&OP_FIELD, Op::Cop1 as u32)
            | encode(&COP_OP_FIELD, CopOp::CS as u32)
            | encode(&SPECIAL_OP_FIELD, op as u32),
        operands: vec![dst_fpr(FD_FIELD), src_fpr(FS_FIELD), src_fpr(FT_FIELD)],
    }
}

fn dfd_sft(mips_name: &'static str, op: Cop1S) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD)
            | mask(&COP_OP_FIELD)
            | mask(&SPECIAL_OP_FIELD)
            | mask(&FS_FIELD),
        encoding: encode(&OP_FIELD, Op::Cop1 as u32)
            | encode(&COP_OP_FIELD, CopOp::CS as u32)
            | encode(&SPECIAL_OP_FIELD, op as u32),
        operands: vec![dst_fpr(FD_FIELD), src_fpr(FT_FIELD)],
    }
}

fn sfs_sft(mips_name: &'static str, op: Cop1S) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD)
            | mask(&COP_OP_FIELD)
            | mask(&SPECIAL_OP_FIELD)
            | mask(&FD_FIELD),
        encoding: encode(&OP_FIELD, Op::Cop1 as u32)
            | encode(&COP_OP_FIELD, CopOp::CS as u32)
            | encode(&SPECIAL_OP_FIELD, op as u32),
        operands: vec![src_fpr(FS_FIELD), src_fpr(FT_FIELD)],
    }
}

fn dfd_sfs(mips_name: &'static str, mode: CopOp, op: u32) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD)
            | mask(&COP_OP_FIELD)
            | mask(&RT_FIELD)
            | mask(&SPECIAL_OP_FIELD),
        encoding: encode(&OP_FIELD, Op::Cop1 as u32)
            | encode(&COP_OP_FIELD, mode as u32)
            | encode(&SPECIAL_OP_FIELD, op),
        operands: vec![dst_fpr(FD_FIELD), src_fpr(FS_FIELD)],
    }
}

fn dfd_sfs_s(mips_name: &'static str, op: Cop1S) -> OpcodeInfo {
    dfd_sfs(mips_name, CopOp::CS, op as u32)
}

fn dfd_sfs_w(mips_name: &'static str, op: Cop1W) -> OpcodeInfo {
    dfd_sfs(mips_name, CopOp::W, op as u32)
}

fn drd_srt(mips_name: &'static str, code: Op, special: u32, sa: u32) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD)
            | mask(&SA_FIELD)
            | mask(&SPECIAL_OP_FIELD)
            | mask(&RS_FIELD),
        encoding: encode(&OP_FIELD, code as u32)
            | encode(&SPECIAL_OP_FIELD, special)
            | encode(&SA_FIELD, sa),
        operands: vec![dst_gpr(RD_FIELD), src_gpr(RT_FIELD)],
    }
}

fn drd_srs(mips_name: &'static str, code: Op, special: u32, sa: u32) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD)
            | mask(&SA_FIELD)
            | mask(&SPECIAL_OP_FIELD)
            | mask(&RT_FIELD),
        encoding: encode(&OP_FIELD, code as u32)
            | encode(&SPECIAL_OP_FIELD, special)
            | encode(&SA_FIELD, sa),
        operands: vec![dst_gpr(RD_FIELD), src_gpr(RS_FIELD)],
    }
}

fn drd(mips_name: &'static str, code: Op, special: u32, sa: u32) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD)
            | mask(&SA_FIELD)
            | mask(&SPECIAL_OP_FIELD)
            | mask(&RT_FIELD)
            | mask(&RS_FIELD),
        encoding: encode(&OP_FIELD, code as u32)
            | encode(&SPECIAL_OP_FIELD, special)
            | encode(&SA_FIELD, sa),
        operands: vec![dst_gpr(RD_FIELD)],
    }
}

fn srs_srt(mips_name: &'static str, code: Op, special: u32, sa: u32) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD)
            | mask(&SA_FIELD)
            | mask(&SPECIAL_OP_FIELD)
            | mask(&RD_FIELD),
        encoding: encode(&OP_FIELD, code as u32)
            | encode(&SPECIAL_OP_FIELD, special)
            | encode(&SA_FIELD, sa),
        operands: vec![src_gpr(RS_FIELD), src_gpr(RT_FIELD)],
    }
}

fn srs(mips_name: &'static str, code: Op, special: u32, sa: u32) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD)
            | mask(&SA_FIELD)
            | mask(&SPECIAL_OP_FIELD)
            | mask(&RD_FIELD)
            | mask(&RT_FIELD),
        encoding: encode(&OP_FIELD, code as u32)
            | encode(&SPECIAL_OP_FIELD, special)
            | encode(&SA_FIELD, sa),
        operands: vec![src_gpr(RS_FIELD)],
    }
}

fn drd_srt_sa(mips_name: &'static str, code: Op, special: u32) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD) | mask(&RS_FIELD) | mask(&SPECIAL_OP_FIELD),
        encoding: encode(&SPECIAL_OP_FIELD, special as u32) | encode(&OP_FIELD, code as u32),
        operands: vec![dst_gpr(RD_FIELD), src_gpr(RT_FIELD), sa()],
    }
}

fn drd_srs_srt_s(mips_name: &'static str, code: SpOp) -> OpcodeInfo {
    drd_srs_srt(mips_name, Op::Special, code as u32, 0, false)
}

fn drd_srs_srt_m(mips_name: &'static str, code: MmiOp) -> OpcodeInfo {
    drd_srs_srt(mips_name, Op::Mmi, code as u32, 0, false)
}

fn drd_srs_srt_m0(mips_name: &'static str, code: Mmi0Op) -> OpcodeInfo {
    drd_srs_srt(mips_name, Op::Mmi, MmiOp::Mmi0 as u32, code as u32, false)
}

fn drd_srs_srt_m1(mips_name: &'static str, code: Mmi1Op) -> OpcodeInfo {
    drd_srs_srt(mips_name, Op::Mmi, MmiOp::Mmi1 as u32, code as u32, false)
}

fn drd_srs_srt_m2(mips_name: &'static str, code: Mmi2Op) -> OpcodeInfo {
    drd_srs_srt(mips_name, Op::Mmi, MmiOp::Mmi2 as u32, code as u32, false)
}

fn drd_srs_srt_m3(mips_name: &'static str, code: Mmi3Op) -> OpcodeInfo {
    drd_srs_srt(mips_name, Op::Mmi, MmiOp::Mmi3 as u32, code as u32, false)
}

fn drd_srt_srs_m2(mips_name: &'static str, code: Mmi2Op) -> OpcodeInfo {
    drd_srs_srt(mips_name, Op::Mmi, MmiOp::Mmi2 as u32, code as u32, true)
}

fn drd_srt_srs_m3(mips_name: &'static str, code: Mmi3Op) -> OpcodeInfo {
    drd_srs_srt(mips_name, Op::Mmi, MmiOp::Mmi3 as u32, code as u32, true)
}

fn drd_m(mips_name: &'static str, code: MmiOp, sa: u32) -> OpcodeInfo {
    drd(mips_name, Op::Mmi, code as u32, sa)
}

fn drd_m2(mips_name: &'static str, code: Mmi2Op) -> OpcodeInfo {
    drd_m(mips_name, MmiOp::Mmi2, code as u32)
}

fn drd_pmfhl(mips_name: &'static str, code: u32) -> OpcodeInfo {
    drd_m(mips_name, MmiOp::Pmfhl, code as u32)
}

fn srs_pmthl(mips_name: &'static str, code: u32) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD)
            | mask(&SA_FIELD)
            | mask(&SPECIAL_OP_FIELD)
            | mask(&RD_FIELD)
            | mask(&RT_FIELD),
        encoding: encode(&OP_FIELD, Op::Mmi as u32)
            | encode(&SPECIAL_OP_FIELD, MmiOp::Pmthl as u32)
            | encode(&SA_FIELD, code as u32),
        operands: vec![src_gpr(RS_FIELD)],
    }
}

fn srs_srt_m2(mips_name: &'static str, code: Mmi2Op) -> OpcodeInfo {
    srs_srt(mips_name, Op::Mmi, MmiOp::Mmi2 as u32, code as u32)
}

fn srs_srt_m3(mips_name: &'static str, code: Mmi3Op) -> OpcodeInfo {
    srs_srt(mips_name, Op::Mmi, MmiOp::Mmi3 as u32, code as u32)
}

fn srs_m3(mips_name: &'static str, code: Mmi3Op) -> OpcodeInfo {
    srs(mips_name, Op::Mmi, MmiOp::Mmi3 as u32, code as u32)
}

fn drd_srt_m0(mips_name: &'static str, code: Mmi0Op) -> OpcodeInfo {
    drd_srt(mips_name, Op::Mmi, MmiOp::Mmi0 as u32, code as u32)
}

fn drd_srt_m1(mips_name: &'static str, code: Mmi1Op) -> OpcodeInfo {
    drd_srt(mips_name, Op::Mmi, MmiOp::Mmi1 as u32, code as u32)
}

fn drd_srt_m2(mips_name: &'static str, code: Mmi2Op) -> OpcodeInfo {
    drd_srt(mips_name, Op::Mmi, MmiOp::Mmi2 as u32, code as u32)
}

fn drd_srt_m3(mips_name: &'static str, code: Mmi3Op) -> OpcodeInfo {
    drd_srt(mips_name, Op::Mmi, MmiOp::Mmi3 as u32, code as u32)
}

fn drd_srt_sa_m(mips_name: &'static str, code: MmiOp) -> OpcodeInfo {
    drd_srt_sa(mips_name, Op::Mmi, code as u32)
}

fn drd_srs_m(mips_name: &'static str, code: MmiOp) -> OpcodeInfo {
    drd_srs(mips_name, Op::Mmi, code as u32, 0)
}

fn srs_m(mips_name: &'static str, code: MmiOp) -> OpcodeInfo {
    srs(mips_name, Op::Mmi, code as u32, 0)
}

const fn fixed_op(mips_name: &'static str, code: u32) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: 0xffffffff,
        encoding: code,
        operands: vec![],
    }
}

fn dsrd_srs_srt_sp(mips_name: &'static str, code: SpOp) -> OpcodeInfo {
    let mut info = drd_srs_srt_s(mips_name, code);
    info.operands[0] = reg(RegAccess::ReadWrite, RegKind::Gpr, RD_FIELD);
    info
}

fn drd_srs_s(mips_name: &'static str, code: SpOp) -> OpcodeInfo {
    drd_srs(mips_name, Op::Special, code as u32, 0)
}

fn drd_s(mips_name: &'static str, code: SpOp) -> OpcodeInfo {
    drd(mips_name, Op::Special, code as u32, 0)
}

fn srs_s(mips_name: &'static str, code: SpOp) -> OpcodeInfo {
    srs(mips_name, Op::Special, code as u32, 0)
}

fn drd_srt_srs_s(mips_name: &'static str, code: SpOp) -> OpcodeInfo {
    drd_srs_srt(mips_name, Op::Special, code as u32, 0, true)
}

fn drd_srt_sa_s(mips_name: &'static str, code: SpOp) -> OpcodeInfo {
    drd_srt_sa(mips_name, Op::Special, code as u32)
}

fn srs_srt_s(mips_name: &'static str, code: SpOp) -> OpcodeInfo {
    srs_srt(mips_name, Op::Special, code as u32, 0)
}

fn srs_srt_m(mips_name: &'static str, code: MmiOp) -> OpcodeInfo {
    srs_srt(mips_name, Op::Mmi, code as u32, 0)
}

fn drt_srs_imm16(mips_name: &'static str, code: Op, k: ImmediateKind) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD),
        encoding: encode(&OP_FIELD, code as u32),
        operands: vec![
            dst_gpr(RT_FIELD),
            src_gpr(RS_FIELD),
            OperandInfo {
                kind: OperandKind::Immediate(k),
                field: LOW16_FIELD,
            },
        ],
    }
}

fn drt_ai16_srs(mips_name: &'static str, code: Op) -> OpcodeInfo {
    let dst = match code {
        Op::Ldl | Op::Ldr | Op::Lwl | Op::Lwr => reg(RegAccess::ReadWrite, RegKind::Gpr, RT_FIELD),
        _ => dst_gpr(RT_FIELD),
    };
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD),
        encoding: encode(&OP_FIELD, code as u32),
        operands: vec![
            dst,
            OperandInfo {
                kind: OperandKind::Immediate(AddrOffsetI16),
                field: LOW16_FIELD,
            },
            src_gpr(RS_FIELD),
        ],
    }
}

fn drt_srs_i16(mips_name: &'static str, code: Op) -> OpcodeInfo {
    drt_srs_imm16(mips_name, code, ImmediateKind::I16)
}

fn cache(mips_name: &'static str, code: CacheOp) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD) | mask(&RT_FIELD),
        encoding: encode(&OP_FIELD, Op::Cache as u32) | encode(&RT_FIELD, code as u32),
        operands: vec![
            src_gpr(RS_FIELD),
            OperandInfo {
                kind: OperandKind::Immediate(ImmediateKind::I16),
                field: LOW16_FIELD,
            },
        ],
    }
}

fn co(mips_name: &'static str, code: CoOp) -> OpcodeInfo {
    fixed_op(
        mips_name,
        encode(&OP_FIELD, Op::Cop0 as u32)
            | encode(&RS_FIELD, CopOp::CS as u32)
            | encode(&SPECIAL_OP_FIELD, code as u32),
    )
}

fn mfc0_special(mips_name: &'static str, loc: Cop0Special) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD)
            | mask(&RS_FIELD)
            | mask(&SA_FIELD)
            | mask(&RD_FIELD)
            | mask(&SPECIAL_OP_FIELD),
        encoding: encode(&OP_FIELD, Op::Cop0 as u32)
            | encode(&RS_FIELD, CopOp::Mf as u32)
            | encode(&RD_FIELD, 0b11000)
            | loc as u32,
        operands: vec![dst_gpr(RT_FIELD)],
    }
}

fn mtc0_special(mips_name: &'static str, loc: Cop0Special) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD)
            | mask(&RS_FIELD)
            | mask(&RD_FIELD)
            | mask(&SA_FIELD)
            | mask(&SPECIAL_OP_FIELD),
        encoding: encode(&OP_FIELD, Op::Cop0 as u32)
            | encode(&RS_FIELD, CopOp::Mt as u32)
            | encode(&RD_FIELD, 0b11000)
            | loc as u32,
        operands: vec![src_gpr(RT_FIELD)],
    }
}

fn mfc0(mips_name: &'static str) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD)
            | mask(&RS_FIELD)
            | mask(&SA_FIELD)
            | mask(&SPECIAL_OP_FIELD),
        encoding: encode(&OP_FIELD, Op::Cop0 as u32) | encode(&RS_FIELD, CopOp::Mf as u32),
        operands: vec![dst_gpr(RT_FIELD), src_reg(RegKind::Cop0, RD_FIELD)],
    }
}

fn mtc0(mips_name: &'static str) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD)
            | mask(&RS_FIELD)
            | mask(&SA_FIELD)
            | mask(&SPECIAL_OP_FIELD),
        encoding: encode(&OP_FIELD, Op::Cop0 as u32) | encode(&RS_FIELD, CopOp::Mt as u32),
        operands: vec![src_gpr(RT_FIELD), dst_reg(RegKind::Cop0, RD_FIELD)],
    }
}

fn srt_ai16_srs(mips_name: &'static str, code: Op) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD),
        encoding: encode(&OP_FIELD, code as u32),
        operands: vec![
            src_gpr(RT_FIELD),
            OperandInfo {
                kind: OperandKind::Immediate(ImmediateKind::AddrOffsetI16),
                field: LOW16_FIELD,
            },
            src_gpr(RS_FIELD),
        ],
    }
}

fn srs_i16(mips_name: &'static str, code: Op) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD) | mask(&RT_FIELD),
        encoding: encode(&OP_FIELD, code as u32),
        operands: vec![
            src_gpr(RS_FIELD),
            OperandInfo {
                kind: OperandKind::Immediate(ImmediateKind::I16),
                field: LOW16_FIELD,
            },
        ],
    }
}

fn drt_imm16(mips_name: &'static str, code: Op, k: ImmediateKind) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD) | mask(&RS_FIELD),
        encoding: encode(&OP_FIELD, code as u32),
        operands: vec![
            dst_gpr(RT_FIELD),
            OperandInfo {
                kind: OperandKind::Immediate(k),
                field: LOW16_FIELD,
            },
        ],
    }
}

fn drt_i16(mips_name: &'static str, code: Op) -> OpcodeInfo {
    drt_imm16(mips_name, code, ImmediateKind::I16)
}

fn drt_srs_u16(mips_name: &'static str, code: Op) -> OpcodeInfo {
    drt_srs_imm16(mips_name, code, ImmediateKind::U16)
}

fn branch_target() -> OperandInfo {
    OperandInfo {
        kind: OperandKind::Immediate(ImmediateKind::BranchTarget),
        field: LOW16_FIELD,
    }
}

fn branch_rs_rt(mips_name: &'static str, code: Op) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD),
        encoding: encode(&OP_FIELD, code as u32),
        operands: vec![src_gpr(RS_FIELD), src_gpr(RT_FIELD), branch_target()],
    }
}

fn branch_rs(mips_name: &'static str, code: Op) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD) | mask(&RT_FIELD),
        encoding: encode(&OP_FIELD, code as u32),
        operands: vec![src_gpr(RS_FIELD), branch_target()],
    }
}

fn branch_cop(mips_name: &'static str, code: Bc, cop: Op) -> OpcodeInfo {
    assert!(cop == Op::Cop0 || cop == Op::Cop1 || cop == Op::Cop2);
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD) | mask(&RT_FIELD) | mask(&RS_FIELD),
        encoding: encode(&OP_FIELD, cop as u32)
            | encode(&RT_FIELD, code as u32)
            | encode(&RS_FIELD, CopOp::Bc as u32),
        operands: vec![branch_target()],
    }
}

fn branch_ri_rs(mips_name: &'static str, code: RiOp) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD) | mask(&RI_OP_FIELD),
        encoding: encode(&OP_FIELD, Op::Regimm as u32) | encode(&RI_OP_FIELD, code as u32),
        operands: vec![src_gpr(RS_FIELD), branch_target()],
    }
}

fn srs_i16_ri(mips_name: &'static str, code: RiOp) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD) | mask(&RI_OP_FIELD),
        encoding: encode(&OP_FIELD, Op::Regimm as u32) | encode(&RI_OP_FIELD, code as u32),
        operands: vec![src_gpr(RS_FIELD), branch_target()],
    }
}

fn jump_addr(mips_name: &'static str, code: Op) -> OpcodeInfo {
    OpcodeInfo {
        mips_name: mips_name,
        encoding_mask: mask(&OP_FIELD),
        encoding: encode(&OP_FIELD, code as u32),
        operands: vec![OperandInfo {
            kind: OperandKind::Immediate(ImmediateKind::JumpAddress),
            field: JUMP_ADDRESS_FIELD,
        }],
    }
}

fn u20(mips_name: &'static str, code: SpOp) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: mask(&OP_FIELD) | mask(&SPECIAL_OP_FIELD),
        encoding: encode(&SPECIAL_OP_FIELD, code as u32),
        operands: vec![OperandInfo {
            kind: OperandKind::Immediate(ImmediateKind::U20),
            field: U20_FIELD,
        }],
    }
}

fn cop2_mov_ctrl(mips_name: &'static str, interlock: bool, from_vu: bool) -> OpcodeInfo {
    OpcodeInfo {
        mips_name: mips_name,
        encoding_mask: mask(&OP_FIELD)
            | mask(&COP_OP_FIELD)
            | mask(&SA_FIELD)
            | mask(&SPECIAL_OP_FIELD),
        encoding: encode(&OP_FIELD, Op::Cop2 as u32)
            | encode(&COP_OP_FIELD, if from_vu { CopOp::Mfc } else { CopOp::Mtc } as u32)
            | if interlock { 1 } else { 0 },
        operands: if from_vu {
            vec![dst_gpr(RT_FIELD), src_reg(RegKind::Vi, FS_FIELD)]
        } else {
            vec![src_gpr(RT_FIELD), dst_reg(RegKind::Vi, FS_FIELD)]
        },
    }
}

fn cop2_mov(mips_name: &'static str, interlock: bool, from_vu: bool) -> OpcodeInfo {
    OpcodeInfo {
        mips_name: mips_name,
        encoding_mask: mask(&OP_FIELD)
            | mask(&COP_OP_FIELD)
            | mask(&SA_FIELD)
            | mask(&SPECIAL_OP_FIELD),
        encoding: encode(&OP_FIELD, Op::Cop2 as u32)
            | encode(&COP_OP_FIELD, if from_vu { CopOp::Qmf } else { CopOp::Qmt } as u32)
            | if interlock { 1 } else { 0 },
        operands: if from_vu {
            vec![dst_gpr(RT_FIELD), src_vf(FS_FIELD)]
        } else {
            vec![src_gpr(RT_FIELD), dst_vf(FS_FIELD)]
        },
    }
}

fn dest() -> OperandInfo {
    OperandInfo {
        kind: OperandKind::Immediate(ImmediateKind::LaneMask),
        field: COP2_DEST_FIELD,
    }
}

fn bc() -> OperandInfo {
    OperandInfo {
        kind: OperandKind::Immediate(ImmediateKind::Lane),
        field: COP2_BC_FIELD,
    }
}

fn fsf() -> OperandInfo {
    OperandInfo {
        kind: OperandKind::Immediate(ImmediateKind::Lane),
        field: COP2_FSF_FIELD,
    }
}

fn ftf() -> OperandInfo {
    OperandInfo {
        kind: OperandKind::Immediate(ImmediateKind::Lane),
        field: COP2_FTF_FIELD,
    }
}

const CO_BIT: usize = 25;

const COP2_156_MASK: u32 = mask(&OP_FIELD) | (1 << CO_BIT) | mask(&COP2_156_FIELD);
const COP2_34_MASK: u32 = mask(&OP_FIELD) | (1 << CO_BIT) | mask(&COP2_34_FIELD);
const COP2_2_MASK: u32 = mask(&OP_FIELD) | (1 << CO_BIT) | mask(&COP2_2_FIELD);
const COP2_0_MASK: u32 = mask(&OP_FIELD) | (1 << CO_BIT) | mask(&COP2_0_FIELD);

fn encode_c2_156_op(op: MacF156Op) -> u32 {
    encode(&OP_FIELD, Op::Cop2 as u32) | (1 << CO_BIT) | encode(&COP2_156_FIELD, op as u32)
}

fn encode_c2_34_op(op: MacF34Op) -> u32 {
    encode(&OP_FIELD, Op::Cop2 as u32) | (1 << CO_BIT) | encode(&COP2_34_FIELD, op as u32)
}

fn encode_c2_2_op(op: MacF2Op) -> u32 {
    encode(&OP_FIELD, Op::Cop2 as u32) | (1 << CO_BIT) | encode(&COP2_2_FIELD, op as u32)
}

fn encode_c2_0_op(op: MacF0Op) -> u32 {
    encode(&OP_FIELD, Op::Cop2 as u32) | (1 << CO_BIT) | encode(&COP2_0_FIELD, op as u32)
}

fn c2_34d_dft_sfs(mips_name: &'static str, op: MacF34Op) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: COP2_34_MASK,
        encoding: encode_c2_34_op(op),
        operands: vec![dest(), dst_vf(FT_FIELD), src_vf(FS_FIELD)],
    }
}

fn c2_34d_da_sfs_fix(mips_name: &'static str, op: MacF34Op, f: FixedKind) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: COP2_34_MASK | mask(&FT_FIELD),
        encoding: encode_c2_34_op(op),
        operands: vec![dest(), fixed(FixedKind::Acc), src_vf(FS_FIELD), fixed(f)],
    }
}

fn c2_2d_da_sfs_bsft(mips_name: &'static str, op: MacF2Op) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: COP2_2_MASK,
        encoding: encode_c2_2_op(op),
        operands: vec![
            bc(),
            dest(),
            fixed(FixedKind::Acc),
            src_vf(FS_FIELD),
            src_vf(FT_FIELD),
        ],
    }
}

fn c2_34d_da_sfs_i(mips_name: &'static str, op: MacF34Op) -> OpcodeInfo {
    c2_34d_da_sfs_fix(mips_name, op, FixedKind::I)
}

fn c2_34d_da_sfs_q(mips_name: &'static str, op: MacF34Op) -> OpcodeInfo {
    c2_34d_da_sfs_fix(mips_name, op, FixedKind::Q)
}

fn c2_156d_dfd_sfs_sft(mips_name: &'static str, op: MacF156Op) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: COP2_156_MASK,
        encoding: encode_c2_156_op(op),
        operands: vec![dest(), dst_vf(FD_FIELD), src_vf(FS_FIELD), src_vf(FT_FIELD)],
    }
}

fn c2_156_did_sis_sit(mips_name: &'static str, op: MacF156Op) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: COP2_156_MASK | mask(&COP2_DEST_FIELD),
        encoding: encode_c2_156_op(op),
        operands: vec![dst_vi(FD_FIELD), src_vi(FS_FIELD), src_vi(FT_FIELD)],
    }
}

fn c2_156_dit_sis_i5(mips_name: &'static str, op: MacF156Op) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: COP2_156_MASK | mask(&COP2_DEST_FIELD),
        encoding: encode_c2_156_op(op),
        operands: vec![
            dst_vi(FT_FIELD),
            src_vi(FS_FIELD),
            OperandInfo {
                kind: OperandKind::Immediate(ImmediateKind::I5),
                field: FD_FIELD,
            },
        ],
    }
}

fn c2_156d_dfd_sfs_fix(mips_name: &'static str, op: MacF156Op, t: FixedKind) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: COP2_156_MASK | mask(&FT_FIELD),
        encoding: encode_c2_156_op(op),
        operands: vec![dest(), dst_vf(FD_FIELD), src_vf(FS_FIELD), fixed(t)],
    }
}

fn c2_34d_dacc_sfs_sft(mips_name: &'static str, op: MacF34Op) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: COP2_34_MASK,
        encoding: encode_c2_34_op(op),
        operands: vec![
            dest(),
            fixed(FixedKind::Acc),
            src_vf(FS_FIELD),
            src_vf(FT_FIELD),
        ],
    }
}

fn c2_0d_dfd_sfs_bsft(mips_name: &'static str, op: MacF0Op) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: COP2_0_MASK,
        encoding: encode_c2_0_op(op),
        operands: vec![
            bc(),
            dest(),
            dst_vf(FD_FIELD),
            src_vf(FS_FIELD),
            src_vf(FT_FIELD),
        ],
    }
}

fn c2_156d_dfd_sfs_i(mips_name: &'static str, op: MacF156Op) -> OpcodeInfo {
    c2_156d_dfd_sfs_fix(mips_name, op, FixedKind::I)
}

fn c2_156d_dfd_sfs_q(mips_name: &'static str, op: MacF156Op) -> OpcodeInfo {
    c2_156d_dfd_sfs_fix(mips_name, op, FixedKind::Q)
}

fn c2_34_dq_fsfs_fsft(mips_name: &'static str, op: MacF34Op) -> OpcodeInfo {
    OpcodeInfo {
        mips_name,
        encoding_mask: COP2_34_MASK,
        encoding: encode_c2_34_op(op),
        operands: vec![
            fixed(FixedKind::Q),
            src_vf(FS_FIELD),
            fsf(),
            src_vf(FT_FIELD),
            ftf(),
        ],
    }
}

struct DecodeEntry {
    op: Opcode,
    mask: u32,
    value: u32,
}

/// Decoder tree node - annoyingly there are overlapping encoding patterns
/// so a tree traversal like node = node.children[extract_bitfield(instr, node.field)]
/// can't work. (eg: one instruction can decode in two ways, but one is more desirable)
enum DecodeNode {
    /// Not a valid instruction
    Invalid,
    /// Decoded to a single possible opcode
    Op(Opcode),
    /// Access the value of field and use this as an index into children
    Child {
        field: Bitfield,
        children: Vec<DecodeNode>,
    },
    /// Multiple possible encoding exist, try them in order.
    Bucket(Vec<DecodeEntry>),
}

fn make_invalid_list(field: &Bitfield) -> Vec<DecodeNode> {
    (0..(1 << field.length))
        .map(|_| DecodeNode::Invalid)
        .collect()
}

fn make_invalid_child(field: &Bitfield) -> DecodeNode {
    DecodeNode::Child {
        field: *field,
        children: make_invalid_list(field),
    }
}

/// Initialize the decoding tree. This doesn't populate any opcodes yet, just
/// sets up the tree structure so opcodes can later be added.
fn make_decode() -> DecodeNode {
    let mut op_list = make_invalid_list(&OP_FIELD);
    let mut special_list = make_invalid_list(&SPECIAL_OP_FIELD);
    let mut mmi_list = make_invalid_list(&SPECIAL_OP_FIELD);
    let mut cop0_list = make_invalid_list(&RS_FIELD);
    let mut cop1_list = make_invalid_list(&RS_FIELD);

    special_list[SpOp::Sync as usize] = make_invalid_child(&SA_FIELD);
    mmi_list[MmiOp::Mmi0 as usize] = make_invalid_child(&SA_FIELD);
    mmi_list[MmiOp::Mmi1 as usize] = make_invalid_child(&SA_FIELD);
    mmi_list[MmiOp::Mmi2 as usize] = make_invalid_child(&SA_FIELD);
    mmi_list[MmiOp::Mmi3 as usize] = make_invalid_child(&SA_FIELD);
    mmi_list[MmiOp::Pmfhl as usize] = make_invalid_child(&SA_FIELD);
    cop0_list[CopOp::Bc as usize] = make_invalid_child(&RT_FIELD);
    cop0_list[CopOp::CS as usize] = make_invalid_child(&SPECIAL_OP_FIELD);
    // These Mt/Mf have overlapping encodings.
    cop0_list[CopOp::Mf as usize] = DecodeNode::Bucket(vec![]);
    cop0_list[CopOp::Mt as usize] = DecodeNode::Bucket(vec![]);
    cop1_list[CopOp::CS as usize] = make_invalid_child(&SPECIAL_OP_FIELD);
    cop1_list[CopOp::Bc as usize] = make_invalid_child(&RT_FIELD);
    op_list[Op::Regimm as usize] = make_invalid_child(&RI_OP_FIELD);
    op_list[Op::Cache as usize] = make_invalid_child(&RT_FIELD);

    op_list[Op::Special as usize] = DecodeNode::Child {
        field: SPECIAL_OP_FIELD,
        children: special_list,
    };

    op_list[Op::Mmi as usize] = DecodeNode::Child {
        field: SPECIAL_OP_FIELD,
        children: mmi_list,
    };

    op_list[Op::Cop0 as usize] = DecodeNode::Child {
        field: COP_OP_FIELD,
        children: cop0_list,
    };

    op_list[Op::Cop1 as usize] = DecodeNode::Child {
        field: COP_OP_FIELD,
        children: cop1_list,
    };

    // TODO: these VU0 macro-mode ops could probably be made to
    // work with some artificial categories added, but for now just
    // being lazy and using a bucket for all of them.
    op_list[Op::Cop2 as usize] = DecodeNode::Bucket(vec![]);

    DecodeNode::Child {
        field: OP_FIELD,
        children: op_list,
    }
}

/// Sort by buckets so the more specific entries appear first.
fn sort_buckets(decode: &mut DecodeNode) {
    match decode {
        DecodeNode::Child { children, .. } => {
            for child in children.iter_mut() {
                sort_buckets(child);
            }
        }
        DecodeNode::Bucket(bucket) => {
            bucket.sort_by_key(|a| a.mask.count_zeros());
        }
        _ => (),
    }
}

/// Add a decoder table entry for the given opcode.
fn add_decode(decode: &mut DecodeNode, op: Opcode, info: &OpcodeInfo) {
    match decode {
        DecodeNode::Invalid => *decode = DecodeNode::Op(op),
        DecodeNode::Op(existing_op) => {
            panic!("Error in encoding for {:?}, ambiguous with {:?}", op, existing_op);
        }
        DecodeNode::Child { field, children } => {
            let tree_mask = mask(&field);
            if (tree_mask & info.encoding_mask) != tree_mask {
                panic!(
                    "Error in encoding for {:?}, tree mask 0x{:x} instr mask 0x{:x}",
                    op, tree_mask, info.encoding_mask
                );
            }
            let child_index = (tree_mask & info.encoding) >> field.offset;
            add_decode(&mut children[child_index as usize], op, info);
        }
        DecodeNode::Bucket(bucket) => {
            for entry in bucket.iter() {
                let shared = entry.mask & info.encoding_mask;
                if (entry.value & shared) != (info.encoding & shared) {
                    continue; // ok -- shared encoding bits differ
                }

                let old_more_specific = entry.mask != shared && info.encoding_mask == shared;
                let new_more_specific = info.encoding_mask != shared && entry.mask == shared;
                if !old_more_specific && !new_more_specific {
                    panic!(
                        "Error in encoding for {:?}. Overlaps encoding of {:?},
                         but neither is more specific than the other",
                        op, entry.op
                    );
                }
            }
            bucket.push(DecodeEntry {
                op,
                mask: info.encoding_mask,
                value: info.encoding,
            });
        }
    }
}

impl DecodeNode {
    fn lookup(&self, instr: u32) -> Option<Opcode> {
        match self {
            Self::Invalid => None,
            Self::Op(op) => Some(*op),
            Self::Child { field, children } => {
                children[decode(instr, field) as usize].lookup(instr)
            }
            Self::Bucket(entries) => entries
                .iter()
                .find(|e| (instr & e.mask) == e.value)
                .map(|e| e.op),
        }
    }
}

pub struct OpcodeTable {
    ops: Vec<OpcodeInfo>,
    decode: DecodeNode,
    name_to_op: BTreeMap<String, usize>,
}

fn verify_encoding(op: &OpcodeInfo) {
    let mut bits: u32 = op.encoding_mask;
    for operand in &op.operands {
        let field = mask(&operand.field);
        if (op.encoding_mask & field) != 0 {
            eprintln!(
                "Error in opcode definition {}: operand {:?} overlaps the encoding",
                op.mips_name, operand
            );
            panic!();
        }
        if (bits & field) != 0 {
            eprintln!(
                "Error in opcode definition {}: operand {:?} overlaps another operand",
                op.mips_name, operand
            );
            panic!();
        }
        bits |= field;
    }

    if bits != 0xffffffff {
        eprintln!(
            "Error in opcode definition {}: not all bits specified 0x{:x}",
            op.mips_name, bits
        );
        panic!();
    }
}

impl OperandInfo {
    fn encode_operand(&self, operand: &Operand) -> Option<u32> {
        use ImmediateKind as K;
        use Operand::Immediate as Imm;
        use OperandKind::Immediate as Kind;

        let bits = match (&self.kind, operand) {
            (OperandKind::Register { kind: RegKind::Gpr, .. }, Operand::Register(Register::Gpr(r))) => {
                u32::from(r.index())
            }
            (OperandKind::Register { kind: RegKind::Fpr, .. }, Operand::Register(Register::Fpr(r))) => {
                u32::from(r.index())
            }
            (OperandKind::Register { kind: RegKind::Pc, .. }, Operand::Register(Register::Pc(r))) => {
                u32::from(r.0)
            }
            (OperandKind::Register { kind: RegKind::Cop0, .. }, Operand::Register(Register::Cop0(r))) => {
                u32::from(r.0)
            }
            (OperandKind::Register { kind: RegKind::Vf, .. }, Operand::Register(Register::Vf(r))) => {
                u32::from(r.0)
            }
            (OperandKind::Register { kind: RegKind::Vi, .. }, Operand::Register(Register::Vi(r))) => {
                u32::from(r.0)
            }
            (OperandKind::Fixed(expected), Operand::Fixed(actual)) if expected == actual => 0,
            (Kind(K::Lane), Imm(Immediate::Lane(lane))) => match lane {
                Lane::X => 0,
                Lane::Y => 1,
                Lane::Z => 2,
                Lane::W => 3,
            },
            (Kind(K::LaneMask), Imm(Immediate::LaneMask { x, y, z, w })) => {
                (u32::from(*x) << 3) | (u32::from(*y) << 2) | (u32::from(*z) << 1) | u32::from(*w)
            }
            (Kind(K::I5), Imm(Immediate::I5(n))) if (-16..16).contains(n) => (*n as u32) & 31,
            (Kind(K::U15), Imm(Immediate::U15(n))) if *n < 1 << 15 => u32::from(*n),
            (Kind(K::U20), Imm(Immediate::U20(n))) if *n < 1 << 20 => *n,
            (Kind(K::I16), Imm(Immediate::I16(n)))
            | (Kind(K::BranchTarget), Imm(Immediate::BranchTarget(n)))
            | (Kind(K::AddrOffsetI16), Imm(Immediate::AddrOffsetI16(n))) => u32::from(*n as u16),
            (Kind(K::ShiftAmount), Imm(Immediate::ShiftAmount(n))) if *n < 32 => u32::from(*n),
            (Kind(K::U16), Imm(Immediate::U16(n))) => u32::from(*n),
            _ => return None,
        };
        Some(encode(&self.field, bits))
    }
}

impl OpcodeTable {
    pub(crate) fn encode(&self, op: Opcode, operands: &[Operand]) -> Result<u32, String> {
        let info = self.info(op);
        if operands.len() != info.operands.len() {
            return Err(format!("wrong operand count for {}", info.mips_name));
        }
        let mut word = info.encoding;
        for (spec, operand) in info.operands.iter().zip(operands) {
            word |= spec.encode_operand(operand).ok_or_else(|| {
                format!(
                    "invalid or unsupported operand {operand} for {} ({:?})",
                    info.mips_name, spec.kind
                )
            })?;
        }
        Ok(word)
    }

    fn decode_op(&self, instr: u32) -> Result<Opcode, String> {
        let op = self
            .decode
            .lookup(instr)
            .ok_or_else(|| format!("Unknown instruction 0x{:x}", instr))?;
        let info = self.info(op);

        if info.encoding != (info.encoding_mask & instr) {
            Err(format!(
                "Invalid encoding for {}: 0x{:x} (encoding 0x{:x}, masked 0x{:x}, bad 0x{:x}",
                info.mips_name,
                instr,
                info.encoding,
                (info.encoding_mask & instr),
                info.encoding ^ (info.encoding_mask & instr)
            ))
        } else {
            Ok(op)
        }
    }

    fn decode_immediate(&self, value: u32, info: &ImmediateKind) -> Result<Immediate, String> {
        match info {
            ImmediateKind::I5 => Ok(Immediate::I5((value as i8) << 3 >> 3)),
            ImmediateKind::I16 => Ok(Immediate::I16(value as i16)),
            ImmediateKind::AddrOffsetI16 => Ok(Immediate::AddrOffsetI16(value as i16)),
            ImmediateKind::U16 => Ok(Immediate::U16(value as u16)),
            ImmediateKind::U15 => Ok(Immediate::U15(value as u16)),
            ImmediateKind::ShiftAmount => Ok(Immediate::ShiftAmount(value as u8)),
            ImmediateKind::BranchTarget => Ok(Immediate::BranchTarget(value as i16)),
            ImmediateKind::LaneMask => Ok(Immediate::LaneMask {
                x: (value & 8) != 0,
                y: (value & 4) != 0,
                z: (value & 2) != 0,
                w: (value & 1) != 0,
            }),
            ImmediateKind::Lane => Ok(Immediate::Lane(match value {
                0 => Lane::X,
                1 => Lane::Y,
                2 => Lane::Z,
                3 => Lane::W,
                _ => panic!(),
            })),
            ImmediateKind::U20 => Ok(Immediate::U20(value as u32)),
            _ => Err(format!("nyi {:?}", info)),
        }
    }

    fn decode_register(&self, value: u32, info: &RegKind) -> Result<Register, String> {
        let value = value as usize;
        Ok(match info {
            RegKind::Cop0 => Register::Cop0(Cop0Reg::from_index(value)?),
            RegKind::Fpc => Register::Fpc(FpcReg::from_index(value)?),
            RegKind::Gpr => Register::Gpr(Gpr::from_index(value)?),
            RegKind::Fpr => Register::Fpr(Fpr::from_index(value)?),
            RegKind::Pc => Register::Pc(PcReg::from_index(value)?),
            RegKind::Vf => Register::Vf(VfReg::from_index(value)?),
            RegKind::Vi => Register::Vi(ViReg::from_index(value)?),
        })
    }

    fn decode_operand(&self, instr: u32, info: &OperandInfo) -> Result<Operand, String> {
        let value = decode(instr, &info.field);
        match &info.kind {
            OperandKind::Fixed(f) => {
                assert!(info.field.length == 0);
                Ok(Operand::Fixed(*f))
            }
            OperandKind::Immediate(kind) => {
                Ok(Operand::Immediate(self.decode_immediate(value, kind)?))
            }
            OperandKind::Register { kind, .. } => {
                Ok(Operand::Register(self.decode_register(value, kind)?))
            }
        }
    }

    pub fn decode(&self, instr: u32) -> Result<Instruction, String> {
        let op = self.decode_op(instr)?;
        let info = self.info(op);

        Ok(Instruction {
            opcode: op,
            operands: info
                .operands
                .iter()
                .map(|x| self.decode_operand(instr, x))
                .collect::<Result<Vec<_>, _>>()?,
        })
    }

    pub fn disasm_instr(&self, instr: &Instruction) -> String {
        self.disasm_with_printer(&instr, |op| op.to_string())
    }

    pub fn disasm(&self, word: u32) -> Result<String, String> {
        Ok(self.disasm_instr(&self.decode(word)?))
    }

    pub fn disasm_with_printer(
        &self,
        instr: &Instruction,
        printer: impl Fn(&Operand) -> String,
    ) -> String {
        let mut ret = String::new();
        let mut first = true;
        let mut base = false;
        let info = self.info(instr.opcode);

        write!(&mut ret, "{}", info.mips_name).unwrap();

        for operand in &instr.operands {
            if base {
                ret.push('(');
            } else {
                if first {
                    first = false;
                } else {
                    ret.push(',');
                }
                ret.push(' ');
            }

            ret.push_str(&printer(operand).to_string());

            if matches!(operand, Operand::Immediate(Immediate::AddrOffsetI16(_))) {
                base = true;
            } else {
                if base {
                    base = false;
                    ret.push(')');
                }
            }
        }

        ret
    }

    pub fn info(&self, op: Opcode) -> &OpcodeInfo {
        &self.ops[op as usize]
    }

    pub fn info_by_name(&self, name: &str) -> Option<&OpcodeInfo> {
        self.name_to_op.get(name).map(|i| &self.ops[*i])
    }

    pub fn new() -> Self {
        let mut ops: Vec<OpcodeInfo> = Vec::new();
        let mut dec = make_decode();

        let mut def = |op: Opcode, info: OpcodeInfo| {
            assert!(ops.len() == op as usize);
            add_decode(&mut dec, op, &info);
            ops.push(info);
        };

        def(Opcode::Add, drd_srs_srt_s("add", SpOp::Add));
        def(Opcode::Addi, drt_srs_i16("addi", Op::Addi));
        def(Opcode::Addiu, drt_srs_i16("addiu", Op::Addiu));
        def(Opcode::Addu, drd_srs_srt_s("addu", SpOp::Addu));
        def(Opcode::And, drd_srs_srt_s("and", SpOp::And));
        def(Opcode::Andi, drt_srs_u16("andi", Op::Andi));

        def(Opcode::Beq, branch_rs_rt("beq", Op::Beq));
        def(Opcode::Beql, branch_rs_rt("beql", Op::Beql));
        def(Opcode::Bgez, branch_ri_rs("bgez", RiOp::Bgez));
        def(Opcode::Bgezal, branch_ri_rs("bgezal", RiOp::Bgezal));
        def(Opcode::Bgezall, branch_ri_rs("bgezall", RiOp::Bgezall));
        def(Opcode::Bgezl, branch_ri_rs("bgezl", RiOp::Bgezl));
        def(Opcode::Bgtz, branch_rs("bgtz", Op::Bgtz));
        def(Opcode::Bgtzl, branch_rs("bgtzl", Op::Bgtzl));
        def(Opcode::Blez, branch_rs("blez", Op::Blez));
        def(Opcode::Blezl, branch_rs("blezl", Op::Blezl));
        def(Opcode::Bltz, branch_ri_rs("bltz", RiOp::Bltz));
        def(Opcode::Bltzal, branch_ri_rs("bltzal", RiOp::Bltzal));
        def(Opcode::Bltzall, branch_ri_rs("bltzall", RiOp::Bltzall));
        def(Opcode::Bltzl, branch_ri_rs("bltzl", RiOp::Bltzl));
        def(Opcode::Bne, branch_rs_rt("bne", Op::Bne));
        def(Opcode::Bnel, branch_rs_rt("bnel", Op::Bnel));
        def(Opcode::Break, u20("break", SpOp::Break));

        def(Opcode::Dadd, drd_srs_srt_s("dadd", SpOp::Dadd));
        def(Opcode::Daddi, drt_srs_i16("daddi", Op::Daddi));
        def(Opcode::Daddiu, drt_srs_i16("daddiu", Op::Daddiu));
        def(Opcode::Daddu, drd_srs_srt_s("daddu", SpOp::Daddu));
        def(Opcode::Div, srs_srt_s("div", SpOp::Div));
        def(Opcode::Divu, srs_srt_s("divu", SpOp::Divu));
        def(Opcode::Dsll, drd_srt_sa_s("dsll", SpOp::Dsll));
        def(Opcode::Dsll32, drd_srt_sa_s("dsll32", SpOp::Dsll32));
        def(Opcode::Dsllv, drd_srt_srs_s("dsllv", SpOp::Dsllv));
        def(Opcode::Dsra, drd_srt_sa_s("dsra", SpOp::Dsra));
        def(Opcode::Dsra32, drd_srt_sa_s("dsra32", SpOp::Dsra32));
        def(Opcode::Dsrav, drd_srt_srs_s("dsrav", SpOp::Dsrav));
        def(Opcode::Dsrl, drd_srt_sa_s("dsrl", SpOp::Dsrl));
        def(Opcode::Dsrl32, drd_srt_sa_s("dsrl32", SpOp::Dsrl32));
        def(Opcode::Dsrlv, drd_srt_srs_s("dsrlv", SpOp::Dsrlv));
        def(Opcode::Dsub, drd_srs_srt_s("dsub", SpOp::Dsub));
        def(Opcode::Dsubu, drd_srs_srt_s("dsubu", SpOp::Dsubu));

        def(Opcode::J, jump_addr("j", Op::J));
        def(Opcode::Jal, jump_addr("jal", Op::Jal));
        def(Opcode::Jalr, drd_srs_s("jalr", SpOp::Jalr));
        def(Opcode::Jr, srs_s("jr", SpOp::Jr));

        def(Opcode::Lb, drt_ai16_srs("lb", Op::Lb));
        def(Opcode::Lbu, drt_ai16_srs("lbu", Op::Lbu));
        def(Opcode::Ld, drt_ai16_srs("ld", Op::Ld));
        def(Opcode::Ldl, drt_ai16_srs("ldl", Op::Ldl));
        def(Opcode::Ldr, drt_ai16_srs("ldr", Op::Ldr));
        def(Opcode::Lh, drt_ai16_srs("lh", Op::Lh));
        def(Opcode::Lhu, drt_ai16_srs("lhu", Op::Lhu));
        def(Opcode::Lui, drt_i16("lui", Op::Lui));
        def(Opcode::Lw, drt_ai16_srs("lw", Op::Lw));
        def(Opcode::Lwl, drt_ai16_srs("lwl", Op::Lwl));
        def(Opcode::Lwr, drt_ai16_srs("lwr", Op::Lwr));
        def(Opcode::Lwu, drt_ai16_srs("lwu", Op::Lwu));

        def(Opcode::Mfhi, drd_s("mfhi", SpOp::Mfhi));
        def(Opcode::Mflo, drd_s("mflo", SpOp::Mflo));
        def(Opcode::Movn, dsrd_srs_srt_sp("movn", SpOp::Movn));
        def(Opcode::Movz, dsrd_srs_srt_sp("movz", SpOp::Movz));
        def(Opcode::Mthi, srs_s("mthi", SpOp::Mthi));
        def(Opcode::Mtlo, srs_s("mtlo", SpOp::Mtlo));
        // def(Opcode::Mult, srs_srt_sp("mult", SpOp::Mult));
        // def(Opcode::Multu, srs_srt_sp("multu", SpOp::Multu));

        def(Opcode::Nor, drd_srs_srt_s("nor", SpOp::Nor));

        def(Opcode::Or, drd_srs_srt_s("or", SpOp::Or));
        def(Opcode::Ori, drt_srs_u16("ori", Op::Ori));

        // technically there's a "hint" field, but the manually says it should always be 0.
        def(Opcode::Pref, srs_i16("pref", Op::Pref));

        def(Opcode::Sb, srt_ai16_srs("sb", Op::Sb));
        def(Opcode::Sd, srt_ai16_srs("sd", Op::Sd));
        def(Opcode::Sdl, srt_ai16_srs("sdl", Op::Sdl));
        def(Opcode::Sdr, srt_ai16_srs("sdr", Op::Sdr));
        def(Opcode::Sh, srt_ai16_srs("sh", Op::Sh));
        def(Opcode::Sll, drd_srt_sa_s("sll", SpOp::Sll));
        def(Opcode::Sllv, drd_srt_srs_s("sllv", SpOp::Sllv));
        def(Opcode::Slt, drd_srs_srt_s("slt", SpOp::Slt));
        def(Opcode::Slti, drt_srs_i16("slti", Op::Slti));
        def(Opcode::Sltiu, drt_srs_i16("sltiu", Op::Sltiu));
        def(Opcode::Sltu, drd_srs_srt_s("sltu", SpOp::Sltu));
        def(Opcode::Sra, drd_srt_sa_s("sra", SpOp::Sra));
        def(Opcode::Srav, drd_srt_srs_s("srav", SpOp::Srav));
        def(Opcode::Srl, drd_srt_sa_s("srl", SpOp::Srl));
        def(Opcode::Srlv, drd_srt_srs_s("srlv", SpOp::Srlv));
        def(Opcode::Sub, drd_srs_srt_s("sub", SpOp::Sub));
        def(Opcode::Subu, drd_srs_srt_s("subu", SpOp::Subu));
        def(Opcode::Sw, srt_ai16_srs("sw", Op::Sw));
        def(Opcode::Swl, srt_ai16_srs("swl", Op::Swl));
        def(Opcode::Swr, srt_ai16_srs("swr", Op::Swr));
        def(Opcode::Syncl, fixed_op("sync.l", encode(&SPECIAL_OP_FIELD, SpOp::Sync as u32)));
        def(
            Opcode::Syncp,
            fixed_op(
                "sync.p",
                encode(&SPECIAL_OP_FIELD, SpOp::Sync as u32) | encode(&SA_FIELD, 0b10000),
            ),
        );
        def(Opcode::Syscall, u20("syscall", SpOp::Syscall));

        def(Opcode::Teq, srs_srt_s("teq", SpOp::Teq));
        def(Opcode::Teqi, srs_i16_ri("teqi", RiOp::Teqi));
        def(Opcode::Tge, srs_srt_s("tge", SpOp::Tge));
        def(Opcode::Tgei, srs_i16_ri("tgei", RiOp::Tgei));
        def(Opcode::Tgeiu, srs_i16_ri("tgeiu", RiOp::Tgeiu));
        def(Opcode::Tgeu, srs_srt_s("tgeu", SpOp::Tgeu));
        def(Opcode::Tlt, srs_srt_s("tlt", SpOp::Tlt));
        def(Opcode::Tlti, srs_i16_ri("tlti", RiOp::Tlti));
        def(Opcode::Tltiu, srs_i16_ri("tltiu", RiOp::Tltiu));
        def(Opcode::Tltu, srs_srt_s("tltu", SpOp::Tltu));
        def(Opcode::Tne, srs_srt_s("tne", SpOp::Tne));
        def(Opcode::Tnei, srs_i16_ri("tnei", RiOp::Tnei));

        def(Opcode::Xor, drd_srs_srt_s("xor", SpOp::Xor));
        def(Opcode::Xori, drt_srs_u16("xori", Op::Xori));

        def(Opcode::Div1, srs_srt_m("div1", MmiOp::Div1));
        def(Opcode::Divu1, srs_srt_m("divu1", MmiOp::Divu1));

        def(Opcode::Lq, drt_ai16_srs("lq", Op::Lq));

        def(Opcode::Madd, drd_srs_srt_m("madd", MmiOp::Madd));
        def(Opcode::Madd1, drd_srs_srt_m("madd1", MmiOp::Madd1));
        def(Opcode::Maddu, drd_srs_srt_m("maddu", MmiOp::Maddu));
        def(Opcode::Maddu1, drd_srs_srt_m("maddu1", MmiOp::Maddu1));
        def(Opcode::Mfhi1, drd_m("mfhi1", MmiOp::Mfhi1, 0));
        def(Opcode::Mflo1, drd_m("mflo1", MmiOp::Mflo1, 0));
        def(Opcode::Mfsa, drd_s("mfsa", SpOp::Mfsa));
        def(Opcode::Mthi1, srs_m("mthi1", MmiOp::Mthi1));
        def(Opcode::Mtlo1, srs_m("mtlo1", MmiOp::Mtlo1));
        def(Opcode::Mtsa, srs_s("mtsa", SpOp::Mtsa));
        def(Opcode::Mtsab, srs_i16_ri("mtsab", RiOp::Mtsab));
        def(Opcode::Mtsah, srs_i16_ri("mtsah", RiOp::Mtsah));
        def(Opcode::Mult, drd_srs_srt_s("mult", SpOp::Mult));
        def(Opcode::Mult1, drd_srs_srt_m("mult1", MmiOp::Mult1));
        def(Opcode::Multu, drd_srs_srt_s("multu", SpOp::Multu));
        def(Opcode::Multu1, drd_srs_srt_m("multu1", MmiOp::Multu1));

        def(Opcode::Pabsh, drd_srt_m1("pabsh", Mmi1Op::Pabsh));
        def(Opcode::Pabsw, drd_srt_m1("pabsw", Mmi1Op::Pabsw));
        def(Opcode::Paddb, drd_srs_srt_m0("paddb", Mmi0Op::Paddb));
        def(Opcode::Paddh, drd_srs_srt_m0("paddh", Mmi0Op::Paddh));
        def(Opcode::Paddsb, drd_srs_srt_m0("paddsb", Mmi0Op::Paddsb));
        def(Opcode::Paddsh, drd_srs_srt_m0("paddsh", Mmi0Op::Paddsh));
        def(Opcode::Paddsw, drd_srs_srt_m0("paddsw", Mmi0Op::Paddsw));
        def(Opcode::Paddub, drd_srs_srt_m1("paddub", Mmi1Op::Paddub));
        def(Opcode::Padduh, drd_srs_srt_m1("padduh", Mmi1Op::Padduh));
        def(Opcode::Padduw, drd_srs_srt_m1("padduw", Mmi1Op::Padduw));
        def(Opcode::Paddw, drd_srs_srt_m0("paddw", Mmi0Op::Paddw));
        def(Opcode::Padsbh, drd_srs_srt_m1("padsbh", Mmi1Op::Padsbh));
        def(Opcode::Pand, drd_srs_srt_m2("pand", Mmi2Op::Pand));

        def(Opcode::Pceqb, drd_srs_srt_m1("pceqb", Mmi1Op::Pceqb));
        def(Opcode::Pceqh, drd_srs_srt_m1("pceqh", Mmi1Op::Pceqh));
        def(Opcode::Pceqw, drd_srs_srt_m1("pceqw", Mmi1Op::Pceqw));
        def(Opcode::Pcgtb, drd_srs_srt_m0("pcgtb", Mmi0Op::Pcgtb));
        def(Opcode::Pcgth, drd_srs_srt_m0("pcgth", Mmi0Op::Pcgth));
        def(Opcode::Pcgtw, drd_srs_srt_m0("pcgtw", Mmi0Op::Pcgtw));
        def(Opcode::Pcpyh, drd_srt_m3("pcpyh", Mmi3Op::Pcpyh));
        def(Opcode::Pcpyld, drd_srs_srt_m2("pcpyld", Mmi2Op::Pcpyld));
        def(Opcode::Pcpyud, drd_srs_srt_m3("pcpyud", Mmi3Op::Pcpyud));

        def(Opcode::Pdivbw, srs_srt_m2("pdivbw", Mmi2Op::Pdivbw));
        def(Opcode::Pdivuw, srs_srt_m3("pdivuw", Mmi3Op::Pdivuw));
        def(Opcode::Pdivw, srs_srt_m2("pdivw", Mmi2Op::Pdivw));

        def(Opcode::Pexch, drd_srt_m3("pexch", Mmi3Op::Pexch));
        def(Opcode::Pexcw, drd_srt_m3("pexcw", Mmi3Op::Pexcw));
        def(Opcode::Pexeh, drd_srt_m2("pexeh", Mmi2Op::Pexeh));
        def(Opcode::Pexew, drd_srt_m2("pexew", Mmi2Op::Pexew));
        def(Opcode::Pext5, drd_srt_m0("pext5", Mmi0Op::Pext5));
        def(Opcode::Pextlb, drd_srs_srt_m0("pextlb", Mmi0Op::Pextlb));
        def(Opcode::Pextlh, drd_srs_srt_m0("pextlh", Mmi0Op::Pextlh));
        def(Opcode::Pextlw, drd_srs_srt_m0("pextlw", Mmi0Op::Pextlw));
        def(Opcode::Pextub, drd_srs_srt_m1("pextub", Mmi1Op::Pextub));
        def(Opcode::Pextuh, drd_srs_srt_m1("pextuh", Mmi1Op::Pextuh));
        def(Opcode::Pextuw, drd_srs_srt_m1("pextuw", Mmi1Op::Pextuw));

        def(Opcode::Phmadh, drd_srs_srt_m2("phmadh", Mmi2Op::Phmadh));
        def(Opcode::Phmsbh, drd_srs_srt_m2("phmsbh", Mmi2Op::Phmsbh));
        def(Opcode::Pinteh, drd_srs_srt_m3("pinteh", Mmi3Op::Pinteh));
        def(Opcode::Pinth, drd_srs_srt_m2("pinth", Mmi2Op::Pinth));
        def(Opcode::Plzcw, drd_srs_m("plzcw", MmiOp::Plzcw));

        def(Opcode::Pmaddh, drd_srs_srt_m2("pmaddh", Mmi2Op::Pmaddh));
        def(Opcode::Pmadduw, drd_srs_srt_m3("pmadduw", Mmi3Op::Pmadduw));
        def(Opcode::Pmaddw, drd_srs_srt_m2("pmaddw", Mmi2Op::Pmaddw));
        def(Opcode::Pmaxh, drd_srs_srt_m0("pmaxh", Mmi0Op::Pmaxh));
        def(Opcode::Pmaxw, drd_srs_srt_m0("pmaxw", Mmi0Op::Pmaxw));
        def(Opcode::Pmfhi, drd_m2("pmfhi", Mmi2Op::Pmfhi));
        def(Opcode::PmfhlLh, drd_pmfhl("pmfhl.lh", 0b00011));
        def(Opcode::PmfhlLw, drd_pmfhl("pmfhl.lw", 0b00000));
        def(Opcode::PmfhlSh, drd_pmfhl("pmfhl.sh", 0b00100));
        def(Opcode::PmfhlSlw, drd_pmfhl("pmfhl.slw", 0b00010));
        def(Opcode::PmfhlUw, drd_pmfhl("pmfhl.uw", 0b00001));
        def(Opcode::Pmflo, drd_m2("pmflo", Mmi2Op::Pmflo));
        def(Opcode::Pminh, drd_srs_srt_m1("pminh", Mmi1Op::Pminh));
        def(Opcode::Pminw, drd_srs_srt_m1("pminw", Mmi1Op::Pminw));
        def(Opcode::Pmsubh, drd_srs_srt_m2("pmsubh", Mmi2Op::Pmsubh));
        def(Opcode::Pmsubw, drd_srs_srt_m2("pmsubw", Mmi2Op::Pmsubw));
        def(Opcode::Pmthi, srs_m3("pmthi", Mmi3Op::Pmthi));
        def(Opcode::PmthlLw, srs_pmthl("pmthl.lw", 0b00000));
        def(Opcode::Pmtlo, srs_m3("pmtlo", Mmi3Op::Pmtlo));
        def(Opcode::Pmulth, drd_srs_srt_m2("pmulth", Mmi2Op::Pmulth));
        def(Opcode::Pmultuw, drd_srs_srt_m3("pmultuw", Mmi3Op::Pmultuw));
        def(Opcode::Pmultw, drd_srs_srt_m2("pmultw", Mmi2Op::Pmultw));
        def(Opcode::Pnor, drd_srs_srt_m3("pnor", Mmi3Op::Pnor));
        def(Opcode::Por, drd_srs_srt_m3("por", Mmi3Op::Por));
        def(Opcode::Ppac5, drd_srt_m0("ppac5", Mmi0Op::Ppac5));
        def(Opcode::Ppacb, drd_srs_srt_m0("ppacb", Mmi0Op::Ppacb));
        def(Opcode::Ppach, drd_srs_srt_m0("ppach", Mmi0Op::Ppach));
        def(Opcode::Ppacw, drd_srt_m0("ppacw", Mmi0Op::Ppacw));
        def(Opcode::Prevh, drd_srt_m2("prevh", Mmi2Op::Prevh));
        def(Opcode::Prot3w, drd_srt_m2("prot3w", Mmi2Op::Prot3w));

        def(Opcode::Psllh, drd_srt_sa_m("psllh", MmiOp::Psllh));
        def(Opcode::Psllvw, drd_srt_srs_m2("psllvw", Mmi2Op::Psllvw));
        def(Opcode::Psllw, drd_srt_sa_m("psllw", MmiOp::Psllw));
        def(Opcode::Psrah, drd_srt_sa_m("psrah", MmiOp::Psrah));
        def(Opcode::Psravw, drd_srt_srs_m3("psravw", Mmi3Op::Psravw));
        def(Opcode::Psraw, drd_srt_sa_m("psraw", MmiOp::Psraw));
        def(Opcode::Psrlh, drd_srt_sa_m("psrlh", MmiOp::Psrlh));
        def(Opcode::Psrlvw, drd_srt_srs_m2("psrlvw", Mmi2Op::Psrlvw));
        def(Opcode::Psrlw, drd_srt_sa_m("psrlw", MmiOp::Psrlw));
        def(Opcode::Psubb, drd_srs_srt_m0("psubb", Mmi0Op::Psubb));
        def(Opcode::Psubh, drd_srs_srt_m0("psubh", Mmi0Op::Psubh));
        def(Opcode::Psubsb, drd_srs_srt_m0("psubsb", Mmi0Op::Psubsb));
        def(Opcode::Psubsh, drd_srs_srt_m0("psubsh", Mmi0Op::Psubsh));
        def(Opcode::Psubsw, drd_srs_srt_m0("psubsw", Mmi0Op::Psubsw));
        def(Opcode::Psubub, drd_srs_srt_m1("psubub", Mmi1Op::Psubub));
        def(Opcode::Psubuh, drd_srs_srt_m1("psubuh", Mmi1Op::Psubuh));
        def(Opcode::Psubuw, drd_srs_srt_m1("psubuw", Mmi1Op::Psubuw));
        def(Opcode::Psubw, drd_srs_srt_m0("psubw", Mmi0Op::Psubw));
        def(Opcode::Pxor, drd_srs_srt_m2("pxor", Mmi2Op::Pxor));
        def(Opcode::Qfsrv, drd_srs_srt_m1("qfsrv", Mmi1Op::Qfsrv));
        def(Opcode::Sq, srt_ai16_srs("sq", Op::Sq));

        def(Opcode::Bc0f, branch_cop("bc0f", Bc::Bcf, Op::Cop0));
        def(Opcode::Bc0fl, branch_cop("bc0fl", Bc::Bcfl, Op::Cop0));
        def(Opcode::Bc0t, branch_cop("bc0t", Bc::Bct, Op::Cop0));
        def(Opcode::Bc0tl, branch_cop("bc0tl", Bc::Bctl, Op::Cop0));
        def(Opcode::CacheBfh, cache("cache bfh", CacheOp::Bfh));
        def(Opcode::CacheBhinbt, cache("cache bhinbt", CacheOp::Bhinbt));
        def(Opcode::CacheBxlbt, cache("cache bxlbt", CacheOp::Bxlbt));
        def(Opcode::CacheBxsbt, cache("cache bxsbt", CacheOp::Bxsbt));
        def(Opcode::CacheDhin, cache("cache dhin", CacheOp::Dhin));
        def(Opcode::CacheDhwbin, cache("cache dhwbin", CacheOp::Dhwbin));
        def(Opcode::CacheDhwoin, cache("cache dhwoin", CacheOp::Dhwoin));
        def(Opcode::CacheDxin, cache("cache dxin", CacheOp::Dxin));
        def(Opcode::CacheDxldt, cache("cache dxldt", CacheOp::Dxldt));
        def(Opcode::CacheDxltg, cache("cache dxltg", CacheOp::Dxltg));
        def(Opcode::CacheDxsdt, cache("cache dxsdt", CacheOp::Dxsdt));
        def(Opcode::CacheDxstg, cache("cache dxstg", CacheOp::Dxstg));
        def(Opcode::CacheDxwbin, cache("cache dxwbin", CacheOp::Dxwbin));
        def(Opcode::CacheIfl, cache("cache ifl", CacheOp::Ifl));
        def(Opcode::CacheIhin, cache("cache ihin", CacheOp::Ihin));
        def(Opcode::CacheIxin, cache("cache ixin", CacheOp::Ixin));
        def(Opcode::CacheIxldt, cache("cache ixldt", CacheOp::Ixldt));
        def(Opcode::CacheIxltg, cache("cache ixltg", CacheOp::Ixltg));
        def(Opcode::CacheIxsdt, cache("cache ixsdt", CacheOp::Ixsdt));
        def(Opcode::CacheIxstg, cache("cache ixstg", CacheOp::Ixstg));

        def(Opcode::Di, co("di", CoOp::Di));
        def(Opcode::Ei, co("ei", CoOp::Ei));
        def(Opcode::Eret, co("eret", CoOp::Eret));

        def(Opcode::Mfbpc, mfc0_special("mfbpc", Cop0Special::Bpc));
        def(Opcode::Mfc0, mfc0("mfc0"));
        def(Opcode::Mfdab, mfc0_special("mfdab", Cop0Special::Dab));
        def(Opcode::Mfdabm, mfc0_special("mfdabm", Cop0Special::Dabm));
        def(Opcode::Mfdvb, mfc0_special("mfdvb", Cop0Special::Dvb));
        def(Opcode::Mfdvbm, mfc0_special("mfdvbm", Cop0Special::Dvbm));
        def(Opcode::Mfiab, mfc0_special("mfiab", Cop0Special::Iab));
        def(Opcode::Mfiabm, mfc0_special("mfiabm", Cop0Special::Iabm));

        def(
            Opcode::Mfpc,
            OpcodeInfo {
                mips_name: "mfpc",
                encoding_mask: (0xffffffff) ^ (0b111110 | (0b11111 << 16)),
                encoding: 0b01000000000000001100100000000001,
                operands: vec![
                    dst_gpr(RT_FIELD),
                    OperandInfo {
                        kind: OperandKind::Register {
                            kind: RegKind::Pc,
                            access: RegAccess::Read,
                        },
                        field: Bitfield {
                            offset: 1,
                            length: 5,
                        },
                    },
                ],
            },
        );

        def(
            Opcode::Mfps,
            OpcodeInfo {
                mips_name: "mfps",
                encoding_mask: (0xffffffff) ^ (0b11111 << 16),
                encoding: 0b01000000000000001100100000000000,
                operands: vec![dst_gpr(RT_FIELD)],
            },
        );

        def(Opcode::Mtbpc, mtc0_special("mtbpc", Cop0Special::Bpc));
        def(Opcode::Mtc0, mtc0("mtc0"));
        def(Opcode::Mtdab, mtc0_special("mtdab", Cop0Special::Dab));
        def(Opcode::Mtdabm, mtc0_special("mtdabm", Cop0Special::Dabm));
        def(Opcode::Mtdvb, mtc0_special("mtdvb", Cop0Special::Dvb));
        def(Opcode::Mtdvbm, mtc0_special("mtdvbm", Cop0Special::Dvbm));
        def(Opcode::Mtiab, mtc0_special("mtiab", Cop0Special::Iab));
        def(Opcode::Mtiabm, mtc0_special("mtiabm", Cop0Special::Iabm));

        def(
            Opcode::Mtpc,
            OpcodeInfo {
                mips_name: "mtpc",
                encoding_mask: (0xffffffff) ^ (0b111110 | (0b11111 << 16)),
                encoding: 0b01000000100000001100100000000001,
                operands: vec![
                    src_gpr(RT_FIELD),
                    OperandInfo {
                        kind: OperandKind::Register {
                            kind: RegKind::Pc,
                            access: RegAccess::Write,
                        },
                        field: Bitfield {
                            offset: 1,
                            length: 5,
                        },
                    },
                ],
            },
        );

        def(
            Opcode::Mtps,
            OpcodeInfo {
                mips_name: "mtps",
                encoding_mask: (0xffffffff) ^ (0b11111 << 16),
                encoding: 0b01000000100000001100100000000000,
                operands: vec![src_gpr(RT_FIELD)],
            },
        );

        const TL: u32 = 0b01000010000 << 21;

        def(Opcode::Tlbp, fixed_op("tlbp", TL | 0b001000));
        def(Opcode::Tlbr, fixed_op("tlbr", TL | 0b000001));
        def(Opcode::Tlbwi, fixed_op("tlbwi", TL | 0b000010));
        def(Opcode::Tlbwr, fixed_op("tlbwr", TL | 0b000110));

        def(Opcode::Abss, dfd_sfs_s("abs.s", Cop1S::Abs));
        def(Opcode::Adds, dfd_sfs_sft("add.s", Cop1S::Add));
        def(Opcode::Addas, sfs_sft("adda.s", Cop1S::Adda));

        def(Opcode::Bc1f, branch_cop("bc1f", Bc::Bcf, Op::Cop1));
        def(Opcode::Bc1fl, branch_cop("bc1fl", Bc::Bcfl, Op::Cop1));
        def(Opcode::Bc1t, branch_cop("bc1t", Bc::Bct, Op::Cop1));
        def(Opcode::Bc1tl, branch_cop("bc1tl", Bc::Bctl, Op::Cop1));

        def(Opcode::Ceqs, sfs_sft("c.eq.s", Cop1S::Ceq));
        def(Opcode::Cfs, sfs_sft("c.f.s", Cop1S::Cf));
        def(Opcode::Cles, sfs_sft("c.le.s", Cop1S::Cle));
        def(Opcode::Clts, sfs_sft("c.lt.s", Cop1S::Clt));

        def(
            Opcode::Cfc1,
            OpcodeInfo {
                mips_name: "cfc1",
                encoding_mask: mask(&OP_FIELD)
                    | mask(&COP_OP_FIELD)
                    | mask(&SA_FIELD)
                    | mask(&SPECIAL_OP_FIELD),
                encoding: encode(&OP_FIELD, Op::Cop1 as u32)
                    | encode(&COP_OP_FIELD, CopOp::Mfc as u32),
                operands: vec![dst_gpr(RT_FIELD), src_reg(RegKind::Fpc, FS_FIELD)],
            },
        );
        def(
            Opcode::Ctc1,
            OpcodeInfo {
                mips_name: "ctc1",
                encoding_mask: mask(&OP_FIELD)
                    | mask(&COP_OP_FIELD)
                    | mask(&SA_FIELD)
                    | mask(&SPECIAL_OP_FIELD),
                encoding: encode(&OP_FIELD, Op::Cop1 as u32)
                    | encode(&COP_OP_FIELD, CopOp::Mtc as u32),
                operands: vec![src_gpr(RT_FIELD), dst_reg(RegKind::Fpc, FS_FIELD)],
            },
        );
        def(Opcode::Cvtsw, dfd_sfs_w("cvt.s.w", Cop1W::Cvts));
        def(Opcode::Cvtws, dfd_sfs_s("cvt.w.s", Cop1S::Cvtw));
        def(Opcode::Divs, dfd_sfs_sft("div.s", Cop1S::Div));
        def(
            Opcode::Lwc1,
            OpcodeInfo {
                mips_name: "lwc1",
                encoding_mask: mask(&OP_FIELD),
                encoding: encode(&OP_FIELD, Op::Lwc1 as u32),
                operands: vec![
                    dst_fpr(FT_FIELD),
                    OperandInfo {
                        kind: OperandKind::Immediate(AddrOffsetI16),
                        field: LOW16_FIELD,
                    },
                    src_gpr(RS_FIELD),
                ],
            },
        );
        def(Opcode::Madds, dfd_sfs_sft("madd.s", Cop1S::Madd));
        def(Opcode::Maddas, sfs_sft("madda.s", Cop1S::Madda));
        def(Opcode::Maxs, dfd_sfs_sft("max.s", Cop1S::Max));
        def(
            Opcode::Mfc1,
            OpcodeInfo {
                mips_name: "mfc1",
                encoding_mask: mask(&OP_FIELD)
                    | mask(&COP_OP_FIELD)
                    | mask(&SA_FIELD)
                    | mask(&SPECIAL_OP_FIELD),
                encoding: encode(&OP_FIELD, Op::Cop1 as u32)
                    | encode(&COP_OP_FIELD, CopOp::Mf as u32),
                operands: vec![dst_gpr(RT_FIELD), src_fpr(FS_FIELD)],
            },
        );
        def(Opcode::Mins, dfd_sfs_sft("min.s", Cop1S::Min));
        def(Opcode::Movs, dfd_sfs_s("mov.s", Cop1S::Mov));
        def(Opcode::Msubs, dfd_sfs_sft("msub.s", Cop1S::Msub));
        def(Opcode::Msubas, sfs_sft("msuba.s", Cop1S::Msuba));
        def(
            Opcode::Mtc1,
            OpcodeInfo {
                mips_name: "mtc1",
                encoding_mask: mask(&OP_FIELD)
                    | mask(&COP_OP_FIELD)
                    | mask(&SA_FIELD)
                    | mask(&SPECIAL_OP_FIELD),
                encoding: encode(&OP_FIELD, Op::Cop1 as u32)
                    | encode(&COP_OP_FIELD, CopOp::Mt as u32),
                operands: vec![dst_fpr(FS_FIELD), src_gpr(RT_FIELD)],
            },
        );
        def(Opcode::Muls, dfd_sfs_sft("mul.s", Cop1S::Mul));
        def(Opcode::Mulas, sfs_sft("mula.s", Cop1S::Mula));
        def(Opcode::Negs, dfd_sfs_s("neg.s", Cop1S::Neg));
        def(Opcode::Rsqrts, dfd_sfs_sft("rsqrt.s", Cop1S::Rsqrt));
        def(Opcode::Sqrts, dfd_sft("sqrt.s", Cop1S::Sqrt));
        def(Opcode::Subs, dfd_sfs_sft("sub.s", Cop1S::Sub));
        def(Opcode::Subas, sfs_sft("suba.s", Cop1S::Suba));
        def(
            Opcode::Swc1,
            OpcodeInfo {
                mips_name: "swc1",
                encoding_mask: mask(&OP_FIELD),
                encoding: encode(&OP_FIELD, Op::Swc1 as u32),
                operands: vec![
                    src_fpr(FT_FIELD),
                    OperandInfo {
                        kind: OperandKind::Immediate(ImmediateKind::AddrOffsetI16),
                        field: LOW16_FIELD,
                    },
                    src_gpr(RS_FIELD),
                ],
            },
        );

        // COP2
        def(Opcode::Bc2f, branch_cop("bc2f", Bc::Bcf, Op::Cop2));
        def(Opcode::Bc2fl, branch_cop("bc2fl", Bc::Bcfl, Op::Cop2));
        def(Opcode::Bc2t, branch_cop("bc2t", Bc::Bct, Op::Cop2));
        def(Opcode::Bc2tl, branch_cop("bc2tl", Bc::Bctl, Op::Cop2));
        def(Opcode::Cfc2ni, cop2_mov_ctrl("cfc2.ni", false, true));
        def(Opcode::Cfc2i, cop2_mov_ctrl("cfc2.i", true, true));
        def(Opcode::Ctc2ni, cop2_mov_ctrl("ctc2.ni", false, false));
        def(Opcode::Ctc2i, cop2_mov_ctrl("ctc2.i", true, false));
        def(
            Opcode::Lqc2,
            OpcodeInfo {
                mips_name: "lqc2",
                encoding_mask: mask(&OP_FIELD),
                encoding: encode(&OP_FIELD, Op::Lqc2 as u32),
                operands: vec![
                    dst_vf(FT_FIELD),
                    OperandInfo {
                        kind: OperandKind::Immediate(ImmediateKind::AddrOffsetI16),
                        field: LOW16_FIELD,
                    },
                    src_gpr(RS_FIELD),
                ],
            },
        );
        def(Opcode::Qmfc2ni, cop2_mov("qmfc2.ni", false, true));
        def(Opcode::Qmfc2i, cop2_mov("qmfc2.i", true, true));
        def(Opcode::Qmtc2ni, cop2_mov("qmtc2.ni", false, false));
        def(Opcode::Qmtc2i, cop2_mov("qmtc2.i", true, false));
        def(
            Opcode::Sqc2,
            OpcodeInfo {
                mips_name: "sqc2",
                encoding_mask: mask(&OP_FIELD),
                encoding: encode(&OP_FIELD, Op::Sqc2 as u32),
                operands: vec![
                    src_vf(FT_FIELD),
                    OperandInfo {
                        kind: OperandKind::Immediate(ImmediateKind::AddrOffsetI16),
                        field: LOW16_FIELD,
                    },
                    src_gpr(RS_FIELD),
                ],
            },
        );

        def(Opcode::Vabs, c2_34d_dft_sfs("vabs", MacF34Op::Vabs));
        def(Opcode::Vadd, c2_156d_dfd_sfs_sft("vadd", MacF156Op::Vadd));
        def(Opcode::Vaddi, c2_156d_dfd_sfs_i("vaddi", MacF156Op::Vaddi));
        def(Opcode::Vaddq, c2_156d_dfd_sfs_q("vaddq", MacF156Op::Vaddq));
        def(Opcode::Vaddbc, c2_0d_dfd_sfs_bsft("vadd.", MacF0Op::Vaddbc));
        def(Opcode::Vadda, c2_34d_dacc_sfs_sft("vadda", MacF34Op::Vadda));
        def(Opcode::Vaddai, c2_34d_da_sfs_i("vaddai", MacF34Op::Vaddai));
        def(Opcode::Vaddaq, c2_34d_da_sfs_q("vaddaq", MacF34Op::Vaddaq));
        def(Opcode::Vaddabc, c2_2d_da_sfs_bsft("vadda.", MacF2Op::Vaddabc));
        def(
            Opcode::Vcallms,
            OpcodeInfo {
                mips_name: "vcallms",
                encoding_mask: COP2_156_MASK | mask(&COP2_DEST_FIELD),
                encoding: encode_c2_156_op(MacF156Op::Vcallms),
                operands: vec![OperandInfo {
                    kind: OperandKind::Immediate(ImmediateKind::U15),
                    field: COP2_IMM15_FIELD,
                }],
            },
        );
        def(Opcode::Vcallmsr, fixed_op("vcallmsr", 0b01001010000000001101100000111001));
        def(
            Opcode::Vclip,
            OpcodeInfo {
                mips_name: "vclip",
                encoding_mask: COP2_34_MASK | mask(&COP2_DEST_FIELD),
                encoding: encode_c2_34_op(MacF34Op::Vclip) | encode(&COP2_DEST_FIELD, 0b1110),
                operands: vec![src_vf(FS_FIELD), src_vf(FT_FIELD)],
            },
        );
        def(Opcode::Vdiv, c2_34_dq_fsfs_fsft("vdiv", MacF34Op::Vdiv));
        def(Opcode::Vftoi0, c2_34d_dft_sfs("vftoi0", MacF34Op::Vftoi0));
        def(Opcode::Vftoi4, c2_34d_dft_sfs("vftoi4", MacF34Op::Vftoi4));
        def(Opcode::Vftoi12, c2_34d_dft_sfs("vftoi12", MacF34Op::Vftoi12));
        def(Opcode::Vftoi15, c2_34d_dft_sfs("vftoi15", MacF34Op::Vftoi15));
        def(Opcode::Viadd, c2_156_did_sis_sit("viadd", MacF156Op::Viadd));
        def(Opcode::Viaddi, c2_156_dit_sis_i5("viaddi", MacF156Op::Viaddi));
        def(Opcode::Viand, c2_156_did_sis_sit("viand", MacF156Op::Viand));
        def(
            Opcode::Vilwr,
            OpcodeInfo {
                mips_name: "vilwr",
                encoding_mask: COP2_34_MASK,
                encoding: encode_c2_34_op(MacF34Op::Vilwr),
                operands: vec![dest(), dst_vi(FT_FIELD), src_vi(FS_FIELD)],
            },
        );
        def(Opcode::Vior, c2_156_did_sis_sit("vior", MacF156Op::Vior));
        def(Opcode::Visub, c2_156_did_sis_sit("visub", MacF156Op::Visub));
        def(
            Opcode::Viswr,
            OpcodeInfo {
                mips_name: "viswr",
                encoding_mask: COP2_34_MASK,
                encoding: encode_c2_34_op(MacF34Op::Viswr),
                operands: vec![dest(), src_vi(FT_FIELD), src_vi(FS_FIELD)],
            },
        );
        def(Opcode::Vitof0, c2_34d_dft_sfs("vitof0", MacF34Op::Vitof0));
        def(Opcode::Vitof4, c2_34d_dft_sfs("vitof4", MacF34Op::Vitof4));
        def(Opcode::Vitof12, c2_34d_dft_sfs("vitof12", MacF34Op::Vitof12));
        def(Opcode::Vitof15, c2_34d_dft_sfs("vitof15", MacF34Op::Vitof15));
        def(
            Opcode::Vlqd,
            OpcodeInfo {
                mips_name: "vlqd",
                encoding_mask: COP2_34_MASK,
                encoding: encode_c2_34_op(MacF34Op::Vlqd),
                operands: vec![dest(), dst_vf(FT_FIELD), src_vi(FS_FIELD)],
            },
        );
        def(
            Opcode::Vlqi,
            OpcodeInfo {
                mips_name: "vlqi",
                encoding_mask: COP2_34_MASK,
                encoding: encode_c2_34_op(MacF34Op::Vlqi),
                operands: vec![dest(), dst_vf(FT_FIELD), src_vi(FS_FIELD)],
            },
        );
        def(Opcode::Vmadd, c2_156d_dfd_sfs_sft("vmadd", MacF156Op::Vmadd));
        def(Opcode::Vmaddi, c2_156d_dfd_sfs_i("vmaddi", MacF156Op::Vmaddi));
        def(Opcode::Vmaddq, c2_156d_dfd_sfs_q("vmaddq", MacF156Op::Vmaddq));
        def(Opcode::Vmaddbc, c2_0d_dfd_sfs_bsft("vmadd.", MacF0Op::Vmaddbc));
        def(Opcode::Vmadda, c2_34d_dacc_sfs_sft("vmadda", MacF34Op::Vmadda));
        def(Opcode::Vmaddai, c2_34d_da_sfs_i("vmaddai", MacF34Op::Vmaddai));
        def(Opcode::Vmaddaq, c2_34d_da_sfs_q("vmaddaq", MacF34Op::Vmaddaq));
        def(Opcode::Vmaddabc, c2_2d_da_sfs_bsft("vmadda.", MacF2Op::Vmaddabc));
        def(Opcode::Vmax, c2_156d_dfd_sfs_sft("vmax", MacF156Op::Vmax));
        def(Opcode::Vmaxi, c2_156d_dfd_sfs_i("vmaxi", MacF156Op::Vmaxi));
        def(Opcode::Vmaxbc, c2_0d_dfd_sfs_bsft("vmax.", MacF0Op::Vmaxbc));
        def(
            Opcode::Vmfir,
            OpcodeInfo {
                mips_name: "vmfir",
                encoding_mask: COP2_34_MASK,
                encoding: encode_c2_34_op(MacF34Op::Vmfir),
                operands: vec![dest(), dst_vf(FT_FIELD), src_vi(FS_FIELD)],
            },
        );
        def(Opcode::Vmini, c2_156d_dfd_sfs_sft("vmini", MacF156Op::Vmini));
        def(Opcode::Vminii, c2_156d_dfd_sfs_i("vminii", MacF156Op::Vminii));
        def(Opcode::Vminibc, c2_0d_dfd_sfs_bsft("vmini.", MacF0Op::Vminibc));
        def(Opcode::Vmove, c2_34d_dft_sfs("vmove", MacF34Op::Vmove));
        def(Opcode::Vmr32, c2_34d_dft_sfs("vmr32", MacF34Op::Vmr32));
        def(Opcode::Vmsub, c2_156d_dfd_sfs_sft("vmsub", MacF156Op::Vmsub));
        def(Opcode::Vmsubi, c2_156d_dfd_sfs_i("vmsubi", MacF156Op::Vmsubi));
        def(Opcode::Vmsubq, c2_156d_dfd_sfs_q("vmsubq", MacF156Op::Vmsubq));
        def(Opcode::Vmsubbc, c2_0d_dfd_sfs_bsft("vmsub.", MacF0Op::Vmsubbc));
        def(Opcode::Vmsuba, c2_34d_dacc_sfs_sft("vmsuba", MacF34Op::Vmsuba));
        def(Opcode::Vmsubai, c2_34d_da_sfs_i("vmsubai", MacF34Op::Vmsubai));
        def(Opcode::Vmsubaq, c2_34d_da_sfs_q("vmsubaq", MacF34Op::Vmsubaq));
        def(Opcode::Vmsubabc, c2_2d_da_sfs_bsft("vmsuba.", MacF2Op::Vmsubabc));
        def(
            Opcode::Vmtir,
            OpcodeInfo {
                mips_name: "vmtir",
                encoding_mask: COP2_34_MASK | mask(&COP2_FTF_FIELD),
                encoding: encode_c2_34_op(MacF34Op::Vmtir),
                operands: vec![dst_vi(FT_FIELD), src_vf(FS_FIELD), fsf()],
            },
        );
        def(Opcode::Vmul, c2_156d_dfd_sfs_sft("vmul", MacF156Op::Vmul));
        def(Opcode::Vmuli, c2_156d_dfd_sfs_i("vmuli", MacF156Op::Vmuli));
        def(Opcode::Vmulq, c2_156d_dfd_sfs_q("vmulq", MacF156Op::Vmulq));
        def(Opcode::Vmulbc, c2_0d_dfd_sfs_bsft("vmul.", MacF0Op::Vmulbc));
        def(Opcode::Vmula, c2_34d_dacc_sfs_sft("vmula", MacF34Op::Vmula));
        def(Opcode::Vmulai, c2_34d_da_sfs_i("vmulai", MacF34Op::Vmulai));
        def(Opcode::Vmulaq, c2_34d_da_sfs_q("vmulaq", MacF34Op::Vmulaq));
        def(Opcode::Vmulabc, c2_2d_da_sfs_bsft("vmula.", MacF2Op::Vmulabc));
        def(Opcode::Vnop, fixed_op("vnop", 0b01001010000000000000001011111111));
        def(
            Opcode::Vopmula,
            OpcodeInfo {
                mips_name: "vopmula",
                encoding_mask: COP2_34_MASK | mask(&COP2_DEST_FIELD),
                encoding: encode_c2_34_op(MacF34Op::Vopmula) | encode(&COP2_DEST_FIELD, 0b1110),
                operands: vec![fixed(FixedKind::Acc), src_vf(FS_FIELD), src_vf(FT_FIELD)],
            },
        );
        def(
            Opcode::Vopmsub,
            OpcodeInfo {
                mips_name: "vopmsub",
                encoding_mask: COP2_156_MASK | mask(&COP2_DEST_FIELD),
                encoding: encode_c2_156_op(MacF156Op::Vopmsub) | encode(&COP2_DEST_FIELD, 0b1110),
                operands: vec![dst_vf(FD_FIELD), src_vf(FS_FIELD), src_vf(FT_FIELD)],
            },
        );
        def(
            Opcode::Vrget,
            OpcodeInfo {
                mips_name: "vrget",
                encoding_mask: COP2_34_MASK | mask(&FS_FIELD),
                encoding: encode_c2_34_op(MacF34Op::Vrget),
                operands: vec![dest(), dst_vf(FT_FIELD), fixed(FixedKind::R)],
            },
        );
        def(
            Opcode::Vrinit,
            OpcodeInfo {
                mips_name: "vrinit",
                encoding_mask: COP2_34_MASK | mask(&FT_FIELD) | mask(&COP2_FTF_FIELD),
                encoding: encode_c2_34_op(MacF34Op::Vrinit),
                operands: vec![fixed(FixedKind::R), src_vf(FS_FIELD), fsf()],
            },
        );
        def(
            Opcode::Vrnext,
            OpcodeInfo {
                mips_name: "vrnext",
                encoding_mask: COP2_34_MASK | mask(&FS_FIELD),
                encoding: encode_c2_34_op(MacF34Op::Vrnext),
                operands: vec![dest(), dst_vf(FT_FIELD), fixed(FixedKind::R)],
            },
        );
        def(Opcode::Vrsqrt, c2_34_dq_fsfs_fsft("vrsqrt", MacF34Op::Vrsqrt));
        def(
            Opcode::Vrxor,
            OpcodeInfo {
                mips_name: "vrxor",
                encoding_mask: COP2_34_MASK | mask(&FT_FIELD) | mask(&COP2_FTF_FIELD),
                encoding: encode_c2_34_op(MacF34Op::Vrxor),
                operands: vec![fixed(FixedKind::R), src_vf(FS_FIELD), fsf()],
            },
        );
        def(
            Opcode::Vsqd,
            OpcodeInfo {
                mips_name: "vsqd",
                encoding_mask: COP2_34_MASK,
                encoding: encode_c2_34_op(MacF34Op::Vsqd),
                operands: vec![dest(), src_vf(FS_FIELD), src_vi(FT_FIELD)],
            },
        );
        def(
            Opcode::Vsqi,
            OpcodeInfo {
                mips_name: "vsqi",
                encoding_mask: COP2_34_MASK,
                encoding: encode_c2_34_op(MacF34Op::Vsqi),
                operands: vec![dest(), src_vf(FS_FIELD), src_vi(FT_FIELD)],
            },
        );
        def(
            Opcode::Vsqrt,
            OpcodeInfo {
                mips_name: "vsqrt",
                encoding_mask: COP2_34_MASK | mask(&FS_FIELD) | mask(&COP2_FSF_FIELD),
                encoding: encode_c2_34_op(MacF34Op::Vsqrt),
                operands: vec![fixed(FixedKind::Q), src_vf(FT_FIELD), ftf()],
            },
        );
        def(Opcode::Vsub, c2_156d_dfd_sfs_sft("vsub", MacF156Op::Vsub));
        def(Opcode::Vsubi, c2_156d_dfd_sfs_i("vsubi", MacF156Op::Vsubi));
        def(Opcode::Vsubq, c2_156d_dfd_sfs_q("vsubq", MacF156Op::Vsubq));
        def(Opcode::Vsubbc, c2_0d_dfd_sfs_bsft("vsub.", MacF0Op::Vsubbc));
        def(Opcode::Vsuba, c2_34d_dacc_sfs_sft("vsuba", MacF34Op::Vsuba));
        def(Opcode::Vsubai, c2_34d_da_sfs_i("vsubai", MacF34Op::Vsubai));
        def(Opcode::Vsubaq, c2_34d_da_sfs_q("vsubaq", MacF34Op::Vsubaq));
        def(Opcode::Vsubabc, c2_2d_da_sfs_bsft("vsuba.", MacF2Op::Vsubabc));
        def(Opcode::Vwaitq, fixed_op("vwaitq", 0b01001010000000000000001110111111));

        // verify mask/operand no overlaps and fills all bits.

        for op in &ops {
            verify_encoding(op);
        }
        sort_buckets(&mut dec);

        let mut name_to_op: BTreeMap<String, usize> = BTreeMap::new();

        for (i, def) in ops.iter().enumerate() {
            if name_to_op.insert(def.mips_name.to_owned(), i).is_some() {
                panic!("multiple ops named {}", def.mips_name);
            }
        }

        OpcodeTable {
            ops,
            decode: dec,
            name_to_op,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn make_table() {
        OpcodeTable::new();
    }
}
