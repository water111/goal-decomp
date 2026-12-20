//! A text form of allocator input and results, for regression tests.
//!
//! ```text
//! vregs 4 fpr %2 single %3           ; count, then the FPRs and single webs
//! b0 -> b1 b2                         ; a block and its successors
//!   move   %1 <- %0 => v1 <- v1 eliminated
//!   call2  ra <- t9 => ra <- t9
//! saved => s0 gp
//! ```
//!
//! Each instruction is its kind (op, move, copy, keep, or callN), its destination
//! (- for none) and its sources. After => comes the result: the registers, or, when
//! the allocation spills, the renamed registers and stack accesses.

use super::*;
use std::fmt::Write;

fn reg(reg: &IrReg) -> String {
    match reg {
        IrReg::VReg(v) => format!("%{}", v.0),
        IrReg::Hreg(r) => r.to_string(),
        IrReg::None => "_".into(),
    }
}

fn operands(dst: Option<String>, src: impl Iterator<Item = String>) -> String {
    let mut out = format!("{} <-", dst.as_deref().unwrap_or("-"));
    for s in src {
        out += " ";
        out += &s;
    }
    out
}

pub fn dump(input: &RegisterAllocationInput, result: &Allocation) -> String {
    let mut out = String::new();
    write!(out, "vregs {}", input.vregs.len()).unwrap();
    let ids = |keep: &dyn Fn(&VRegDef) -> bool| -> String {
        let ids = input.vregs.iter().enumerate().filter(|(_, v)| keep(v));
        ids.map(|(i, _)| format!(" %{i}")).collect()
    };
    for (label, list) in [
        ("fpr", ids(&|v| matches!(v.kind, ir::RegKind::Fpr))),
        ("single", ids(&|v| v.single_web)),
    ] {
        if !list.is_empty() {
            write!(out, " {label}{list}").unwrap();
        }
    }
    out += "\n";
    for (b, block) in input.blocks.iter().enumerate() {
        let successors: String = block.successors.iter().map(|s| format!(" b{s}")).collect();
        writeln!(out, "b{b} ->{successors}").unwrap();
        for i in block.instructions.clone() {
            let op = &input.instructions[i];
            let kind = match op.kind {
                RaInstructionKind::Normal => "op".to_string(),
                RaInstructionKind::Move(MovePolicy::Coalesce) => "move".into(),
                RaInstructionKind::Move(MovePolicy::NoCoalesce) => "copy".into(),
                RaInstructionKind::Move(MovePolicy::Keep) => "keep".into(),
                RaInstructionKind::Call { args } => format!("call{args}"),
            };
            let given = operands(op.dst.as_ref().map(reg), op.src.iter().map(reg));
            write!(out, "  {kind:6} {given} =>").unwrap();
            match result {
                Allocation::Done(alloc) => {
                    let out_reg = |r: &Option<ee::Register>| r.as_ref().map_or("_".into(), |r| r.to_string());
                    let done = &alloc.instructions[i];
                    let dst = done.dst.as_ref().map(|r| r.to_string());
                    write!(out, " {}", operands(dst, done.src.iter().map(out_reg))).unwrap();
                    if done.eliminated {
                        out += " eliminated";
                    }
                }
                Allocation::Spill(spills, renamed) => {
                    let op = &renamed[i];
                    let spill = &spills.accesses[i];
                    write!(out, " {}", operands(op.dst.as_ref().map(reg), op.src.iter().map(reg)))
                        .unwrap();
                    for (v, slot) in &spill.loads {
                        write!(out, " load %{}@{slot}", v.0).unwrap();
                    }
                    if let Some((v, slot)) = &spill.store {
                        write!(out, " store %{}@{slot}", v.0).unwrap();
                    }
                    if spill.eliminate {
                        out += " eliminate";
                    }
                }
            }
            out += "\n";
        }
    }
    if let Allocation::Done(alloc) = result {
        out += "saved =>";
        for i in 0..HW_REG_COUNT {
            if alloc.saved & (1 << i) != 0 {
                write!(out, " {}", HWRegId(i as u8).ee()).unwrap();
            }
        }
        out += "\n";
    }
    out
}
