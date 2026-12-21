//! Regression tests for the register allocator.
//!
//! Each case is allocator input with the expected result after each =>, in the
//! format of the text module. To add one, compile with GOALC_DUMP_RA=name (or *)
//! and paste the attempt from stderr.

use super::text::dump;
use super::*;

/// Parse the input side of a case: vregs, blocks and instructions.
fn parse(text: &str) -> (Vec<VRegDef>, Vec<BasicBlock>, Vec<RaInstruction>) {
    let reg = |word: &str| -> IrReg {
        if word == "_" {
            IrReg::None
        } else if let Some(id) = word.strip_prefix('%') {
            IrReg::VReg(VRegId(id.parse().unwrap()))
        } else if let Some(gpr) = ee::Gpr::from_name(word) {
            IrReg::Hreg(gprr(gpr))
        } else {
            IrReg::Hreg(ee::Register::Fpr(ee::Fpr::from_name(word).expect(word)))
        }
    };
    let mut vregs = Vec::new();
    let mut blocks: Vec<BasicBlock> = Vec::new();
    let mut instructions = Vec::new();
    for line in text.lines() {
        let line = line.split(';').next().unwrap();
        let mut words = line.split("=>").next().unwrap().split_whitespace();
        let Some(first) = words.next() else { continue };
        match first {
            "vregs" => {
                let count = words.next().unwrap().parse().unwrap();
                vregs = vec![VRegDef::new(ir::RegKind::Gpr); count];
                let mut fpr = false;
                for word in words {
                    match word.strip_prefix('%') {
                        Some(id) if fpr => vregs[id.parse::<usize>().unwrap()].kind = ir::RegKind::Fpr,
                        Some(id) => vregs[id.parse::<usize>().unwrap()].single_web = true,
                        None => fpr = word == "fpr",
                    }
                }
            }
            "saved" => (),
            block if block.starts_with('b') && line.contains("->") => {
                let start = instructions.len();
                if let Some(last) = blocks.last_mut() {
                    last.instructions.end = start;
                }
                let successors = words.skip(1).map(|word| word[1..].parse().unwrap()).collect();
                blocks.push(BasicBlock { instructions: start..start, successors });
            }
            kind => {
                let kind = match kind {
                    "op" => RaInstructionKind::Normal,
                    "move" => RaInstructionKind::Move(MovePolicy::Coalesce),
                    "copy" => RaInstructionKind::Move(MovePolicy::NoCoalesce),
                    "keep" => RaInstructionKind::Move(MovePolicy::Keep),
                    call => RaInstructionKind::Call { args: call[4..].parse().unwrap() },
                };
                let dst = words.next().unwrap();
                let dst = (dst != "-").then(|| reg(dst));
                assert_eq!(words.next(), Some("<-"));
                let src = words.map(reg).collect();
                instructions.push(RaInstruction { src, dst, kind });
            }
        }
    }
    if let Some(last) = blocks.last_mut() {
        last.instructions.end = instructions.len();
    }
    (vregs, blocks, instructions)
}

/// Lines without comments, with single spaces.
fn normalize(text: &str) -> Vec<String> {
    let words = |line: &str| line.split(';').next().unwrap().split_whitespace().collect::<Vec<_>>().join(" ");
    text.lines().map(words).filter(|line| !line.is_empty()).collect()
}

/// Allocate the case and compare the result with the expected one.
fn check(text: &str) {
    let (vregs, blocks, instructions) = parse(text);
    let input = RegisterAllocationInput {
        instructions: &instructions,
        vregs: &vregs,
        reservations: &[],
        blocks: &blocks,
    };
    let result = allocate_registers(&input, &RegisterAllocator::new(&default_regmap())).unwrap();
    let actual = normalize(&dump(&input, &result));
    let expected = normalize(text);
    if actual != expected {
        let line = actual.iter().zip(&expected).position(|(a, e)| a != e).unwrap_or(0);
        panic!(
            "allocation differs from line {}:\n  expected: {}\n  actual:   {}",
            line + 1,
            expected.get(line).map_or("(end)", |s| s),
            actual.get(line).map_or("(end)", |s| s),
        );
    }
}

/// pskernel: the only function that spills. The result is the spill plan,
/// with operands renamed by coalescing.
#[test]
fn kernel_check_hardwired_addresses_spills() {
    check(
        r"
vregs 299
b0 -> b2 b1
  op     %0 <- r0 => %0 <- r0
  op     %1 <- r0 => %1 <- r0
  op     %2 <- r0 => %2 <- r0
  op     %4 <- s7 => t9 <- s7
  move   %3 <- %4 => t9 <- t9
  op     %5 <- r0 => a0 <- r0
  op     %6 <- fp => a1 <- fp
  move   t9 <- %3 => t9 <- t9
  move   a0 <- %5 => a0 <- a0
  move   a1 <- %6 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %7 <- v0 => v0 <- v0
  move   %0 <- %7 => %0 <- v0
  op     %8 <- r0 => %8 <- r0
  op     %8 <- %8 => %8 <- %8
  op     %9 <- %0 => %9 <- %0
  op     %10 <- %8 %9 => %0 <- %8 %9 store %0@0
  move   %0 <- %10 => %0 <- %0 load %0@0 store %0@0 eliminate
  op     %12 <- s7 => t9 <- s7
  move   %11 <- %12 => t9 <- t9
  op     %13 <- r0 => a0 <- r0
  op     %14 <- fp => a1 <- fp
  move   t9 <- %11 => t9 <- t9
  move   a0 <- %13 => a0 <- a0
  move   a1 <- %14 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %15 <- v0 => v0 <- v0
  move   %1 <- %15 => %1 <- v0
  op     %16 <- r0 => %16 <- r0
  op     %16 <- %16 => %16 <- %16
  op     %17 <- %1 => %17 <- %1
  op     %18 <- %16 %17 => %1 <- %16 %17
  move   %1 <- %18 => %1 <- %1
  op     %20 <- s7 => t9 <- s7
  move   %19 <- %20 => t9 <- t9
  op     %21 <- r0 => a0 <- r0
  op     %22 <- fp => a1 <- fp
  move   t9 <- %19 => t9 <- t9
  move   a0 <- %21 => a0 <- a0
  move   a1 <- %22 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %23 <- v0 => v0 <- v0
  move   %2 <- %23 => %2 <- v0
  op     %24 <- r0 => %24 <- r0
  op     %24 <- %24 => %24 <- %24
  op     %25 <- %2 => %25 <- %2
  op     %26 <- %24 %25 => %2 <- %24 %25
  move   %2 <- %26 => %2 <- %2
  op     %27 <- r0 => %27 <- r0
  op     %28 <- r0 => %28 <- r0
  op     %29 <- r0 => %29 <- r0
  op     %31 <- s7 => t9 <- s7
  move   %30 <- %31 => t9 <- t9
  op     %32 <- r0 => a0 <- r0
  op     %34 <- %0 => a1 <- %0 load %0@0
  move   %33 <- %34 => a1 <- a1
  move   t9 <- %30 => t9 <- t9
  move   a0 <- %32 => a0 <- a0
  move   a1 <- %33 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %35 <- v0 => v0 <- v0
  move   %27 <- %35 => %27 <- v0 store %27@1
  op     %37 <- s7 => t9 <- s7
  move   %36 <- %37 => t9 <- t9
  op     %38 <- r0 => a0 <- r0
  op     %40 <- %0 => a1 <- %0 load %0@0
  move   %39 <- %40 => a1 <- a1
  move   t9 <- %36 => t9 <- t9
  move   a0 <- %38 => a0 <- a0
  move   a1 <- %39 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %41 <- v0 => v0 <- v0
  move   %28 <- %41 => %28 <- v0 store %28@2
  op     %43 <- s7 => t9 <- s7
  move   %42 <- %43 => t9 <- t9
  op     %44 <- r0 => a0 <- r0
  op     %46 <- %0 => a1 <- %0 load %0@0
  move   %45 <- %46 => a1 <- a1
  move   t9 <- %42 => t9 <- t9
  move   a0 <- %44 => a0 <- a0
  move   a1 <- %45 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %47 <- v0 => v0 <- v0
  move   %29 <- %47 => %29 <- v0
  op     %48 <- r0 => %48 <- r0
  op     %49 <- r0 => %49 <- r0
  op     %50 <- r0 => %50 <- r0
  op     %52 <- s7 => %51 <- s7
  move   %51 <- %52 => %51 <- %51
  op     %54 <- s7 => t9 <- s7
  move   %53 <- %54 => t9 <- t9
  op     %55 <- r0 => a0 <- r0
  move   %56 <- %1 => a1 <- %1
  move   t9 <- %53 => t9 <- t9
  move   a0 <- %55 => a0 <- a0
  move   a1 <- %56 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %57 <- v0 => v0 <- v0
  move   %48 <- %57 => %48 <- v0
  op     %59 <- s7 => t9 <- s7
  move   %58 <- %59 => t9 <- t9
  op     %60 <- r0 => a0 <- r0
  op     %62 <- %2 => a1 <- %2
  move   %61 <- %62 => a1 <- a1
  move   t9 <- %58 => t9 <- t9
  move   a0 <- %60 => a0 <- a0
  move   a1 <- %61 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %63 <- v0 => v0 <- v0
  move   %49 <- %63 => %49 <- v0
  op     %64 <- r0 => %64 <- r0
  op     %65 <- r0 => %65 <- r0
  op     %67 <- s7 => t9 <- s7
  move   %66 <- %67 => t9 <- t9
  op     %68 <- r0 => a0 <- r0
  move   %69 <- %49 => a1 <- %49
  move   t9 <- %66 => t9 <- t9
  move   a0 <- %68 => a0 <- a0
  move   a1 <- %69 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %70 <- v0 => v0 <- v0
  move   %64 <- %70 => %64 <- v0
  op     %72 <- s7 => t9 <- s7
  move   %71 <- %72 => t9 <- t9
  op     %73 <- r0 => a0 <- r0
  op     %75 <- %49 => a1 <- %49
  move   %74 <- %75 => a1 <- a1
  move   t9 <- %71 => t9 <- t9
  move   a0 <- %73 => a0 <- a0
  move   a1 <- %74 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %76 <- v0 => v0 <- v0
  move   %65 <- %76 => %65 <- v0
  op     %77 <- %64 => %78 <- %64
  move   %78 <- %77 => %78 <- %78
  op     %79 <- %65 => %80 <- %65
  move   %80 <- %79 => %80 <- %80
  op     %81 <- %78 => %81 <- %78
  op     %82 <- %81 %80 => %50 <- %81 %80
  move   %50 <- %82 => %50 <- %50
  move   %83 <- %50 => %84 <- %50
  move   %84 <- %83 => %84 <- %84
  op     %85 <- r0 => %85 <- r0
  op     %86 <- r0 => %86 <- r0
  op     %88 <- s7 => t9 <- s7
  move   %87 <- %88 => t9 <- t9
  op     %89 <- r0 => a0 <- r0
  op     %90 <- fp => a1 <- fp
  move   t9 <- %87 => t9 <- t9
  move   a0 <- %89 => a0 <- a0
  move   a1 <- %90 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %91 <- v0 => v0 <- v0
  move   %92 <- %91 => %92 <- v0 store %92@3
  op     %94 <- s7 => t9 <- s7
  move   %93 <- %94 => t9 <- t9
  op     %95 <- r0 => a0 <- r0
  op     %96 <- fp => a1 <- fp
  move   t9 <- %93 => t9 <- t9
  move   a0 <- %95 => a0 <- a0
  move   a1 <- %96 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %97 <- v0 => v0 <- v0
  move   %98 <- %97 => %98 <- v0
  op     %99 <- %92 => %100 <- %92 load %92@3
  move   %100 <- %99 => %100 <- %100
  op     %101 <- %98 => %102 <- %98
  move   %102 <- %101 => %102 <- %102
  op     %103 <- r0 => %103 <- r0
  op     %103 <- %103 => %103 <- %103
  op     %104 <- %100 => %104 <- %100
  op     %105 <- %103 %104 => %85 <- %103 %104 store %85@4
  move   %85 <- %105 => %85 <- %85 load %85@4 store %85@4 eliminate
  op     %106 <- r0 => %106 <- r0
  op     %106 <- %106 => %106 <- %106
  op     %107 <- %102 => %107 <- %102
  op     %108 <- %106 %107 => %86 <- %106 %107 store %86@5
  move   %86 <- %108 => %86 <- %86 load %86@5 store %86@5 eliminate
  op     %110 <- s7 => t9 <- s7
  move   %109 <- %110 => t9 <- t9
  op     %111 <- r0 => a0 <- r0
  op     %113 <- fp => a1 <- fp
  move   %112 <- %113 => a1 <- a1
  move   t9 <- %109 => t9 <- t9
  move   a0 <- %111 => a0 <- a0
  move   a1 <- %112 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %115 <- s7 => t9 <- s7
  move   %114 <- %115 => t9 <- t9
  op     %116 <- r0 => a0 <- r0
  op     %118 <- fp => a1 <- fp
  move   %117 <- %118 => a1 <- a1
  move   %119 <- %0 => a2 <- %0 load %0@0
  move   t9 <- %114 => t9 <- t9
  move   a0 <- %116 => a0 <- a0
  move   a1 <- %117 => a1 <- a1
  move   a2 <- %119 => a2 <- a2
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %121 <- s7 => t9 <- s7
  move   %120 <- %121 => t9 <- t9
  op     %122 <- r0 => a0 <- r0
  op     %124 <- fp => a1 <- fp
  move   %123 <- %124 => a1 <- a1
  move   %125 <- %27 => a2 <- %27 load %27@1
  move   t9 <- %120 => t9 <- t9
  move   a0 <- %122 => a0 <- a0
  move   a1 <- %123 => a1 <- a1
  move   a2 <- %125 => a2 <- a2
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %127 <- s7 => t9 <- s7
  move   %126 <- %127 => t9 <- t9
  op     %128 <- r0 => a0 <- r0
  op     %130 <- fp => a1 <- fp
  move   %129 <- %130 => a1 <- a1
  move   %131 <- %28 => a2 <- %28 load %28@2
  move   t9 <- %126 => t9 <- t9
  move   a0 <- %128 => a0 <- a0
  move   a1 <- %129 => a1 <- a1
  move   a2 <- %131 => a2 <- a2
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %133 <- s7 => t9 <- s7
  move   %132 <- %133 => t9 <- t9
  op     %134 <- r0 => a0 <- r0
  op     %136 <- fp => a1 <- fp
  move   %135 <- %136 => a1 <- a1
  move   %137 <- %29 => a2 <- %29
  move   t9 <- %132 => t9 <- t9
  move   a0 <- %134 => a0 <- a0
  move   a1 <- %135 => a1 <- a1
  move   a2 <- %137 => a2 <- a2
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %139 <- s7 => t9 <- s7
  move   %138 <- %139 => t9 <- t9
  op     %140 <- r0 => a0 <- r0
  op     %142 <- fp => a1 <- fp
  move   %141 <- %142 => a1 <- a1
  move   %143 <- %1 => a2 <- %1
  move   t9 <- %138 => t9 <- t9
  move   a0 <- %140 => a0 <- a0
  move   a1 <- %141 => a1 <- a1
  move   a2 <- %143 => a2 <- a2
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %145 <- s7 => t9 <- s7
  move   %144 <- %145 => t9 <- t9
  op     %146 <- r0 => a0 <- r0
  op     %148 <- fp => a1 <- fp
  move   %147 <- %148 => a1 <- a1
  move   %149 <- %48 => a2 <- %48
  move   t9 <- %144 => t9 <- t9
  move   a0 <- %146 => a0 <- a0
  move   a1 <- %147 => a1 <- a1
  move   a2 <- %149 => a2 <- a2
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %151 <- s7 => t9 <- s7
  move   %150 <- %151 => t9 <- t9
  op     %152 <- r0 => a0 <- r0
  op     %154 <- fp => a1 <- fp
  move   %153 <- %154 => a1 <- a1
  move   %155 <- %85 => a2 <- %85 load %85@4
  move   t9 <- %150 => t9 <- t9
  move   a0 <- %152 => a0 <- a0
  move   a1 <- %153 => a1 <- a1
  move   a2 <- %155 => a2 <- a2
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %157 <- s7 => t9 <- s7
  move   %156 <- %157 => t9 <- t9
  op     %158 <- r0 => a0 <- r0
  op     %160 <- fp => a1 <- fp
  move   %159 <- %160 => a1 <- a1
  move   %161 <- %86 => a2 <- %86 load %86@5
  move   t9 <- %156 => t9 <- t9
  move   a0 <- %158 => a0 <- a0
  move   a1 <- %159 => a1 <- a1
  move   a2 <- %161 => a2 <- a2
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %163 <- s7 => t9 <- s7
  move   %162 <- %163 => t9 <- t9
  op     %164 <- r0 => a0 <- r0
  op     %166 <- fp => a1 <- fp
  move   %165 <- %166 => a1 <- a1
  move   %167 <- %2 => a2 <- %2
  move   t9 <- %162 => t9 <- t9
  move   a0 <- %164 => a0 <- a0
  move   a1 <- %165 => a1 <- a1
  move   a2 <- %167 => a2 <- a2
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %169 <- s7 => t9 <- s7
  move   %168 <- %169 => t9 <- t9
  op     %170 <- r0 => a0 <- r0
  op     %172 <- fp => a1 <- fp
  move   %171 <- %172 => a1 <- a1
  move   %173 <- %49 => a2 <- %49
  move   t9 <- %168 => t9 <- t9
  move   a0 <- %170 => a0 <- a0
  move   a1 <- %171 => a1 <- a1
  move   a2 <- %173 => a2 <- a2
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %175 <- s7 => t9 <- s7
  move   %174 <- %175 => t9 <- t9
  op     %176 <- r0 => a0 <- r0
  op     %178 <- fp => a1 <- fp
  move   %177 <- %178 => a1 <- a1
  move   %179 <- %50 => a2 <- %50
  move   t9 <- %174 => t9 <- t9
  move   a0 <- %176 => a0 <- a0
  move   a1 <- %177 => a1 <- a1
  move   a2 <- %179 => a2 <- a2
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %180 <- fp => %180 <- fp
  op     %181 <- fp => %181 <- fp
  op     %182 <- %181 %0 => %182 <- %181 %0 load %0@0
  op     - <- %182 %180 => - <- %182 %180
  keep   %183 <- s7 => %183 <- s7
b1 -> b2
  move   %51 <- s7 => %51 <- s7
  move   %183 <- %51 => %183 <- %51
b2 -> b4 b3
  op     %184 <- fp => %184 <- fp
  op     %185 <- fp => %185 <- fp
  op     %186 <- %185 %27 => %186 <- %185 %27 load %27@1
  op     - <- %186 %184 => - <- %186 %184
  keep   %187 <- s7 => %187 <- s7
b3 -> b4
  move   %51 <- s7 => %51 <- s7
  move   %187 <- %51 => %187 <- %51
b4 -> b6 b5
  op     %188 <- fp => %188 <- fp
  op     %189 <- fp => %189 <- fp
  op     %190 <- %189 %28 => %190 <- %189 %28 load %28@2
  op     - <- %190 %188 => - <- %190 %188
  keep   %191 <- s7 => %191 <- s7
b5 -> b6
  move   %51 <- s7 => %51 <- s7
  move   %191 <- %51 => %191 <- %51
b6 -> b8 b7
  op     %192 <- fp => %192 <- fp
  op     %193 <- fp => %193 <- fp
  op     %194 <- %193 %29 => %194 <- %193 %29
  op     - <- %194 %192 => - <- %194 %192
  keep   %195 <- s7 => %195 <- s7
b7 -> b8
  move   %51 <- s7 => %51 <- s7
  move   %195 <- %51 => %195 <- %51
b8 -> b10 b9
  op     %196 <- fp => %196 <- fp
  op     %197 <- fp => %197 <- fp
  op     %198 <- %197 %1 => %198 <- %197 %1
  op     - <- %198 %196 => - <- %198 %196
  keep   %199 <- s7 => %199 <- s7
b9 -> b10
  move   %51 <- s7 => %51 <- s7
  move   %199 <- %51 => %199 <- %51
b10 -> b12 b11
  op     %200 <- fp => %200 <- fp
  op     %201 <- fp => %201 <- fp
  op     %202 <- %201 %48 => %202 <- %201 %48
  op     - <- %202 %200 => - <- %202 %200
  keep   %203 <- s7 => %203 <- s7
b11 -> b12
  move   %51 <- s7 => %51 <- s7
  move   %203 <- %51 => %203 <- %51
b12 -> b14 b13
  op     %204 <- fp => %204 <- fp
  op     %205 <- fp => %205 <- fp
  op     %206 <- %205 %85 => %206 <- %205 %85 load %85@4
  op     - <- %206 %204 => - <- %206 %204
  keep   %207 <- s7 => %207 <- s7
b13 -> b14
  move   %51 <- s7 => %51 <- s7
  move   %207 <- %51 => %207 <- %51
b14 -> b16 b15
  op     %208 <- fp => %208 <- fp
  op     %209 <- fp => %209 <- fp
  op     %210 <- %209 %86 => %210 <- %209 %86 load %86@5
  op     - <- %210 %208 => - <- %210 %208
  keep   %211 <- s7 => %211 <- s7
b15 -> b16
  move   %51 <- s7 => %51 <- s7
  move   %211 <- %51 => %211 <- %51
b16 -> b18 b17
  op     %212 <- fp => %212 <- fp
  op     %213 <- fp => %213 <- fp
  op     %214 <- %213 %2 => %214 <- %213 %2
  op     - <- %214 %212 => - <- %214 %212
  keep   %215 <- s7 => %215 <- s7
b17 -> b18
  move   %51 <- s7 => %51 <- s7
  move   %215 <- %51 => %215 <- %51
b18 -> b20 b19
  op     %216 <- fp => %216 <- fp
  op     %217 <- fp => %217 <- fp
  op     %218 <- %217 %49 => %218 <- %217 %49
  op     - <- %218 %216 => - <- %218 %216
  keep   %219 <- s7 => %219 <- s7
b19 -> b20
  move   %51 <- s7 => %51 <- s7
  move   %219 <- %51 => %219 <- %51
b20 -> b22 b21
  op     %220 <- fp => %220 <- fp
  op     %221 <- fp => %221 <- fp
  op     %222 <- %221 %50 => %222 <- %221 %50
  op     - <- %222 %220 => - <- %222 %220
  keep   %223 <- s7 => %223 <- s7
b21 -> b22
  move   %51 <- s7 => %51 <- s7
  move   %223 <- %51 => %223 <- %51
b22 -> b24 b23
  op     - <- s7 %51 => - <- s7 %51
  keep   %244 <- s7 => %244 <- s7
b23 -> b24
  op     %225 <- s7 => t9 <- s7
  move   %224 <- %225 => t9 <- t9
  op     %226 <- r0 => a0 <- r0
  op     %228 <- fp => a1 <- fp
  move   %227 <- %228 => a1 <- a1
  move   t9 <- %224 => t9 <- t9
  move   a0 <- %226 => a0 <- a0
  move   a1 <- %227 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %230 <- s7 => t9 <- s7
  move   %229 <- %230 => t9 <- t9
  op     %231 <- r0 => a0 <- r0
  op     %233 <- fp => a1 <- fp
  move   %232 <- %233 => a1 <- a1
  move   t9 <- %229 => t9 <- t9
  move   a0 <- %231 => a0 <- a0
  move   a1 <- %232 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %235 <- s7 => t9 <- s7
  move   %234 <- %235 => t9 <- t9
  op     %236 <- r0 => a0 <- r0
  op     %238 <- fp => a1 <- fp
  move   %237 <- %238 => a1 <- a1
  move   t9 <- %234 => t9 <- t9
  move   a0 <- %236 => a0 <- a0
  move   a1 <- %237 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %240 <- s7 => t9 <- s7
  move   %239 <- %240 => t9 <- t9
  op     %241 <- r0 => a0 <- r0
  op     %243 <- fp => a1 <- fp
  move   %242 <- %243 => a1 <- a1
  move   t9 <- %239 => t9 <- t9
  move   a0 <- %241 => a0 <- a0
  move   a1 <- %242 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     - <- r0 r0 => - <- r0 r0
  move   %244 <- r0 => %244 <- r0
b24 -> b28
  op     %245 <- r0 => %245 <- r0
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b25 -> b27 b26
  op     %247 <- s7 => t9 <- s7
  move   %246 <- %247 => t9 <- t9
  op     %248 <- r0 => a0 <- r0
  op     %249 <- r0 => %249 <- r0
  op     %249 <- %249 => %249 <- %249
  op     %250 <- %245 => %250 <- %245
  op     %251 <- %249 %250 => a1 <- %249 %250
  move   %252 <- %251 => a1 <- a1
  move   t9 <- %246 => t9 <- t9
  move   a0 <- %248 => a0 <- a0
  move   a1 <- %252 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %253 <- v0 => v0 <- v0
  move   %254 <- %253 => %254 <- v0
  op     %255 <- fp => %255 <- fp
  op     %256 <- %255 %254 => %256 <- %255 %254
  op     - <- %256 r0 => - <- %256 r0
  keep   %257 <- s7 => %258 <- s7
b26 -> b27
  move   %51 <- s7 => %51 <- s7
  move   %257 <- %51 => %258 <- %51
b27 -> b28
  move   %258 <- %257 => %258 <- %258
  op     %259 <- %245 => %245 <- %245
  move   %245 <- %259 => %245 <- %245
b28 -> b25 b29
  op     %260 <- %245 => %260 <- %245
  op     - <- %260 r0 => - <- %260 r0
  op     r0 <- r0 => r0 <- r0
b29 -> b31 b30
  move   %261 <- s7 => %261 <- s7
  move   %262 <- s7 => %262 <- s7
  op     - <- s7 %51 => - <- s7 %51
  keep   %288 <- s7 => %288 <- s7
b30 -> b31
  op     %264 <- s7 => t9 <- s7
  move   %263 <- %264 => t9 <- t9
  op     %265 <- r0 => a0 <- r0
  op     %267 <- fp => a1 <- fp
  move   %266 <- %267 => a1 <- a1
  move   t9 <- %263 => t9 <- t9
  move   a0 <- %265 => a0 <- a0
  move   a1 <- %266 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %269 <- s7 => t9 <- s7
  move   %268 <- %269 => t9 <- t9
  op     %270 <- r0 => a0 <- r0
  op     %272 <- fp => a1 <- fp
  move   %271 <- %272 => a1 <- a1
  move   t9 <- %268 => t9 <- t9
  move   a0 <- %270 => a0 <- a0
  move   a1 <- %271 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %274 <- s7 => t9 <- s7
  move   %273 <- %274 => t9 <- t9
  op     %275 <- r0 => a0 <- r0
  op     %277 <- fp => a1 <- fp
  move   %276 <- %277 => a1 <- a1
  move   t9 <- %273 => t9 <- t9
  move   a0 <- %275 => a0 <- a0
  move   a1 <- %276 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %279 <- s7 => t9 <- s7
  move   %278 <- %279 => t9 <- t9
  op     %280 <- r0 => a0 <- r0
  op     %282 <- fp => a1 <- fp
  move   %281 <- %282 => a1 <- a1
  move   t9 <- %278 => t9 <- t9
  move   a0 <- %280 => a0 <- a0
  move   a1 <- %281 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %284 <- s7 => t9 <- s7
  move   %283 <- %284 => t9 <- t9
  op     %285 <- r0 => a0 <- r0
  op     %287 <- fp => a1 <- fp
  move   %286 <- %287 => a1 <- a1
  move   t9 <- %283 => t9 <- t9
  move   a0 <- %285 => a0 <- a0
  move   a1 <- %286 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     - <- r0 r0 => - <- r0 r0
  move   %288 <- r0 => %288 <- r0
b31 ->
  op     %290 <- s7 => t9 <- s7
  move   %289 <- %290 => t9 <- t9
  op     %291 <- r0 => a0 <- r0
  op     %293 <- fp => a1 <- fp
  move   %292 <- %293 => a1 <- a1
  move   t9 <- %289 => t9 <- t9
  move   a0 <- %291 => a0 <- a0
  move   a1 <- %292 => a1 <- a1
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %294 <- v0 => v0 <- v0
  move   %295 <- %294 => %298 <- v0
  move   %296 <- %295 => %298 <- %298
  move   %297 <- %296 => %298 <- %298
  move   %298 <- %297 => %298 <- %298
  move   v0 <- r0 => v0 <- r0
",
    );
}

/// pskernel: the attempt after spilling, starting from the renamed operands.
#[test]
fn kernel_check_hardwired_addresses_after_spill() {
    check(
        r"
vregs 313
b0 -> b2 b1
  op     %0 <- r0 => v1 <- r0
  op     %1 <- r0 => v1 <- r0
  op     %2 <- r0 => v1 <- r0
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   v0 <- v0 => v0 <- v0 eliminated
  move   %0 <- v0 => v0 <- v0 eliminated
  op     %8 <- r0 => v1 <- r0
  op     %8 <- %8 => v1 <- v1
  op     %9 <- %0 => a0 <- v0
  op     %0 <- %8 %9 => v1 <- v1 a0
  op     - <- %0 sp => - <- v1 sp
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   v0 <- v0 => v0 <- v0 eliminated
  move   %1 <- v0 => v0 <- v0 eliminated
  op     %16 <- r0 => v1 <- r0
  op     %16 <- %16 => v1 <- v1
  op     %17 <- %1 => a0 <- v0
  op     %1 <- %16 %17 => s2 <- v1 a0
  move   %1 <- %1 => s2 <- s2 eliminated
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   v0 <- v0 => v0 <- v0 eliminated
  move   %2 <- v0 => v0 <- v0 eliminated
  op     %24 <- r0 => v1 <- r0
  op     %24 <- %24 => v1 <- v1
  op     %25 <- %2 => a0 <- v0
  op     %2 <- %24 %25 => s5 <- v1 a0
  move   %2 <- %2 => s5 <- s5 eliminated
  op     %27 <- r0 => v1 <- r0
  op     %28 <- r0 => v1 <- r0
  op     %29 <- r0 => v1 <- r0
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     %299 <- sp => v1 <- sp
  op     a1 <- %299 => a1 <- v1
  move   a1 <- a1 => a1 <- a1 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   v0 <- v0 => v0 <- v0 eliminated
  move   %27 <- v0 => v0 <- v0 eliminated
  op     - <- %27 sp => - <- v0 sp
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     %300 <- sp => v1 <- sp
  op     a1 <- %300 => a1 <- v1
  move   a1 <- a1 => a1 <- a1 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   v0 <- v0 => v0 <- v0 eliminated
  move   %28 <- v0 => v0 <- v0 eliminated
  op     - <- %28 sp => - <- v0 sp
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     %301 <- sp => v1 <- sp
  op     a1 <- %301 => a1 <- v1
  move   a1 <- a1 => a1 <- a1 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   v0 <- v0 => v0 <- v0 eliminated
  move   %29 <- v0 => s0 <- v0
  op     %48 <- r0 => v1 <- r0
  op     %49 <- r0 => v1 <- r0
  op     %50 <- r0 => v1 <- r0
  op     %51 <- s7 => gp <- s7
  move   %51 <- %51 => gp <- gp eliminated
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  move   a1 <- %1 => a1 <- s2
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   v0 <- v0 => v0 <- v0 eliminated
  move   %48 <- v0 => s1 <- v0
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- %2 => a1 <- s5
  move   a1 <- a1 => a1 <- a1 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   v0 <- v0 => v0 <- v0 eliminated
  move   %49 <- v0 => s4 <- v0
  op     %64 <- r0 => v1 <- r0
  op     %65 <- r0 => v1 <- r0
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  move   a1 <- %49 => a1 <- s4
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   v0 <- v0 => v0 <- v0 eliminated
  move   %64 <- v0 => s3 <- v0
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- %49 => a1 <- s4
  move   a1 <- a1 => a1 <- a1 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   v0 <- v0 => v0 <- v0 eliminated
  move   %65 <- v0 => v0 <- v0 eliminated
  op     %78 <- %64 => v1 <- s3
  move   %78 <- %78 => v1 <- v1 eliminated
  op     %80 <- %65 => a0 <- v0
  move   %80 <- %80 => a0 <- a0 eliminated
  op     %81 <- %78 => v1 <- v1
  op     %50 <- %81 %80 => s3 <- v1 a0
  move   %50 <- %50 => s3 <- s3 eliminated
  move   %84 <- %50 => v1 <- s3
  move   %84 <- %84 => v1 <- v1 eliminated
  op     %85 <- r0 => v1 <- r0
  op     %86 <- r0 => v1 <- r0
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   v0 <- v0 => v0 <- v0 eliminated
  move   %92 <- v0 => v0 <- v0 eliminated
  op     - <- %92 sp => - <- v0 sp
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   v0 <- v0 => v0 <- v0 eliminated
  move   %98 <- v0 => v0 <- v0 eliminated
  op     %302 <- sp => v1 <- sp
  op     %100 <- %302 => a0 <- v1
  move   %100 <- %100 => a0 <- a0 eliminated
  op     %102 <- %98 => v1 <- v0
  move   %102 <- %102 => v1 <- v1 eliminated
  op     %103 <- r0 => a1 <- r0
  op     %103 <- %103 => a1 <- a1
  op     %104 <- %100 => a0 <- a0
  op     %85 <- %103 %104 => a0 <- a1 a0
  op     - <- %85 sp => - <- a0 sp
  op     %106 <- r0 => a0 <- r0
  op     %106 <- %106 => a0 <- a0
  op     %107 <- %102 => v1 <- v1
  op     %86 <- %106 %107 => v1 <- a0 v1
  op     - <- %86 sp => - <- v1 sp
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  op     %303 <- sp => a2 <- sp
  move   a2 <- %303 => a2 <- a2 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  move   a2 <- a2 => a2 <- a2 eliminated
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  op     %304 <- sp => a2 <- sp
  move   a2 <- %304 => a2 <- a2 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  move   a2 <- a2 => a2 <- a2 eliminated
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  op     %305 <- sp => a2 <- sp
  move   a2 <- %305 => a2 <- a2 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  move   a2 <- a2 => a2 <- a2 eliminated
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  move   a2 <- %29 => a2 <- s0
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  move   a2 <- a2 => a2 <- a2 eliminated
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  move   a2 <- %1 => a2 <- s2
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  move   a2 <- a2 => a2 <- a2 eliminated
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  move   a2 <- %48 => a2 <- s1
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  move   a2 <- a2 => a2 <- a2 eliminated
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  op     %306 <- sp => a2 <- sp
  move   a2 <- %306 => a2 <- a2 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  move   a2 <- a2 => a2 <- a2 eliminated
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  op     %307 <- sp => a2 <- sp
  move   a2 <- %307 => a2 <- a2 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  move   a2 <- a2 => a2 <- a2 eliminated
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  move   a2 <- %2 => a2 <- s5
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  move   a2 <- a2 => a2 <- a2 eliminated
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  move   a2 <- %49 => a2 <- s4
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  move   a2 <- a2 => a2 <- a2 eliminated
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  move   a2 <- %50 => a2 <- s3
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  move   a2 <- a2 => a2 <- a2 eliminated
  call3  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %180 <- fp => v1 <- fp
  op     %181 <- fp => a0 <- fp
  op     %308 <- sp => a1 <- sp
  op     %182 <- %181 %308 => a0 <- a0 a1
  op     - <- %182 %180 => - <- a0 v1
  keep   %183 <- s7 => v1 <- s7
b1 -> b2
  move   %51 <- s7 => gp <- s7
  move   %183 <- %51 => v1 <- gp
b2 -> b4 b3
  op     %184 <- fp => v1 <- fp
  op     %185 <- fp => a0 <- fp
  op     %309 <- sp => a1 <- sp
  op     %186 <- %185 %309 => a0 <- a0 a1
  op     - <- %186 %184 => - <- a0 v1
  keep   %187 <- s7 => v1 <- s7
b3 -> b4
  move   %51 <- s7 => gp <- s7
  move   %187 <- %51 => v1 <- gp
b4 -> b6 b5
  op     %188 <- fp => v1 <- fp
  op     %189 <- fp => a0 <- fp
  op     %310 <- sp => a1 <- sp
  op     %190 <- %189 %310 => a0 <- a0 a1
  op     - <- %190 %188 => - <- a0 v1
  keep   %191 <- s7 => v1 <- s7
b5 -> b6
  move   %51 <- s7 => gp <- s7
  move   %191 <- %51 => v1 <- gp
b6 -> b8 b7
  op     %192 <- fp => v1 <- fp
  op     %193 <- fp => a0 <- fp
  op     %194 <- %193 %29 => a0 <- a0 s0
  op     - <- %194 %192 => - <- a0 v1
  keep   %195 <- s7 => v1 <- s7
b7 -> b8
  move   %51 <- s7 => gp <- s7
  move   %195 <- %51 => v1 <- gp
b8 -> b10 b9
  op     %196 <- fp => v1 <- fp
  op     %197 <- fp => a0 <- fp
  op     %198 <- %197 %1 => a0 <- a0 s2
  op     - <- %198 %196 => - <- a0 v1
  keep   %199 <- s7 => v1 <- s7
b9 -> b10
  move   %51 <- s7 => gp <- s7
  move   %199 <- %51 => v1 <- gp
b10 -> b12 b11
  op     %200 <- fp => v1 <- fp
  op     %201 <- fp => a0 <- fp
  op     %202 <- %201 %48 => a0 <- a0 s1
  op     - <- %202 %200 => - <- a0 v1
  keep   %203 <- s7 => v1 <- s7
b11 -> b12
  move   %51 <- s7 => gp <- s7
  move   %203 <- %51 => v1 <- gp
b12 -> b14 b13
  op     %204 <- fp => v1 <- fp
  op     %205 <- fp => a0 <- fp
  op     %311 <- sp => a1 <- sp
  op     %206 <- %205 %311 => a0 <- a0 a1
  op     - <- %206 %204 => - <- a0 v1
  keep   %207 <- s7 => v1 <- s7
b13 -> b14
  move   %51 <- s7 => gp <- s7
  move   %207 <- %51 => v1 <- gp
b14 -> b16 b15
  op     %208 <- fp => v1 <- fp
  op     %209 <- fp => a0 <- fp
  op     %312 <- sp => a1 <- sp
  op     %210 <- %209 %312 => a0 <- a0 a1
  op     - <- %210 %208 => - <- a0 v1
  keep   %211 <- s7 => v1 <- s7
b15 -> b16
  move   %51 <- s7 => gp <- s7
  move   %211 <- %51 => v1 <- gp
b16 -> b18 b17
  op     %212 <- fp => v1 <- fp
  op     %213 <- fp => a0 <- fp
  op     %214 <- %213 %2 => a0 <- a0 s5
  op     - <- %214 %212 => - <- a0 v1
  keep   %215 <- s7 => v1 <- s7
b17 -> b18
  move   %51 <- s7 => gp <- s7
  move   %215 <- %51 => v1 <- gp
b18 -> b20 b19
  op     %216 <- fp => v1 <- fp
  op     %217 <- fp => a0 <- fp
  op     %218 <- %217 %49 => a0 <- a0 s4
  op     - <- %218 %216 => - <- a0 v1
  keep   %219 <- s7 => v1 <- s7
b19 -> b20
  move   %51 <- s7 => gp <- s7
  move   %219 <- %51 => v1 <- gp
b20 -> b22 b21
  op     %220 <- fp => v1 <- fp
  op     %221 <- fp => a0 <- fp
  op     %222 <- %221 %50 => a0 <- a0 s3
  op     - <- %222 %220 => - <- a0 v1
  keep   %223 <- s7 => v1 <- s7
b21 -> b22
  move   %51 <- s7 => gp <- s7
  move   %223 <- %51 => v1 <- gp
b22 -> b24 b23
  op     - <- s7 %51 => - <- s7 gp
  keep   %244 <- s7 => v1 <- s7
b23 -> b24
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     - <- r0 r0 => - <- r0 r0
  move   %244 <- r0 => v1 <- r0
b24 -> b28
  op     %245 <- r0 => s5 <- r0
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b25 -> b27 b26
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     %249 <- r0 => v1 <- r0
  op     %249 <- %249 => v1 <- v1
  op     %250 <- %245 => a1 <- s5
  op     a1 <- %249 %250 => a1 <- v1 a1
  move   a1 <- a1 => a1 <- a1 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   v0 <- v0 => v0 <- v0 eliminated
  move   %254 <- v0 => v0 <- v0 eliminated
  op     %255 <- fp => v1 <- fp
  op     %256 <- %255 %254 => v1 <- v1 v0
  op     - <- %256 r0 => - <- v1 r0
  keep   %258 <- s7 => v1 <- s7
b26 -> b27
  move   %51 <- s7 => gp <- s7
  move   %258 <- %51 => v1 <- gp
b27 -> b28
  move   %258 <- %258 => v1 <- v1 eliminated
  op     %245 <- %245 => s5 <- s5
  move   %245 <- %245 => s5 <- s5 eliminated
b28 -> b25 b29
  op     %260 <- %245 => v1 <- s5
  op     - <- %260 r0 => - <- v1 r0
  op     r0 <- r0 => r0 <- r0
b29 -> b31 b30
  move   %261 <- s7 => v1 <- s7
  move   %262 <- s7 => v1 <- s7
  op     - <- s7 %51 => - <- s7 gp
  keep   %288 <- s7 => v1 <- s7
b30 -> b31
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     - <- r0 r0 => - <- r0 r0
  move   %288 <- r0 => v1 <- r0
b31 ->
  op     t9 <- s7 => t9 <- s7
  move   t9 <- t9 => t9 <- t9 eliminated
  op     a0 <- r0 => a0 <- r0
  op     a1 <- fp => a1 <- fp
  move   a1 <- a1 => a1 <- a1 eliminated
  move   t9 <- t9 => t9 <- t9 eliminated
  move   a0 <- a0 => a0 <- a0 eliminated
  move   a1 <- a1 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   v0 <- v0 => v0 <- v0 eliminated
  move   %298 <- v0 => v0 <- v0 eliminated
  move   %298 <- %298 => v1 <- v0
  move   %298 <- %298 => v1 <- v1 eliminated
  move   %298 <- %298 => v1 <- v1 eliminated
  move   v0 <- r0 => v0 <- r0
saved => s0 s1 s2 s3 s4 s5 gp
",
    );
}

/// gstate: unreached code that defines a value flowing into a merge.
#[test]
fn enter_state() {
    check(
        r"
vregs 123
b0 -> b2 b1
  move   %0 <- a0 => gp <- a0
  move   %1 <- a1 => s5 <- a1
  move   %2 <- a2 => s4 <- a2
  move   %3 <- a3 => s3 <- a3
  move   %4 <- t0 => s2 <- t0
  move   %5 <- t1 => s1 <- t1
  op     %6 <- r0 => v1 <- r0
  op     %7 <- s6 => a0 <- s6
  op     %8 <- %6 %7 => v1 <- v1 a0
  op     - <- %8 s6 => - <- v1 s6
  op     %9 <- s6 => v1 <- s6
  op     %10 <- %9 => v1 <- v1
  op     - <- %10 s6 => - <- v1 s6
  op     %11 <- s7 => v1 <- s7
  op     %12 <- s6 => a0 <- s6
  op     - <- %12 %11 => - <- a0 v1
  op     r0 <- r0 => r0 <- r0
b1 -> b25
  op     - <- s7 s6 => - <- s7 s6
  op     %14 <- s7 => t9 <- s7
  move   %13 <- %14 => t9 <- t9 eliminated
  op     %16 <- s6 => a0 <- s6
  move   %15 <- %16 => a0 <- a0 eliminated
  op     %18 <- s7 => a1 <- s7
  move   %17 <- %18 => a1 <- a1 eliminated
  move   %19 <- %0 => gp <- gp eliminated
  move   %20 <- %1 => s5 <- s5 eliminated
  move   %21 <- %2 => s4 <- s4 eliminated
  move   %22 <- %3 => s3 <- s3 eliminated
  move   %23 <- %4 => s2 <- s2 eliminated
  move   %24 <- %5 => s1 <- s1 eliminated
  move   t9 <- %13 => t9 <- t9 eliminated
  move   a0 <- %15 => a0 <- a0 eliminated
  move   a1 <- %17 => a1 <- a1 eliminated
  move   a2 <- %19 => a2 <- gp
  move   a3 <- %20 => a3 <- s5
  move   t0 <- %21 => t0 <- s4
  move   t1 <- %22 => t1 <- s3
  move   t2 <- %23 => t2 <- s2
  move   t3 <- %24 => t3 <- s1
  call8  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %25 <- s7 => v1 <- s7
  op     - <- %25 s6 => - <- v1 s6
  op     %27 <- s7 => t9 <- s7
  move   %26 <- %27 => t9 <- t9 eliminated
  op     %29 <- s7 => a0 <- s7
  move   %28 <- %29 => a0 <- a0 eliminated
  op     %31 <- s7 => a1 <- s7
  move   %30 <- %31 => a1 <- a1 eliminated
  move   t9 <- %26 => t9 <- t9 eliminated
  move   a0 <- %28 => a0 <- a0 eliminated
  move   a1 <- %30 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %32 <- s7 => v0 <- s7
  move   %121 <- %32 => v0 <- v0 eliminated
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b2 -> b4 b3
  op     %34 <- s7 => v1 <- s7
  op     %33 <- %34 => v1 <- v1
  op     - <- %33 s6 => - <- v1 s6
  op     r0 <- r0 => r0 <- r0
b3 -> b25
  op     %36 <- s6 => s0 <- s6
  move   %35 <- %36 => s0 <- s0 eliminated
  op     - <- s7 s6 => - <- s7 s6
  op     %38 <- s7 => t9 <- s7
  move   %37 <- %38 => t9 <- t9 eliminated
  op     %40 <- s6 => a0 <- s6
  move   %39 <- %40 => a0 <- a0 eliminated
  op     %42 <- s7 => a1 <- s7
  move   %41 <- %42 => a1 <- a1 eliminated
  move   %43 <- %0 => a2 <- gp
  move   %44 <- %1 => a3 <- s5
  move   %45 <- %2 => t0 <- s4
  move   %46 <- %3 => t1 <- s3
  move   %47 <- %4 => t2 <- s2
  move   %48 <- %5 => t3 <- s1
  move   t9 <- %37 => t9 <- t9 eliminated
  move   a0 <- %39 => a0 <- a0 eliminated
  move   a1 <- %41 => a1 <- a1 eliminated
  move   a2 <- %43 => a2 <- a2 eliminated
  move   a3 <- %44 => a3 <- a3 eliminated
  move   t0 <- %45 => t0 <- t0 eliminated
  move   t1 <- %46 => t1 <- t1 eliminated
  move   t2 <- %47 => t2 <- t2 eliminated
  move   t3 <- %48 => t3 <- t3 eliminated
  call8  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     - <- %35 s6 => - <- s0 s6
  op     %50 <- s7 => v0 <- s7
  move   %49 <- %50 => v0 <- v0 eliminated
  move   %121 <- %49 => v0 <- v0 eliminated
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b4 -> b22 b5
  op     %51 <- s6 => v1 <- s6
  op     %52 <- s6 => a0 <- s6
  op     - <- %52 %51 => - <- a0 v1
  op     r0 <- r0 => r0 <- r0
b5 -> b12
  op     %53 <- s6 => v1 <- s6
  op     - <- %53 s6 => - <- v1 s6
  op     %55 <- s6 => s0 <- s6
  move   %54 <- %55 => s0 <- s0 eliminated
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b6 -> b7 b8
  op     %57 <- %54 => v1 <- s0
  move   %56 <- %57 => v1 <- v1 eliminated
  op     %59 <- s7 => a0 <- s7
  op     %60 <- %56 %59 => a0 <- v1 a0
  op     %61 <- s7 => a1 <- s7
  op     - <- %61 s7 %60 => - <- a1 s7 a0
  op     - <- s7 %61 => - <- s7 a1
b7 -> b9
  keep   %58 <- %61 => v1 <- a1
b8 -> b9
  op     %62 <- s7 => a0 <- s7
  op     %63 <- %56 %62 => a0 <- v1 a0
  op     %64 <- s7 => v1 <- s7
  op     - <- %64 s7 %63 => - <- v1 s7 a0
  move   %58 <- %64 => v1 <- v1 eliminated
b9 -> b11 b10
  op     - <- s7 %58 => - <- s7 v1
  keep   %68 <- s7 => v1 <- s7
b10 -> b11
  op     %66 <- %54 => t9 <- s0
  move   %65 <- %66 => t9 <- t9 eliminated
  move   t9 <- %65 => t9 <- t9 eliminated
  call0  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %67 <- v0 => v0 <- v0 eliminated
  move   %68 <- %67 => v1 <- v0
b11 -> b12
  move   %69 <- %68 => v1 <- v1 eliminated
  op     %71 <- %54 => s0 <- s0
  move   %70 <- %71 => s0 <- s0 eliminated
  move   %54 <- %70 => s0 <- s0 eliminated
b12 -> b6 b13
  op     - <- s7 %54 => - <- s7 s0
  op     r0 <- r0 => r0 <- r0
b13 -> b15 b14
  move   %72 <- s7 => v1 <- s7
  move   %73 <- s7 => v1 <- s7
  op     %74 <- r0 => v1 <- r0
  op     %75 <- s6 => a0 <- s6
  op     %76 <- %74 %75 => v1 <- v1 a0
  op     - <- %76 s6 => - <- v1 s6
  op     %78 <- s6 => s0 <- s6
  move   %77 <- %78 => s0 <- s0 eliminated
  op     %79 <- %77 => v1 <- s0
  op     - <- %79 s6 => - <- v1 s6
  op     %80 <- %77 => v1 <- s0
  op     - <- s7 %80 => - <- s7 v1
  op     r0 <- r0 => r0 <- r0
b14 -> b16
  op     - <- %77 s6 => - <- s0 s6
  move   %81 <- %77 => v1 <- s0
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b15 -> b16
  op     - <- s7 s6 => - <- s7 s6
  move   %81 <- s7 => v1 <- s7
b16 -> b18 b17
  op     %82 <- %77 => v1 <- s0
  op     - <- %82 s6 => - <- v1 s6
  op     %83 <- %77 => v1 <- s0
  op     - <- %83 s6 => - <- v1 s6
  op     %85 <- %77 => t9 <- s0
  move   %84 <- %85 => t9 <- t9 eliminated
  op     - <- s7 %84 => - <- s7 t9
  keep   %94 <- s7 => v1 <- s7
b17 -> b18
  move   %86 <- %84 => t9 <- t9 eliminated
  move   %87 <- %0 => a0 <- gp
  move   %88 <- %1 => a1 <- s5
  move   %89 <- %2 => a2 <- s4
  move   %90 <- %3 => a3 <- s3
  move   %91 <- %4 => t0 <- s2
  move   %92 <- %5 => t1 <- s1
  move   t9 <- %86 => t9 <- t9 eliminated
  move   a0 <- %87 => a0 <- a0 eliminated
  move   a1 <- %88 => a1 <- a1 eliminated
  move   a2 <- %89 => a2 <- a2 eliminated
  move   a3 <- %90 => a3 <- a3 eliminated
  move   t0 <- %91 => t0 <- t0 eliminated
  move   t1 <- %92 => t1 <- t1 eliminated
  call6  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %93 <- v0 => v0 <- v0 eliminated
  move   %94 <- %93 => v1 <- v0
b18 -> b20 b19
  move   %95 <- %94 => v1 <- v1 eliminated
  op     %97 <- %77 => t9 <- s0
  move   %96 <- %97 => t9 <- t9 eliminated
  op     - <- s7 %96 => - <- s7 t9
  keep   %100 <- s7 => v1 <- s7
b19 -> b20
  move   %98 <- %96 => t9 <- t9 eliminated
  move   t9 <- %98 => t9 <- t9 eliminated
  call0  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %99 <- v0 => v0 <- v0 eliminated
  move   %100 <- %99 => v1 <- v0
b20 ->
  move   %101 <- %100 => v1 <- v1 eliminated
  op     %102 <- s6 => v1 <- s6
  op     sp <- %102 => sp <- v1
  op     t9 <- %77 => t9 <- s0
  move   a0 <- %0 => a0 <- gp
  move   a1 <- %1 => a1 <- s5
  move   a2 <- %2 => a2 <- s4
  move   a3 <- %3 => a3 <- s3
  op     ra <- s7 => ra <- s7
  op     - <- t9 => - <- t9
  keep   t0 <- %4 => t0 <- s2
b21 -> b25
  move   %103 <- t0 => t0 <- t0 eliminated
  move   %121 <- %103 => v0 <- t0
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b22 -> b24 b23
  op     - <- s7 s6 => - <- s7 s6
  op     %105 <- s7 => t9 <- s7
  move   %104 <- %105 => t9 <- t9 eliminated
  op     %107 <- s6 => a0 <- s6
  move   %106 <- %107 => a0 <- a0 eliminated
  op     %109 <- s7 => a1 <- s7
  move   %108 <- %109 => a1 <- a1 eliminated
  move   %110 <- %0 => a2 <- gp
  move   %111 <- %1 => a3 <- s5
  move   %112 <- %2 => t0 <- s4
  move   %113 <- %3 => t1 <- s3
  move   %114 <- %4 => t2 <- s2
  move   %115 <- %5 => t3 <- s1
  move   t9 <- %104 => t9 <- t9 eliminated
  move   a0 <- %106 => a0 <- a0 eliminated
  move   a1 <- %108 => a1 <- a1 eliminated
  move   a2 <- %110 => a2 <- a2 eliminated
  move   a3 <- %111 => a3 <- a3 eliminated
  move   t0 <- %112 => t0 <- t0 eliminated
  move   t1 <- %113 => t1 <- t1 eliminated
  move   t2 <- %114 => t2 <- t2 eliminated
  move   t3 <- %115 => t3 <- t3 eliminated
  call8  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  op     %116 <- s7 => v1 <- s7
  op     %118 <- s6 => a0 <- s6
  op     %117 <- %118 => a0 <- a0
  op     - <- %117 %116 => - <- a0 v1
  keep   %120 <- s7 => v0 <- s7
b23 -> b24
  op     %119 <- s7 => v0 <- s7
  op     - <- %119 sp => - <- v0 sp
  move   %120 <- %119 => v0 <- v0 eliminated
b24 -> b25
  move   %121 <- %120 => v0 <- v0 eliminated
b25 ->
  move   %122 <- %121 => v0 <- v0 eliminated
  move   v0 <- %122 => v0 <- v0 eliminated
saved => s0 s1 s2 s3 s4 s5 gp
",
    );
}

/// gkernel: enum to string, a long chain of merges.
#[test]
fn stream_process_mask() {
    check(
        r"
vregs 239
b0 -> b2 b1
  move   %0 <- a0 => gp <- a0
  move   %1 <- a1 => s5 <- a1
  move   %2 <- %1 => s4 <- s5
  op     %3 <- => v1 <-
  op     %4 <- => a0 <-
  op     %5 <- %4 %2 => a0 <- a0 s4
  op     - <- %5 %3 => - <- a0 v1
  keep   %12 <- s7 => v1 <- s7
b1 -> b2
  op     %7 <- s7 => t9 <- s7
  move   %6 <- %7 => t9 <- t9 eliminated
  move   %8 <- %0 => a0 <- gp
  op     %10 <- fp => a1 <- fp
  move   %9 <- %10 => a1 <- a1 eliminated
  move   t9 <- %6 => t9 <- t9 eliminated
  move   a0 <- %8 => a0 <- a0 eliminated
  move   a1 <- %9 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %11 <- v0 => v0 <- v0 eliminated
  move   %12 <- %11 => v1 <- v0
b2 -> b4 b3
  op     %13 <- => v1 <-
  op     %14 <- => a0 <-
  op     %15 <- %14 %2 => a0 <- a0 s4
  op     - <- %15 %13 => - <- a0 v1
  keep   %22 <- s7 => v1 <- s7
b3 -> b4
  op     %17 <- s7 => t9 <- s7
  move   %16 <- %17 => t9 <- t9 eliminated
  move   %18 <- %0 => a0 <- gp
  op     %20 <- fp => a1 <- fp
  move   %19 <- %20 => a1 <- a1 eliminated
  move   t9 <- %16 => t9 <- t9 eliminated
  move   a0 <- %18 => a0 <- a0 eliminated
  move   a1 <- %19 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %21 <- v0 => v0 <- v0 eliminated
  move   %22 <- %21 => v1 <- v0
b4 -> b6 b5
  op     %23 <- => v1 <-
  op     %24 <- => a0 <-
  op     %25 <- %24 %2 => a0 <- a0 s4
  op     - <- %25 %23 => - <- a0 v1
  keep   %32 <- s7 => v1 <- s7
b5 -> b6
  op     %27 <- s7 => t9 <- s7
  move   %26 <- %27 => t9 <- t9 eliminated
  move   %28 <- %0 => a0 <- gp
  op     %30 <- fp => a1 <- fp
  move   %29 <- %30 => a1 <- a1 eliminated
  move   t9 <- %26 => t9 <- t9 eliminated
  move   a0 <- %28 => a0 <- a0 eliminated
  move   a1 <- %29 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %31 <- v0 => v0 <- v0 eliminated
  move   %32 <- %31 => v1 <- v0
b6 -> b8 b7
  op     %33 <- => v1 <-
  op     %34 <- => a0 <-
  op     %35 <- %34 %2 => a0 <- a0 s4
  op     - <- %35 %33 => - <- a0 v1
  keep   %42 <- s7 => v1 <- s7
b7 -> b8
  op     %37 <- s7 => t9 <- s7
  move   %36 <- %37 => t9 <- t9 eliminated
  move   %38 <- %0 => a0 <- gp
  op     %40 <- fp => a1 <- fp
  move   %39 <- %40 => a1 <- a1 eliminated
  move   t9 <- %36 => t9 <- t9 eliminated
  move   a0 <- %38 => a0 <- a0 eliminated
  move   a1 <- %39 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %41 <- v0 => v0 <- v0 eliminated
  move   %42 <- %41 => v1 <- v0
b8 -> b10 b9
  op     %43 <- => v1 <-
  op     %44 <- => a0 <-
  op     %45 <- %44 %2 => a0 <- a0 s4
  op     - <- %45 %43 => - <- a0 v1
  keep   %52 <- s7 => v1 <- s7
b9 -> b10
  op     %47 <- s7 => t9 <- s7
  move   %46 <- %47 => t9 <- t9 eliminated
  move   %48 <- %0 => a0 <- gp
  op     %50 <- fp => a1 <- fp
  move   %49 <- %50 => a1 <- a1 eliminated
  move   t9 <- %46 => t9 <- t9 eliminated
  move   a0 <- %48 => a0 <- a0 eliminated
  move   a1 <- %49 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %51 <- v0 => v0 <- v0 eliminated
  move   %52 <- %51 => v1 <- v0
b10 -> b12 b11
  op     %53 <- => v1 <-
  op     %54 <- => a0 <-
  op     %55 <- %54 %2 => a0 <- a0 s4
  op     - <- %55 %53 => - <- a0 v1
  keep   %62 <- s7 => v1 <- s7
b11 -> b12
  op     %57 <- s7 => t9 <- s7
  move   %56 <- %57 => t9 <- t9 eliminated
  move   %58 <- %0 => a0 <- gp
  op     %60 <- fp => a1 <- fp
  move   %59 <- %60 => a1 <- a1 eliminated
  move   t9 <- %56 => t9 <- t9 eliminated
  move   a0 <- %58 => a0 <- a0 eliminated
  move   a1 <- %59 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %61 <- v0 => v0 <- v0 eliminated
  move   %62 <- %61 => v1 <- v0
b12 -> b14 b13
  op     %63 <- => v1 <-
  op     %64 <- => a0 <-
  op     %65 <- %64 %2 => a0 <- a0 s4
  op     - <- %65 %63 => - <- a0 v1
  keep   %72 <- s7 => v1 <- s7
b13 -> b14
  op     %67 <- s7 => t9 <- s7
  move   %66 <- %67 => t9 <- t9 eliminated
  move   %68 <- %0 => a0 <- gp
  op     %70 <- fp => a1 <- fp
  move   %69 <- %70 => a1 <- a1 eliminated
  move   t9 <- %66 => t9 <- t9 eliminated
  move   a0 <- %68 => a0 <- a0 eliminated
  move   a1 <- %69 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %71 <- v0 => v0 <- v0 eliminated
  move   %72 <- %71 => v1 <- v0
b14 -> b16 b15
  op     %73 <- => v1 <-
  op     %74 <- => a0 <-
  op     %75 <- %74 %2 => a0 <- a0 s4
  op     - <- %75 %73 => - <- a0 v1
  keep   %82 <- s7 => v1 <- s7
b15 -> b16
  op     %77 <- s7 => t9 <- s7
  move   %76 <- %77 => t9 <- t9 eliminated
  move   %78 <- %0 => a0 <- gp
  op     %80 <- fp => a1 <- fp
  move   %79 <- %80 => a1 <- a1 eliminated
  move   t9 <- %76 => t9 <- t9 eliminated
  move   a0 <- %78 => a0 <- a0 eliminated
  move   a1 <- %79 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %81 <- v0 => v0 <- v0 eliminated
  move   %82 <- %81 => v1 <- v0
b16 -> b18 b17
  op     %83 <- => v1 <-
  op     %84 <- => a0 <-
  op     %85 <- %84 %2 => a0 <- a0 s4
  op     - <- %85 %83 => - <- a0 v1
  keep   %92 <- s7 => v1 <- s7
b17 -> b18
  op     %87 <- s7 => t9 <- s7
  move   %86 <- %87 => t9 <- t9 eliminated
  move   %88 <- %0 => a0 <- gp
  op     %90 <- fp => a1 <- fp
  move   %89 <- %90 => a1 <- a1 eliminated
  move   t9 <- %86 => t9 <- t9 eliminated
  move   a0 <- %88 => a0 <- a0 eliminated
  move   a1 <- %89 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %91 <- v0 => v0 <- v0 eliminated
  move   %92 <- %91 => v1 <- v0
b18 -> b20 b19
  op     %93 <- r0 => v1 <- r0
  op     %94 <- %2 => a0 <- s4
  op     - <- %94 %93 => - <- a0 v1
  keep   %101 <- s7 => v1 <- s7
b19 -> b20
  op     %96 <- s7 => t9 <- s7
  move   %95 <- %96 => t9 <- t9 eliminated
  move   %97 <- %0 => a0 <- gp
  op     %99 <- fp => a1 <- fp
  move   %98 <- %99 => a1 <- a1 eliminated
  move   t9 <- %95 => t9 <- t9 eliminated
  move   a0 <- %97 => a0 <- a0 eliminated
  move   a1 <- %98 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %100 <- v0 => v0 <- v0 eliminated
  move   %101 <- %100 => v1 <- v0
b20 -> b22 b21
  op     %102 <- r0 => v1 <- r0
  op     %103 <- %2 => a0 <- s4
  op     - <- %103 %102 => - <- a0 v1
  keep   %110 <- s7 => v1 <- s7
b21 -> b22
  op     %105 <- s7 => t9 <- s7
  move   %104 <- %105 => t9 <- t9 eliminated
  move   %106 <- %0 => a0 <- gp
  op     %108 <- fp => a1 <- fp
  move   %107 <- %108 => a1 <- a1 eliminated
  move   t9 <- %104 => t9 <- t9 eliminated
  move   a0 <- %106 => a0 <- a0 eliminated
  move   a1 <- %107 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %109 <- v0 => v0 <- v0 eliminated
  move   %110 <- %109 => v1 <- v0
b22 -> b24 b23
  op     %111 <- r0 => v1 <- r0
  op     %112 <- %2 => a0 <- s4
  op     - <- %112 %111 => - <- a0 v1
  keep   %119 <- s7 => v1 <- s7
b23 -> b24
  op     %114 <- s7 => t9 <- s7
  move   %113 <- %114 => t9 <- t9 eliminated
  move   %115 <- %0 => a0 <- gp
  op     %117 <- fp => a1 <- fp
  move   %116 <- %117 => a1 <- a1 eliminated
  move   t9 <- %113 => t9 <- t9 eliminated
  move   a0 <- %115 => a0 <- a0 eliminated
  move   a1 <- %116 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %118 <- v0 => v0 <- v0 eliminated
  move   %119 <- %118 => v1 <- v0
b24 -> b26 b25
  op     %120 <- r0 => v1 <- r0
  op     %121 <- %2 => a0 <- s4
  op     - <- %121 %120 => - <- a0 v1
  keep   %128 <- s7 => v1 <- s7
b25 -> b26
  op     %123 <- s7 => t9 <- s7
  move   %122 <- %123 => t9 <- t9 eliminated
  move   %124 <- %0 => a0 <- gp
  op     %126 <- fp => a1 <- fp
  move   %125 <- %126 => a1 <- a1 eliminated
  move   t9 <- %122 => t9 <- t9 eliminated
  move   a0 <- %124 => a0 <- a0 eliminated
  move   a1 <- %125 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %127 <- v0 => v0 <- v0 eliminated
  move   %128 <- %127 => v1 <- v0
b26 -> b28 b27
  op     %129 <- r0 => v1 <- r0
  op     %130 <- %2 => a0 <- s4
  op     - <- %130 %129 => - <- a0 v1
  keep   %137 <- s7 => v1 <- s7
b27 -> b28
  op     %132 <- s7 => t9 <- s7
  move   %131 <- %132 => t9 <- t9 eliminated
  move   %133 <- %0 => a0 <- gp
  op     %135 <- fp => a1 <- fp
  move   %134 <- %135 => a1 <- a1 eliminated
  move   t9 <- %131 => t9 <- t9 eliminated
  move   a0 <- %133 => a0 <- a0 eliminated
  move   a1 <- %134 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %136 <- v0 => v0 <- v0 eliminated
  move   %137 <- %136 => v1 <- v0
b28 -> b30 b29
  op     %138 <- r0 => v1 <- r0
  op     %139 <- %2 => a0 <- s4
  op     - <- %139 %138 => - <- a0 v1
  keep   %146 <- s7 => v1 <- s7
b29 -> b30
  op     %141 <- s7 => t9 <- s7
  move   %140 <- %141 => t9 <- t9 eliminated
  move   %142 <- %0 => a0 <- gp
  op     %144 <- fp => a1 <- fp
  move   %143 <- %144 => a1 <- a1 eliminated
  move   t9 <- %140 => t9 <- t9 eliminated
  move   a0 <- %142 => a0 <- a0 eliminated
  move   a1 <- %143 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %145 <- v0 => v0 <- v0 eliminated
  move   %146 <- %145 => v1 <- v0
b30 -> b32 b31
  op     %147 <- r0 => v1 <- r0
  op     %148 <- %2 => a0 <- s4
  op     - <- %148 %147 => - <- a0 v1
  keep   %155 <- s7 => v1 <- s7
b31 -> b32
  op     %150 <- s7 => t9 <- s7
  move   %149 <- %150 => t9 <- t9 eliminated
  move   %151 <- %0 => a0 <- gp
  op     %153 <- fp => a1 <- fp
  move   %152 <- %153 => a1 <- a1 eliminated
  move   t9 <- %149 => t9 <- t9 eliminated
  move   a0 <- %151 => a0 <- a0 eliminated
  move   a1 <- %152 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %154 <- v0 => v0 <- v0 eliminated
  move   %155 <- %154 => v1 <- v0
b32 -> b34 b33
  op     %156 <- r0 => v1 <- r0
  op     %157 <- %2 => a0 <- s4
  op     - <- %157 %156 => - <- a0 v1
  keep   %164 <- s7 => v1 <- s7
b33 -> b34
  op     %159 <- s7 => t9 <- s7
  move   %158 <- %159 => t9 <- t9 eliminated
  move   %160 <- %0 => a0 <- gp
  op     %162 <- fp => a1 <- fp
  move   %161 <- %162 => a1 <- a1 eliminated
  move   t9 <- %158 => t9 <- t9 eliminated
  move   a0 <- %160 => a0 <- a0 eliminated
  move   a1 <- %161 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %163 <- v0 => v0 <- v0 eliminated
  move   %164 <- %163 => v1 <- v0
b34 -> b36 b35
  op     %165 <- r0 => v1 <- r0
  op     %166 <- %2 => a0 <- s4
  op     - <- %166 %165 => - <- a0 v1
  keep   %173 <- s7 => v1 <- s7
b35 -> b36
  op     %168 <- s7 => t9 <- s7
  move   %167 <- %168 => t9 <- t9 eliminated
  move   %169 <- %0 => a0 <- gp
  op     %171 <- fp => a1 <- fp
  move   %170 <- %171 => a1 <- a1 eliminated
  move   t9 <- %167 => t9 <- t9 eliminated
  move   a0 <- %169 => a0 <- a0 eliminated
  move   a1 <- %170 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %172 <- v0 => v0 <- v0 eliminated
  move   %173 <- %172 => v1 <- v0
b36 -> b38 b37
  op     %174 <- r0 => v1 <- r0
  op     %175 <- %2 => a0 <- s4
  op     - <- %175 %174 => - <- a0 v1
  keep   %182 <- s7 => v1 <- s7
b37 -> b38
  op     %177 <- s7 => t9 <- s7
  move   %176 <- %177 => t9 <- t9 eliminated
  move   %178 <- %0 => a0 <- gp
  op     %180 <- fp => a1 <- fp
  move   %179 <- %180 => a1 <- a1 eliminated
  move   t9 <- %176 => t9 <- t9 eliminated
  move   a0 <- %178 => a0 <- a0 eliminated
  move   a1 <- %179 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %181 <- v0 => v0 <- v0 eliminated
  move   %182 <- %181 => v1 <- v0
b38 -> b40 b39
  op     %183 <- r0 => v1 <- r0
  op     %184 <- %2 => a0 <- s4
  op     - <- %184 %183 => - <- a0 v1
  keep   %191 <- s7 => v1 <- s7
b39 -> b40
  op     %186 <- s7 => t9 <- s7
  move   %185 <- %186 => t9 <- t9 eliminated
  move   %187 <- %0 => a0 <- gp
  op     %189 <- fp => a1 <- fp
  move   %188 <- %189 => a1 <- a1 eliminated
  move   t9 <- %185 => t9 <- t9 eliminated
  move   a0 <- %187 => a0 <- a0 eliminated
  move   a1 <- %188 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %190 <- v0 => v0 <- v0 eliminated
  move   %191 <- %190 => v1 <- v0
b40 -> b42 b41
  op     %192 <- r0 => v1 <- r0
  op     %193 <- %2 => a0 <- s4
  op     - <- %193 %192 => - <- a0 v1
  keep   %200 <- s7 => v1 <- s7
b41 -> b42
  op     %195 <- s7 => t9 <- s7
  move   %194 <- %195 => t9 <- t9 eliminated
  move   %196 <- %0 => a0 <- gp
  op     %198 <- fp => a1 <- fp
  move   %197 <- %198 => a1 <- a1 eliminated
  move   t9 <- %194 => t9 <- t9 eliminated
  move   a0 <- %196 => a0 <- a0 eliminated
  move   a1 <- %197 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %199 <- v0 => v0 <- v0 eliminated
  move   %200 <- %199 => v1 <- v0
b42 -> b44 b43
  op     %201 <- r0 => v1 <- r0
  op     %202 <- %2 => a0 <- s4
  op     - <- %202 %201 => - <- a0 v1
  keep   %209 <- s7 => v1 <- s7
b43 -> b44
  op     %204 <- s7 => t9 <- s7
  move   %203 <- %204 => t9 <- t9 eliminated
  move   %205 <- %0 => a0 <- gp
  op     %207 <- fp => a1 <- fp
  move   %206 <- %207 => a1 <- a1 eliminated
  move   t9 <- %203 => t9 <- t9 eliminated
  move   a0 <- %205 => a0 <- a0 eliminated
  move   a1 <- %206 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %208 <- v0 => v0 <- v0 eliminated
  move   %209 <- %208 => v1 <- v0
b44 -> b46 b45
  op     %210 <- r0 => v1 <- r0
  op     %211 <- %2 => a0 <- s4
  op     - <- %211 %210 => - <- a0 v1
  keep   %218 <- s7 => v1 <- s7
b45 -> b46
  op     %213 <- s7 => t9 <- s7
  move   %212 <- %213 => t9 <- t9 eliminated
  move   %214 <- %0 => a0 <- gp
  op     %216 <- fp => a1 <- fp
  move   %215 <- %216 => a1 <- a1 eliminated
  move   t9 <- %212 => t9 <- t9 eliminated
  move   a0 <- %214 => a0 <- a0 eliminated
  move   a1 <- %215 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %217 <- v0 => v0 <- v0 eliminated
  move   %218 <- %217 => v1 <- v0
b46 -> b48 b47
  op     %219 <- r0 => v1 <- r0
  op     %220 <- %2 => a0 <- s4
  op     - <- %220 %219 => - <- a0 v1
  keep   %227 <- s7 => v1 <- s7
b47 -> b48
  op     %222 <- s7 => t9 <- s7
  move   %221 <- %222 => t9 <- t9 eliminated
  move   %223 <- %0 => a0 <- gp
  op     %225 <- fp => a1 <- fp
  move   %224 <- %225 => a1 <- a1 eliminated
  move   t9 <- %221 => t9 <- t9 eliminated
  move   a0 <- %223 => a0 <- a0 eliminated
  move   a1 <- %224 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %226 <- v0 => v0 <- v0 eliminated
  move   %227 <- %226 => v1 <- v0
b48 -> b50 b49
  op     %228 <- r0 => v1 <- r0
  op     %229 <- %2 => a0 <- s4
  op     - <- %229 %228 => - <- a0 v1
  keep   %236 <- s7 => v1 <- s7
b49 -> b50
  op     %231 <- s7 => t9 <- s7
  move   %230 <- %231 => t9 <- t9 eliminated
  move   %232 <- %0 => gp <- gp eliminated
  op     %234 <- fp => a1 <- fp
  move   %233 <- %234 => a1 <- a1 eliminated
  move   t9 <- %230 => t9 <- t9 eliminated
  move   a0 <- %232 => a0 <- gp
  move   a1 <- %233 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %235 <- v0 => v0 <- v0 eliminated
  move   %236 <- %235 => v1 <- v0
b50 ->
  move   %237 <- %236 => v1 <- v1 eliminated
  move   %238 <- %1 => s5 <- s5 eliminated
  move   v0 <- %238 => v0 <- s5
saved => s4 s5 gp
",
    );
}

/// gstring: inline min, and unreached blocks.
#[test]
fn string_less() {
    check(
        r"
vregs 37 single %24
b0 -> b8
  move   %0 <- a0 => gp <- a0
  move   %1 <- a1 => s5 <- a1
  move   %2 <- %0 => a0 <- gp
  op     %5 <- s7 => v1 <- s7
  op     %4 <- %5 => t9 <- v1
  move   %3 <- %4 => t9 <- t9 eliminated
  move   t9 <- %3 => t9 <- t9 eliminated
  move   a0 <- %2 => a0 <- a0 eliminated
  call1  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %6 <- v0 => v0 <- v0 eliminated
  move   %7 <- %6 => v1 <- v0
  copy   %8 <- %7 => s4 <- v1
  move   %9 <- %1 => a0 <- s5
  op     %12 <- s7 => v1 <- s7
  op     %11 <- %12 => t9 <- v1
  move   %10 <- %11 => t9 <- t9 eliminated
  move   t9 <- %10 => t9 <- t9 eliminated
  move   a0 <- %9 => a0 <- a0 eliminated
  call1  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %13 <- v0 => v0 <- v0 eliminated
  move   %14 <- %13 => v1 <- v0
  move   %15 <- %14 => v1 <- v1 eliminated
  op     %16 <- %8 %15 => a0 <- s4 v1
  op     - <- %8 %15 %16 => - <- s4 v1 a0
  move   %17 <- %8 => s4 <- s4 eliminated
  op     %18 <- r0 => v1 <- r0
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b1 -> b4 b2
  op     %20 <- %18 %0 => a0 <- v1 gp
  op     %19 <- %20 => a0 <- a0
  op     %22 <- %18 %1 => a1 <- v1 s5
  op     %21 <- %22 => a1 <- a1
  op     %23 <- %19 %21 => a0 <- a0 a1
  op     - <- %23 r0 => - <- a0 r0
  keep   %31 <- s7 => a0 <- s7
b2 -> b10
  op     %25 <- s7 => v1 <- s7
  keep   %24 <- %25 => v0 <- v1
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b3 -> b7
  move   %31 <- r0 => v1 <- r0
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b4 -> b7 b5
  op     %27 <- %18 %1 => a0 <- v1 s5
  op     %26 <- %27 => a0 <- a0
  op     %29 <- %18 %0 => a1 <- v1 gp
  op     %28 <- %29 => a1 <- a1
  op     %30 <- %26 %28 => a0 <- a0 a1
  op     - <- %30 r0 => - <- a0 r0
  keep   %31 <- s7 => a0 <- s7
b5 -> b10
  keep   %24 <- s7 => v0 <- s7
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b6 -> b7
  move   %31 <- r0 => v1 <- r0
b7 -> b8
  op     %32 <- %18 => v1 <- v1
  move   %18 <- %32 => v1 <- v1 eliminated
b8 -> b1 b9
  op     %33 <- %18 %17 => a0 <- v1 s4
  op     - <- %33 r0 => - <- a0 r0
  op     r0 <- r0 => r0 <- r0
b9 -> b10
  move   %34 <- s7 => v1 <- s7
  move   %35 <- s7 => v1 <- s7
  move   %36 <- s7 => v0 <- s7
  move   %24 <- %36 => v0 <- v0 eliminated
b10 ->
  move   v0 <- %24 => v0 <- v0 eliminated
saved => s4 s5 gp
",
    );
}

/// gstring: many loops and merges, no calls.
#[test]
fn string_to_int() {
    check(
        r"
vregs 131
b0 -> b48 b1
  move   %0 <- a0 => a0 <- a0 eliminated
  op     %2 <- %0 => a0 <- a0
  move   %1 <- %2 => a0 <- a0 eliminated
  op     %3 <- r0 => v0 <- r0
  move   %4 <- s7 => v1 <- s7
  op     %5 <- r0 => a1 <- r0
  op     %6 <- %1 => a2 <- a0
  op     - <- %6 %5 => - <- a2 a1
  op     r0 <- r0 => r0 <- r0
b1 -> b2 b3
  op     %8 <- %1 => a0 <- a0
  move   %7 <- %8 => a0 <- a0 eliminated
  op     %10 <- %7 => a1 <- a0
  op     %11 <- %10 => a1 <- a1
  op     %12 <- s7 => a2 <- s7
  op     - <- %12 s7 %11 => - <- a2 s7 a1
  op     - <- s7 %12 => - <- s7 a2
b2 -> b4
  keep   %9 <- %12 => a1 <- a2
b3 -> b4
  op     %13 <- %7 => a1 <- a0
  op     %14 <- %13 => a2 <- a1
  op     %15 <- s7 => a1 <- s7
  op     - <- %15 s7 %14 => - <- a1 s7 a2
  move   %9 <- %15 => a1 <- a1 eliminated
b4 -> b36 b5
  op     - <- s7 %9 => - <- s7 a1
  keep   %104 <- s7 => a1 <- s7
b5 -> b7 b6
  op     %17 <- %7 => a0 <- a0
  move   %16 <- %17 => a0 <- a0 eliminated
  op     %18 <- r0 => a1 <- r0
  op     %19 <- %16 => a2 <- a0
  op     - <- %19 %18 => - <- a2 a1
  keep   %22 <- s7 => a1 <- s7
b6 -> b7
  op     %20 <- s7 => v1 <- s7
  move   %4 <- %20 => v1 <- v1 eliminated
  op     %21 <- %16 => a0 <- a0
  move   %16 <- %21 => a0 <- a0 eliminated
  move   %22 <- %16 => a1 <- a0
b7 -> b20
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b8 -> b9 b10
  op     %24 <- %16 => a1 <- a0
  op     %25 <- %24 => a1 <- a1
  op     %26 <- s7 => a2 <- s7
  op     - <- %26 s7 %25 => - <- a2 s7 a1
  op     - <- s7 %26 => - <- s7 a2
b9 -> b11
  keep   %23 <- %26 => a1 <- a2
b10 -> b11
  op     %27 <- r0 => a1 <- r0
  op     %28 <- %16 => a2 <- a0
  op     %29 <- %27 %28 => a2 <- a1 a2
  op     %30 <- s7 => a1 <- s7
  op     - <- %30 s7 %29 => - <- a1 s7 a2
  move   %23 <- %30 => a1 <- a1 eliminated
b11 -> b13 b12
  op     - <- s7 %23 => - <- s7 a1
  op     r0 <- r0 => r0 <- r0
b12 -> b19
  op     %31 <- %16 => a1 <- a0
  op     %32 <- %31 => a1 <- a1
  op     %33 <- %3 => a2 <- v0
  op     %34 <- %32 %33 => v0 <- a1 a2
  move   %3 <- %34 => v0 <- v0 eliminated
  move   %51 <- %3 => a1 <- v0
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b13 -> b14 b15
  op     %36 <- %16 => a1 <- a0
  op     %37 <- %36 => a1 <- a1
  op     %38 <- s7 => a2 <- s7
  op     - <- %38 s7 %37 => - <- a2 s7 a1
  op     - <- s7 %38 => - <- s7 a2
b14 -> b16
  keep   %35 <- %38 => a1 <- a2
b15 -> b16
  op     %39 <- r0 => a1 <- r0
  op     %40 <- %16 => a2 <- a0
  op     %41 <- %39 %40 => a2 <- a1 a2
  op     %42 <- s7 => a1 <- s7
  op     - <- %42 s7 %41 => - <- a1 s7 a2
  move   %35 <- %42 => a1 <- a1 eliminated
b16 -> b18 b17
  op     - <- s7 %35 => - <- s7 a1
  op     r0 <- r0 => r0 <- r0
b17 -> b19
  op     %43 <- %16 => a1 <- a0
  op     %44 <- %43 => a1 <- a1
  op     %45 <- %3 => a2 <- v0
  op     %46 <- %44 %45 => v0 <- a1 a2
  move   %3 <- %46 => v0 <- v0 eliminated
  move   %51 <- %3 => a1 <- v0
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b18 -> b19
  op     %47 <- %16 => a1 <- a0
  op     %48 <- %47 => a1 <- a1
  op     %49 <- %3 => a2 <- v0
  op     %50 <- %48 %49 => v0 <- a1 a2
  move   %3 <- %50 => v0 <- v0 eliminated
  move   %51 <- %3 => a1 <- v0
b19 -> b20
  op     %52 <- %16 => a0 <- a0
  move   %16 <- %52 => a0 <- a0 eliminated
b20 -> b21 b22
  op     %55 <- %16 => a1 <- a0
  op     %56 <- %55 => a1 <- a1
  op     %57 <- s7 => a2 <- s7
  op     - <- %57 s7 %56 => - <- a2 s7 a1
  op     - <- s7 %57 => - <- s7 a2
b21 -> b23
  keep   %54 <- %57 => a1 <- a2
b22 -> b23
  op     %58 <- r0 => a1 <- r0
  op     %59 <- %16 => a2 <- a0
  op     %60 <- %58 %59 => a2 <- a1 a2
  op     %61 <- s7 => a1 <- s7
  op     - <- %61 s7 %60 => - <- a1 s7 a2
  move   %54 <- %61 => a1 <- a1 eliminated
b23 -> b24 b25
  op     - <- s7 %54 => - <- s7 a1
b24 -> b34
  keep   %53 <- %54 => a1 <- a1
b25 -> b26 b27
  op     %63 <- %16 => a1 <- a0
  op     %64 <- %63 => a1 <- a1
  op     %65 <- s7 => a2 <- s7
  op     - <- %65 s7 %64 => - <- a2 s7 a1
  op     - <- s7 %65 => - <- s7 a2
b26 -> b28
  keep   %62 <- %65 => a1 <- a2
b27 -> b28
  op     %66 <- r0 => a1 <- r0
  op     %67 <- %16 => a2 <- a0
  op     %68 <- %66 %67 => a2 <- a1 a2
  op     %69 <- s7 => a1 <- s7
  op     - <- %69 s7 %68 => - <- a1 s7 a2
  move   %62 <- %69 => a1 <- a1 eliminated
b28 -> b29 b30
  op     - <- s7 %62 => - <- s7 a1
b29 -> b34
  keep   %53 <- %62 => a1 <- a1
b30 -> b31 b32
  op     %71 <- %16 => a1 <- a0
  op     %72 <- %71 => a1 <- a1
  op     %73 <- s7 => a2 <- s7
  op     - <- %73 s7 %72 => - <- a2 s7 a1
  op     - <- s7 %73 => - <- s7 a2
b31 -> b33
  keep   %70 <- %73 => a1 <- a2
b32 -> b33
  op     %74 <- r0 => a1 <- r0
  op     %75 <- %16 => a2 <- a0
  op     %76 <- %74 %75 => a2 <- a1 a2
  op     %77 <- s7 => a1 <- s7
  op     - <- %77 s7 %76 => - <- a1 s7 a2
  move   %70 <- %77 => a1 <- a1 eliminated
b33 -> b34
  move   %53 <- %70 => a1 <- a1 eliminated
b34 -> b8 b35
  op     - <- s7 %53 => - <- s7 a1
  op     r0 <- r0 => r0 <- r0
b35 -> b47
  move   %78 <- s7 => a1 <- s7
  move   %79 <- %78 => a1 <- a1 eliminated
  move   %104 <- %79 => a1 <- a1 eliminated
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b36 -> b37 b38
  op     %81 <- %7 => a1 <- a0
  op     %82 <- %81 => a1 <- a1
  op     %83 <- s7 => a2 <- s7
  op     - <- %83 s7 %82 => - <- a2 s7 a1
  op     - <- s7 %83 => - <- s7 a2
b37 -> b39
  keep   %80 <- %83 => a1 <- a2
b38 -> b39
  op     %84 <- %7 => a1 <- a0
  op     %85 <- %84 => a2 <- a1
  op     %86 <- s7 => a1 <- s7
  op     - <- %86 s7 %85 => - <- a1 s7 a2
  move   %80 <- %86 => a1 <- a1 eliminated
b39 -> b47 b40
  op     - <- s7 %80 => - <- s7 a1
  keep   %104 <- s7 => a1 <- s7
b40 -> b42
  op     %88 <- %7 => a0 <- a0
  move   %87 <- %88 => a0 <- a0 eliminated
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b41 -> b42
  op     %89 <- %87 => a1 <- a0
  op     %90 <- %89 => a1 <- a1
  op     %91 <- %3 => a2 <- v0
  op     %92 <- %90 %91 => v0 <- a1 a2
  move   %3 <- %92 => v0 <- v0 eliminated
  op     %93 <- %87 => a0 <- a0
  move   %87 <- %93 => a0 <- a0 eliminated
b42 -> b43 b44
  op     %95 <- %87 => a1 <- a0
  op     %96 <- %95 => a1 <- a1
  op     %97 <- s7 => a2 <- s7
  op     - <- %97 s7 %96 => - <- a2 s7 a1
  op     - <- s7 %97 => - <- s7 a2
b43 -> b45
  keep   %94 <- %97 => a1 <- a2
b44 -> b45
  op     %98 <- r0 => a1 <- r0
  op     %99 <- %87 => a2 <- a0
  op     %100 <- %98 %99 => a2 <- a1 a2
  op     %101 <- s7 => a1 <- s7
  op     - <- %101 s7 %100 => - <- a1 s7 a2
  move   %94 <- %101 => a1 <- a1 eliminated
b45 -> b41 b46
  op     - <- s7 %94 => - <- s7 a1
  op     r0 <- r0 => r0 <- r0
b46 -> b47
  move   %102 <- s7 => a1 <- s7
  move   %103 <- %102 => a1 <- a1 eliminated
  move   %104 <- %103 => a1 <- a1 eliminated
b47 -> b57
  move   %105 <- %104 => a1 <- a1 eliminated
  move   %126 <- %105 => a1 <- a1 eliminated
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b48 -> b50 b49
  op     %106 <- r0 => a1 <- r0
  op     %107 <- %1 => a2 <- a0
  op     - <- %107 %106 => - <- a2 a1
  keep   %110 <- s7 => a1 <- s7
b49 -> b50
  op     %108 <- s7 => v1 <- s7
  move   %4 <- %108 => v1 <- v1 eliminated
  op     %109 <- %1 => a0 <- a0
  move   %1 <- %109 => a0 <- a0 eliminated
  move   %110 <- %1 => a1 <- a0
b50 -> b52
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b51 -> b52
  op     %111 <- %1 => a1 <- a0
  op     %112 <- %111 => a1 <- a1
  op     %113 <- r0 => a2 <- r0
  op     %114 <- %113 %3 => a2 <- a2 v0
  op     %115 <- %112 %114 => v0 <- a1 a2
  move   %3 <- %115 => v0 <- v0 eliminated
  op     %116 <- %1 => a0 <- a0
  move   %1 <- %116 => a0 <- a0 eliminated
b52 -> b53 b54
  op     %118 <- %1 => a1 <- a0
  op     %119 <- %118 => a1 <- a1
  op     %120 <- s7 => a2 <- s7
  op     - <- %120 s7 %119 => - <- a2 s7 a1
  op     - <- s7 %120 => - <- s7 a2
b53 -> b55
  keep   %117 <- %120 => a1 <- a2
b54 -> b55
  op     %121 <- r0 => a1 <- r0
  op     %122 <- %1 => a2 <- a0
  op     %123 <- %121 %122 => a2 <- a1 a2
  op     %124 <- s7 => a1 <- s7
  op     - <- %124 s7 %123 => - <- a1 s7 a2
  move   %117 <- %124 => a1 <- a1 eliminated
b55 -> b51 b56
  op     - <- s7 %117 => - <- s7 a1
  op     r0 <- r0 => r0 <- r0
b56 -> b57
  move   %125 <- s7 => a0 <- s7
  move   %126 <- %125 => a0 <- a0 eliminated
b57 -> b59 b58
  op     - <- s7 %4 => - <- s7 v1
  op     r0 <- r0 => r0 <- r0
b58 -> b60
  op     %127 <- r0 %3 => v0 <- r0 v0
  move   %128 <- %127 => v0 <- v0 eliminated
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b59 -> b60
  move   %128 <- %3 => v0 <- v0 eliminated
b60 ->
  move   %129 <- %128 => v0 <- v0 eliminated
  move   %130 <- %129 => v0 <- v0 eliminated
  move   v0 <- %130 => v0 <- v0 eliminated
saved =>
",
    );
}

/// gcommon: rlet registers, which are single webs.
#[test]
fn quad_copy() {
    check(
        r"
vregs 12 single %3 %4 %5 %6 %7 %8 %9 %10 %11
b0 -> b2 b1
  move   %0 <- a0 => a0 <- a0 eliminated
  move   %1 <- a1 => a1 <- a1 eliminated
  move   %2 <- a2 => a2 <- a2 eliminated
  op     - <- => - <-
  op     %5 <- %2 => a3 <- a2
  keep   %3 <- %0 => v1 <- a0
  op     - <- %5 => - <- a3
  keep   %4 <- %1 => a0 <- a1
b1 -> b1 b2
  op     r0 <- r0 => r0 <- r0
  op     %7 <- %4 => t1 <- a0
  op     r0 <- r0 => r0 <- r0
  op     %8 <- %4 => a1 <- a0
  op     %2 <- %2 => a2 <- a2
  op     %9 <- %4 => a3 <- a0
  op     %3 <- %3 => v1 <- v1
  op     %10 <- %4 => t0 <- a0
  op     %4 <- %4 => a0 <- a0
  op     - <- %7 %3 => - <- t1 v1
  op     %6 <- %2 => t1 <- a2
  op     - <- %8 %3 => - <- a1 v1
  op     r0 <- r0 => r0 <- r0
  op     - <- %9 %3 => - <- a3 v1
  op     - <- %6 => - <- t1
  op     - <- %10 %3 => - <- t0 v1
b2 -> b7 b3
  op     - <- %2 r0 => - <- a2 r0
  op     %11 <- %4 => a1 <- a0
b3 -> b7 b4
  op     %4 <- %4 => a0 <- a0
  op     %3 <- %3 => v1 <- v1
  op     %2 <- %2 => a2 <- a2
  op     - <- %11 %3 => - <- a1 v1
  op     - <- %2 r0 => - <- a2 r0
  op     %11 <- %4 => a1 <- a0
b4 -> b7 b5
  op     %4 <- %4 => a0 <- a0
  op     %3 <- %3 => v1 <- v1
  op     %2 <- %2 => a2 <- a2
  op     - <- %11 %3 => - <- a1 v1
  op     - <- %2 r0 => - <- a2 r0
  op     %11 <- %4 => a1 <- a0
b5 -> b7 b6
  op     %4 <- %4 => a0 <- a0
  op     %3 <- %3 => v1 <- v1
  op     %2 <- %2 => a2 <- a2
  op     - <- %11 %3 => - <- a1 v1
  op     - <- %2 r0 => - <- a2 r0
  op     %11 <- %4 => a1 <- a0
b6 -> b7
  op     %4 <- %4 => a0 <- a0
  op     %3 <- %3 => v1 <- v1
  op     %2 <- %2 => a0 <- a2
  op     - <- %11 %3 => - <- a1 v1
b7 ->
  move   v0 <- r0 => v0 <- r0
saved =>
",
    );
}

/// gkernel: restores saved GPRs and FPRs.
#[test]
fn thread_resume() {
    check(
        r"
vregs 16
b0 -> b2
  move   %0 <- a0 => a0 <- a0 eliminated
  op     sp <- sp => sp <- sp
  op     - <- sp s7 => - <- sp s7
  op     - <- fp sp => - <- fp sp
  op     - <- ra sp => - <- ra sp
  op     - <- fp sp => - <- fp sp
  op     - <- s5 sp => - <- s5 sp
  op     - <- s4 sp => - <- s4 sp
  op     - <- s3 sp => - <- s3 sp
  op     - <- s2 sp => - <- s2 sp
  op     - <- s1 sp => - <- s1 sp
  op     - <- s0 sp => - <- s0 sp
  op     - <- gp sp => - <- gp sp
  op     - <- t9 sp => - <- t9 sp
  move   s6 <- %0 => s6 <- a0
  op     sp <- s6 => sp <- s6
  op     %2 <- s6 => v1 <- s6
  move   %1 <- %2 => v1 <- v1 eliminated
  op     %4 <- s6 => a0 <- s6
  op     %5 <- s6 => a1 <- s6
  op     %6 <- %4 %5 => a0 <- a0 a1
  move   %3 <- %6 => a0 <- a0 eliminated
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b1 -> b2
  op     %7 <- %1 => v1 <- v1
  move   %1 <- %7 => v1 <- v1 eliminated
  op     %8 <- %3 => a0 <- a0
  move   %3 <- %8 => a0 <- a0 eliminated
  op     %9 <- %3 => a1 <- a0
  op     - <- %9 %1 => - <- a1 v1
b2 -> b1 b3
  op     %10 <- sp %1 => a1 <- sp v1
  op     - <- %10 r0 => - <- a1 r0
  op     r0 <- r0 => r0 <- r0
b3 ->
  move   %11 <- s7 => v1 <- s7
  move   %12 <- %11 => v1 <- v1 eliminated
  op     %13 <- s6 => v1 <- s6
  op     - <- s6 %13 => - <- s6 v1
  op     %14 <- s7 => v1 <- s7
  op     %15 <- s6 => a0 <- s6
  op     - <- %14 %15 => - <- v1 a0
  op     f20 <- s6 => f20 <- s6
  op     f22 <- s6 => f22 <- s6
  op     f24 <- s6 => f24 <- s6
  op     f26 <- s6 => f26 <- s6
  op     f28 <- s6 => f28 <- s6
  op     f30 <- s6 => f30 <- s6
  op     s0 <- s6 => s0 <- s6
  op     s1 <- s6 => s1 <- s6
  op     s2 <- s6 => s2 <- s6
  op     s3 <- s6 => s3 <- s6
  op     s4 <- s6 => s4 <- s6
  op     s5 <- s6 => s5 <- s6
  op     gp <- s6 => gp <- s6
  op     fp <- s6 => fp <- s6
  op     at <- s6 => at <- s6
  op     - <- at => - <- at
  op     s6 <- s6 => s6 <- s6
b4 ->
saved => s0 s1 s2 s3 s4 s5 gp f20 f22 f24 f26 f28 f30
",
    );
}

/// gstate: an inline jalr call (suspend) in a loop.
#[test]
fn looping_code() {
    check(
        r"
vregs 1
b0 -> b0
  op     s6 <- s6 => s6 <- s6
  op     - <- s6 => - <- s6
  op     s6 <- s6 => s6 <- s6
  call0  ra <- s6 => ra <- s6
  op     s6 <- => s6 <-
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b1 ->
  move   %0 <- s7 => v0 <- s7
  move   v0 <- %0 => v0 <- v0 eliminated
saved =>
",
    );
}

/// gkernel: copies of the fixed registers s6 and s7.
#[test]
fn run_function_in_process() {
    check(
        r"
vregs 54
b0 -> b2 b1
  move   %0 <- a0 => a0 <- a0 eliminated
  move   %1 <- a1 => a1 <- a1 eliminated
  move   %2 <- a2 => a2 <- a2 eliminated
  move   %3 <- a3 => a3 <- a3 eliminated
  move   %4 <- t0 => t0 <- t0 eliminated
  move   %5 <- t1 => t1 <- t1 eliminated
  move   %6 <- t2 => t2 <- t2 eliminated
  move   %7 <- t3 => t3 <- t3 eliminated
  op     - <- %2 sp => - <- a2 sp
  op     - <- %3 sp => - <- a3 sp
  op     - <- %4 sp => - <- t0 sp
  op     - <- %5 sp => - <- t1 sp
  op     - <- %6 sp => - <- t2 sp
  op     - <- %7 sp => - <- t3 sp
  move   %8 <- s6 => gp <- s6
  move   s6 <- %0 => s6 <- a0
  op     %9 <- s7 => v1 <- s7
  op     - <- %9 s6 => - <- v1 s6
  op     %12 <- s7 => v1 <- s7
  op     %11 <- %12 => t9 <- v1
  move   %10 <- %11 => t9 <- t9 eliminated
  op     %14 <- sp => a0 <- sp
  move   %13 <- %14 => a0 <- a0 eliminated
  op     %16 <- s7 => v1 <- s7
  move   %15 <- %16 => v1 <- v1 eliminated
  op     %18 <- s7 => a2 <- s7
  move   %17 <- %18 => a2 <- a2 eliminated
  move   %19 <- %1 => a3 <- a1
  op     %21 <- sp => t0 <- sp
  move   %20 <- %21 => t0 <- t0 eliminated
  move   t9 <- %10 => t9 <- t9 eliminated
  move   a0 <- %13 => a0 <- a0 eliminated
  move   a1 <- %15 => a1 <- v1
  move   a2 <- %17 => a2 <- a2 eliminated
  move   a3 <- %19 => a3 <- a3 eliminated
  move   t0 <- %20 => t0 <- t0 eliminated
  call5  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %22 <- v0 => v0 <- v0 eliminated
  move   %23 <- %22 => s5 <- v0
  op     %25 <- s6 => v1 <- s6
  move   %24 <- %25 => v1 <- v1 eliminated
  op     %26 <- s7 => a0 <- s7
  op     - <- %24 %26 => - <- v1 a0
  keep   %48 <- s7 => a0 <- s7
b1 -> b6
  op     %27 <- s7 => v1 <- s7
  op     - <- %27 s6 => - <- v1 s6
  move   %28 <- s6 => s6 <- s6 eliminated
  op     %31 <- %28 => v1 <- s6
  op     %30 <- %31 => t9 <- v1
  move   %29 <- %30 => t9 <- t9 eliminated
  move   t9 <- %29 => t9 <- t9 eliminated
  move   a0 <- %28 => a0 <- s6
  call1  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %32 <- v0 => v0 <- v0 eliminated
  move   %33 <- %32 => v1 <- v0
  move   %48 <- %33 => v1 <- v1 eliminated
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b2 -> b6 b3
  op     %34 <- s7 => a0 <- s7
  op     - <- %24 %34 => - <- v1 a0
  keep   %48 <- s7 => v1 <- s7
b3 -> b5 b4
  op     %35 <- s7 => v1 <- s7
  op     - <- %35 s6 => - <- v1 s6
  op     %36 <- s7 => v1 <- s7
  op     %38 <- s6 => a0 <- s6
  op     %37 <- %38 => a0 <- a0
  op     - <- %37 %36 => - <- a0 v1
  keep   %47 <- s7 => v1 <- s7
b4 -> b5
  op     %40 <- s6 => a0 <- s6
  move   %39 <- %40 => a0 <- a0 eliminated
  op     %43 <- %39 => v1 <- a0
  op     %42 <- %43 => t9 <- v1
  move   %41 <- %42 => t9 <- t9 eliminated
  move   %44 <- s6 => s6 <- s6 eliminated
  move   t9 <- %41 => t9 <- t9 eliminated
  move   a0 <- %39 => a0 <- a0 eliminated
  move   a1 <- %44 => a1 <- s6
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %45 <- v0 => v0 <- v0 eliminated
  move   %46 <- %45 => v1 <- v0
  move   %47 <- %46 => v1 <- v1 eliminated
b5 -> b6
  move   %48 <- %47 => v1 <- v1 eliminated
b6 ->
  move   %49 <- %48 => v1 <- v1 eliminated
  move   s6 <- %8 => s6 <- gp
  move   %50 <- %23 => s5 <- s5 eliminated
  move   %51 <- %50 => s5 <- s5 eliminated
  move   %52 <- %51 => s5 <- s5 eliminated
  move   %53 <- %52 => s5 <- s5 eliminated
  move   v0 <- %53 => v0 <- s5
saved => s5 gp
",
    );
}

/// gstring: a float value live across calls.
#[test]
fn string_get_float() {
    check(
        r"
vregs 17 fpr %13
b0 -> b2 b1
  move   %0 <- a0 => gp <- a0
  move   %1 <- a1 => a1 <- a1 eliminated
  op     %3 <- s7 => t9 <- s7
  move   %2 <- %3 => t9 <- t9 eliminated
  op     %5 <- s7 => a0 <- s7
  move   %4 <- %5 => a0 <- a0 eliminated
  move   %6 <- %1 => a1 <- a1 eliminated
  move   t9 <- %2 => t9 <- t9 eliminated
  move   a0 <- %4 => a0 <- a0 eliminated
  move   a1 <- %6 => a1 <- a1 eliminated
  call2  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %7 <- v0 => v0 <- v0 eliminated
  op     - <- s7 %7 => - <- s7 v0
  op     r0 <- r0 => r0 <- r0
b1 -> b3
  op     %9 <- s7 => t9 <- s7
  move   %8 <- %9 => t9 <- t9 eliminated
  op     %11 <- s7 => a0 <- s7
  move   %10 <- %11 => a0 <- a0 eliminated
  move   t9 <- %8 => t9 <- t9 eliminated
  move   a0 <- %10 => a0 <- a0 eliminated
  call1  ra <- t9 => ra <- t9
  op     v0 <- ra => v0 <- ra
  move   %12 <- v0 => v0 <- v0 eliminated
  move   %13 <- %12 => f0 <- v0
  op     - <- %13 %0 => - <- f0 gp
  op     %14 <- s7 => v0 <- s7
  move   %15 <- %14 => v0 <- v0 eliminated
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b2 -> b3
  move   %15 <- s7 => v0 <- s7
b3 ->
  move   %16 <- %15 => v0 <- v0 eliminated
  move   v0 <- %16 => v0 <- v0 eliminated
saved => gp
",
    );
}

/// gkernel: many small blocks, one unreached.
#[test]
fn change_brother() {
    check(
        r"
vregs 64 single %51
b0 -> b1 b2
  move   %0 <- a0 => a0 <- a0 eliminated
  move   %1 <- a1 => a1 <- a1 eliminated
  op     - <- s7 %0 => - <- s7 a0
b1 -> b5
  keep   %2 <- %0 => v1 <- a0
b2 -> b3 b4
  op     %3 <- %0 => v1 <- a0
  op     %4 <- %3 %1 => v1 <- v1 a1
  op     %5 <- s7 => a2 <- s7
  op     - <- %5 s7 %4 => - <- a2 s7 v1
  op     - <- s7 %5 => - <- s7 a2
b3 -> b5
  keep   %2 <- %5 => v1 <- a2
b4 -> b5
  op     %6 <- %0 %1 => a2 <- a0 a1
  op     %7 <- s7 => v1 <- s7
  op     - <- %7 s7 %6 => - <- v1 s7 a2
  move   %2 <- %7 => v1 <- v1 eliminated
b5 -> b50 b6
  op     - <- s7 %2 => - <- s7 v1
  keep   %63 <- s7 => v1 <- s7
b6 -> b49 b7
  op     %9 <- %0 => a2 <- a0
  move   %8 <- %9 => a2 <- a2 eliminated
  op     - <- s7 %8 => - <- s7 a2
  keep   %61 <- s7 => a3 <- s7
b7 -> b9 b8
  op     %12 <- %8 => v1 <- a2
  op     %11 <- %12 => t0 <- v1
  move   %10 <- %11 => t0 <- t0 eliminated
  move   %13 <- s7 => a3 <- s7
  move   %14 <- s7 => v1 <- s7
  move   %15 <- %10 => t1 <- t0
  op     - <- s7 %15 => - <- s7 t1
  keep   %18 <- s7 => t2 <- s7
b8 -> b9
  op     %17 <- %15 => t1 <- t1
  op     %16 <- %17 => t2 <- t1
  move   %18 <- %16 => t2 <- t2 eliminated
b9 -> b11 b10
  move   %19 <- %18 => t2 <- t2 eliminated
  op     - <- %19 %0 => - <- t2 a0
  keep   %20 <- s7 => t1 <- s7
b10 -> b11
  move   %13 <- %8 => a3 <- a2
  move   %20 <- %13 => t1 <- a3
b11 -> b13 b12
  move   %21 <- %10 => t1 <- t0
  op     - <- s7 %21 => - <- s7 t1
  keep   %24 <- s7 => t2 <- s7
b12 -> b13
  op     %23 <- %21 => t1 <- t1
  op     %22 <- %23 => t2 <- t1
  move   %24 <- %22 => t2 <- t2 eliminated
b13 -> b15 b14
  move   %25 <- %24 => t2 <- t2 eliminated
  op     - <- %25 %1 => - <- t2 a1
  keep   %26 <- s7 => t1 <- s7
b14 -> b15
  move   %14 <- %8 => v1 <- a2
  move   %26 <- %14 => t1 <- v1
b15 -> b25
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b16 -> b18 b17
  move   %27 <- %10 => t1 <- t0
  op     - <- s7 %27 => - <- s7 t1
  keep   %30 <- s7 => t2 <- s7
b17 -> b18
  op     %29 <- %27 => t1 <- t1
  op     %28 <- %29 => t2 <- t1
  move   %30 <- %28 => t2 <- t2 eliminated
b18 -> b20 b19
  move   %31 <- %30 => t2 <- t2 eliminated
  op     %32 <- %31 => t1 <- t2
  op     - <- %32 %1 => - <- t1 a1
  keep   %33 <- s7 => t1 <- s7
b19 -> b20
  move   %14 <- %10 => v1 <- t0
  move   %33 <- %14 => t1 <- v1
b20 -> b22 b21
  move   %34 <- %10 => t1 <- t0
  op     - <- s7 %34 => - <- s7 t1
  keep   %37 <- s7 => t2 <- s7
b21 -> b22
  op     %36 <- %34 => t1 <- t1
  op     %35 <- %36 => t2 <- t1
  move   %37 <- %35 => t2 <- t2 eliminated
b22 -> b24 b23
  move   %38 <- %37 => t2 <- t2 eliminated
  op     %39 <- %38 => t1 <- t2
  op     - <- %39 %0 => - <- t1 a0
  keep   %40 <- s7 => t1 <- s7
b23 -> b24
  move   %13 <- %10 => a3 <- t0
  move   %40 <- %13 => t1 <- a3
b24 -> b25
  op     %42 <- %10 => t0 <- t0
  op     %41 <- %42 => t0 <- t0
  move   %10 <- %41 => t0 <- t0 eliminated
b25 -> b26 b27
  op     %45 <- %10 => t1 <- t0
  op     %44 <- %45 => t1 <- t1
  op     - <- s7 %44 => - <- s7 t1
b26 -> b33
  keep   %43 <- %44 => t1 <- t1
b27 -> b28 b29
  op     - <- s7 %13 => - <- s7 a3
b28 -> b32
  op     %46 <- s7 => t1 <- s7
b29 -> b31 b30
  op     - <- s7 %14 => - <- s7 v1
  op     %47 <- s7 => t1 <- s7
b30 -> b31
  move   %47 <- s7 => t1 <- s7
b31 -> b32
  move   %46 <- %47 => t1 <- t1 eliminated
b32 -> b33
  move   %43 <- %46 => t1 <- t1 eliminated
b33 -> b16 b34
  op     - <- s7 %43 => - <- s7 t1
  op     r0 <- r0 => r0 <- r0
b34 -> b35 b36
  move   %48 <- s7 => a1 <- s7
  op     - <- s7 %13 => - <- s7 a3
b35 -> b39
  op     %49 <- s7 => a1 <- s7
b36 -> b38 b37
  op     - <- s7 %14 => - <- s7 v1
  op     %50 <- s7 => a1 <- s7
b37 -> b38
  move   %50 <- s7 => a1 <- s7
b38 -> b39
  move   %49 <- %50 => a1 <- a1 eliminated
b39 -> b42 b40
  op     - <- s7 %49 => - <- s7 a1
  op     r0 <- r0 => r0 <- r0
b40 -> b51
  keep   %51 <- r0 => v0 <- r0
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b41 -> b45
  move   %54 <- r0 => v1 <- r0
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b42 -> b44 b43
  op     - <- %13 %8 => - <- a3 a2
  op     r0 <- r0 => r0 <- r0
b43 -> b45
  op     %52 <- %0 => a1 <- a0
  op     - <- %52 %13 => - <- a1 a3
  move   %54 <- %52 => a1 <- a1 eliminated
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b44 -> b45
  op     %53 <- %0 => a1 <- a0
  op     - <- %53 %13 => - <- a1 a3
  move   %54 <- %53 => a1 <- a1 eliminated
b45 -> b47 b46
  op     - <- %14 %8 => - <- v1 a2
  op     r0 <- r0 => r0 <- r0
b46 -> b48
  op     %55 <- %14 => a1 <- v1
  op     - <- %55 %0 => - <- a1 a0
  op     %56 <- %0 => a3 <- a0
  op     - <- %56 %14 => - <- a3 v1
  move   %59 <- %56 => a3 <- a3 eliminated
  op     - <- => - <-
  op     r0 <- r0 => r0 <- r0
b47 -> b48
  op     %57 <- %14 => a1 <- v1
  op     - <- %57 %0 => - <- a1 a0
  op     %58 <- %0 => a3 <- a0
  op     - <- %58 %14 => - <- a3 v1
  move   %59 <- %58 => a3 <- a3 eliminated
b48 -> b49
  move   %60 <- %59 => a3 <- a3 eliminated
  move   %61 <- %60 => a3 <- a3 eliminated
b49 -> b50
  move   %62 <- %61 => a3 <- a3 eliminated
  move   %63 <- %62 => a3 <- a3 eliminated
b50 -> b51
  move   %51 <- %0 => v0 <- a0
b51 ->
  move   v0 <- %51 => v0 <- v0 eliminated
saved =>
",
    );
}
