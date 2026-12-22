# Replication & Independent Verification (`REPLICATION.md`)

## Prerequisites
- Lean 4 toolchain pinned in `lean-toolchain`: `leanprover/lean4:v4.36.0` (zero external Lean packages / zero Mathlib).
- Python `3.10+` (standard library only).
- Optional for recompiling the paper: Tectonic `0.17.0+` (or `xelatex` / `pdflatex` with AMS-LaTeX).

## Step-by-Step Verification

1. **Full OP-20 Autonomous Falsifier + Lean Build + Axiom Audit + `leanchecker --fresh` + Negative Tamper Control:**
   ```bash
   python3 scripts/autonomous_falsifier_loop.py
   ```
   Expected result: Exit code `0`, all 12 traps `[PASS]`, `evidence/verification_receipt.json` generated.

2. **Manual Lean Kernel & Axiom Check:**
   ```bash
   lake build Campaign
   lake env lean VerifyAxioms.lean
   lake env leanchecker --fresh Campaign
   ```
   Verify every `#print axioms` output uses strictly subsets of `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.

3. **Verify Frozen PDF & arXiv Tarball Checksums:**
   ```bash
   sha256sum -c SHA256SUMS
   ```
