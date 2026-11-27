# Verification Summary (`C_89c`: Ramsey Multiplicity of $K_6$)

## 1. Public Clean-Room Linux CI & Local Clean Rebuilds

- **GitHub Actions (`ubuntu-latest`, `x86_64`):** Run [`45913107203`](https://github.com/Jac0xb/c89c-ramsey-k6-lean/actions/runs/45913107203) passed all verification steps in **12m 24s** (`SHA256SUMS`, `lake exe cache get`, 12-file `lake build` on Lean `v4.33.1` / Mathlib `v4.33.1`, strict forbidden-token audit, `#print axioms` + kernel inspection, `verify_89c_baseline.py`, and zero-symmetry 5-prime C CRT + Python reconstruction).
- **Local clean rebuild (`Darwin arm64`, Lean `v4.33.1`, Mathlib `v4.33.1` rev `0df444a360eaa60ab8c11dca51a86af692955474`):** From-scratch `lake build` after removing all `C89c*` build artifacts completed with exit code `0`, 0 errors, 0 warnings (`1m 57s` wall clock).

## 2. Lean 4 Kernel, Axiom & Token Audit

- **Hard-fail axiom gate (`lake env lean ProofAudit.lean`):** Verifies that all 11 headline theorems in `Optim.RamseyMultiplicity6` exist as theorems (`ConstantInfo.thmInfo`), have `hasSorry = false` in their kernel proof terms, and depend strictly on `[propext, Classical.choice, Quot.sound]`:
  - `tMonoK6_vo10Graphon`
  - `tMonoK6_vo10Graphon_1105_1541`
  - `tMonoK6_vo10Graphon_5_7`
  - `exists_graph_monoK6Density_le_exact`
  - `exists_graph_monoK6Density_le_5_7`
  - `c89c_le_exact` / `c89c_le_exact_1105_1541`
  - `c89c_le_7406983191` / `c89c_le_07406983191_mul_2pow_neg14`
  - `c89c_le_exact_5_7`
  - `limsup_minMonoK6Density_le_exact`
- **Core definition safety:** All 6 definitions in `C89c/Defs.lean` (`Edge`, `monoK6Count`, `minMonoK6`, `minMonoK6Density`, `C89c`, `tMonoK6`) pass `DefinitionSafety.safe`.
- **Forbidden-token scan:** Comment-stripped audit across all 12 proof modules (`C89c.lean` + `C89c/*.lean`) confirms **0** outside-comment occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `implemented_by`, `@[extern`, `unsafe`, `partial`, `csimp`, `opaque`, `set_option`, `macro`, `notation`, or `local instance`.
- **Definition-fidelity checks:** Direct Lean checks on `C89c/Defs.lean` confirm `monoK6Count` maps $K_6 \mapsto 1$, $\overline{K_6} \mapsto 1$, $K_7 \mapsto 7$, $\overline{K_7} \mapsto 7$, single edge on `Fin 6` $\mapsto 0$, $K_5 \sqcup K_1 \mapsto 0$, $K_6 \sqcup K_1 \mapsto 1$; `minMonoK6 6 = 0`; `0 ≤ C89c`; and `tMonoK6 (1/2) = 2⁻¹⁴`. Both `exists_graph_monoK6Density_le_exact` ($\forall n \ge 6$) and `limsup_minMonoK6Density_le_exact` are proved, closing any `liminf`-vs-`lim` gap.

## 3. Independent Exact Rational Checkers (Outside Lean)

1. **`verify_89c_baseline.py` (~1 s):** Pure-Python exact integer FWHT over $S_4 \times S_{10}$ orbits reproducing `[Fra2002]`, `[SK2026]`, and `[SCIEL2026]` to the exact numerator and denominator.
2. **`verify_89c_crt_exact.c` + `verify_89c_final.py`:** Zero-symmetry-assumption full $\mathbb{Z}_2^{10}$ multi-prime CRT evaluator in C (5 distinct 61-bit primes: 4 for exact reconstruction exceeding $1024^5 \cdot 1541^{15}$, 5th as independent check prime) verifying red numerator, blue numerator, and reduced total fraction identically:
   $$\frac{4757458776713226325231370030032091}{105233402846062332139835966609296457728} = 4.520863763830329207\ldots \times 10^{-5} = 0.740698319065961137\ldots \cdot 2^{-14}.$$
3. **`certify_89c_vo10.py` (`verify_89c_final.py --full`):** Independent pure-Python exact `fractions.Fraction` FWHT evaluator over all $233{,}765$ Rosetta orbits (verified sum $= 2^{30}$), matching both $p = 1105/1541$ and $p = 5/7$ exactly.

## 4. Scope and Trusted Computing Base

- Proof soundness relies on the Lean `v4.33.1` kernel and Mathlib `v4.33.1`; no external kernel export checker (`lean4checker`, `nanoda`) has been run yet.
- Palomar registration requires Lean `≥ v4.35.0`, whereas this repository pins Lean `v4.33.1`.
- Existence of `lim_{n→∞} minMonoK6Density n` is not formalized; this cannot affect the upper bound because both `exists_graph_monoK6Density_le_exact` ($\forall n \ge 6$) and `limsup_minMonoK6Density_le_exact` hold unconditionally.
