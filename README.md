# Certified Upper Bound for the Ramsey Multiplicity of $K_6$ ($C_{89c}$) in Lean 4

Standalone Lean 4 (`v4.33.1` + Mathlib) formalization, exact rational witness, and independent Python/C verification suite establishing a new upper bound on Terence Tao's optimization constant [`C_89c`](https://teorth.github.io/optimizationproblems/constants/89c.html):

$$
C_{89c} \le \frac{4757458776713226325231370030032091}{105233402846062332139835966609296457728} = 0.740698319065960755\ldots \cdot 2^{-14} < 0.7406983191 \cdot 2^{-14}.
$$

This improves the prior best upper bound `[SCIEL2026]` ($0.742204211528\ldots \cdot 2^{-14}$) by $0.001505892462\ldots \cdot 2^{-14}$ (nearly $30\times$ larger than `[SCIEL2026]`'s gain over `[SK2026]`), while reducing the fractional witness to a **single rational probability** $p = 1105/1541$ (and an ultra-simple 1-digit variant $p = 5/7$ already giving $0.740700546402\ldots \cdot 2^{-14}$). To our knowledge, this is the first end-to-end Lean 4 formalization in the $C_{89}$ Ramsey multiplicity family.

---

## 1. Problem

For a 2-colouring of the edges of $K_n$ (represented as a `SimpleGraph (Fin n)`), let $k_6(G)$ be the number of 6-element vertex subsets $S \subseteq \mathrm{Fin}\,n$ whose $\binom{6}{2} = 15$ edges are all monochromatic (a 6-clique in $G$ or in $G^c$). The **Ramsey multiplicity constant of $K_6$** is

$$
C_{89c} := \lim_{n \to \infty} \frac{\min_G k_6(G)}{\binom{n}{6}}.
$$

| Reference | Construction | Exact Value ($\times 2^{14}$) |
| --- | --- | --- |
| `[Erd1962]` | Uniform random colouring | $1.000000000000$ |
| `[JST1996]` | Pure $\mathrm{VO}^-(10, 2)$ | $0.764137268066$ |
| `[Fra2002]` | Hamming Cayley on $\mathbb{Z}_2^{10}$ | $0.744513802303$ |
| `[SK2026]` | Fractional Hamming ($D = 2^{20}$) | $0.742254861594$ |
| `[SCIEL2026]` | Fractional Hamming ($D = 2^{32}$) | $0.742204211528$ |
| **This repo (`p = 5/7`)** | **$\mathrm{VO}^-(10,2)$ + 32-cut (1-digit)** | **$0.740700546402$** |
| **This repo (`p = 1105/1541`)** | **$\mathrm{VO}^-(10,2)$ + 32-cut (headline)** | **$0.740698319066$** |

---

## 2. Construction: $\mathrm{VO}^-(10, 2)$ + 32-Element Bipartite Cut

Partition $[0, 1]$ into $1024$ equal blocks indexed by $x \in \mathbb{F}_2^{10} = (\mathbb{F}_2^2)^4 \times \mathbb{F}_2^2$. For $z = x \oplus y$, let:
- $n_1(z) := \#\{i \in \{0,1,2,3\} : z_{2i} + z_{2i+1} = 1\}$,
- $n_2(z) := \#\{i \in \{0,1,2,3\} : z_{2i} = z_{2i+1} = 1\}$,
- $b_8 := z_8$, $b_9 := z_9$,
- Elliptic quadratic form $Q(z) := \big(n_2(z) + (b_8 \lor b_9)\big) \bmod 2$ ($496$ zeros including $Q(0)=0$; $528$ ones).

Define the $32$-element fractional cut $F \subset Q^{-1}(1)$:

$$
F := \{z : b_8 = 1,\; n_1(z) = 0,\; n_2(z) \equiv 0 \pmod 2\} \;\cup\; \{z : b_8 = 0,\; b_9 = 1,\; n_1(z) = 4\}.
$$

For $p \in [0, 1]$, the symmetric Cayley step-graphon kernel $W_p(x, y) = q_p(x \oplus y)$ assigns:
- $q_p(z) = 0$ if $Q(z) = 0$ (**496** hard-blue differences, including diagonal $z = 0$),
- $q_p(z) = p$ if $z \in F$ (**32** fractional differences),
- $q_p(z) = 1$ if $Q(z) = 1$ and $z \notin F$ (**496** hard-red differences).

Every $z \in F$ satisfies $z_0 \oplus z_1 \oplus z_8 = 1$ (linear character $c = 259$), so the fractional edges form a bipartite cut; hence any 6-tuple of vertices spans at most $3 \times 3 = 9$ fractional edges.

---

## 3. Closed-Form Degree-9 Polynomial

For **every** $p \in \mathbb{R}$, the exact monochromatic $K_6$ homomorphism density $t_{\mathrm{mono}}(K_6, W_p) = t(K_6, W_p) + t(K_6, 1 - W_p)$ is

$$
f(p) = \frac{931698 - 439335 p + 332640 p^2 - 48990 p^3 + 31500 p^4 - 8667 p^5 + 3180 p^6 - 960 p^7 + 210 p^8 - 20 p^9}{2^{34}},
$$

with exact colour split:
- $f_{\text{red}}(p) = (218610 + 172620 p + 115290 p^2 + 15750 p^3 + 7875 p^4) / 2^{34}$,
- $f_{\text{blue}}(p) = (713088 - 611955 p + 217350 p^2 - 64740 p^3 + 23625 p^4 - 8667 p^5 + 3180 p^6 - 960 p^7 + 210 p^8 - 20 p^9) / 2^{34}$.

The unique minimizer on $[0, 1]$ is $p^* \approx 0.717066827425234421$. Evaluating at:
- **$p = 1105/1541$ (headline):**
  $$f(1105/1541) = \frac{4757458776713226325231370030032091}{105233402846062332139835966609296457728} = 0.740698319065960755\ldots \cdot 2^{-14}$$
  (agrees with $f(p^*)$ to all 15 significant digits; conservatively rounded up to $0.7406983191 \cdot 2^{-14}$).
- **$p = 5/7$ (1-digit variant):**
  $$f(5/7) = \frac{489716756549}{10832338896289792} = 0.740700546402492186\ldots \cdot 2^{-14}.$$

---

## 4. Exact Rational & Lean 4 Verification Evidence

### A. Lean 4 + Mathlib Formalization (`C89c.lean`, `C89c/*.lean`)

Pinned to `leanprover/lean4:v4.33.1` and Mathlib `v4.33.1` (`0df444a360eaa60ab8c11dca51a86af692955474`), modularized across 12 Lean files:
- `C89c/Defs.lean`: `Edge`, `monoK6Count`, `minMonoK6`, `minMonoK6Density`, `C89c := Filter.liminf minMonoK6Density Filter.atTop`, `tMonoK6`.
- `C89c/Bridge.lean`: Elementary finite-$n$ probabilistic averaging (`Finset.sum` + `Fintype.prod_sum`, zero measure theory) proving $\forall n \ge 6,\; \exists G : \mathrm{SimpleGraph}\,(\mathrm{Fin}\,n),\; k_6(G)/\binom{n}{6} \le t_{\mathrm{mono}}(K_6, W)$ with zero $O(1/n)$ error, plus `c89c_le_tMonoK6` and `limsup_minMonoK6Density_le_tMonoK6`.
- `C89c/Graphon.lean`, `C89c/OrbitsLib.lean`, `C89c/OrbitsData.lean`, `C89c/Orbits.lean`: Exact $\mathrm{Stab}_{\mathrm{GL}(4,2)}(\mathbf{1}) \times S_6$ orbit collapse (`1 → 3 → 8 → 20 → 49 → 114 → 49`).
- `C89c/LinearF2.lean`, `C89c/Cert0.lean`–`C89c/Cert3.lean`, `C89c.lean`: Kernel-checked $\mathbb{F}_2^{20}$ RREF linear-system certificates proving `tMonoK6_vo10Graphon` and all 11 headline theorems:
  - `Optim.RamseyMultiplicity6.tMonoK6_vo10Graphon`
  - `Optim.RamseyMultiplicity6.tMonoK6_vo10Graphon_1105_1541`
  - `Optim.RamseyMultiplicity6.tMonoK6_vo10Graphon_5_7`
  - `Optim.RamseyMultiplicity6.exists_graph_monoK6Density_le_exact`
  - `Optim.RamseyMultiplicity6.exists_graph_monoK6Density_le_5_7`
  - `Optim.RamseyMultiplicity6.c89c_le_exact` / `c89c_le_exact_1105_1541`
  - `Optim.RamseyMultiplicity6.c89c_le_7406983191` / `c89c_le_07406983191_mul_2pow_neg14`
  - `Optim.RamseyMultiplicity6.c89c_le_exact_5_7`
  - `Optim.RamseyMultiplicity6.limsup_minMonoK6Density_le_exact`

Independent verification results (full raw logs in [`NOTES/verify_c89c.md`](NOTES/verify_c89c.md) and [`NOTES/adversary_records_report.md`](NOTES/adversary_records_report.md)):
- **Clean from-scratch `lake build`:** exit code `0`, 0 errors, 0 warnings (`1:57.22` wall clock on Apple Silicon ARM64).
- **Strict forbidden-token audit:** **0** outside-comment occurrences across all 12 `.lean` files of `sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `implemented_by`, `@[extern`, `unsafe`, `partial`, `csimp`, `opaque`, `set_option`, `macro`, `notation`, or `local instance`.
- **Axiom footprint:** ALL 11 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (`value.hasSorry = false`, all 6 core definitions `DefinitionSafety.safe`).
- **Statement-fidelity audit:** 10 direct Lean small-case sanity checks on `C89c/Defs.lean` pass; `exists_graph_monoK6Density_le_exact` and `limsup_minMonoK6Density_le_exact` close any `liminf`-vs-`lim` gap.

### B. Independent Exact Rational Checkers (Outside Lean)

1. **`verify_89c_baseline.py`:** Pure-Python exact integer FWHT reproducing `[Fra2002]`, `[SK2026]`, and `[SCIEL2026]` to the exact numerator and denominator.
2. **`verify_89c_crt_exact.c` + `verify_89c_final.py`:** Zero-symmetry-assumption full $\mathbb{Z}_2^{10}$ multi-prime CRT evaluator in C (5 distinct 61-bit primes: 4 for exact reconstruction exceeding $1024^5 \cdot 1541^{15}$, 5th as independent check prime) agreeing with the closed-form polynomial and `c89c_vo10_witness.json` to the exact last digit.
3. **`certify_89c_vo10.py` (`verify_89c_final.py --full`):** Independent pure-Python exact `fractions.Fraction` FWHT evaluator over all $233{,}765$ Rosetta orbits (verified sum $= 2^{30}$).

---

## 5. Assumed / Unverified

As documented in [`NOTES/adversary_records_report.md`](NOTES/adversary_records_report.md) (`AR-05`):
1. **Trusted Computing Base (TCB):** Formal soundness relies on the Lean `v4.33.1` kernel and Mathlib `v4.33.1`; no external independent kernel export checker (`lean4checker`, `nanoda`, `con-ron`) has been run yet.
2. **Linux CI:** Local verification ran on macOS ARM64 (`Darwin 27.2.0 arm64`); GitHub Actions Linux `x86_64` verification (`.github/workflows/verify.yml`) executes once pushed.
3. **Palomar registry version:** This repo pins Lean `v4.33.1`, whereas Palomar registration requires Lean `≥ v4.35.0`; accordingly, the draft `teorth/optimizationproblems` patch (`teorth-89c-pr.patch`) conservatively retains `*` pending community replay or a future Palomar upgrade.
4. **Limit existence:** `C89c` is defined via `Filter.liminf` without formalizing monotonicity/convergence of `minMonoK6Density n`; this cannot weaken the upper bound because both `exists_graph_monoK6Density_le_exact` ($\forall n \ge 6$) and `limsup_minMonoK6Density_le_exact` are formally proved.

---

## 6. Reproduction

```bash
# 1. Verify file integrity
shasum -a 256 -c SHA256SUMS   # or: sha256sum -c SHA256SUMS

# 2. Build Lean 4 proof and check axioms
lake exe cache get
lake build
lake env lean --stdin <<'EOF'
import C89c
#print axioms Optim.RamseyMultiplicity6.tMonoK6_vo10Graphon
#print axioms Optim.RamseyMultiplicity6.c89c_le_exact
#print axioms Optim.RamseyMultiplicity6.c89c_le_07406983191_mul_2pow_neg14
#print axioms Optim.RamseyMultiplicity6.exists_graph_monoK6Density_le_exact
#print axioms Optim.RamseyMultiplicity6.limsup_minMonoK6Density_le_exact
EOF

# 3. Reproduce prior records [Fra2002], [SK2026], [SCIEL2026] exactly
python3 verify_89c_baseline.py

# 4. Run zero-symmetry 5-prime C CRT verifier and reconstruct exact rational
# Linux:
gcc -O3 -fopenmp verify_89c_crt_exact.c -o /tmp/verify_89c_crt_exact -lm
# macOS (with Homebrew libomp):
# clang -O3 -march=native -Xpreprocessor -fopenmp \
#   -I/opt/homebrew/opt/libomp/include -L/opt/homebrew/opt/libomp/lib -lomp \
#   verify_89c_crt_exact.c -o /tmp/verify_89c_crt_exact -lm
/tmp/verify_89c_crt_exact rosetta 1105 1541 5 | tee /tmp/crt_1105_1541.log
python3 verify_89c_final.py --crt-log /tmp/crt_1105_1541.log
```

---

## 7. AI Assistance Disclosure

The construction search, exact rational evaluators, Lean 4 formalization, and verification scripts in this repository were developed with AI assistance and audited by independent clean-build verification and statement-fidelity checks (`NOTES/verify_c89c.md`, `NOTES/adversary_records_report.md`), with human review before submission. Every mathematical claim is mechanically checked by Lean 4's kernel (standard axioms only) and corroborated by independent zero-float Python and C CRT checkers.
