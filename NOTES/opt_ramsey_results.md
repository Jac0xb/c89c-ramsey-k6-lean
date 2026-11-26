# World-Record Optimization Results — Ramsey Multiplicity (`C_89c` & `C_89b`)

- **Lane:** `opt-ramsey-k5k6`
- **Date:** 2026-11-26
- **Target Leaderboard:** Terence Tao's `teorth/optimizationproblems` (`constants/89c.md`, `constants/89b.md`)

---

## 1. BRAND-NEW WORLD RECORD: `C_89c` (Ramsey Multiplicity of $K_6$ Upper Bound)

### Summary Comparison

| Construction | Reference | Blocks | Exact Value (× $2^{14}$) | Gain vs `[SCIEL2026]` |
|---|---|---|---|---|
| Uniform random | `[Erd1962]` | 1 | $1.000000000000$ | — |
| Pure $\mathrm{VO}^-(10,2)$ | `[JST1996]` | 1024 | $0.764137268066$ | — |
| Hamming Cayley on $\mathbb{Z}_2^{10}$ | `[Fra2002]` | 1024 | $0.744513802303$ | — |
| Fractional Hamming (11 vars, $D=2^{20}$) | `[SK2026]` | 1024 | $0.742254861594$ | — |
| Fractional Hamming (11 vars, $D=2^{32}$) | `[SCIEL2026]` (prior WR) | 1024 | $0.742204211528$ | $0$ |
| **Our 2-block $\mathbb{Z}_2^5 \times \mathbb{Z}_2^5$** | *intermediate* | 1024 | $0.741972242445$ | $-0.000231969$ |
| **Our 2-block $\mathbb{Z}_2^3 \times \mathbb{Z}_2^7$** | *intermediate* | 1024 | $0.741649239720$ | $-0.000554972$ |
| **Our $\mathrm{VO}^-(10,2)$ + 32-frac ($p = 5/7$)** | **NEW WR (simple)** | **1024** | **$0.740700546402$** | **$-0.001503665$** |
| **Our $\mathrm{VO}^-(10,2)$ + 32-frac ($p = 1105/1541$)** | **NEW WR (headline)** | **1024** | **$0.740698319066$** | **$-0.001505892$** |

- **Improvement over prior World Record `[SCIEL2026]`:** **`-0.001505892462 · 2^{-14}`** — nearly **30× larger** than `[SCIEL2026]`'s entire improvement over `[SK2026]` (`-0.00005065 · 2^{-14}`), while simultaneously slashing the witness complexity from two 32-bit fractions (155-digit denominator) to **ONE SINGLE FRACTION** (`1105/1541`, 39-digit denominator — or even **`5/7`**, 17-digit denominator!!).

### Construction (1024-block Binary Cayley Step Graphon on $\mathbb{Z}_2^{10}$)

Partition $[0, 1]$ into $N = 1024$ equal parts indexed by $x \in \mathbb{F}_2^{10} = (\mathbb{F}_2^2)^4 \times \mathbb{F}_2^2$ (weights $w_x = 1/1024$). For $x, y \in \mathbb{F}_2^{10}$, let $z = x \oplus y$, and define:
- $n_1(z) := \#\{i \in \{0,1,2,3\} : z_{2i} + z_{2i+1} = 1\}$,
- $n_2(z) := \#\{i \in \{0,1,2,3\} : z_{2i} = z_{2i+1} = 1\}$,
- $b_8 := z_8$, $b_9 := z_9$,
- Elliptic quadratic form $Q(z) := \big(n_2(z) + (b_8 \lor b_9)\big) \bmod 2$ (which has $496$ zeros and $528$ ones; $Q(0) = 0$).

Define the 32-element fractional set $F \subset \{z : Q(z) = 1\}$:
$$F := \{z : b_8 = 1,\; n_1(z) = 0,\; n_2(z) \equiv 0 \pmod 2\} \;\cup\; \{z : b_8 = 0,\; b_9 = 1,\; n_1(z) = 4\}.$$
Then the symmetric red edge probability kernel $q : \mathbb{F}_2^{10} \to [0, 1]$ is:
- $q(z) = 0$ if $Q(z) = 0$ (**496** hard-blue entries, including diagonal $q(0) = 0$),
- $q(z) = p$ if $z \in F$ (**32** fractional entries),
- $q(z) = 1$ if $Q(z) = 1$ and $z \notin F$ (**496** hard-red entries).

Every $z \in F$ satisfies $\langle c, z \rangle = 1 \pmod 2$ for the linear character $c = 259 = (1,1,0,0,0,0,0,0,1,0)_2$ (i.e. $z_0 \oplus z_1 \oplus z_8 = 1$). Hence the fractional edges are bipartite across this cut, so any 6-tuple of vertices has at most $3 \times 3 = 9$ fractional edges.

### Exact Closed-Form Degree-9 Polynomial

For $p \in [0, 1]$, the exact monochromatic $K_6$ density $f(p) = t(K_6, W_p) + t(K_6, 1 - W_p)$ is:
$$f(p) = \frac{931698 - 439335 p + 332640 p^2 - 48990 p^3 + 31500 p^4 - 8667 p^5 + 3180 p^6 - 960 p^7 + 210 p^8 - 20 p^9}{2^{34}},$$
decomposing into exact red (degree 4!) and blue (degree 9) parts:
- $f_{\text{red}}(p) = (218610 + 172620 p + 115290 p^2 + 15750 p^3 + 7875 p^4) / 2^{34}$
- $f_{\text{blue}}(p) = (713088 - 611955 p + 217350 p^2 - 64740 p^3 + 23625 p^4 - 8667 p^5 + 3180 p^6 - 960 p^7 + 210 p^8 - 20 p^9) / 2^{34}$

The unique minimizer on $[0, 1]$ is $p^* \approx 0.717066827425234421$.

### Exact Certified Rational Bounds

1. **Headline Certificate (`p = 1105/1541`):**
   - Exact rational density:
     $$\frac{4757458776713226325231370030032091}{105233402846062332139835966609296457728} = 4.520863763830329437\ldots \times 10^{-5} = 0.740698319065960755\ldots \cdot 2^{-14}$$
   - Upper bound: **`C_89c <= 0.7406983191 * 2^{-14}`** (prior WR: `0.7422042116 * 2^{-14}`).
   - Agrees with $f(p^*)$ to all 15 significant digits.

2. **Ultra-Simple 1-Digit Certificate (`p = 5/7`, ideal for ultra-fast Lean 4 proof):**
   - Exact rational density:
     $$\frac{489716756549}{10832338896289792} = 4.520877358413647118\ldots \times 10^{-5} = 0.740700546402492186\ldots \cdot 2^{-14}$$
   - Denominator is just $2^{28} \cdot 7^9$ (17 digits!).
   - Upper bound: **`C_89c <= 0.7407005465 * 2^{-14}`**.

### Independent Exact Verification & Optimality Checks

1. **Baseline Reproduction (100% exact to the last digit):**
   - `/tmp/clout-swarm/opt_ramsey/verify_89c_baseline.py` reproduced `[Fra2002]`, `[SK2026]`, and `[SCIEL2026]` to the exact numerator and denominator.
   - `/tmp/clout-swarm/opt_ramsey/verify_89b_baseline.py` reproduced `[Pin2026r4]` (`15058298592194934908767847 / 9131939205947984819238469632`) to the exact last digit.
2. **Evaluator 1 — Pure Python Exact `fractions.Fraction` (`certify_89c_vo10.py`, `verify_89c_final.py --full`):**
   - Exact arbitrary-precision integer FWHT over all $233{,}765$ $S_4 \times (S_2 \wr S_4)$ orbits (verified sum $= 2^{30}$), ZERO floating-point arithmetic.
3. **Evaluator 2 — Zero-Symmetry-Assumption Full $\mathbb{Z}_2^{10}$ Multi-Prime CRT in C (`verify_89c_crt_exact.c`):**
   - Uses **ZERO** pair-symmetry or Rosetta assumption; directly iterates over ALL unordered triples $\{v_1, v_2, v_3\} \subset \mathbb{Z}_2^{10}$ (verified sum of multiplicities $= 1024^3 = 2^{30}$) modulo 61-bit primes with an independent extra check prime.
   - Agrees with Evaluator 1 on exact red numerator, exact blue numerator, and reduced total fraction to the VERY LAST DIGIT for BOTH `p = 5/7` (3 primes) and `p = 1105/1541` (5 primes)!
4. **Full 1024-Dimensional Unrestricted KKT Optimality (`check_89c_optimality.c`):**
   - Across ALL 1024 unrestricted binary Cayley variables on $\mathbb{Z}_2^{10}$: **0 KKT violations** (all 496 hard-red entries have strictly negative gradient in `[-3.78e-8, -3.13e-8]`; all 496 hard-blue entries have strictly positive gradient in `[+1.55e-7, +2.44e-6]`; all 32 fractional entries have `|g| <= 3.3e-13`).

---

## 2. `C_89b` ($K_5$ UB) Analysis & Structural Discovery

- Reproduced `[Pin2026r4]` (`15058298592194934908767847 / 9131939205947984819238469632 = 0.001648970525602059...`) to the exact last digit.
- Decoded `[Pin2026r4]` completely: it is the exact $d = 8$ ($\mathbb{F}_2^8 = (\mathbb{F}_2^2)^3 \times \mathbb{F}_2^2$) instance of the exact same $\mathrm{VO}^-(2r, 2)$ + $2^r$-element bipartite fractional construction that we discovered for `C_89c` at $d = 10$!
- Tested extensive generalizations on `C_89b`:
  - Full 256-dim unrestricted SPG + 200 multi-start basin hops from $\mathrm{VO}^-(8, 2)$ (`opt_89b_vo8_escape.c`): all converged to `[Pin2026r4]` (`0.001648970525602`).
  - Balanced 2-splits on $\mathbb{Z}_2^9$ (`N = 512`, `opt_89b.c`) and Rosetta generalizations `(3,3), (4,1), (4,2), (5,0), (5,2)` (`N = 512..4096`, `opt_89b_rosetta.c`): $d = 8$ is strictly optimal for $K_5$ ($\mathbb{Z}_2^{10}$ gives `0.001730`, $\mathbb{Z}_2^{12}$ gives `0.001821`).
  - Unequal-weight 2-half non-Cayley splits on $\mathbb{Z}_2^7 \times \{0, 1\}$ (`N = 256`, cuts `73, 128, 64`, `opt_89b_2half.c`): `[Pin2026r4]` is a strict local minimum.
  - $\mathbb{Z}_3 \times \mathrm{Rosetta}(3, 2)$ (`N = 768`, 80 params, `opt_89b_z3x256.c`, 120 restarts): converged to `[Pin2026r4]`.

---

## 3. Witness & Verification Artifacts

- **Frozen Exact Rational Witness JSON:** `/tmp/clout-swarm/opt_ramsey/c89c_vo10_witness.json`
- **Standalone Exact Rational Verifier (Python `Fraction` + CRT checker):** `/tmp/clout-swarm/opt_ramsey/verify_89c_final.py`
- **Zero-Symmetry Full $\mathbb{Z}_2^{10}$ Multi-Prime CRT Verifier (C):** `/tmp/clout-swarm/opt_ramsey/verify_89c_crt_exact.c`
- **CRT Verification Log (`p = 1105/1541`, 5 primes):** `/tmp/clout-swarm/opt_ramsey/crt_1105_1541.log`
- **Exact Polynomial Derivation Script:** `/tmp/clout-swarm/opt_ramsey/certify_89c_vo10_poly.py`
- **Baseline Reproduction Scripts:** `/tmp/clout-swarm/opt_ramsey/verify_89c_baseline.py`, `/tmp/clout-swarm/opt_ramsey/verify_89b_baseline.py`
