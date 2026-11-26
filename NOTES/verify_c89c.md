# Independent Verification Report: `C_89c` ($K_6$ Ramsey Multiplicity Upper Bound)

## Overall Verdict: **PASS**

All five independent verification steps (1–5) passed unconditionally with exit code `0`, **0 errors, 0 warnings**, **0 forbidden constructs** (including **0 `set_option`**, **0 `native_decide`**, **0 `sorry`**) across all 12 `.lean` files, **12/12 exact SHA-256 match** with `#121`, clean from-scratch rebuild (`1:57.22` wall clock), strictly standard axioms (`[propext, Classical.choice, Quot.sound]`), `value.hasSorry = false`, and `DefinitionSafety.safe` on all core definitions.

---

## Step 1: Fresh Clean Copy & SHA-256 — **PASS**

### Commands
```bash
rm -rf /tmp/clout-swarm/verify-c89c
cp -c -R /tmp/clout-swarm/lean-c89c /tmp/clout-swarm/verify-c89c
(cd /tmp/clout-swarm/verify-c89c && shasum -a 256 C89c.lean C89c/*.lean)
cat /tmp/clout-swarm/lean-c89c/lean-toolchain
cat /tmp/clout-swarm/lean-c89c/lakefile.toml
```

### Exit Code
`0`

### Raw Output
```text
=== lean-toolchain ===
leanprover/lean4:v4.33.1
=== lakefile.toml ===
name = "c89c"
version = "0.1.0"
defaultTargets = ["C89c"]

[leanOptions]
pp.unicode.fun = true
autoImplicit = false
relaxedAutoImplicit = false

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.33.1"

[[lean_lib]]
name = "C89c"
=== shasum -a 256 (verify-c89c; 12/12 exact match with #121 and lean-c89c) ===
ab656a10047c001f31a734358a01fdbf48e08addefa7a7455125ad82af20ba75  C89c.lean
8ea6c8d110a0b58139993dadf36bd468e7e05682f637cb85972ecf940464e4d2  C89c/Bridge.lean
f1424297cebc14c364b50d274f78b2c6e428027e41e517ce8076f09e4fbe60e1  C89c/Cert0.lean
f17b4cd19e9c310b95c4885d0496acf093f27d213bfc29df3a4a44c52e41d3cd  C89c/Cert1.lean
19889702b057751fa9a7978222b2aeede858ce2c824df73353c60136b02161ad  C89c/Cert2.lean
bed0861670ce1d6283492bfdfd9411b6a481af61ff725c6a3e4eef2fbdb3b9c2  C89c/Cert3.lean
4d117497c2166fbeac26d2ad076ece66af5837a5074121ded13729a40a1443c7  C89c/Defs.lean
8b44f65b54dc8caa2d2100b70a178911bcb6ecccd657e71d32020d40f67c485c  C89c/Graphon.lean
166f6bcc4dc5f978897bf8a9dd5da5d3001d67c322e462af57e1903b779ab54e  C89c/LinearF2.lean
d3c1644960fa4b0aa53aa1478eb09eb6368a469b5e2a890aa17f85aa1517d84d  C89c/Orbits.lean
fd64898c92747fbe9b9ef55ca23d6d5cc6d7f2e2cd8d186447d03f7a4742ddaa  C89c/OrbitsData.lean
13b9d1886272a20c663c813452069c21b87aff7f3fc03c52ab4f1cf21bc4c696  C89c/OrbitsLib.lean
```
(`lake-manifest.json` pins `mathlib` at `v4.33.1`, rev `0df444a360eaa60ab8c11dca51a86af692955474`.)

---

## Step 2: Strict Forbidden-Construct Audit — **PASS**

### Audit Scope & Regex
Comment-stripping Python scanner (handles nested `/- ... -/`, line `-- ...`, and string literals) + raw scan across all 12 `.lean` files (`C89c.lean` + 11 `C89c/*.lean`) matching:
`\b(sorry|admit|axiom|native_decide|ofReduceBool|trustCompiler|implemented_by|unsafe|partial|csimp|opaque|set_option|macro|notation)\b|@\[extern|\blocal\s+instance\b`

### Exit Code
`0`

### Raw Output
```text
=== Step 2: Strict forbidden-construct audit (comment-stripped + raw) across ALL .lean files ===
Scanning 12 Lean files...
  [RAW] /tmp/clout-swarm/verify-c89c/C89c/OrbitsLib.lean:40 [partial]: /-! ### Step-by-step partial tail sums and symmetry preservation -/
Total OUTSIDE-COMMENT forbidden matches: 0
Total RAW (incl. comments) matches: 1
```
**ZERO** outside-comment matches across all 12 files (the sole raw hit is the English word "partial" inside a `/-! ... -/` section comment in `C89c/OrbitsLib.lean:40`).

---

## Step 3: Fresh Rebuild from Scratch — **PASS**

### 3a. Removal of ALL Prebuilt `C89c*` Artifacts
Commands:
```bash
find /tmp/clout-swarm/verify-c89c/.lake/build -name 'C89c*' -print | sort
find /tmp/clout-swarm/verify-c89c/.lake/build -depth -name 'C89c*' -exec rm -rf {} +
find /tmp/clout-swarm/verify-c89c/.lake/build -name 'C89c*' -print
```
Exit Code: `0`

Raw Output (all `C89c*` files & directories removed; 0 remaining):
```text
/tmp/clout-swarm/verify-c89c/.lake/build/ir/C89c
/tmp/clout-swarm/verify-c89c/.lake/build/ir/C89c.c
/tmp/clout-swarm/verify-c89c/.lake/build/ir/C89c.c.hash
/tmp/clout-swarm/verify-c89c/.lake/build/ir/C89c.setup.json
/tmp/clout-swarm/verify-c89c/.lake/build/lib/lean/C89c
/tmp/clout-swarm/verify-c89c/.lake/build/lib/lean/C89c.ilean
/tmp/clout-swarm/verify-c89c/.lake/build/lib/lean/C89c.ilean.hash
/tmp/clout-swarm/verify-c89c/.lake/build/lib/lean/C89c.olean
/tmp/clout-swarm/verify-c89c/.lake/build/lib/lean/C89c.olean.hash
/tmp/clout-swarm/verify-c89c/.lake/build/lib/lean/C89c.trace
=== verify 0 C89c* artifacts remain ===
```

### 3b. `time lake build`
Command:
```bash
cd /tmp/clout-swarm/verify-c89c && time lake build
```
Exit Code: `0`

Raw Output (progress spinner frames stripped):
```text
Build completed successfully (1552 jobs).
lake build  960.24s user 22.25s system 838% cpu 1:57.22 total
```
**Wall clock:** `1:57.22` (`960.24s` user, `22.25s` sys, `838%` CPU), **0 errors, 0 warnings**.

Rebuilt `.olean` SHA-256 hashes:
```text
4d4f779835400379e9498c2686c19d270eaf4541ee3e262d9a90a86ed785dbd4  /tmp/clout-swarm/verify-c89c/.lake/build/lib/lean/C89c.olean
167a21163e790c9ec642368f035193d7ba65e6cd83394f33bc7877ac798a2f57  /tmp/clout-swarm/verify-c89c/.lake/build/lib/lean/C89c/Bridge.olean
c90a7d11088b002bef0e755cf9c14342662dfe42e7e8c2abf4664cee044058de  /tmp/clout-swarm/verify-c89c/.lake/build/lib/lean/C89c/Cert0.olean
58b83d449d57ad17b27be08ab3def9ee5e337130c12df668a006b36d233e64b2  /tmp/clout-swarm/verify-c89c/.lake/build/lib/lean/C89c/Cert1.olean
82c343b65b5df0d1738e6ec547c72aa7b2a248d0ceb9082c13309520b9ccba43  /tmp/clout-swarm/verify-c89c/.lake/build/lib/lean/C89c/Cert2.olean
61578e1dfd92eb3e7d1912bed1f7718bf7fe3282a2d7533cccc436fbdd753aee  /tmp/clout-swarm/verify-c89c/.lake/build/lib/lean/C89c/Cert3.olean
4d8a0ed8c0cd430081f986b7cf4ea7348fcadeb9a09056dbb6f683e63069c47b  /tmp/clout-swarm/verify-c89c/.lake/build/lib/lean/C89c/Defs.olean
603ad684e1fa37a6ce04ea372cb9882debaad8229955e1048e6aa906eff89ec1  /tmp/clout-swarm/verify-c89c/.lake/build/lib/lean/C89c/Graphon.olean
a76ea321e383b6b7b1fcbe5951a67b3e510c828235d41ca8cde768cabae3ca64  /tmp/clout-swarm/verify-c89c/.lake/build/lib/lean/C89c/LinearF2.olean
7997bc5b7ec0959dfc20e15f394c7e5f039a1446572caf334df783adbdd21d16  /tmp/clout-swarm/verify-c89c/.lake/build/lib/lean/C89c/Orbits.olean
4534a3f48891a5a97f7cadb5a2329978270f1b909d9e703cba7fd361bd0b04e2  /tmp/clout-swarm/verify-c89c/.lake/build/lib/lean/C89c/OrbitsData.olean
a654aaa8f3b7b5fa7090f062d5cde8e5128f58775045c56113f4ca80b6bc7aba  /tmp/clout-swarm/verify-c89c/.lake/build/lib/lean/C89c/OrbitsLib.olean
```

---

## Step 4: Independent Axiom, `pp.all`, `thmInfo` & `DefinitionSafety.safe` Check — **PASS**

### Command
`cd /tmp/clout-swarm/verify-c89c && lake env lean --stdin` importing `C89c` and `Lean`, running `set_option pp.all true in #check`, `#print axioms`, and programmatic `CoreM` kernel inspection (`thmInfo`, `Lean.collectAxioms`, `value.hasSorry`, `DefinitionSafety.safe`) on all 11 headline theorems and all 6 definitions in `C89c/Defs.lean`.

### Exit Code
`0`

### Raw Output (`#print axioms` & Kernel Inspection)
```text
'Optim.RamseyMultiplicity6.tMonoK6_vo10Graphon' depends on axioms: [propext, Classical.choice, Quot.sound]
'Optim.RamseyMultiplicity6.tMonoK6_vo10Graphon_1105_1541' depends on axioms: [propext, Classical.choice, Quot.sound]
'Optim.RamseyMultiplicity6.tMonoK6_vo10Graphon_5_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Optim.RamseyMultiplicity6.exists_graph_monoK6Density_le_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Optim.RamseyMultiplicity6.exists_graph_monoK6Density_le_5_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Optim.RamseyMultiplicity6.c89c_le_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Optim.RamseyMultiplicity6.c89c_le_exact_1105_1541' depends on axioms: [propext, Classical.choice, Quot.sound]
'Optim.RamseyMultiplicity6.c89c_le_7406983191' depends on axioms: [propext, Classical.choice, Quot.sound]
'Optim.RamseyMultiplicity6.c89c_le_07406983191_mul_2pow_neg14' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Optim.RamseyMultiplicity6.c89c_le_exact_5_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Optim.RamseyMultiplicity6.limsup_minMonoK6Density_le_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
THM Optim.RamseyMultiplicity6.tMonoK6_vo10Graphon: thmInfo=true, levelParams=[], collectAxioms=[propext, Classical.choice, Quot.sound], allowed=true, sorryAx=false, ofReduceBool=false, trustComp=false, value.hasSorry=false
THM Optim.RamseyMultiplicity6.tMonoK6_vo10Graphon_1105_1541: thmInfo=true, levelParams=[], collectAxioms=[propext, Classical.choice, Quot.sound], allowed=true, sorryAx=false, ofReduceBool=false, trustComp=false, value.hasSorry=false
THM Optim.RamseyMultiplicity6.tMonoK6_vo10Graphon_5_7: thmInfo=true, levelParams=[], collectAxioms=[propext, Classical.choice, Quot.sound], allowed=true, sorryAx=false, ofReduceBool=false, trustComp=false, value.hasSorry=false
THM Optim.RamseyMultiplicity6.exists_graph_monoK6Density_le_exact: thmInfo=true, levelParams=[], collectAxioms=[propext, Classical.choice, Quot.sound], allowed=true, sorryAx=false, ofReduceBool=false, trustComp=false, value.hasSorry=false
THM Optim.RamseyMultiplicity6.exists_graph_monoK6Density_le_5_7: thmInfo=true, levelParams=[], collectAxioms=[propext, Classical.choice, Quot.sound], allowed=true, sorryAx=false, ofReduceBool=false, trustComp=false, value.hasSorry=false
THM Optim.RamseyMultiplicity6.c89c_le_exact: thmInfo=true, levelParams=[], collectAxioms=[propext, Classical.choice, Quot.sound], allowed=true, sorryAx=false, ofReduceBool=false, trustComp=false, value.hasSorry=false
THM Optim.RamseyMultiplicity6.c89c_le_exact_1105_1541: thmInfo=true, levelParams=[], collectAxioms=[propext, Classical.choice, Quot.sound], allowed=true, sorryAx=false, ofReduceBool=false, trustComp=false, value.hasSorry=false
THM Optim.RamseyMultiplicity6.c89c_le_7406983191: thmInfo=true, levelParams=[], collectAxioms=[propext, Classical.choice, Quot.sound], allowed=true, sorryAx=false, ofReduceBool=false, trustComp=false, value.hasSorry=false
THM Optim.RamseyMultiplicity6.c89c_le_07406983191_mul_2pow_neg14: thmInfo=true, levelParams=[], collectAxioms=[propext, Classical.choice, Quot.sound], allowed=true, sorryAx=false, ofReduceBool=false, trustComp=false, value.hasSorry=false
THM Optim.RamseyMultiplicity6.c89c_le_exact_5_7: thmInfo=true, levelParams=[], collectAxioms=[propext, Classical.choice, Quot.sound], allowed=true, sorryAx=false, ofReduceBool=false, trustComp=false, value.hasSorry=false
THM Optim.RamseyMultiplicity6.limsup_minMonoK6Density_le_exact: thmInfo=true, levelParams=[], collectAxioms=[propext, Classical.choice, Quot.sound], allowed=true, sorryAx=false, ofReduceBool=false, trustComp=false, value.hasSorry=false
DEF Optim.RamseyMultiplicity6.Edge: defnInfo=true, safety=Lean.DefinitionSafety.safe, safe=true, levelParams=[]
DEF Optim.RamseyMultiplicity6.monoK6Count: defnInfo=true, safety=Lean.DefinitionSafety.safe, safe=true, levelParams=[]
DEF Optim.RamseyMultiplicity6.minMonoK6: defnInfo=true, safety=Lean.DefinitionSafety.safe, safe=true, levelParams=[]
DEF Optim.RamseyMultiplicity6.minMonoK6Density: defnInfo=true, safety=Lean.DefinitionSafety.safe, safe=true, levelParams=[]
DEF Optim.RamseyMultiplicity6.C89c: defnInfo=true, safety=Lean.DefinitionSafety.safe, safe=true, levelParams=[]
DEF Optim.RamseyMultiplicity6.tMonoK6: defnInfo=true, safety=Lean.DefinitionSafety.safe, safe=true, levelParams=[u_1]
C89C_KERNEL_CHECK_PASS
```

### `pp.all true` Type Verification Summary
All 11 `#check` statements with `set_option pp.all true` confirmed exact `Real`/`Nat` types and `nat_lit` numerals with zero coercion or shadowing traps:
- `tMonoK6_vo10Graphon`: `∀ (p : Real), tMonoK6 (vo10Graphon p) = (931698 - 439335 * p + 332640 * p ^ 2 - 48990 * p ^ 3 + 31500 * p ^ 4 - 8667 * p ^ 5 + 3180 * p ^ 6 - 960 * p ^ 7 + 210 * p ^ 8 - 20 * p ^ 9) / 2 ^ 34`
- `tMonoK6_vo10Graphon_1105_1541`: `tMonoK6 (vo10Graphon (1105 / 1541)) = 4757458776713226325231370030032091 / 105233402846062332139835966609296457728`
- `tMonoK6_vo10Graphon_5_7`: `tMonoK6 (vo10Graphon (5 / 7)) = 489716756549 / 10832338896289792`
- `exists_graph_monoK6Density_le_exact`: `∀ (n : Nat), 6 ≤ n → ∃ G : SimpleGraph (Fin n), (monoK6Count G : Real) / (Nat.choose n 6 : Real) ≤ 4757458776713226325231370030032091 / 105233402846062332139835966609296457728`
- `exists_graph_monoK6Density_le_5_7`: `∀ (n : Nat), 6 ≤ n → ∃ G : SimpleGraph (Fin n), (monoK6Count G : Real) / (Nat.choose n 6 : Real) ≤ 489716756549 / 10832338896289792`
- `c89c_le_exact` & `c89c_le_exact_1105_1541`: `C89c ≤ 4757458776713226325231370030032091 / 105233402846062332139835966609296457728`
- `c89c_le_7406983191`: `C89c ≤ 7406983191 / (10 ^ 10 * 2 ^ 14)`
- `c89c_le_07406983191_mul_2pow_neg14`: `C89c ≤ 7406983191 / 10 ^ 10 * (2 : Real) ^ (-14 : Int)`
- `c89c_le_exact_5_7`: `C89c ≤ 489716756549 / 10832338896289792`
- `limsup_minMonoK6Density_le_exact`: `Filter.limsup minMonoK6Density Filter.atTop ≤ 4757458776713226325231370030032091 / 105233402846062332139835966609296457728`

---

## Step 5: Exact Rational Comparison Check (`fractions.Fraction`) — **PASS**

### Exit Code
`0`

### Raw Output
```text
poly_f(1105/1541) == exact      : True
poly_f(5/7)       == exact_5_7  : True
exact < bound_dec               : True
bound_dec < sciel2026           : True
exact < sciel2026               : True
exact_5_7 < sciel2026           : True
exact * 2^14                    = 0.740698319065961
bound_dec * 2^14                = 0.740698319100000
sciel2026 * 2^14                = 0.742204211528050
exact_5_7 * 2^14                = 0.740700546402492
gap (bound_dec - exact) * 2^14  = 3.403886275968e-11
gain (sciel2026 - exact) * 2^14 = 1.505892462089e-03
STEP_5_EXACT_RATIONAL_PASS
```

---

## Boundary Integrity Check
- `/tmp/clout-swarm/lean-c89c/` verified unmodified (all 12 source SHA-256 hashes unchanged).
- `/tmp/a212334-swarm/`, `/Users/jacob/Documents/git/a212334-proof`, and `/Users/jacob/Documents/git/fin-backend` untouched.
