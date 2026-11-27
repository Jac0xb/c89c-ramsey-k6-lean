import C89c
import Lean

/-!
# Hard-Fail Kernel Axiom & Sorry Audit Gate (`C_89c`)

Run via:
```bash
lake env lean ProofAudit.lean
```

Verifies that every headline theorem in `Optim.RamseyMultiplicity6`:
1. exists in the environment as a theorem (`ConstantInfo.thmInfo`),
2. has zero `sorry` in its kernel proof term (`ConstantInfo.value?`),
3. depends strictly on `{propext, Classical.choice, Quot.sound}` — rejecting `sorryAx`,
   `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom/non-standard axiom,
4. and that every core definition in `C89c/Defs.lean` has `DefinitionSafety.safe`.
-/

#print axioms Optim.RamseyMultiplicity6.tMonoK6_vo10Graphon
#print axioms Optim.RamseyMultiplicity6.tMonoK6_vo10Graphon_1105_1541
#print axioms Optim.RamseyMultiplicity6.tMonoK6_vo10Graphon_5_7
#print axioms Optim.RamseyMultiplicity6.exists_graph_monoK6Density_le_exact
#print axioms Optim.RamseyMultiplicity6.exists_graph_monoK6Density_le_5_7
#print axioms Optim.RamseyMultiplicity6.c89c_le_exact
#print axioms Optim.RamseyMultiplicity6.c89c_le_exact_1105_1541
#print axioms Optim.RamseyMultiplicity6.c89c_le_7406983191
#print axioms Optim.RamseyMultiplicity6.c89c_le_07406983191_mul_2pow_neg14
#print axioms Optim.RamseyMultiplicity6.c89c_le_exact_5_7
#print axioms Optim.RamseyMultiplicity6.limsup_minMonoK6Density_le_exact

open Lean in
#eval show CoreM Unit from do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let forbidden : List Name := [`sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler]
  let thms : List Name := [
    `Optim.RamseyMultiplicity6.tMonoK6_vo10Graphon,
    `Optim.RamseyMultiplicity6.tMonoK6_vo10Graphon_1105_1541,
    `Optim.RamseyMultiplicity6.tMonoK6_vo10Graphon_5_7,
    `Optim.RamseyMultiplicity6.exists_graph_monoK6Density_le_exact,
    `Optim.RamseyMultiplicity6.exists_graph_monoK6Density_le_5_7,
    `Optim.RamseyMultiplicity6.c89c_le_exact,
    `Optim.RamseyMultiplicity6.c89c_le_exact_1105_1541,
    `Optim.RamseyMultiplicity6.c89c_le_7406983191,
    `Optim.RamseyMultiplicity6.c89c_le_07406983191_mul_2pow_neg14,
    `Optim.RamseyMultiplicity6.c89c_le_exact_5_7,
    `Optim.RamseyMultiplicity6.limsup_minMonoK6Density_le_exact
  ]
  let env ← getEnv
  for nm in thms do
    let some ci := env.find? nm
      | throwError s!"AUDIT FAIL: {nm} not found in environment"
    let .thmInfo info := ci
      | throwError s!"AUDIT FAIL: {nm} is not a theorem"
    let some val := ci.value? (allowOpaque := true)
      | throwError s!"AUDIT FAIL: {nm} has no proof term"
    if val.hasSorry || info.value.hasSorry then
      throwError s!"AUDIT FAIL: {nm} contains sorry in proof term"
    let axs := (← collectAxioms nm).toList
    for ax in axs do
      if forbidden.contains ax then
        throwError s!"AUDIT FAIL: {nm} depends on forbidden axiom {ax}"
      if !allowed.contains ax then
        throwError s!"AUDIT FAIL: {nm} depends on non-standard axiom {ax}"
    IO.println s!"OK THM {nm}: axioms={axs}, hasSorry=false"
  let defs : List Name := [
    `Optim.RamseyMultiplicity6.Edge,
    `Optim.RamseyMultiplicity6.monoK6Count,
    `Optim.RamseyMultiplicity6.minMonoK6,
    `Optim.RamseyMultiplicity6.minMonoK6Density,
    `Optim.RamseyMultiplicity6.C89c,
    `Optim.RamseyMultiplicity6.tMonoK6
  ]
  for nm in defs do
    let some (.defnInfo info) := env.find? nm
      | throwError s!"AUDIT FAIL: {nm} is not a definition"
    if info.safety != .safe then
      throwError s!"AUDIT FAIL: {nm} is not DefinitionSafety.safe"
    IO.println s!"OK DEF {nm}: DefinitionSafety.safe"
  IO.println "C89C_PROOF_AUDIT_PASS"
