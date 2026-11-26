import C89c.LinearF2
import C89c.OrbitsData

namespace Optim.RamseyMultiplicity6

-- Orbit 2: s_rep = [0, 0, 0, 0, 15], mult = 6
private def redPiv_2 : Fin 4 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
private def redR_2 : Fin 4 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_2 : List (Fin 15 × List (Fin 4)) := [(⟨4, by decide⟩, []), (⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨6, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩]), (⟨7, by decide⟩, [⟨0, by decide⟩, ⟨3, by decide⟩]), (⟨8, by decide⟩, []), (⟨9, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩]), (⟨10, by decide⟩, [⟨1, by decide⟩, ⟨3, by decide⟩]), (⟨11, by decide⟩, []), (⟨12, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩]), (⟨13, by decide⟩, []), (⟨14, by decide⟩, [])]
private def redCfg_2 : RedCfg := { k0 := .zero, k1 := .zero, k2 := .zero, k3 := .zero, k4 := .fifteen, k5 := .zero, k6 := .zero, k7 := .zero, k8 := .fifteen, k9 := .zero, k10 := .zero, k11 := .fifteen, k12 := .zero, k13 := .fifteen, k14 := .fifteen, checks := [(⟨4, by decide⟩, []), (⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨6, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩]), (⟨7, by decide⟩, [⟨0, by decide⟩, ⟨3, by decide⟩]), (⟨8, by decide⟩, []), (⟨9, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩]), (⟨10, by decide⟩, [⟨1, by decide⟩, ⟨3, by decide⟩]), (⟨11, by decide⟩, []), (⟨12, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩]), (⟨13, by decide⟩, []), (⟨14, by decide⟩, [])] }
private def rawRed_2 : Poly16 := {}
def redPoly_2 : Poly16 := {}
private lemma redEval_2_b0 : evalRedBranch redCfg_2 (false, false) = 0 := rfl
private lemma redEval_2_b1 : evalRedBranch redCfg_2 (true, false) = 0 := rfl
private lemma redEval_2_b2 : evalRedBranch redCfg_2 (false, true) = 0 := rfl
private lemma redEval_2_b3 : evalRedBranch redCfg_2 (true, true) = 0 := rfl
private lemma redEval_2 : evalRedPacked redCfg_2 = rawRed_2.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_2_b0, redEval_2_b1, redEval_2_b2, redEval_2_b3]; rfl
theorem cRed_orbit_2 (p : ℝ) : cRed (reps49 ⟨2, by decide⟩) p = redPoly_2.eval p :=
  cRed_eq_of_cert (reps49 ⟨2, by decide⟩) redPiv_2 redR_2 redNpiv_2 redCfg_2 rawRed_2 redPoly_2 rfl rfl rfl redEval_2 rfl p

private def blueBl_2 : List (Fin 15) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
private def bluePiv_2 : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
private def blueR_2 : Fin 4 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_2 : List (Fin 4 × List (Fin 4)) := []
private def blueCfg_2 : BlueCfg := { k0 := .zero, k1 := .zero, k2 := .zero, k3 := .zero, k4 := .fifteen, k5 := .zero, k6 := .zero, k7 := .zero, k8 := .fifteen, k9 := .zero, k10 := .zero, k11 := .fifteen, k12 := .zero, k13 := .fifteen, k14 := .fifteen, nr1 := true, nr2 := true, nr3 := true, nr4 := true, nr5 := false, checks := [] }
private def rawBlue_2 : Poly16 := { c0 := 1, c1 := 5, c2 := 10, c3 := 10, c4 := 5, c5 := 1 }
def bluePolyQ_2 : Poly16 := { c0 := 65536, c1 := 327680, c2 := 655360, c3 := 655360, c4 := 327680, c5 := 65536 }
private lemma blueEval_2_b0 : evalBlueBranch blueCfg_2 (false, false) = 1208981160972767390269441 := rfl
private lemma blueEval_2_b1 : evalBlueBranch blueCfg_2 (true, false) = 0 := rfl
private lemma blueEval_2_b2 : evalBlueBranch blueCfg_2 (false, true) = 36895177023049302016 := rfl
private lemma blueEval_2_b3 : evalBlueBranch blueCfg_2 (true, true) = 0 := rfl
private lemma blueEval_2 : evalBluePacked blueCfg_2 = rawBlue_2.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_2_b0, blueEval_2_b1, blueEval_2_b2, blueEval_2_b3]; rfl
theorem cBlue_orbit_2 (p : ℝ) : cBlue (reps49 ⟨2, by decide⟩) p = bluePolyQ_2.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨2, by decide⟩) blueBl_2 rfl bluePiv_2 blueR_2 blueNpiv_2 blueCfg_2 rawBlue_2 bluePolyQ_2 rfl rfl rfl blueEval_2 rfl p

-- Orbit 8: s_rep = [0, 0, 1, 1, 1], mult = 140
private def redPiv_8 : Fin 9 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨9, by decide⟩
  | ⟨7, _⟩ => ⟨12, by decide⟩
  | ⟨8, _⟩ => ⟨13, by decide⟩
private def redR_8 : Fin 9 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_8 : List (Fin 15 × List (Fin 9)) := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨7, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]), (⟨10, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩]), (⟨11, by decide⟩, [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩]), (⟨14, by decide⟩, [⟨7, by decide⟩, ⟨8, by decide⟩])]
private def redCfg_8 : RedCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .zero, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .zero, k13 := .zero, k14 := .zero, checks := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨7, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩]), (⟨8, by decide⟩, [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩]), (⟨10, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩]), (⟨11, by decide⟩, [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨9, by decide⟩]), (⟨14, by decide⟩, [⟨12, by decide⟩, ⟨13, by decide⟩])] }
private def rawRed_8 : Poly16 := {}
def redPoly_8 : Poly16 := {}
private lemma redEval_8_b0 : evalRedBranch redCfg_8 (false, false) = 0 := rfl
private lemma redEval_8_b1 : evalRedBranch redCfg_8 (true, false) = 0 := rfl
private lemma redEval_8_b2 : evalRedBranch redCfg_8 (false, true) = 0 := rfl
private lemma redEval_8_b3 : evalRedBranch redCfg_8 (true, true) = 0 := rfl
private lemma redEval_8 : evalRedPacked redCfg_8 = rawRed_8.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_8_b0, redEval_8_b1, redEval_8_b2, redEval_8_b3]; rfl
theorem cRed_orbit_8 (p : ℝ) : cRed (reps49 ⟨8, by decide⟩) p = redPoly_8.eval p :=
  cRed_eq_of_cert (reps49 ⟨8, by decide⟩) redPiv_8 redR_8 redNpiv_8 redCfg_8 rawRed_8 redPoly_8 rfl rfl rfl redEval_8 rfl p

private def blueBl_8 : List (Fin 15) := [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩]
private def bluePiv_8 : Fin 9 → Fin 13
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨6, by decide⟩
  | ⟨5, _⟩ => ⟨9, by decide⟩
  | ⟨6, _⟩ => ⟨10, by decide⟩
  | ⟨7, _⟩ => ⟨11, by decide⟩
  | ⟨8, _⟩ => ⟨12, by decide⟩
private def blueR_8 : Fin 9 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_8 : List (Fin 13 × List (Fin 9)) := [(⟨4, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩]), (⟨5, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]), (⟨7, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩])]
private def blueCfg_8 : BlueCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .zero, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .zero, k13 := .zero, k14 := .zero, nr1 := true, nr2 := true, nr3 := false, nr4 := true, nr5 := true, checks := [(⟨7, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩]), (⟨8, by decide⟩, [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩]), (⟨10, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩]), (⟨11, by decide⟩, [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨9, by decide⟩])] }
private def rawBlue_8 : Poly16 := { c0 := 184, c1 := 96, c2 := 192, c4 := 72 }
def bluePolyQ_8 : Poly16 := { c0 := 376832, c1 := 196608, c2 := 393216, c4 := 147456 }
private lemma blueEval_8_b0 : evalBlueBranch blueCfg_8 (false, false) = 442721858112629768280 := rfl
private lemma blueEval_8_b1 : evalBlueBranch blueCfg_8 (true, false) = 442721858009548455968 := rfl
private lemma blueEval_8_b2 : evalBlueBranch blueCfg_8 (false, true) = 1048608 := rfl
private lemma blueEval_8_b3 : evalBlueBranch blueCfg_8 (true, true) = 442721858009548455968 := rfl
private lemma blueEval_8 : evalBluePacked blueCfg_8 = rawBlue_8.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_8_b0, blueEval_8_b1, blueEval_8_b2, blueEval_8_b3]; rfl
theorem cBlue_orbit_8 (p : ℝ) : cBlue (reps49 ⟨8, by decide⟩) p = bluePolyQ_8.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨8, by decide⟩) blueBl_8 rfl bluePiv_8 blueR_8 blueNpiv_8 blueCfg_8 rawBlue_8 bluePolyQ_8 rfl rfl rfl blueEval_8 rfl p

-- Orbit 14: s_rep = [0, 0, 1, 2, 12], mult = 3360
private def redPiv_14 : Fin 11 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨7, by decide⟩
  | ⟨7, _⟩ => ⟨9, by decide⟩
  | ⟨8, _⟩ => ⟨10, by decide⟩
  | ⟨9, _⟩ => ⟨12, by decide⟩
  | ⟨10, _⟩ => ⟨13, by decide⟩
private def redR_14 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
private def redNpiv_14 : List (Fin 15 × List (Fin 11)) := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨8, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]), (⟨11, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩]), (⟨14, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩])]
private def redCfg_14 : RedCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .zero, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, checks := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨8, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]), (⟨11, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩]), (⟨14, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩])] }
private def rawRed_14 : Poly16 := {}
def redPoly_14 : Poly16 := {}
private lemma redEval_14_b0 : evalRedBranch redCfg_14 (false, false) = 0 := rfl
private lemma redEval_14_b1 : evalRedBranch redCfg_14 (true, false) = 0 := rfl
private lemma redEval_14_b2 : evalRedBranch redCfg_14 (false, true) = 0 := rfl
private lemma redEval_14_b3 : evalRedBranch redCfg_14 (true, true) = 0 := rfl
private lemma redEval_14 : evalRedPacked redCfg_14 = rawRed_14.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_14_b0, redEval_14_b1, redEval_14_b2, redEval_14_b3]; rfl
theorem cRed_orbit_14 (p : ℝ) : cRed (reps49 ⟨14, by decide⟩) p = redPoly_14.eval p :=
  cRed_eq_of_cert (reps49 ⟨14, by decide⟩) redPiv_14 redR_14 redNpiv_14 redCfg_14 rawRed_14 redPoly_14 rfl rfl rfl redEval_14 rfl p

private def blueBl_14 : List (Fin 15) := [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]
private def bluePiv_14 : Fin 11 → Fin 14
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨7, by decide⟩
  | ⟨7, _⟩ => ⟨9, by decide⟩
  | ⟨8, _⟩ => ⟨10, by decide⟩
  | ⟨9, _⟩ => ⟨12, by decide⟩
  | ⟨10, _⟩ => ⟨13, by decide⟩
private def blueR_14 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_14 : List (Fin 14 × List (Fin 11)) := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]), (⟨11, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩])]
private def blueCfg_14 : BlueCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .zero, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, nr1 := true, nr2 := true, nr3 := false, nr4 := false, nr5 := false, checks := [(⟨8, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]), (⟨11, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩]), (⟨14, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩])] }
private def rawBlue_14 : Poly16 := { c0 := 16 }
def bluePolyQ_14 : Poly16 := { c0 := 8192 }
private lemma blueEval_14_b0 : evalBlueBranch blueCfg_14 (false, false) = 16 := rfl
private lemma blueEval_14_b1 : evalBlueBranch blueCfg_14 (true, false) = 0 := rfl
private lemma blueEval_14_b2 : evalBlueBranch blueCfg_14 (false, true) = 0 := rfl
private lemma blueEval_14_b3 : evalBlueBranch blueCfg_14 (true, true) = 0 := rfl
private lemma blueEval_14 : evalBluePacked blueCfg_14 = rawBlue_14.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_14_b0, blueEval_14_b1, blueEval_14_b2, blueEval_14_b3]; rfl
theorem cBlue_orbit_14 (p : ℝ) : cBlue (reps49 ⟨14, by decide⟩) p = bluePolyQ_14.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨14, by decide⟩) blueBl_14 rfl bluePiv_14 blueR_14 blueNpiv_14 blueCfg_14 rawBlue_14 bluePolyQ_14 rfl rfl rfl blueEval_14 rfl p

-- Orbit 16: s_rep = [0, 0, 1, 2, 15], mult = 10080
private def redPiv_16 : Fin 11 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨6, by decide⟩
  | ⟨5, _⟩ => ⟨7, by decide⟩
  | ⟨6, _⟩ => ⟨9, by decide⟩
  | ⟨7, _⟩ => ⟨10, by decide⟩
  | ⟨8, _⟩ => ⟨12, by decide⟩
  | ⟨9, _⟩ => ⟨13, by decide⟩
  | ⟨10, _⟩ => ⟨14, by decide⟩
private def redR_16 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, false, true, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_16 : List (Fin 15 × List (Fin 11)) := [(⟨4, by decide⟩, []), (⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨8, by decide⟩, []), (⟨11, by decide⟩, [])]
private def redCfg_16 : RedCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .hard, k4 := .fifteen, k5 := .zero, k6 := .hard, k7 := .hard, k8 := .fifteen, k9 := .hard, k10 := .hard, k11 := .fifteen, k12 := .hard, k13 := .hard, k14 := .hard, checks := [(⟨4, by decide⟩, []), (⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨8, by decide⟩, []), (⟨11, by decide⟩, [])] }
private def rawRed_16 : Poly16 := { c3 := 96 }
def redPoly_16 : Poly16 := { c3 := 49152 }
private lemma redEval_16_b0 : evalRedBranch redCfg_16 (false, false) = 0 := rfl
private lemma redEval_16_b1 : evalRedBranch redCfg_16 (true, false) = 9007199254740992 := rfl
private lemma redEval_16_b2 : evalRedBranch redCfg_16 (false, true) = 9007199254740992 := rfl
private lemma redEval_16_b3 : evalRedBranch redCfg_16 (true, true) = 9007199254740992 := rfl
private lemma redEval_16 : evalRedPacked redCfg_16 = rawRed_16.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_16_b0, redEval_16_b1, redEval_16_b2, redEval_16_b3]; rfl
theorem cRed_orbit_16 (p : ℝ) : cRed (reps49 ⟨16, by decide⟩) p = redPoly_16.eval p :=
  cRed_eq_of_cert (reps49 ⟨16, by decide⟩) redPiv_16 redR_16 redNpiv_16 redCfg_16 rawRed_16 redPoly_16 rfl rfl rfl redEval_16 rfl p

private def blueBl_16 : List (Fin 15) := [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]
private def bluePiv_16 : Fin 11 → Fin 11
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨6, by decide⟩
  | ⟨7, _⟩ => ⟨7, by decide⟩
  | ⟨8, _⟩ => ⟨8, by decide⟩
  | ⟨9, _⟩ => ⟨9, by decide⟩
  | ⟨10, _⟩ => ⟨10, by decide⟩
private def blueR_16 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, false, true, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_16 : List (Fin 11 × List (Fin 11)) := []
private def blueCfg_16 : BlueCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .hard, k4 := .fifteen, k5 := .zero, k6 := .hard, k7 := .hard, k8 := .fifteen, k9 := .hard, k10 := .hard, k11 := .fifteen, k12 := .hard, k13 := .hard, k14 := .hard, nr1 := true, nr2 := true, nr3 := false, nr4 := false, nr5 := false, checks := [] }
private def rawBlue_16 : Poly16 := { c0 := 16, c1 := 48, c2 := 48, c3 := 16 }
def bluePolyQ_16 : Poly16 := { c0 := 8192, c1 := 24576, c2 := 24576, c3 := 8192 }
private lemma blueEval_16_b0 : evalBlueBranch blueCfg_16 (false, false) = 4503668347895824 := rfl
private lemma blueEval_16_b1 : evalBlueBranch blueCfg_16 (true, false) = 0 := rfl
private lemma blueEval_16_b2 : evalBlueBranch blueCfg_16 (false, true) = 137441050624 := rfl
private lemma blueEval_16_b3 : evalBlueBranch blueCfg_16 (true, true) = 0 := rfl
private lemma blueEval_16 : evalBluePacked blueCfg_16 = rawBlue_16.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_16_b0, blueEval_16_b1, blueEval_16_b2, blueEval_16_b3]; rfl
theorem cBlue_orbit_16 (p : ℝ) : cBlue (reps49 ⟨16, by decide⟩) p = bluePolyQ_16.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨16, by decide⟩) blueBl_16 rfl bluePiv_16 blueR_16 blueNpiv_16 blueCfg_16 rawBlue_16 bluePolyQ_16 rfl rfl rfl blueEval_16 rfl p

-- Orbit 21: s_rep = [0, 1, 1, 2, 3], mult = 7560
private def redPiv_21 : Fin 12 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨7, by decide⟩
  | ⟨7, _⟩ => ⟨9, by decide⟩
  | ⟨8, _⟩ => ⟨10, by decide⟩
  | ⟨9, _⟩ => ⟨11, by decide⟩
  | ⟨10, _⟩ => ⟨12, by decide⟩
  | ⟨11, _⟩ => ⟨14, by decide⟩
private def redR_21 : Fin 12 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, true, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, true, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_21 : List (Fin 15 × List (Fin 12)) := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]), (⟨13, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩])]
private def redCfg_21 : RedCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .zero, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, checks := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩]), (⟨13, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩])] }
private def rawRed_21 : Poly16 := { c0 := 32, c2 := 64 }
def redPoly_21 : Poly16 := { c0 := 8192, c2 := 16384 }
private lemma redEval_21_b0 : evalRedBranch redCfg_21 (false, false) = 0 := rfl
private lemma redEval_21_b1 : evalRedBranch redCfg_21 (true, false) = 137438953472 := rfl
private lemma redEval_21_b2 : evalRedBranch redCfg_21 (false, true) = 32 := rfl
private lemma redEval_21_b3 : evalRedBranch redCfg_21 (true, true) = 137438953472 := rfl
private lemma redEval_21 : evalRedPacked redCfg_21 = rawRed_21.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_21_b0, redEval_21_b1, redEval_21_b2, redEval_21_b3]; rfl
theorem cRed_orbit_21 (p : ℝ) : cRed (reps49 ⟨21, by decide⟩) p = redPoly_21.eval p :=
  cRed_eq_of_cert (reps49 ⟨21, by decide⟩) redPiv_21 redR_21 redNpiv_21 redCfg_21 rawRed_21 redPoly_21 rfl rfl rfl redEval_21 rfl p

private def blueBl_21 : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩, ⟨9, by decide⟩]
private def bluePiv_21 : Fin 12 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨7, by decide⟩
  | ⟨7, _⟩ => ⟨8, by decide⟩
  | ⟨8, _⟩ => ⟨9, by decide⟩
  | ⟨9, _⟩ => ⟨10, by decide⟩
  | ⟨10, _⟩ => ⟨11, by decide⟩
  | ⟨11, _⟩ => ⟨12, by decide⟩
private def blueR_21 : Fin 12 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, true, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_21 : List (Fin 15 × List (Fin 12)) := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩]), (⟨13, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]), (⟨14, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩])]
private def blueCfg_21 : BlueCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .zero, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, nr1 := true, nr2 := false, nr3 := true, nr4 := false, nr5 := false, checks := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]), (⟨0, by decide⟩, [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩]), (⟨9, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩])] }
private def rawBlue_21 : Poly16 := { c0 := 352, c1 := 128, c2 := 64 }
def bluePolyQ_21 : Poly16 := { c0 := 90112, c1 := 32768, c2 := 16384 }
private lemma blueEval_21_b0 : evalBlueBranch blueCfg_21 (false, false) = 4194464 := rfl
private lemma blueEval_21_b1 : evalBlueBranch blueCfg_21 (true, false) = 137441050688 := rfl
private lemma blueEval_21_b2 : evalBlueBranch blueCfg_21 (false, true) = 64 := rfl
private lemma blueEval_21_b3 : evalBlueBranch blueCfg_21 (true, true) = 137441050688 := rfl
private lemma blueEval_21 : evalBluePacked blueCfg_21 = rawBlue_21.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_21_b0, blueEval_21_b1, blueEval_21_b2, blueEval_21_b3]; rfl
theorem cBlue_orbit_21 (p : ℝ) : cBlue (reps49 ⟨21, by decide⟩) p = bluePolyQ_21.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨21, by decide⟩) blueBl_21 rfl bluePiv_21 blueR_21 blueNpiv_21 blueCfg_21 rawBlue_21 bluePolyQ_21 rfl rfl rfl blueEval_21 rfl p

-- Orbit 24: s_rep = [0, 1, 1, 2, 13], mult = 7560
private def redPiv_24 : Fin 11 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨7, by decide⟩
  | ⟨7, _⟩ => ⟨9, by decide⟩
  | ⟨8, _⟩ => ⟨10, by decide⟩
  | ⟨9, _⟩ => ⟨11, by decide⟩
  | ⟨10, _⟩ => ⟨12, by decide⟩
private def redR_24 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_24 : List (Fin 15 × List (Fin 11)) := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩]), (⟨13, by decide⟩, [⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩]), (⟨14, by decide⟩, [])]
private def redCfg_24 : RedCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .zero, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .fifteen, checks := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩]), (⟨13, by decide⟩, [⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩]), (⟨14, by decide⟩, [])] }
private def rawRed_24 : Poly16 := { c1 := 16, c2 := 32 }
def redPoly_24 : Poly16 := { c1 := 8192, c2 := 16384 }
private lemma redEval_24_b0 : evalRedBranch redCfg_24 (false, false) = 0 := rfl
private lemma redEval_24_b1 : evalRedBranch redCfg_24 (true, false) = 68719476736 := rfl
private lemma redEval_24_b2 : evalRedBranch redCfg_24 (false, true) = 1048576 := rfl
private lemma redEval_24_b3 : evalRedBranch redCfg_24 (true, true) = 68719476736 := rfl
private lemma redEval_24 : evalRedPacked redCfg_24 = rawRed_24.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_24_b0, redEval_24_b1, redEval_24_b2, redEval_24_b3]; rfl
theorem cRed_orbit_24 (p : ℝ) : cRed (reps49 ⟨24, by decide⟩) p = redPoly_24.eval p :=
  cRed_eq_of_cert (reps49 ⟨24, by decide⟩) redPiv_24 redR_24 redNpiv_24 redCfg_24 rawRed_24 redPoly_24 rfl rfl rfl redEval_24 rfl p

private def blueBl_24 : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨0, by decide⟩, ⟨9, by decide⟩]
private def bluePiv_24 : Fin 11 → Fin 14
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨7, by decide⟩
  | ⟨7, _⟩ => ⟨8, by decide⟩
  | ⟨8, _⟩ => ⟨9, by decide⟩
  | ⟨9, _⟩ => ⟨10, by decide⟩
  | ⟨10, _⟩ => ⟨11, by decide⟩
private def blueR_24 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_24 : List (Fin 14 × List (Fin 11)) := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩]), (⟨12, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]), (⟨13, by decide⟩, [⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩])]
private def blueCfg_24 : BlueCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .zero, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .fifteen, nr1 := true, nr2 := false, nr3 := true, nr4 := false, nr5 := false, checks := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]), (⟨0, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩]), (⟨9, by decide⟩, [⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩])] }
private def rawBlue_24 : Poly16 := { c0 := 16, c1 := 176, c2 := 32 }
def bluePolyQ_24 : Poly16 := { c0 := 8192, c1 := 90112, c2 := 16384 }
private lemma blueEval_24_b0 : evalBlueBranch blueCfg_24 (false, false) = 5242896 := rfl
private lemma blueEval_24_b1 : evalBlueBranch blueCfg_24 (true, false) = 68722622464 := rfl
private lemma blueEval_24_b2 : evalBlueBranch blueCfg_24 (false, true) = 0 := rfl
private lemma blueEval_24_b3 : evalBlueBranch blueCfg_24 (true, true) = 68722622464 := rfl
private lemma blueEval_24 : evalBluePacked blueCfg_24 = rawBlue_24.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_24_b0, blueEval_24_b1, blueEval_24_b2, blueEval_24_b3]; rfl
theorem cBlue_orbit_24 (p : ℝ) : cBlue (reps49 ⟨24, by decide⟩) p = bluePolyQ_24.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨24, by decide⟩) blueBl_24 rfl bluePiv_24 blueR_24 blueNpiv_24 blueCfg_24 rawBlue_24 bluePolyQ_24 rfl rfl rfl blueEval_24 rfl p

-- Orbit 32: s_rep = [0, 1, 2, 4, 8], mult = 20160
private def redPiv_32 : Fin 13 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨6, by decide⟩
  | ⟨7, _⟩ => ⟨7, by decide⟩
  | ⟨8, _⟩ => ⟨9, by decide⟩
  | ⟨9, _⟩ => ⟨10, by decide⟩
  | ⟨10, _⟩ => ⟨11, by decide⟩
  | ⟨11, _⟩ => ⟨12, by decide⟩
  | ⟨12, _⟩ => ⟨13, by decide⟩
private def redR_32 : Fin 13 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, false, true⟩ ⟨true, false, false, true⟩ ⟨true, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, false, true⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩
private def redNpiv_32 : List (Fin 15 × List (Fin 13)) := [(⟨8, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]), (⟨14, by decide⟩, [⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩])]
private def redCfg_32 : RedCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, checks := [(⟨8, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]), (⟨14, by decide⟩, [⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩])] }
private def rawRed_32 : Poly16 := { c0 := 64, c1 := 128 }
def redPoly_32 : Poly16 := { c0 := 8192, c1 := 16384 }
private lemma redEval_32_b0 : evalRedBranch redCfg_32 (false, false) = 0 := rfl
private lemma redEval_32_b1 : evalRedBranch redCfg_32 (true, false) = 4194304 := rfl
private lemma redEval_32_b2 : evalRedBranch redCfg_32 (false, true) = 64 := rfl
private lemma redEval_32_b3 : evalRedBranch redCfg_32 (true, true) = 4194304 := rfl
private lemma redEval_32 : evalRedPacked redCfg_32 = rawRed_32.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_32_b0, redEval_32_b1, redEval_32_b2, redEval_32_b3]; rfl
theorem cRed_orbit_32 (p : ℝ) : cRed (reps49 ⟨32, by decide⟩) p = redPoly_32.eval p :=
  cRed_eq_of_cert (reps49 ⟨32, by decide⟩) redPiv_32 redR_32 redNpiv_32 redCfg_32 rawRed_32 redPoly_32 rfl rfl rfl redEval_32 rfl p

private def blueBl_32 : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩]
private def bluePiv_32 : Fin 13 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨6, by decide⟩
  | ⟨7, _⟩ => ⟨7, by decide⟩
  | ⟨8, _⟩ => ⟨8, by decide⟩
  | ⟨9, _⟩ => ⟨9, by decide⟩
  | ⟨10, _⟩ => ⟨10, by decide⟩
  | ⟨11, _⟩ => ⟨11, by decide⟩
  | ⟨12, _⟩ => ⟨12, by decide⟩
private def blueR_32 : Fin 13 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, true, true, true⟩ ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, true, false, true⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, true, true, false⟩ ⟨true, false, false, true⟩ ⟨true, false, false, true⟩ ⟨true, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨true, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, false, true⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩
private def blueNpiv_32 : List (Fin 15 × List (Fin 13)) := [(⟨13, by decide⟩, [⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩]), (⟨14, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩])]
private def blueCfg_32 : BlueCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, nr1 := true, nr2 := false, nr3 := false, nr4 := false, nr5 := false, checks := [(⟨14, by decide⟩, [⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩]), (⟨0, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩])] }
private def rawBlue_32 : Poly16 := { c0 := 64, c1 := 128 }
def bluePolyQ_32 : Poly16 := { c0 := 8192, c1 := 16384 }
private lemma blueEval_32_b0 : evalBlueBranch blueCfg_32 (false, false) = 64 := rfl
private lemma blueEval_32_b1 : evalBlueBranch blueCfg_32 (true, false) = 4194304 := rfl
private lemma blueEval_32_b2 : evalBlueBranch blueCfg_32 (false, true) = 0 := rfl
private lemma blueEval_32_b3 : evalBlueBranch blueCfg_32 (true, true) = 4194304 := rfl
private lemma blueEval_32 : evalBluePacked blueCfg_32 = rawBlue_32.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_32_b0, blueEval_32_b1, blueEval_32_b2, blueEval_32_b3]; rfl
theorem cBlue_orbit_32 (p : ℝ) : cBlue (reps49 ⟨32, by decide⟩) p = bluePolyQ_32.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨32, by decide⟩) blueBl_32 rfl bluePiv_32 blueR_32 blueNpiv_32 blueCfg_32 rawBlue_32 bluePolyQ_32 rfl rfl rfl blueEval_32 rfl p

-- Orbit 34: s_rep = [0, 1, 2, 4, 11], mult = 120960
private def redPiv_34 : Fin 13 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨6, by decide⟩
  | ⟨7, _⟩ => ⟨7, by decide⟩
  | ⟨8, _⟩ => ⟨9, by decide⟩
  | ⟨9, _⟩ => ⟨10, by decide⟩
  | ⟨10, _⟩ => ⟨11, by decide⟩
  | ⟨11, _⟩ => ⟨12, by decide⟩
  | ⟨12, _⟩ => ⟨13, by decide⟩
private def redR_34 : Fin 13 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨true, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, true, false, true⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, true, false, true⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, true⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_34 : List (Fin 15 × List (Fin 13)) := [(⟨8, by decide⟩, [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩]), (⟨14, by decide⟩, [])]
private def redCfg_34 : RedCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .fifteen, checks := [(⟨8, by decide⟩, [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩]), (⟨14, by decide⟩, [])] }
private def rawRed_34 : Poly16 := { c1 := 192 }
def redPoly_34 : Poly16 := { c1 := 24576 }
private lemma redEval_34_b0 : evalRedBranch redCfg_34 (false, false) = 0 := rfl
private lemma redEval_34_b1 : evalRedBranch redCfg_34 (true, false) = 4194304 := rfl
private lemma redEval_34_b2 : evalRedBranch redCfg_34 (false, true) = 4194304 := rfl
private lemma redEval_34_b3 : evalRedBranch redCfg_34 (true, true) = 4194304 := rfl
private lemma redEval_34 : evalRedPacked redCfg_34 = rawRed_34.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_34_b0, redEval_34_b1, redEval_34_b2, redEval_34_b3]; rfl
theorem cRed_orbit_34 (p : ℝ) : cRed (reps49 ⟨34, by decide⟩) p = redPoly_34.eval p :=
  cRed_eq_of_cert (reps49 ⟨34, by decide⟩) redPiv_34 redR_34 redNpiv_34 redCfg_34 rawRed_34 redPoly_34 rfl rfl rfl redEval_34 rfl p

private def blueBl_34 : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨0, by decide⟩]
private def bluePiv_34 : Fin 13 → Fin 14
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨6, by decide⟩
  | ⟨7, _⟩ => ⟨7, by decide⟩
  | ⟨8, _⟩ => ⟨8, by decide⟩
  | ⟨9, _⟩ => ⟨9, by decide⟩
  | ⟨10, _⟩ => ⟨10, by decide⟩
  | ⟨11, _⟩ => ⟨11, by decide⟩
  | ⟨12, _⟩ => ⟨12, by decide⟩
private def blueR_34 : Fin 13 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨true, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, true, false, true⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, true, false, true⟩ ⟨false, true, false, true⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨true, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, true⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_34 : List (Fin 14 × List (Fin 13)) := [(⟨13, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩])]
private def blueCfg_34 : BlueCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .fifteen, nr1 := true, nr2 := false, nr3 := false, nr4 := false, nr5 := false, checks := [(⟨0, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩])] }
private def rawBlue_34 : Poly16 := { c0 := 64, c1 := 320 }
def bluePolyQ_34 : Poly16 := { c0 := 8192, c1 := 40960 }
private lemma blueEval_34_b0 : evalBlueBranch blueCfg_34 (false, false) = 4194368 := rfl
private lemma blueEval_34_b1 : evalBlueBranch blueCfg_34 (true, false) = 8388608 := rfl
private lemma blueEval_34_b2 : evalBlueBranch blueCfg_34 (false, true) = 0 := rfl
private lemma blueEval_34_b3 : evalBlueBranch blueCfg_34 (true, true) = 8388608 := rfl
private lemma blueEval_34 : evalBluePacked blueCfg_34 = rawBlue_34.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_34_b0, blueEval_34_b1, blueEval_34_b2, blueEval_34_b3]; rfl
theorem cBlue_orbit_34 (p : ℝ) : cBlue (reps49 ⟨34, by decide⟩) p = bluePolyQ_34.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨34, by decide⟩) blueBl_34 rfl bluePiv_34 blueR_34 blueNpiv_34 blueCfg_34 rawBlue_34 bluePolyQ_34 rfl rfl rfl blueEval_34 rfl p

-- Orbit 35: s_rep = [0, 1, 2, 4, 15], mult = 80640
private def redPiv_35 : Fin 13 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨7, by decide⟩
  | ⟨7, _⟩ => ⟨9, by decide⟩
  | ⟨8, _⟩ => ⟨10, by decide⟩
  | ⟨9, _⟩ => ⟨11, by decide⟩
  | ⟨10, _⟩ => ⟨12, by decide⟩
  | ⟨11, _⟩ => ⟨13, by decide⟩
  | ⟨12, _⟩ => ⟨14, by decide⟩
private def redR_35 : Fin 13 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, true, false, true⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, true, false, true⟩ ⟨true, false, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, true⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
private def redNpiv_35 : List (Fin 15 × List (Fin 13)) := [(⟨4, by decide⟩, []), (⟨8, by decide⟩, [])]
private def redCfg_35 : RedCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .fifteen, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .fifteen, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, checks := [(⟨4, by decide⟩, []), (⟨8, by decide⟩, [])] }
private def rawRed_35 : Poly16 := { c0 := 256, c2 := 320 }
def redPoly_35 : Poly16 := { c0 := 32768, c2 := 40960 }
private lemma redEval_35_b0 : evalRedBranch redCfg_35 (false, false) = 274877907072 := rfl
private lemma redEval_35_b1 : evalRedBranch redCfg_35 (true, false) = 549755813888 := rfl
private lemma redEval_35_b2 : evalRedBranch redCfg_35 (false, true) = 128 := rfl
private lemma redEval_35_b3 : evalRedBranch redCfg_35 (true, true) = 549755813888 := rfl
private lemma redEval_35 : evalRedPacked redCfg_35 = rawRed_35.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_35_b0, redEval_35_b1, redEval_35_b2, redEval_35_b3]; rfl
theorem cRed_orbit_35 (p : ℝ) : cRed (reps49 ⟨35, by decide⟩) p = redPoly_35.eval p :=
  cRed_eq_of_cert (reps49 ⟨35, by decide⟩) redPiv_35 redR_35 redNpiv_35 redCfg_35 rawRed_35 redPoly_35 rfl rfl rfl redEval_35 rfl p

private def blueBl_35 : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩]
private def bluePiv_35 : Fin 13 → Fin 13
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨6, by decide⟩
  | ⟨7, _⟩ => ⟨7, by decide⟩
  | ⟨8, _⟩ => ⟨8, by decide⟩
  | ⟨9, _⟩ => ⟨9, by decide⟩
  | ⟨10, _⟩ => ⟨10, by decide⟩
  | ⟨11, _⟩ => ⟨11, by decide⟩
  | ⟨12, _⟩ => ⟨12, by decide⟩
private def blueR_35 : Fin 13 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, true, false, true⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, true, false, true⟩ ⟨true, false, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, true⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_35 : List (Fin 13 × List (Fin 13)) := []
private def blueCfg_35 : BlueCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .fifteen, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .fifteen, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, nr1 := true, nr2 := false, nr3 := false, nr4 := false, nr5 := false, checks := [] }
private def rawBlue_35 : Poly16 := { c0 := 64, c1 := 128, c2 := 64 }
def bluePolyQ_35 : Poly16 := { c0 := 8192, c1 := 16384, c2 := 8192 }
private lemma blueEval_35_b0 : evalBlueBranch blueCfg_35 (false, false) = 274877907008 := rfl
private lemma blueEval_35_b1 : evalBlueBranch blueCfg_35 (true, false) = 0 := rfl
private lemma blueEval_35_b2 : evalBlueBranch blueCfg_35 (false, true) = 8388608 := rfl
private lemma blueEval_35_b3 : evalBlueBranch blueCfg_35 (true, true) = 0 := rfl
private lemma blueEval_35 : evalBluePacked blueCfg_35 = rawBlue_35.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_35_b0, blueEval_35_b1, blueEval_35_b2, blueEval_35_b3]; rfl
theorem cBlue_orbit_35 (p : ℝ) : cBlue (reps49 ⟨35, by decide⟩) p = bluePolyQ_35.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨35, by decide⟩) blueBl_35 rfl bluePiv_35 blueR_35 blueNpiv_35 blueCfg_35 rawBlue_35 bluePolyQ_35 rfl rfl rfl blueEval_35 rfl p

-- Orbit 37: s_rep = [0, 1, 2, 13, 14], mult = 7560
private def redPiv_37 : Fin 11 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨6, by decide⟩
  | ⟨7, _⟩ => ⟨9, by decide⟩
  | ⟨8, _⟩ => ⟨10, by decide⟩
  | ⟨9, _⟩ => ⟨13, by decide⟩
  | ⟨10, _⟩ => ⟨14, by decide⟩
private def redR_37 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
private def redNpiv_37 : List (Fin 15 × List (Fin 11)) := [(⟨7, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]), (⟨11, by decide⟩, []), (⟨12, by decide⟩, [])]
private def redCfg_37 : RedCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .fifteen, k12 := .fifteen, k13 := .hard, k14 := .hard, checks := [(⟨7, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]), (⟨11, by decide⟩, []), (⟨12, by decide⟩, [])] }
private def rawRed_37 : Poly16 := { c1 := 32, c2 := 16 }
def redPoly_37 : Poly16 := { c1 := 16384, c2 := 8192 }
private lemma redEval_37_b0 : evalRedBranch redCfg_37 (false, false) = 0 := rfl
private lemma redEval_37_b1 : evalRedBranch redCfg_37 (true, false) = 1048576 := rfl
private lemma redEval_37_b2 : evalRedBranch redCfg_37 (false, true) = 68719476736 := rfl
private lemma redEval_37_b3 : evalRedBranch redCfg_37 (true, true) = 1048576 := rfl
private lemma redEval_37 : evalRedPacked redCfg_37 = rawRed_37.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_37_b0, redEval_37_b1, redEval_37_b2, redEval_37_b3]; rfl
theorem cRed_orbit_37 (p : ℝ) : cRed (reps49 ⟨37, by decide⟩) p = redPoly_37.eval p :=
  cRed_eq_of_cert (reps49 ⟨37, by decide⟩) redPiv_37 redR_37 redNpiv_37 redCfg_37 rawRed_37 redPoly_37 rfl rfl rfl redEval_37 rfl p

private def blueBl_37 : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩]
private def bluePiv_37 : Fin 11 → Fin 13
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨6, by decide⟩
  | ⟨7, _⟩ => ⟨8, by decide⟩
  | ⟨8, _⟩ => ⟨9, by decide⟩
  | ⟨9, _⟩ => ⟨10, by decide⟩
  | ⟨10, _⟩ => ⟨11, by decide⟩
private def blueR_37 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_37 : List (Fin 13 × List (Fin 11)) := [(⟨7, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]), (⟨12, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩])]
private def blueCfg_37 : BlueCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .fifteen, k12 := .fifteen, k13 := .hard, k14 := .hard, nr1 := true, nr2 := false, nr3 := false, nr4 := false, nr5 := false, checks := [(⟨8, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]), (⟨0, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩])] }
private def rawBlue_37 : Poly16 := { c0 := 16, c1 := 64, c2 := 48 }
def bluePolyQ_37 : Poly16 := { c0 := 8192, c1 := 32768, c2 := 24576 }
private lemma blueEval_37_b0 : evalBlueBranch blueCfg_37 (false, false) = 68721573904 := rfl
private lemma blueEval_37_b1 : evalBlueBranch blueCfg_37 (true, false) = 68720525312 := rfl
private lemma blueEval_37_b2 : evalBlueBranch blueCfg_37 (false, true) = 0 := rfl
private lemma blueEval_37_b3 : evalBlueBranch blueCfg_37 (true, true) = 68720525312 := rfl
private lemma blueEval_37 : evalBluePacked blueCfg_37 = rawBlue_37.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_37_b0, blueEval_37_b1, blueEval_37_b2, blueEval_37_b3]; rfl
theorem cBlue_orbit_37 (p : ℝ) : cBlue (reps49 ⟨37, by decide⟩) p = bluePolyQ_37.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨37, by decide⟩) blueBl_37 rfl bluePiv_37 blueR_37 blueNpiv_37 blueCfg_37 rawBlue_37 bluePolyQ_37 rfl rfl rfl blueEval_37 rfl p

-- Orbit 46: s_rep = [1, 2, 4, 8, 15], mult = 20160
private def redPiv_46 : Fin 13 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨7, by decide⟩
  | ⟨7, _⟩ => ⟨8, by decide⟩
  | ⟨8, _⟩ => ⟨9, by decide⟩
  | ⟨9, _⟩ => ⟨10, by decide⟩
  | ⟨10, _⟩ => ⟨11, by decide⟩
  | ⟨11, _⟩ => ⟨13, by decide⟩
  | ⟨12, _⟩ => ⟨14, by decide⟩
private def redR_46 : Fin 13 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨true, false, false, true⟩ ⟨true, false, false, true⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨true, false, false, true⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, true⟩ ⟨false, false, false, false⟩
private def redNpiv_46 : List (Fin 15 × List (Fin 13)) := [(⟨4, by decide⟩, []), (⟨12, by decide⟩, [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩])]
private def redCfg_46 : RedCfg := { k0 := .hard, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .fifteen, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, checks := [(⟨4, by decide⟩, []), (⟨12, by decide⟩, [⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩])] }
private def rawRed_46 : Poly16 := { c0 := 128, c1 := 64 }
def redPoly_46 : Poly16 := { c0 := 16384, c1 := 8192 }
private lemma redEval_46_b0 : evalRedBranch redCfg_46 (false, false) = 1048608 := rfl
private lemma redEval_46_b1 : evalRedBranch redCfg_46 (true, false) = 1048608 := rfl
private lemma redEval_46_b2 : evalRedBranch redCfg_46 (false, true) = 1048608 := rfl
private lemma redEval_46_b3 : evalRedBranch redCfg_46 (true, true) = 1048608 := rfl
private lemma redEval_46 : evalRedPacked redCfg_46 = rawRed_46.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_46_b0, redEval_46_b1, redEval_46_b2, redEval_46_b3]; rfl
theorem cRed_orbit_46 (p : ℝ) : cRed (reps49 ⟨46, by decide⟩) p = redPoly_46.eval p :=
  cRed_eq_of_cert (reps49 ⟨46, by decide⟩) redPiv_46 redR_46 redNpiv_46 redCfg_46 rawRed_46 redPoly_46 rfl rfl rfl redEval_46 rfl p

private def blueBl_46 : List (Fin 15) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩]
private def bluePiv_46 : Fin 13 → Fin 14
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨6, by decide⟩
  | ⟨7, _⟩ => ⟨7, by decide⟩
  | ⟨8, _⟩ => ⟨8, by decide⟩
  | ⟨9, _⟩ => ⟨9, by decide⟩
  | ⟨10, _⟩ => ⟨10, by decide⟩
  | ⟨11, _⟩ => ⟨12, by decide⟩
  | ⟨12, _⟩ => ⟨13, by decide⟩
private def blueR_46 : Fin 13 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨true, false, false, true⟩ ⟨true, false, false, true⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨true, false, false, true⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, true⟩ ⟨false, false, false, false⟩
private def blueNpiv_46 : List (Fin 14 × List (Fin 13)) := [(⟨11, by decide⟩, [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩])]
private def blueCfg_46 : BlueCfg := { k0 := .hard, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .fifteen, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, nr1 := false, nr2 := false, nr3 := false, nr4 := false, nr5 := false, checks := [(⟨12, by decide⟩, [⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩])] }
private def rawBlue_46 : Poly16 := { c0 := 64, c1 := 64 }
def bluePolyQ_46 : Poly16 := { c0 := 8192, c1 := 8192 }
private lemma blueEval_46_b0 : evalBlueBranch blueCfg_46 (false, false) = 1048592 := rfl
private lemma blueEval_46_b1 : evalBlueBranch blueCfg_46 (true, false) = 1048592 := rfl
private lemma blueEval_46_b2 : evalBlueBranch blueCfg_46 (false, true) = 1048592 := rfl
private lemma blueEval_46_b3 : evalBlueBranch blueCfg_46 (true, true) = 1048592 := rfl
private lemma blueEval_46 : evalBluePacked blueCfg_46 = rawBlue_46.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_46_b0, blueEval_46_b1, blueEval_46_b2, blueEval_46_b3]; rfl
theorem cBlue_orbit_46 (p : ℝ) : cBlue (reps49 ⟨46, by decide⟩) p = bluePolyQ_46.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨46, by decide⟩) blueBl_46 rfl bluePiv_46 blueR_46 blueNpiv_46 blueCfg_46 rawBlue_46 bluePolyQ_46 rfl rfl rfl blueEval_46 rfl p

-- Orbit 48: s_rep = [1, 2, 13, 14, 15], mult = 2520
private def redPiv_48 : Fin 11 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨8, by decide⟩
  | ⟨7, _⟩ => ⟨10, by decide⟩
  | ⟨8, _⟩ => ⟨11, by decide⟩
  | ⟨9, _⟩ => ⟨12, by decide⟩
  | ⟨10, _⟩ => ⟨13, by decide⟩
private def redR_48 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, false, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨true, false, true, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_48 : List (Fin 15 × List (Fin 11)) := [(⟨4, by decide⟩, []), (⟨7, by decide⟩, []), (⟨9, by decide⟩, []), (⟨14, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩])]
private def redCfg_48 : RedCfg := { k0 := .hard, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .fifteen, k5 := .hard, k6 := .hard, k7 := .fifteen, k8 := .hard, k9 := .fifteen, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, checks := [(⟨4, by decide⟩, []), (⟨7, by decide⟩, []), (⟨9, by decide⟩, []), (⟨14, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩])] }
private def rawRed_48 : Poly16 := { c0 := 128, c1 := 96, c2 := 96, c3 := 16 }
def redPoly_48 : Poly16 := { c0 := 65536, c1 := 49152, c2 := 49152, c3 := 8192 }
private lemma redEval_48_b0 : evalRedBranch redCfg_48 (false, false) = 1126002987630624 := rfl
private lemma redEval_48_b1 : evalRedBranch redCfg_48 (true, false) = 1126002987630624 := rfl
private lemma redEval_48_b2 : evalRedBranch redCfg_48 (false, true) = 1126002987630624 := rfl
private lemma redEval_48_b3 : evalRedBranch redCfg_48 (true, true) = 1126002987630624 := rfl
private lemma redEval_48 : evalRedPacked redCfg_48 = rawRed_48.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_48_b0, redEval_48_b1, redEval_48_b2, redEval_48_b3]; rfl
theorem cRed_orbit_48 (p : ℝ) : cRed (reps49 ⟨48, by decide⟩) p = redPoly_48.eval p :=
  cRed_eq_of_cert (reps49 ⟨48, by decide⟩) redPiv_48 redR_48 redNpiv_48 redCfg_48 rawRed_48 redPoly_48 rfl rfl rfl redEval_48 rfl p

private def blueBl_48 : List (Fin 15) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩]
private def bluePiv_48 : Fin 11 → Fin 12
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨6, by decide⟩
  | ⟨7, _⟩ => ⟨7, by decide⟩
  | ⟨8, _⟩ => ⟨8, by decide⟩
  | ⟨9, _⟩ => ⟨9, by decide⟩
  | ⟨10, _⟩ => ⟨10, by decide⟩
private def blueR_48 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, false, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨true, false, true, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_48 : List (Fin 12 × List (Fin 11)) := [(⟨11, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩])]
private def blueCfg_48 : BlueCfg := { k0 := .hard, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .fifteen, k5 := .hard, k6 := .hard, k7 := .fifteen, k8 := .hard, k9 := .fifteen, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, nr1 := false, nr2 := false, nr3 := false, nr4 := false, nr5 := false, checks := [(⟨14, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩])] }
private def rawBlue_48 : Poly16 := { c0 := 16, c1 := 48, c2 := 48, c3 := 16 }
def bluePolyQ_48 : Poly16 := { c0 := 8192, c1 := 24576, c2 := 24576, c3 := 8192 }
private lemma blueEval_48_b0 : evalBlueBranch blueCfg_48 (false, false) = 1125951447236612 := rfl
private lemma blueEval_48_b1 : evalBlueBranch blueCfg_48 (true, false) = 1125951447236612 := rfl
private lemma blueEval_48_b2 : evalBlueBranch blueCfg_48 (false, true) = 1125951447236612 := rfl
private lemma blueEval_48_b3 : evalBlueBranch blueCfg_48 (true, true) = 1125951447236612 := rfl
private lemma blueEval_48 : evalBluePacked blueCfg_48 = rawBlue_48.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_48_b0, blueEval_48_b1, blueEval_48_b2, blueEval_48_b3]; rfl
theorem cBlue_orbit_48 (p : ℝ) : cBlue (reps49 ⟨48, by decide⟩) p = bluePolyQ_48.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨48, by decide⟩) blueBl_48 rfl bluePiv_48 blueR_48 blueNpiv_48 blueCfg_48 rawBlue_48 bluePolyQ_48 rfl rfl rfl blueEval_48 rfl p

end Optim.RamseyMultiplicity6
