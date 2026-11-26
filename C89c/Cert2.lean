import C89c.LinearF2
import C89c.OrbitsData

namespace Optim.RamseyMultiplicity6

-- Orbit 3: s_rep = [0, 0, 0, 1, 1], mult = 210
private def redPiv_3 : Fin 9 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨7, by decide⟩
  | ⟨6, _⟩ => ⟨10, by decide⟩
  | ⟨7, _⟩ => ⟨12, by decide⟩
  | ⟨8, _⟩ => ⟨14, by decide⟩
private def redR_3 : Fin 9 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_3 : List (Fin 15 × List (Fin 9)) := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨6, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩]), (⟨8, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]), (⟨9, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩]), (⟨11, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩]), (⟨13, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩])]
private def redCfg_3 : RedCfg := { k0 := .zero, k1 := .zero, k2 := .zero, k3 := .hard, k4 := .hard, k5 := .zero, k6 := .zero, k7 := .hard, k8 := .hard, k9 := .zero, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .zero, checks := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨6, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩]), (⟨8, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩]), (⟨9, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩]), (⟨11, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨10, by decide⟩]), (⟨13, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨12, by decide⟩])] }
private def rawRed_3 : Poly16 := { c4 := 24 }
def redPoly_3 : Poly16 := { c4 := 49152 }
private lemma redEval_3_b0 : evalRedBranch redCfg_3 (false, false) = 0 := rfl
private lemma redEval_3_b1 : evalRedBranch redCfg_3 (true, false) = 147573952589676412928 := rfl
private lemma redEval_3_b2 : evalRedBranch redCfg_3 (false, true) = 147573952589676412928 := rfl
private lemma redEval_3_b3 : evalRedBranch redCfg_3 (true, true) = 147573952589676412928 := rfl
private lemma redEval_3 : evalRedPacked redCfg_3 = rawRed_3.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_3_b0, redEval_3_b1, redEval_3_b2, redEval_3_b3]; rfl
theorem cRed_orbit_3 (p : ℝ) : cRed (reps49 ⟨3, by decide⟩) p = redPoly_3.eval p :=
  cRed_eq_of_cert (reps49 ⟨3, by decide⟩) redPiv_3 redR_3 redNpiv_3 redCfg_3 rawRed_3 redPoly_3 rfl rfl rfl redEval_3 rfl p

private def blueBl_3 : List (Fin 15) := [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨14, by decide⟩]
private def bluePiv_3 : Fin 9 → Fin 12
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨6, by decide⟩
  | ⟨5, _⟩ => ⟨8, by decide⟩
  | ⟨6, _⟩ => ⟨9, by decide⟩
  | ⟨7, _⟩ => ⟨10, by decide⟩
  | ⟨8, _⟩ => ⟨11, by decide⟩
private def blueR_3 : Fin 9 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_3 : List (Fin 12 × List (Fin 9)) := [(⟨3, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]), (⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩]), (⟨7, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩])]
private def blueCfg_3 : BlueCfg := { k0 := .zero, k1 := .zero, k2 := .zero, k3 := .hard, k4 := .hard, k5 := .zero, k6 := .zero, k7 := .hard, k8 := .hard, k9 := .zero, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .zero, nr1 := true, nr2 := true, nr3 := true, nr4 := false, nr5 := true, checks := [(⟨8, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩]), (⟨11, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨10, by decide⟩]), (⟨13, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨12, by decide⟩])] }
private def rawBlue_3 : Poly16 := { c0 := 184, c1 := 160, c2 := 240, c3 := 64, c4 := 80, c5 := 24 }
def bluePolyQ_3 : Poly16 := { c0 := 376832, c1 := 327680, c2 := 491520, c3 := 131072, c4 := 163840, c5 := 49152 }
private lemma blueEval_3_b0 : evalBlueBranch blueCfg_3 (false, false) = 9671996861734728800141400 := rfl
private lemma blueEval_3_b1 : evalBlueBranch blueCfg_3 (true, false) = 9671849283278711294525472 := rfl
private lemma blueEval_3_b2 : evalBlueBranch blueCfg_3 (false, true) = 274880004128 := rfl
private lemma blueEval_3_b3 : evalBlueBranch blueCfg_3 (true, true) = 9671849283278711294525472 := rfl
private lemma blueEval_3 : evalBluePacked blueCfg_3 = rawBlue_3.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_3_b0, blueEval_3_b1, blueEval_3_b2, blueEval_3_b3]; rfl
theorem cBlue_orbit_3 (p : ℝ) : cBlue (reps49 ⟨3, by decide⟩) p = bluePolyQ_3.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨3, by decide⟩) blueBl_3 rfl bluePiv_3 blueR_3 blueNpiv_3 blueCfg_3 rawBlue_3 bluePolyQ_3 rfl rfl rfl blueEval_3 rfl p

-- Orbit 4: s_rep = [0, 0, 0, 1, 2], mult = 2520
private def redPiv_4 : Fin 12 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨7, by decide⟩
  | ⟨6, _⟩ => ⟨8, by decide⟩
  | ⟨7, _⟩ => ⟨10, by decide⟩
  | ⟨8, _⟩ => ⟨11, by decide⟩
  | ⟨9, _⟩ => ⟨12, by decide⟩
  | ⟨10, _⟩ => ⟨13, by decide⟩
  | ⟨11, _⟩ => ⟨14, by decide⟩
private def redR_4 : Fin 12 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, false, true, false⟩ ⟨true, false, true, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, true, true, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩
private def redNpiv_4 : List (Fin 15 × List (Fin 12)) := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨6, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩]), (⟨9, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩])]
private def redCfg_4 : RedCfg := { k0 := .zero, k1 := .zero, k2 := .zero, k3 := .hard, k4 := .hard, k5 := .zero, k6 := .zero, k7 := .hard, k8 := .hard, k9 := .zero, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, checks := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨6, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩]), (⟨9, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩])] }
private def rawRed_4 : Poly16 := { c4 := 96 }
def redPoly_4 : Poly16 := { c4 := 24576 }
private lemma redEval_4_b0 : evalRedBranch redCfg_4 (false, false) = 0 := rfl
private lemma redEval_4_b1 : evalRedBranch redCfg_4 (true, false) = 590295810358705651712 := rfl
private lemma redEval_4_b2 : evalRedBranch redCfg_4 (false, true) = 590295810358705651712 := rfl
private lemma redEval_4_b3 : evalRedBranch redCfg_4 (true, true) = 590295810358705651712 := rfl
private lemma redEval_4 : evalRedPacked redCfg_4 = rawRed_4.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_4_b0, redEval_4_b1, redEval_4_b2, redEval_4_b3]; rfl
theorem cRed_orbit_4 (p : ℝ) : cRed (reps49 ⟨4, by decide⟩) p = redPoly_4.eval p :=
  cRed_eq_of_cert (reps49 ⟨4, by decide⟩) redPiv_4 redR_4 redNpiv_4 redCfg_4 rawRed_4 redPoly_4 rfl rfl rfl redEval_4 rfl p

private def blueBl_4 : List (Fin 15) := [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
private def bluePiv_4 : Fin 12 → Fin 12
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
private def blueR_4 : Fin 12 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, false, true, false⟩ ⟨true, false, true, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, true, true, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_4 : List (Fin 12 × List (Fin 12)) := []
private def blueCfg_4 : BlueCfg := { k0 := .zero, k1 := .zero, k2 := .zero, k3 := .hard, k4 := .hard, k5 := .zero, k6 := .zero, k7 := .hard, k8 := .hard, k9 := .zero, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, nr1 := true, nr2 := true, nr3 := true, nr4 := false, nr5 := false, checks := [] }
private def rawBlue_4 : Poly16 := { c0 := 352, c1 := 384, c2 := 960, c3 := 128, c4 := 96 }
def bluePolyQ_4 : Poly16 := { c0 := 90112, c1 := 98304, c2 := 245760, c3 := 32768, c4 := 24576 }
private lemma blueEval_4_b0 : evalBlueBranch blueCfg_4 (false, false) = 590313825306975142048 := rfl
private lemma blueEval_4_b1 : evalBlueBranch blueCfg_4 (true, false) = 590304818794917265472 := rfl
private lemma blueEval_4_b2 : evalBlueBranch blueCfg_4 (false, true) = 1099520016448 := rfl
private lemma blueEval_4_b3 : evalBlueBranch blueCfg_4 (true, true) = 590304818794917265472 := rfl
private lemma blueEval_4 : evalBluePacked blueCfg_4 = rawBlue_4.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_4_b0, blueEval_4_b1, blueEval_4_b2, blueEval_4_b3]; rfl
theorem cBlue_orbit_4 (p : ℝ) : cBlue (reps49 ⟨4, by decide⟩) p = bluePolyQ_4.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨4, by decide⟩) blueBl_4 rfl bluePiv_4 blueR_4 blueNpiv_4 blueCfg_4 rawBlue_4 bluePolyQ_4 rfl rfl rfl blueEval_4 rfl p

-- Orbit 10: s_rep = [0, 0, 1, 1, 14], mult = 840
private def redPiv_10 : Fin 8 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨9, by decide⟩
  | ⟨7, _⟩ => ⟨12, by decide⟩
private def redR_10 : Fin 8 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_10 : List (Fin 15 × List (Fin 8)) := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨7, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]), (⟨10, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩]), (⟨11, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩]), (⟨13, by decide⟩, []), (⟨14, by decide⟩, [])]
private def redCfg_10 : RedCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .zero, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .zero, k13 := .fifteen, k14 := .fifteen, checks := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨7, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩]), (⟨10, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩]), (⟨11, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨9, by decide⟩]), (⟨13, by decide⟩, []), (⟨14, by decide⟩, [])] }
private def rawRed_10 : Poly16 := {}
def redPoly_10 : Poly16 := {}
private lemma redEval_10_b0 : evalRedBranch redCfg_10 (false, false) = 0 := rfl
private lemma redEval_10_b1 : evalRedBranch redCfg_10 (true, false) = 0 := rfl
private lemma redEval_10_b2 : evalRedBranch redCfg_10 (false, true) = 0 := rfl
private lemma redEval_10_b3 : evalRedBranch redCfg_10 (true, true) = 0 := rfl
private lemma redEval_10 : evalRedPacked redCfg_10 = rawRed_10.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_10_b0, redEval_10_b1, redEval_10_b2, redEval_10_b3]; rfl
theorem cRed_orbit_10 (p : ℝ) : cRed (reps49 ⟨10, by decide⟩) p = redPoly_10.eval p :=
  cRed_eq_of_cert (reps49 ⟨10, by decide⟩) redPiv_10 redR_10 redNpiv_10 redCfg_10 rawRed_10 redPoly_10 rfl rfl rfl redEval_10 rfl p

private def blueBl_10 : List (Fin 15) := [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨12, by decide⟩]
private def bluePiv_10 : Fin 8 → Fin 12
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨8, by decide⟩
  | ⟨7, _⟩ => ⟨11, by decide⟩
private def blueR_10 : Fin 8 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨false, true, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_10 : List (Fin 12 × List (Fin 8)) := [(⟨4, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩]), (⟨7, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩]), (⟨9, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]), (⟨10, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩])]
private def blueCfg_10 : BlueCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .zero, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .zero, k13 := .fifteen, k14 := .fifteen, nr1 := true, nr2 := true, nr3 := false, nr4 := true, nr5 := false, checks := [(⟨7, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩]), (⟨10, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩]), (⟨0, by decide⟩, [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩]), (⟨1, by decide⟩, [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩])] }
private def rawBlue_10 : Poly16 := { c0 := 4, c1 := 8, c2 := 52 }
def bluePolyQ_10 : Poly16 := { c0 := 16384, c1 := 32768, c2 := 212992 }
private lemma blueEval_10_b0 : evalBlueBranch blueCfg_10 (false, false) = 85899870212 := rfl
private lemma blueEval_10_b1 : evalBlueBranch blueCfg_10 (true, false) = 68719476736 := rfl
private lemma blueEval_10_b2 : evalBlueBranch blueCfg_10 (false, true) = 0 := rfl
private lemma blueEval_10_b3 : evalBlueBranch blueCfg_10 (true, true) = 68719476736 := rfl
private lemma blueEval_10 : evalBluePacked blueCfg_10 = rawBlue_10.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_10_b0, blueEval_10_b1, blueEval_10_b2, blueEval_10_b3]; rfl
theorem cBlue_orbit_10 (p : ℝ) : cBlue (reps49 ⟨10, by decide⟩) p = bluePolyQ_10.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨10, by decide⟩) blueBl_10 rfl bluePiv_10 blueR_10 blueNpiv_10 blueCfg_10 rawBlue_10 bluePolyQ_10 rfl rfl rfl blueEval_10 rfl p

-- Orbit 17: s_rep = [0, 0, 1, 14, 15], mult = 840
private def redPiv_17 : Fin 8 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨6, by decide⟩
  | ⟨5, _⟩ => ⟨9, by decide⟩
  | ⟨6, _⟩ => ⟨13, by decide⟩
  | ⟨7, _⟩ => ⟨14, by decide⟩
private def redR_17 : Fin 8 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_17 : List (Fin 15 × List (Fin 8)) := [(⟨4, by decide⟩, []), (⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨7, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]), (⟨8, by decide⟩, []), (⟨10, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩]), (⟨11, by decide⟩, []), (⟨12, by decide⟩, [])]
private def redCfg_17 : RedCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .hard, k4 := .fifteen, k5 := .zero, k6 := .hard, k7 := .hard, k8 := .fifteen, k9 := .hard, k10 := .hard, k11 := .fifteen, k12 := .fifteen, k13 := .hard, k14 := .hard, checks := [(⟨4, by decide⟩, []), (⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨7, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩]), (⟨8, by decide⟩, []), (⟨10, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩]), (⟨11, by decide⟩, []), (⟨12, by decide⟩, [])] }
private def rawRed_17 : Poly16 := {}
def redPoly_17 : Poly16 := {}
private lemma redEval_17_b0 : evalRedBranch redCfg_17 (false, false) = 0 := rfl
private lemma redEval_17_b1 : evalRedBranch redCfg_17 (true, false) = 0 := rfl
private lemma redEval_17_b2 : evalRedBranch redCfg_17 (false, true) = 0 := rfl
private lemma redEval_17_b3 : evalRedBranch redCfg_17 (true, true) = 0 := rfl
private lemma redEval_17 : evalRedPacked redCfg_17 = rawRed_17.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_17_b0, redEval_17_b1, redEval_17_b2, redEval_17_b3]; rfl
theorem cRed_orbit_17 (p : ℝ) : cRed (reps49 ⟨17, by decide⟩) p = redPoly_17.eval p :=
  cRed_eq_of_cert (reps49 ⟨17, by decide⟩) redPiv_17 redR_17 redNpiv_17 redCfg_17 rawRed_17 redPoly_17 rfl rfl rfl redEval_17 rfl p

private def blueBl_17 : List (Fin 15) := [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]
private def bluePiv_17 : Fin 8 → Fin 10
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨6, by decide⟩
  | ⟨7, _⟩ => ⟨7, by decide⟩
private def blueR_17 : Fin 8 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_17 : List (Fin 10 × List (Fin 8)) := [(⟨8, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]), (⟨9, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩])]
private def blueCfg_17 : BlueCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .hard, k4 := .fifteen, k5 := .zero, k6 := .hard, k7 := .hard, k8 := .fifteen, k9 := .hard, k10 := .hard, k11 := .fifteen, k12 := .fifteen, k13 := .hard, k14 := .hard, nr1 := true, nr2 := true, nr3 := false, nr4 := false, nr5 := false, checks := [(⟨0, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]), (⟨1, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩])] }
private def rawBlue_17 : Poly16 := { c0 := 4, c1 := 4, c3 := 4, c4 := 4 }
def bluePolyQ_17 : Poly16 := { c0 := 16384, c1 := 16384, c3 := 16384, c4 := 16384 }
private lemma blueEval_17_b0 : evalBlueBranch blueCfg_17 (false, false) = 73788102194745311236 := rfl
private lemma blueEval_17_b1 : evalBlueBranch blueCfg_17 (true, false) = 0 := rfl
private lemma blueEval_17_b2 : evalBlueBranch blueCfg_17 (false, true) = 0 := rfl
private lemma blueEval_17_b3 : evalBlueBranch blueCfg_17 (true, true) = 0 := rfl
private lemma blueEval_17 : evalBluePacked blueCfg_17 = rawBlue_17.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_17_b0, blueEval_17_b1, blueEval_17_b2, blueEval_17_b3]; rfl
theorem cBlue_orbit_17 (p : ℝ) : cBlue (reps49 ⟨17, by decide⟩) p = bluePolyQ_17.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨17, by decide⟩) blueBl_17 rfl bluePiv_17 blueR_17 blueNpiv_17 blueCfg_17 rawBlue_17 bluePolyQ_17 rfl rfl rfl blueEval_17 rfl p

-- Orbit 22: s_rep = [0, 1, 1, 2, 4], mult = 60480
private def redPiv_22 : Fin 14 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨7, by decide⟩
  | ⟨7, _⟩ => ⟨8, by decide⟩
  | ⟨8, _⟩ => ⟨9, by decide⟩
  | ⟨9, _⟩ => ⟨10, by decide⟩
  | ⟨10, _⟩ => ⟨11, by decide⟩
  | ⟨11, _⟩ => ⟨12, by decide⟩
  | ⟨12, _⟩ => ⟨13, by decide⟩
  | ⟨13, _⟩ => ⟨14, by decide⟩
private def redR_22 : Fin 14 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨true, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, true, false, true⟩ ⟨false, true, false, true⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, true, false, true⟩ ⟨false, true, false, true⟩ ⟨true, false, true, false⟩ ⟨true, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨13, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, true⟩ ⟨false, true, false, true⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
private def redNpiv_22 : List (Fin 15 × List (Fin 14)) := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩])]
private def redCfg_22 : RedCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .zero, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, checks := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩])] }
private def rawRed_22 : Poly16 := { c0 := 256, c1 := 256, c2 := 128 }
def redPoly_22 : Poly16 := { c0 := 16384, c1 := 16384, c2 := 8192 }
private lemma redEval_22_b0 : evalRedBranch redCfg_22 (false, false) = 8388736 := rfl
private lemma redEval_22_b1 : evalRedBranch redCfg_22 (true, false) = 274882101248 := rfl
private lemma redEval_22_b2 : evalRedBranch redCfg_22 (false, true) = 128 := rfl
private lemma redEval_22_b3 : evalRedBranch redCfg_22 (true, true) = 274882101248 := rfl
private lemma redEval_22 : evalRedPacked redCfg_22 = rawRed_22.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_22_b0, redEval_22_b1, redEval_22_b2, redEval_22_b3]; rfl
theorem cRed_orbit_22 (p : ℝ) : cRed (reps49 ⟨22, by decide⟩) p = redPoly_22.eval p :=
  cRed_eq_of_cert (reps49 ⟨22, by decide⟩) redPiv_22 redR_22 redNpiv_22 redCfg_22 rawRed_22 redPoly_22 rfl rfl rfl redEval_22 rfl p

private def blueBl_22 : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩, ⟨9, by decide⟩]
private def bluePiv_22 : Fin 14 → Fin 15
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
  | ⟨12, _⟩ => ⟨13, by decide⟩
  | ⟨13, _⟩ => ⟨14, by decide⟩
private def blueR_22 : Fin 14 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨true, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, true, false, true⟩ ⟨false, true, false, true⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, true, false, true⟩ ⟨false, true, false, true⟩ ⟨true, false, true, false⟩ ⟨true, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, true⟩ ⟨false, true, false, true⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨13, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_22 : List (Fin 15 × List (Fin 14)) := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩])]
private def blueCfg_22 : BlueCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .zero, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, nr1 := true, nr2 := false, nr3 := true, nr4 := false, nr5 := false, checks := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩])] }
private def rawBlue_22 : Poly16 := { c0 := 640, c1 := 512, c2 := 128 }
def bluePolyQ_22 : Poly16 := { c0 := 40960, c1 := 32768, c2 := 8192 }
private lemma blueEval_22_b0 : evalBlueBranch blueCfg_22 (false, false) = 8388864 := rfl
private lemma blueEval_22_b1 : evalBlueBranch blueCfg_22 (true, false) = 274890489984 := rfl
private lemma blueEval_22_b2 : evalBlueBranch blueCfg_22 (false, true) = 128 := rfl
private lemma blueEval_22_b3 : evalBlueBranch blueCfg_22 (true, true) = 274890489984 := rfl
private lemma blueEval_22 : evalBluePacked blueCfg_22 = rawBlue_22.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_22_b0, blueEval_22_b1, blueEval_22_b2, blueEval_22_b3]; rfl
theorem cBlue_orbit_22 (p : ℝ) : cBlue (reps49 ⟨22, by decide⟩) p = bluePolyQ_22.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨22, by decide⟩) blueBl_22 rfl bluePiv_22 blueR_22 blueNpiv_22 blueCfg_22 rawBlue_22 bluePolyQ_22 rfl rfl rfl blueEval_22 rfl p

-- Orbit 26: s_rep = [0, 1, 1, 14, 14], mult = 630
private def redPiv_26 : Fin 8 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨9, by decide⟩
  | ⟨7, _⟩ => ⟨14, by decide⟩
private def redR_26 : Fin 8 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨true, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_26 : List (Fin 15 × List (Fin 8)) := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]), (⟨7, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]), (⟨10, by decide⟩, []), (⟨11, by decide⟩, []), (⟨12, by decide⟩, []), (⟨13, by decide⟩, [])]
private def redCfg_26 : RedCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .zero, k10 := .fifteen, k11 := .fifteen, k12 := .fifteen, k13 := .fifteen, k14 := .zero, checks := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]), (⟨7, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]), (⟨10, by decide⟩, []), (⟨11, by decide⟩, []), (⟨12, by decide⟩, []), (⟨13, by decide⟩, [])] }
private def rawRed_26 : Poly16 := { c1 := 8, c4 := 4 }
def redPoly_26 : Poly16 := { c1 := 32768, c4 := 16384 }
private lemma redEval_26_b0 : evalRedBranch redCfg_26 (false, false) = 0 := rfl
private lemma redEval_26_b1 : evalRedBranch redCfg_26 (true, false) = 262144 := rfl
private lemma redEval_26_b2 : evalRedBranch redCfg_26 (false, true) = 73786976294838206464 := rfl
private lemma redEval_26_b3 : evalRedBranch redCfg_26 (true, true) = 262144 := rfl
private lemma redEval_26 : evalRedPacked redCfg_26 = rawRed_26.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_26_b0, redEval_26_b1, redEval_26_b2, redEval_26_b3]; rfl
theorem cRed_orbit_26 (p : ℝ) : cRed (reps49 ⟨26, by decide⟩) p = redPoly_26.eval p :=
  cRed_eq_of_cert (reps49 ⟨26, by decide⟩) redPiv_26 redR_26 redNpiv_26 redCfg_26 rawRed_26 redPoly_26 rfl rfl rfl redEval_26 rfl p

private def blueBl_26 : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨0, by decide⟩, ⟨9, by decide⟩, ⟨14, by decide⟩]
private def bluePiv_26 : Fin 8 → Fin 11
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨9, by decide⟩
  | ⟨7, _⟩ => ⟨10, by decide⟩
private def blueR_26 : Fin 8 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨true, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_26 : List (Fin 11 × List (Fin 8)) := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩]), (⟨7, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩])]
private def blueCfg_26 : BlueCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .zero, k10 := .fifteen, k11 := .fifteen, k12 := .fifteen, k13 := .fifteen, k14 := .zero, nr1 := true, nr2 := false, nr3 := true, nr4 := false, nr5 := true, checks := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩]), (⟨0, by decide⟩, [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩])] }
private def rawBlue_26 : Poly16 := { c0 := 4, c1 := 8, c2 := 24, c4 := 12 }
def bluePolyQ_26 : Poly16 := { c0 := 16384, c1 := 32768, c2 := 98304, c4 := 49152 }
private lemma blueEval_26_b0 : evalBlueBranch blueCfg_26 (false, false) = 73786976397917421572 := rfl
private lemma blueEval_26_b1 : evalBlueBranch blueCfg_26 (true, false) = 73786976294838468608 := rfl
private lemma blueEval_26_b2 : evalBlueBranch blueCfg_26 (false, true) = 0 := rfl
private lemma blueEval_26_b3 : evalBlueBranch blueCfg_26 (true, true) = 73786976294838468608 := rfl
private lemma blueEval_26 : evalBluePacked blueCfg_26 = rawBlue_26.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_26_b0, blueEval_26_b1, blueEval_26_b2, blueEval_26_b3]; rfl
theorem cBlue_orbit_26 (p : ℝ) : cBlue (reps49 ⟨26, by decide⟩) p = bluePolyQ_26.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨26, by decide⟩) blueBl_26 rfl bluePiv_26 blueR_26 blueNpiv_26 blueCfg_26 rawBlue_26 bluePolyQ_26 rfl rfl rfl blueEval_26 rfl p

-- Orbit 28: s_rep = [0, 1, 2, 3, 4], mult = 80640
private def redPiv_28 : Fin 14 → Fin 15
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
  | ⟨11, _⟩ => ⟨12, by decide⟩
  | ⟨12, _⟩ => ⟨13, by decide⟩
  | ⟨13, _⟩ => ⟨14, by decide⟩
private def redR_28 : Fin 14 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, true, false, true⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨true, true, false, true⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, true⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨13, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩
private def redNpiv_28 : List (Fin 15 × List (Fin 14)) := [(⟨7, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩])]
private def redCfg_28 : RedCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, checks := [(⟨7, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩])] }
private def rawRed_28 : Poly16 := { c0 := 128, c1 := 256 }
def redPoly_28 : Poly16 := { c0 := 8192, c1 := 16384 }
private lemma redEval_28_b0 : evalRedBranch redCfg_28 (false, false) = 0 := rfl
private lemma redEval_28_b1 : evalRedBranch redCfg_28 (true, false) = 8388608 := rfl
private lemma redEval_28_b2 : evalRedBranch redCfg_28 (false, true) = 128 := rfl
private lemma redEval_28_b3 : evalRedBranch redCfg_28 (true, true) = 8388608 := rfl
private lemma redEval_28 : evalRedPacked redCfg_28 = rawRed_28.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_28_b0, redEval_28_b1, redEval_28_b2, redEval_28_b3]; rfl
theorem cRed_orbit_28 (p : ℝ) : cRed (reps49 ⟨28, by decide⟩) p = redPoly_28.eval p :=
  cRed_eq_of_cert (reps49 ⟨28, by decide⟩) redPiv_28 redR_28 redNpiv_28 redCfg_28 rawRed_28 redPoly_28 rfl rfl rfl redEval_28 rfl p

private def blueBl_28 : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩]
private def bluePiv_28 : Fin 14 → Fin 15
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
  | ⟨13, _⟩ => ⟨13, by decide⟩
private def blueR_28 : Fin 14 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, true, true, true⟩ ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, true, true⟩ ⟨true, true, false, true⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨true, true, false, true⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, true⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨13, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩
private def blueNpiv_28 : List (Fin 15 × List (Fin 14)) := [(⟨14, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩])]
private def blueCfg_28 : BlueCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, nr1 := true, nr2 := false, nr3 := false, nr4 := false, nr5 := false, checks := [(⟨0, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩])] }
private def rawBlue_28 : Poly16 := { c0 := 640, c1 := 256 }
def bluePolyQ_28 : Poly16 := { c0 := 40960, c1 := 16384 }
private lemma blueEval_28_b0 : evalBlueBranch blueCfg_28 (false, false) = 256 := rfl
private lemma blueEval_28_b1 : evalBlueBranch blueCfg_28 (true, false) = 8388736 := rfl
private lemma blueEval_28_b2 : evalBlueBranch blueCfg_28 (false, true) = 128 := rfl
private lemma blueEval_28_b3 : evalBlueBranch blueCfg_28 (true, true) = 8388736 := rfl
private lemma blueEval_28 : evalBluePacked blueCfg_28 = rawBlue_28.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_28_b0, blueEval_28_b1, blueEval_28_b2, blueEval_28_b3]; rfl
theorem cBlue_orbit_28 (p : ℝ) : cBlue (reps49 ⟨28, by decide⟩) p = bluePolyQ_28.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨28, by decide⟩) blueBl_28 rfl bluePiv_28 blueR_28 blueNpiv_28 blueCfg_28 rawBlue_28 bluePolyQ_28 rfl rfl rfl blueEval_28 rfl p

-- Orbit 29: s_rep = [0, 1, 2, 3, 12], mult = 30240
private def redPiv_29 : Fin 11 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨6, by decide⟩
  | ⟨7, _⟩ => ⟨9, by decide⟩
  | ⟨8, _⟩ => ⟨10, by decide⟩
  | ⟨9, _⟩ => ⟨11, by decide⟩
  | ⟨10, _⟩ => ⟨12, by decide⟩
private def redR_29 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, false, true, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_29 : List (Fin 15 × List (Fin 11)) := [(⟨7, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]), (⟨8, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]), (⟨13, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩]), (⟨14, by decide⟩, [])]
private def redCfg_29 : RedCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .fifteen, checks := [(⟨7, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]), (⟨8, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]), (⟨13, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩]), (⟨14, by decide⟩, [])] }
private def rawRed_29 : Poly16 := {}
def redPoly_29 : Poly16 := {}
private lemma redEval_29_b0 : evalRedBranch redCfg_29 (false, false) = 0 := rfl
private lemma redEval_29_b1 : evalRedBranch redCfg_29 (true, false) = 0 := rfl
private lemma redEval_29_b2 : evalRedBranch redCfg_29 (false, true) = 0 := rfl
private lemma redEval_29_b3 : evalRedBranch redCfg_29 (true, true) = 0 := rfl
private lemma redEval_29 : evalRedPacked redCfg_29 = rawRed_29.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_29_b0, redEval_29_b1, redEval_29_b2, redEval_29_b3]; rfl
theorem cRed_orbit_29 (p : ℝ) : cRed (reps49 ⟨29, by decide⟩) p = redPoly_29.eval p :=
  cRed_eq_of_cert (reps49 ⟨29, by decide⟩) redPiv_29 redR_29 redNpiv_29 redCfg_29 rawRed_29 redPoly_29 rfl rfl rfl redEval_29 rfl p

private def blueBl_29 : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨0, by decide⟩]
private def bluePiv_29 : Fin 11 → Fin 14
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
private def blueR_29 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨true, false, true, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_29 : List (Fin 14 × List (Fin 11)) := [(⟨7, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]), (⟨12, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩]), (⟨13, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩])]
private def blueCfg_29 : BlueCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .fifteen, nr1 := true, nr2 := false, nr3 := false, nr4 := false, nr5 := false, checks := [(⟨8, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]), (⟨13, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩]), (⟨0, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩])] }
private def rawBlue_29 : Poly16 := { c0 := 16, c1 := 16 }
def bluePolyQ_29 : Poly16 := { c0 := 8192, c1 := 8192 }
private lemma blueEval_29_b0 : evalBlueBranch blueCfg_29 (false, false) = 1048592 := rfl
private lemma blueEval_29_b1 : evalBlueBranch blueCfg_29 (true, false) = 0 := rfl
private lemma blueEval_29_b2 : evalBlueBranch blueCfg_29 (false, true) = 0 := rfl
private lemma blueEval_29_b3 : evalBlueBranch blueCfg_29 (true, true) = 0 := rfl
private lemma blueEval_29 : evalBluePacked blueCfg_29 = rawBlue_29.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_29_b0, blueEval_29_b1, blueEval_29_b2, blueEval_29_b3]; rfl
theorem cBlue_orbit_29 (p : ℝ) : cBlue (reps49 ⟨29, by decide⟩) p = bluePolyQ_29.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨29, by decide⟩) blueBl_29 rfl bluePiv_29 blueR_29 blueNpiv_29 blueCfg_29 rawBlue_29 bluePolyQ_29 rfl rfl rfl blueEval_29 rfl p

-- Orbit 33: s_rep = [0, 1, 2, 4, 9], mult = 80640
private def redPiv_33 : Fin 13 → Fin 15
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
private def redR_33 : Fin 13 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, false, true, true⟩ ⟨true, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_33 : List (Fin 15 × List (Fin 13)) := [(⟨8, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]), (⟨14, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩])]
private def redCfg_33 : RedCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, checks := [(⟨8, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]), (⟨14, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩])] }
private def rawRed_33 : Poly16 := { c0 := 64 }
def redPoly_33 : Poly16 := { c0 := 8192 }
private lemma redEval_33_b0 : evalRedBranch redCfg_33 (false, false) = 64 := rfl
private lemma redEval_33_b1 : evalRedBranch redCfg_33 (true, false) = 0 := rfl
private lemma redEval_33_b2 : evalRedBranch redCfg_33 (false, true) = 0 := rfl
private lemma redEval_33_b3 : evalRedBranch redCfg_33 (true, true) = 0 := rfl
private lemma redEval_33 : evalRedPacked redCfg_33 = rawRed_33.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_33_b0, redEval_33_b1, redEval_33_b2, redEval_33_b3]; rfl
theorem cRed_orbit_33 (p : ℝ) : cRed (reps49 ⟨33, by decide⟩) p = redPoly_33.eval p :=
  cRed_eq_of_cert (reps49 ⟨33, by decide⟩) redPiv_33 redR_33 redNpiv_33 redCfg_33 rawRed_33 redPoly_33 rfl rfl rfl redEval_33 rfl p

private def blueBl_33 : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩]
private def bluePiv_33 : Fin 13 → Fin 15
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
  | ⟨11, _⟩ => ⟨12, by decide⟩
  | ⟨12, _⟩ => ⟨14, by decide⟩
private def blueR_33 : Fin 13 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, false, true, true⟩ ⟨true, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_33 : List (Fin 15 × List (Fin 13)) := [(⟨7, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]), (⟨13, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩])]
private def blueCfg_33 : BlueCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, nr1 := true, nr2 := false, nr3 := false, nr4 := false, nr5 := false, checks := [(⟨8, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]), (⟨14, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩])] }
private def rawBlue_33 : Poly16 := { c0 := 64 }
def bluePolyQ_33 : Poly16 := { c0 := 8192 }
private lemma blueEval_33_b0 : evalBlueBranch blueCfg_33 (false, false) = 64 := rfl
private lemma blueEval_33_b1 : evalBlueBranch blueCfg_33 (true, false) = 0 := rfl
private lemma blueEval_33_b2 : evalBlueBranch blueCfg_33 (false, true) = 0 := rfl
private lemma blueEval_33_b3 : evalBlueBranch blueCfg_33 (true, true) = 0 := rfl
private lemma blueEval_33 : evalBluePacked blueCfg_33 = rawBlue_33.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_33_b0, blueEval_33_b1, blueEval_33_b2, blueEval_33_b3]; rfl
theorem cBlue_orbit_33 (p : ℝ) : cBlue (reps49 ⟨33, by decide⟩) p = bluePolyQ_33.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨33, by decide⟩) blueBl_33 rfl bluePiv_33 blueR_33 blueNpiv_33 blueCfg_33 rawBlue_33 bluePolyQ_33 rfl rfl rfl blueEval_33 rfl p

-- Orbit 39: s_rep = [0, 1, 2, 15, 15], mult = 7560
private def redPiv_39 : Fin 11 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨5, by decide⟩
  | ⟨4, _⟩ => ⟨6, by decide⟩
  | ⟨5, _⟩ => ⟨9, by decide⟩
  | ⟨6, _⟩ => ⟨10, by decide⟩
  | ⟨7, _⟩ => ⟨11, by decide⟩
  | ⟨8, _⟩ => ⟨12, by decide⟩
  | ⟨9, _⟩ => ⟨13, by decide⟩
  | ⟨10, _⟩ => ⟨14, by decide⟩
private def redR_39 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
private def redNpiv_39 : List (Fin 15 × List (Fin 11)) := [(⟨3, by decide⟩, []), (⟨4, by decide⟩, []), (⟨7, by decide⟩, []), (⟨8, by decide⟩, [])]
private def redCfg_39 : RedCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .fifteen, k4 := .fifteen, k5 := .hard, k6 := .hard, k7 := .fifteen, k8 := .fifteen, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .zero, checks := [(⟨3, by decide⟩, []), (⟨4, by decide⟩, []), (⟨7, by decide⟩, []), (⟨8, by decide⟩, [])] }
private def rawRed_39 : Poly16 := { c0 := 128, c3 := 128, c4 := 80 }
def redPoly_39 : Poly16 := { c0 := 65536, c3 := 65536, c4 := 40960 }
private lemma redEval_39_b0 : evalRedBranch redCfg_39 (false, false) = 295165919577862307904 := rfl
private lemma redEval_39_b1 : evalRedBranch redCfg_39 (true, false) = 590304817557960392704 := rfl
private lemma redEval_39_b2 : evalRedBranch redCfg_39 (false, true) = 64 := rfl
private lemma redEval_39_b3 : evalRedBranch redCfg_39 (true, true) = 590304817557960392704 := rfl
private lemma redEval_39 : evalRedPacked redCfg_39 = rawRed_39.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_39_b0, redEval_39_b1, redEval_39_b2, redEval_39_b3]; rfl
theorem cRed_orbit_39 (p : ℝ) : cRed (reps49 ⟨39, by decide⟩) p = redPoly_39.eval p :=
  cRed_eq_of_cert (reps49 ⟨39, by decide⟩) redPiv_39 redR_39 redNpiv_39 redCfg_39 rawRed_39 redPoly_39 rfl rfl rfl redEval_39 rfl p

private def blueBl_39 : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨0, by decide⟩, ⟨14, by decide⟩]
private def bluePiv_39 : Fin 11 → Fin 11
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
private def blueR_39 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_39 : List (Fin 11 × List (Fin 11)) := []
private def blueCfg_39 : BlueCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .fifteen, k4 := .fifteen, k5 := .hard, k6 := .hard, k7 := .fifteen, k8 := .fifteen, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .zero, nr1 := true, nr2 := false, nr3 := false, nr4 := false, nr5 := true, checks := [] }
private def rawBlue_39 : Poly16 := { c0 := 16, c2 := 96, c4 := 16 }
def bluePolyQ_39 : Poly16 := { c0 := 8192, c2 := 49152, c4 := 8192 }
private lemma blueEval_39_b0 : evalBlueBranch blueCfg_39 (false, false) = 295147905316791779344 := rfl
private lemma blueEval_39_b1 : evalBlueBranch blueCfg_39 (true, false) = 0 := rfl
private lemma blueEval_39_b2 : evalBlueBranch blueCfg_39 (false, true) = 274877906944 := rfl
private lemma blueEval_39_b3 : evalBlueBranch blueCfg_39 (true, true) = 0 := rfl
private lemma blueEval_39 : evalBluePacked blueCfg_39 = rawBlue_39.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_39_b0, blueEval_39_b1, blueEval_39_b2, blueEval_39_b3]; rfl
theorem cBlue_orbit_39 (p : ℝ) : cBlue (reps49 ⟨39, by decide⟩) p = bluePolyQ_39.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨39, by decide⟩) blueBl_39 rfl bluePiv_39 blueR_39 blueNpiv_39 blueCfg_39 rawBlue_39 bluePolyQ_39 rfl rfl rfl blueEval_39 rfl p

-- Orbit 40: s_rep = [0, 1, 14, 15, 15], mult = 630
private def redPiv_40 : Fin 8 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨5, by decide⟩
  | ⟨4, _⟩ => ⟨10, by decide⟩
  | ⟨5, _⟩ => ⟨11, by decide⟩
  | ⟨6, _⟩ => ⟨12, by decide⟩
  | ⟨7, _⟩ => ⟨13, by decide⟩
private def redR_40 : Fin 8 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_40 : List (Fin 15 × List (Fin 8)) := [(⟨3, by decide⟩, []), (⟨4, by decide⟩, []), (⟨6, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]), (⟨7, by decide⟩, []), (⟨8, by decide⟩, []), (⟨9, by decide⟩, []), (⟨14, by decide⟩, [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩])]
private def redCfg_40 : RedCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .fifteen, k4 := .fifteen, k5 := .hard, k6 := .hard, k7 := .fifteen, k8 := .fifteen, k9 := .fifteen, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .zero, checks := [(⟨3, by decide⟩, []), (⟨4, by decide⟩, []), (⟨6, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]), (⟨7, by decide⟩, []), (⟨8, by decide⟩, []), (⟨9, by decide⟩, []), (⟨14, by decide⟩, [⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩])] }
private def rawRed_40 : Poly16 := { c1 := 8, c4 := 16 }
def redPoly_40 : Poly16 := { c1 := 32768, c4 := 65536 }
private lemma redEval_40_b0 : evalRedBranch redCfg_40 (false, false) = 0 := rfl
private lemma redEval_40_b1 : evalRedBranch redCfg_40 (true, false) = 147573952589676412928 := rfl
private lemma redEval_40_b2 : evalRedBranch redCfg_40 (false, true) = 524288 := rfl
private lemma redEval_40_b3 : evalRedBranch redCfg_40 (true, true) = 147573952589676412928 := rfl
private lemma redEval_40 : evalRedPacked redCfg_40 = rawRed_40.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_40_b0, redEval_40_b1, redEval_40_b2, redEval_40_b3]; rfl
theorem cRed_orbit_40 (p : ℝ) : cRed (reps49 ⟨40, by decide⟩) p = redPoly_40.eval p :=
  cRed_eq_of_cert (reps49 ⟨40, by decide⟩) redPiv_40 redR_40 redNpiv_40 redCfg_40 rawRed_40 redPoly_40 rfl rfl rfl redEval_40 rfl p

private def blueBl_40 : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨0, by decide⟩, ⟨14, by decide⟩]
private def bluePiv_40 : Fin 8 → Fin 10
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨6, by decide⟩
  | ⟨7, _⟩ => ⟨7, by decide⟩
private def blueR_40 : Fin 8 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_40 : List (Fin 10 × List (Fin 8)) := [(⟨8, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]), (⟨9, by decide⟩, [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩])]
private def blueCfg_40 : BlueCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .fifteen, k4 := .fifteen, k5 := .hard, k6 := .hard, k7 := .fifteen, k8 := .fifteen, k9 := .fifteen, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .zero, nr1 := true, nr2 := false, nr3 := false, nr4 := false, nr5 := true, checks := [(⟨0, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]), (⟨14, by decide⟩, [⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩])] }
private def rawBlue_40 : Poly16 := { c0 := 4, c1 := 4, c4 := 4, c5 := 4 }
def bluePolyQ_40 : Poly16 := { c0 := 16384, c1 := 16384, c4 := 16384, c5 := 16384 }
private lemma blueEval_40_b0 : evalBlueBranch blueCfg_40 (false, false) = 4835777065434811537293316 := rfl
private lemma blueEval_40_b1 : evalBlueBranch blueCfg_40 (true, false) = 0 := rfl
private lemma blueEval_40_b2 : evalBlueBranch blueCfg_40 (false, true) = 0 := rfl
private lemma blueEval_40_b3 : evalBlueBranch blueCfg_40 (true, true) = 0 := rfl
private lemma blueEval_40 : evalBluePacked blueCfg_40 = rawBlue_40.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_40_b0, blueEval_40_b1, blueEval_40_b2, blueEval_40_b3]; rfl
theorem cBlue_orbit_40 (p : ℝ) : cBlue (reps49 ⟨40, by decide⟩) p = bluePolyQ_40.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨40, by decide⟩) blueBl_40 rfl bluePiv_40 blueR_40 blueNpiv_40 blueCfg_40 rawBlue_40 bluePolyQ_40 rfl rfl rfl blueEval_40 rfl p

-- Orbit 45: s_rep = [1, 2, 3, 12, 13], mult = 15120
private def redPiv_45 : Fin 11 → Fin 15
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
  | ⟨10, _⟩ => ⟨14, by decide⟩
private def redR_45 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, false, true, false⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, true, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_45 : List (Fin 15 × List (Fin 11)) := [(⟨10, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩]), (⟨11, by decide⟩, []), (⟨12, by decide⟩, []), (⟨13, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩])]
private def redCfg_45 : RedCfg := { k0 := .hard, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .fifteen, k12 := .fifteen, k13 := .hard, k14 := .hard, checks := [(⟨10, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩]), (⟨11, by decide⟩, []), (⟨12, by decide⟩, []), (⟨13, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩])] }
private def rawRed_45 : Poly16 := { c0 := 32, c2 := 16 }
def redPoly_45 : Poly16 := { c0 := 16384, c2 := 8192 }
private lemma redEval_45_b0 : evalRedBranch redCfg_45 (false, false) = 17179869192 := rfl
private lemma redEval_45_b1 : evalRedBranch redCfg_45 (true, false) = 17179869192 := rfl
private lemma redEval_45_b2 : evalRedBranch redCfg_45 (false, true) = 17179869192 := rfl
private lemma redEval_45_b3 : evalRedBranch redCfg_45 (true, true) = 17179869192 := rfl
private lemma redEval_45 : evalRedPacked redCfg_45 = rawRed_45.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_45_b0, redEval_45_b1, redEval_45_b2, redEval_45_b3]; rfl
theorem cRed_orbit_45 (p : ℝ) : cRed (reps49 ⟨45, by decide⟩) p = redPoly_45.eval p :=
  cRed_eq_of_cert (reps49 ⟨45, by decide⟩) redPiv_45 redR_45 redNpiv_45 redCfg_45 rawRed_45 redPoly_45 rfl rfl rfl redEval_45 rfl p

private def blueBl_45 : List (Fin 15) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩]
private def bluePiv_45 : Fin 11 → Fin 13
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
  | ⟨10, _⟩ => ⟨12, by decide⟩
private def blueR_45 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, false, true, false⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, true, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_45 : List (Fin 13 × List (Fin 11)) := [(⟨10, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩]), (⟨11, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩])]
private def blueCfg_45 : BlueCfg := { k0 := .hard, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .fifteen, k12 := .fifteen, k13 := .hard, k14 := .hard, nr1 := false, nr2 := false, nr3 := false, nr4 := false, nr5 := false, checks := [(⟨10, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩]), (⟨13, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩])] }
private def rawBlue_45 : Poly16 := { c0 := 16, c2 := 16 }
def bluePolyQ_45 : Poly16 := { c0 := 8192, c2 := 8192 }
private lemma blueEval_45_b0 : evalBlueBranch blueCfg_45 (false, false) = 17179869188 := rfl
private lemma blueEval_45_b1 : evalBlueBranch blueCfg_45 (true, false) = 17179869188 := rfl
private lemma blueEval_45_b2 : evalBlueBranch blueCfg_45 (false, true) = 17179869188 := rfl
private lemma blueEval_45_b3 : evalBlueBranch blueCfg_45 (true, true) = 17179869188 := rfl
private lemma blueEval_45 : evalBluePacked blueCfg_45 = rawBlue_45.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_45_b0, blueEval_45_b1, blueEval_45_b2, blueEval_45_b3]; rfl
theorem cBlue_orbit_45 (p : ℝ) : cBlue (reps49 ⟨45, by decide⟩) p = bluePolyQ_45.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨45, by decide⟩) blueBl_45 rfl bluePiv_45 blueR_45 blueNpiv_45 blueCfg_45 rawBlue_45 bluePolyQ_45 rfl rfl rfl blueEval_45 rfl p

end Optim.RamseyMultiplicity6
