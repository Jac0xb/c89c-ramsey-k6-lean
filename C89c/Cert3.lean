import C89c.LinearF2
import C89c.OrbitsData

namespace Optim.RamseyMultiplicity6

-- Orbit 1: s_rep = [0, 0, 0, 0, 1], mult = 84
private def redPiv_1 : Fin 9 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨8, by decide⟩
  | ⟨6, _⟩ => ⟨11, by decide⟩
  | ⟨7, _⟩ => ⟨13, by decide⟩
  | ⟨8, _⟩ => ⟨14, by decide⟩
private def redR_1 : Fin 9 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨false, true, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_1 : List (Fin 15 × List (Fin 9)) := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨6, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩]), (⟨7, by decide⟩, [⟨0, by decide⟩, ⟨3, by decide⟩]), (⟨9, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩]), (⟨10, by decide⟩, [⟨1, by decide⟩, ⟨3, by decide⟩]), (⟨12, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩])]
private def redCfg_1 : RedCfg := { k0 := .zero, k1 := .zero, k2 := .zero, k3 := .zero, k4 := .hard, k5 := .zero, k6 := .zero, k7 := .zero, k8 := .hard, k9 := .zero, k10 := .zero, k11 := .hard, k12 := .zero, k13 := .hard, k14 := .hard, checks := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨6, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩]), (⟨7, by decide⟩, [⟨0, by decide⟩, ⟨3, by decide⟩]), (⟨9, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩]), (⟨10, by decide⟩, [⟨1, by decide⟩, ⟨3, by decide⟩]), (⟨12, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩])] }
private def rawRed_1 : Poly16 := {}
def redPoly_1 : Poly16 := {}
private lemma redEval_1_b0 : evalRedBranch redCfg_1 (false, false) = 0 := rfl
private lemma redEval_1_b1 : evalRedBranch redCfg_1 (true, false) = 0 := rfl
private lemma redEval_1_b2 : evalRedBranch redCfg_1 (false, true) = 0 := rfl
private lemma redEval_1_b3 : evalRedBranch redCfg_1 (true, true) = 0 := rfl
private lemma redEval_1 : evalRedPacked redCfg_1 = rawRed_1.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_1_b0, redEval_1_b1, redEval_1_b2, redEval_1_b3]; rfl
theorem cRed_orbit_1 (p : ℝ) : cRed (reps49 ⟨1, by decide⟩) p = redPoly_1.eval p :=
  cRed_eq_of_cert (reps49 ⟨1, by decide⟩) redPiv_1 redR_1 redNpiv_1 redCfg_1 rawRed_1 redPoly_1 rfl rfl rfl redEval_1 rfl p

private def blueBl_1 : List (Fin 15) := [⟨4, by decide⟩, ⟨8, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
private def bluePiv_1 : Fin 9 → Fin 9
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨6, by decide⟩
  | ⟨7, _⟩ => ⟨7, by decide⟩
  | ⟨8, _⟩ => ⟨8, by decide⟩
private def blueR_1 : Fin 9 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨false, true, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_1 : List (Fin 9 × List (Fin 9)) := []
private def blueCfg_1 : BlueCfg := { k0 := .zero, k1 := .zero, k2 := .zero, k3 := .zero, k4 := .hard, k5 := .zero, k6 := .zero, k7 := .zero, k8 := .hard, k9 := .zero, k10 := .zero, k11 := .hard, k12 := .zero, k13 := .hard, k14 := .hard, nr1 := true, nr2 := true, nr3 := true, nr4 := true, nr5 := false, checks := [] }
private def rawBlue_1 : Poly16 := { c0 := 184, c1 := 160, c2 := 480, c3 := 800, c4 := 280, c6 := 80 }
def bluePolyQ_1 : Poly16 := { c0 := 376832, c1 := 327680, c2 := 983040, c3 := 1638400, c4 := 573440, c6 := 163840 }
private lemma blueEval_1_b0 : evalBlueBranch blueCfg_1 (false, false) = 2535301201784664909109460467800 := rfl
private lemma blueEval_1_b1 : evalBlueBranch blueCfg_1 (true, false) = 1901475901818146679052000296992 := rfl
private lemma blueEval_1_b2 : evalBlueBranch blueCfg_1 (false, true) = 885502262951692730400 := rfl
private lemma blueEval_1_b3 : evalBlueBranch blueCfg_1 (true, true) = 1901475901818146679052000296992 := rfl
private lemma blueEval_1 : evalBluePacked blueCfg_1 = rawBlue_1.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_1_b0, blueEval_1_b1, blueEval_1_b2, blueEval_1_b3]; rfl
theorem cBlue_orbit_1 (p : ℝ) : cBlue (reps49 ⟨1, by decide⟩) p = bluePolyQ_1.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨1, by decide⟩) blueBl_1 rfl bluePiv_1 blueR_1 blueNpiv_1 blueCfg_1 rawBlue_1 bluePolyQ_1 rfl rfl rfl blueEval_1 rfl p

-- Orbit 5: s_rep = [0, 0, 0, 1, 14], mult = 210
private def redPiv_5 : Fin 8 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨7, by decide⟩
  | ⟨6, _⟩ => ⟨10, by decide⟩
  | ⟨7, _⟩ => ⟨12, by decide⟩
private def redR_5 : Fin 8 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_5 : List (Fin 15 × List (Fin 8)) := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨6, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]), (⟨9, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩]), (⟨11, by decide⟩, [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩]), (⟨13, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩]), (⟨14, by decide⟩, [])]
private def redCfg_5 : RedCfg := { k0 := .zero, k1 := .zero, k2 := .zero, k3 := .hard, k4 := .hard, k5 := .zero, k6 := .zero, k7 := .hard, k8 := .hard, k9 := .zero, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .fifteen, checks := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨6, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩]), (⟨9, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩]), (⟨11, by decide⟩, [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨10, by decide⟩]), (⟨13, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨12, by decide⟩]), (⟨14, by decide⟩, [])] }
private def rawRed_5 : Poly16 := {}
def redPoly_5 : Poly16 := {}
private lemma redEval_5_b0 : evalRedBranch redCfg_5 (false, false) = 0 := rfl
private lemma redEval_5_b1 : evalRedBranch redCfg_5 (true, false) = 0 := rfl
private lemma redEval_5_b2 : evalRedBranch redCfg_5 (false, true) = 0 := rfl
private lemma redEval_5_b3 : evalRedBranch redCfg_5 (true, true) = 0 := rfl
private lemma redEval_5 : evalRedPacked redCfg_5 = rawRed_5.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_5_b0, redEval_5_b1, redEval_5_b2, redEval_5_b3]; rfl
theorem cRed_orbit_5 (p : ℝ) : cRed (reps49 ⟨5, by decide⟩) p = redPoly_5.eval p :=
  cRed_eq_of_cert (reps49 ⟨5, by decide⟩) redPiv_5 redR_5 redNpiv_5 redCfg_5 rawRed_5 redPoly_5 rfl rfl rfl redEval_5 rfl p

private def blueBl_5 : List (Fin 15) := [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
private def bluePiv_5 : Fin 8 → Fin 11
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨6, by decide⟩
  | ⟨7, _⟩ => ⟨7, by decide⟩
private def blueR_5 : Fin 8 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_5 : List (Fin 11 × List (Fin 8)) := [(⟨8, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]), (⟨9, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]), (⟨10, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩])]
private def blueCfg_5 : BlueCfg := { k0 := .zero, k1 := .zero, k2 := .zero, k3 := .hard, k4 := .hard, k5 := .zero, k6 := .zero, k7 := .hard, k8 := .hard, k9 := .zero, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .fifteen, nr1 := true, nr2 := true, nr3 := true, nr4 := false, nr5 := false, checks := [(⟨0, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩]), (⟨1, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩]), (⟨2, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩])] }
private def rawBlue_5 : Poly16 := { c0 := 4, c1 := 60, c3 := 32, c4 := 24 }
def bluePolyQ_5 : Poly16 := { c0 := 16384, c1 := 245760, c3 := 131072, c4 := 98304 }
private lemma blueEval_5_b0 : evalBlueBranch blueCfg_5 (false, false) = 147578456189305618436 := rfl
private lemma blueEval_5_b1 : evalBlueBranch blueCfg_5 (true, false) = 147576204389491146752 := rfl
private lemma blueEval_5_b2 : evalBlueBranch blueCfg_5 (false, true) = 0 := rfl
private lemma blueEval_5_b3 : evalBlueBranch blueCfg_5 (true, true) = 147576204389491146752 := rfl
private lemma blueEval_5 : evalBluePacked blueCfg_5 = rawBlue_5.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_5_b0, blueEval_5_b1, blueEval_5_b2, blueEval_5_b3]; rfl
theorem cBlue_orbit_5 (p : ℝ) : cBlue (reps49 ⟨5, by decide⟩) p = bluePolyQ_5.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨5, by decide⟩) blueBl_5 rfl bluePiv_5 blueR_5 blueNpiv_5 blueCfg_5 rawBlue_5 bluePolyQ_5 rfl rfl rfl blueEval_5 rfl p

-- Orbit 6: s_rep = [0, 0, 0, 1, 15], mult = 420
private def redPiv_6 : Fin 8 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨7, by decide⟩
  | ⟨5, _⟩ => ⟨10, by decide⟩
  | ⟨6, _⟩ => ⟨12, by decide⟩
  | ⟨7, _⟩ => ⟨14, by decide⟩
private def redR_6 : Fin 8 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_6 : List (Fin 15 × List (Fin 8)) := [(⟨4, by decide⟩, []), (⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨6, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩]), (⟨8, by decide⟩, []), (⟨9, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩]), (⟨11, by decide⟩, []), (⟨13, by decide⟩, [])]
private def redCfg_6 : RedCfg := { k0 := .zero, k1 := .zero, k2 := .zero, k3 := .hard, k4 := .fifteen, k5 := .zero, k6 := .zero, k7 := .hard, k8 := .fifteen, k9 := .zero, k10 := .hard, k11 := .fifteen, k12 := .hard, k13 := .fifteen, k14 := .hard, checks := [(⟨4, by decide⟩, []), (⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨6, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩]), (⟨8, by decide⟩, []), (⟨9, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩]), (⟨11, by decide⟩, []), (⟨13, by decide⟩, [])] }
private def rawRed_6 : Poly16 := {}
def redPoly_6 : Poly16 := {}
private lemma redEval_6_b0 : evalRedBranch redCfg_6 (false, false) = 0 := rfl
private lemma redEval_6_b1 : evalRedBranch redCfg_6 (true, false) = 0 := rfl
private lemma redEval_6_b2 : evalRedBranch redCfg_6 (false, true) = 0 := rfl
private lemma redEval_6_b3 : evalRedBranch redCfg_6 (true, true) = 0 := rfl
private lemma redEval_6 : evalRedPacked redCfg_6 = rawRed_6.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_6_b0, redEval_6_b1, redEval_6_b2, redEval_6_b3]; rfl
theorem cRed_orbit_6 (p : ℝ) : cRed (reps49 ⟨6, by decide⟩) p = redPoly_6.eval p :=
  cRed_eq_of_cert (reps49 ⟨6, by decide⟩) redPiv_6 redR_6 redNpiv_6 redCfg_6 rawRed_6 redPoly_6 rfl rfl rfl redEval_6 rfl p

private def blueBl_6 : List (Fin 15) := [⟨3, by decide⟩, ⟨7, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
private def bluePiv_6 : Fin 8 → Fin 8
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨6, by decide⟩
  | ⟨7, _⟩ => ⟨7, by decide⟩
private def blueR_6 : Fin 8 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_6 : List (Fin 8 × List (Fin 8)) := []
private def blueCfg_6 : BlueCfg := { k0 := .zero, k1 := .zero, k2 := .zero, k3 := .hard, k4 := .fifteen, k5 := .zero, k6 := .zero, k7 := .hard, k8 := .fifteen, k9 := .zero, k10 := .hard, k11 := .fifteen, k12 := .hard, k13 := .fifteen, k14 := .hard, nr1 := true, nr2 := true, nr3 := true, nr4 := false, nr5 := false, checks := [] }
private def rawBlue_6 : Poly16 := { c0 := 4, c1 := 16, c2 := 24, c3 := 16, c4 := 4 }
def bluePolyQ_6 : Poly16 := { c0 := 16384, c1 := 65536, c2 := 98304, c3 := 65536, c4 := 16384 }
private lemma blueEval_6_b0 : evalBlueBranch blueCfg_6 (false, false) = 73789228129012154372 := rfl
private lemma blueEval_6_b1 : evalBlueBranch blueCfg_6 (true, false) = 0 := rfl
private lemma blueEval_6_b2 : evalBlueBranch blueCfg_6 (false, true) = 2251868533686272 := rfl
private lemma blueEval_6_b3 : evalBlueBranch blueCfg_6 (true, true) = 0 := rfl
private lemma blueEval_6 : evalBluePacked blueCfg_6 = rawBlue_6.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_6_b0, blueEval_6_b1, blueEval_6_b2, blueEval_6_b3]; rfl
theorem cBlue_orbit_6 (p : ℝ) : cBlue (reps49 ⟨6, by decide⟩) p = bluePolyQ_6.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨6, by decide⟩) blueBl_6 rfl bluePiv_6 blueR_6 blueNpiv_6 blueCfg_6 rawBlue_6 bluePolyQ_6 rfl rfl rfl blueEval_6 rfl p

-- Orbit 9: s_rep = [0, 0, 1, 1, 2], mult = 10080
private def redPiv_9 : Fin 12 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨8, by decide⟩
  | ⟨7, _⟩ => ⟨9, by decide⟩
  | ⟨8, _⟩ => ⟨11, by decide⟩
  | ⟨9, _⟩ => ⟨12, by decide⟩
  | ⟨10, _⟩ => ⟨13, by decide⟩
  | ⟨11, _⟩ => ⟨14, by decide⟩
private def redR_9 : Fin 12 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, false, true, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩
private def redNpiv_9 : List (Fin 15 × List (Fin 12)) := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨7, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩]), (⟨10, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨7, by decide⟩])]
private def redCfg_9 : RedCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .zero, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .zero, k13 := .hard, k14 := .hard, checks := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨7, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩]), (⟨10, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩])] }
private def rawRed_9 : Poly16 := { c2 := 96 }
def redPoly_9 : Poly16 := { c2 := 24576 }
private lemma redEval_9_b0 : evalRedBranch redCfg_9 (false, false) = 0 := rfl
private lemma redEval_9_b1 : evalRedBranch redCfg_9 (true, false) = 137438953472 := rfl
private lemma redEval_9_b2 : evalRedBranch redCfg_9 (false, true) = 137438953472 := rfl
private lemma redEval_9_b3 : evalRedBranch redCfg_9 (true, true) = 137438953472 := rfl
private lemma redEval_9 : evalRedPacked redCfg_9 = rawRed_9.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_9_b0, redEval_9_b1, redEval_9_b2, redEval_9_b3]; rfl
theorem cRed_orbit_9 (p : ℝ) : cRed (reps49 ⟨9, by decide⟩) p = redPoly_9.eval p :=
  cRed_eq_of_cert (reps49 ⟨9, by decide⟩) redPiv_9 redR_9 redNpiv_9 redCfg_9 rawRed_9 redPoly_9 rfl rfl rfl redEval_9 rfl p

private def blueBl_9 : List (Fin 15) := [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨12, by decide⟩]
private def bluePiv_9 : Fin 12 → Fin 14
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨8, by decide⟩
  | ⟨7, _⟩ => ⟨9, by decide⟩
  | ⟨8, _⟩ => ⟨10, by decide⟩
  | ⟨9, _⟩ => ⟨11, by decide⟩
  | ⟨10, _⟩ => ⟨12, by decide⟩
  | ⟨11, _⟩ => ⟨13, by decide⟩
private def blueR_9 : Fin 12 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, false, true, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_9 : List (Fin 14 × List (Fin 12)) := [(⟨4, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩]), (⟨7, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩])]
private def blueCfg_9 : BlueCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .zero, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .zero, k13 := .hard, k14 := .hard, nr1 := true, nr2 := true, nr3 := false, nr4 := true, nr5 := false, checks := [(⟨7, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩]), (⟨10, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩])] }
private def rawBlue_9 : Poly16 := { c0 := 352, c1 := 320, c2 := 192, c3 := 96 }
def bluePolyQ_9 : Poly16 := { c0 := 90112, c1 := 81920, c2 := 49152, c3 := 24576 }
private lemma blueEval_9_b0 : evalBlueBranch blueCfg_9 (false, false) = 9007474136842400 := rfl
private lemma blueEval_9_b1 : evalBlueBranch blueCfg_9 (true, false) = 9007474138939456 := rfl
private lemma blueEval_9_b2 : evalBlueBranch blueCfg_9 (false, true) = 4194368 := rfl
private lemma blueEval_9_b3 : evalBlueBranch blueCfg_9 (true, true) = 9007474138939456 := rfl
private lemma blueEval_9 : evalBluePacked blueCfg_9 = rawBlue_9.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_9_b0, blueEval_9_b1, blueEval_9_b2, blueEval_9_b3]; rfl
theorem cBlue_orbit_9 (p : ℝ) : cBlue (reps49 ⟨9, by decide⟩) p = bluePolyQ_9.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨9, by decide⟩) blueBl_9 rfl bluePiv_9 blueR_9 blueNpiv_9 blueCfg_9 rawBlue_9 bluePolyQ_9 rfl rfl rfl blueEval_9 rfl p

-- Orbit 11: s_rep = [0, 0, 1, 1, 15], mult = 840
private def redPiv_11 : Fin 8 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨6, by decide⟩
  | ⟨5, _⟩ => ⟨9, by decide⟩
  | ⟨6, _⟩ => ⟨12, by decide⟩
  | ⟨7, _⟩ => ⟨13, by decide⟩
private def redR_11 : Fin 8 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨false, true, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_11 : List (Fin 15 × List (Fin 8)) := [(⟨4, by decide⟩, []), (⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨7, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]), (⟨8, by decide⟩, []), (⟨10, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩]), (⟨11, by decide⟩, []), (⟨14, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩])]
private def redCfg_11 : RedCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .hard, k4 := .fifteen, k5 := .zero, k6 := .hard, k7 := .hard, k8 := .fifteen, k9 := .hard, k10 := .hard, k11 := .fifteen, k12 := .zero, k13 := .hard, k14 := .hard, checks := [(⟨4, by decide⟩, []), (⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨7, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩]), (⟨8, by decide⟩, []), (⟨10, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩]), (⟨11, by decide⟩, []), (⟨14, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩])] }
private def rawRed_11 : Poly16 := {}
def redPoly_11 : Poly16 := {}
private lemma redEval_11_b0 : evalRedBranch redCfg_11 (false, false) = 0 := rfl
private lemma redEval_11_b1 : evalRedBranch redCfg_11 (true, false) = 0 := rfl
private lemma redEval_11_b2 : evalRedBranch redCfg_11 (false, true) = 0 := rfl
private lemma redEval_11_b3 : evalRedBranch redCfg_11 (true, true) = 0 := rfl
private lemma redEval_11 : evalRedPacked redCfg_11 = rawRed_11.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_11_b0, redEval_11_b1, redEval_11_b2, redEval_11_b3]; rfl
theorem cRed_orbit_11 (p : ℝ) : cRed (reps49 ⟨11, by decide⟩) p = redPoly_11.eval p :=
  cRed_eq_of_cert (reps49 ⟨11, by decide⟩) redPiv_11 redR_11 redNpiv_11 redCfg_11 rawRed_11 redPoly_11 rfl rfl rfl redEval_11 rfl p

private def blueBl_11 : List (Fin 15) := [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨12, by decide⟩]
private def bluePiv_11 : Fin 8 → Fin 11
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨6, by decide⟩
  | ⟨5, _⟩ => ⟨7, by decide⟩
  | ⟨6, _⟩ => ⟨8, by decide⟩
  | ⟨7, _⟩ => ⟨9, by decide⟩
private def blueR_11 : Fin 8 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_11 : List (Fin 11 × List (Fin 8)) := [(⟨3, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]), (⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩]), (⟨10, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩])]
private def blueCfg_11 : BlueCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .hard, k4 := .fifteen, k5 := .zero, k6 := .hard, k7 := .hard, k8 := .fifteen, k9 := .hard, k10 := .hard, k11 := .fifteen, k12 := .zero, k13 := .hard, k14 := .hard, nr1 := true, nr2 := true, nr3 := false, nr4 := true, nr5 := false, checks := [(⟨7, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩]), (⟨10, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩]), (⟨12, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩])] }
private def rawBlue_11 : Poly16 := { c0 := 4, c1 := 20, c2 := 12, c3 := 12 }
def bluePolyQ_11 : Poly16 := { c0 := 16384, c1 := 81920, c2 := 49152, c3 := 49152 }
private lemma blueEval_11_b0 : evalBlueBranch blueCfg_11 (false, false) = 3377716901183492 := rfl
private lemma blueEval_11_b1 : evalBlueBranch blueCfg_11 (true, false) = 0 := rfl
private lemma blueEval_11_b2 : evalBlueBranch blueCfg_11 (false, true) = 34360262656 := rfl
private lemma blueEval_11_b3 : evalBlueBranch blueCfg_11 (true, true) = 0 := rfl
private lemma blueEval_11 : evalBluePacked blueCfg_11 = rawBlue_11.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_11_b0, blueEval_11_b1, blueEval_11_b2, blueEval_11_b3]; rfl
theorem cBlue_orbit_11 (p : ℝ) : cBlue (reps49 ⟨11, by decide⟩) p = bluePolyQ_11.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨11, by decide⟩) blueBl_11 rfl bluePiv_11 blueR_11 blueNpiv_11 blueCfg_11 rawBlue_11 bluePolyQ_11 rfl rfl rfl blueEval_11 rfl p

-- Orbit 12: s_rep = [0, 0, 1, 2, 3], mult = 3360
private def redPiv_12 : Fin 12 → Fin 15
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
  | ⟨11, _⟩ => ⟨14, by decide⟩
private def redR_12 : Fin 12 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, false, true, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, true, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_12 : List (Fin 15 × List (Fin 12)) := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]), (⟨11, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩])]
private def redCfg_12 : RedCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .zero, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, checks := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]), (⟨11, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩])] }
private def rawRed_12 : Poly16 := { c2 := 96 }
def redPoly_12 : Poly16 := { c2 := 24576 }
private lemma redEval_12_b0 : evalRedBranch redCfg_12 (false, false) = 0 := rfl
private lemma redEval_12_b1 : evalRedBranch redCfg_12 (true, false) = 137438953472 := rfl
private lemma redEval_12_b2 : evalRedBranch redCfg_12 (false, true) = 137438953472 := rfl
private lemma redEval_12_b3 : evalRedBranch redCfg_12 (true, true) = 137438953472 := rfl
private lemma redEval_12 : evalRedPacked redCfg_12 = rawRed_12.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_12_b0, redEval_12_b1, redEval_12_b2, redEval_12_b3]; rfl
theorem cRed_orbit_12 (p : ℝ) : cRed (reps49 ⟨12, by decide⟩) p = redPoly_12.eval p :=
  cRed_eq_of_cert (reps49 ⟨12, by decide⟩) redPiv_12 redR_12 redNpiv_12 redCfg_12 rawRed_12 redPoly_12 rfl rfl rfl redEval_12 rfl p

private def blueBl_12 : List (Fin 15) := [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]
private def bluePiv_12 : Fin 12 → Fin 14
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
private def blueR_12 : Fin 12 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, true, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_12 : List (Fin 14 × List (Fin 12)) := [(⟨12, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]), (⟨13, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩])]
private def blueCfg_12 : BlueCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .zero, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, nr1 := true, nr2 := true, nr3 := false, nr4 := false, nr5 := false, checks := [(⟨0, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩]), (⟨1, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩])] }
private def rawBlue_12 : Poly16 := { c0 := 352, c1 := 192, c2 := 192 }
def bluePolyQ_12 : Poly16 := { c0 := 90112, c1 := 49152, c2 := 49152 }
private lemma blueEval_12_b0 : evalBlueBranch blueCfg_12 (false, false) = 274877907104 := rfl
private lemma blueEval_12_b1 : evalBlueBranch blueCfg_12 (true, false) = 274882101312 := rfl
private lemma blueEval_12_b2 : evalBlueBranch blueCfg_12 (false, true) = 4194368 := rfl
private lemma blueEval_12_b3 : evalBlueBranch blueCfg_12 (true, true) = 274882101312 := rfl
private lemma blueEval_12 : evalBluePacked blueCfg_12 = rawBlue_12.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_12_b0, blueEval_12_b1, blueEval_12_b2, blueEval_12_b3]; rfl
theorem cBlue_orbit_12 (p : ℝ) : cBlue (reps49 ⟨12, by decide⟩) p = bluePolyQ_12.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨12, by decide⟩) blueBl_12 rfl bluePiv_12 blueR_12 blueNpiv_12 blueCfg_12 rawBlue_12 bluePolyQ_12 rfl rfl rfl blueEval_12 rfl p

-- Orbit 23: s_rep = [0, 1, 1, 2, 12], mult = 7560
private def redPiv_23 : Fin 11 → Fin 15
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
private def redR_23 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, false, true, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_23 : List (Fin 15 × List (Fin 11)) := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]), (⟨13, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩]), (⟨14, by decide⟩, [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩])]
private def redCfg_23 : RedCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .zero, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, checks := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩]), (⟨13, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩]), (⟨14, by decide⟩, [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩])] }
private def rawRed_23 : Poly16 := { c0 := 16 }
def redPoly_23 : Poly16 := { c0 := 8192 }
private lemma redEval_23_b0 : evalRedBranch redCfg_23 (false, false) = 16 := rfl
private lemma redEval_23_b1 : evalRedBranch redCfg_23 (true, false) = 0 := rfl
private lemma redEval_23_b2 : evalRedBranch redCfg_23 (false, true) = 0 := rfl
private lemma redEval_23_b3 : evalRedBranch redCfg_23 (true, true) = 0 := rfl
private lemma redEval_23 : evalRedPacked redCfg_23 = rawRed_23.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_23_b0, redEval_23_b1, redEval_23_b2, redEval_23_b3]; rfl
theorem cRed_orbit_23 (p : ℝ) : cRed (reps49 ⟨23, by decide⟩) p = redPoly_23.eval p :=
  cRed_eq_of_cert (reps49 ⟨23, by decide⟩) redPiv_23 redR_23 redNpiv_23 redCfg_23 rawRed_23 redPoly_23 rfl rfl rfl redEval_23 rfl p

private def blueBl_23 : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩, ⟨9, by decide⟩]
private def bluePiv_23 : Fin 11 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨8, by decide⟩
  | ⟨7, _⟩ => ⟨9, by decide⟩
  | ⟨8, _⟩ => ⟨10, by decide⟩
  | ⟨9, _⟩ => ⟨13, by decide⟩
  | ⟨10, _⟩ => ⟨14, by decide⟩
private def blueR_23 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, false, true, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_23 : List (Fin 15 × List (Fin 11)) := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩]), (⟨7, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]), (⟨11, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩]), (⟨12, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩])]
private def blueCfg_23 : BlueCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .zero, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, nr1 := true, nr2 := false, nr3 := true, nr4 := false, nr5 := false, checks := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩]), (⟨13, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩]), (⟨14, by decide⟩, [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩])] }
private def rawBlue_23 : Poly16 := { c0 := 16 }
def bluePolyQ_23 : Poly16 := { c0 := 8192 }
private lemma blueEval_23_b0 : evalBlueBranch blueCfg_23 (false, false) = 16 := rfl
private lemma blueEval_23_b1 : evalBlueBranch blueCfg_23 (true, false) = 0 := rfl
private lemma blueEval_23_b2 : evalBlueBranch blueCfg_23 (false, true) = 0 := rfl
private lemma blueEval_23_b3 : evalBlueBranch blueCfg_23 (true, true) = 0 := rfl
private lemma blueEval_23 : evalBluePacked blueCfg_23 = rawBlue_23.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_23_b0, blueEval_23_b1, blueEval_23_b2, blueEval_23_b3]; rfl
theorem cBlue_orbit_23 (p : ℝ) : cBlue (reps49 ⟨23, by decide⟩) p = bluePolyQ_23.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨23, by decide⟩) blueBl_23 rfl bluePiv_23 blueR_23 blueNpiv_23 blueCfg_23 rawBlue_23 bluePolyQ_23 rfl rfl rfl blueEval_23 rfl p

-- Orbit 27: s_rep = [0, 1, 1, 14, 15], mult = 1260
private def redPiv_27 : Fin 8 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨9, by decide⟩
  | ⟨6, _⟩ => ⟨11, by decide⟩
  | ⟨7, _⟩ => ⟨14, by decide⟩
private def redR_27 : Fin 8 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨false, true, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_27 : List (Fin 15 × List (Fin 8)) := [(⟨4, by decide⟩, []), (⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩]), (⟨7, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]), (⟨8, by decide⟩, []), (⟨10, by decide⟩, []), (⟨12, by decide⟩, []), (⟨13, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩])]
private def redCfg_27 : RedCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .fifteen, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .fifteen, k9 := .zero, k10 := .fifteen, k11 := .hard, k12 := .fifteen, k13 := .hard, k14 := .hard, checks := [(⟨4, by decide⟩, []), (⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]), (⟨7, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, []), (⟨10, by decide⟩, []), (⟨12, by decide⟩, []), (⟨13, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩])] }
private def rawRed_27 : Poly16 := {}
def redPoly_27 : Poly16 := {}
private lemma redEval_27_b0 : evalRedBranch redCfg_27 (false, false) = 0 := rfl
private lemma redEval_27_b1 : evalRedBranch redCfg_27 (true, false) = 0 := rfl
private lemma redEval_27_b2 : evalRedBranch redCfg_27 (false, true) = 0 := rfl
private lemma redEval_27_b3 : evalRedBranch redCfg_27 (true, true) = 0 := rfl
private lemma redEval_27 : evalRedPacked redCfg_27 = rawRed_27.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_27_b0, redEval_27_b1, redEval_27_b2, redEval_27_b3]; rfl
theorem cRed_orbit_27 (p : ℝ) : cRed (reps49 ⟨27, by decide⟩) p = redPoly_27.eval p :=
  cRed_eq_of_cert (reps49 ⟨27, by decide⟩) redPiv_27 redR_27 redNpiv_27 redCfg_27 rawRed_27 redPoly_27 rfl rfl rfl redEval_27 rfl p

private def blueBl_27 : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩, ⟨9, by decide⟩]
private def bluePiv_27 : Fin 8 → Fin 11
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨7, by decide⟩
  | ⟨7, _⟩ => ⟨8, by decide⟩
private def blueR_27 : Fin 8 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_27 : List (Fin 11 × List (Fin 8)) := [(⟨4, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩]), (⟨9, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]), (⟨10, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩])]
private def blueCfg_27 : BlueCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .fifteen, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .fifteen, k9 := .zero, k10 := .fifteen, k11 := .hard, k12 := .fifteen, k13 := .hard, k14 := .hard, nr1 := true, nr2 := false, nr3 := true, nr4 := false, nr5 := false, checks := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]), (⟨0, by decide⟩, [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩]), (⟨9, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩])] }
private def rawBlue_27 : Poly16 := { c0 := 4, c2 := 8, c4 := 4 }
def bluePolyQ_27 : Poly16 := { c0 := 16384, c2 := 32768, c4 := 16384 }
private lemma blueEval_27_b0 : evalBlueBranch blueCfg_27 (false, false) = 73786976329197944836 := rfl
private lemma blueEval_27_b1 : evalBlueBranch blueCfg_27 (true, false) = 0 := rfl
private lemma blueEval_27_b2 : evalBlueBranch blueCfg_27 (false, true) = 0 := rfl
private lemma blueEval_27_b3 : evalBlueBranch blueCfg_27 (true, true) = 0 := rfl
private lemma blueEval_27 : evalBluePacked blueCfg_27 = rawBlue_27.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_27_b0, blueEval_27_b1, blueEval_27_b2, blueEval_27_b3]; rfl
theorem cBlue_orbit_27 (p : ℝ) : cBlue (reps49 ⟨27, by decide⟩) p = bluePolyQ_27.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨27, by decide⟩) blueBl_27 rfl bluePiv_27 blueR_27 blueNpiv_27 blueCfg_27 rawBlue_27 bluePolyQ_27 rfl rfl rfl blueEval_27 rfl p

-- Orbit 36: s_rep = [0, 1, 2, 12, 15], mult = 10080
private def redPiv_36 : Fin 11 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨9, by decide⟩
  | ⟨7, _⟩ => ⟨10, by decide⟩
  | ⟨8, _⟩ => ⟨11, by decide⟩
  | ⟨9, _⟩ => ⟨13, by decide⟩
  | ⟨10, _⟩ => ⟨14, by decide⟩
private def redR_36 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
private def redNpiv_36 : List (Fin 15 × List (Fin 11)) := [(⟨4, by decide⟩, []), (⟨7, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, []), (⟨12, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩])]
private def redCfg_36 : RedCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .fifteen, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .fifteen, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, checks := [(⟨4, by decide⟩, []), (⟨7, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]), (⟨8, by decide⟩, []), (⟨12, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩])] }
private def rawRed_36 : Poly16 := { c0 := 32, c2 := 16 }
def redPoly_36 : Poly16 := { c0 := 16384, c2 := 8192 }
private lemma redEval_36_b0 : evalRedBranch redCfg_36 (false, false) = 68719476768 := rfl
private lemma redEval_36_b1 : evalRedBranch redCfg_36 (true, false) = 0 := rfl
private lemma redEval_36_b2 : evalRedBranch redCfg_36 (false, true) = 0 := rfl
private lemma redEval_36_b3 : evalRedBranch redCfg_36 (true, true) = 0 := rfl
private lemma redEval_36 : evalRedPacked redCfg_36 = rawRed_36.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_36_b0, redEval_36_b1, redEval_36_b2, redEval_36_b3]; rfl
theorem cRed_orbit_36 (p : ℝ) : cRed (reps49 ⟨36, by decide⟩) p = redPoly_36.eval p :=
  cRed_eq_of_cert (reps49 ⟨36, by decide⟩) redPiv_36 redR_36 redNpiv_36 redCfg_36 rawRed_36 redPoly_36 rfl rfl rfl redEval_36 rfl p

private def blueBl_36 : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩]
private def bluePiv_36 : Fin 11 → Fin 13
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨7, by decide⟩
  | ⟨7, _⟩ => ⟨8, by decide⟩
  | ⟨8, _⟩ => ⟨10, by decide⟩
  | ⟨9, _⟩ => ⟨11, by decide⟩
  | ⟨10, _⟩ => ⟨12, by decide⟩
private def blueR_36 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_36 : List (Fin 13 × List (Fin 11)) := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]), (⟨9, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩])]
private def blueCfg_36 : BlueCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .fifteen, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .fifteen, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, nr1 := true, nr2 := false, nr3 := false, nr4 := false, nr5 := false, checks := [(⟨7, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]), (⟨12, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩])] }
private def rawBlue_36 : Poly16 := { c0 := 16, c2 := 16 }
def bluePolyQ_36 : Poly16 := { c0 := 8192, c2 := 8192 }
private lemma blueEval_36_b0 : evalBlueBranch blueCfg_36 (false, false) = 68719476752 := rfl
private lemma blueEval_36_b1 : evalBlueBranch blueCfg_36 (true, false) = 0 := rfl
private lemma blueEval_36_b2 : evalBlueBranch blueCfg_36 (false, true) = 0 := rfl
private lemma blueEval_36_b3 : evalBlueBranch blueCfg_36 (true, true) = 0 := rfl
private lemma blueEval_36 : evalBluePacked blueCfg_36 = rawBlue_36.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_36_b0, blueEval_36_b1, blueEval_36_b2, blueEval_36_b3]; rfl
theorem cBlue_orbit_36 (p : ℝ) : cBlue (reps49 ⟨36, by decide⟩) p = bluePolyQ_36.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨36, by decide⟩) blueBl_36 rfl bluePiv_36 blueR_36 blueNpiv_36 blueCfg_36 rawBlue_36 bluePolyQ_36 rfl rfl rfl blueEval_36 rfl p

-- Orbit 42: s_rep = [1, 2, 3, 4, 8], mult = 60480
private def redPiv_42 : Fin 13 → Fin 15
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
private def redR_42 : Fin 13 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, true, true, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, true, false, true⟩ ⟨false, false, true, true⟩ ⟨true, false, false, true⟩ ⟨true, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, true, true, false⟩ ⟨false, false, true, true⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, true, false, true⟩ ⟨false, false, true, true⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_42 : List (Fin 15 × List (Fin 13)) := [(⟨13, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩]), (⟨14, by decide⟩, [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩])]
private def redCfg_42 : RedCfg := { k0 := .hard, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, checks := [(⟨13, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩]), (⟨14, by decide⟩, [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩])] }
private def rawRed_42 : Poly16 := { c0 := 64 }
def redPoly_42 : Poly16 := { c0 := 8192 }
private lemma redEval_42_b0 : evalRedBranch redCfg_42 (false, false) = 16 := rfl
private lemma redEval_42_b1 : evalRedBranch redCfg_42 (true, false) = 16 := rfl
private lemma redEval_42_b2 : evalRedBranch redCfg_42 (false, true) = 16 := rfl
private lemma redEval_42_b3 : evalRedBranch redCfg_42 (true, true) = 16 := rfl
private lemma redEval_42 : evalRedPacked redCfg_42 = rawRed_42.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_42_b0, redEval_42_b1, redEval_42_b2, redEval_42_b3]; rfl
theorem cRed_orbit_42 (p : ℝ) : cRed (reps49 ⟨42, by decide⟩) p = redPoly_42.eval p :=
  cRed_eq_of_cert (reps49 ⟨42, by decide⟩) redPiv_42 redR_42 redNpiv_42 redCfg_42 rawRed_42 redPoly_42 rfl rfl rfl redEval_42 rfl p

private def blueBl_42 : List (Fin 15) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩]
private def bluePiv_42 : Fin 13 → Fin 15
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
private def blueR_42 : Fin 13 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, true, true, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, true, false, true⟩ ⟨false, false, true, true⟩ ⟨true, false, false, true⟩ ⟨true, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, true, true, false⟩ ⟨false, false, true, true⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, true, false, true⟩ ⟨false, false, true, true⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_42 : List (Fin 15 × List (Fin 13)) := [(⟨13, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩]), (⟨14, by decide⟩, [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩])]
private def blueCfg_42 : BlueCfg := { k0 := .hard, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, nr1 := false, nr2 := false, nr3 := false, nr4 := false, nr5 := false, checks := [(⟨13, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩]), (⟨14, by decide⟩, [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩])] }
private def rawBlue_42 : Poly16 := { c0 := 64 }
def bluePolyQ_42 : Poly16 := { c0 := 8192 }
private lemma blueEval_42_b0 : evalBlueBranch blueCfg_42 (false, false) = 16 := rfl
private lemma blueEval_42_b1 : evalBlueBranch blueCfg_42 (true, false) = 16 := rfl
private lemma blueEval_42_b2 : evalBlueBranch blueCfg_42 (false, true) = 16 := rfl
private lemma blueEval_42_b3 : evalBlueBranch blueCfg_42 (true, true) = 16 := rfl
private lemma blueEval_42 : evalBluePacked blueCfg_42 = rawBlue_42.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_42_b0, blueEval_42_b1, blueEval_42_b2, blueEval_42_b3]; rfl
theorem cBlue_orbit_42 (p : ℝ) : cBlue (reps49 ⟨42, by decide⟩) p = bluePolyQ_42.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨42, by decide⟩) blueBl_42 rfl bluePiv_42 blueR_42 blueNpiv_42 blueCfg_42 rawBlue_42 bluePolyQ_42 rfl rfl rfl blueEval_42 rfl p

-- Orbit 43: s_rep = [1, 2, 3, 4, 11], mult = 20160
private def redPiv_43 : Fin 13 → Fin 15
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
private def redR_43 : Fin 13 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, true⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, false, false, true⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, true, false, true⟩ ⟨true, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, false, false, true⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, true, false, true⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_43 : List (Fin 15 × List (Fin 13)) := [(⟨13, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩]), (⟨14, by decide⟩, [])]
private def redCfg_43 : RedCfg := { k0 := .hard, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .fifteen, checks := [(⟨13, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩]), (⟨14, by decide⟩, [])] }
private def rawRed_43 : Poly16 := { c0 := 384, c1 := 192 }
def redPoly_43 : Poly16 := { c0 := 49152, c1 := 24576 }
private lemma redEval_43_b0 : evalRedBranch redCfg_43 (false, false) = 3145824 := rfl
private lemma redEval_43_b1 : evalRedBranch redCfg_43 (true, false) = 3145824 := rfl
private lemma redEval_43_b2 : evalRedBranch redCfg_43 (false, true) = 3145824 := rfl
private lemma redEval_43_b3 : evalRedBranch redCfg_43 (true, true) = 3145824 := rfl
private lemma redEval_43 : evalRedPacked redCfg_43 = rawRed_43.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_43_b0, redEval_43_b1, redEval_43_b2, redEval_43_b3]; rfl
theorem cRed_orbit_43 (p : ℝ) : cRed (reps49 ⟨43, by decide⟩) p = redPoly_43.eval p :=
  cRed_eq_of_cert (reps49 ⟨43, by decide⟩) redPiv_43 redR_43 redNpiv_43 redCfg_43 rawRed_43 redPoly_43 rfl rfl rfl redEval_43 rfl p

private def blueBl_43 : List (Fin 15) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩]
private def bluePiv_43 : Fin 13 → Fin 14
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
private def blueR_43 : Fin 13 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, true⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, false, false, true⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, true, false, true⟩ ⟨true, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, false, false, true⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, true, false, true⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_43 : List (Fin 14 × List (Fin 13)) := [(⟨13, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩])]
private def blueCfg_43 : BlueCfg := { k0 := .hard, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .fifteen, nr1 := false, nr2 := false, nr3 := false, nr4 := false, nr5 := false, checks := [(⟨13, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩])] }
private def rawBlue_43 : Poly16 := { c0 := 64, c1 := 192 }
def bluePolyQ_43 : Poly16 := { c0 := 8192, c1 := 24576 }
private lemma blueEval_43_b0 : evalBlueBranch blueCfg_43 (false, false) = 3145744 := rfl
private lemma blueEval_43_b1 : evalBlueBranch blueCfg_43 (true, false) = 3145744 := rfl
private lemma blueEval_43_b2 : evalBlueBranch blueCfg_43 (false, true) = 3145744 := rfl
private lemma blueEval_43_b3 : evalBlueBranch blueCfg_43 (true, true) = 3145744 := rfl
private lemma blueEval_43 : evalBluePacked blueCfg_43 = rawBlue_43.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_43_b0, blueEval_43_b1, blueEval_43_b2, blueEval_43_b3]; rfl
theorem cBlue_orbit_43 (p : ℝ) : cBlue (reps49 ⟨43, by decide⟩) p = bluePolyQ_43.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨43, by decide⟩) blueBl_43 rfl bluePiv_43 blueR_43 blueNpiv_43 blueCfg_43 rawBlue_43 bluePolyQ_43 rfl rfl rfl blueEval_43 rfl p

-- Orbit 47: s_rep = [1, 2, 4, 11, 13], mult = 60480
private def redPiv_47 : Fin 13 → Fin 15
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
  | ⟨11, _⟩ => ⟨13, by decide⟩
  | ⟨12, _⟩ => ⟨14, by decide⟩
private def redR_47 : Fin 13 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, true⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, true, false, true⟩ ⟨true, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, false, true, true⟩ ⟨false, true, true, true⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨true, true, false, true⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, true, true, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨true, true, false, true⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_47 : List (Fin 15 × List (Fin 13)) := [(⟨11, by decide⟩, []), (⟨12, by decide⟩, [])]
private def redCfg_47 : RedCfg := { k0 := .hard, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .fifteen, k12 := .fifteen, k13 := .hard, k14 := .hard, checks := [(⟨11, by decide⟩, []), (⟨12, by decide⟩, [])] }
private def rawRed_47 : Poly16 := { c0 := 256, c1 := 256, c2 := 64 }
def redPoly_47 : Poly16 := { c0 := 32768, c1 := 32768, c2 := 8192 }
private lemma redEval_47_b0 : evalRedBranch redCfg_47 (false, false) = 68723671104 := rfl
private lemma redEval_47_b1 : evalRedBranch redCfg_47 (true, false) = 68723671104 := rfl
private lemma redEval_47_b2 : evalRedBranch redCfg_47 (false, true) = 68723671104 := rfl
private lemma redEval_47_b3 : evalRedBranch redCfg_47 (true, true) = 68723671104 := rfl
private lemma redEval_47 : evalRedPacked redCfg_47 = rawRed_47.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_47_b0, redEval_47_b1, redEval_47_b2, redEval_47_b3]; rfl
theorem cRed_orbit_47 (p : ℝ) : cRed (reps49 ⟨47, by decide⟩) p = redPoly_47.eval p :=
  cRed_eq_of_cert (reps49 ⟨47, by decide⟩) redPiv_47 redR_47 redNpiv_47 redCfg_47 rawRed_47 redPoly_47 rfl rfl rfl redEval_47 rfl p

private def blueBl_47 : List (Fin 15) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩]
private def bluePiv_47 : Fin 13 → Fin 13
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
private def blueR_47 : Fin 13 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, true⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, true, false, true⟩ ⟨true, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, false, true, true⟩ ⟨false, true, true, true⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨true, true, false, true⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, true, true, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨true, true, false, true⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_47 : List (Fin 13 × List (Fin 13)) := []
private def blueCfg_47 : BlueCfg := { k0 := .hard, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .fifteen, k12 := .fifteen, k13 := .hard, k14 := .hard, nr1 := false, nr2 := false, nr3 := false, nr4 := false, nr5 := false, checks := [] }
private def rawBlue_47 : Poly16 := { c0 := 64, c1 := 128, c2 := 64 }
def bluePolyQ_47 : Poly16 := { c0 := 8192, c1 := 16384, c2 := 8192 }
private lemma blueEval_47_b0 : evalBlueBranch blueCfg_47 (false, false) = 68721573904 := rfl
private lemma blueEval_47_b1 : evalBlueBranch blueCfg_47 (true, false) = 68721573904 := rfl
private lemma blueEval_47_b2 : evalBlueBranch blueCfg_47 (false, true) = 68721573904 := rfl
private lemma blueEval_47_b3 : evalBlueBranch blueCfg_47 (true, true) = 68721573904 := rfl
private lemma blueEval_47 : evalBluePacked blueCfg_47 = rawBlue_47.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_47_b0, blueEval_47_b1, blueEval_47_b2, blueEval_47_b3]; rfl
theorem cBlue_orbit_47 (p : ℝ) : cBlue (reps49 ⟨47, by decide⟩) p = bluePolyQ_47.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨47, by decide⟩) blueBl_47 rfl bluePiv_47 blueR_47 blueNpiv_47 blueCfg_47 rawBlue_47 bluePolyQ_47 rfl rfl rfl blueEval_47 rfl p

end Optim.RamseyMultiplicity6
