import C89c.LinearF2
import C89c.OrbitsData

namespace Optim.RamseyMultiplicity6

-- Orbit 0: s_rep = [0, 0, 0, 0, 0], mult = 1
private def redPiv_0 : Fin 5 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
private def redR_0 : Fin 5 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩
private def redNpiv_0 : List (Fin 15 × List (Fin 5)) := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨6, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩]), (⟨7, by decide⟩, [⟨0, by decide⟩, ⟨3, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨4, by decide⟩]), (⟨9, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩]), (⟨10, by decide⟩, [⟨1, by decide⟩, ⟨3, by decide⟩]), (⟨11, by decide⟩, [⟨1, by decide⟩, ⟨4, by decide⟩]), (⟨12, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩]), (⟨13, by decide⟩, [⟨2, by decide⟩, ⟨4, by decide⟩]), (⟨14, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩])]
private def redCfg_0 : RedCfg := { k0 := .zero, k1 := .zero, k2 := .zero, k3 := .zero, k4 := .zero, k5 := .zero, k6 := .zero, k7 := .zero, k8 := .zero, k9 := .zero, k10 := .zero, k11 := .zero, k12 := .zero, k13 := .zero, k14 := .zero, checks := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨6, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩]), (⟨7, by decide⟩, [⟨0, by decide⟩, ⟨3, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨4, by decide⟩]), (⟨9, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩]), (⟨10, by decide⟩, [⟨1, by decide⟩, ⟨3, by decide⟩]), (⟨11, by decide⟩, [⟨1, by decide⟩, ⟨4, by decide⟩]), (⟨12, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩]), (⟨13, by decide⟩, [⟨2, by decide⟩, ⟨4, by decide⟩]), (⟨14, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩])] }
private def rawRed_0 : Poly16 := {}
def redPoly_0 : Poly16 := {}
private lemma redEval_0_b0 : evalRedBranch redCfg_0 (false, false) = 0 := rfl
private lemma redEval_0_b1 : evalRedBranch redCfg_0 (true, false) = 0 := rfl
private lemma redEval_0_b2 : evalRedBranch redCfg_0 (false, true) = 0 := rfl
private lemma redEval_0_b3 : evalRedBranch redCfg_0 (true, true) = 0 := rfl
private lemma redEval_0 : evalRedPacked redCfg_0 = rawRed_0.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_0_b0, redEval_0_b1, redEval_0_b2, redEval_0_b3]; rfl
theorem cRed_orbit_0 (p : ℝ) : cRed (reps49 ⟨0, by decide⟩) p = redPoly_0.eval p :=
  cRed_eq_of_cert (reps49 ⟨0, by decide⟩) redPiv_0 redR_0 redNpiv_0 redCfg_0 rawRed_0 redPoly_0 rfl rfl rfl redEval_0 rfl p

private def blueBl_0 : List (Fin 15) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]
private def bluePiv_0 : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
private def blueR_0 : Fin 5 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩
private def blueNpiv_0 : List (Fin 5 × List (Fin 5)) := []
private def blueCfg_0 : BlueCfg := { k0 := .zero, k1 := .zero, k2 := .zero, k3 := .zero, k4 := .zero, k5 := .zero, k6 := .zero, k7 := .zero, k8 := .zero, k9 := .zero, k10 := .zero, k11 := .zero, k12 := .zero, k13 := .zero, k14 := .zero, nr1 := true, nr2 := true, nr3 := true, nr4 := true, nr5 := true, checks := [] }
private def rawBlue_0 : Poly16 := { c0 := 94, c1 := 60, c2 := 240, c3 := 240, c4 := 900, c5 := 192, c6 := 240, c8 := 30, c9 := 20 }
def bluePolyQ_0 : Poly16 := { c0 := 3080192, c1 := 1966080, c2 := 7864320, c3 := 7864320, c4 := 29491200, c5 := 6291456, c6 := 7864320, c8 := 983040, c9 := 655360 }
private lemma blueEval_0_b0 : evalBlueBranch blueCfg_0 (false, false) = 178410725541386948911864093002912998314475566 := rfl
private lemma blueEval_0_b1 : evalBlueBranch blueCfg_0 (true, false) = 133807193450124493939677259740465730280882192 := rfl
private lemma blueEval_0_b2 : evalBlueBranch blueCfg_0 (false, true) = 3169184533437151598340184473616 := rfl
private lemma blueEval_0_b3 : evalBlueBranch blueCfg_0 (true, true) = 133807193450124493939677259740465730280882192 := rfl
private lemma blueEval_0 : evalBluePacked blueCfg_0 = rawBlue_0.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_0_b0, blueEval_0_b1, blueEval_0_b2, blueEval_0_b3]; rfl
theorem cBlue_orbit_0 (p : ℝ) : cBlue (reps49 ⟨0, by decide⟩) p = bluePolyQ_0.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨0, by decide⟩) blueBl_0 rfl bluePiv_0 blueR_0 blueNpiv_0 blueCfg_0 rawBlue_0 bluePolyQ_0 rfl rfl rfl blueEval_0 rfl p

-- Orbit 7: s_rep = [0, 0, 0, 15, 15], mult = 15
private def redPiv_7 : Fin 4 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨14, by decide⟩
private def redR_7 : Fin 4 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_7 : List (Fin 15 × List (Fin 4)) := [(⟨3, by decide⟩, []), (⟨4, by decide⟩, []), (⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨6, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩]), (⟨7, by decide⟩, []), (⟨8, by decide⟩, []), (⟨9, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩]), (⟨10, by decide⟩, []), (⟨11, by decide⟩, []), (⟨12, by decide⟩, []), (⟨13, by decide⟩, [])]
private def redCfg_7 : RedCfg := { k0 := .zero, k1 := .zero, k2 := .zero, k3 := .fifteen, k4 := .fifteen, k5 := .zero, k6 := .zero, k7 := .fifteen, k8 := .fifteen, k9 := .zero, k10 := .fifteen, k11 := .fifteen, k12 := .fifteen, k13 := .fifteen, k14 := .zero, checks := [(⟨3, by decide⟩, []), (⟨4, by decide⟩, []), (⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨6, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩]), (⟨7, by decide⟩, []), (⟨8, by decide⟩, []), (⟨9, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩]), (⟨10, by decide⟩, []), (⟨11, by decide⟩, []), (⟨12, by decide⟩, []), (⟨13, by decide⟩, [])] }
private def rawRed_7 : Poly16 := {}
def redPoly_7 : Poly16 := {}
private lemma redEval_7_b0 : evalRedBranch redCfg_7 (false, false) = 0 := rfl
private lemma redEval_7_b1 : evalRedBranch redCfg_7 (true, false) = 0 := rfl
private lemma redEval_7_b2 : evalRedBranch redCfg_7 (false, true) = 0 := rfl
private lemma redEval_7_b3 : evalRedBranch redCfg_7 (true, true) = 0 := rfl
private lemma redEval_7 : evalRedPacked redCfg_7 = rawRed_7.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_7_b0, redEval_7_b1, redEval_7_b2, redEval_7_b3]; rfl
theorem cRed_orbit_7 (p : ℝ) : cRed (reps49 ⟨7, by decide⟩) p = redPoly_7.eval p :=
  cRed_eq_of_cert (reps49 ⟨7, by decide⟩) redPiv_7 redR_7 redNpiv_7 redCfg_7 rawRed_7 redPoly_7 rfl rfl rfl redEval_7 rfl p

private def blueBl_7 : List (Fin 15) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨14, by decide⟩]
private def bluePiv_7 : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
private def blueR_7 : Fin 4 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_7 : List (Fin 4 × List (Fin 4)) := []
private def blueCfg_7 : BlueCfg := { k0 := .zero, k1 := .zero, k2 := .zero, k3 := .fifteen, k4 := .fifteen, k5 := .zero, k6 := .zero, k7 := .fifteen, k8 := .fifteen, k9 := .zero, k10 := .fifteen, k11 := .fifteen, k12 := .fifteen, k13 := .fifteen, k14 := .zero, nr1 := true, nr2 := true, nr3 := true, nr4 := false, nr5 := true, checks := [] }
private def rawBlue_7 : Poly16 := { c0 := 1, c2 := 4, c4 := 22, c6 := 4, c8 := 1 }
def bluePolyQ_7 : Poly16 := { c0 := 65536, c2 := 262144, c4 := 1441792, c6 := 262144, c8 := 65536 }
private lemma blueEval_7_b0 : evalBlueBranch blueCfg_7 (false, false) = 340282367079394788676370723364541562881 := rfl
private lemma blueEval_7_b1 : evalBlueBranch blueCfg_7 (true, false) = 0 := rfl
private lemma blueEval_7_b2 : evalBlueBranch blueCfg_7 (false, true) = 158456325249889604080192454656 := rfl
private lemma blueEval_7_b3 : evalBlueBranch blueCfg_7 (true, true) = 0 := rfl
private lemma blueEval_7 : evalBluePacked blueCfg_7 = rawBlue_7.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_7_b0, blueEval_7_b1, blueEval_7_b2, blueEval_7_b3]; rfl
theorem cBlue_orbit_7 (p : ℝ) : cBlue (reps49 ⟨7, by decide⟩) p = bluePolyQ_7.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨7, by decide⟩) blueBl_7 rfl bluePiv_7 blueR_7 blueNpiv_7 blueCfg_7 rawBlue_7 bluePolyQ_7 rfl rfl rfl blueEval_7 rfl p

-- Orbit 13: s_rep = [0, 0, 1, 2, 4], mult = 26880
private def redPiv_13 : Fin 14 → Fin 15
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
private def redR_13 : Fin 14 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨true, false, false, true⟩ ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, true, false, true⟩ ⟨false, true, false, true⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, true, true⟩ ⟨false, true, false, true⟩ ⟨true, false, true, false⟩ ⟨true, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨13, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, true⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
private def redNpiv_13 : List (Fin 15 × List (Fin 14)) := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩])]
private def redCfg_13 : RedCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .zero, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, checks := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩])] }
private def rawRed_13 : Poly16 := { c2 := 384 }
def redPoly_13 : Poly16 := { c2 := 24576 }
private lemma redEval_13_b0 : evalRedBranch redCfg_13 (false, false) = 0 := rfl
private lemma redEval_13_b1 : evalRedBranch redCfg_13 (true, false) = 549755813888 := rfl
private lemma redEval_13_b2 : evalRedBranch redCfg_13 (false, true) = 549755813888 := rfl
private lemma redEval_13_b3 : evalRedBranch redCfg_13 (true, true) = 549755813888 := rfl
private lemma redEval_13 : evalRedPacked redCfg_13 = rawRed_13.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_13_b0, redEval_13_b1, redEval_13_b2, redEval_13_b3]; rfl
theorem cRed_orbit_13 (p : ℝ) : cRed (reps49 ⟨13, by decide⟩) p = redPoly_13.eval p :=
  cRed_eq_of_cert (reps49 ⟨13, by decide⟩) redPiv_13 redR_13 redNpiv_13 redCfg_13 rawRed_13 redPoly_13 rfl rfl rfl redEval_13 rfl p

private def blueBl_13 : List (Fin 15) := [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]
private def bluePiv_13 : Fin 14 → Fin 14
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
private def blueR_13 : Fin 14 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨true, false, false, true⟩ ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, true, false, true⟩ ⟨false, true, false, true⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, true, true⟩ ⟨false, true, false, true⟩ ⟨true, false, true, false⟩ ⟨true, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, true⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨13, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_13 : List (Fin 14 × List (Fin 14)) := []
private def blueCfg_13 : BlueCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .zero, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, nr1 := true, nr2 := true, nr3 := false, nr4 := false, nr5 := false, checks := [] }
private def rawBlue_13 : Poly16 := { c0 := 640, c1 := 768, c2 := 384 }
def bluePolyQ_13 : Poly16 := { c0 := 40960, c1 := 49152, c2 := 24576 }
private lemma blueEval_13_b0 : evalBlueBranch blueCfg_13 (false, false) = 549755814144 := rfl
private lemma blueEval_13_b1 : evalBlueBranch blueCfg_13 (true, false) = 549772591232 := rfl
private lemma blueEval_13_b2 : evalBlueBranch blueCfg_13 (false, true) = 16777344 := rfl
private lemma blueEval_13_b3 : evalBlueBranch blueCfg_13 (true, true) = 549772591232 := rfl
private lemma blueEval_13 : evalBluePacked blueCfg_13 = rawBlue_13.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_13_b0, blueEval_13_b1, blueEval_13_b2, blueEval_13_b3]; rfl
theorem cBlue_orbit_13 (p : ℝ) : cBlue (reps49 ⟨13, by decide⟩) p = bluePolyQ_13.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨13, by decide⟩) blueBl_13 rfl bluePiv_13 blueR_13 blueNpiv_13 blueCfg_13 rawBlue_13 bluePolyQ_13 rfl rfl rfl blueEval_13 rfl p

-- Orbit 15: s_rep = [0, 0, 1, 2, 13], mult = 10080
private def redPiv_15 : Fin 11 → Fin 15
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
private def redR_15 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, false, true, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_15 : List (Fin 15 × List (Fin 11)) := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩]), (⟨11, by decide⟩, [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩]), (⟨14, by decide⟩, [])]
private def redCfg_15 : RedCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .zero, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .fifteen, checks := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩]), (⟨11, by decide⟩, [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨10, by decide⟩]), (⟨14, by decide⟩, [])] }
private def rawRed_15 : Poly16 := {}
def redPoly_15 : Poly16 := {}
private lemma redEval_15_b0 : evalRedBranch redCfg_15 (false, false) = 0 := rfl
private lemma redEval_15_b1 : evalRedBranch redCfg_15 (true, false) = 0 := rfl
private lemma redEval_15_b2 : evalRedBranch redCfg_15 (false, true) = 0 := rfl
private lemma redEval_15_b3 : evalRedBranch redCfg_15 (true, true) = 0 := rfl
private lemma redEval_15 : evalRedPacked redCfg_15 = rawRed_15.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_15_b0, redEval_15_b1, redEval_15_b2, redEval_15_b3]; rfl
theorem cRed_orbit_15 (p : ℝ) : cRed (reps49 ⟨15, by decide⟩) p = redPoly_15.eval p :=
  cRed_eq_of_cert (reps49 ⟨15, by decide⟩) redPiv_15 redR_15 redNpiv_15 redCfg_15 rawRed_15 redPoly_15 rfl rfl rfl redEval_15 rfl p

private def blueBl_15 : List (Fin 15) := [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]
private def bluePiv_15 : Fin 11 → Fin 13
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
private def blueR_15 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, false, true, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_15 : List (Fin 13 × List (Fin 11)) := [(⟨11, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]), (⟨12, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩])]
private def blueCfg_15 : BlueCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .zero, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .fifteen, nr1 := true, nr2 := true, nr3 := false, nr4 := false, nr5 := false, checks := [(⟨0, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩]), (⟨1, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩])] }
private def rawBlue_15 : Poly16 := { c0 := 16, c1 := 112, c2 := 96 }
def bluePolyQ_15 : Poly16 := { c0 := 8192, c1 := 57344, c2 := 49152 }
private lemma blueEval_15_b0 : evalBlueBranch blueCfg_15 (false, false) = 137442099216 := rfl
private lemma blueEval_15_b1 : evalBlueBranch blueCfg_15 (true, false) = 137441050624 := rfl
private lemma blueEval_15_b2 : evalBlueBranch blueCfg_15 (false, true) = 0 := rfl
private lemma blueEval_15_b3 : evalBlueBranch blueCfg_15 (true, true) = 137441050624 := rfl
private lemma blueEval_15 : evalBluePacked blueCfg_15 = rawBlue_15.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_15_b0, blueEval_15_b1, blueEval_15_b2, blueEval_15_b3]; rfl
theorem cBlue_orbit_15 (p : ℝ) : cBlue (reps49 ⟨15, by decide⟩) p = bluePolyQ_15.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨15, by decide⟩) blueBl_15 rfl bluePiv_15 blueR_15 blueNpiv_15 blueCfg_15 rawBlue_15 bluePolyQ_15 rfl rfl rfl blueEval_15 rfl p

-- Orbit 18: s_rep = [0, 0, 1, 15, 15], mult = 840
private def redPiv_18 : Fin 8 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨6, by decide⟩
  | ⟨4, _⟩ => ⟨9, by decide⟩
  | ⟨5, _⟩ => ⟨12, by decide⟩
  | ⟨6, _⟩ => ⟨13, by decide⟩
  | ⟨7, _⟩ => ⟨14, by decide⟩
private def redR_18 : Fin 8 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_18 : List (Fin 15 × List (Fin 8)) := [(⟨3, by decide⟩, []), (⟨4, by decide⟩, []), (⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨7, by decide⟩, []), (⟨8, by decide⟩, []), (⟨10, by decide⟩, []), (⟨11, by decide⟩, [])]
private def redCfg_18 : RedCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .fifteen, k4 := .fifteen, k5 := .zero, k6 := .hard, k7 := .fifteen, k8 := .fifteen, k9 := .hard, k10 := .fifteen, k11 := .fifteen, k12 := .hard, k13 := .hard, k14 := .zero, checks := [(⟨3, by decide⟩, []), (⟨4, by decide⟩, []), (⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨7, by decide⟩, []), (⟨8, by decide⟩, []), (⟨10, by decide⟩, []), (⟨11, by decide⟩, [])] }
private def rawRed_18 : Poly16 := { c4 := 24 }
def redPoly_18 : Poly16 := { c4 := 98304 }
private lemma redEval_18_b0 : evalRedBranch redCfg_18 (false, false) = 0 := rfl
private lemma redEval_18_b1 : evalRedBranch redCfg_18 (true, false) = 147573952589676412928 := rfl
private lemma redEval_18_b2 : evalRedBranch redCfg_18 (false, true) = 147573952589676412928 := rfl
private lemma redEval_18_b3 : evalRedBranch redCfg_18 (true, true) = 147573952589676412928 := rfl
private lemma redEval_18 : evalRedPacked redCfg_18 = rawRed_18.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_18_b0, redEval_18_b1, redEval_18_b2, redEval_18_b3]; rfl
theorem cRed_orbit_18 (p : ℝ) : cRed (reps49 ⟨18, by decide⟩) p = redPoly_18.eval p :=
  cRed_eq_of_cert (reps49 ⟨18, by decide⟩) redPiv_18 redR_18 redNpiv_18 redCfg_18 rawRed_18 redPoly_18 rfl rfl rfl redEval_18 rfl p

private def blueBl_18 : List (Fin 15) := [⟨2, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨14, by decide⟩]
private def bluePiv_18 : Fin 8 → Fin 8
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨6, by decide⟩
  | ⟨7, _⟩ => ⟨7, by decide⟩
private def blueR_18 : Fin 8 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨true, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_18 : List (Fin 8 × List (Fin 8)) := []
private def blueCfg_18 : BlueCfg := { k0 := .zero, k1 := .zero, k2 := .hard, k3 := .fifteen, k4 := .fifteen, k5 := .zero, k6 := .hard, k7 := .fifteen, k8 := .fifteen, k9 := .hard, k10 := .fifteen, k11 := .fifteen, k12 := .hard, k13 := .hard, k14 := .zero, nr1 := true, nr2 := true, nr3 := false, nr4 := false, nr5 := true, checks := [] }
private def rawBlue_18 : Poly16 := { c0 := 4, c2 := 12, c3 := 32, c4 := 12, c6 := 4 }
def bluePolyQ_18 : Poly16 := { c0 := 16384, c2 := 49152, c3 := 131072, c4 := 49152, c6 := 16384 }
private lemma blueEval_18_b0 : evalBlueBranch blueCfg_18 (false, false) = 316912650130848830285821247492 := rfl
private lemma blueEval_18_b1 : evalBlueBranch blueCfg_18 (true, false) = 0 := rfl
private lemma blueEval_18_b2 : evalBlueBranch blueCfg_18 (false, true) = 147578456223663521792 := rfl
private lemma blueEval_18_b3 : evalBlueBranch blueCfg_18 (true, true) = 0 := rfl
private lemma blueEval_18 : evalBluePacked blueCfg_18 = rawBlue_18.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_18_b0, blueEval_18_b1, blueEval_18_b2, blueEval_18_b3]; rfl
theorem cBlue_orbit_18 (p : ℝ) : cBlue (reps49 ⟨18, by decide⟩) p = bluePolyQ_18.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨18, by decide⟩) blueBl_18 rfl bluePiv_18 blueR_18 blueNpiv_18 blueCfg_18 rawBlue_18 bluePolyQ_18 rfl rfl rfl blueEval_18 rfl p

-- Orbit 19: s_rep = [0, 0, 15, 15, 15], mult = 10
private def redPiv_19 : Fin 4 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨12, by decide⟩
  | ⟨3, _⟩ => ⟨13, by decide⟩
private def redR_19 : Fin 4 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_19 : List (Fin 15 × List (Fin 4)) := [(⟨2, by decide⟩, []), (⟨3, by decide⟩, []), (⟨4, by decide⟩, []), (⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨6, by decide⟩, []), (⟨7, by decide⟩, []), (⟨8, by decide⟩, []), (⟨9, by decide⟩, []), (⟨10, by decide⟩, []), (⟨11, by decide⟩, []), (⟨14, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩])]
private def redCfg_19 : RedCfg := { k0 := .zero, k1 := .zero, k2 := .fifteen, k3 := .fifteen, k4 := .fifteen, k5 := .zero, k6 := .fifteen, k7 := .fifteen, k8 := .fifteen, k9 := .fifteen, k10 := .fifteen, k11 := .fifteen, k12 := .zero, k13 := .zero, k14 := .zero, checks := [(⟨2, by decide⟩, []), (⟨3, by decide⟩, []), (⟨4, by decide⟩, []), (⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩]), (⟨6, by decide⟩, []), (⟨7, by decide⟩, []), (⟨8, by decide⟩, []), (⟨9, by decide⟩, []), (⟨10, by decide⟩, []), (⟨11, by decide⟩, []), (⟨14, by decide⟩, [⟨12, by decide⟩, ⟨13, by decide⟩])] }
private def rawRed_19 : Poly16 := {}
def redPoly_19 : Poly16 := {}
private lemma redEval_19_b0 : evalRedBranch redCfg_19 (false, false) = 0 := rfl
private lemma redEval_19_b1 : evalRedBranch redCfg_19 (true, false) = 0 := rfl
private lemma redEval_19_b2 : evalRedBranch redCfg_19 (false, true) = 0 := rfl
private lemma redEval_19_b3 : evalRedBranch redCfg_19 (true, true) = 0 := rfl
private lemma redEval_19 : evalRedPacked redCfg_19 = rawRed_19.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_19_b0, redEval_19_b1, redEval_19_b2, redEval_19_b3]; rfl
theorem cRed_orbit_19 (p : ℝ) : cRed (reps49 ⟨19, by decide⟩) p = redPoly_19.eval p :=
  cRed_eq_of_cert (reps49 ⟨19, by decide⟩) redPiv_19 redR_19 redNpiv_19 redCfg_19 rawRed_19 redPoly_19 rfl rfl rfl redEval_19 rfl p

private def blueBl_19 : List (Fin 15) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩]
private def bluePiv_19 : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
private def blueR_19 : Fin 4 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_19 : List (Fin 4 × List (Fin 4)) := []
private def blueCfg_19 : BlueCfg := { k0 := .zero, k1 := .zero, k2 := .fifteen, k3 := .fifteen, k4 := .fifteen, k5 := .zero, k6 := .fifteen, k7 := .fifteen, k8 := .fifteen, k9 := .fifteen, k10 := .fifteen, k11 := .fifteen, k12 := .zero, k13 := .zero, k14 := .zero, nr1 := true, nr2 := true, nr3 := false, nr4 := true, nr5 := true, checks := [] }
private def rawBlue_19 : Poly16 := { c0 := 1, c3 := 6, c4 := 9, c5 := 9, c6 := 6, c9 := 1 }
def bluePolyQ_19 : Poly16 := { c0 := 65536, c3 := 393216, c4 := 589824, c5 := 589824, c6 := 393216, c9 := 65536 }
private lemma blueEval_19_b0 : evalBlueBranch blueCfg_19 (false, false) = 22300745198530940057812608130200744241397761 := rfl
private lemma blueEval_19_b1 : evalBlueBranch blueCfg_19 (true, false) = 0 := rfl
private lemma blueEval_19_b2 : evalBlueBranch blueCfg_19 (false, true) = 158463578694127390354346868736 := rfl
private lemma blueEval_19_b3 : evalBlueBranch blueCfg_19 (true, true) = 0 := rfl
private lemma blueEval_19 : evalBluePacked blueCfg_19 = rawBlue_19.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_19_b0, blueEval_19_b1, blueEval_19_b2, blueEval_19_b3]; rfl
theorem cBlue_orbit_19 (p : ℝ) : cBlue (reps49 ⟨19, by decide⟩) p = bluePolyQ_19.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨19, by decide⟩) blueBl_19 rfl bluePiv_19 blueR_19 blueNpiv_19 blueCfg_19 rawBlue_19 bluePolyQ_19 rfl rfl rfl blueEval_19 rfl p

-- Orbit 20: s_rep = [0, 1, 1, 2, 2], mult = 2520
private def redPiv_20 : Fin 12 → Fin 15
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
private def redR_20 : Fin 12 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨true, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_20 : List (Fin 15 × List (Fin 12)) := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩]), (⟨13, by decide⟩, [⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩])]
private def redCfg_20 : RedCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .zero, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .zero, checks := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩]), (⟨13, by decide⟩, [⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩])] }
private def rawRed_20 : Poly16 := { c0 := 128, c1 := 96, c2 := 96, c3 := 32 }
def redPoly_20 : Poly16 := { c0 := 32768, c1 := 24576, c2 := 24576, c3 := 8192 }
private lemma redEval_20_b0 : evalRedBranch redCfg_20 (false, false) = 137443147840 := rfl
private lemma redEval_20_b1 : evalRedBranch redCfg_20 (true, false) = 4503737067372544 := rfl
private lemma redEval_20_b2 : evalRedBranch redCfg_20 (false, true) = 64 := rfl
private lemma redEval_20_b3 : evalRedBranch redCfg_20 (true, true) = 4503737067372544 := rfl
private lemma redEval_20 : evalRedPacked redCfg_20 = rawRed_20.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_20_b0, redEval_20_b1, redEval_20_b2, redEval_20_b3]; rfl
theorem cRed_orbit_20 (p : ℝ) : cRed (reps49 ⟨20, by decide⟩) p = redPoly_20.eval p :=
  cRed_eq_of_cert (reps49 ⟨20, by decide⟩) redPiv_20 redR_20 redNpiv_20 redCfg_20 rawRed_20 redPoly_20 rfl rfl rfl redEval_20 rfl p

private def blueBl_20 : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨0, by decide⟩, ⟨9, by decide⟩, ⟨14, by decide⟩]
private def bluePiv_20 : Fin 12 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨8, by decide⟩
  | ⟨7, _⟩ => ⟨9, by decide⟩
  | ⟨8, _⟩ => ⟨10, by decide⟩
  | ⟨9, _⟩ => ⟨12, by decide⟩
  | ⟨10, _⟩ => ⟨13, by decide⟩
  | ⟨11, _⟩ => ⟨14, by decide⟩
private def blueR_20 : Fin 12 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨true, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_20 : List (Fin 15 × List (Fin 12)) := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩]), (⟨7, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩]), (⟨11, by decide⟩, [⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩])]
private def blueCfg_20 : BlueCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .zero, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .zero, nr1 := true, nr2 := false, nr3 := true, nr4 := false, nr5 := true, checks := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩]), (⟨13, by decide⟩, [⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩])] }
private def rawBlue_20 : Poly16 := { c0 := 352, c1 := 384, c2 := 192, c3 := 32 }
def bluePolyQ_20 : Poly16 := { c0 := 90112, c1 := 98304, c2 := 49152, c3 := 8192 }
private lemma blueEval_20_b0 : evalBlueBranch blueCfg_20 (false, false) = 137447342240 := rfl
private lemma blueEval_20_b1 : evalBlueBranch blueCfg_20 (true, false) = 4503943233142848 := rfl
private lemma blueEval_20_b2 : evalBlueBranch blueCfg_20 (false, true) = 64 := rfl
private lemma blueEval_20_b3 : evalBlueBranch blueCfg_20 (true, true) = 4503943233142848 := rfl
private lemma blueEval_20 : evalBluePacked blueCfg_20 = rawBlue_20.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_20_b0, blueEval_20_b1, blueEval_20_b2, blueEval_20_b3]; rfl
theorem cBlue_orbit_20 (p : ℝ) : cBlue (reps49 ⟨20, by decide⟩) p = bluePolyQ_20.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨20, by decide⟩) blueBl_20 rfl bluePiv_20 blueR_20 blueNpiv_20 blueCfg_20 rawBlue_20 bluePolyQ_20 rfl rfl rfl blueEval_20 rfl p

-- Orbit 25: s_rep = [0, 1, 1, 2, 14], mult = 30240
private def redPiv_25 : Fin 11 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨7, by decide⟩
  | ⟨7, _⟩ => ⟨9, by decide⟩
  | ⟨8, _⟩ => ⟨10, by decide⟩
  | ⟨9, _⟩ => ⟨12, by decide⟩
  | ⟨10, _⟩ => ⟨14, by decide⟩
private def redR_25 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨true, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_25 : List (Fin 15 × List (Fin 11)) := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]), (⟨11, by decide⟩, []), (⟨13, by decide⟩, [])]
private def redCfg_25 : RedCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .zero, k10 := .hard, k11 := .fifteen, k12 := .hard, k13 := .fifteen, k14 := .hard, checks := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]), (⟨11, by decide⟩, []), (⟨13, by decide⟩, [])] }
private def rawRed_25 : Poly16 := { c1 := 32, c2 := 16 }
def redPoly_25 : Poly16 := { c1 := 16384, c2 := 8192 }
private lemma redEval_25_b0 : evalRedBranch redCfg_25 (false, false) = 0 := rfl
private lemma redEval_25_b1 : evalRedBranch redCfg_25 (true, false) = 1048576 := rfl
private lemma redEval_25_b2 : evalRedBranch redCfg_25 (false, true) = 68719476736 := rfl
private lemma redEval_25_b3 : evalRedBranch redCfg_25 (true, true) = 1048576 := rfl
private lemma redEval_25 : evalRedPacked redCfg_25 = rawRed_25.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_25_b0, redEval_25_b1, redEval_25_b2, redEval_25_b3]; rfl
theorem cRed_orbit_25 (p : ℝ) : cRed (reps49 ⟨25, by decide⟩) p = redPoly_25.eval p :=
  cRed_eq_of_cert (reps49 ⟨25, by decide⟩) redPiv_25 redR_25 redNpiv_25 redCfg_25 rawRed_25 redPoly_25 rfl rfl rfl redEval_25 rfl p

private def blueBl_25 : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩, ⟨9, by decide⟩]
private def bluePiv_25 : Fin 11 → Fin 13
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
  | ⟨10, _⟩ => ⟨12, by decide⟩
private def blueR_25 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨true, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_25 : List (Fin 13 × List (Fin 11)) := [(⟨5, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩]), (⟨11, by decide⟩, [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩])]
private def blueCfg_25 : BlueCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .zero, k10 := .hard, k11 := .fifteen, k12 := .hard, k13 := .fifteen, k14 := .hard, nr1 := true, nr2 := false, nr3 := true, nr4 := false, nr5 := false, checks := [(⟨6, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]), (⟨0, by decide⟩, [⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨8, by decide⟩])] }
private def rawBlue_25 : Poly16 := { c0 := 16, c1 := 64, c2 := 48 }
def bluePolyQ_25 : Poly16 := { c0 := 8192, c1 := 32768, c2 := 24576 }
private lemma blueEval_25_b0 : evalBlueBranch blueCfg_25 (false, false) = 68721573904 := rfl
private lemma blueEval_25_b1 : evalBlueBranch blueCfg_25 (true, false) = 68720525312 := rfl
private lemma blueEval_25_b2 : evalBlueBranch blueCfg_25 (false, true) = 0 := rfl
private lemma blueEval_25_b3 : evalBlueBranch blueCfg_25 (true, true) = 68720525312 := rfl
private lemma blueEval_25 : evalBluePacked blueCfg_25 = rawBlue_25.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_25_b0, blueEval_25_b1, blueEval_25_b2, blueEval_25_b3]; rfl
theorem cBlue_orbit_25 (p : ℝ) : cBlue (reps49 ⟨25, by decide⟩) p = bluePolyQ_25.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨25, by decide⟩) blueBl_25 rfl bluePiv_25 blueR_25 blueNpiv_25 blueCfg_25 rawBlue_25 bluePolyQ_25 rfl rfl rfl blueEval_25 rfl p

-- Orbit 30: s_rep = [0, 1, 2, 3, 15], mult = 10080
private def redPiv_30 : Fin 11 → Fin 15
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨9, by decide⟩
  | ⟨7, _⟩ => ⟨10, by decide⟩
  | ⟨8, _⟩ => ⟨11, by decide⟩
  | ⟨9, _⟩ => ⟨12, by decide⟩
  | ⟨10, _⟩ => ⟨13, by decide⟩
private def redR_30 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_30 : List (Fin 15 × List (Fin 11)) := [(⟨4, by decide⟩, []), (⟨7, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, []), (⟨14, by decide⟩, [⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩])]
private def redCfg_30 : RedCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .fifteen, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .fifteen, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, checks := [(⟨4, by decide⟩, []), (⟨7, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]), (⟨8, by decide⟩, []), (⟨14, by decide⟩, [⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩])] }
private def rawRed_30 : Poly16 := { c0 := 32, c2 := 64 }
def redPoly_30 : Poly16 := { c0 := 16384, c2 := 32768 }
private lemma redEval_30_b0 : evalRedBranch redCfg_30 (false, false) = 0 := rfl
private lemma redEval_30_b1 : evalRedBranch redCfg_30 (true, false) = 137438953472 := rfl
private lemma redEval_30_b2 : evalRedBranch redCfg_30 (false, true) = 32 := rfl
private lemma redEval_30_b3 : evalRedBranch redCfg_30 (true, true) = 137438953472 := rfl
private lemma redEval_30 : evalRedPacked redCfg_30 = rawRed_30.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_30_b0, redEval_30_b1, redEval_30_b2, redEval_30_b3]; rfl
theorem cRed_orbit_30 (p : ℝ) : cRed (reps49 ⟨30, by decide⟩) p = redPoly_30.eval p :=
  cRed_eq_of_cert (reps49 ⟨30, by decide⟩) redPiv_30 redR_30 redNpiv_30 redCfg_30 rawRed_30 redPoly_30 rfl rfl rfl redEval_30 rfl p

private def blueBl_30 : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩]
private def bluePiv_30 : Fin 11 → Fin 13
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
private def blueR_30 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_30 : List (Fin 13 × List (Fin 11)) := [(⟨11, by decide⟩, [⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩]), (⟨12, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩])]
private def blueCfg_30 : BlueCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .fifteen, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .fifteen, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, nr1 := true, nr2 := false, nr3 := false, nr4 := false, nr5 := false, checks := [(⟨14, by decide⟩, [⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩]), (⟨0, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩])] }
private def rawBlue_30 : Poly16 := { c0 := 16, c1 := 32, c2 := 16 }
def bluePolyQ_30 : Poly16 := { c0 := 8192, c1 := 16384, c2 := 8192 }
private lemma blueEval_30_b0 : evalBlueBranch blueCfg_30 (false, false) = 68719476752 := rfl
private lemma blueEval_30_b1 : evalBlueBranch blueCfg_30 (true, false) = 0 := rfl
private lemma blueEval_30_b2 : evalBlueBranch blueCfg_30 (false, true) = 2097152 := rfl
private lemma blueEval_30_b3 : evalBlueBranch blueCfg_30 (true, true) = 0 := rfl
private lemma blueEval_30 : evalBluePacked blueCfg_30 = rawBlue_30.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_30_b0, blueEval_30_b1, blueEval_30_b2, blueEval_30_b3]; rfl
theorem cBlue_orbit_30 (p : ℝ) : cBlue (reps49 ⟨30, by decide⟩) p = bluePolyQ_30.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨30, by decide⟩) blueBl_30 rfl bluePiv_30 blueR_30 blueNpiv_30 blueCfg_30 rawBlue_30 bluePolyQ_30 rfl rfl rfl blueEval_30 rfl p

-- Orbit 31: s_rep = [0, 1, 2, 4, 7], mult = 20160
private def redPiv_31 : Fin 14 → Fin 15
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
  | ⟨13, _⟩ => ⟨14, by decide⟩
private def redR_31 : Fin 14 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨true, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, true, false, true⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨true, true, false, true⟩ ⟨true, false, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, true⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, true⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨13, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
private def redNpiv_31 : List (Fin 15 × List (Fin 14)) := [(⟨8, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩])]
private def redCfg_31 : RedCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, checks := [(⟨8, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩])] }
private def rawRed_31 : Poly16 := { c0 := 384, c1 := 256 }
def redPoly_31 : Poly16 := { c0 := 24576, c1 := 16384 }
private lemma redEval_31_b0 : evalRedBranch redCfg_31 (false, false) = 256 := rfl
private lemma redEval_31_b1 : evalRedBranch redCfg_31 (true, false) = 8388608 := rfl
private lemma redEval_31_b2 : evalRedBranch redCfg_31 (false, true) = 128 := rfl
private lemma redEval_31_b3 : evalRedBranch redCfg_31 (true, true) = 8388608 := rfl
private lemma redEval_31 : evalRedPacked redCfg_31 = rawRed_31.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_31_b0, redEval_31_b1, redEval_31_b2, redEval_31_b3]; rfl
theorem cRed_orbit_31 (p : ℝ) : cRed (reps49 ⟨31, by decide⟩) p = redPoly_31.eval p :=
  cRed_eq_of_cert (reps49 ⟨31, by decide⟩) redPiv_31 redR_31 redNpiv_31 redCfg_31 rawRed_31 redPoly_31 rfl rfl rfl redEval_31 rfl p

private def blueBl_31 : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩]
private def bluePiv_31 : Fin 14 → Fin 15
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
private def blueR_31 : Fin 14 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨true, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, true, false, true⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨true, true, false, true⟩ ⟨true, false, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, true⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, false, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, true⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨13, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_31 : List (Fin 15 × List (Fin 14)) := [(⟨7, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩])]
private def blueCfg_31 : BlueCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, nr1 := true, nr2 := false, nr3 := false, nr4 := false, nr5 := false, checks := [(⟨8, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩])] }
private def rawBlue_31 : Poly16 := { c0 := 640, c1 := 256 }
def bluePolyQ_31 : Poly16 := { c0 := 40960, c1 := 16384 }
private lemma blueEval_31_b0 : evalBlueBranch blueCfg_31 (false, false) = 256 := rfl
private lemma blueEval_31_b1 : evalBlueBranch blueCfg_31 (true, false) = 8388736 := rfl
private lemma blueEval_31_b2 : evalBlueBranch blueCfg_31 (false, true) = 128 := rfl
private lemma blueEval_31_b3 : evalBlueBranch blueCfg_31 (true, true) = 8388736 := rfl
private lemma blueEval_31 : evalBluePacked blueCfg_31 = rawBlue_31.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_31_b0, blueEval_31_b1, blueEval_31_b2, blueEval_31_b3]; rfl
theorem cBlue_orbit_31 (p : ℝ) : cBlue (reps49 ⟨31, by decide⟩) p = bluePolyQ_31.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨31, by decide⟩) blueBl_31 rfl bluePiv_31 blueR_31 blueNpiv_31 blueCfg_31 rawBlue_31 bluePolyQ_31 rfl rfl rfl blueEval_31 rfl p

-- Orbit 38: s_rep = [0, 1, 2, 13, 15], mult = 30240
private def redPiv_38 : Fin 11 → Fin 15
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
private def redR_38 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_38 : List (Fin 15 × List (Fin 11)) := [(⟨4, by decide⟩, []), (⟨7, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩]), (⟨8, by decide⟩, []), (⟨12, by decide⟩, [])]
private def redCfg_38 : RedCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .fifteen, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .fifteen, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .fifteen, k13 := .hard, k14 := .hard, checks := [(⟨4, by decide⟩, []), (⟨7, by decide⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩]), (⟨8, by decide⟩, []), (⟨12, by decide⟩, [])] }
private def rawRed_38 : Poly16 := { c1 := 32, c2 := 64 }
def redPoly_38 : Poly16 := { c1 := 16384, c2 := 32768 }
private lemma redEval_38_b0 : evalRedBranch redCfg_38 (false, false) = 0 := rfl
private lemma redEval_38_b1 : evalRedBranch redCfg_38 (true, false) = 137438953472 := rfl
private lemma redEval_38_b2 : evalRedBranch redCfg_38 (false, true) = 2097152 := rfl
private lemma redEval_38_b3 : evalRedBranch redCfg_38 (true, true) = 137438953472 := rfl
private lemma redEval_38 : evalRedPacked redCfg_38 = rawRed_38.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_38_b0, redEval_38_b1, redEval_38_b2, redEval_38_b3]; rfl
theorem cRed_orbit_38 (p : ℝ) : cRed (reps49 ⟨38, by decide⟩) p = redPoly_38.eval p :=
  cRed_eq_of_cert (reps49 ⟨38, by decide⟩) redPiv_38 redR_38 redNpiv_38 redCfg_38 rawRed_38 redPoly_38 rfl rfl rfl redEval_38 rfl p

private def blueBl_38 : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩]
private def bluePiv_38 : Fin 11 → Fin 12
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
private def blueR_38 : Fin 11 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, true, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, true, false⟩ ⟨true, false, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_38 : List (Fin 12 × List (Fin 11)) := [(⟨11, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩])]
private def blueCfg_38 : BlueCfg := { k0 := .zero, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .fifteen, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .fifteen, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .fifteen, k13 := .hard, k14 := .hard, nr1 := true, nr2 := false, nr3 := false, nr4 := false, nr5 := false, checks := [(⟨0, by decide⟩, [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩])] }
private def rawBlue_38 : Poly16 := { c0 := 16, c1 := 16, c2 := 16, c3 := 16 }
def bluePolyQ_38 : Poly16 := { c0 := 8192, c1 := 8192, c2 := 8192, c3 := 8192 }
private lemma blueEval_38_b0 : evalBlueBranch blueCfg_38 (false, false) = 4503668347895824 := rfl
private lemma blueEval_38_b1 : evalBlueBranch blueCfg_38 (true, false) = 0 := rfl
private lemma blueEval_38_b2 : evalBlueBranch blueCfg_38 (false, true) = 0 := rfl
private lemma blueEval_38_b3 : evalBlueBranch blueCfg_38 (true, true) = 0 := rfl
private lemma blueEval_38 : evalBluePacked blueCfg_38 = rawBlue_38.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_38_b0, blueEval_38_b1, blueEval_38_b2, blueEval_38_b3]; rfl
theorem cBlue_orbit_38 (p : ℝ) : cBlue (reps49 ⟨38, by decide⟩) p = bluePolyQ_38.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨38, by decide⟩) blueBl_38 rfl bluePiv_38 blueR_38 blueNpiv_38 blueCfg_38 rawBlue_38 bluePolyQ_38 rfl rfl rfl blueEval_38 rfl p

-- Orbit 41: s_rep = [1, 2, 3, 4, 5], mult = 20160
private def redPiv_41 : Fin 14 → Fin 15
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
  | ⟨13, _⟩ => ⟨14, by decide⟩
private def redR_41 : Fin 14 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, true, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, true, false, true⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨13, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
private def redNpiv_41 : List (Fin 15 × List (Fin 14)) := [(⟨13, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩])]
private def redCfg_41 : RedCfg := { k0 := .hard, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, checks := [(⟨13, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩])] }
private def rawRed_41 : Poly16 := { c0 := 640 }
def redPoly_41 : Poly16 := { c0 := 40960 }
private lemma redEval_41_b0 : evalRedBranch redCfg_41 (false, false) = 160 := rfl
private lemma redEval_41_b1 : evalRedBranch redCfg_41 (true, false) = 160 := rfl
private lemma redEval_41_b2 : evalRedBranch redCfg_41 (false, true) = 160 := rfl
private lemma redEval_41_b3 : evalRedBranch redCfg_41 (true, true) = 160 := rfl
private lemma redEval_41 : evalRedPacked redCfg_41 = rawRed_41.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_41_b0, redEval_41_b1, redEval_41_b2, redEval_41_b3]; rfl
theorem cRed_orbit_41 (p : ℝ) : cRed (reps49 ⟨41, by decide⟩) p = redPoly_41.eval p :=
  cRed_eq_of_cert (reps49 ⟨41, by decide⟩) redPiv_41 redR_41 redNpiv_41 redCfg_41 rawRed_41 redPoly_41 rfl rfl rfl redEval_41 rfl p

private def blueBl_41 : List (Fin 15) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩]
private def bluePiv_41 : Fin 14 → Fin 15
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
  | ⟨13, _⟩ => ⟨14, by decide⟩
private def blueR_41 : Fin 14 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨false, true, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, true, true, false⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, true, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, true, true, false⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, true, false, true⟩ ⟨true, true, false, true⟩ ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨13, _⟩ => mkFin5 ⟨true, true, true, false⟩ ⟨true, true, true, false⟩ ⟨false, false, false, false⟩ ⟨true, true, false, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_41 : List (Fin 15 × List (Fin 14)) := [(⟨13, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩])]
private def blueCfg_41 : BlueCfg := { k0 := .hard, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .hard, k14 := .hard, nr1 := false, nr2 := false, nr3 := false, nr4 := false, nr5 := false, checks := [(⟨13, by decide⟩, [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩])] }
private def rawBlue_41 : Poly16 := { c0 := 640 }
def bluePolyQ_41 : Poly16 := { c0 := 40960 }
private lemma blueEval_41_b0 : evalBlueBranch blueCfg_41 (false, false) = 160 := rfl
private lemma blueEval_41_b1 : evalBlueBranch blueCfg_41 (true, false) = 160 := rfl
private lemma blueEval_41_b2 : evalBlueBranch blueCfg_41 (false, true) = 160 := rfl
private lemma blueEval_41_b3 : evalBlueBranch blueCfg_41 (true, true) = 160 := rfl
private lemma blueEval_41 : evalBluePacked blueCfg_41 = rawBlue_41.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_41_b0, blueEval_41_b1, blueEval_41_b2, blueEval_41_b3]; rfl
theorem cBlue_orbit_41 (p : ℝ) : cBlue (reps49 ⟨41, by decide⟩) p = bluePolyQ_41.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨41, by decide⟩) blueBl_41 rfl bluePiv_41 blueR_41 blueNpiv_41 blueCfg_41 rawBlue_41 bluePolyQ_41 rfl rfl rfl blueEval_41 rfl p

-- Orbit 44: s_rep = [1, 2, 3, 4, 12], mult = 161280
private def redPiv_44 : Fin 13 → Fin 15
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
  | ⟨12, _⟩ => ⟨14, by decide⟩
private def redR_44 : Fin 13 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩ ⟨true, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨true, true, false, true⟩ ⟨true, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
private def redNpiv_44 : List (Fin 15 × List (Fin 13)) := [(⟨11, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨8, by decide⟩]), (⟨13, by decide⟩, [])]
private def redCfg_44 : RedCfg := { k0 := .hard, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .fifteen, k14 := .hard, checks := [(⟨11, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨8, by decide⟩]), (⟨13, by decide⟩, [])] }
private def rawRed_44 : Poly16 := { c0 := 128, c1 := 64 }
def redPoly_44 : Poly16 := { c0 := 16384, c1 := 8192 }
private lemma redEval_44_b0 : evalRedBranch redCfg_44 (false, false) = 1048608 := rfl
private lemma redEval_44_b1 : evalRedBranch redCfg_44 (true, false) = 1048608 := rfl
private lemma redEval_44_b2 : evalRedBranch redCfg_44 (false, true) = 1048608 := rfl
private lemma redEval_44_b3 : evalRedBranch redCfg_44 (true, true) = 1048608 := rfl
private lemma redEval_44 : evalRedPacked redCfg_44 = rawRed_44.pack := by
  unfold evalRedPacked sumVec2
  rw [redEval_44_b0, redEval_44_b1, redEval_44_b2, redEval_44_b3]; rfl
theorem cRed_orbit_44 (p : ℝ) : cRed (reps49 ⟨44, by decide⟩) p = redPoly_44.eval p :=
  cRed_eq_of_cert (reps49 ⟨44, by decide⟩) redPiv_44 redR_44 redNpiv_44 redCfg_44 rawRed_44 redPoly_44 rfl rfl rfl redEval_44 rfl p

private def blueBl_44 : List (Fin 15) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩]
private def bluePiv_44 : Fin 13 → Fin 14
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
private def blueR_44 : Fin 13 → Vec20
  | ⟨0, _⟩ => mkFin5 ⟨true, false, true, false⟩ ⟨true, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨1, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨2, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨3, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨true, false, true, false⟩ ⟨false, false, false, false⟩
  | ⟨4, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩ ⟨true, false, false, false⟩
  | ⟨5, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨true, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨6, _⟩ => mkFin5 ⟨true, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨7, _⟩ => mkFin5 ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨8, _⟩ => mkFin5 ⟨true, true, false, true⟩ ⟨true, true, false, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨9, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, true, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨10, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨11, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, true⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
  | ⟨12, _⟩ => mkFin5 ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, false, false⟩ ⟨false, false, true, false⟩ ⟨false, false, false, false⟩
private def blueNpiv_44 : List (Fin 14 × List (Fin 13)) := [(⟨11, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨8, by decide⟩])]
private def blueCfg_44 : BlueCfg := { k0 := .hard, k1 := .hard, k2 := .hard, k3 := .hard, k4 := .hard, k5 := .hard, k6 := .hard, k7 := .hard, k8 := .hard, k9 := .hard, k10 := .hard, k11 := .hard, k12 := .hard, k13 := .fifteen, k14 := .hard, nr1 := false, nr2 := false, nr3 := false, nr4 := false, nr5 := false, checks := [(⟨11, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨8, by decide⟩])] }
private def rawBlue_44 : Poly16 := { c0 := 64, c1 := 64 }
def bluePolyQ_44 : Poly16 := { c0 := 8192, c1 := 8192 }
private lemma blueEval_44_b0 : evalBlueBranch blueCfg_44 (false, false) = 1048592 := rfl
private lemma blueEval_44_b1 : evalBlueBranch blueCfg_44 (true, false) = 1048592 := rfl
private lemma blueEval_44_b2 : evalBlueBranch blueCfg_44 (false, true) = 1048592 := rfl
private lemma blueEval_44_b3 : evalBlueBranch blueCfg_44 (true, true) = 1048592 := rfl
private lemma blueEval_44 : evalBluePacked blueCfg_44 = rawBlue_44.pack := by
  unfold evalBluePacked sumVec2
  rw [blueEval_44_b0, blueEval_44_b1, blueEval_44_b2, blueEval_44_b3]; rfl
theorem cBlue_orbit_44 (p : ℝ) : cBlue (reps49 ⟨44, by decide⟩) p = bluePolyQ_44.eval (1 - p) :=
  cBlue_eq_of_cert (reps49 ⟨44, by decide⟩) blueBl_44 rfl bluePiv_44 blueR_44 blueNpiv_44 blueCfg_44 rawBlue_44 bluePolyQ_44 rfl rfl rfl blueEval_44 rfl p

end Optim.RamseyMultiplicity6
