import C89c.OrbitsData

namespace Optim.RamseyMultiplicity6

lemma stabMats_valid : checkStabTable stabMats = true := rfl

lemma trans0_valid : checkLayerTrans stabMats reps0 reps1 trans0 = true := rfl
lemma weights0_valid : checkLayerWeights w0 w1 trans0 = true := rfl

lemma trans1_valid : checkLayerTrans stabMats reps1 reps2 trans1 = true := rfl
lemma weights1_valid : checkLayerWeights w1 w2 trans1 = true := rfl

lemma trans2_valid : checkLayerTrans stabMats reps2 reps3 trans2 = true := rfl
lemma weights2_valid : checkLayerWeights w2 w3 trans2 = true := rfl

lemma trans3_valid : checkLayerTrans stabMats reps3 reps4 trans3 = true := rfl
lemma weights3_valid : checkLayerWeights w3 w4 trans3 = true := rfl

private lemma trans4_c0 :
    allPow2 (checkLayerRow stabMats reps4 reps5 trans4) 49 4 0 = true := rfl
private lemma trans4_c1 :
    allPow2 (checkLayerRow stabMats reps4 reps5 trans4) 49 4 16 = true := rfl
private lemma trans4_c2 :
    allPow2 (checkLayerRow stabMats reps4 reps5 trans4) 49 4 32 = true := rfl
private lemma trans4_c3 :
    allPow2 (checkLayerRow stabMats reps4 reps5 trans4) 49 4 48 = true := rfl

lemma trans4_valid : checkLayerTrans stabMats reps4 reps5 trans4 = true := by
  unfold checkLayerTrans
  change (((allPow2 (checkLayerRow stabMats reps4 reps5 trans4) 49 4 0 &&
            allPow2 (checkLayerRow stabMats reps4 reps5 trans4) 49 4 16) &&
           (allPow2 (checkLayerRow stabMats reps4 reps5 trans4) 49 4 32 &&
            allPow2 (checkLayerRow stabMats reps4 reps5 trans4) 49 4 48)) && true) = true
  rw [trans4_c0, trans4_c1, trans4_c2, trans4_c3]
  rfl

private lemma weights4_c0 :
    allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 0 = true := rfl
private lemma weights4_c1 :
    allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 16 = true := rfl
private lemma weights4_c2 :
    allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 32 = true := rfl
private lemma weights4_c3 :
    allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 48 = true := rfl
private lemma weights4_c4 :
    allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 64 = true := rfl
private lemma weights4_c5 :
    allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 80 = true := rfl
private lemma weights4_c6 :
    allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 96 = true := rfl
private lemma weights4_c7 :
    allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 112 = true := rfl

lemma weights4_valid : checkLayerWeights w4 w5 trans4 = true := by
  unfold checkLayerWeights
  change (((allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 0 &&
            allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 16) &&
           (allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 32 &&
            allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 48)) &&
          ((allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 64 &&
            allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 80) &&
           (allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 96 &&
            allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 112))) = true
  rw [weights4_c0, weights4_c1, weights4_c2, weights4_c3,
      weights4_c4, weights4_c5, weights4_c6, weights4_c7]
  rfl

lemma transS6_valid : checkS6Trans stabMats reps5 reps49 transS6 = true := rfl
lemma weightsS6_valid : checkS6Weights w5 w49 transS6 = true := rfl

/-- Exact 49-orbit collapse of any `Stab_{GL(4,2)}(1111) × S_6`-invariant sum over `(𝔽₂⁴)⁵`. -/
theorem sum_eq_weighted_orbits49 (F : (Fin 5 → Vec4) → ℝ)
    (hStab : ∀ M MinvT, isStabPair M MinvT = true →
      ∀ s, F (fun i => matMulVec M (s i)) = F s)
    (hPerm6 : ∀ σ : Equiv.Perm (Fin 6), ∀ s, F (act6 σ s) = F s) :
    ∑ s : Fin 5 → Vec4, F s = ∑ j : Fin 49, (w49 j : ℝ) * F (reps49 j) := by
  have hPerm5 : ∀ τ : Equiv.Perm (Fin 5), ∀ s, F (s ∘ τ) = F s := perm5_of_perm6 hPerm6
  let G4 := stepSum F
  let G3 := stepSum G4
  let G2 := stepSum G3
  let G1 := stepSum G2
  have hS4 := stepSum_stab hStab
  have hP4 := stepSum_perm hPerm5
  have hS3 := stepSum_stab hS4
  have hP3 := stepSum_perm hP4
  have hS2 := stepSum_stab hS3
  have hP2 := stepSum_perm hP3
  have hS1 := stepSum_stab hS2
  have hP1 := stepSum_perm hP2
  calc ∑ s : Fin 5 → Vec4, F s
      = stepSum G1 Fin.elim0 := sum_fin5_eq_iterStepSum F
    _ = ∑ i : Fin 1, (w0 i : ℝ) * stepSum G1 (reps0 i) := by
        simp [w0, reps0]
    _ = ∑ j : Fin 3, (w1 j : ℝ) * G1 (reps1 j) :=
        collapse_layer (by decide) (by decide) stabMats stabMats_valid reps0 w0 reps1 w1 trans0
          trans0_valid weights0_valid G1 hS1 hP1
    _ = ∑ j : Fin 8, (w2 j : ℝ) * G2 (reps2 j) :=
        collapse_layer (by decide) (by decide) stabMats stabMats_valid reps1 w1 reps2 w2 trans1
          trans1_valid weights1_valid G2 hS2 hP2
    _ = ∑ j : Fin 20, (w3 j : ℝ) * G3 (reps3 j) :=
        collapse_layer (by decide) (by decide) stabMats stabMats_valid reps2 w2 reps3 w3 trans2
          trans2_valid weights2_valid G3 hS3 hP3
    _ = ∑ j : Fin 49, (w4 j : ℝ) * G4 (reps4 j) :=
        collapse_layer (by decide) (by decide) stabMats stabMats_valid reps3 w3 reps4 w4 trans3
          trans3_valid weights3_valid G4 hS4 hP4
    _ = ∑ j : Fin 114, (w5 j : ℝ) * F (reps5 j) :=
        collapse_layer (by decide) (by decide) stabMats stabMats_valid reps4 w4 reps5 w5 trans4
          trans4_valid weights4_valid F hStab hPerm5
    _ = ∑ j : Fin 49, (w49 j : ℝ) * F (reps49 j) :=
        collapse_s6 (by decide) (by decide) stabMats stabMats_valid reps5 w5 reps49 w49 transS6
          transS6_valid weightsS6_valid F hStab hPerm6

end Optim.RamseyMultiplicity6
