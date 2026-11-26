import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.Fintype.BigOperators

namespace Optim.RamseyMultiplicity6

/-- Ordered pairs `(a, b)` of vertices in `Fin n` with `a < b`, indexing the edges of `K_n`. -/
abbrev Edge (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- Number of monochromatic `K_6` subsets (either a 6-clique in `G` or a 6-clique in `Gᶜ`)
in a finite simple graph `G` on `Fin n`. -/
noncomputable def monoK6Count {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact ((Finset.univ.powersetCard 6).filter (fun S : Finset (Fin n) =>
    G.IsClique (S : Set (Fin n)) ∨ Gᶜ.IsClique (S : Set (Fin n)))).card

/-- Minimum number of monochromatic `K_6` subsets over all simple graphs on `Fin n`. -/
noncomputable def minMonoK6 (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ G : SimpleGraph (Fin n), monoK6Count G = k}

/-- Minimum monochromatic `K_6` density over all simple graphs on `Fin n`. -/
noncomputable def minMonoK6Density (n : ℕ) : ℝ :=
  (minMonoK6 n : ℝ) / (Nat.choose n 6 : ℝ)

/-- Terence Tao's Ramsey multiplicity constant `C_89c` for `K_6`: the asymptotic minimum
monochromatic `K_6` density of a 2-coloring of `K_n`. -/
noncomputable def C89c : ℝ :=
  Filter.liminf minMonoK6Density Filter.atTop

/-- Monochromatic `K_6` homomorphism density `t_mono(K_6, W)` of a finite step graphon
`W : V → V → ℝ` on a finite vertex-block type `V`. -/
noncomputable def tMonoK6 {V : Type*} [Fintype V] (W : V → V → ℝ) : ℝ :=
  (1 / (Fintype.card V : ℝ) ^ 6) *
    ∑ x : Fin 6 → V,
      (∏ p : Edge 6, W (x p.1.1) (x p.1.2) +
       ∏ p : Edge 6, (1 - W (x p.1.1) (x p.1.2)))

end Optim.RamseyMultiplicity6
