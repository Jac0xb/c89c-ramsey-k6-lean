import C89c.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Optim.RamseyMultiplicity6

/-- 4-bit vector over `𝔽₂`, stored as 4 `Bool` fields for instant kernel reduction. -/
structure Vec4 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  deriving DecidableEq, Repr

namespace Vec4

def zero : Vec4 := ⟨false, false, false, false⟩
def all1 : Vec4 := ⟨true, true, true, true⟩
def e0 : Vec4 := ⟨true, false, false, false⟩
def e1 : Vec4 := ⟨false, true, false, false⟩
def e2 : Vec4 := ⟨false, false, true, false⟩
def e3 : Vec4 := ⟨false, false, false, true⟩

def xor (a b : Vec4) : Vec4 :=
  ⟨a.b0 ^^ b.b0, a.b1 ^^ b.b1, a.b2 ^^ b.b2, a.b3 ^^ b.b3⟩

def not (a : Vec4) : Vec4 :=
  ⟨!a.b0, !a.b1, !a.b2, !a.b3⟩

def dot (a b : Vec4) : Bool :=
  (a.b0 && b.b0) ^^ (a.b1 && b.b1) ^^ (a.b2 && b.b2) ^^ (a.b3 && b.b3)

def ofNat (n : ℕ) : Vec4 :=
  ⟨n % 2 == 1, (n / 2) % 2 == 1, (n / 4) % 2 == 1, (n / 8) % 2 == 1⟩

def toEquiv : Vec4 ≃ Bool × Bool × Bool × Bool where
  toFun v := (v.b0, v.b1, v.b2, v.b3)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv v := by cases v; rfl
  right_inv t := by rcases t with ⟨a, b, c, d⟩; rfl

instance : Fintype Vec4 := Fintype.ofEquiv _ toEquiv.symm

lemma card_eq : Fintype.card Vec4 = 16 := by
  rw [Fintype.card_congr toEquiv]
  decide

lemma xor_comm (a b : Vec4) : xor a b = xor b a := by
  cases a; cases b; simp [xor, Bool.xor_comm]

lemma xor_assoc (a b c : Vec4) : xor (xor a b) c = xor a (xor b c) := by
  cases a; cases b; cases c; simp [xor]

lemma xor_self (a : Vec4) : xor a a = zero := by
  cases a; simp [xor, zero]

lemma xor_zero (a : Vec4) : xor a zero = a := by
  cases a; simp [xor, zero]

lemma zero_xor (a : Vec4) : xor zero a = a := by
  cases a; simp [xor, zero]

lemma xor_all1 (a : Vec4) : xor all1 a = not a := by
  cases a; simp [xor, all1, not]

lemma not_eq_xor_all1 (a : Vec4) : not a = xor a all1 := by
  cases a; simp [xor, all1, not]

lemma dot_comm (a b : Vec4) : dot a b = dot b a := by
  cases a; cases b; simp [dot, Bool.and_comm]

lemma dot_zero_left (a : Vec4) : dot zero a = false := by
  cases a; simp [dot, zero]

lemma dot_zero_right (a : Vec4) : dot a zero = false := by
  cases a; simp [dot, zero]

lemma dot_xor_left (a b c : Vec4) : dot (xor a b) c = (dot a c ^^ dot b c) := by
  cases a; cases b; cases c
  simp only [dot, xor]
  decide +revert

lemma dot_xor_right (a b c : Vec4) : dot a (xor b c) = (dot a b ^^ dot a c) := by
  rw [dot_comm, dot_xor_left, dot_comm b a, dot_comm c a]

lemma eq_of_dot_basis {u v : Vec4}
    (h0 : dot u e0 = dot v e0) (h1 : dot u e1 = dot v e1)
    (h2 : dot u e2 = dot v e2) (h3 : dot u e3 = dot v e3) : u = v := by
  cases u; cases v
  simp only [dot, e0, e1, e2, e3, Bool.and_true, Bool.and_false,
    Bool.xor_false, Bool.false_xor] at h0 h1 h2 h3
  simp [h0, h1, h2, h3]

end Vec4

/-- 2-bit elliptic coordinate `e = (b8, b9) ∈ 𝔽₂²`. -/
abbrev Vec2 : Type := Bool × Bool

namespace Vec2

def zero : Vec2 := (false, false)

def xor (a b : Vec2) : Vec2 := (a.1 ^^ b.1, a.2 ^^ b.2)

def qEll (e : Vec2) : Bool := e.1 || e.2

lemma xor_comm (a b : Vec2) : xor a b = xor b a := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; simp [xor, Bool.xor_comm]

lemma xor_assoc (a b c : Vec2) : xor (xor a b) c = xor a (xor b c) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  simp [xor]

lemma xor_self (a : Vec2) : xor a a = zero := by
  rcases a with ⟨a1, a2⟩; simp [xor, zero]

lemma xor_zero (a : Vec2) : xor a zero = a := by
  rcases a with ⟨a1, a2⟩; simp [xor, zero]

lemma zero_xor (a : Vec2) : xor zero a = a := by
  rcases a with ⟨a1, a2⟩; simp [xor, zero]

end Vec2

/-- 10-bit vertex space `𝔽₂⁴ × 𝔽₂⁴ × 𝔽₂²` of cardinality `1024` in linear-in-`t` coordinates. -/
abbrev V10 : Type := Vec4 × Vec4 × Vec2

namespace V10

def zero : V10 := (Vec4.zero, Vec4.zero, Vec2.zero)

def xor (x y : V10) : V10 :=
  (Vec4.xor x.1 y.1, Vec4.xor x.2.1 y.2.1, Vec2.xor x.2.2 y.2.2)

lemma card_eq : Fintype.card V10 = 1024 := by
  simp only [V10, Fintype.card_prod, Vec4.card_eq, Fintype.card_bool]

lemma xor_comm (x y : V10) : xor x y = xor y x := by
  rcases x with ⟨s1, t1, e1⟩; rcases y with ⟨s2, t2, e2⟩
  simp [xor, Vec4.xor_comm, Vec2.xor_comm]

lemma xor_assoc (x y z : V10) : xor (xor x y) z = xor x (xor y z) := by
  rcases x with ⟨s1, t1, e1⟩; rcases y with ⟨s2, t2, e2⟩; rcases z with ⟨s3, t3, e3⟩
  simp [xor, Vec4.xor_assoc, Vec2.xor_assoc]

lemma xor_self (x : V10) : xor x x = zero := by
  rcases x with ⟨s, t, e⟩; simp [xor, zero, Vec4.xor_self, Vec2.xor_self]

lemma xor_zero (x : V10) : xor x zero = x := by
  rcases x with ⟨s, t, e⟩; simp [xor, zero, Vec4.xor_zero, Vec2.xor_zero]

lemma zero_xor (x : V10) : xor zero x = x := by
  rcases x with ⟨s, t, e⟩; simp [xor, zero, Vec4.zero_xor, Vec2.zero_xor]

lemma xor_cancel_right (x y c : V10) : xor (xor x c) (xor y c) = xor x y := by
  calc xor (xor x c) (xor y c)
      = xor (xor x c) (xor c y) := by rw [xor_comm y c]
    _ = xor x (xor c (xor c y)) := by rw [xor_assoc]
    _ = xor x (xor (xor c c) y) := by rw [← xor_assoc c c y]
    _ = xor x y := by rw [xor_self, zero_xor]

end V10

/-- Linear bit `L(s, t) = ⟨t, 1 ⊕ s⟩ ∈ 𝔽₂`. -/
def linBit (s t : Vec4) : Bool := Vec4.dot t (Vec4.not s)

/-- Elliptic quadratic form `Q(s, t, e) = L(s, t) ⊕ q_ell(e)` of `VO⁻(10, 2)`. -/
def quadForm (s t : Vec4) (e : Vec2) : Bool := (linBit s t) ^^ (Vec2.qEll e)

/-- The 32-element fractional edge-difference set `F ⊂ 𝔽₂¹⁰`. -/
def isFrac (s t : Vec4) (e : Vec2) : Bool :=
  (s == Vec4.zero && e.1 && !(linBit Vec4.zero t)) ||
  (s == Vec4.all1 && !e.1 && e.2)

/-- Cayley kernel `w_p : 𝔽₂¹⁰ → ℝ` of the `VO⁻(10, 2)` + 32-cut witness. -/
def vo10Kernel (p : ℝ) (z : V10) : ℝ :=
  if isFrac z.1 z.2.1 z.2.2 then p
  else if quadForm z.1 z.2.1 z.2.2 then 1 else 0

/-- Symmetric step graphon `W_p(x, y) = w_p(x ⊕ y)` on `V10` (`|V10| = 1024`). -/
def vo10Graphon (p : ℝ) (x y : V10) : ℝ :=
  vo10Kernel p (V10.xor x y)

lemma isFrac_imp_quadForm (s t : Vec4) (e : Vec2) :
    isFrac s t e = true → quadForm s t e = true := by
  intro h
  rcases e with ⟨b8, b9⟩
  simp only [isFrac, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  rcases h with ⟨⟨rfl, rfl⟩, hL⟩ | ⟨⟨rfl, hb8⟩, rfl⟩
  · simp [quadForm, Vec2.qEll, hL]
  · simp [quadForm, Vec2.qEll, linBit, Vec4.not, Vec4.all1, Vec4.dot]

lemma vo10Graphon_symm (p : ℝ) (x y : V10) : vo10Graphon p x y = vo10Graphon p y x := by
  simp [vo10Graphon, V10.xor_comm]

lemma vo10Graphon_nonneg {p : ℝ} (hp0 : 0 ≤ p) (x y : V10) : 0 ≤ vo10Graphon p x y := by
  unfold vo10Graphon vo10Kernel
  split_ifs <;> linarith

lemma vo10Graphon_le_one {p : ℝ} (hp1 : p ≤ 1) (x y : V10) : vo10Graphon p x y ≤ 1 := by
  unfold vo10Graphon vo10Kernel
  split_ifs <;> linarith

/-- Prepend a fixed vertex-0 value `z` to a 5-tuple `f : Fin 5 → α`. -/
def ext0 {α : Type*} (z : α) (f : Fin 5 → α) : Fin 6 → α :=
  Fin.cons z f

/-- Product of `f(x_a ⊕ x_b)` over all 15 unordered pairs `0 ≤ a < b ≤ 5`. -/
def edgeProd (f : V10 → ℝ) (x : Fin 6 → V10) : ℝ :=
  ∏ p : Edge 6, f (V10.xor (x p.1.1) (x p.1.2))

/-- RED weight contribution `C_red(s)(p)` summed over `(e, t) ∈ (𝔽₂²)⁵ × (𝔽₂⁴)⁵`. -/
def cRed (s : Fin 5 → Vec4) (p : ℝ) : ℝ :=
  ∑ e : Fin 5 → Vec2, ∑ t : Fin 5 → Vec4,
    edgeProd (vo10Kernel p)
      (fun i => (ext0 Vec4.zero s i, ext0 Vec4.zero t i, ext0 Vec2.zero e i))

/-- BLUE weight contribution `C_blue(s)(p)` summed over `(e, t) ∈ (𝔽₂²)⁵ × (𝔽₂⁴)⁵`. -/
def cBlue (s : Fin 5 → Vec4) (p : ℝ) : ℝ :=
  ∑ e : Fin 5 → Vec2, ∑ t : Fin 5 → Vec4,
    edgeProd (fun z => 1 - vo10Kernel p z)
      (fun i => (ext0 Vec4.zero s i, ext0 Vec4.zero t i, ext0 Vec2.zero e i))

private lemma edgeProd_translate (g : V10 → ℝ) (x : Fin 6 → V10) (c : V10) :
    edgeProd g (fun i => V10.xor (x i) c) = edgeProd g x := by
  unfold edgeProd
  apply Finset.prod_congr rfl
  intro p _
  rw [V10.xor_cancel_right]

private lemma edgeProd_perm (g : V10 → ℝ) (x : Fin 6 → V10) (σ : Equiv.Perm (Fin 6)) :
    edgeProd g (x ∘ σ) = edgeProd g x := by
  unfold edgeProd
  -- Induce an involution/bijection on Edge 6 via unordered pairs {σ a, σ b}
  let mapEdge : Edge 6 → Edge 6 := fun p =>
    if h : σ p.1.1 < σ p.1.2 then ⟨(σ p.1.1, σ p.1.2), h⟩
    else ⟨(σ p.1.2, σ p.1.1), lt_of_le_of_ne (le_of_not_gt h)
      (fun heq => ne_of_lt p.2 (σ.injective heq.symm))⟩
  let invEdge : Edge 6 → Edge 6 := fun p =>
    if h : σ.symm p.1.1 < σ.symm p.1.2 then ⟨(σ.symm p.1.1, σ.symm p.1.2), h⟩
    else ⟨(σ.symm p.1.2, σ.symm p.1.1), lt_of_le_of_ne (le_of_not_gt h)
      (fun heq => ne_of_lt p.2 (σ.symm.injective heq.symm))⟩
  let eEdge : Edge 6 ≃ Edge 6 :=
    { toFun := mapEdge
      invFun := invEdge
      left_inv := by
        intro p
        apply Subtype.ext
        by_cases h : σ p.1.1 < σ p.1.2
        · simp only [mapEdge, h, ↓reduceDIte, invEdge, Equiv.symm_apply_apply, p.2]
        · have h2 : ¬ p.1.2 < p.1.1 := not_lt_of_gt p.2
          simp only [mapEdge, h, ↓reduceDIte, invEdge, Equiv.symm_apply_apply, h2]
      right_inv := by
        intro p
        apply Subtype.ext
        by_cases h : σ.symm p.1.1 < σ.symm p.1.2
        · simp only [invEdge, h, ↓reduceDIte, mapEdge, Equiv.apply_symm_apply, p.2]
        · have h2 : ¬ p.1.2 < p.1.1 := not_lt_of_gt p.2
          simp only [invEdge, h, ↓reduceDIte, mapEdge, Equiv.apply_symm_apply, h2] }
  refine Fintype.prod_equiv eEdge _ _ ?_
  intro p
  simp only [eEdge, Equiv.coe_fn_mk, mapEdge, Function.comp_apply]
  split_ifs with h
  · rfl
  · rw [V10.xor_comm]

private lemma sum_edgeProd_eq_1024 (g : V10 → ℝ) :
    ∑ x : Fin 6 → V10, edgeProd g x =
      (1024 : ℝ) * ∑ s : Fin 5 → Vec4, ∑ e : Fin 5 → Vec2, ∑ t : Fin 5 → Vec4,
        edgeProd g (fun i => (ext0 Vec4.zero s i, ext0 Vec4.zero t i, ext0 Vec2.zero e i)) := by
  let split6 : (Fin 6 → V10) ≃ V10 × (Fin 5 → V10) :=
    { toFun := fun x => (x 0, fun i => V10.xor (x i.succ) (x 0))
      invFun := fun p => Fin.cons p.1 (fun i => V10.xor (p.2 i) p.1)
      left_inv := by
        intro x
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          simp [V10.xor_assoc, V10.xor_self, V10.xor_zero]
      right_inv := by
        rintro ⟨c, y⟩
        apply Prod.ext
        · simp
        · funext j
          simp [V10.xor_assoc, V10.xor_self, V10.xor_zero] }
  have h1 : ∑ x : Fin 6 → V10, edgeProd g x =
      ∑ p : V10 × (Fin 5 → V10), edgeProd g (ext0 V10.zero p.2) := by
    refine Fintype.sum_equiv split6 _ _ ?_
    intro x
    have hx : x = fun i => V10.xor (ext0 V10.zero (split6 x).2 i) (x 0) := by
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [ext0, V10.zero_xor]
      · intro j
        simp [ext0, split6, V10.xor_assoc, V10.xor_self, V10.xor_zero]
    conv_lhs => rw [hx]
    exact edgeProd_translate g _ _
  rw [h1, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, V10.card_eq, nsmul_eq_mul]
  norm_num
  -- Split Fin 5 → V10 into (Fin 5 → Vec4) × (Fin 5 → Vec2) × (Fin 5 → Vec4)
  let splitSTE : (Fin 5 → V10) ≃ (Fin 5 → Vec4) × (Fin 5 → Vec2) × (Fin 5 → Vec4) :=
    { toFun := fun y => (fun i => (y i).1, fun i => (y i).2.2, fun i => (y i).2.1)
      invFun := fun p i => (p.1 i, p.2.2 i, p.2.1 i)
      left_inv := fun y => by funext i; rfl
      right_inv := fun ⟨s, e, t⟩ => rfl }
  have hsplit :
      ∑ y : Fin 5 → V10, edgeProd g (ext0 V10.zero y) =
      ∑ s : Fin 5 → Vec4, ∑ e : Fin 5 → Vec2, ∑ t : Fin 5 → Vec4,
        edgeProd g (fun i => (ext0 Vec4.zero s i, ext0 Vec4.zero t i, ext0 Vec2.zero e i)) := by
    rw [Fintype.sum_equiv splitSTE _ (fun p =>
      edgeProd g (fun i => (ext0 Vec4.zero p.1 i, ext0 Vec4.zero p.2.2 i, ext0 Vec2.zero p.2.1 i)))]
    · simp only [Fintype.sum_prod_type]
    · intro y
      have hfun : ext0 V10.zero y = fun i =>
          (ext0 Vec4.zero (splitSTE y).1 i, ext0 Vec4.zero (splitSTE y).2.2 i,
           ext0 Vec2.zero (splitSTE y).2.1 i) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j; rfl
      rw [hfun]
  rw [hsplit]

theorem tMonoK6_vo10Graphon_eq_sum (p : ℝ) :
    tMonoK6 (vo10Graphon p) =
      (1 / (2 : ℝ) ^ 50) * ∑ s : Fin 5 → Vec4, (cRed s p + cBlue s p) := by
  unfold tMonoK6
  rw [V10.card_eq, Finset.sum_add_distrib]
  have hred : ∑ x : Fin 6 → V10, ∏ q : Edge 6, vo10Graphon p (x q.1.1) (x q.1.2) =
      (1024 : ℝ) * ∑ s : Fin 5 → Vec4, cRed s p := sum_edgeProd_eq_1024 (vo10Kernel p)
  have hblue : ∑ x : Fin 6 → V10, ∏ q : Edge 6, (1 - vo10Graphon p (x q.1.1) (x q.1.2)) =
      (1024 : ℝ) * ∑ s : Fin 5 → Vec4, cBlue s p :=
    sum_edgeProd_eq_1024 (fun z => 1 - vo10Kernel p z)
  rw [hred, hblue, ← mul_add, ← Finset.sum_add_distrib]
  ring

/-! ### Symmetry 1: `Stab_{GL(4,2)}(1111)` invariance -/

/-- A `4 × 4` binary matrix represented by its 4 column vectors. -/
structure Mat4 where
  c0 : Vec4
  c1 : Vec4
  c2 : Vec4
  c3 : Vec4
  deriving DecidableEq, Repr

/-- Matrix-vector multiplication `M * v` over `𝔽₂⁴`. -/
def matMulVec (M : Mat4) (v : Vec4) : Vec4 :=
  Vec4.xor
    (Vec4.xor (if v.b0 then M.c0 else Vec4.zero) (if v.b1 then M.c1 else Vec4.zero))
    (Vec4.xor (if v.b2 then M.c2 else Vec4.zero) (if v.b3 then M.c3 else Vec4.zero))

/-- Check that `(M, MinvT)` lies in `Stab_{GL(4,2)}(1111)` with dual inverse-transpose `MinvT`. -/
def isStabPair (M MinvT : Mat4) : Bool :=
  (matMulVec M Vec4.all1 == Vec4.all1) &&
  (Vec4.dot M.c0 MinvT.c0 == true)  && (Vec4.dot M.c0 MinvT.c1 == false) &&
  (Vec4.dot M.c0 MinvT.c2 == false) && (Vec4.dot M.c0 MinvT.c3 == false) &&
  (Vec4.dot M.c1 MinvT.c0 == false) && (Vec4.dot M.c1 MinvT.c1 == true)  &&
  (Vec4.dot M.c1 MinvT.c2 == false) && (Vec4.dot M.c1 MinvT.c3 == false) &&
  (Vec4.dot M.c2 MinvT.c0 == false) && (Vec4.dot M.c2 MinvT.c1 == false) &&
  (Vec4.dot M.c2 MinvT.c2 == true)  && (Vec4.dot M.c2 MinvT.c3 == false) &&
  (Vec4.dot M.c3 MinvT.c0 == false) && (Vec4.dot M.c3 MinvT.c1 == false) &&
  (Vec4.dot M.c3 MinvT.c2 == false) && (Vec4.dot M.c3 MinvT.c3 == true)

lemma matMulVec_zero (M : Mat4) : matMulVec M Vec4.zero = Vec4.zero := by
  simp [matMulVec, Vec4.zero, Vec4.xor]

lemma matMulVec_xor (M : Mat4) (u v : Vec4) :
    matMulVec M (Vec4.xor u v) = Vec4.xor (matMulVec M u) (matMulVec M v) := by
  rcases u with ⟨u0, u1, u2, u3⟩
  rcases v with ⟨v0, v1, v2, v3⟩
  have hbit : ∀ (a b : Bool) (c : Vec4),
      (if a ^^ b then c else Vec4.zero) =
        Vec4.xor (if a then c else Vec4.zero) (if b then c else Vec4.zero) := by
    intro a b c
    cases a <;> cases b <;> simp [Vec4.xor_zero, Vec4.zero_xor, Vec4.xor_self]
  have hcomm4 : ∀ a b c d : Vec4,
      Vec4.xor (Vec4.xor a b) (Vec4.xor c d) = Vec4.xor (Vec4.xor a c) (Vec4.xor b d) := by
    intro a b c d; cases a; cases b; cases c; cases d
    simp only [Vec4.xor, Vec4.mk.injEq]
    decide +revert
  have hxor_mk : Vec4.xor ⟨u0, u1, u2, u3⟩ ⟨v0, v1, v2, v3⟩ =
      ⟨u0 ^^ v0, u1 ^^ v1, u2 ^^ v2, u3 ^^ v3⟩ := rfl
  rw [hxor_mk]
  simp only [matMulVec]
  rw [hbit u0 v0 M.c0, hbit u1 v1 M.c1, hbit u2 v2 M.c2, hbit u3 v3 M.c3,
    hcomm4 (if u0 then M.c0 else Vec4.zero), hcomm4 (if u2 then M.c2 else Vec4.zero),
    hcomm4]

lemma isStabPair_all1 {M MinvT : Mat4} (h : isStabPair M MinvT = true) :
    matMulVec M Vec4.all1 = Vec4.all1 := by
  simp only [isStabPair, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1

private lemma dot_bool_expand (u0 u1 u2 u3 v0 v1 v2 v3 : Bool) :
    (((v0 && (u0 && true ^^ u1 && false ^^ (u2 && false ^^ u3 && false))) ^^
      (v1 && (u0 && false ^^ u1 && true ^^ (u2 && false ^^ u3 && false)))) ^^
     ((v2 && (u0 && false ^^ u1 && false ^^ (u2 && true ^^ u3 && false))) ^^
      (v3 && (u0 && false ^^ u1 && false ^^ (u2 && false ^^ u3 && true))))) =
    ((u0 && v0) ^^ (u1 && v1) ^^ (u2 && v2) ^^ (u3 && v3)) := by
  decide +revert

lemma isStabPair_dot {M MinvT : Mat4} (h : isStabPair M MinvT = true) (u v : Vec4) :
    Vec4.dot (matMulVec M u) (matMulVec MinvT v) = Vec4.dot u v := by
  simp only [isStabPair, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h00⟩, h01⟩, h02⟩, h03⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h20⟩, h21⟩, h22⟩, h23⟩, h30⟩, h31⟩, h32⟩, h33⟩
  have hdl : ∀ (a : Bool) (x y : Vec4),
      Vec4.dot (if a then x else Vec4.zero) y = (a && Vec4.dot x y) := by
    intro a x y; cases a <;> simp [Vec4.dot_zero_left]
  have hdr : ∀ (a : Bool) (x y : Vec4),
      Vec4.dot x (if a then y else Vec4.zero) = (a && Vec4.dot x y) := by
    intro a x y; cases a <;> simp [Vec4.dot_zero_right]
  rcases u with ⟨u0, u1, u2, u3⟩
  rcases v with ⟨v0, v1, v2, v3⟩
  simp only [matMulVec, Vec4.dot_xor_left, Vec4.dot_xor_right, hdl, hdr,
    h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
  unfold Vec4.dot
  exact dot_bool_expand u0 u1 u2 u3 v0 v1 v2 v3

lemma isStabPair_injective_left {M MinvT : Mat4} (h : isStabPair M MinvT = true) :
    Function.Injective (matMulVec M) := by
  intro u v huv
  apply Vec4.eq_of_dot_basis
  · rw [← isStabPair_dot h u Vec4.e0, huv, isStabPair_dot h v Vec4.e0]
  · rw [← isStabPair_dot h u Vec4.e1, huv, isStabPair_dot h v Vec4.e1]
  · rw [← isStabPair_dot h u Vec4.e2, huv, isStabPair_dot h v Vec4.e2]
  · rw [← isStabPair_dot h u Vec4.e3, huv, isStabPair_dot h v Vec4.e3]

lemma isStabPair_injective_right {M MinvT : Mat4} (h : isStabPair M MinvT = true) :
    Function.Injective (matMulVec MinvT) := by
  intro u v huv
  apply Vec4.eq_of_dot_basis
  · rw [Vec4.dot_comm u, Vec4.dot_comm v, ← isStabPair_dot h Vec4.e0 u, huv,
      isStabPair_dot h Vec4.e0 v]
  · rw [Vec4.dot_comm u, Vec4.dot_comm v, ← isStabPair_dot h Vec4.e1 u, huv,
      isStabPair_dot h Vec4.e1 v]
  · rw [Vec4.dot_comm u, Vec4.dot_comm v, ← isStabPair_dot h Vec4.e2 u, huv,
      isStabPair_dot h Vec4.e2 v]
  · rw [Vec4.dot_comm u, Vec4.dot_comm v, ← isStabPair_dot h Vec4.e3 u, huv,
      isStabPair_dot h Vec4.e3 v]

lemma isStabPair_bijective_left {M MinvT : Mat4} (h : isStabPair M MinvT = true) :
    Function.Bijective (matMulVec M) :=
  (Finite.injective_iff_bijective).mp (isStabPair_injective_left h)

lemma isStabPair_bijective_right {M MinvT : Mat4} (h : isStabPair M MinvT = true) :
    Function.Bijective (matMulVec MinvT) :=
  (Finite.injective_iff_bijective).mp (isStabPair_injective_right h)

lemma isStabPair_linBit {M MinvT : Mat4} (h : isStabPair M MinvT = true) (s t : Vec4) :
    linBit (matMulVec M s) (matMulVec MinvT t) = linBit s t := by
  unfold linBit
  rw [Vec4.not_eq_xor_all1, ← isStabPair_all1 h, ← matMulVec_xor,
    Vec4.dot_comm, isStabPair_dot h, Vec4.dot_comm, ← Vec4.not_eq_xor_all1]

lemma isStabPair_vo10Kernel {M MinvT : Mat4} (h : isStabPair M MinvT = true)
    (p : ℝ) (s t : Vec4) (e : Vec2) :
    vo10Kernel p (matMulVec M s, matMulVec MinvT t, e) = vo10Kernel p (s, t, e) := by
  have h0 : (matMulVec M s == Vec4.zero) = (s == Vec4.zero) := by
    have hiff : matMulVec M s = Vec4.zero ↔ s = Vec4.zero := by
      conv_lhs => rw [← matMulVec_zero M]
      exact (isStabPair_injective_left h).eq_iff
    simp [hiff]
  have h1 : (matMulVec M s == Vec4.all1) = (s == Vec4.all1) := by
    have hiff : matMulVec M s = Vec4.all1 ↔ s = Vec4.all1 := by
      conv_lhs => rw [← isStabPair_all1 h]
      exact (isStabPair_injective_left h).eq_iff
    simp [hiff]
  have hL0 : linBit Vec4.zero (matMulVec MinvT t) = linBit Vec4.zero t := by
    conv_lhs => rw [← matMulVec_zero M]
    exact isStabPair_linBit h Vec4.zero t
  unfold vo10Kernel isFrac quadForm
  rw [h0, h1, hL0, isStabPair_linBit h]

private lemma sum_stab_generic (f : V10 → ℝ) {M MinvT : Mat4} (h : isStabPair M MinvT = true)
    (hf : ∀ s t e, f (matMulVec M s, matMulVec MinvT t, e) = f (s, t, e))
    (s : Fin 5 → Vec4) :
    ∑ e : Fin 5 → Vec2, ∑ t : Fin 5 → Vec4,
      edgeProd f (fun i => (ext0 Vec4.zero (fun j => matMulVec M (s j)) i,
                            ext0 Vec4.zero t i, ext0 Vec2.zero e i)) =
    ∑ e : Fin 5 → Vec2, ∑ t : Fin 5 → Vec4,
      edgeProd f (fun i => (ext0 Vec4.zero s i, ext0 Vec4.zero t i, ext0 Vec2.zero e i)) := by
  let eT : Vec4 ≃ Vec4 := Equiv.ofBijective (matMulVec MinvT) (isStabPair_bijective_right h)
  let eT5 : (Fin 5 → Vec4) ≃ (Fin 5 → Vec4) := Equiv.arrowCongr (Equiv.refl (Fin 5)) eT
  apply Finset.sum_congr rfl
  intro e _
  symm
  refine Fintype.sum_equiv eT5 _ _ ?_
  intro t
  unfold edgeProd
  apply Finset.prod_congr rfl
  intro q _
  have hs : ∀ i : Fin 6, ext0 Vec4.zero (fun j => matMulVec M (s j)) i =
      matMulVec M (ext0 Vec4.zero s i) := by
    intro i; refine Fin.cases ?_ ?_ i
    · simp [ext0, matMulVec_zero]
    · intro j; rfl
  have ht : ∀ i : Fin 6, ext0 Vec4.zero (eT5 t) i = matMulVec MinvT (ext0 Vec4.zero t i) := by
    intro i; refine Fin.cases ?_ ?_ i
    · simp [ext0, matMulVec_zero]
    · intro j; rfl
  simp only [V10.xor, hs, ht, ← matMulVec_xor]
  exact (hf _ _ _).symm

theorem cRed_map_stab {M MinvT : Mat4} (h : isStabPair M MinvT = true)
    (s : Fin 5 → Vec4) (p : ℝ) :
    cRed (fun i => matMulVec M (s i)) p = cRed s p :=
  sum_stab_generic (vo10Kernel p) h (fun s t e => isStabPair_vo10Kernel h p s t e) s

theorem cBlue_map_stab {M MinvT : Mat4} (h : isStabPair M MinvT = true)
    (s : Fin 5 → Vec4) (p : ℝ) :
    cBlue (fun i => matMulVec M (s i)) p = cBlue s p :=
  sum_stab_generic (fun z => 1 - vo10Kernel p z) h
    (fun s t e => by simp [isStabPair_vo10Kernel h p s t e]) s

/-! ### Symmetry 2: `S_6` vertex permutation + translation invariance -/

/-- Action of a permutation `σ ∈ S_6` on `s : Fin 5 → Vec4`, re-translating vertex `0` to `0`. -/
def act6 (σ : Equiv.Perm (Fin 6)) (s : Fin 5 → Vec4) : Fin 5 → Vec4 :=
  fun j => Vec4.xor (ext0 Vec4.zero s (σ j.succ)) (ext0 Vec4.zero s (σ 0))

private lemma sum64_generic (g : V10 → ℝ) (s : Fin 5 → Vec4) :
    (64 : ℝ) * ∑ e : Fin 5 → Vec2, ∑ t : Fin 5 → Vec4,
      edgeProd g (fun i => (ext0 Vec4.zero s i, ext0 Vec4.zero t i, ext0 Vec2.zero e i)) =
    ∑ e6 : Fin 6 → Vec2, ∑ t6 : Fin 6 → Vec4,
      edgeProd g (fun i => (ext0 Vec4.zero s i, t6 i, e6 i)) := by
  let splitT : (Fin 6 → Vec4) ≃ Vec4 × (Fin 5 → Vec4) :=
    { toFun := fun t6 => (t6 0, fun j => Vec4.xor (t6 j.succ) (t6 0))
      invFun := fun p => Fin.cons p.1 (fun j => Vec4.xor (p.2 j) p.1)
      left_inv := fun t6 => by
        funext i; refine Fin.cases (by simp) (fun j => by
          simp [Vec4.xor_assoc, Vec4.xor_self, Vec4.xor_zero]) i
      right_inv := fun ⟨c, t⟩ => by
        apply Prod.ext
        · simp
        · funext j; simp [Vec4.xor_assoc, Vec4.xor_self, Vec4.xor_zero] }
  let splitE : (Fin 6 → Vec2) ≃ Vec2 × (Fin 5 → Vec2) :=
    { toFun := fun e6 => (e6 0, fun j => Vec2.xor (e6 j.succ) (e6 0))
      invFun := fun p => Fin.cons p.1 (fun j => Vec2.xor (p.2 j) p.1)
      left_inv := fun e6 => by
        funext i; refine Fin.cases (by simp) (fun j => by
          simp [Vec2.xor_assoc, Vec2.xor_self, Vec2.xor_zero]) i
      right_inv := fun ⟨c, e⟩ => by
        apply Prod.ext
        · simp
        · funext j; simp [Vec2.xor_assoc, Vec2.xor_self, Vec2.xor_zero] }
  symm
  rw [Fintype.sum_equiv splitE _ (fun pe => ∑ t6 : Fin 6 → Vec4,
    edgeProd g (fun i => (ext0 Vec4.zero s i, t6 i, ext0 Vec2.zero pe.2 i)))]
  · simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ e : Fin 5 → Vec2,
        ∑ t6 : Fin 6 → Vec4,
          edgeProd g (fun i => (ext0 Vec4.zero s i, t6 i, ext0 Vec2.zero e i)) =
        (16 : ℝ) * ∑ t : Fin 5 → Vec4,
          edgeProd g (fun i => (ext0 Vec4.zero s i, ext0 Vec4.zero t i, ext0 Vec2.zero e i)) := by
      intro e
      rw [Fintype.sum_equiv splitT _ (fun pt =>
        edgeProd g (fun i => (ext0 Vec4.zero s i, ext0 Vec4.zero pt.2 i, ext0 Vec2.zero e i)))]
      · rw [Fintype.sum_prod_type]
        dsimp only
        rw [Finset.sum_const, Finset.card_univ, Vec4.card_eq, nsmul_eq_mul]
        norm_num
      · intro t6
        have ht : (fun i => (ext0 Vec4.zero s i, t6 i, ext0 Vec2.zero e i)) =
            fun i => V10.xor (ext0 Vec4.zero s i, ext0 Vec4.zero (splitT t6).2 i,
              ext0 Vec2.zero e i) (Vec4.zero, t6 0, Vec2.zero) := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [ext0, V10.xor, Vec4.xor_zero, Vec4.zero_xor, Vec2.xor_zero]
          · intro j
            simp [ext0, splitT, V10.xor, Vec4.xor_zero, Vec2.xor_zero,
              Vec4.xor_assoc, Vec4.xor_self]
        conv_lhs => rw [ht]
        exact edgeProd_translate g _ _
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Finset.sum_const, Finset.card_univ,
      Fintype.card_bool, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    ring
  · intro e6
    apply Finset.sum_congr rfl
    intro t6 _
    have he : (fun i => (ext0 Vec4.zero s i, t6 i, e6 i)) =
        fun i => V10.xor (ext0 Vec4.zero s i, t6 i, ext0 Vec2.zero (splitE e6).2 i)
          (Vec4.zero, Vec4.zero, e6 0) := by
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [ext0, V10.xor, Vec4.xor_zero, Vec2.zero_xor]
      · intro j
        simp [ext0, splitE, V10.xor, Vec4.xor_zero, Vec2.xor_assoc, Vec2.xor_self, Vec2.xor_zero]
    conv_lhs => rw [he]
    exact edgeProd_translate g _ _

private lemma sum_perm6_generic (g : V10 → ℝ) (σ : Equiv.Perm (Fin 6)) (s : Fin 5 → Vec4) :
    ∑ e : Fin 5 → Vec2, ∑ t : Fin 5 → Vec4,
      edgeProd g (fun i => (ext0 Vec4.zero (act6 σ s) i, ext0 Vec4.zero t i, ext0 Vec2.zero e i)) =
    ∑ e : Fin 5 → Vec2, ∑ t : Fin 5 → Vec4,
      edgeProd g (fun i => (ext0 Vec4.zero s i, ext0 Vec4.zero t i, ext0 Vec2.zero e i)) := by
  have h64 : (64 : ℝ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h64
  rw [sum64_generic, sum64_generic]
  have hs6 : ∀ i : Fin 6,
      ext0 Vec4.zero (act6 σ s) i =
        Vec4.xor (ext0 Vec4.zero s (σ i)) (ext0 Vec4.zero s (σ 0)) := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp [ext0, Vec4.xor_self]
    · intro j
      rfl
  let permE : (Fin 6 → Vec2) ≃ (Fin 6 → Vec2) := Equiv.arrowCongr σ (Equiv.refl Vec2)
  let permT : (Fin 6 → Vec4) ≃ (Fin 6 → Vec4) := Equiv.arrowCongr σ (Equiv.refl Vec4)
  refine Fintype.sum_equiv permE _ _ ?_
  intro e6
  refine Fintype.sum_equiv permT _ _ ?_
  intro t6
  have htrans : (fun i => (ext0 Vec4.zero (act6 σ s) i, t6 i, e6 i)) =
      fun i => V10.xor ((fun k => (ext0 Vec4.zero s k, permT t6 k, permE e6 k)) (σ i))
        (ext0 Vec4.zero s (σ 0), Vec4.zero, Vec2.zero) := by
    funext i
    simp [hs6, V10.xor, Vec4.xor_zero, Vec2.xor_zero, permT, permE]
  rw [htrans, edgeProd_translate]
  exact edgeProd_perm g (fun k => (ext0 Vec4.zero s k, permT t6 k, permE e6 k)) σ

theorem cRed_perm6 (σ : Equiv.Perm (Fin 6)) (s : Fin 5 → Vec4) (p : ℝ) :
    cRed (act6 σ s) p = cRed s p :=
  sum_perm6_generic (vo10Kernel p) σ s

theorem cBlue_perm6 (σ : Equiv.Perm (Fin 6)) (s : Fin 5 → Vec4) (p : ℝ) :
    cBlue (act6 σ s) p = cBlue s p :=
  sum_perm6_generic (fun z => 1 - vo10Kernel p z) σ s

end Optim.RamseyMultiplicity6
