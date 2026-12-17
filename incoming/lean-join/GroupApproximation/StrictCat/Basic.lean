import GroupApproximation.StrictCat.Cat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# From chain complexes with a basis to strict infinity-categories

The mathematics is R. Steiner's, *Omega-categories and chain complexes*, arXiv:math/0403237,
sections 2 and 3: augmented directed complexes with a basis (2.2, 3.1), the category `νK` of such a
complex (2.6, 2.8), atoms (3.2) and unital, strongly loop-free bases (3.4, 3.6).

* `DirCx.cat`: the arrows of `νK` form a strict infinity-category.
* `DirCx.hasDim_iff`: the dimension of an arrow is the highest dimension in which it is not zero.
* `DirCx.nonUnital`: if the basis is good, there are no identities.
* `DirCx.IsAtom.unique`: an atom is determined by its basis element.
* `DirCx.Incl.nuMap`: the inclusion of a subcomplex gives a functor, and atoms go to atoms.
-/

open CategoryTheory

namespace Simpson

/-- A finite augmented directed complex with a basis. `bd true b a`, `bd false b a` say how often
`a` occurs in the target and in the source half of the boundary of `b`. -/
structure DirCx where
  B : Type
  [fin : Fintype B]
  [dec : DecidableEq B]
  dim : B → ℕ
  bd : Bool → B → B → ℕ
  bd_dim : ∀ e b a, bd e b a ≠ 0 → dim a + 1 = dim b
  bd_disj : ∀ b a, bd false b a = 0 ∨ bd true b a = 0
  bd_bd : ∀ c a, ∑ b, ((bd true c b : ℤ) - bd false c b) * ((bd true b a : ℤ) - bd false b a) = 0
  aug : ∀ b, dim b = 1 → ∑ a, bd true b a = ∑ a, bd false b a

attribute [instance] DirCx.fin DirCx.dec

namespace DirCx

variable {K : DirCx}

/-- The boundary, as an integer matrix. -/
def d (K : DirCx) (b a : K.B) : ℤ := (K.bd true b a : ℤ) - K.bd false b a

theorem d_eq_zero {b a : K.B} (h : K.dim a + 1 ≠ K.dim b) : K.d b a = 0 := by
  have h₁ : K.bd true b a = 0 := Classical.byContradiction fun h' => h (K.bd_dim _ _ _ h')
  have h₂ : K.bd false b a = 0 := Classical.byContradiction fun h' => h (K.bd_dim _ _ _ h')
  simp [d, h₁, h₂]

/-- The arrows of the category of a complex (Steiner, 2.8). `x false`, `x true` are the source and
the target halves in all dimensions at once. -/
@[ext] structure Cell (K : DirCx) where
  x : Bool → K.B → ℕ
  aug : ∀ e, ∑ b with K.dim b = 0, x e b = 1
  bdry : ∀ e a, ∑ b, (x e b : ℤ) * K.d b a = (x true a : ℤ) - x false a

theorem cell_eq {x y : K.Cell} (h : ∀ b, x.x true b = y.x true b ∧ x.x false b = y.x false b) :
    x = y := by
  refine Cell.ext (funext fun e => funext fun b => ?_)
  cases e
  · exact (h b).2
  · exact (h b).1

/-- Only the dimension above `a` counts in the boundary at `a`. -/
theorem sum_congr_dim (a : K.B) (f g : K.B → ℕ) (h : ∀ b, K.dim b = K.dim a + 1 → f b = g b) :
    ∑ b, (f b : ℤ) * K.d b a = ∑ b, (g b : ℤ) * K.d b a := by
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : K.dim b = K.dim a + 1
  · rw [h b hb]
  · rw [d_eq_zero fun h' => hb h'.symm, mul_zero, mul_zero]

theorem sum_eq_zero_dim (a : K.B) (f : K.B → ℕ) (h : ∀ b, K.dim b = K.dim a + 1 → f b = 0) :
    ∑ b, (f b : ℤ) * K.d b a = 0 := by
  rw [sum_congr_dim a f (fun _ => 0) h]
  simp

/-! ## Source, target and composite -/

/-- The values of the source (`s = false`) and of the target (`s = true`) in direction `k`: below
`k` as before, in dimension `k` twice the half `s`, above `k` nothing. -/
def truncFun (s : Bool) (k : ℕ) (x : Bool → K.B → ℕ) (e : Bool) (b : K.B) : ℕ :=
  if K.dim b < k then x e b else if K.dim b = k then x s b else 0

section

variable {s : Bool} {k : ℕ} {x y : Bool → K.B → ℕ} {e : Bool} {b : K.B}

theorem truncFun_lt (h : K.dim b < k) : truncFun s k x e b = x e b := if_pos h

theorem truncFun_eq (h : K.dim b = k) : truncFun s k x e b = x s b :=
  (if_neg (by omega)).trans (if_pos h)

theorem truncFun_gt (h : k < K.dim b) : truncFun s k x e b = 0 :=
  (if_neg (by omega)).trans (if_neg (by omega))

end

/-- The source (`s = false`) and the target (`s = true`) of an arrow in direction `k`. -/
def Cell.trunc (s : Bool) (k : ℕ) (x : K.Cell) : K.Cell where
  x := truncFun s k x.x
  aug e := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · refine (Finset.sum_congr rfl fun b hb => ?_).trans (x.aug s)
      have h : K.dim b = 0 := (Finset.mem_filter.1 hb).2
      exact truncFun_eq (by omega)
    · refine (Finset.sum_congr rfl fun b hb => ?_).trans (x.aug e)
      have h : K.dim b = 0 := (Finset.mem_filter.1 hb).2
      exact truncFun_lt (by omega)
  bdry e a := by
    rcases Nat.lt_trichotomy (K.dim a) k with h | h | h
    · rw [truncFun_lt h, truncFun_lt h]
      by_cases h' : K.dim a + 1 = k
      · rw [sum_congr_dim a _ (x.x s) fun b hb => truncFun_eq (by omega)]
        exact x.bdry s a
      · rw [sum_congr_dim a _ (x.x e) fun b hb => truncFun_lt (by omega)]
        exact x.bdry e a
    · rw [sum_eq_zero_dim a _ fun b hb => truncFun_gt (by omega), truncFun_eq h, truncFun_eq h,
        sub_self]
    · rw [sum_eq_zero_dim a _ fun b hb => truncFun_gt (by omega), truncFun_gt h, truncFun_gt h,
        sub_self]

theorem trunc_x (s : Bool) (k : ℕ) (x : K.Cell) (e : Bool) (b : K.B) :
    (x.trunc s k).x e b = if K.dim b < k then x.x e b else if K.dim b = k then x.x s b else 0 :=
  rfl

/-- When two arrows can be composed in direction `k`. -/
theorem glue {k : ℕ} {x y : K.Cell} (h : x.trunc true k = y.trunc false k) (b : K.B) :
    (K.dim b < k → x.x true b = y.x true b ∧ x.x false b = y.x false b) ∧
      (K.dim b = k → x.x true b = y.x false b) := by
  have h₁ := congrFun (congrFun (congrArg Cell.x h) true) b
  have h₂ := congrFun (congrFun (congrArg Cell.x h) false) b
  simp only [trunc_x] at h₁ h₂
  constructor
  · intro hb
    simp only [if_pos hb] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · intro hb
    have hb' : ¬ K.dim b < k := by omega
    simp only [if_neg hb', if_pos hb] at h₁
    exact h₁

theorem glue_iff {k : ℕ} {x y : K.Cell} : x.trunc true k = y.trunc false k ↔
    ∀ b, (K.dim b < k → x.x true b = y.x true b ∧ x.x false b = y.x false b) ∧
      (K.dim b = k → x.x true b = y.x false b) := by
  refine ⟨glue, fun h => cell_eq fun b => ?_⟩
  have a := h b
  refine ⟨?_, ?_⟩ <;> simp only [trunc_x] <;> split_ifs <;> omega

/-- The values of the composite in direction `k`: below `k` as before, in dimension `k` from the
source of the first to the target of the second, above `k` the sum. -/
def compFun (k : ℕ) (x y : Bool → K.B → ℕ) (e : Bool) (b : K.B) : ℕ :=
  if K.dim b < k then x e b else if K.dim b = k then cond e (y true b) (x false b) else x e b + y e b

section

variable {k : ℕ} {x y : Bool → K.B → ℕ} {e : Bool} {b : K.B}

theorem compFun_lt (h : K.dim b < k) : compFun k x y e b = x e b := if_pos h

theorem compFun_true (h : K.dim b = k) : compFun k x y true b = y true b :=
  (if_neg (by omega)).trans (if_pos h)

theorem compFun_false (h : K.dim b = k) : compFun k x y false b = x false b :=
  (if_neg (by omega)).trans (if_pos h)

theorem compFun_gt (h : k < K.dim b) : compFun k x y e b = x e b + y e b :=
  (if_neg (by omega)).trans (if_neg (by omega))

end

/-- The composite in direction `k`. -/
def Cell.comp (k : ℕ) (x y : K.Cell) (h : x.trunc true k = y.trunc false k) : K.Cell where
  x := compFun k x.x y.x
  aug e := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · cases e
      · refine (Finset.sum_congr rfl fun b hb => ?_).trans (x.aug false)
        have h : K.dim b = 0 := (Finset.mem_filter.1 hb).2
        exact compFun_false (by omega)
      · refine (Finset.sum_congr rfl fun b hb => ?_).trans (y.aug true)
        have h : K.dim b = 0 := (Finset.mem_filter.1 hb).2
        exact compFun_true (by omega)
    · refine (Finset.sum_congr rfl fun b hb => ?_).trans (x.aug e)
      have h : K.dim b = 0 := (Finset.mem_filter.1 hb).2
      exact compFun_lt (by omega)
  bdry e a := by
    have g := glue h a
    have hx := x.bdry e a
    have hy := y.bdry e a
    rcases Nat.lt_trichotomy (K.dim a) k with ha | ha | ha
    · rw [compFun_lt ha, compFun_lt ha]
      by_cases h' : K.dim a + 1 = k
      · cases e
        · rw [sum_congr_dim a _ (x.x false) fun b hb => compFun_false (by omega)]
          exact hx
        · rw [sum_congr_dim a _ (y.x true) fun b hb => compFun_true (by omega), hy, (g.1 ha).1,
            (g.1 ha).2]
      · rw [sum_congr_dim a _ (x.x e) fun b hb => compFun_lt (by omega)]
        exact hx
    · rw [sum_congr_dim a _ (fun b => x.x e b + y.x e b) fun b hb => compFun_gt (by omega)]
      simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib, hx, hy]
      rw [compFun_true ha, compFun_false ha, g.2 ha]
      ring
    · rw [sum_congr_dim a _ (fun b => x.x e b + y.x e b) fun b hb => compFun_gt (by omega)]
      simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib, hx, hy]
      rw [compFun_gt ha, compFun_gt ha, Nat.cast_add, Nat.cast_add]
      ring

theorem comp_x (k : ℕ) (x y : K.Cell) (h : x.trunc true k = y.trunc false k) (e : Bool) (b : K.B) :
    (x.comp k y h).x e b = if K.dim b < k then x.x e b else
      if K.dim b = k then cond e (y.x true b) (x.x false b) else x.x e b + y.x e b :=
  rfl

/-! ## The axioms -/

theorem exists_bound (K : DirCx) : ∃ n, ∀ b, K.dim b < n :=
  ⟨Finset.univ.sup K.dim + 1, fun b =>
    Nat.lt_succ_of_le (Finset.le_sup (f := K.dim) (Finset.mem_univ b))⟩

theorem trunc_of_bound {s : Bool} {n : ℕ} (x : K.Cell) (h : ∀ b, K.dim b < n) :
    x.trunc s n = x := by
  refine cell_eq fun b => ?_
  have a := h b
  refine ⟨?_, ?_⟩ <;> rw [trunc_x, if_pos a]

theorem trunc_trunc_lt {s t : Bool} {n m : ℕ} (x : K.Cell) (h : n < m) :
    (x.trunc t m).trunc s n = x.trunc s n := by
  refine cell_eq fun b => ?_
  cases s <;> refine ⟨?_, ?_⟩ <;> simp only [trunc_x] <;> split_ifs <;> omega

theorem trunc_trunc_ge {s t : Bool} {n m : ℕ} (x : K.Cell) (h : m ≤ n) :
    (x.trunc t m).trunc s n = x.trunc t m := by
  refine cell_eq fun b => ?_
  cases s <;> refine ⟨?_, ?_⟩ <;> simp only [trunc_x] <;> split_ifs <;> omega

theorem src_comp_self (n : ℕ) (x : K.Cell)
    (h : (x.trunc false n).trunc true n = x.trunc false n) : (x.trunc false n).comp n x h = x := by
  refine cell_eq fun b => ?_
  refine ⟨?_, ?_⟩ <;> simp only [comp_x, trunc_x, cond_true, cond_false] <;> split_ifs <;> omega

theorem comp_tgt_self (n : ℕ) (x : K.Cell)
    (h : x.trunc true n = (x.trunc true n).trunc false n) : x.comp n (x.trunc true n) h = x := by
  refine cell_eq fun b => ?_
  refine ⟨?_, ?_⟩ <;> simp only [comp_x, trunc_x, cond_true, cond_false] <;> split_ifs <;> omega

theorem src_comp (n : ℕ) (x y : K.Cell) (h : x.trunc true n = y.trunc false n) :
    (x.comp n y h).trunc false n = x.trunc false n := by
  refine cell_eq fun b => ?_
  refine ⟨?_, ?_⟩ <;> simp only [comp_x, trunc_x, cond_true, cond_false] <;> split_ifs <;> omega

theorem tgt_comp (n : ℕ) (x y : K.Cell) (h : x.trunc true n = y.trunc false n) :
    (x.comp n y h).trunc true n = y.trunc true n := by
  refine cell_eq fun b => ?_
  have g := glue h b
  refine ⟨?_, ?_⟩ <;> simp only [comp_x, trunc_x, cond_true, cond_false] <;> split_ifs <;> omega

theorem trunc_comp_gt {s : Bool} {n k : ℕ} (x y : K.Cell) (h : x.trunc true n = y.trunc false n)
    (hk : n < k) : ∃ h', (x.comp n y h).trunc s k = (x.trunc s k).comp n (y.trunc s k) h' := by
  have h' : (x.trunc s k).trunc true n = (y.trunc s k).trunc false n := by
    rw [trunc_trunc_lt x hk, trunc_trunc_lt y hk, h]
  refine ⟨h', cell_eq fun b => ?_⟩
  cases s <;> refine ⟨?_, ?_⟩ <;> simp only [comp_x, trunc_x, cond_true, cond_false] <;>
    split_ifs <;> omega

theorem comp_assoc (n : ℕ) (x y z : K.Cell) (h₁ : y.trunc true n = z.trunc false n)
    (h₂ : x.trunc true n = (y.comp n z h₁).trunc false n) (h₃ : x.trunc true n = y.trunc false n)
    (h₄ : (x.comp n y h₃).trunc true n = z.trunc false n) :
    x.comp n (y.comp n z h₁) h₂ = (x.comp n y h₃).comp n z h₄ := by
  refine cell_eq fun b => ?_
  refine ⟨?_, ?_⟩ <;> simp only [comp_x, cond_true, cond_false] <;> split_ifs <;> omega

theorem comp_interchange {k n : ℕ} (x y z w : K.Cell) (h₁ : x.trunc true n = y.trunc false n)
    (h₂ : z.trunc true n = w.trunc false n)
    (h₃ : (x.comp n y h₁).trunc true k = (z.comp n w h₂).trunc false k) (hk : k < n) :
    ∃ h₄ h₅ h₆, (x.comp n y h₁).comp k (z.comp n w h₂) h₃ =
      (x.comp k z h₄).comp n (y.comp k w h₅) h₆ := by
  have g₃ (b : K.B) : (K.dim b < k → x.x true b = z.x true b ∧ x.x false b = z.x false b) ∧
      (K.dim b = k → x.x true b = z.x false b) := by
    have a := glue h₃ b
    simp only [comp_x] at a
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · have a' := a.1 hb
      simp only [if_pos (show K.dim b < n by omega)] at a'
      exact a'
    · have a' := a.2 hb
      simp only [if_pos (show K.dim b < n by omega)] at a'
      exact a'
  have h₄ : x.trunc true k = z.trunc false k := glue_iff.2 g₃
  have h₅ : y.trunc true k = w.trunc false k := glue_iff.2 fun b => by
    have a₁ := glue h₁ b
    have a₂ := glue h₂ b
    have a₃ := g₃ b
    constructor
    · intro hb
      have b₁ := a₁.1 (by omega)
      have b₂ := a₂.1 (by omega)
      have b₃ := a₃.1 hb
      omega
    · intro hb
      have b₁ := a₁.1 (by omega)
      have b₂ := a₂.1 (by omega)
      have b₃ := a₃.2 hb
      omega
  have h₆ : (x.comp k z h₄).trunc true n = (y.comp k w h₅).trunc false n := by
    refine cell_eq fun b => ?_
    have a₁ := glue h₁ b
    have a₂ := glue h₂ b
    refine ⟨?_, ?_⟩ <;> simp only [comp_x, trunc_x, cond_true, cond_false] <;> split_ifs <;> omega
  refine ⟨h₄, h₅, h₆, cell_eq fun b => ?_⟩
  refine ⟨?_, ?_⟩ <;> simp only [comp_x, cond_true, cond_false] <;> split_ifs <;> omega

/-- The category of a complex (Steiner, 2.6 and 2.8). -/
def cat (K : DirCx) : InfCat K.Cell where
  src := Cell.trunc false
  tgt := Cell.trunc true
  comp := Cell.comp
  exists_dim x := by
    obtain ⟨n, hn⟩ := K.exists_bound
    exact ⟨n, trunc_of_bound x hn, trunc_of_bound x hn⟩
  src_src_lt := trunc_trunc_lt
  src_tgt_lt := trunc_trunc_lt
  tgt_src_lt := trunc_trunc_lt
  tgt_tgt_lt := trunc_trunc_lt
  src_src_ge := trunc_trunc_ge
  src_tgt_ge := trunc_trunc_ge
  tgt_src_ge := trunc_trunc_ge
  tgt_tgt_ge := trunc_trunc_ge
  src_comp_self := src_comp_self
  comp_tgt_self := comp_tgt_self
  src_comp := src_comp
  tgt_comp := tgt_comp
  src_comp_gt x y h hk := trunc_comp_gt x y h hk
  tgt_comp_gt x y h hk := trunc_comp_gt x y h hk
  assoc n x y z h₁ h₂ :=
    have h₃ := h₂.trans (src_comp n y z h₁)
    ⟨h₃, (tgt_comp n x y h₃).trans h₁, comp_assoc n x y z h₁ h₂ h₃ _⟩
  assoc' n x y z h₃ h₄ :=
    have h₁ := (tgt_comp n x y h₃).symm.trans h₄
    ⟨h₁, h₃.trans (src_comp n y z h₁).symm, (comp_assoc n x y z h₁ _ h₃ h₄).symm⟩
  interchange x y z w h₁ h₂ h₃ hk := comp_interchange x y z w h₁ h₂ h₃ hk

/-! ## Dimension -/

/-- Where nothing lies above, source and target half agree. -/
theorem Cell.flat (x : K.Cell) {n : ℕ} (h : ∀ e b, n < K.dim b → x.x e b = 0) {b : K.B}
    (hb : K.dim b = n) : x.x true b = x.x false b := by
  have a := x.bdry true b
  rw [sum_eq_zero_dim b _ fun c hc => h true c (by omega)] at a
  omega

theorem trunc_eq_self_iff {s : Bool} {n : ℕ} {x : K.Cell} :
    x.trunc s n = x ↔ ∀ e b, n < K.dim b → x.x e b = 0 := by
  constructor
  · intro h e b hb
    rw [← h, trunc_x, if_neg (by omega), if_neg (by omega)]
  · intro h
    refine cell_eq fun b => ?_
    have a₁ := h true b
    have a₂ := h false b
    have a₃ := x.flat h (b := b)
    cases s <;> refine ⟨?_, ?_⟩ <;> simp only [trunc_x] <;> split_ifs <;> omega

theorem hasDim_iff_exists {n : ℕ} {x : K.Cell} : K.cat.HasDim n x ↔
    (∀ e b, n < K.dim b → x.x e b = 0) ∧ ∃ e b, K.dim b = n ∧ x.x e b ≠ 0 := by
  constructor
  · rintro ⟨h, h'⟩
    have h₀ := trunc_eq_self_iff.1 h
    refine ⟨h₀, Classical.byContradiction fun no => ?_⟩
    have z (e : Bool) (b : K.B) (hb : K.dim b = n) : x.x e b = 0 :=
      Classical.byContradiction fun hx => no ⟨e, b, hb, hx⟩
    cases n with
    | zero =>
      have a : ∑ b with K.dim b = 0, x.x false b = 0 :=
        Finset.sum_eq_zero fun b hb => z false b (Finset.mem_filter.1 hb).2
      rw [x.aug false] at a
      exact one_ne_zero a
    | succ m =>
      refine h' m (Nat.lt_succ_self m) (trunc_eq_self_iff.2 fun e b hb => ?_)
      rcases Nat.lt_or_ge (m + 1) (K.dim b) with hb' | hb'
      · exact h₀ e b hb'
      · exact z e b (by omega)
  · rintro ⟨h, e, b, hb, hx⟩
    exact ⟨trunc_eq_self_iff.2 h, fun m hm h' => hx (trunc_eq_self_iff.1 h' e b (by omega))⟩

/-- The dimension of an arrow is the highest dimension in which it is not zero. -/
theorem hasDim_iff {n : ℕ} {x : K.Cell} : K.cat.HasDim n x ↔
    (∀ e b, n < K.dim b → x.x e b = 0) ∧ ∃ b, K.dim b = n ∧ x.x false b ≠ 0 := by
  rw [hasDim_iff_exists]
  refine and_congr_right fun h => ⟨?_, fun ⟨b, hb, hx⟩ => ⟨false, b, hb, hx⟩⟩
  rintro ⟨e, b, hb, hx⟩
  refine ⟨b, hb, ?_⟩
  cases e
  · exact hx
  · rwa [← x.flat h hb]

/-! ## Atoms and good complexes -/

/-- `x` is the atom of the basis element `b` (Steiner, 3.2): zero above `b`, only `b` in the
dimension of `b`, and further down no element lies in both halves. -/
structure IsAtom (x : K.Cell) (b : K.B) : Prop where
  above : ∀ e a, K.dim b < K.dim a → x.x e a = 0
  top : ∀ e a, K.dim a = K.dim b → x.x e a = if a = b then 1 else 0
  disj : ∀ a, K.dim a < K.dim b → x.x false a = 0 ∨ x.x true a = 0

/-- There is at most one atom for each basis element. -/
theorem IsAtom.unique {x y : K.Cell} {b : K.B} (hx : IsAtom x b) (hy : IsAtom y b) : x = y := by
  have key (j : ℕ) : ∀ a, K.dim b ≤ K.dim a + j → ∀ e, x.x e a = y.x e a := by
    induction j with
    | zero =>
      intro a ha e
      rcases Nat.lt_or_ge (K.dim b) (K.dim a) with h | h
      · rw [hx.above e a h, hy.above e a h]
      · rw [hx.top e a (by omega), hy.top e a (by omega)]
    | succ j ih =>
      intro a ha e
      rcases Nat.lt_or_ge (K.dim a + j) (K.dim b) with h | h
      · rcases Nat.lt_or_ge (K.dim a) (K.dim b) with h' | h'
        · have a₁ := x.bdry true a
          have a₂ := y.bdry true a
          rw [sum_congr_dim a (x.x true) (y.x true) fun c hc => ih c (by omega) true, a₂] at a₁
          have a₃ := hx.disj a h'
          have a₄ := hy.disj a h'
          cases e <;> omega
        · exact ih a (by omega) e
      · exact ih a h e
  exact cell_eq fun a => ⟨key (K.dim b) a (by omega) true, key (K.dim b) a (by omega) false⟩

/-- What we need of a complex. The numbers `r` are the total order of Steiner's 3.6 (strongly
loop-free), and `unital` is his 3.4: each basis element has an atom in `νK`. -/
structure Good (K : DirCx) : Prop where
  pos : ∀ e b, 0 < K.dim b → ∃ a, K.bd e b a ≠ 0
  order : ∃ r : K.B → ℕ, ∀ a b,
    (K.bd false b a ≠ 0 → r a < r b) ∧ (K.bd true b a ≠ 0 → r b < r a)
  unital : ∀ b, ∃ x : K.Cell, IsAtom x b

/-- The atom of a basis element. -/
noncomputable def atom (hK : K.Good) (b : K.B) : K.Cell := (hK.unital b).choose

theorem isAtom_atom (hK : K.Good) (b : K.B) : IsAtom (atom hK b) b := (hK.unital b).choose_spec

theorem IsAtom.eq_atom {x : K.Cell} {b : K.B} (h : IsAtom x b) (hK : K.Good) : x = atom hK b :=
  h.unique (isAtom_atom hK b)

theorem IsAtom.hasDim {x : K.Cell} {b : K.B} (h : IsAtom x b) : K.cat.HasDim (K.dim b) x :=
  hasDim_iff.2 ⟨h.above, b, rfl, by rw [h.top false b rfl, if_pos rfl]; exact one_ne_zero⟩

/-! ## A good complex has no identities -/

/-- If an arrow is not zero in dimension `k + 1`, then neither half is zero in dimension `k`. -/
theorem Good.lower (hK : K.Good) (x : K.Cell) {k : ℕ} {e : Bool}
    (h : ∃ b, K.dim b = k + 1 ∧ x.x e b ≠ 0) (s : Bool) : ∃ a, K.dim a = k ∧ x.x s a ≠ 0 := by
  obtain ⟨r, hr⟩ := hK.order
  obtain ⟨b₀, hb₀, hx₀⟩ := h
  let S : Finset K.B := Finset.univ.filter fun b => K.dim b = k + 1 ∧ x.x e b ≠ 0
  have hS : S.Nonempty := ⟨b₀, by simp [S, hb₀, hx₀]⟩
  have mem {b : K.B} : b ∈ S ↔ K.dim b = k + 1 ∧ x.x e b ≠ 0 := by simp [S]
  cases s
  · obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image S r hS
    obtain ⟨hbk, hbx⟩ := mem.1 hb
    obtain ⟨a, ha⟩ := hK.pos false b (by omega)
    have hak := K.bd_dim _ _ _ ha
    refine ⟨a, by omega, ?_⟩
    have neg : ∑ c, (x.x e c : ℤ) * K.d c a < ∑ _c : K.B, (0 : ℤ) := by
      refine Finset.sum_lt_sum (fun c _ => ?_) ⟨b, Finset.mem_univ b, ?_⟩
      · by_cases hc : c ∈ S
        · have t : K.bd true c a = 0 := by
            by_contra t
            have := (hr a c).2 t
            have := (hr a b).1 ha
            have := hmin c hc
            omega
          rw [d, t, Nat.cast_zero, zero_sub, mul_neg]
          exact neg_nonpos.2 (by positivity)
        · by_cases hck : K.dim c = k + 1
          · have : x.x e c = 0 := Classical.byContradiction fun h => hc (mem.2 ⟨hck, h⟩)
            exact le_of_eq (by rw [this, Nat.cast_zero, zero_mul])
          · exact le_of_eq (by rw [d_eq_zero (by omega), mul_zero])
      · have t : K.bd true b a = 0 := (K.bd_disj b a).resolve_left ha
        rw [d, t, Nat.cast_zero, zero_sub, mul_neg]
        exact neg_lt_zero.2 (mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hbx))
          (Nat.cast_pos.2 (Nat.pos_of_ne_zero ha)))
    rw [x.bdry e a, Finset.sum_const_zero] at neg
    omega
  · obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image S r hS
    obtain ⟨hbk, hbx⟩ := mem.1 hb
    obtain ⟨a, ha⟩ := hK.pos true b (by omega)
    have hak := K.bd_dim _ _ _ ha
    refine ⟨a, by omega, ?_⟩
    have pos : ∑ _c : K.B, (0 : ℤ) < ∑ c, (x.x e c : ℤ) * K.d c a := by
      refine Finset.sum_lt_sum (fun c _ => ?_) ⟨b, Finset.mem_univ b, ?_⟩
      · by_cases hc : c ∈ S
        · have t : K.bd false c a = 0 := by
            by_contra t
            have := (hr a c).1 t
            have := (hr a b).2 ha
            have := hmax c hc
            omega
          rw [d, t, Nat.cast_zero, sub_zero]
          positivity
        · by_cases hck : K.dim c = k + 1
          · have : x.x e c = 0 := Classical.byContradiction fun h => hc (mem.2 ⟨hck, h⟩)
            exact le_of_eq (by rw [this, Nat.cast_zero, zero_mul])
          · exact le_of_eq (by rw [d_eq_zero (by omega), mul_zero])
      · have t : K.bd false b a = 0 := (K.bd_disj b a).resolve_right ha
        rw [d, t, Nat.cast_zero, sub_zero]
        exact mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hbx))
          (Nat.cast_pos.2 (Nat.pos_of_ne_zero ha))
    rw [x.bdry e a, Finset.sum_const_zero] at pos
    omega

/-- Below its dimension an arrow is nowhere zero. -/
theorem Good.descend (hK : K.Good) (x : K.Cell) (m : ℕ) :
    ∀ {e : Bool}, (∃ b, K.dim b = m ∧ x.x e b ≠ 0) → ∀ n < m, ∀ s, ∃ b, K.dim b = n ∧
      x.x s b ≠ 0 := by
  induction m with
  | zero => exact fun _ n hn => absurd hn (Nat.not_lt_zero n)
  | succ m ih =>
    intro e h n hn s
    rcases Nat.lt_or_ge n m with h' | h'
    · exact ih (hK.lower x h false) n h' s
    · obtain rfl : n = m := by omega
      exact hK.lower x h s

theorem Good.trunc_dim (hK : K.Good) {s : Bool} {n m : ℕ} {x : K.Cell} (h : K.cat.HasDim m x)
    (hn : n < m) : K.cat.HasDim n (x.trunc s n) := by
  obtain ⟨_, h₁⟩ := hasDim_iff.1 h
  obtain ⟨b, hb, hx⟩ := hK.descend x m h₁ n hn s
  refine hasDim_iff.2 ⟨fun e a ha => ?_, b, hb, ?_⟩
  · rw [trunc_x, if_neg (by omega), if_neg (by omega)]
  · rwa [trunc_x, if_neg (by omega), if_pos hb]

/-- The dimension of a composite is the larger of the two dimensions. (True for every complex.) -/
theorem comp_dim {k n m : ℕ} {x y : K.Cell} (h : x.trunc true k = y.trunc false k)
    (hx : K.cat.HasDim n x) (hy : K.cat.HasDim m y) : K.cat.HasDim (max n m) (x.comp k y h) := by
  obtain ⟨hx₀, b, hb, hxb⟩ := hasDim_iff.1 hx
  obtain ⟨hy₀, c, hc, hyc⟩ := hasDim_iff.1 hy
  refine hasDim_iff_exists.2 ⟨fun e a ha => ?_, ?_⟩
  · have a₁ := hx₀ e a (by omega)
    have a₂ := hy₀ e a (by omega)
    have a₃ := hx₀ false a (by omega)
    have a₄ := hy₀ true a (by omega)
    cases e <;> simp only [comp_x, cond_true, cond_false] <;> split_ifs <;> omega
  · rcases Nat.le_total n m with hnm | hnm
    · refine ⟨true, c, by omega, ?_⟩
      have g := glue h c
      have f := y.flat hy₀ hc
      simp only [comp_x, cond_true]
      split_ifs <;> omega
    · refine ⟨false, b, by omega, ?_⟩
      simp only [comp_x, cond_false]
      split_ifs <;> omega

theorem nonUnital (hK : K.Good) : K.cat.NonUnital where
  src_dim _ _ _ h hn := hK.trunc_dim h hn
  tgt_dim _ _ _ h hn := hK.trunc_dim h hn
  comp_dim _ _ _ _ _ h hx hy := comp_dim h hx hy

/-- The category of a good complex. It has no identities. -/
def nu (K : DirCx) (hK : K.Good) : NUCat.{0} := ⟨K.Cell, K.cat, nonUnital hK⟩

/-! ## Inclusions -/

/-- `L` is a subcomplex of `K`: some of the basis elements, with each also its boundary. -/
structure Incl (L K : DirCx) where
  f : L.B → K.B
  inj : Function.Injective f
  dim : ∀ a, K.dim (f a) = L.dim a
  bd : ∀ e a a', K.bd e (f a) (f a') = L.bd e a a'
  closed : ∀ e a b, K.bd e (f a) b ≠ 0 → b ∈ Set.range f

namespace Incl

variable {L K M : DirCx}

theorem ext' {i j : Incl L K} (h : ∀ a, i.f a = j.f a) : i = j := by
  obtain ⟨f, _, _, _, _⟩ := i
  obtain ⟨g, _, _, _, _⟩ := j
  obtain rfl : f = g := funext h
  rfl

/-- The identity. -/
def refl (K : DirCx) : Incl K K where
  f a := a
  inj _ _ h := h
  dim _ := rfl
  bd _ _ _ := rfl
  closed _ _ b _ := ⟨b, rfl⟩

/-- First `i`, then `j`. -/
def trans (i : Incl L K) (j : Incl K M) : Incl L M where
  f a := j.f (i.f a)
  inj _ _ h := i.inj (j.inj h)
  dim a := (j.dim _).trans (i.dim a)
  bd e a a' := (j.bd e _ _).trans (i.bd e a a')
  closed e a c h := by
    obtain ⟨b, rfl⟩ := j.closed e _ c h
    rw [j.bd] at h
    obtain ⟨a', rfl⟩ := i.closed e a b h
    exact ⟨a', rfl⟩

variable (i : Incl L K)

theorem d_f (a a' : L.B) : K.d (i.f a) (i.f a') = L.d a a' := by
  rw [DirCx.d, DirCx.d, i.bd, i.bd]

theorem d_out (a : L.B) {b : K.B} (hb : b ∉ Set.range i.f) : K.d (i.f a) b = 0 := by
  have h (e : Bool) : K.bd e (i.f a) b = 0 := Classical.byContradiction fun h => hb (i.closed e a b h)
  rw [DirCx.d, h, h, Nat.cast_zero, sub_zero]

/-- The values on `L`, continued by zero. -/
def ext0 (g : Bool → L.B → ℕ) (e : Bool) (b : K.B) : ℕ := ∑ a, if i.f a = b then g e a else 0

theorem ext0_f (g : Bool → L.B → ℕ) (e : Bool) (a : L.B) : i.ext0 g e (i.f a) = g e a := by
  rw [ext0, Finset.sum_eq_single a]
  · exact if_pos rfl
  · exact fun a' _ h => if_neg fun h' => h (i.inj h')
  · exact fun h => absurd (Finset.mem_univ a) h

theorem ext0_out (g : Bool → L.B → ℕ) (e : Bool) {b : K.B} (hb : b ∉ Set.range i.f) :
    i.ext0 g e b = 0 :=
  Finset.sum_eq_zero fun a _ => if_neg fun h => hb ⟨a, h⟩

/-- An arrow of `νL`, seen in `νK`. -/
def push (x : L.Cell) : K.Cell where
  x := i.ext0 x.x
  aug e := by
    refine Eq.trans ?_ (x.aug e)
    rw [Finset.sum_filter, Finset.sum_filter]
    refine (Fintype.sum_of_injective i.f i.inj _ _ (fun b hb => ?_) fun a => ?_).symm
    · rw [i.ext0_out _ _ hb, ite_self]
    · rw [i.ext0_f, i.dim]
  bdry e b := by
    have h : ∑ a, (x.x e a : ℤ) * K.d (i.f a) b = ∑ c, (i.ext0 x.x e c : ℤ) * K.d c b := by
      refine Fintype.sum_of_injective i.f i.inj _ _ (fun c hc => ?_) fun a => ?_
      · rw [i.ext0_out _ _ hc, Nat.cast_zero, zero_mul]
      · rw [i.ext0_f]
    rw [← h]
    by_cases hb : b ∈ Set.range i.f
    · obtain ⟨a, rfl⟩ := hb
      simp only [i.d_f, i.ext0_f]
      exact x.bdry e a
    · simp only [i.d_out _ hb, i.ext0_out _ _ hb, mul_zero, Finset.sum_const_zero, Nat.cast_zero,
        sub_self]

theorem push_f (x : L.Cell) (e : Bool) (a : L.B) : (i.push x).x e (i.f a) = x.x e a :=
  i.ext0_f _ e a

theorem push_out (x : L.Cell) (e : Bool) {b : K.B} (hb : b ∉ Set.range i.f) :
    (i.push x).x e b = 0 :=
  i.ext0_out _ e hb

theorem push_trunc (s : Bool) (k : ℕ) (x : L.Cell) :
    i.push (x.trunc s k) = (i.push x).trunc s k := by
  refine cell_eq fun b => ?_
  by_cases hb : b ∈ Set.range i.f
  · obtain ⟨a, rfl⟩ := hb
    refine ⟨?_, ?_⟩ <;> simp only [trunc_x, push_f, i.dim]
  · refine ⟨?_, ?_⟩ <;> simp only [trunc_x, i.push_out _ _ hb, ite_self]

theorem push_comp (k : ℕ) (x y : L.Cell) (h : x.trunc true k = y.trunc false k) :
    ∃ h', i.push (x.comp k y h) = (i.push x).comp k (i.push y) h' := by
  refine ⟨by rw [← push_trunc, h, push_trunc], cell_eq fun b => ?_⟩
  by_cases hb : b ∈ Set.range i.f
  · obtain ⟨a, rfl⟩ := hb
    refine ⟨?_, ?_⟩ <;> simp only [comp_x, push_f, i.dim]
  · refine ⟨?_, ?_⟩ <;>
      simp only [comp_x, i.push_out _ _ hb, cond_true, cond_false, ite_self, add_zero]

theorem push_hasDim {n : ℕ} {x : L.Cell} (h : L.cat.HasDim n x) : K.cat.HasDim n (i.push x) := by
  obtain ⟨h₀, a, ha, hx⟩ := hasDim_iff.1 h
  refine hasDim_iff.2 ⟨fun e b hb => ?_, i.f a, by rw [i.dim, ha], by rwa [push_f]⟩
  by_cases hb' : b ∈ Set.range i.f
  · obtain ⟨a', rfl⟩ := hb'
    rw [push_f]
    exact h₀ e a' (by rwa [i.dim] at hb)
  · exact i.push_out x e hb'

theorem push_isAtom {x : L.Cell} {a : L.B} (h : IsAtom x a) : IsAtom (i.push x) (i.f a) where
  above e b hb := by
    by_cases hb' : b ∈ Set.range i.f
    · obtain ⟨a', rfl⟩ := hb'
      rw [push_f]
      exact h.above e a' (by rwa [i.dim, i.dim] at hb)
    · exact i.push_out x e hb'
  top e b hb := by
    by_cases hb' : b ∈ Set.range i.f
    · obtain ⟨a', rfl⟩ := hb'
      rw [push_f, h.top e a' (by rwa [i.dim, i.dim] at hb)]
      by_cases haa : a' = a
      · rw [if_pos haa, if_pos (show i.f a' = i.f a by rw [haa])]
      · rw [if_neg haa, if_neg (show ¬ i.f a' = i.f a from fun h' => haa (i.inj h'))]
    · rw [i.push_out x e hb', if_neg (show ¬ b = i.f a from fun h' => hb' ⟨a, h'.symm⟩)]
  disj b hb := by
    by_cases hb' : b ∈ Set.range i.f
    · obtain ⟨a', rfl⟩ := hb'
      rw [push_f, push_f]
      exact h.disj a' (by rwa [i.dim, i.dim] at hb)
    · exact Or.inl (i.push_out x false hb')

/-- The functor of an inclusion. -/
def nuMap (hL : L.Good) (hK : K.Good) : L.nu hL ⟶ K.nu hK :=
  (⟨i.push, i.push_trunc false, i.push_trunc true, i.push_comp, fun _ _ h => i.push_hasDim h⟩ :
    NUCat.Hom (L.nu hL) (K.nu hK))

theorem nuMap_apply (hL : L.Good) (hK : K.Good) (x : L.Cell) :
    (i.nuMap hL hK).toFun x = i.push x :=
  rfl

/-- Atoms go to atoms. -/
theorem nuMap_atom (hL : L.Good) (hK : K.Good) (a : L.B) :
    (i.nuMap hL hK).toFun (atom hL a) = atom hK (i.f a) :=
  (i.push_isAtom (isAtom_atom hL a)).eq_atom hK

theorem push_refl (x : K.Cell) : (refl K).push x = x :=
  cell_eq fun b => ⟨(refl K).push_f x true b, (refl K).push_f x false b⟩

theorem push_trans (j : Incl K M) (x : L.Cell) : (i.trans j).push x = j.push (i.push x) := by
  have key (e : Bool) (c : M.B) : ((i.trans j).push x).x e c = (j.push (i.push x)).x e c := by
    by_cases hc : c ∈ Set.range j.f
    · obtain ⟨b, rfl⟩ := hc
      rw [j.push_f]
      by_cases hb : b ∈ Set.range i.f
      · obtain ⟨a, rfl⟩ := hb
        rw [i.push_f]
        exact (i.trans j).push_f x e a
      · rw [i.push_out x e hb]
        refine (i.trans j).push_out x e ?_
        rintro ⟨a, ha⟩
        exact hb ⟨a, j.inj ha⟩
    · rw [j.push_out _ e hc]
      refine (i.trans j).push_out x e ?_
      rintro ⟨a, ha⟩
      exact hc ⟨i.f a, ha⟩
  exact cell_eq fun c => ⟨key true c, key false c⟩

theorem nuMap_refl (hK : K.Good) : (refl K).nuMap hK hK = 𝟙 (K.nu hK) :=
  NUCat.hom_ext fun x => push_refl x

theorem nuMap_trans (j : Incl K M) (hL : L.Good) (hK : K.Good) (hM : M.Good) :
    (i.trans j).nuMap hL hM = i.nuMap hL hK ≫ j.nuMap hK hM :=
  NUCat.hom_ext fun x => i.push_trans j x

end Incl

end DirCx

end Simpson
