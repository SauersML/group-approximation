import Mathlib

/-!
# Finite groups are uniformly flexibly stable

O. Becker, M. Chapman, *Stability of approximate group actions: uniform and probabilistic*,
arXiv:2005.06652. If a map `f` from a finite group `H` to the permutations of a finite set `X` is
multiplicative up to a proportion `D` of the points, then after adding at most `78 D |X|` points
to `X` there is an action of `H` that agrees with `f g`, for every `g`, at all but `117 D |X|`
points of `X`. The constants do not depend on the group (`exists_action`).

Written proofs in this repository: `research/finite-groups-are-uniformly-flexibly-stable-proof.md`
and `research/finite-groups-are-uniformly-flexibly-stable-by-translates.md`. The second one has the
idea below, for all amenable groups, for an average defect and with smaller constants. The
proof here takes the idea of the second and the good points and the count of the first.

**The idea.** Look at a point `x` as the function `φ_x(t) = f t x` on `H`. The group acts on such
functions by `(g • φ)(t) = φ(t g)`, and this keeps the number of places where two functions
differ. Different points give functions that differ everywhere, and `g • φ_x` is close to
`φ_y` for `y = f g x`, for most `x`. The number `gap f x g y` counts the places where `g • φ_x`
and `φ_y` differ. So every rule for `gap` is the triangle inequality, and no symmetry of `f` is
needed.

The relation `Rel f x g y` ("`g` moves `x` to `y`") says that `g • φ_x` and `φ_y` differ at less
than a third of the places, and that `x` and `y` are moved near some point by more than two
thirds of the group. It can be composed and inverted exactly (`Rel.mul`, `Rel.inv`). The new set is
the quotient of `H × X'`, where `X'` is the set of points that more than half of the group moves
somewhere, by the relation `(g, x) ∼ (h, y)` if `h⁻¹ g` moves `x` to `y`. The group
acts on it from the left, and the points outside `X'` are added as fixed points.
-/

open Finset

namespace KerrLi
namespace FlexibleStability

/-! ## Counting -/

theorem sum_card_comm {α β : Type*} [Fintype α] [Fintype β] (r : α → β → Prop)
    [∀ a b, Decidable (r a b)] : ∑ a, #{b : β | r a b} = ∑ b, #{a : α | r a b} := by
  simp only [card_filter]
  exact sum_comm

theorem cast_sum_le {α : Type*} [Fintype α] {φ : α → ℕ} {B : ℝ} (h : ∀ a, (φ a : ℝ) ≤ B) :
    ((∑ a, φ a : ℕ) : ℝ) ≤ Fintype.card α * B := by
  rw [Nat.cast_sum]
  refine (sum_le_sum fun a _ ↦ h a).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- Markov's inequality for a function with values in `ℕ` and average at most `N * B`. -/
theorem markov {α : Type*} [Fintype α] (φ : α → ℕ) (k : ℕ) {N : ℕ} (hN : 0 < N) {B : ℝ}
    (hφ : ((∑ a, φ a : ℕ) : ℝ) ≤ N * B) : (#{a : α | N ≤ k * φ a} : ℝ) ≤ k * B := by
  have h1 : #{a : α | N ≤ k * φ a} * N ≤ k * ∑ a, φ a := by
    calc #{a : α | N ≤ k * φ a} * N = ∑ _a ∈ univ.filter (fun a : α ↦ N ≤ k * φ a), N := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ univ.filter (fun a : α ↦ N ≤ k * φ a), k * φ a :=
          sum_le_sum fun a ha ↦ (mem_filter.mp ha).2
      _ ≤ ∑ a, k * φ a := sum_le_sum_of_subset (filter_subset _ _)
      _ = k * ∑ a, φ a := (mul_sum _ _ _).symm
  have h2 : (#{a : α | N ≤ k * φ a} : ℝ) * N ≤ k * ((∑ a, φ a : ℕ) : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr h1
    simpa only [Nat.cast_mul] using h
  have h3 : (k : ℝ) * ((∑ a, φ a : ℕ) : ℝ) ≤ k * (N * B) :=
    mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg k)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine le_of_mul_le_mul_right ?_ hN'
  calc (#{a : α | N ≤ k * φ a} : ℝ) * N ≤ k * (N * B) := h2.trans h3
    _ = k * B * N := by ring

/-- Three sets that together have fewer elements than the group have translates that do not
cover it. -/
theorem exists_translate_notMem {H : Type*} [Group H] [Fintype H] (A B C : Finset H) (h k : H)
    (hABC : #A + #B + #C < Fintype.card H) : ∃ c : H, c ∉ A ∧ c * h ∉ B ∧ c * k ∉ C := by
  classical
  have hB : #(univ.filter fun c : H ↦ c * h ∈ B) = #B :=
    card_equiv (Equiv.mulRight h) fun c ↦ by simp
  have hC : #(univ.filter fun c : H ↦ c * k ∈ C) = #C :=
    card_equiv (Equiv.mulRight k) fun c ↦ by simp
  by_contra hcon
  have hcov : (univ : Finset H) ⊆
      (A ∪ univ.filter fun c : H ↦ c * h ∈ B) ∪ univ.filter fun c : H ↦ c * k ∈ C := by
    intro c _
    by_contra hc
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or] at hc
    exact hcon ⟨c, hc.1.1, hc.1.2, hc.2⟩
  have h1 := card_le_card hcov
  have h2 := card_union_le (A ∪ univ.filter fun c : H ↦ c * h ∈ B)
    (univ.filter fun c : H ↦ c * k ∈ C)
  have h3 := card_union_le A (univ.filter fun c : H ↦ c * h ∈ B)
  rw [card_univ] at h1
  omega

/-! ## Points as functions on the group -/

variable {H X : Type*} [Group H] [Fintype H] [DecidableEq X] (f : H → Equiv.Perm X)

/-- The number of places where the functions `t ↦ f (t * g) x` and `t ↦ f t y` differ. -/
def gap (x : X) (g : H) (y : X) : ℕ := #{t : H | f (t * g) x ≠ f t y}

theorem gap_one (x : X) : gap f x 1 x = 0 := by
  simp [gap]

theorem gap_inv (x y : X) (g : H) : gap f y g⁻¹ x = gap f x g y :=
  card_equiv (Equiv.mulRight g⁻¹) fun t ↦ by
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulRight, inv_mul_cancel_right]
    exact ne_comm

theorem gap_mul_le (x y z : X) (g h : H) : gap f x (h * g) z ≤ gap f x g y + gap f y h z := by
  classical
  have key : #{t : H | f (t * h * g) x ≠ f (t * h) y} = gap f x g y :=
    card_equiv (Equiv.mulRight h) fun t ↦ by simp
  rw [← key]
  refine le_trans (card_le_card fun t ht ↦ ?_) (card_union_le _ _)
  simp only [mem_union, mem_filter, mem_univ, true_and] at ht ⊢
  rcases eq_or_ne (f (t * h * g) x) (f (t * h) y) with h1 | h1
  · exact Or.inr fun h2 ↦ ht (by rw [← mul_assoc, h1, h2])
  · exact Or.inl h1

/-- Two points cannot both be near the same function. -/
theorem eq_of_gap {x y z : X} {g : H} (h : gap f x g y + gap f x g z < Fintype.card H) :
    y = z := by
  classical
  obtain ⟨t, h1, h2, -⟩ := exists_translate_notMem (univ.filter fun t : H ↦ f (t * g) x ≠ f t y)
    (univ.filter fun t : H ↦ f (t * g) x ≠ f t z) ∅ 1 1
    (by rw [card_empty, add_zero]; exact h)
  simp only [mem_filter, mem_univ, true_and, mul_one, ne_eq, not_not] at h1 h2
  exact (f t).injective (h1.symm.trans h2)

/-! ## The exact partial action -/

open scoped Classical in
/-- The elements of the group that do not move `x` near any point. -/
noncomputable def lost (x : X) : Finset H :=
  univ.filter fun g ↦ ∀ y, Fintype.card H ≤ 6 * gap f x g y

/-- `g` moves `x` to `y`. -/
def Rel (x : X) (g : H) (y : X) : Prop :=
  3 * #(lost f x) < Fintype.card H ∧ 3 * #(lost f y) < Fintype.card H ∧
    3 * gap f x g y < Fintype.card H

noncomputable instance (x : X) (g : H) (y : X) : Decidable (Rel f x g y) :=
  Classical.propDecidable _

open scoped Classical in
/-- The elements of the group that do not move `x` to any point. -/
noncomputable def far (x : X) : Finset H := univ.filter fun g ↦ ∀ y, ¬ Rel f x g y

/-- More than half of the group moves `x` to some point. -/
def Good (x : X) : Prop := 2 * #(far f x) < Fintype.card H

noncomputable instance (x : X) : Decidable (Good f x) := Classical.propDecidable _

variable {f}

theorem mem_lost {x : X} {g : H} : g ∈ lost f x ↔ ∀ y, Fintype.card H ≤ 6 * gap f x g y := by
  simp only [lost, mem_filter, mem_univ, true_and]

theorem mem_far {x : X} {g : H} : g ∈ far f x ↔ ∀ y, ¬ Rel f x g y := by
  simp only [far, mem_filter, mem_univ, true_and]

theorem exists_of_notMem_lost {x : X} {g : H} (h : g ∉ lost f x) :
    ∃ y, 6 * gap f x g y < Fintype.card H := by
  simpa only [mem_lost, not_forall, not_le] using h

theorem Rel.one {x : X} (hx : 3 * #(lost f x) < Fintype.card H) : Rel f x 1 x :=
  ⟨hx, hx, by rw [gap_one]; omega⟩

theorem Rel.inv {x y : X} {g : H} (h : Rel f x g y) : Rel f y g⁻¹ x :=
  ⟨h.2.1, h.1, by rw [gap_inv]; exact h.2.2⟩

theorem Rel.unique {x y z : X} {g : H} (h : Rel f x g y) (k : Rel f x g z) : y = z := by
  have h1 := h.2.2
  have h2 := k.2.2
  exact eq_of_gap f (x := x) (g := g) (by omega)

/-- The steps of the partial action compose exactly. An element `c` that moves all three points
near a point `p` shows that the two errors do not add up. -/
theorem Rel.mul {x y z : X} {g h : H} (hg : Rel f x g y) (hh : Rel f y h z) :
    Rel f x (h * g) z := by
  obtain ⟨hx, hy, hxy⟩ := hg
  obtain ⟨-, hz, hyz⟩ := hh
  obtain ⟨c, hcz, hcy, hcx⟩ := exists_translate_notMem (lost f z) (lost f y) (lost f x) h (h * g)
    (by omega)
  obtain ⟨p, hp⟩ := exists_of_notMem_lost hcz
  obtain ⟨q, hq⟩ := exists_of_notMem_lost hcy
  obtain ⟨r, hr⟩ := exists_of_notMem_lost hcx
  have hpq : p = q := by
    have h1 := gap_mul_le f y z p h c
    exact eq_of_gap f (x := y) (g := c * h) (by omega)
  rw [← hpq] at hq
  have hpr : p = r := by
    have h1 := gap_mul_le f x y p g (c * h)
    rw [mul_assoc] at h1
    exact eq_of_gap f (x := x) (g := c * (h * g)) (by omega)
  rw [← hpr] at hr
  have h1 := gap_mul_le f x p z (c * (h * g)) c⁻¹
  rw [inv_mul_cancel_left, gap_inv] at h1
  exact ⟨hx, hz, by omega⟩

/-- A point and its image are moved somewhere by equally many elements. -/
theorem card_far_eq {x y : X} {g : H} (h : Rel f x g y) : #(far f x) = #(far f y) := by
  refine (card_equiv (Equiv.mulRight g) fun k ↦ ?_).symm
  simp only [mem_far, Equiv.coe_mulRight]
  refine forall_congr' fun z ↦ not_congr ⟨fun hk ↦ h.mul hk, fun hk ↦ ?_⟩
  have h1 := h.inv.mul hk
  rwa [mul_inv_cancel_right] at h1

theorem Good.of_rel {x y : X} {g : H} (hx : Good f x) (h : Rel f x g y) : Good f y := by
  unfold Good at hx ⊢
  rwa [← card_far_eq h]

theorem Good.core {x : X} (hx : Good f x) : 3 * #(lost f x) < Fintype.card H := by
  by_contra hcon
  have h1 : (univ : Finset H) ⊆ far f x := fun g _ ↦ mem_far.mpr fun y hy ↦ hcon hy.1
  have h2 := card_le_card h1
  rw [card_univ] at h2
  unfold Good at hx
  omega

/-! ## The new set -/

variable (f)

/-- `(g, x)` and `(h, y)` are the same point if `h⁻¹ * g` moves `x` to `y`. -/
def setoid : Setoid (H × {x : X // Good f x}) where
  r p q := Rel f p.2 (q.1⁻¹ * p.1) q.2
  iseqv :=
    { refl := fun p ↦ by
        rw [inv_mul_cancel]
        exact Rel.one p.2.2.core
      symm := fun {p q} h ↦ by
        have h1 : Rel f q.2 (q.1⁻¹ * p.1)⁻¹ p.2 := Rel.inv h
        rwa [mul_inv_rev, inv_inv] at h1
      trans := fun {p q r} h k ↦ by
        have h1 : Rel f p.2 (r.1⁻¹ * q.1 * (q.1⁻¹ * p.1)) r.2 := Rel.mul h k
        rwa [mul_assoc, mul_inv_cancel_left] at h1 }

/-- The part of the new set on which the group acts by more than fixed points. -/
abbrev Space := Quotient (setoid f)

variable {f}

theorem mk_eq_mk {p q : H × {x : X // Good f x}} :
    Quotient.mk (setoid f) p = Quotient.mk (setoid f) q ↔ Rel f p.2 (q.1⁻¹ * p.1) q.2 :=
  ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

variable (f)

/-- The group acts on the new set by multiplication from the left. -/
instance : MulAction H (Space f) where
  smul g := Quotient.lift (fun p ↦ Quotient.mk (setoid f) (g * p.1, p.2)) fun p q h ↦
    mk_eq_mk.mpr (by
      change Rel f p.2 ((g * q.1)⁻¹ * (g * p.1)) q.2
      have h1 : (g * q.1)⁻¹ * (g * p.1) = q.1⁻¹ * p.1 := by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      rw [h1]
      exact h)
  one_smul q := by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    change Quotient.mk (setoid f) (1 * p.1, p.2) = Quotient.mk (setoid f) p
    rw [one_mul]
  mul_smul g h q := by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    change Quotient.mk (setoid f) (g * h * p.1, p.2) = Quotient.mk (setoid f) (g * (h * p.1), p.2)
    rw [mul_assoc]

theorem smul_mk (g : H) (p : H × {x : X // Good f x}) :
    g • Quotient.mk (setoid f) p = Quotient.mk (setoid f) (g * p.1, p.2) := rfl

/-- The action on the new set, with the points that are not good as fixed points. -/
def act : H →* Equiv.Perm (Space f ⊕ {x : X // ¬ Good f x}) :=
  (Equiv.Perm.sumCongrHom (Space f) {x : X // ¬ Good f x}).comp
    ((MulAction.toPermHom H (Space f)).prod 1)

theorem act_inl (g : H) (q : Space f) : act f g (Sum.inl q) = Sum.inl (g • q) := rfl

/-- The old set lies in the new one. -/
noncomputable def incl (x : X) : Space f ⊕ {x : X // ¬ Good f x} :=
  if h : Good f x then Sum.inl (Quotient.mk (setoid f) (1, ⟨x, h⟩)) else Sum.inr ⟨x, h⟩

theorem incl_of_good {x : X} (h : Good f x) :
    incl f x = Sum.inl (Quotient.mk (setoid f) (1, ⟨x, h⟩)) := dif_pos h

theorem incl_of_not_good {x : X} (h : ¬ Good f x) : incl f x = Sum.inr ⟨x, h⟩ := dif_neg h

theorem incl_injective : Function.Injective (incl f) := by
  intro x y hxy
  by_cases hx : Good f x <;> by_cases hy : Good f y
  · rw [incl_of_good f hx, incl_of_good f hy] at hxy
    have h1 : Rel f x ((1 : H)⁻¹ * 1) y :=
      (mk_eq_mk (p := ((1 : H), ⟨x, hx⟩)) (q := ((1 : H), ⟨y, hy⟩))).mp (Sum.inl.inj hxy)
    rw [inv_mul_cancel] at h1
    exact (Rel.one hx.core).unique h1
  · rw [incl_of_good f hx, incl_of_not_good f hy] at hxy
    exact absurd hxy Sum.inl_ne_inr
  · rw [incl_of_not_good f hx, incl_of_good f hy] at hxy
    exact absurd hxy Sum.inr_ne_inl
  · rw [incl_of_not_good f hx, incl_of_not_good f hy] at hxy
    exact congrArg Subtype.val (Sum.inr.inj hxy)

/-- Where `g` moves a good point `x` to `y`, the new action does the same. -/
theorem act_incl {x y : X} {g : H} (hx : Good f x) (h : Rel f x g y) :
    act f g (incl f x) = incl f y := by
  rw [incl_of_good f hx, incl_of_good f (hx.of_rel h), act_inl, smul_mk]
  refine congrArg Sum.inl (mk_eq_mk.mpr ?_)
  change Rel f x ((1 : H)⁻¹ * (g * 1)) y
  rwa [inv_one, one_mul, mul_one]

/-! ## The number of new points -/

variable [Fintype X]

noncomputable instance : Fintype (Space f) := Fintype.ofFinite _

/-- A point of the new set has at least as many names `(g, x)` as there are elements that move
`x` somewhere, so there are few points. -/
theorem card_space_le :
    Fintype.card H * Fintype.card (Space f) ≤
      Fintype.card H * Fintype.card {x : X // Good f x} +
        2 * ∑ x : {x : X // Good f x}, #(far f x) := by
  classical
  have key : ∀ q : Space f, Fintype.card H * Fintype.card H ≤
      ∑ p ∈ univ.filter (fun p : H × {x : X // Good f x} ↦ Quotient.mk (setoid f) p = q),
        (Fintype.card H + 2 * #(far f p.2)) := by
    intro q
    obtain ⟨p₀, rfl⟩ := Quotient.exists_rep q
    generalize hF : (univ.filter fun p : H × {x : X // Good f x} ↦
      Quotient.mk (setoid f) p = Quotient.mk (setoid f) p₀) = F
    have hmem : ∀ p, p ∈ F ↔ Quotient.mk (setoid f) p = Quotient.mk (setoid f) p₀ := fun p ↦ by
      rw [← hF, mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩
    have hfar : ∀ p ∈ F, #(far f p.2) = #(far f p₀.2) := fun p hp ↦
      card_far_eq (mk_eq_mk.mp ((hmem p).mp hp))
    have hcov : (univ : Finset H) ⊆ F.image (fun p ↦ p.1⁻¹ * p₀.1) ∪ far f p₀.2 := by
      intro k _
      rw [mem_union]
      by_cases hk : ∃ y, Rel f p₀.2 k y
      · obtain ⟨y, hy⟩ := hk
        have hk' : (p₀.1 * k⁻¹)⁻¹ * p₀.1 = k := by
          rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
        refine Or.inl (mem_image.mpr
          ⟨(p₀.1 * k⁻¹, ⟨y, p₀.2.2.of_rel hy⟩), (hmem _).mpr ?_, hk'⟩)
        refine (mk_eq_mk.mpr ?_).symm
        change Rel f p₀.2 ((p₀.1 * k⁻¹)⁻¹ * p₀.1) y
        rwa [hk']
      · exact Or.inr (mem_far.mpr fun y hy ↦ hk ⟨y, hy⟩)
    have h1 := card_le_card hcov
    have h2 := card_union_le (F.image fun p ↦ p.1⁻¹ * p₀.1) (far f p₀.2)
    have h3 : #(F.image fun p ↦ p.1⁻¹ * p₀.1) ≤ #F := card_image_le
    rw [card_univ] at h1
    have hsize : Fintype.card H ≤ #F + #(far f p₀.2) := by omega
    have hgood : 2 * #(far f p₀.2) < Fintype.card H := p₀.2.2
    calc Fintype.card H * Fintype.card H
        ≤ #F * (Fintype.card H + 2 * #(far f p₀.2)) := by
          nlinarith [Nat.mul_le_mul_right (Fintype.card H + 2 * #(far f p₀.2)) hsize,
            Nat.mul_le_mul_left (#(far f p₀.2)) hgood.le]
      _ = ∑ p ∈ F, (Fintype.card H + 2 * #(far f p.2)) :=
          (sum_const_nat fun p hp ↦ by rw [hfar p hp]).symm
  have htotal : Fintype.card H * Fintype.card H * Fintype.card (Space f) ≤
      Fintype.card H * (Fintype.card H * Fintype.card {x : X // Good f x} +
        2 * ∑ x : {x : X // Good f x}, #(far f x)) := by
    calc Fintype.card H * Fintype.card H * Fintype.card (Space f)
        = ∑ _q : Space f, Fintype.card H * Fintype.card H := by
          rw [sum_const, card_univ, smul_eq_mul]
          ring
      _ ≤ ∑ q : Space f,
            ∑ p ∈ univ.filter (fun p : H × {x : X // Good f x} ↦ Quotient.mk (setoid f) p = q),
              (Fintype.card H + 2 * #(far f p.2)) := sum_le_sum fun q _ ↦ key q
      _ = ∑ p : H × {x : X // Good f x}, (Fintype.card H + 2 * #(far f p.2)) :=
          sum_fiberwise _ _ _
      _ = ∑ _h : H, ∑ x : {x : X // Good f x}, (Fintype.card H + 2 * #(far f x)) :=
          Fintype.sum_prod_type _
      _ = Fintype.card H * (Fintype.card H * Fintype.card {x : X // Good f x} +
            2 * ∑ x : {x : X // Good f x}, #(far f x)) := by
          rw [sum_const, card_univ, smul_eq_mul, sum_add_distrib, sum_const, card_univ,
            smul_eq_mul, ← mul_sum]
          ring
  refine Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := H))
  rw [← mul_assoc]
  exact htotal

/-! ## The exceptional points -/

variable {f} {B : ℝ}

theorem sum_gap_le (hf : ∀ g h : H, (#{x : X | f (g * h) x ≠ f g (f h x)} : ℝ) ≤ B) (g : H) :
    ((∑ x, gap f x g (f g x) : ℕ) : ℝ) ≤ Fintype.card H * B := by
  have h1 : ∑ x, gap f x g (f g x) = ∑ t : H, #{x : X | f (t * g) x ≠ f t (f g x)} :=
    sum_card_comm fun (x : X) (t : H) ↦ f (t * g) x ≠ f t (f g x)
  rw [h1]
  exact cast_sum_le fun t ↦ hf t g

theorem card_gap_le (hf : ∀ g h : H, (#{x : X | f (g * h) x ≠ f g (f h x)} : ℝ) ≤ B) (k : ℕ)
    (g : H) : (#{x : X | Fintype.card H ≤ k * gap f x g (f g x)} : ℝ) ≤ k * B :=
  markov (fun x ↦ gap f x g (f g x)) k Fintype.card_pos (sum_gap_le hf g)

theorem card_lost_le (hf : ∀ g h : H, (#{x : X | f (g * h) x ≠ f g (f h x)} : ℝ) ≤ B) :
    (#{x : X | Fintype.card H ≤ 3 * #(lost f x)} : ℝ) ≤ 18 * B := by
  have h1 : ∑ x, #(lost f x) ≤ ∑ x, #{g : H | Fintype.card H ≤ 6 * gap f x g (f g x)} :=
    sum_le_sum fun x _ ↦ card_le_card fun g hg ↦
      mem_filter.mpr ⟨mem_univ _, mem_lost.mp hg _⟩
  have h2 : ∑ x, #{g : H | Fintype.card H ≤ 6 * gap f x g (f g x)} =
      ∑ g : H, #{x : X | Fintype.card H ≤ 6 * gap f x g (f g x)} :=
    sum_card_comm fun (x : X) (g : H) ↦ Fintype.card H ≤ 6 * gap f x g (f g x)
  have h3 : ((∑ x, #(lost f x) : ℕ) : ℝ) ≤ Fintype.card H * (((6 : ℕ) : ℝ) * B) :=
    (Nat.cast_le.mpr (h1.trans_eq h2)).trans (cast_sum_le fun g ↦ card_gap_le hf 6 g)
  have h4 := markov (fun x : X ↦ #(lost f x)) 3 Fintype.card_pos h3
  simp only [Nat.cast_ofNat] at h4
  linarith

/-- For every `g`, the relation moves almost every point `x` to `f g x`. -/
theorem card_not_rel_le (hf : ∀ g h : H, (#{x : X | f (g * h) x ≠ f g (f h x)} : ℝ) ≤ B)
    (g : H) : (#{x : X | ¬ Rel f x g (f g x)} : ℝ) ≤ 39 * B := by
  have h1 : univ.filter (fun x : X ↦ ¬ Rel f x g (f g x)) ⊆
      (univ.filter (fun x : X ↦ Fintype.card H ≤ 3 * #(lost f x)) ∪
        univ.filter fun x : X ↦ Fintype.card H ≤ 3 * #(lost f (f g x))) ∪
        univ.filter fun x : X ↦ Fintype.card H ≤ 3 * gap f x g (f g x) := by
    intro x hx
    simp only [mem_union, mem_filter, mem_univ, true_and] at hx ⊢
    by_contra hcon
    simp only [not_or, not_le] at hcon
    exact hx ⟨hcon.1.1, hcon.1.2, hcon.2⟩
  have h2 : #(univ.filter fun x : X ↦ Fintype.card H ≤ 3 * #(lost f (f g x))) =
      #(univ.filter fun x : X ↦ Fintype.card H ≤ 3 * #(lost f x)) :=
    card_equiv (f g) fun x ↦ by simp
  have h3 := ((card_le_card h1).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _)
  rw [h2] at h3
  have h4 : (#{x : X | ¬ Rel f x g (f g x)} : ℝ) ≤
      #{x : X | Fintype.card H ≤ 3 * #(lost f x)} +
        #{x : X | Fintype.card H ≤ 3 * #(lost f x)} +
          #{x : X | Fintype.card H ≤ 3 * gap f x g (f g x)} := by
    have h := (Nat.cast_le (α := ℝ)).mpr h3
    simpa only [Nat.cast_add] using h
  have h5 := card_lost_le hf
  have h6 := card_gap_le hf 3 g
  simp only [Nat.cast_ofNat] at h6
  linarith

theorem sum_far_le (hf : ∀ g h : H, (#{x : X | f (g * h) x ≠ f g (f h x)} : ℝ) ≤ B) :
    ((∑ x, #(far f x) : ℕ) : ℝ) ≤ Fintype.card H * (39 * B) := by
  have h1 : ∑ x, #(far f x) ≤ ∑ x, #{g : H | ¬ Rel f x g (f g x)} :=
    sum_le_sum fun x _ ↦ card_le_card fun g hg ↦
      mem_filter.mpr ⟨mem_univ _, mem_far.mp hg _⟩
  have h2 : ∑ x, #{g : H | ¬ Rel f x g (f g x)} = ∑ g : H, #{x : X | ¬ Rel f x g (f g x)} :=
    sum_card_comm fun (x : X) (g : H) ↦ ¬ Rel f x g (f g x)
  exact (Nat.cast_le.mpr (h1.trans_eq h2)).trans (cast_sum_le fun g ↦ card_not_rel_le hf g)

theorem card_not_good_le (hf : ∀ g h : H, (#{x : X | f (g * h) x ≠ f g (f h x)} : ℝ) ≤ B) :
    (#{x : X | ¬ Good f x} : ℝ) ≤ 78 * B := by
  have h1 := markov (fun x : X ↦ #(far f x)) 2 Fintype.card_pos (sum_far_le hf)
  have h2 : #{x : X | ¬ Good f x} ≤ #{x : X | Fintype.card H ≤ 2 * #(far f x)} :=
    card_le_card fun x hx ↦
      mem_filter.mpr ⟨mem_univ _, not_lt.mp (mem_filter.mp hx).2⟩
  have h3 : (#{x : X | ¬ Good f x} : ℝ) ≤ #{x : X | Fintype.card H ≤ 2 * #(far f x)} :=
    Nat.cast_le.mpr h2
  simp only [Nat.cast_ofNat] at h1
  linarith

/-- The new set has at most `78 B` points more than the old one. -/
theorem card_new_le (hf : ∀ g h : H, (#{x : X | f (g * h) x ≠ f g (f h x)} : ℝ) ≤ B) :
    (Fintype.card (Space f ⊕ {x : X // ¬ Good f x}) : ℝ) ≤ Fintype.card X + 78 * B := by
  have h1 : Fintype.card {x : X // Good f x} + Fintype.card {x : X // ¬ Good f x} =
      Fintype.card X := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (Good f))
  have h2 : ∑ x : {x : X // Good f x}, #(far f x) ≤ ∑ x, #(far f x) :=
    (Nat.le_add_right _ _).trans_eq
      (Fintype.sum_subtype_add_sum_subtype (Good f) fun x ↦ #(far f x))
  have h3 := card_space_le f
  have h4 : Fintype.card H * Fintype.card (Space f ⊕ {x : X // ¬ Good f x}) ≤
      Fintype.card H * Fintype.card X + 2 * ∑ x, #(far f x) := by
    rw [Fintype.card_sum, ← h1, mul_add, mul_add]
    linarith
  have h5 : (Fintype.card H : ℝ) * Fintype.card (Space f ⊕ {x : X // ¬ Good f x}) ≤
      Fintype.card H * Fintype.card X + 2 * ((∑ x, #(far f x) : ℕ) : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr h4
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h
  have h6 := sum_far_le hf
  have hN : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hN
  linarith

/-- **Finite groups are uniformly flexibly stable**, with the defect counted in points. -/
theorem exists_action (hf : ∀ g h : H, (#{x : X | f (g * h) x ≠ f g (f h x)} : ℝ) ≤ B) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (e : X ↪ Y) (θ : H →* Equiv.Perm Y),
      (Fintype.card Y : ℝ) ≤ Fintype.card X + 78 * B ∧
      ∀ g : H, (#{x : X | θ g (e x) ≠ e (f g x)} : ℝ) ≤ 117 * B := by
  let j := Fintype.equivFin (Space f ⊕ {x : X // ¬ Good f x})
  refine ⟨Fin (Fintype.card (Space f ⊕ {x : X // ¬ Good f x})), Fin.fintype _, instDecidableEqFin _,
    ⟨fun x ↦ j (incl f x), j.injective.comp (incl_injective f)⟩,
    j.permCongrHom.toMonoidHom.comp (act f), ?_, fun g ↦ ?_⟩
  · rw [Fintype.card_fin]
    exact card_new_le hf
  · have key : ∀ x, Good f x → Rel f x g (f g x) →
        j (act f g (j.symm (j (incl f x)))) = j (incl f (f g x)) := fun x hx h ↦ by
      rw [j.symm_apply_apply, act_incl f hx h]
    have h1 := card_not_good_le hf
    have h2 := card_not_rel_le hf g
    have h3 : ((#{x : X | ¬ Good f x} + #{x : X | ¬ Rel f x g (f g x)} : ℕ) : ℝ) ≤ 117 * B := by
      rw [Nat.cast_add]
      linarith
    refine le_trans (Nat.cast_le.mpr ?_) h3
    refine le_trans (card_le_card fun x hx ↦ ?_) (card_union_le _ _)
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases hG : Good f x
    · exact Or.inr fun hR ↦ (mem_filter.mp hx).2 (key x hG hR)
    · exact Or.inl hG

end FlexibleStability

/-- **Finite groups are uniformly flexibly stable** (Becker and Chapman). A map from a finite
group to the permutations of `X` with defect at most `D` is close to an action on a slightly
larger set. The constants `546` and `821` are not the best ones: `FlexibleStability.exists_action`
gives `78` and `117`. -/
theorem flexiblyStable_of_finite {H : Type*} [Group H] [Finite H] {X : Type} [Fintype X]
    [DecidableEq X] (f : H → Equiv.Perm X) {D : ℝ}
    (hf : ∀ g h : H, ((Finset.univ.filter fun x ↦ f (g * h) x ≠ f g (f h x)).card : ℝ) ≤
      D * Fintype.card X) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (e : X ↪ Y) (θ : H →* Equiv.Perm Y),
      (Fintype.card Y : ℝ) ≤ (1 + 546 * D) * Fintype.card X ∧
      ∀ g : H, ((Finset.univ.filter fun x ↦ θ g (e x) ≠ e (f g x)).card : ℝ) ≤
        821 * D * Fintype.card X := by
  cases nonempty_fintype H
  obtain ⟨Y, i₁, i₂, e, θ, h1, h2⟩ := FlexibleStability.exists_action hf
  have h0 : 0 ≤ D * Fintype.card X := (Nat.cast_nonneg _).trans (hf 1 1)
  exact ⟨Y, i₁, i₂, e, θ, by linarith, fun g ↦ (h2 g).trans (by linarith)⟩

end KerrLi
