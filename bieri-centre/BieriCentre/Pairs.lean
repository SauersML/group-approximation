/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BieriCentre.Compat
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Order.Hom.Basic
public import Mathlib.Tactic

/-!
# Pairs `(g, g*)` of linear automorphisms, and triangular ones

`ι` is a linearly ordered set, `R` a commutative ring, `V = ι →₀ R` with basis `e x`, and `pair f v`
is the sum of all `f x * v x`. Matrices are used as pairs `g = (g.1, g.2)` of linear automorphisms
of `V` with `pair (g.2 f) (g.1 v) = pair f v`; so `g.2` is the inverse transpose of `g.1`.

* `Pres`: the group of all these pairs.
* `Upper P`: upper triangular matrices, with diagonal entries in a group `P` of units.
* `Fix Q`: pairs that fix `e x` on both sides for all `x` in `Q`.
* `Tri P T = Upper P ⊓ Fix Tᶜ`: triangular matrices that live on `T`.
* `one f u d`: the matrix `v ↦ v + pair f v • u`, where `d = 1 + pair f u` is a unit.
* `exists_tri`: `Tri P T` is transitive on the pairs `(u, f)` that can be the images of `e k`.
* `perm b`: the matrix of an order automorphism `b` of `ι`.
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

open Finsupp

section Pairing

variable {ι R : Type*} [CommRing R]

/-- The basis vector of `x`. -/
noncomputable abbrev e (x : ι) : ι →₀ R := single x (1 : R)

/-- The sum of all `f x * v x`. -/
noncomputable def pair (f v : ι →₀ R) : R := Finsupp.linearCombination R (fun x => v x) f

lemma pair_add_left (f g v : ι →₀ R) : pair (f + g) v = pair f v + pair g v := map_add _ _ _

lemma pair_smul_left (a : R) (f v : ι →₀ R) : pair (a • f) v = a * pair f v := by
  rw [pair, map_smul, smul_eq_mul, pair]

lemma pair_single_left (x : ι) (a : R) (v : ι →₀ R) : pair (single x a) v = a * v x := by
  rw [pair, Finsupp.linearCombination_single, smul_eq_mul]

lemma pair_zero_left (v : ι →₀ R) : pair 0 v = 0 := map_zero _

lemma pair_zero_right (f : ι →₀ R) : pair f 0 = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => exact pair_zero_left _
  | add f g hf hg => rw [pair_add_left, hf, hg, add_zero]
  | single x a => rw [pair_single_left, Finsupp.zero_apply, mul_zero]

lemma pair_add_right (f v w : ι →₀ R) : pair f (v + w) = pair f v + pair f w := by
  induction f using Finsupp.induction_linear with
  | zero => simp only [pair_zero_left, add_zero]
  | add f g hf hg => rw [pair_add_left, hf, hg, pair_add_left, pair_add_left]; ring
  | single x a => simp only [pair_single_left, Finsupp.add_apply, mul_add]

lemma pair_comm (f v : ι →₀ R) : pair f v = pair v f := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => rw [pair_zero_right, pair_zero_left]
  | add v w hv hw => rw [pair_add_right, hv, hw, pair_add_left]
  | single x a =>
    rw [pair_single_left]
    induction f using Finsupp.induction_linear with
    | zero => rw [pair_zero_left, Finsupp.zero_apply, mul_zero]
    | add f g hf hg => rw [pair_add_left, hf, hg, Finsupp.add_apply, mul_add]
    | single y b =>
      rw [pair_single_left, single_apply_ite, single_apply_ite]
      by_cases h : x = y
      · subst h
        simp [mul_comm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, mul_zero]

lemma pair_smul_right (a : R) (f v : ι →₀ R) : pair f (a • v) = a * pair f v := by
  rw [pair_comm, pair_smul_left, pair_comm]

lemma pair_e_left (x : ι) (v : ι →₀ R) : pair (e x) v = v x := by rw [pair_single_left, one_mul]

lemma pair_e_right (x : ι) (f : ι →₀ R) : pair f (e x) = f x := by rw [pair_comm, pair_e_left]

lemma e_same (x : ι) : (e x : ι →₀ R) x = 1 := Finsupp.single_eq_same

lemma e_ne {x y : ι} (h : x ≠ y) : (e x : ι →₀ R) y = 0 := by
  classical
  rw [e, single_apply_ite, ite_eq_right h]

/-! ## Pairs of automorphisms -/

/-- Pairs of linear automorphisms. -/
abbrev Amb (ι R : Type*) [CommRing R] := ((ι →₀ R) ≃ₗ[R] (ι →₀ R)) × ((ι →₀ R) ≃ₗ[R] (ι →₀ R))

lemma mul_fst (g h : Amb ι R) (v : ι →₀ R) : (g * h).1 v = g.1 (h.1 v) := rfl

lemma mul_snd (g h : Amb ι R) (v : ι →₀ R) : (g * h).2 v = g.2 (h.2 v) := rfl

lemma inv_fst (g : Amb ι R) (v : ι →₀ R) : (g⁻¹).1 (g.1 v) = v := by
  rw [← mul_fst, inv_mul_cancel]
  rfl

lemma inv_snd (g : Amb ι R) (v : ι →₀ R) : (g⁻¹).2 (g.2 v) = v := by
  rw [← mul_snd, inv_mul_cancel]
  rfl

lemma fst_inv (g : Amb ι R) (v : ι →₀ R) : g.1 ((g⁻¹).1 v) = v := by
  rw [← mul_fst, mul_inv_cancel]
  rfl

lemma snd_inv (g : Amb ι R) (v : ι →₀ R) : g.2 ((g⁻¹).2 v) = v := by
  rw [← mul_snd, mul_inv_cancel]
  rfl

variable (ι R) in
/-- The pairs that preserve the pairing. -/
def Pres : Subgroup (Amb ι R) where
  carrier := {g | ∀ f v, pair (g.2 f) (g.1 v) = pair f v}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh f v
    rw [mul_fst, mul_snd, hg, hh]
  inv_mem' := by
    intro g hg f v
    have h := hg ((g⁻¹).2 f) ((g⁻¹).1 v)
    rw [fst_inv, snd_inv] at h
    exact h.symm

lemma pair_snd {g : Amb ι R} (hg : g ∈ Pres ι R) (f v : ι →₀ R) :
    pair (g.2 f) v = pair f ((g⁻¹).1 v) := by
  have h := hg f ((g⁻¹).1 v)
  rwa [fst_inv] at h

lemma pair_fst {g : Amb ι R} (hg : g ∈ Pres ι R) (f v : ι →₀ R) :
    pair f (g.1 v) = pair ((g⁻¹).2 f) v := by
  have h := hg ((g⁻¹).2 f) v
  rwa [snd_inv] at h

/-- The second member of a pair is determined by the first. -/
lemma pres_ext {g h : Amb ι R} (hg : g ∈ Pres ι R) (hh : h ∈ Pres ι R)
    (h1 : ∀ x, g.1 (e x) = h.1 (e x)) : g = h := by
  have h2 : g.1 = h.1 := by
    apply LinearEquiv.toLinearMap_injective
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    exact h1 x
  refine Prod.ext h2 (LinearEquiv.ext fun f => Finsupp.ext fun x => ?_)
  have h3 : (g⁻¹).1 (e x) = (h⁻¹).1 (e x) := by
    have h4 : g.1 ((h⁻¹).1 (e x)) = e x := by rw [h2, fst_inv]
    rw [← h4, inv_fst, h4]
  rw [← pair_e_right x (g.2 f), ← pair_e_right x (h.2 f), pair_snd hg, pair_snd hh, h3]

/-- If `g.2` fixes `e x`, then `g.1` does not change the coordinate at `x`. -/
lemma fst_coord {g : Amb ι R} (hg : g ∈ Pres ι R) {x : ι} (h : g.2 (e x) = e x) (v : ι →₀ R) :
    g.1 v x = v x := by
  have h1 := hg (e x) v
  rwa [h, pair_e_left, pair_e_left] at h1

/-- If `g.1` fixes `e x`, then `g.2` does not change the coordinate at `x`. -/
lemma snd_coord {g : Amb ι R} (hg : g ∈ Pres ι R) {x : ι} (h : g.1 (e x) = e x) (f : ι →₀ R) :
    g.2 f x = f x := by
  have h1 := hg f (e x)
  rwa [h, pair_e_right, pair_e_right] at h1

/-- The pairs that fix the basis vectors of `Q` on both sides. -/
def Fix (Q : Set ι) : Subgroup (Amb ι R) where
  carrier := {g | ∀ x ∈ Q, g.1 (e x) = e x ∧ g.2 (e x) = e x}
  one_mem' := fun _ _ => ⟨rfl, rfl⟩
  mul_mem' := by
    intro g h hg hh x hx
    rw [mul_fst, mul_snd, (hh x hx).1, (hh x hx).2]
    exact hg x hx
  inv_mem' := by
    intro g hg x hx
    constructor
    · conv_lhs => rw [← (hg x hx).1]
      exact inv_fst g _
    · conv_lhs => rw [← (hg x hx).2]
      exact inv_snd g _

lemma eq_sum (v : ι →₀ R) : v = ∑ y ∈ v.support, v y • e y := by
  have h : ∑ y ∈ v.support, single y (v y) = v := Finsupp.sum_single v
  have h' : ∑ y ∈ v.support, v y • (e y : ι →₀ R) = ∑ y ∈ v.support, single y (v y) :=
    Finset.sum_congr rfl fun y _ => by rw [e, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h', h]

/-- The coordinates of an image. -/
lemma map_coord (L : (ι →₀ R) ≃ₗ[R] (ι →₀ R)) (v : ι →₀ R) (s : ι) :
    L v s = ∑ y ∈ v.support, v y * L (e y) s := by
  have h : L v = ∑ y ∈ v.support, v y • L (e y) := by
    have h1 := congrArg L (eq_sum v)
    rw [map_sum] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun y _ => map_smul L _ _
  rw [h, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun y _ => by rw [Finsupp.smul_apply, smul_eq_mul]

/-! ## Matrices that differ from the identity by a matrix of rank one -/

/-- The automorphism `v ↦ v + pair f v • u`, where `d = 1 + pair f u` is a unit. -/
noncomputable def oneAux (f u : ι →₀ R) (d : Rˣ) (h : 1 + pair f u = d) :
    (ι →₀ R) ≃ₗ[R] (ι →₀ R) where
  toFun v := v + pair f v • u
  map_add' v w := by
    rw [pair_add_right, add_smul]
    abel
  map_smul' a v := by
    rw [pair_smul_right, RingHom.id_apply, smul_add, smul_smul]
  invFun v := v - ((d⁻¹ : Rˣ) * pair f v : R) • u
  left_inv v := by
    have h1 : ((d⁻¹ : Rˣ) * pair f (v + pair f v • u) : R) = pair f v := by
      rw [pair_add_right, pair_smul_right, show pair f v + pair f v * pair f u =
        (1 + pair f u) * pair f v by ring, h, ← mul_assoc, Units.inv_mul, one_mul]
    change v + pair f v • u - ((d⁻¹ : Rˣ) * pair f (v + pair f v • u) : R) • u = v
    rw [h1, add_sub_cancel_right]
  right_inv v := by
    have h2 : pair f u = (d : R) - 1 := by rw [← h]; ring
    have h1 : pair f (v - ((d⁻¹ : Rˣ) * pair f v : R) • u) = (d⁻¹ : Rˣ) * pair f v := by
      rw [sub_eq_add_neg, ← neg_smul, pair_add_right, pair_smul_right, h2]
      have h3 : ((d⁻¹ : Rˣ) : R) * d = 1 := Units.inv_mul d
      linear_combination (-(pair f v)) * h3
    change v - ((d⁻¹ : Rˣ) * pair f v : R) • u +
      pair f (v - ((d⁻¹ : Rˣ) * pair f v : R) • u) • u = v
    rw [h1, sub_add_cancel]

lemma one_dual (f u : ι →₀ R) (d : Rˣ) (h : 1 + pair f u = d) :
    1 + pair (-((d⁻¹ : Rˣ) : R) • u) f = (d⁻¹ : Rˣ) := by
  have h2 : pair f u = (d : R) - 1 := by rw [← h]; ring
  have h3 : ((d⁻¹ : Rˣ) : R) * d = 1 := Units.inv_mul d
  rw [pair_smul_left, pair_comm u f, h2]
  linear_combination -h3

/-- The pair with first member `v ↦ v + pair f v • u`, where `d = 1 + pair f u` is a unit. -/
noncomputable def one (f u : ι →₀ R) (d : Rˣ) (h : 1 + pair f u = d) : Amb ι R :=
  (oneAux f u d h, oneAux (-((d⁻¹ : Rˣ) : R) • u) f d⁻¹ (one_dual f u d h))

lemma one_fst (f u : ι →₀ R) (d : Rˣ) (h : 1 + pair f u = d) (v : ι →₀ R) :
    (one f u d h).1 v = v + pair f v • u := rfl

lemma one_snd (f u : ι →₀ R) (d : Rˣ) (h : 1 + pair f u = d) (w : ι →₀ R) :
    (one f u d h).2 w = w - (((d⁻¹ : Rˣ) : R) * pair w u) • f := by
  change w + pair (-((d⁻¹ : Rˣ) : R) • u) w • f = _
  rw [pair_smul_left, pair_comm u w, neg_mul, neg_smul, sub_eq_add_neg]

lemma one_mem_pres (f u : ι →₀ R) (d : Rˣ) (h : 1 + pair f u = d) : one f u d h ∈ Pres ι R := by
  intro w v
  have h2 : pair f u = (d : R) - 1 := by rw [← h]; ring
  have h3 : ((d⁻¹ : Rˣ) : R) * d = 1 := Units.inv_mul d
  rw [one_fst, one_snd, sub_eq_add_neg, ← neg_smul, pair_add_left, pair_add_right, pair_add_right,
    pair_smul_left, pair_smul_right, pair_smul_left, pair_smul_right, h2]
  linear_combination (-(pair w u * pair f v)) * h3

lemma one_mem_fix {f u : ι →₀ R} {d : Rˣ} {h : 1 + pair f u = d} {Q : Set ι}
    (hQ : ∀ x ∈ Q, f x = 0 ∧ u x = 0) : one f u d h ∈ (Fix Q : Subgroup (Amb ι R)) := by
  intro x hx
  constructor
  · rw [one_fst, pair_e_right, (hQ x hx).1, zero_smul, add_zero]
  · rw [one_snd, pair_e_left, (hQ x hx).2, mul_zero, zero_smul, sub_zero]

end Pairing

/-! ## Triangular matrices -/

section Triangular

variable {ι R : Type*} [LinearOrder ι] [CommRing R]

/-- All coordinates above `x` are zero. -/
def Low (x : ι) (v : ι →₀ R) : Prop := ∀ s, x < s → v s = 0

/-- All coordinates below `x` are zero. -/
def High (x : ι) (f : ι →₀ R) : Prop := ∀ s, s < x → f s = 0

lemma low_e (x : ι) : Low x (e x : ι →₀ R) := fun _ hs => e_ne (ne_of_lt hs)

lemma high_e (x : ι) : High x (e x : ι →₀ R) := fun _ hs => e_ne (ne_of_gt hs)

lemma pair_high_low {k : ι} {f v : ι →₀ R} (hf : High k f) (hv : Low k v) :
    pair f v = f k * v k := by
  classical
  rw [pair, Finsupp.linearCombination_apply, Finsupp.sum]
  refine (Finset.sum_eq_single k (fun y _ hy => ?_) fun hk => ?_).trans (smul_eq_mul _ _)
  · rcases lt_or_gt_of_ne hy with h | h
    · rw [hf y h, zero_smul]
    · rw [hv y h, smul_zero]
  · rw [Finsupp.notMem_support_iff.1 hk, zero_smul]

lemma low_map {L : (ι →₀ R) ≃ₗ[R] (ι →₀ R)} (hL : ∀ x, Low x (L (e x))) {x : ι} {v : ι →₀ R}
    (hv : Low x v) : Low x (L v) := by
  intro s hs
  rw [map_coord]
  refine Finset.sum_eq_zero fun y _ => ?_
  rcases lt_or_ge x y with h | h
  · rw [hv y h, zero_mul]
  · rw [hL y s (lt_of_le_of_lt h hs), mul_zero]

lemma low_diag {L : (ι →₀ R) ≃ₗ[R] (ι →₀ R)} (hL : ∀ x, Low x (L (e x))) {x : ι} {v : ι →₀ R}
    (hv : Low x v) : L v x = v x * L (e x) x := by
  rw [map_coord]
  refine Finset.sum_eq_single x (fun y _ hy => ?_) fun hx => ?_
  · rcases lt_or_gt_of_ne hy with h | h
    · rw [hL y x h, mul_zero]
    · rw [hv y h, zero_mul]
  · rw [Finsupp.notMem_support_iff.1 hx, zero_mul]

lemma high_map {L : (ι →₀ R) ≃ₗ[R] (ι →₀ R)} (hL : ∀ x, High x (L (e x))) {x : ι} {v : ι →₀ R}
    (hv : High x v) : High x (L v) := by
  intro s hs
  rw [map_coord]
  refine Finset.sum_eq_zero fun y _ => ?_
  rcases lt_or_ge y x with h | h
  · rw [hv y h, zero_mul]
  · rw [hL y s (lt_of_lt_of_le hs h), mul_zero]

lemma high_diag {L : (ι →₀ R) ≃ₗ[R] (ι →₀ R)} (hL : ∀ x, High x (L (e x))) {x : ι} {v : ι →₀ R}
    (hv : High x v) : L v x = v x * L (e x) x := by
  rw [map_coord]
  refine Finset.sum_eq_single x (fun y _ hy => ?_) fun hx => ?_
  · rcases lt_or_gt_of_ne hy with h | h
    · rw [hv y h, zero_mul]
    · rw [hL y x h, mul_zero]
  · rw [Finsupp.notMem_support_iff.1 hx, zero_mul]

/-- A triangular matrix with units on the diagonal does not lower the leading index. -/
lemma low_of_map {L : (ι →₀ R) ≃ₗ[R] (ι →₀ R)} (hL : ∀ x, Low x (L (e x)))
    (hu : ∀ x, ∃ c : Rˣ, L (e x) x = c) {x : ι} {v : ι →₀ R} (hv : Low x (L v)) : Low x v := by
  intro s hs
  by_contra h0
  have hne : (v.support.filter fun y => x < y).Nonempty :=
    ⟨s, Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h0, hs⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hne)
  have h3 : Low ((v.support.filter fun y => x < y).max' hne) v := by
    intro y hy
    by_contra h4
    exact absurd (Finset.le_max' _ y (Finset.mem_filter.2
      ⟨Finsupp.mem_support_iff.2 h4, h2.trans hy⟩)) (not_le.2 hy)
  obtain ⟨c, hc⟩ := hu ((v.support.filter fun y => x < y).max' hne)
  have h5 := hv _ h2
  rw [low_diag hL h3, hc] at h5
  have h6 : v ((v.support.filter fun y => x < y).max' hne) = 0 := by
    have h7 := congrArg (fun a => a * ((c⁻¹ : Rˣ) : R)) h5
    simpa only [mul_assoc, Units.mul_inv, mul_one, zero_mul] using h7
  exact Finsupp.mem_support_iff.1 h1 h6

/-- Upper triangular matrices with diagonal entries in `P`. -/
def Upper (P : Subgroup Rˣ) : Subgroup (Amb ι R) where
  carrier := {g | g ∈ Pres ι R ∧ ∀ x, Low x (g.1 (e x)) ∧ ∃ c ∈ P, g.1 (e x) x = ((c : Rˣ) : R)}
  one_mem' := ⟨Subgroup.one_mem _, fun x => ⟨low_e x, 1, P.one_mem, by
    rw [Units.val_one]
    exact e_same x⟩⟩
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    refine ⟨Subgroup.mul_mem _ hg hh, fun x => ⟨?_, ?_⟩⟩
    · rw [mul_fst]
      exact low_map (fun y => (hg' y).1) (hh' x).1
    · obtain ⟨c, hc, h1⟩ := (hh' x).2
      obtain ⟨c', hc', h2⟩ := (hg' x).2
      refine ⟨c * c', P.mul_mem hc hc', ?_⟩
      rw [mul_fst, low_diag (fun y => (hg' y).1) (hh' x).1, h1, h2, Units.val_mul]
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    refine ⟨Subgroup.inv_mem _ hg, fun x => ?_⟩
    have hu : ∀ y, ∃ c : Rˣ, g.1 (e y) y = c := fun y => by
      obtain ⟨c, _, h⟩ := (hg' y).2
      exact ⟨c, h⟩
    have h1 : Low x ((g⁻¹).1 (e x)) := by
      refine low_of_map (fun y => (hg' y).1) hu ?_
      rw [fst_inv]
      exact low_e x
    obtain ⟨c, hc, h2⟩ := (hg' x).2
    refine ⟨h1, c⁻¹, P.inv_mem hc, ?_⟩
    have h3 := low_diag (fun y => (hg' y).1) h1
    rw [fst_inv, e_same, h2] at h3
    calc (g⁻¹).1 (e x) x = (g⁻¹).1 (e x) x * c * ((c⁻¹ : Rˣ) : R) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = ((c⁻¹ : Rˣ) : R) := by rw [← h3, one_mul]

variable {P : Subgroup Rˣ}

lemma upper_pres {g : Amb ι R} (hg : g ∈ Upper P) : g ∈ Pres ι R := hg.1

lemma upper_low {g : Amb ι R} (hg : g ∈ Upper P) (x : ι) : Low x (g.1 (e x)) := (hg.2 x).1

/-- The inverse transpose is lower triangular. -/
lemma upper_high {g : Amb ι R} (hg : g ∈ Upper P) (x : ι) : High x (g.2 (e x)) := by
  intro s hs
  rw [← pair_e_right s (g.2 (e x)), pair_snd hg.1, pair_e_left]
  exact upper_low (Subgroup.inv_mem _ hg) s x hs

/-- The diagonal entries of `g.1` and `g.2` are inverse to each other. -/
lemma upper_diag {g : Amb ι R} (hg : g ∈ Upper P) (x : ι) :
    ∃ c ∈ P, g.1 (e x) x = ((c : Rˣ) : R) ∧ g.2 (e x) x = ((c⁻¹ : Rˣ) : R) := by
  obtain ⟨c, hc, h1⟩ := (hg.2 x).2
  refine ⟨c, hc, h1, ?_⟩
  have h2 := hg.1 (e x) (e x)
  rw [pair_high_low (upper_high hg x) (upper_low hg x), h1, pair_e_left, e_same] at h2
  calc g.2 (e x) x = g.2 (e x) x * c * ((c⁻¹ : Rˣ) : R) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
    _ = ((c⁻¹ : Rˣ) : R) := by rw [h2, one_mul]

lemma one_mem_upper {f u : ι →₀ R} {d : Rˣ} {h : 1 + pair f u = d}
    (hfu : ∀ x, f x = 0 ∨ (Low x u ∧ ∃ c ∈ P, 1 + f x * u x = ((c : Rˣ) : R))) :
    one f u d h ∈ (Upper P : Subgroup (Amb ι R)) := by
  refine ⟨one_mem_pres f u d h, fun x => ?_⟩
  rw [one_fst, pair_e_right]
  rcases hfu x with h0 | ⟨h1, c, hc, h2⟩
  · rw [h0, zero_smul, add_zero]
    exact ⟨low_e x, 1, P.one_mem, by rw [Units.val_one]; exact e_same x⟩
  · refine ⟨fun s hs => ?_, c, hc, ?_⟩
    · rw [Finsupp.add_apply, Finsupp.smul_apply, low_e x s hs, h1 s hs, smul_zero, add_zero]
    · rw [Finsupp.add_apply, Finsupp.smul_apply, e_same, smul_eq_mul, h2]

/-- Triangular matrices that live on `T`. -/
noncomputable def Tri (P : Subgroup Rˣ) (T : Finset ι) : Subgroup (Amb ι R) :=
  Upper P ⊓ Fix {x | x ∉ T}

lemma tri_mono {T T' : Finset ι} (h : T ⊆ T') : (Tri P T : Subgroup (Amb ι R)) ≤ Tri P T' :=
  fun _ hg => ⟨hg.1, fun x hx => hg.2 x fun hx' => hx (h hx')⟩

/-- The stabilizer of the two basis vectors at `k`. -/
lemma mem_tri_erase {T : Finset ι} {k : ι} {g : Amb ι R} (hg : g ∈ Tri P T)
    (h1 : g.1 (e k) = e k) (h2 : g.2 (e k) = e k) : g ∈ Tri P (T.erase k) := by
  refine ⟨hg.1, fun x hx => ?_⟩
  by_cases h : x = k
  · subst h
    exact ⟨h1, h2⟩
  · exact hg.2 x fun hx' => hx (Finset.mem_erase.2 ⟨h, hx'⟩)

/-- **Transitivity.** If `u` and `f` live on `T` and look like the images of `e k` under a matrix
in `Tri P T` and under its inverse transpose, then they are such images. -/
lemma exists_tri {T : Finset ι} {k : ι} {u f : ι →₀ R} (hu : Low k u) (hf : High k f)
    (hc : ∃ c ∈ P, u k = ((c : Rˣ) : R) ∧ f k = ((c⁻¹ : Rˣ) : R))
    (hT : ∀ x, x ∉ T → u x = 0 ∧ f x = 0) (hk : k ∈ T) :
    ∃ g ∈ (Tri P T : Subgroup (Amb ι R)), g.1 (e k) = u ∧ g.2 (e k) = f := by
  obtain ⟨c, hcP, hcu, hcf⟩ := hc
  have hcc : ((c⁻¹ : Rˣ) : R) * c = 1 := Units.inv_mul c
  have hkT : ∀ x, x ∉ T → k ≠ x := fun x hx h => hx (h ▸ hk)
  -- the first factor sends `e k` to `u`
  have hA : 1 + pair (e k) (u - e k) = (c : R) := by
    rw [pair_e_left, Finsupp.sub_apply, e_same, hcu]
    ring
  -- the second one fixes `u` and corrects the other side
  have hB : 1 + pair (f - ((c⁻¹ : Rˣ) : R) • e k) (-(c : R) • e k) = ((1 : Rˣ) : R) := by
    rw [pair_smul_right, pair_e_right, Finsupp.sub_apply, Finsupp.smul_apply, e_same, hcf,
      smul_eq_mul, mul_one, sub_self, mul_zero, add_zero, Units.val_one]
  have hfu : pair f u = 1 := by rw [pair_high_low hf hu, hcu, hcf, hcc]
  refine ⟨one _ _ 1 hB * one _ _ c hA, Subgroup.mul_mem _ ⟨one_mem_upper fun x => ?_,
    one_mem_fix fun x hx => ?_⟩ ⟨one_mem_upper fun x => ?_, one_mem_fix fun x hx => ?_⟩, ?_, ?_⟩
  · rcases lt_trichotomy x k with h | h | h
    · left
      rw [Finsupp.sub_apply, Finsupp.smul_apply, hf x h, e_ne (ne_of_gt h), smul_zero, sub_zero]
    · left
      subst h
      rw [Finsupp.sub_apply, Finsupp.smul_apply, e_same, hcf, smul_eq_mul, mul_one, sub_self]
    · right
      refine ⟨fun s hs => ?_, 1, P.one_mem, ?_⟩
      · rw [Finsupp.smul_apply, e_ne (ne_of_lt (h.trans hs)), smul_zero]
      · rw [Finsupp.smul_apply, e_ne (ne_of_lt h), smul_zero, mul_zero, add_zero, Units.val_one]
  · rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply, e_ne (hkT x hx), (hT x hx).2,
      smul_zero, smul_zero, sub_zero]
    exact ⟨rfl, rfl⟩
  · by_cases h : k = x
    · right
      subst h
      refine ⟨fun s hs => ?_, c, hcP, ?_⟩
      · rw [Finsupp.sub_apply, hu s hs, low_e k s hs, sub_zero]
      · rw [Finsupp.sub_apply, e_same, hcu]
        ring
    · left
      exact e_ne h
  · rw [Finsupp.sub_apply, e_ne (hkT x hx), (hT x hx).1, sub_zero]
    exact ⟨rfl, rfl⟩
  · rw [mul_fst, one_fst, one_fst, pair_e_left, e_same, one_smul, add_sub_cancel, sub_eq_add_neg,
      ← neg_smul, pair_add_left, pair_smul_left, pair_e_left, hfu, hcu, neg_mul, hcc,
      add_neg_cancel, zero_smul, add_zero]
  · have h1 : e k - (((c⁻¹ : Rˣ) : R) * pair (e k) (u - e k)) • (e k : ι →₀ R) =
        ((c⁻¹ : Rˣ) : R) • e k := by
      have h2 : ((c⁻¹ : Rˣ) : R) * pair (e k) (u - e k) = 1 - ((c⁻¹ : Rˣ) : R) := by
        rw [pair_e_left, Finsupp.sub_apply, e_same, hcu]
        linear_combination hcc
      rw [h2, sub_smul, one_smul, sub_sub_cancel]
    rw [mul_snd, one_snd _ _ c hA, h1, one_snd _ _ 1 hB]
    have h3 : (((1 : Rˣ)⁻¹ : Rˣ) : R) * pair (((c⁻¹ : Rˣ) : R) • e k) (-(c : R) • e k) = -1 := by
      rw [inv_one, Units.val_one, one_mul, pair_smul_left, pair_smul_right, pair_e_left, e_same]
      linear_combination -hcc
    rw [h3, neg_smul, one_smul, sub_neg_eq_add, add_sub_cancel]

/-! ## Permutation matrices -/

/-- The matrix of an order automorphism. -/
noncomputable def perm (b : ι ≃o ι) : Amb ι R :=
  (Finsupp.domLCongr b.toEquiv, Finsupp.domLCongr b.toEquiv)

lemma perm_e (b : ι ≃o ι) (x : ι) : (perm b : Amb ι R).1 (e x) = e (b x) :=
  Finsupp.domLCongr_single _ _ _

lemma perm_e' (b : ι ≃o ι) (x : ι) : (perm b : Amb ι R).2 (e x) = e (b x) :=
  Finsupp.domLCongr_single _ _ _

lemma perm_coord (b : ι ≃o ι) (v : ι →₀ R) (x : ι) :
    (perm b : Amb ι R).1 v (b x) = v x := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.zero_apply, Finsupp.zero_apply]
  | add v w hv hw => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hv, hw]
  | single y a =>
    have h : (perm b : Amb ι R).1 (single y a) = single (b y) a := Finsupp.domLCongr_single _ _ _
    rw [h, single_apply_ite, single_apply_ite]
    by_cases hxy : y = x
    · rw [ite_eq_left hxy, ite_eq_left (congrArg b hxy)]
    · rw [ite_eq_right hxy, ite_eq_right fun h => hxy (b.injective h)]

lemma perm_mem_pres (b : ι ≃o ι) : (perm b : Amb ι R) ∈ Pres ι R := by
  intro f v
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero, pair_zero_left, pair_zero_left]
  | add f g hf hg => rw [map_add, pair_add_left, pair_add_left, hf, hg]
  | single y a =>
    have h : (perm b : Amb ι R).2 (single y a) = single (b y) a := Finsupp.domLCongr_single _ _ _
    rw [h, pair_single_left, pair_single_left, perm_coord]

lemma perm_mul (b b' : ι ≃o ι) : (perm (b * b') : Amb ι R) = perm b * perm b' := by
  refine pres_ext (perm_mem_pres _) (Subgroup.mul_mem _ (perm_mem_pres _) (perm_mem_pres _))
    fun x => ?_
  rw [mul_fst, perm_e, perm_e, perm_e]
  rfl

lemma perm_one : (perm (1 : ι ≃o ι) : Amb ι R) = 1 := by
  refine pres_ext (perm_mem_pres _) (Subgroup.one_mem _) fun x => ?_
  rw [perm_e]
  rfl

end Triangular

end BieriCentre
