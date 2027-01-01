/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Cut

/-!
# A criterion for the barycentric subdivision to embed

The injectivity part of `lem:Lsharp` of the written proof.  Let `f v` be affine functions, one for each
vertex `v`, and `a S` a point for each simplex `S`, at which the smallest of the numbers `f v (a S)` is
taken exactly by the vertices of `S`.  Then the map from the barycentric subdivision that sends the
barycentre of `S` to `a S` is injective (`weights_unique`).
-/

@[expose] public section

open Set
open scoped BigOperators

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {V : Type*} [Fintype V] [DecidableEq V]

/-- The point `a S` lies where exactly the vertices of `S` are smallest. -/
def IsMinimalAt (f : V → E →ᵃ[ℝ] ℝ) (S : Finset V) (x : E) : Prop :=
  S.Nonempty ∧ (∀ u ∈ S, ∀ v ∈ S, f u x = f v x) ∧ ∀ v ∈ S, ∀ u ∉ S, f v x < f u x

/-- Barycentric coordinates in the subdivision: nonnegative weights on a chain of simplices. -/
structure IsPoint (K : Finset V → Prop) (w : Finset V → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ w S
  sum : ∑ S, w S = 1
  mem : ∀ S, w S ≠ 0 → K S
  chain : ∀ S T, w S ≠ 0 → w T ≠ 0 → S ⊆ T ∨ T ⊆ S

variable {K : Finset V → Prop} {f : V → E →ᵃ[ℝ] ℝ} {a : Finset V → E}

/-- The point with the weights `w`. -/
def point (a : Finset V → E) (w : Finset V → ℝ) : E := ∑ S, w S • a S

theorem exists_least {w : Finset V → ℝ} (hw : IsPoint K w) (T : Finset (Finset V))
    (hT : ∀ S ∈ T, w S ≠ 0) (hne : T.Nonempty) : ∃ S₀ ∈ T, ∀ S ∈ T, S₀ ⊆ S := by
  obtain ⟨S₀, h0, hmin⟩ := T.exists_min_image Finset.card hne
  refine ⟨S₀, h0, fun S hS => ?_⟩
  rcases hw.chain S₀ S (hT _ h0) (hT _ hS) with h | h
  · exact h
  · rw [Finset.eq_of_subset_of_card_le h (hmin S hS)]

/-- The difference `f u - f v` at a point is the mean of the differences at the `a S`. -/
theorem diff_point {w : Finset V → ℝ} (hw : IsPoint K w) (u v : V) :
    f u (point a w) - f v (point a w) = ∑ S, w S * (f u (a S) - f v (a S)) := by
  rw [point, affine_sum (f u) Finset.univ w a hw.sum, affine_sum (f v) Finset.univ w a hw.sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun S _ => by ring

variable (ha : ∀ S, K S → IsMinimalAt f S (a S))

include ha in
/-- The least simplex of the support is the set of the smallest vertices at the point, and its weight
is the largest number that the differences allow. -/
theorem least_spec {w : Finset V → ℝ} (hw : IsPoint K w) :
    ∃ S₀ : Finset V, w S₀ ≠ 0 ∧ K S₀ ∧ (∀ S, w S ≠ 0 → S₀ ⊆ S) ∧
      (∀ v ∈ S₀, ∀ u ∈ S₀, f u (point a w) - f v (point a w) = 0) ∧
      (∀ v ∈ S₀, ∀ u ∉ S₀, 0 < f u (point a w) - f v (point a w) ∧
        w S₀ * (f u (a S₀) - f v (a S₀)) ≤ f u (point a w) - f v (point a w)) ∧
      (w S₀ < 1 → ∀ v ∈ S₀, ∃ u ∉ S₀,
        f u (point a w) - f v (point a w) = w S₀ * (f u (a S₀) - f v (a S₀))) := by
  classical
  set T : Finset (Finset V) := Finset.univ.filter fun S => w S ≠ 0 with hT
  have memT : ∀ S, S ∈ T ↔ w S ≠ 0 := fun S => by simp [hT]
  have hTne : T.Nonempty := by
    by_contra h
    have h0 : ∑ S, w S = 0 := Finset.sum_eq_zero fun S _ => by
      by_contra hS
      exact h ⟨S, (memT S).2 hS⟩
    rw [hw.sum] at h0
    exact one_ne_zero h0
  obtain ⟨S₀, h0T, h0le⟩ := exists_least hw T (fun S hS => (memT S).1 hS) hTne
  have h0 : w S₀ ≠ 0 := (memT _).1 h0T
  have hsub : ∀ S, w S ≠ 0 → S₀ ⊆ S := fun S hS => h0le S ((memT S).2 hS)
  have h0pos : 0 < w S₀ := lt_of_le_of_ne (hw.nonneg _) (Ne.symm h0)
  have term_nonneg : ∀ v ∈ S₀, ∀ u, ∀ S, 0 ≤ w S * (f u (a S) - f v (a S)) := by
    intro v hv u S
    by_cases hS : w S = 0
    · rw [hS, zero_mul]
    refine mul_nonneg (hw.nonneg _) ?_
    obtain ⟨-, heq, hlt⟩ := ha S (hw.mem S hS)
    by_cases hu : u ∈ S
    · rw [heq u hu v (hsub S hS hv), sub_self]
    · exact (sub_pos.2 (hlt v (hsub S hS hv) u hu)).le
  refine ⟨S₀, h0, hw.mem _ h0, hsub, fun v hv u hu => ?_, fun v hv u hu => ?_, fun hlt v hv => ?_⟩
  · rw [diff_point hw]
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hS : w S = 0
    · rw [hS, zero_mul]
    rw [(ha S (hw.mem S hS)).2.1 u (hsub S hS hu) v (hsub S hS hv), sub_self, mul_zero]
  · have h1 : w S₀ * (f u (a S₀) - f v (a S₀)) ≤ ∑ S, w S * (f u (a S) - f v (a S)) :=
      Finset.single_le_sum (f := fun S => w S * (f u (a S) - f v (a S)))
        (fun S _ => term_nonneg v hv u S) (Finset.mem_univ S₀)
    have h2 : 0 < f u (a S₀) - f v (a S₀) := sub_pos.2 ((ha _ (hw.mem _ h0)).2.2 v hv u hu)
    rw [diff_point hw]
    exact ⟨(mul_pos h0pos h2).trans_le h1, h1⟩
  · have hrest : (T.erase S₀).Nonempty := by
      by_contra h
      have h1 : ∑ S, w S = w S₀ := by
        refine Finset.sum_eq_single S₀ (fun S _ hS => ?_) fun h => absurd (Finset.mem_univ _) h
        by_contra hS'
        exact h ⟨S, Finset.mem_erase.2 ⟨hS, (memT S).2 hS'⟩⟩
      rw [hw.sum] at h1
      linarith
    obtain ⟨S₁, h1T, h1le⟩ := exists_least hw (T.erase S₀)
      (fun S hS => (memT S).1 (Finset.mem_of_mem_erase hS)) hrest
    have h10 : S₁ ≠ S₀ := Finset.ne_of_mem_erase h1T
    have h1w : w S₁ ≠ 0 := (memT _).1 (Finset.mem_of_mem_erase h1T)
    obtain ⟨u, hu1, hu0⟩ := Finset.not_subset.1 fun h : S₁ ⊆ S₀ =>
      h10 (h.antisymm (hsub _ h1w))
    refine ⟨u, hu0, ?_⟩
    rw [diff_point hw]
    refine Finset.sum_eq_single S₀ (fun S _ hS => ?_) fun h => absurd (Finset.mem_univ _) h
    by_cases hS' : w S = 0
    · rw [hS', zero_mul]
    have hS1 : S₁ ⊆ S := h1le S (Finset.mem_erase.2 ⟨hS, (memT S).2 hS'⟩)
    rw [(ha S (hw.mem S hS')).2.1 u (hS1 hu1) v (hsub S hS' hv), sub_self, mul_zero]

include ha in
/-- **The subdivision embeds**: a point has only one set of barycentric coordinates. -/
theorem weights_unique {w w' : Finset V → ℝ} (hw : IsPoint K w) (hw' : IsPoint K w')
    (h : point a w = point a w') : w = w' := by
  classical
  induction hn : (Finset.univ.filter fun S => w S ≠ 0).card using Nat.strong_induction_on
    generalizing w w' with
  | _ n ih =>
    obtain ⟨S₀, h0, hK0, hsub, hz, hle, heq⟩ := least_spec ha hw
    obtain ⟨S₀', h0', hK0', hsub', hz', hle', heq'⟩ := least_spec ha hw'
    -- the least simplices agree
    have hS : S₀ = S₀' := by
      have key : ∀ (A B : Finset V), A.Nonempty → B.Nonempty →
          (∀ v ∈ A, ∀ u ∈ A, f u (point a w) - f v (point a w) = 0) →
          (∀ v ∈ A, ∀ u ∉ A, 0 < f u (point a w) - f v (point a w)) →
          (∀ v ∈ B, ∀ u ∉ B, 0 < f u (point a w) - f v (point a w)) → A ⊆ B := by
        intro A B hA hB hAz hAp hBp u hu
        by_contra huB
        obtain ⟨v, hv⟩ := hB
        have h1 := hBp v hv u huB
        by_cases hvA : v ∈ A
        · rw [hAz v hvA u hu] at h1
          exact lt_irrefl _ h1
        · have h2 := hAp u hu v hvA
          linarith
      refine Finset.Subset.antisymm ?_ ?_
      · refine key _ _ (ha _ hK0).1 (ha _ hK0').1 hz (fun v hv u hu => (hle v hv u hu).1) ?_
        rw [h]
        exact fun v hv u hu => (hle' v hv u hu).1
      · refine key _ _ (ha _ hK0').1 (ha _ hK0).1 ?_ ?_ (fun v hv u hu => (hle v hv u hu).1)
        · rw [h]
          exact hz'
        · rw [h]
          exact fun v hv u hu => (hle' v hv u hu).1
    subst hS
    have le_one : ∀ {z : Finset V → ℝ}, IsPoint K z → z S₀ ≤ 1 := fun {z} hz => by
      rw [← hz.sum]
      exact Finset.single_le_sum (fun S _ => hz.nonneg S) (Finset.mem_univ _)
    -- and so do their weights
    obtain ⟨v, hv⟩ := (ha _ hK0).1
    have hpos : ∀ u ∉ S₀, 0 < f u (a S₀) - f v (a S₀) := fun u hu =>
      sub_pos.2 ((ha _ hK0).2.2 v hv u hu)
    have hweq : w S₀ = w' S₀ := by
      rcases lt_trichotomy (w S₀) (w' S₀) with hlt | he | hlt
      · obtain ⟨u, hu, e⟩ := heq (hlt.trans_le (le_one hw')) v hv
        have h1 := (hle' v hv u hu).2
        rw [← h, e] at h1
        exact absurd h1 (not_le.2 (mul_lt_mul_of_pos_right hlt (hpos u hu)))
      · exact he
      · obtain ⟨u, hu, e⟩ := heq' (hlt.trans_le (le_one hw)) v hv
        have h1 := (hle v hv u hu).2
        rw [h, e] at h1
        exact absurd h1 (not_le.2 (mul_lt_mul_of_pos_right hlt (hpos u hu)))
    -- the rest
    have split : ∀ {z : Finset V → ℝ}, IsPoint K z → ∀ S, S ≠ S₀ → z S ≤ 1 - z S₀ :=
      fun {z} hz S hS => by
        have h1 : ∑ T ∈ {S, S₀}, z T ≤ ∑ T, z T :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun T _ _ => hz.nonneg T
        rw [Finset.sum_pair hS, hz.sum] at h1
        linarith
    rcases (le_one hw).lt_or_eq with hlt | h1
    swap
    · funext S
      by_cases hS : S = S₀
      · rw [hS, hweq]
      · have e1 := split hw S hS
        have e2 := split hw' S hS
        rw [h1] at e1
        rw [← hweq, h1] at e2
        linarith [hw.nonneg S, hw'.nonneg S]
    have hc : 0 < 1 - w S₀ := by linarith
    set r : (Finset V → ℝ) → Finset V → ℝ := fun z S => if S = S₀ then 0 else z S / (1 - w S₀)
      with hr
    have rsupp : ∀ z S, r z S ≠ 0 → S ≠ S₀ ∧ z S ≠ 0 := fun z S hS => by
      by_cases h1 : S = S₀
      · exact absurd (by simp [hr, h1]) hS
      · refine ⟨h1, fun h2 => hS ?_⟩
        simp [hr, h2]
    have rform : ∀ (z : Finset V → ℝ), z S₀ = w S₀ → ∀ S,
        r z S = (1 - w S₀)⁻¹ * (z S - if S = S₀ then w S₀ else 0) := fun z hz S => by
      by_cases h1 : S = S₀
      · simp only [hr, if_pos h1]
        rw [h1, hz, sub_self, mul_zero]
      · simp only [hr, if_neg h1, sub_zero, div_eq_inv_mul]
    have rpoint : ∀ {z : Finset V → ℝ}, IsPoint K z → z S₀ = w S₀ → IsPoint K (r z) := by
      intro z hzp hz0
      refine ⟨fun S => ?_, ?_, fun S hS => hzp.mem S (rsupp z S hS).2,
        fun S T hS hT => hzp.chain S T (rsupp z S hS).2 (rsupp z T hT).2⟩
      · simp only [hr]
        split
        · exact le_rfl
        · exact div_nonneg (hzp.nonneg _) hc.le
      · simp_rw [rform z hz0]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hzp.sum, Finset.sum_ite_eq',
          if_pos (Finset.mem_univ _), inv_mul_cancel₀ hc.ne']
    have rval : ∀ (z : Finset V → ℝ), z S₀ = w S₀ →
        point a (r z) = (1 - w S₀)⁻¹ • (point a z - w S₀ • a S₀) := by
      intro z hz0
      have e : point a z - w S₀ • a S₀ = ∑ S, (z S - if S = S₀ then w S₀ else 0) • a S := by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib]
        congr 1
        simp_rw [ite_smul, zero_smul]
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      rw [e, Finset.smul_sum]
      exact Finset.sum_congr rfl fun S _ => by rw [rform z hz0, mul_smul]
    have hrr : r w = r w' := by
      refine ih _ ?_ (rpoint hw rfl) (rpoint hw' hweq.symm) ?_ rfl
      · rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun S hS => ?_, fun e => ?_⟩)
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (rsupp w S (Finset.mem_filter.1 hS).2).2⟩
        · have h2 : S₀ ∈ Finset.univ.filter fun S => w S ≠ 0 :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩
          rw [← e] at h2
          exact (rsupp w S₀ (Finset.mem_filter.1 h2).2).1 rfl
      · rw [rval w rfl, rval w' hweq.symm, h]
    funext S
    by_cases hS : S = S₀
    · rw [hS, hweq]
    · have := congrFun hrr S
      simp only [hr, if_neg hS] at this
      exact (div_left_inj' hc.ne').1 this

end SmoothAsphericalDimFour.Geometry
