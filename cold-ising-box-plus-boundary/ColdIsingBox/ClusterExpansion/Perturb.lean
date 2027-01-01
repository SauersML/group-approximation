/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.ClusterExpansion.Gas

/-!
# How the partition function depends on the activities

The partition function of a gas of polymers is affine in each activity.  Changing the activities one
at a time bounds the change of its logarithm (the analytic step of lemma L9 of `DESIGN-P7.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace PolymerGas

open Finset

variable {P : Type*} [DecidableEq P] {inc : P → P → Prop} [DecidableRel inc]

/-- The polymers of `S`, other than `p`, that are compatible with `p`. -/
def free (inc : P → P → Prop) [DecidableRel inc] (S : Finset P) (p : P) : Finset P :=
  (S.erase p).filter fun q ↦ ¬ inc p q ∧ ¬ inc q p

theorem Z_congr_weight {w w' : P → ℝ} {S : Finset P} (h : ∀ q ∈ S, w q = w' q) :
    Z inc w S = Z inc w' S := by
  unfold Z
  refine sum_congr rfl fun X hX ↦ ?_
  unfold wt
  exact if_congr Iff.rfl (prod_congr rfl fun q hq ↦ h q (mem_powerset.1 hX hq)) rfl

/-- The partition function is affine in the activity of `p`. -/
theorem Z_split (w : P → ℝ) {S : Finset P} {p : P} (hp : p ∈ S) :
    Z inc w S = Z inc w (S.erase p) + w p * Z inc w (free inc S p) := by
  have h₁ : Z inc w S = ∑ X ∈ (insert p (S.erase p)).powerset, wt inc w X := by
    rw [insert_erase hp]
    rfl
  rw [h₁, sum_powerset_insert (notMem_erase p S)]
  refine congrArg₂ _ rfl ?_
  unfold Z
  have sub : (free inc S p).powerset ⊆ (S.erase p).powerset :=
    powerset_mono.2 (filter_subset _ _)
  rw [mul_sum, ← sum_subset sub]
  · refine sum_congr rfl fun X hX ↦ ?_
    have hX' := mem_powerset.1 hX
    have pX : p ∉ X := fun h ↦ notMem_erase p S (mem_filter.1 (hX' h)).1
    have iff : Compat inc (insert p X) ↔ Compat inc X := by
      refine ⟨fun h a ha b hb ↦ h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb),
        fun h a ha b hb hne ↦ ?_⟩
      rcases mem_insert.1 ha with ea | ha <;> rcases mem_insert.1 hb with eb | hb
      · exact absurd (ea.trans eb.symm) hne
      · rw [ea]
        exact (mem_filter.1 (hX' hb)).2.1
      · rw [eb]
        exact (mem_filter.1 (hX' ha)).2.2
      · exact h a ha b hb hne
    unfold wt
    rw [mul_ite, mul_zero, prod_insert pX]
    exact if_congr iff rfl rfl
  · intro X hX hX'
    unfold wt
    rw [if_neg]
    intro h
    refine hX' (mem_powerset.2 fun q hq ↦ ?_)
    have hq' := mem_powerset.1 hX hq
    have ne : p ≠ q := fun e ↦ notMem_erase p S (e ▸ hq')
    exact mem_filter.2 ⟨hq', h p (mem_insert_self _ _) q (mem_insert_of_mem hq) ne,
      h q (mem_insert_of_mem hq) p (mem_insert_self _ _) ne.symm⟩

/-- The change of the partition function when the activity of one polymer changes. -/
theorem Z_change {w w' : P → ℝ} {S : Finset P} {p : P} (hp : p ∈ S)
    (h : ∀ q ∈ S, q ≠ p → w' q = w q) :
    Z inc w' S = Z inc w S + (w' p - w p) * Z inc w (free inc S p) := by
  have e₁ : Z inc w' (S.erase p) = Z inc w (S.erase p) :=
    Z_congr_weight fun q hq ↦ h q (mem_erase.1 hq).2 (mem_erase.1 hq).1
  have e₂ : Z inc w' (free inc S p) = Z inc w (free inc S p) :=
    Z_congr_weight fun q hq ↦ by
      obtain ⟨hq, -⟩ := mem_filter.1 hq
      exact h q (mem_erase.1 hq).2 (mem_erase.1 hq).1
  rw [Z_split w' hp, Z_split w hp, e₁, e₂]
  ring

theorem abs_log_one_add_le {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.log (1 + x)| ≤ 2 * |x| := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hx
  have pos : 0 < 1 + x := by linarith
  have up := Real.log_le_sub_one_of_pos pos
  have low := Real.one_sub_inv_le_log_of_pos pos
  have a : -(2 * |x|) ≤ 1 - (1 + x)⁻¹ := by
    have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by
      field_simp
      ring
    rw [e, le_div_iff₀ pos]
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      nlinarith
    · rw [abs_of_nonpos h]
      nlinarith
  refine abs_le.2 ⟨a.trans low, up.trans ?_⟩
  have := le_abs_self x
  have := abs_nonneg x
  linarith

/-- **The logarithm of the partition function is Lipschitz in the activities.**  The hypotheses are
asked for all the mixtures of the two activities. -/
theorem abs_log_Z_sub_le (w w' : P → ℝ) (S : Finset P) (M : P → ℝ)
    (pos : ∀ T ⊆ S, 0 < Z inc (fun q ↦ if q ∈ T then w' q else w q) S)
    (ratio : ∀ T ⊆ S, ∀ p ∈ S,
      |Z inc (fun q ↦ if q ∈ T then w' q else w q) (free inc S p)| ≤
        M p * Z inc (fun q ↦ if q ∈ T then w' q else w q) S)
    (small : ∀ p ∈ S, |w' p - w p| * M p ≤ 1 / 2) :
    |Real.log (Z inc w' S) - Real.log (Z inc w S)| ≤ ∑ p ∈ S, 2 * (|w' p - w p| * M p) := by
  have main : ∀ T ⊆ S, |Real.log (Z inc (fun q ↦ if q ∈ T then w' q else w q) S) -
      Real.log (Z inc w S)| ≤ ∑ p ∈ T, 2 * (|w' p - w p| * M p) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [notMem_empty, if_false, sum_empty, sub_self, abs_zero, le_refl]
    | insert p T hpT ih =>
      intro hT
      have hp : p ∈ S := hT (mem_insert_self _ _)
      have hT' : T ⊆ S := (subset_insert _ _).trans hT
      obtain ⟨u, hu⟩ : ∃ u : P → ℝ, u = fun q ↦ if q ∈ T then w' q else w q := ⟨_, rfl⟩
      obtain ⟨u', hu'⟩ : ∃ u' : P → ℝ, u' = fun q ↦ if q ∈ insert p T then w' q else w q :=
        ⟨_, rfl⟩
      have up : u p = w p := by
        rw [hu]
        exact if_neg hpT
      have up' : u' p = w' p := by
        rw [hu']
        exact if_pos (mem_insert_self _ _)
      have other : ∀ q ∈ S, q ≠ p → u' q = u q := by
        intro q _ hq
        rw [hu, hu']
        exact if_congr ⟨fun h ↦ (mem_insert.1 h).resolve_left hq, mem_insert_of_mem⟩ rfl rfl
      have zu : 0 < Z inc u S := hu ▸ pos T hT'
      have rt : |Z inc u (free inc S p)| ≤ M p * Z inc u S := hu ▸ ratio T hT' p hp
      obtain ⟨x, hx⟩ : ∃ x, x = (w' p - w p) * (Z inc u (free inc S p) / Z inc u S) := ⟨_, rfl⟩
      have xM : |x| ≤ |w' p - w p| * M p := by
        rw [hx, abs_mul, abs_div, abs_of_pos zu]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rwa [div_le_iff₀ zu]
      have xh : |x| ≤ 1 / 2 := xM.trans (small p hp)
      have eZ : Z inc u' S = Z inc u S * (1 + x) := by
        rw [Z_change hp other, up, up', hx]
        field_simp
      have x1 : 0 < 1 + x := by
        have := (abs_le.1 xh).1
        linarith
      have step : |Real.log (Z inc u' S) - Real.log (Z inc u S)| ≤ 2 * (|w' p - w p| * M p) := by
        rw [eZ, Real.log_mul zu.ne' x1.ne', add_sub_cancel_left]
        exact (abs_log_one_add_le xh).trans (mul_le_mul_of_nonneg_left xM (by norm_num))
      have prev := ih hT'
      rw [← hu] at prev
      rw [← hu', sum_insert hpT]
      refine (abs_sub_le _ (Real.log (Z inc u S)) _).trans ?_
      exact add_le_add step prev
  have e : Z inc (fun q ↦ if q ∈ S then w' q else w q) S = Z inc w' S :=
    Z_congr_weight fun q hq ↦ if_pos hq
  have := main S Subset.rfl
  rwa [e] at this

/-! ## The clusters with a given support -/

section Support

variable {X : Type*} [DecidableEq X] (w : P → ℝ) (sp : P → Finset X)

/-- The sum of the clusters with the support `R` is the Möbius inverse, over the supports, of the
logarithms of the partition functions. -/
theorem sum_fiber_cluster_eq_mob (S : Finset P) (R : Finset X) :
    ∑ K ∈ S.powerset.filter (fun K ↦ K.biUnion sp = R), cluster inc w K =
      mob (fun R' ↦ Real.log (Z inc w (S.filter fun p ↦ sp p ⊆ R'))) R := by
  refine (eq_mob (G := fun R ↦ ∑ K ∈ S.powerset.filter (fun K ↦ K.biUnion sp = R),
    cluster inc w K) (fun T ↦ ?_) R).symm
  rw [← sum_cluster]
  have e : (S.filter fun p ↦ sp p ⊆ T).powerset =
      S.powerset.filter fun K ↦ K.biUnion sp ∈ T.powerset := by
    ext K
    simp only [mem_filter, mem_powerset, subset_iff (s₁ := K), biUnion_subset]
    exact ⟨fun h ↦ ⟨fun x hx ↦ (h hx).1, fun x hx ↦ (h hx).2⟩,
      fun h x hx ↦ ⟨h.1 hx, h.2 x hx⟩⟩
  rw [e, ← sum_fiberwise_of_maps_to (s := S.powerset.filter fun K ↦ K.biUnion sp ∈ T.powerset)
    (t := T.powerset) (g := fun K ↦ K.biUnion sp) (fun K hK ↦ (mem_filter.1 hK).2)]
  refine sum_congr rfl fun R hR ↦ sum_congr ?_ fun _ _ ↦ rfl
  rw [filter_filter]
  refine filter_congr fun K _ ↦ ⟨fun h ↦ ⟨h ▸ hR, h⟩, fun h ↦ h.2⟩

/-- The change of the sum over one support is at most the changes of the logarithms. -/
theorem abs_sum_fiber_cluster_sub_le (w' : P → ℝ) (S : Finset P) (R : Finset X) {ε : ℝ}
    (h : ∀ R' ⊆ R, |Real.log (Z inc w' (S.filter fun p ↦ sp p ⊆ R')) -
      Real.log (Z inc w (S.filter fun p ↦ sp p ⊆ R'))| ≤ ε) :
    |∑ K ∈ S.powerset.filter (fun K ↦ K.biUnion sp = R), cluster inc w' K -
        ∑ K ∈ S.powerset.filter (fun K ↦ K.biUnion sp = R), cluster inc w K| ≤
      2 ^ R.card * ε := by
  rw [sum_fiber_cluster_eq_mob w' sp, sum_fiber_cluster_eq_mob w sp]
  unfold mob
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have e : (2 : ℝ) ^ R.card * ε = ∑ _R' ∈ R.powerset, ε := by
    rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [e]
  refine sum_le_sum fun R' hR' ↦ ?_
  rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact h R' (mem_powerset.1 hR')

end Support

end PolymerGas
