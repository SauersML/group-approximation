/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Bubbles

/-!
# Conditional means of the cold Ising model, changed one site at a time

The setting is that of `ColdIsingPlusStart.Ising.Bubbles`.  For `U ⊆ Λ` let `meanOf β η Λ f U` be
the mean of `f` on the event that the configuration contains `spins η U`.

* `sq_meanOf_sub_le`: if two sets differ in one site, the square of the difference of the two means
  is at most `6` times the sum of the two conditional variances and of the conditional mean square
  change of `f` when the spin at this site is flipped.
* `sum_steps_le`: for finitely many such steps, the squares of the differences, summed with weights,
  are bounded by the energy, if a configuration contains only few of the sets at which a given site
  is flipped.
* `sum_paths_le`: let `U i 0, U i 1, …, U i (len i)` be paths in which each set is equal to the one
  before or differs from it in one site.  Suppose that the events of a path are not much less likely
  than its first event, and that a configuration contains only few of the sets at which a given site
  changes.  Then the square of the difference of the means at the two ends, summed over the paths
  with the weights of the first events, is bounded by the energy.
* `card_steps_le`: how to count these sets with the help of labels of the steps.
* `sum_paths_le_of_labels`: both together.

The length `n` of the contours at which one cuts has nothing to do with the paths.  So a factor that
comes from the paths does no harm, if `n` is large in comparison with them.

Comparison along paths is a known method for Markov chains; see P. Diaconis and D. Stroock,
*Geometric bounds for eigenvalues of Markov chains*, Ann. Appl. Probab. 1 (1991), 36-61.
-/

@[expose] public section

set_option autoImplicit false

namespace Bubbles

open LinkedSets Contours

variable {d : ℕ} {β : ℝ} {η : Site d → ZMod 2} {Λ : Finset (Site d)}

/-! ## 1. Two sets that differ in one site -/

section OneSite

theorem card_bdry_singleton (v : Site d) : (bdry ({v} : Finset (Site d))).card ≤ 2 * d := by
  have h := (Finset.card_le_card (bdry_subset_touching (Finset.Subset.refl {v}))).trans
    (card_touching_le ({v} : Finset (Site d)))
  rwa [Finset.card_singleton, mul_one] at h

/-- For a set that is far from the cube at `v`, it does not matter whether the spin at `v` is
flipped. -/
theorem far_flip {U V : Finset (Site d)} {v : Site d} (h : Far (ind (bdry {v})) (bdry V)) :
    Far (bd (spins η (symmDiff U {v}))) (bdry V) ↔ Far (bd (spins η U)) (bdry V) := by
  have e : ∀ a ∈ bdry V, ∀ b ∈ near a,
      bd (spins η (symmDiff U {v})) b = bd (spins η U) b := by
    intro a ha b hb
    rw [← spins_spins, bd_spins, h a ha b hb, add_zero]
  constructor
  · intro h' a ha b hb
    rw [← e a ha b hb]
    exact h' a ha b hb
  · intro h' a ha b hb
    rw [e a ha b hb]
    exact h' a ha b hb

/-- **With probability at least `1 / 2` no contour touches the cube at `v`.** -/
theorem massOf_le_two_mul (hd : 2 ≤ d) (hβ : coldFrom d ≤ β) (hΛ : Escapes η Λ)
    (U : Finset (Site d)) (v : Site d) {A : Finset (Finset (Site d))}
    (hA : ∀ V, V ∈ A ↔ V ∈ farSets η Λ U ∧ Far (ind (bdry {v})) (bdry V)) :
    massOf β η Λ U ≤ 2 * ∑ V ∈ A, prob β η Λ (symmDiff U V) := by
  classical
  have hd1 : 1 ≤ d := one_le_two.trans hd
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd1
  have hM := (massOf_pos (β := β) (η := η) (Λ := Λ) U).le
  have hsub : A ⊆ farSets η Λ U := fun V hV ↦ ((hA V).1 hV).1
  obtain ⟨C, hC⟩ : ∃ C : Finset (Finset (Bond d)),
      C = (contours Λ).filter fun Γ ↦ Touch (bdry {v}) Γ := ⟨_, rfl⟩
  have htouch : ∀ V ∈ farSets η Λ U \ A, ∃ Γ ∈ C, Γ ∈ comps V := by
    intro V hV
    have hV' := Finset.mem_sdiff.1 hV
    have h₁ : ¬ Far (ind (bdry {v})) (bdry V) := fun h ↦ hV'.2 ((hA V).2 ⟨hV'.1, h⟩)
    obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ bdry V, ∃ b ∈ near a, ind (bdry {v}) b ≠ 0 := by
      by_contra hcon
      refine h₁ fun a ha b hb ↦ ?_
      by_contra h
      exact hcon ⟨a, ha, b, hb, h⟩
    obtain ⟨Γ, hΓ, haΓ⟩ := exists_part near_symm ha
    rw [hC]
    exact ⟨Γ, Finset.mem_filter.2 ⟨comps_subset hd hΛ (mem_farSets.1 hV'.1).1 hΓ,
      b, ind_ne_zero.1 hab, a, haΓ, near_symm a b hb⟩, hΓ⟩
  have h₁ : ∑ V ∈ farSets η Λ U \ A, prob β η Λ (symmDiff U V) ≤
      ∑ V ∈ farSets η Λ U, ∑ Γ ∈ C, if Γ ∈ comps V then prob β η Λ (symmDiff U V) else 0 := by
    have h₂ : ∀ V, ∀ Γ ∈ C, 0 ≤ if Γ ∈ comps V then prob β η Λ (symmDiff U V) else 0 := by
      intro V Γ _
      split_ifs
      · exact (prob_pos _).le
      · exact le_rfl
    refine le_trans (Finset.sum_le_sum fun V hV ↦ ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun V _ _ ↦
        Finset.sum_nonneg (h₂ V))
    obtain ⟨Γ, hΓ, hΓV⟩ := htouch V hV
    have h₃ := Finset.single_le_sum (h₂ V) hΓ
    rwa [ite_eq_left hΓV] at h₃
  have h₂ : ∀ Γ ∈ C, ∑ V ∈ farSets η Λ U,
      (if Γ ∈ comps V then prob β η Λ (symmDiff U V) else 0) ≤
        (Γ.card : ℝ) * Real.exp (-β * Γ.card) * massOf β η Λ U := by
    intro Γ hΓ
    rw [hC] at hΓ
    have h₃ : (1 : ℝ) ≤ Γ.card := Nat.one_le_cast.2
      (Finset.one_le_card.2 (mem_contours.1 (Finset.mem_filter.1 hΓ).1).2.1)
    rw [← Finset.sum_filter]
    refine (mass_contour_le hd hΛ U Γ).trans (mul_le_mul_of_nonneg_right ?_ hM)
    exact le_mul_of_one_le_left (Real.exp_pos _).le h₃
  have h₃ : ∑ Γ ∈ C, (Γ.card : ℝ) * Real.exp (-β * Γ.card) ≤ 1 / 2 := by
    rw [hC]
    refine (sum_touch_le hd1 hβ (fun Γ hΓ ↦ (mem_contours.1 hΓ).2.2) (bdry {v})).trans ?_
    have h₄ : ((bdry ({v} : Finset (Site d))).card : ℝ) ≤ 2 * d := by
      exact_mod_cast card_bdry_singleton v
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h₄ : ∑ V ∈ farSets η Λ U \ A, prob β η Λ (symmDiff U V) ≤ 1 / 2 * massOf β η Λ U := by
    refine h₁.trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum h₂).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right h₃ hM
  have h₅ : ∑ V ∈ farSets η Λ U \ A, prob β η Λ (symmDiff U V) +
      ∑ V ∈ A, prob β η Λ (symmDiff U V) = massOf β η Λ U := Finset.sum_sdiff hsub
  linarith

/-- A mean over the sets far from the cube is at most twice the mean over all sets. -/
theorem sum_core_le (hd : 2 ≤ d) {X : Finset (Site d)} {A : Finset (Finset (Site d))}
    (hA : ∀ V ∈ A, V ∈ farSets η Λ X)
    (hM : massOf β η Λ X ≤ 2 * ∑ V ∈ A, prob β η Λ (symmDiff X V))
    {h : Finset (Site d) → ℝ} (hh : ∀ V, 0 ≤ h V) :
    ∑ V ∈ A, Real.exp (-β * (bdry V).card) * h V ≤
      2 * (∑ V ∈ A, Real.exp (-β * (bdry V).card)) *
        ((∑ V ∈ farSets η Λ X, prob β η Λ (symmDiff X V) * h V) / massOf β η Λ X) := by
  have hM0 := massOf_pos (β := β) (η := η) (Λ := Λ) X
  have ht := prob_pos (β := β) (η := η) (Λ := Λ) X
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (∑ V ∈ farSets η Λ X, prob β η Λ (symmDiff X V) * h V) /
    massOf β η Λ X := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact div_nonneg (Finset.sum_nonneg fun V _ ↦ mul_nonneg (prob_pos _).le (hh V)) hM0.le
  have h₁ : ∑ V ∈ farSets η Λ X, prob β η Λ (symmDiff X V) * h V = q * massOf β η Λ X := by
    rw [hq, div_mul_cancel₀ _ hM0.ne']
  have h₂ : ∑ V ∈ A, prob β η Λ (symmDiff X V) =
      prob β η Λ X * ∑ V ∈ A, Real.exp (-β * (bdry V).card) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun V hV ↦ prob_symmDiff hd (hA V hV)
  have h₃ : prob β η Λ X * ∑ V ∈ A, Real.exp (-β * (bdry V).card) * h V ≤ q * massOf β η Λ X := by
    rw [← h₁, Finset.mul_sum]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun V hV ↦ ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg (fun V hV ↦ hA V hV) fun V _ _ ↦
        mul_nonneg (prob_pos _).le (hh V))
    rw [prob_symmDiff hd (hA V hV)]
    ring
  rw [h₂] at hM
  have h₄ := mul_le_mul_of_nonneg_left hM hq0
  rw [← hq]
  refine le_of_mul_le_mul_left ?_ ht
  linarith

theorem sq_sub_le_three (x x' y y' : ℝ) :
    (x - x') ^ 2 ≤ 3 * ((y - x) ^ 2 + (y - y') ^ 2 + (y' - x') ^ 2) := by
  nlinarith [sq_nonneg (x - y - (y - y')), sq_nonneg (y - y' - (y' - x')),
    sq_nonneg (x - y - (y' - x'))]

/-- **Conditional means of two sets that differ in one site.** -/
theorem sq_meanOf_sub_le (hd : 2 ≤ d) (hβ : coldFrom d ≤ β) (hΛ : Escapes η Λ)
    (f : Finset (Site d) → ℝ) (U : Finset (Site d)) (v : Site d) :
    (meanOf β η Λ f U - meanOf β η Λ f (symmDiff U {v})) ^ 2 ≤
      6 * (varOf β η Λ f U / massOf β η Λ U +
        varOf β η Λ f (symmDiff U {v}) / massOf β η Λ (symmDiff U {v}) +
        (∑ V ∈ farSets η Λ U, prob β η Λ (symmDiff U V) *
          (f (symmDiff U V) - f (symmDiff (symmDiff U V) {v})) ^ 2) / massOf β η Λ U) := by
  classical
  obtain ⟨U', hU'⟩ : ∃ U' : Finset (Site d), U' = symmDiff U {v} := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset (Finset (Site d)), ∀ V, V ∈ A ↔
      V ∈ farSets η Λ U ∧ Far (ind (bdry {v})) (bdry V) :=
    ⟨(farSets η Λ U).filter fun V ↦ Far (ind (bdry {v})) (bdry V), fun _ ↦ Finset.mem_filter⟩
  have hA' : ∀ V, V ∈ A ↔ V ∈ farSets η Λ U' ∧ Far (ind (bdry {v})) (bdry V) := by
    intro V
    rw [hA, mem_farSets, mem_farSets, hU']
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨⟨h₁, (far_flip h₃).2 h₂⟩, h₃⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨⟨h₁, (far_flip h₃).1 h₂⟩, h₃⟩
  rw [← hU']
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = meanOf β η Λ f U := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x' : ℝ, x' = meanOf β η Λ f U' := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = ∑ V ∈ A, Real.exp (-β * (bdry V).card) := ⟨_, rfl⟩
  have hz0 : 0 < z := by
    rw [hz]
    refine Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨∅, (hA ∅).2 ⟨empty_mem_farSets U, ?_⟩⟩
    intro a ha
    rw [bdry_empty] at ha
    exact absurd ha (Finset.notMem_empty a)
  have hM := massOf_le_two_mul hd hβ hΛ U v hA
  have hM' := massOf_le_two_mul hd hβ hΛ U' v hA'
  have e : ∀ V, symmDiff U' V = symmDiff (symmDiff U V) {v} := by
    intro V
    rw [hU', symmDiff_right_comm]
  -- the three parts
  have h₁ : ∑ V ∈ A, Real.exp (-β * (bdry V).card) * (f (symmDiff U V) - x) ^ 2 ≤
      2 * z * (varOf β η Λ f U / massOf β η Λ U) := by
    rw [hz, hx]
    exact sum_core_le hd (fun V hV ↦ ((hA V).1 hV).1) hM
      (h := fun V ↦ (f (symmDiff U V) - meanOf β η Λ f U) ^ 2) fun _ ↦ sq_nonneg _
  have h₂ : ∑ V ∈ A, Real.exp (-β * (bdry V).card) *
      (f (symmDiff U V) - f (symmDiff (symmDiff U V) {v})) ^ 2 ≤
        2 * z * ((∑ V ∈ farSets η Λ U, prob β η Λ (symmDiff U V) *
          (f (symmDiff U V) - f (symmDiff (symmDiff U V) {v})) ^ 2) / massOf β η Λ U) := by
    rw [hz]
    exact sum_core_le hd (fun V hV ↦ ((hA V).1 hV).1) hM
      (h := fun V ↦ (f (symmDiff U V) - f (symmDiff (symmDiff U V) {v})) ^ 2)
      fun _ ↦ sq_nonneg _
  have h₃ : ∑ V ∈ A, Real.exp (-β * (bdry V).card) * (f (symmDiff U' V) - x') ^ 2 ≤
      2 * z * (varOf β η Λ f U' / massOf β η Λ U') := by
    rw [hz, hx']
    exact sum_core_le hd (fun V hV ↦ ((hA' V).1 hV).1) hM'
      (h := fun V ↦ (f (symmDiff U' V) - meanOf β η Λ f U') ^ 2) fun _ ↦ sq_nonneg _
  -- together
  have h₄ : z * (x - x') ^ 2 ≤ 3 * (∑ V ∈ A, Real.exp (-β * (bdry V).card) *
      (f (symmDiff U V) - x) ^ 2 + ∑ V ∈ A, Real.exp (-β * (bdry V).card) *
        (f (symmDiff U V) - f (symmDiff (symmDiff U V) {v})) ^ 2 +
          ∑ V ∈ A, Real.exp (-β * (bdry V).card) * (f (symmDiff U' V) - x') ^ 2) := by
    rw [hz, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun V _ ↦ ?_
    have h₅ := mul_le_mul_of_nonneg_left (sq_sub_le_three x x' (f (symmDiff U V))
      (f (symmDiff U' V))) (Real.exp_pos (-β * (bdry V).card)).le
    rw [e V] at h₅ ⊢
    linarith
  rw [← hx, ← hx']
  refine le_of_mul_le_mul_left ?_ hz0
  linarith

end OneSite

/-! ## 2. Paths -/

section Paths

/-- A sum over a set `J` of indices, sorted by the values of `v`. -/
theorem sum_comp_le {α ι : Type*} [DecidableEq α] (J : Finset ι) (v : ι → α) {L : Finset α}
    (hv : ∀ q ∈ J, v q ∈ L) {N : ℕ} (hN : ∀ x ∈ L, (J.filter fun q ↦ v q = x).card ≤ N)
    {G : α → ℝ} (hG : ∀ x ∈ L, 0 ≤ G x) : ∑ q ∈ J, G (v q) ≤ N * ∑ x ∈ L, G x := by
  have h₁ : ∑ x ∈ L, ∑ q ∈ J.filter (fun q ↦ v q = x), G (v q) = ∑ q ∈ J, G (v q) :=
    Finset.sum_fiberwise_of_maps_to hv _
  rw [← h₁, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have h₂ : ∑ q ∈ J.filter (fun q ↦ v q = x), G (v q) =
      ∑ _q ∈ J.filter (fun q ↦ v q = x), G x :=
    Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.1 hq).2]
  rw [h₂, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hN x hx)) (hG x hx)

/-- A telescoping sum of at most `k` differences. -/
theorem sq_sub_le_sum {k m : ℕ} (hm : m ≤ k) (g : ℕ → ℝ) :
    (g 0 - g m) ^ 2 ≤ k * ∑ j ∈ Finset.range m, (g j - g (j + 1)) ^ 2 := by
  have h₁ : g 0 - g m = ∑ j ∈ Finset.range m, (g j - g (j + 1)) :=
    (Finset.sum_range_sub' g m).symm
  have h₂ : (∑ j ∈ Finset.range m, (g j - g (j + 1))) ^ 2 ≤
      m * ∑ j ∈ Finset.range m, (g j - g (j + 1)) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range m) (f := fun j ↦ g j - g (j + 1))
    rwa [Finset.card_range] at h
  rw [h₁]
  exact h₂.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

theorem mul_quot_le {B m M y : ℝ} (hM : 0 < M) (hy : 0 ≤ y) (h : m ≤ B * M) :
    m * (y / M) ≤ B * y := by
  refine (mul_le_mul_of_nonneg_right h (div_nonneg hy hM.le)).trans (le_of_eq ?_)
  rw [mul_assoc, mul_div_cancel₀ _ hM.ne']

/-- **One step.**  The set `U'` is `U` with the spin at `v` flipped, and the events of both are at
most `B` times less likely than `m`.  The number `t` is the mean square change of `f` when the spin
at `v` is flipped. -/
theorem mass_mul_sq_le (hd : 2 ≤ d) (hβ : coldFrom d ≤ β) (hΛ : Escapes η Λ)
    (f : Finset (Site d) → ℝ) {U U' : Finset (Site d)} {v : Site d} (hU' : U' = symmDiff U {v})
    {B m t : ℝ} (hm : 0 ≤ m) (h₁ : m ≤ B * massOf β η Λ U) (h₂ : m ≤ B * massOf β η Λ U')
    (ht : t = ∑ V ∈ farSets η Λ U, prob β η Λ (symmDiff U V) *
      (f (symmDiff U V) - f (symmDiff (symmDiff U V) {v})) ^ 2) :
    m * (meanOf β η Λ f U - meanOf β η Λ f U') ^ 2 ≤
      6 * B * (varOf β η Λ f U + varOf β η Λ f U' + t) := by
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (prob_pos _).le (sq_nonneg _)
  have h₃ := sq_meanOf_sub_le hd hβ hΛ f U v
  rw [← hU', ← ht] at h₃
  have a₁ := mul_quot_le (massOf_pos (β := β) (η := η) (Λ := Λ) U)
    (varOf_nonneg (β := β) (η := η) (Λ := Λ) f U) h₁
  have a₂ := mul_quot_le (massOf_pos (β := β) (η := η) (Λ := Λ) U')
    (varOf_nonneg (β := β) (η := η) (Λ := Λ) f U') h₂
  have a₃ := mul_quot_le (massOf_pos (β := β) (η := η) (Λ := Λ) U) ht0 h₁
  calc m * (meanOf β η Λ f U - meanOf β η Λ f U') ^ 2
      ≤ m * (6 * (varOf β η Λ f U / massOf β η Λ U + varOf β η Λ f U' / massOf β η Λ U' +
          t / massOf β η Λ U)) := mul_le_mul_of_nonneg_left h₃ hm
    _ = 6 * (m * (varOf β η Λ f U / massOf β η Λ U) + m * (varOf β η Λ f U' / massOf β η Λ U') +
          m * (t / massOf β η Λ U)) := by ring
    _ ≤ 6 * (B * varOf β η Λ f U + B * varOf β η Λ f U' + B * t) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add a₁ a₂) a₃) (by norm_num)
    _ = 6 * B * (varOf β η Λ f U + varOf β η Λ f U' + t) := by ring

open scoped Classical in
/-- If a configuration contains the sets `U q` of at most `N` steps at each site, it contains those
of at most `N * #Λ` steps. -/
theorem card_carries_le {α : Type*} (I : Finset α) {U : α → Finset (Site d)} {v : α → Site d}
    (hv : ∀ q ∈ I, v q ∈ Λ) {N : ℕ}
    (hN : ∀ W ⊆ Λ, ∀ x ∈ Λ, (I.filter fun q ↦ v q = x ∧ Carries η W (U q)).card ≤ N)
    {W : Finset (Site d)} (hW : W ⊆ Λ) :
    (I.filter fun q ↦ Carries η W (U q)).card ≤ N * Λ.card := by
  refine Finset.card_le_mul_card_image_of_maps_to (f := v)
    (fun q hq ↦ hv q (Finset.mem_filter.1 hq).1) N fun x hx ↦ ?_
  refine le_trans (Finset.card_le_card fun q hq ↦ ?_) (hN W hW x hx)
  have h := Finset.mem_filter.1 hq
  have h' := Finset.mem_filter.1 h.1
  exact Finset.mem_filter.2 ⟨h'.1, h.2, h'.2⟩

open scoped Classical in
/-- **The flips at the sites of the steps**, compared with the energy. -/
theorem sum_flips_le (hβ : 0 ≤ β) (f : Finset (Site d) → ℝ) {n : ℕ} (hn : 2 * d ≤ n) {α : Type*}
    (I : Finset α) {U : α → Finset (Site d)} {v : α → Site d} (hU : ∀ q ∈ I, U q ⊆ Λ)
    (hv : ∀ q ∈ I, v q ∈ Λ) {N : ℕ}
    (hN : ∀ W ⊆ Λ, ∀ x ∈ Λ, (I.filter fun q ↦ v q = x ∧ Carries η W (U q)).card ≤ N) :
    ∑ q ∈ I, ∑ V ∈ farSets η Λ (U q), prob β η Λ (symmDiff (U q) V) *
        (f (symmDiff (U q) V) - f (symmDiff (symmDiff (U q) V) {v q})) ^ 2 ≤
      N * (4 * (Λ.card : ℝ) ^ 2 * Real.exp (3 * β * n) * flipEnergy β η Λ f) := by
  obtain ⟨G, hG⟩ : ∃ G : Finset (Site d) → Site d → ℝ, ∀ W x, G W x =
      prob β η Λ W * (f W - f (symmDiff W {x})) ^ 2 := ⟨_, fun _ _ ↦ rfl⟩
  have hG0 : ∀ W x, 0 ≤ G W x := by
    intro W x
    rw [hG]
    exact mul_nonneg (prob_pos _).le (sq_nonneg _)
  -- one step, as a sum over the configurations
  have h₁ : ∀ q ∈ I, ∑ V ∈ farSets η Λ (U q), prob β η Λ (symmDiff (U q) V) *
      (f (symmDiff (U q) V) - f (symmDiff (symmDiff (U q) V) {v q})) ^ 2 =
        ∑ W ∈ Λ.powerset, if Carries η W (U q) then G W (v q) else 0 := by
    intro q hq
    have h := sum_farSets (η := η) (hU q hq) fun W ↦ G W (v q)
    rw [Finset.sum_filter] at h
    rw [← h]
    exact Finset.sum_congr rfl fun V _ ↦ (hG _ _).symm
  -- one configuration
  have h₂ : ∀ W ∈ Λ.powerset, (∑ q ∈ I, if Carries η W (U q) then G W (v q) else 0) ≤
      (N : ℝ) * ∑ x ∈ Λ, G W x := by
    intro W hW
    have h₃ : ∀ x ∈ Λ,
        ((I.filter fun q ↦ Carries η W (U q)).filter fun q ↦ v q = x).card ≤ N := by
      intro x hx
      refine le_trans (Finset.card_le_card fun q hq ↦ ?_) (hN W (Finset.mem_powerset.1 hW) x hx)
      have h := Finset.mem_filter.1 hq
      have h' := Finset.mem_filter.1 h.1
      exact Finset.mem_filter.2 ⟨h'.1, h.2, h'.2⟩
    have h₄ := sum_comp_le (I.filter fun q ↦ Carries η W (U q)) v
      (fun q hq ↦ hv q (Finset.mem_filter.1 hq).1) h₃ (G := G W) fun x _ ↦ hG0 W x
    rwa [Finset.sum_filter] at h₄
  -- one site
  have h₃ : ∀ x ∈ Λ, ∑ W ∈ Λ.powerset, G W x ≤
      4 * Λ.card * Real.exp (3 * β * n) * flipEnergy β η Λ f := by
    intro x hx
    rw [Finset.sum_congr rfl fun W _ ↦ hG W x]
    refine (sum_flip_le hβ (Finset.singleton_subset_iff.2 hx) f).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (mul_nonneg zero_le_four (Nat.cast_nonneg _))) (flipEnergy_nonneg f)
    have h₄ : ((bdry ({x} : Finset (Site d))).card : ℝ) ≤ n := by
      exact_mod_cast (card_bdry_singleton x).trans hn
    have h₅ := mul_le_mul_of_nonneg_left h₄ hβ
    have h₆ := mul_nonneg hβ (Nat.cast_nonneg (α := ℝ) n)
    linarith
  rw [Finset.sum_congr rfl h₁, Finset.sum_comm]
  refine (Finset.sum_le_sum h₂).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum h₃).trans (le_of_eq ?_)) (Nat.cast_nonneg N)
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

open scoped Classical in
/-- **Many steps.**  The step `q` leads from `U q` to `U' q` and flips the spin at `v q`; its weight
`m q` is at most `B` times the probability of the events at both ends.  The number `N` bounds, for
each configuration and each site, the number of the steps that flip this site and begin, or end, at
a set contained in the configuration. -/
theorem sum_steps_le (hd : 2 ≤ d) (hβ : coldFrom d ≤ β) (hΛ : Escapes η Λ)
    {f : Finset (Site d) → ℝ} {a b : ℝ} (hf : ∀ W ⊆ Λ, a ≤ f W ∧ f W ≤ b) {n : ℕ}
    (hn : 2 * d ≤ n) {α : Type*} (I : Finset α) {m : α → ℝ} {U U' : α → Finset (Site d)}
    {v : α → Site d} {N : ℕ} {B : ℝ} (hB0 : 0 ≤ B) (hm : ∀ q ∈ I, 0 ≤ m q)
    (hU : ∀ q ∈ I, U q ⊆ Λ) (hU' : ∀ q ∈ I, U' q ⊆ Λ)
    (hflip : ∀ q ∈ I, v q ∈ Λ ∧ U' q = symmDiff (U q) {v q})
    (hB : ∀ q ∈ I, m q ≤ B * massOf β η Λ (U q)) (hB' : ∀ q ∈ I, m q ≤ B * massOf β η Λ (U' q))
    (hN : ∀ W ⊆ Λ, ∀ x ∈ Λ, (I.filter fun q ↦ v q = x ∧ Carries η W (U q)).card ≤ N)
    (hN' : ∀ W ⊆ Λ, ∀ x ∈ Λ, (I.filter fun q ↦ v q = x ∧ Carries η W (U' q)).card ≤ N) :
    ∑ q ∈ I, m q * (meanOf β η Λ f (U q) - meanOf β η Λ f (U' q)) ^ 2 ≤
      6 * B * (N * (6 * (Λ.card : ℝ) ^ 3 * Real.exp (3 * β * n) * flipEnergy β η Λ f +
        2 * (Λ.card : ℝ) ^ 2 * Real.exp (-(β - coldFrom d) * n) * (b - a) ^ 2)) := by
  have hβ0 : 0 ≤ β := (coldFrom_nonneg (one_le_two.trans hd)).trans hβ
  have hv : ∀ q ∈ I, v q ∈ Λ := fun q hq ↦ (hflip q hq).1
  obtain ⟨T, hT⟩ : ∃ T : α → ℝ, ∀ q, T q = ∑ V ∈ farSets η Λ (U q), prob β η Λ (symmDiff (U q) V) *
    (f (symmDiff (U q) V) - f (symmDiff (symmDiff (U q) V) {v q})) ^ 2 := ⟨_, fun _ ↦ rfl⟩
  have h₁ : ∑ q ∈ I, m q * (meanOf β η Λ f (U q) - meanOf β η Λ f (U' q)) ^ 2 ≤
      6 * B * (∑ q ∈ I, varOf β η Λ f (U q) + ∑ q ∈ I, varOf β η Λ f (U' q) + ∑ q ∈ I, T q) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun q hq ↦ mass_mul_sq_le hd hβ hΛ f (hflip q hq).2 (hm q hq)
      (hB q hq) (hB' q hq) (hT q)
  have h₂ := sum_varOf_le hd hβ hΛ hf I hU (fun _ hW ↦ card_carries_le I hv hN hW) n
  have h₃ := sum_varOf_le hd hβ hΛ hf I hU' (fun _ hW ↦ card_carries_le I hv hN' hW) n
  have h₄ : ∑ q ∈ I, T q ≤
      N * (4 * (Λ.card : ℝ) ^ 2 * Real.exp (3 * β * n) * flipEnergy β η Λ f) := by
    rw [Finset.sum_congr rfl fun q _ ↦ hT q]
    exact sum_flips_le hβ0 f hn I hU hv hN
  -- the numbers
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Λ.card := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (3 * β * n) * flipEnergy β η Λ f := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = Real.exp (-(β - coldFrom d) * n) * (b - a) ^ 2 := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact mul_nonneg (Real.exp_pos _).le (flipEnergy_nonneg f)
  have hcube : L ^ 2 ≤ L ^ 3 := by
    rw [hL]
    have h : Λ.card ^ 2 ≤ Λ.card ^ 3 := by
      rcases Nat.eq_zero_or_pos Λ.card with h | h
      · simp [h]
      · exact Nat.pow_le_pow_right h (by norm_num)
    exact_mod_cast h
  have a₁ : ∑ q ∈ I, varOf β η Λ f (U q) ≤ N * (L ^ 3 * E + L ^ 2 * Q) := by
    refine h₂.trans (le_of_eq ?_)
    rw [Nat.cast_mul, hL, hE, hQ]
    ring
  have a₂ : ∑ q ∈ I, varOf β η Λ f (U' q) ≤ N * (L ^ 3 * E + L ^ 2 * Q) := by
    refine h₃.trans (le_of_eq ?_)
    rw [Nat.cast_mul, hL, hE, hQ]
    ring
  have a₃ : ∑ q ∈ I, T q ≤ N * (4 * L ^ 3 * E) := by
    refine h₄.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
    calc 4 * (Λ.card : ℝ) ^ 2 * Real.exp (3 * β * n) * flipEnergy β η Λ f = 4 * (L ^ 2 * E) := by
          rw [hL, hE]
          ring
      _ ≤ 4 * (L ^ 3 * E) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcube hE0) zero_le_four
      _ = 4 * L ^ 3 * E := by ring
  have a₄ : 0 ≤ 6 * B := mul_nonneg (by norm_num) hB0
  refine (h₁.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add a₁ a₂) a₃) a₄)).trans
    (le_of_eq ?_)
  rw [hL, hE, hQ]
  ring

open scoped Classical in
/-- **Paths of sets.**  The path `i` leads from `U i 0` to `U i (len i)`, and its step `j` changes
nothing or flips the spin at `v i j`.  The number `N` bounds, for each configuration `W` and each
site `x`, the number of the steps that flip `x` and begin, or end, at a set contained in `W`. -/
theorem sum_paths_le (hd : 2 ≤ d) (hβ : coldFrom d ≤ β) (hΛ : Escapes η Λ)
    {f : Finset (Site d) → ℝ} {a b : ℝ} (hf : ∀ W ⊆ Λ, a ≤ f W ∧ f W ≤ b) {n : ℕ}
    (hn : 2 * d ≤ n) {ι : Type*} (s : Finset ι) {len : ι → ℕ} {U : ι → ℕ → Finset (Site d)}
    {v : ι → ℕ → Site d} {k N : ℕ} {B : ℝ} (hB0 : 0 ≤ B) (hlen : ∀ i ∈ s, len i ≤ k)
    (hU : ∀ i ∈ s, ∀ j ≤ len i, U i j ⊆ Λ)
    (hstep : ∀ i ∈ s, ∀ j < len i, U i (j + 1) = U i j ∨
      v i j ∈ Λ ∧ U i (j + 1) = symmDiff (U i j) {v i j})
    (hB : ∀ i ∈ s, ∀ j ≤ len i, massOf β η Λ (U i 0) ≤ B * massOf β η Λ (U i j))
    (hN : ∀ W ⊆ Λ, ∀ x ∈ Λ, ((s.sigma fun i ↦ Finset.range (len i)).filter fun q ↦
      U q.1 (q.2 + 1) ≠ U q.1 q.2 ∧ v q.1 q.2 = x ∧ Carries η W (U q.1 q.2)).card ≤ N)
    (hN' : ∀ W ⊆ Λ, ∀ x ∈ Λ, ((s.sigma fun i ↦ Finset.range (len i)).filter fun q ↦
      U q.1 (q.2 + 1) ≠ U q.1 q.2 ∧ v q.1 q.2 = x ∧ Carries η W (U q.1 (q.2 + 1))).card ≤ N) :
    ∑ i ∈ s, massOf β η Λ (U i 0) *
        (meanOf β η Λ f (U i 0) - meanOf β η Λ f (U i (len i))) ^ 2 ≤
      6 * k * B * N * (6 * (Λ.card : ℝ) ^ 3 * Real.exp (3 * β * n) * flipEnergy β η Λ f +
        2 * (Λ.card : ℝ) ^ 2 * Real.exp (-(β - coldFrom d) * n) * (b - a) ^ 2) := by
  -- the steps that change something
  obtain ⟨I, hI⟩ : ∃ I : Finset ((_ : ι) × ℕ), I = (s.sigma fun i ↦ Finset.range (len i)).filter
    fun q ↦ U q.1 (q.2 + 1) ≠ U q.1 q.2 := ⟨_, rfl⟩
  have hsub : ∀ g : (_ : ι) × ℕ → Finset (Site d), (∀ W ⊆ Λ, ∀ x ∈ Λ,
      ((s.sigma fun i ↦ Finset.range (len i)).filter fun q ↦ U q.1 (q.2 + 1) ≠ U q.1 q.2 ∧
        v q.1 q.2 = x ∧ Carries η W (g q)).card ≤ N) → ∀ W ⊆ Λ, ∀ x ∈ Λ,
          (I.filter fun q ↦ v q.1 q.2 = x ∧ Carries η W (g q)).card ≤ N := by
    intro g hg W hW x hx
    refine le_trans (Finset.card_le_card fun q hq ↦ ?_) (hg W hW x hx)
    have h := Finset.mem_filter.1 hq
    rw [hI] at h
    have h' := Finset.mem_filter.1 h.1
    exact Finset.mem_filter.2 ⟨h'.1, h'.2, h.2⟩
  have hmem' : ∀ q ∈ I, (q.1 ∈ s ∧ q.2 < len q.1) ∧ U q.1 (q.2 + 1) ≠ U q.1 q.2 := by
    intro q hq
    rw [hI] at hq
    have h := Finset.mem_filter.1 hq
    have h' := Finset.mem_sigma.1 h.1
    exact ⟨⟨h'.1, Finset.mem_range.1 h'.2⟩, h.2⟩
  have hmem : ∀ q ∈ I, q.1 ∈ s ∧ q.2 < len q.1 := fun q hq ↦ (hmem' q hq).1
  have hflip : ∀ q ∈ I, v q.1 q.2 ∈ Λ ∧ U q.1 (q.2 + 1) = symmDiff (U q.1 q.2) {v q.1 q.2} :=
    fun q hq ↦ (hstep q.1 (hmem q hq).1 q.2 (hmem q hq).2).resolve_left (hmem' q hq).2
  have h₁ : ∑ q ∈ I, massOf β η Λ (U q.1 0) *
      (meanOf β η Λ f (U q.1 q.2) - meanOf β η Λ f (U q.1 (q.2 + 1))) ^ 2 ≤
        6 * B * (N * (6 * (Λ.card : ℝ) ^ 3 * Real.exp (3 * β * n) * flipEnergy β η Λ f +
          2 * (Λ.card : ℝ) ^ 2 * Real.exp (-(β - coldFrom d) * n) * (b - a) ^ 2)) :=
    sum_steps_le hd hβ hΛ hf hn I (m := fun q ↦ massOf β η Λ (U q.1 0)) (U := fun q ↦ U q.1 q.2)
      (U' := fun q ↦ U q.1 (q.2 + 1)) (v := fun q ↦ v q.1 q.2) hB0
      (fun q _ ↦ (massOf_pos (U q.1 0)).le)
      (fun q hq ↦ hU q.1 (hmem q hq).1 q.2 (hmem q hq).2.le)
      (fun q hq ↦ hU q.1 (hmem q hq).1 (q.2 + 1) (hmem q hq).2) hflip
      (fun q hq ↦ hB q.1 (hmem q hq).1 q.2 (hmem q hq).2.le)
      (fun q hq ↦ hB q.1 (hmem q hq).1 (q.2 + 1) (hmem q hq).2)
      (hsub (fun q ↦ U q.1 q.2) hN) (hsub (fun q ↦ U q.1 (q.2 + 1)) hN')
  -- one path
  have h₂ : ∀ i ∈ s, massOf β η Λ (U i 0) *
      (meanOf β η Λ f (U i 0) - meanOf β η Λ f (U i (len i))) ^ 2 ≤
        ∑ j ∈ Finset.range (len i), k * (massOf β η Λ (U i 0) *
          (meanOf β η Λ f (U i j) - meanOf β η Λ f (U i (j + 1))) ^ 2) := by
    intro i hi
    have h₃ : (meanOf β η Λ f (U i 0) - meanOf β η Λ f (U i (len i))) ^ 2 ≤
        k * ∑ j ∈ Finset.range (len i),
          (meanOf β η Λ f (U i j) - meanOf β η Λ f (U i (j + 1))) ^ 2 :=
      sq_sub_le_sum (hlen i hi) fun j ↦ meanOf β η Λ f (U i j)
    refine (mul_le_mul_of_nonneg_left h₃ (massOf_pos (U i 0)).le).trans (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  -- all paths
  have h₄ : ∑ q ∈ I, (k : ℝ) * (massOf β η Λ (U q.1 0) *
      (meanOf β η Λ f (U q.1 q.2) - meanOf β η Λ f (U q.1 (q.2 + 1))) ^ 2) =
        ∑ q ∈ (s.sigma fun i ↦ Finset.range (len i)), (k : ℝ) * (massOf β η Λ (U q.1 0) *
          (meanOf β η Λ f (U q.1 q.2) - meanOf β η Λ f (U q.1 (q.2 + 1))) ^ 2) := by
    rw [hI]
    refine Finset.sum_filter_of_ne fun q _ hq he ↦ hq ?_
    rw [he]
    ring
  refine (Finset.sum_le_sum h₂).trans ?_
  rw [Finset.sum_sigma', ← h₄, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k)).trans (le_of_eq ?_)
  ring

open scoped Classical in
/-- **Counting the steps.**  Each step has a label.  Suppose that at most `K₁` steps have a given
label and begin (`r = 0`) or end (`r = 1`) at a given set; that at most `K₂` labels belong to steps
that flip a given site; and that a configuration contains at most `K₃` of the sets at which the
steps with a given label begin or end.  Then at most `K₁ * K₃ * K₂` steps flip a given site and
begin or end at a set contained in a given configuration. -/
theorem card_steps_le {ι D : Type*} (s : Finset ι) {len : ι → ℕ} {U : ι → ℕ → Finset (Site d)}
    {v : ι → ℕ → Site d} (label : ι → ℕ → D) {K₁ K₂ K₃ : ℕ} {r : ℕ}
    (hstart : ∀ (l : D) (V : Finset (Site d)), ((s.sigma fun i ↦ Finset.range (len i)).filter
      fun q ↦ label q.1 q.2 = l ∧ U q.1 (q.2 + r) = V).card ≤ K₁)
    (hlabel : ∀ x ∈ Λ, (((s.sigma fun i ↦ Finset.range (len i)).filter fun q ↦
      U q.1 (q.2 + 1) ≠ U q.1 q.2 ∧ v q.1 q.2 = x).image fun q ↦ label q.1 q.2).card ≤ K₂)
    (hsets : ∀ W ⊆ Λ, ∀ l : D, (((s.sigma fun i ↦ Finset.range (len i)).filter fun q ↦
      label q.1 q.2 = l ∧ Carries η W (U q.1 (q.2 + r))).image fun q ↦ U q.1 (q.2 + r)).card ≤ K₃)
    {W : Finset (Site d)} (hW : W ⊆ Λ) {x : Site d} (hx : x ∈ Λ) :
    ((s.sigma fun i ↦ Finset.range (len i)).filter fun q ↦ U q.1 (q.2 + 1) ≠ U q.1 q.2 ∧
      v q.1 q.2 = x ∧ Carries η W (U q.1 (q.2 + r))).card ≤ K₁ * K₃ * K₂ := by
  refine (Finset.card_le_mul_card_image (f := fun q : (_ : ι) × ℕ ↦ label q.1 q.2) _ (K₁ * K₃)
    fun l _ ↦ ?_).trans (Nat.mul_le_mul_left _ (le_trans (Finset.card_le_card ?_) (hlabel x hx)))
  · -- the steps with the label `l`
    refine (Finset.card_le_mul_card_image (f := fun q : (_ : ι) × ℕ ↦ U q.1 (q.2 + r)) _ K₁
      fun V _ ↦ ?_).trans (Nat.mul_le_mul_left _ (le_trans (Finset.card_le_card ?_)
        (hsets W hW l)))
    · refine le_trans (Finset.card_le_card fun q hq ↦ ?_) (hstart l V)
      have h₁ := Finset.mem_filter.1 hq
      have h₂ := Finset.mem_filter.1 h₁.1
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h₂.1).1, h₂.2, h₁.2⟩
    · intro V hV
      obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hV
      have h₁ := Finset.mem_filter.1 hq
      have h₂ := Finset.mem_filter.1 h₁.1
      exact Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨h₂.1, h₁.2, h₂.2.2.2⟩, e⟩
  · intro l hl
    obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hl
    have h₁ := Finset.mem_filter.1 hq
    exact Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨h₁.1, h₁.2.1, h₁.2.2.1⟩, e⟩

open scoped Classical in
/-- **Paths of sets whose steps have labels.**  One number `K` bounds everything:

* the paths have at most `K` steps, and no event of a path is more than `K` times less likely than
  its first one;
* at most `K` steps have a given label and begin at a given set, and the same for the ends;
* at most `K` labels belong to steps that flip a given site;
* a configuration contains at most `K` of the sets at which the steps with a given label begin, and
  the same for the ends. -/
theorem sum_paths_le_of_labels (hd : 2 ≤ d) (hβ : coldFrom d ≤ β) (hΛ : Escapes η Λ)
    {f : Finset (Site d) → ℝ} {a b : ℝ} (hf : ∀ W ⊆ Λ, a ≤ f W ∧ f W ≤ b) {n : ℕ}
    (hn : 2 * d ≤ n) {ι D : Type*} (s : Finset ι) {len : ι → ℕ} {U : ι → ℕ → Finset (Site d)}
    {v : ι → ℕ → Site d} (label : ι → ℕ → D) {K : ℕ} (hlen : ∀ i ∈ s, len i ≤ K)
    (hU : ∀ i ∈ s, ∀ j ≤ len i, U i j ⊆ Λ)
    (hstep : ∀ i ∈ s, ∀ j < len i, U i (j + 1) = U i j ∨
      v i j ∈ Λ ∧ U i (j + 1) = symmDiff (U i j) {v i j})
    (hB : ∀ i ∈ s, ∀ j ≤ len i, massOf β η Λ (U i 0) ≤ K * massOf β η Λ (U i j))
    (hstart : ∀ r : ℕ, r ≤ 1 → ∀ (l : D) (V : Finset (Site d)),
      ((s.sigma fun i ↦ Finset.range (len i)).filter fun q ↦
        label q.1 q.2 = l ∧ U q.1 (q.2 + r) = V).card ≤ K)
    (hlabel : ∀ x ∈ Λ, (((s.sigma fun i ↦ Finset.range (len i)).filter fun q ↦
      U q.1 (q.2 + 1) ≠ U q.1 q.2 ∧ v q.1 q.2 = x).image fun q ↦ label q.1 q.2).card ≤ K)
    (hsets : ∀ r : ℕ, r ≤ 1 → ∀ W ⊆ Λ, ∀ l : D,
      (((s.sigma fun i ↦ Finset.range (len i)).filter fun q ↦
        label q.1 q.2 = l ∧ Carries η W (U q.1 (q.2 + r))).image
          fun q ↦ U q.1 (q.2 + r)).card ≤ K) :
    ∑ i ∈ s, massOf β η Λ (U i 0) *
        (meanOf β η Λ f (U i 0) - meanOf β η Λ f (U i (len i))) ^ 2 ≤
      6 * (K : ℝ) ^ 5 * (6 * (Λ.card : ℝ) ^ 3 * Real.exp (3 * β * n) * flipEnergy β η Λ f +
        2 * (Λ.card : ℝ) ^ 2 * Real.exp (-(β - coldFrom d) * n) * (b - a) ^ 2) := by
  refine (sum_paths_le hd hβ hΛ hf hn s (B := (K : ℝ)) (N := K * K * K) (Nat.cast_nonneg K) hlen hU
    hstep hB
    (fun W hW x hx ↦ card_steps_le s label (r := 0) (hstart 0 zero_le_one) hlabel
      (hsets 0 zero_le_one) hW hx)
    fun W hW x hx ↦ card_steps_le s label (r := 1) (hstart 1 le_rfl) hlabel
      (hsets 1 le_rfl) hW hx).trans (le_of_eq ?_)
  rw [Nat.cast_mul, Nat.cast_mul]
  ring

end Paths

end Bubbles
