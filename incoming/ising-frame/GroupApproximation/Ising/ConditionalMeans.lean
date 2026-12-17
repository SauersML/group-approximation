import Mathlib
import GroupApproximation.Ising.Bubbles

/-!
# Conditional means of the cold Ising model, changed one site at a time

The setting is that of `GroupApproximation.Ising.Bubbles`.  For `U ⊆ Λ` let `meanOf β η Λ f U` be
the mean of `f` on the event that the configuration contains `spins η U`.

* `sq_meanOf_sub_le`: if two sets differ in one site, the square of the difference of the two means
  is at most `6` times the sum of the two conditional variances and of the conditional mean square
  change of `f` when the spin at this site is flipped.
* `sum_paths_le`: let `U i 0, U i 1, …, U i (len i)` be paths in which each set is equal to the one
  before or differs from it in one site.  Suppose that the events of a path are not much less likely
  than its first event, and that a configuration contains only few of the sets at which a given site
  changes.  Then the square of the difference of the means at the two ends, summed over the paths
  with the weights of the first events, is bounded by the energy.
* `card_steps_le`: how to count these sets with the help of labels of the steps.
* `sum_paths_le_of_labels`: both together.

The length `n` of the contours at which one cuts has nothing to do with the paths.  So a factor that
comes from the paths does no harm, if `n` is large in comparison with them.
-/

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
    rwa [if_pos hΓV] at h₃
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
  have hd1 : 1 ≤ d := one_le_two.trans hd
  have hβ0 : 0 ≤ β := (coldFrom_nonneg hd1).trans hβ
  have hE := flipEnergy_nonneg (β := β) (η := η) (Λ := Λ) f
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
  replace hN := hsub (fun q ↦ U q.1 q.2) hN
  replace hN' := hsub (fun q ↦ U q.1 (q.2 + 1)) hN'
  have hmem' : ∀ q ∈ I, (q.1 ∈ s ∧ q.2 < len q.1) ∧ U q.1 (q.2 + 1) ≠ U q.1 q.2 := by
    intro q hq
    rw [hI] at hq
    have h := Finset.mem_filter.1 hq
    have h' := Finset.mem_sigma.1 h.1
    exact ⟨⟨h'.1, Finset.mem_range.1 h'.2⟩, h.2⟩
  have hmem : ∀ q ∈ I, q.1 ∈ s ∧ q.2 < len q.1 := fun q hq ↦ (hmem' q hq).1
  have hflip : ∀ q ∈ I, v q.1 q.2 ∈ Λ ∧ U q.1 (q.2 + 1) = symmDiff (U q.1 q.2) {v q.1 q.2} :=
    fun q hq ↦ (hstep q.1 (hmem q hq).1 q.2 (hmem q hq).2).resolve_left (hmem' q hq).2
  have hvI : ∀ q ∈ I, v q.1 q.2 ∈ Λ := fun q hq ↦ (hflip q hq).1
  -- `T q` is the mean square change of `f` when the spin at the site of the step is flipped
  obtain ⟨T, hT⟩ : ∃ T : (_ : ι) × ℕ → ℝ, ∀ q, T q = ∑ V ∈ farSets η Λ (U q.1 q.2),
    prob β η Λ (symmDiff (U q.1 q.2) V) * (f (symmDiff (U q.1 q.2) V) -
      f (symmDiff (symmDiff (U q.1 q.2) V) {v q.1 q.2})) ^ 2 := ⟨_, fun _ ↦ rfl⟩
  have hquot : ∀ {P M y : ℝ}, 0 < M → 0 ≤ y → P ≤ B * M → P * (y / M) ≤ B * y := by
    intro P M y hM hy hP
    refine (mul_le_mul_of_nonneg_right hP (div_nonneg hy hM.le)).trans (le_of_eq ?_)
    rw [mul_assoc, mul_div_cancel₀ _ hM.ne']
  -- one step
  have h₁ : ∀ q ∈ I, massOf β η Λ (U q.1 0) *
      (meanOf β η Λ f (U q.1 q.2) - meanOf β η Λ f (U q.1 (q.2 + 1))) ^ 2 ≤
        6 * B * (varOf β η Λ f (U q.1 q.2) + varOf β η Λ f (U q.1 (q.2 + 1)) + T q) := by
    intro q hq
    obtain ⟨hqs, hql⟩ := hmem q hq
    have h₂ := sq_meanOf_sub_le hd hβ hΛ f (U q.1 q.2) (v q.1 q.2)
    rw [← (hflip q hq).2, ← hT q] at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₂ (massOf_pos (β := β) (η := η) (Λ := Λ) (U q.1 0)).le
    have hT0 : 0 ≤ T q := by
      rw [hT q]
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (prob_pos _).le (sq_nonneg _)
    have h₄ := hquot (massOf_pos (β := β) (η := η) (Λ := Λ) (U q.1 q.2))
      (varOf_nonneg (β := β) (η := η) (Λ := Λ) f (U q.1 q.2)) (hB q.1 hqs q.2 hql.le)
    have h₅ := hquot (massOf_pos (β := β) (η := η) (Λ := Λ) (U q.1 (q.2 + 1)))
      (varOf_nonneg (β := β) (η := η) (Λ := Λ) f (U q.1 (q.2 + 1))) (hB q.1 hqs (q.2 + 1) hql)
    have h₆ := hquot (massOf_pos (β := β) (η := η) (Λ := Λ) (U q.1 q.2)) hT0
      (hB q.1 hqs q.2 hql.le)
    linarith
  -- one path
  have h₂ : ∀ i ∈ s, massOf β η Λ (U i 0) *
      (meanOf β η Λ f (U i 0) - meanOf β η Λ f (U i (len i))) ^ 2 ≤
        ∑ j ∈ Finset.range (len i), k * (massOf β η Λ (U i 0) *
          (meanOf β η Λ f (U i j) - meanOf β η Λ f (U i (j + 1))) ^ 2) := by
    intro i hi
    have hm := (massOf_pos (β := β) (η := η) (Λ := Λ) (U i 0)).le
    have h₃ : meanOf β η Λ f (U i 0) - meanOf β η Λ f (U i (len i)) =
        ∑ j ∈ Finset.range (len i),
          (meanOf β η Λ f (U i j) - meanOf β η Λ f (U i (j + 1))) :=
      (Finset.sum_range_sub' (fun j ↦ meanOf β η Λ f (U i j)) (len i)).symm
    have h₄ : (∑ j ∈ Finset.range (len i),
        (meanOf β η Λ f (U i j) - meanOf β η Λ f (U i (j + 1)))) ^ 2 ≤
          len i * ∑ j ∈ Finset.range (len i),
            (meanOf β η Λ f (U i j) - meanOf β η Λ f (U i (j + 1))) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.range (len i))
        (f := fun j ↦ meanOf β η Λ f (U i j) - meanOf β η Λ f (U i (j + 1)))
      rwa [Finset.card_range] at h
    have h₅ : (len i : ℝ) ≤ k := Nat.cast_le.2 (hlen i hi)
    have h₆ : 0 ≤ ∑ j ∈ Finset.range (len i),
        (meanOf β η Λ f (U i j) - meanOf β η Λ f (U i (j + 1))) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [h₃]
    refine (mul_le_mul_of_nonneg_left (h₄.trans (mul_le_mul_of_nonneg_right h₅ h₆)) hm).trans
      (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  -- all paths
  have h₃ : ∑ i ∈ s, massOf β η Λ (U i 0) *
      (meanOf β η Λ f (U i 0) - meanOf β η Λ f (U i (len i))) ^ 2 ≤
        k * (6 * B * (∑ q ∈ I, varOf β η Λ f (U q.1 q.2) +
          ∑ q ∈ I, varOf β η Λ f (U q.1 (q.2 + 1)) + ∑ q ∈ I, T q)) := by
    refine (Finset.sum_le_sum h₂).trans ?_
    have h₄ : ∑ q ∈ I, (k : ℝ) * (massOf β η Λ (U q.1 0) *
        (meanOf β η Λ f (U q.1 q.2) - meanOf β η Λ f (U q.1 (q.2 + 1))) ^ 2) =
          ∑ q ∈ (s.sigma fun i ↦ Finset.range (len i)), (k : ℝ) * (massOf β η Λ (U q.1 0) *
            (meanOf β η Λ f (U q.1 q.2) - meanOf β η Λ f (U q.1 (q.2 + 1))) ^ 2) := by
      rw [hI]
      refine Finset.sum_filter_of_ne fun q _ hq he ↦ hq ?_
      rw [he]
      ring
    rw [Finset.sum_sigma', ← h₄, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum h₁).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- the variances
  have hcount : ∀ g : (_ : ι) × ℕ → Finset (Site d), (∀ W ⊆ Λ, ∀ x ∈ Λ,
      (I.filter fun q ↦ v q.1 q.2 = x ∧ Carries η W (g q)).card ≤ N) →
        ∀ W ⊆ Λ, (I.filter fun q ↦ Carries η W (g q)).card ≤ N * Λ.card := by
    intro g hg W hW
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun q : (_ : ι) × ℕ ↦ v q.1 q.2)
      (fun q hq ↦ hvI q (Finset.mem_filter.1 hq).1) N fun x hx ↦ ?_
    refine le_trans (Finset.card_le_card fun q hq ↦ ?_) (hg W hW x hx)
    have h := Finset.mem_filter.1 hq
    have h' := Finset.mem_filter.1 h.1
    exact Finset.mem_filter.2 ⟨h'.1, h.2, h'.2⟩
  have h₄ := sum_varOf_le hd hβ hΛ hf I (U := fun q ↦ U q.1 q.2)
    (fun q hq ↦ hU q.1 (hmem q hq).1 q.2 (hmem q hq).2.le)
    (hcount (fun q ↦ U q.1 q.2) hN) n
  have h₅ := sum_varOf_le hd hβ hΛ hf I (U := fun q ↦ U q.1 (q.2 + 1))
    (fun q hq ↦ hU q.1 (hmem q hq).1 (q.2 + 1) (hmem q hq).2)
    (hcount (fun q ↦ U q.1 (q.2 + 1)) hN') n
  -- the flips
  obtain ⟨G, hG⟩ : ∃ G : Finset (Site d) → Site d → ℝ, ∀ W x, G W x =
      prob β η Λ W * (f W - f (symmDiff W {x})) ^ 2 := ⟨_, fun _ _ ↦ rfl⟩
  have hG0 : ∀ W x, 0 ≤ G W x := by
    intro W x
    rw [hG]
    exact mul_nonneg (prob_pos _).le (sq_nonneg _)
  have h₆ : ∑ q ∈ I, T q ≤ N * ∑ x ∈ Λ, ∑ W ∈ Λ.powerset, G W x := by
    calc ∑ q ∈ I, T q = ∑ q ∈ I, ∑ W ∈ Λ.powerset,
          if Carries η W (U q.1 q.2) then G W (v q.1 q.2) else 0 := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have h₇ := sum_farSets (η := η) (hU q.1 (hmem q hq).1 q.2 (hmem q hq).2.le)
            fun W ↦ G W (v q.1 q.2)
          rw [Finset.sum_filter] at h₇
          rw [← h₇, hT q]
          exact Finset.sum_congr rfl fun V _ ↦ (hG _ _).symm
      _ = ∑ W ∈ Λ.powerset, ∑ q ∈ I,
          if Carries η W (U q.1 q.2) then G W (v q.1 q.2) else 0 := Finset.sum_comm
      _ ≤ ∑ W ∈ Λ.powerset, N * ∑ x ∈ Λ, G W x := by
          refine Finset.sum_le_sum fun W hW ↦ ?_
          rw [← Finset.sum_filter]
          refine sum_comp_le (I.filter fun q ↦ Carries η W (U q.1 q.2)) (fun q ↦ v q.1 q.2)
            (fun q hq ↦ hvI q (Finset.mem_filter.1 hq).1) (fun x hx ↦ ?_) fun x _ ↦ hG0 W x
          refine le_trans (Finset.card_le_card fun q hq ↦ ?_) (hN W (Finset.mem_powerset.1 hW) x hx)
          have h := Finset.mem_filter.1 hq
          have h' := Finset.mem_filter.1 h.1
          exact Finset.mem_filter.2 ⟨h'.1, h.2, h'.2⟩
      _ = N * ∑ x ∈ Λ, ∑ W ∈ Λ.powerset, G W x := by
          rw [← Finset.mul_sum, Finset.sum_comm]
  have hL := Nat.cast_nonneg (α := ℝ) Λ.card
  have h₇ : ∑ x ∈ Λ, ∑ W ∈ Λ.powerset, G W x ≤
      Λ.card * (4 * Λ.card * Real.exp (3 * β * n) * flipEnergy β η Λ f) := by
    have h₈ : ∀ x ∈ Λ, ∑ W ∈ Λ.powerset, G W x ≤
        4 * Λ.card * Real.exp (3 * β * n) * flipEnergy β η Λ f := by
      intro x hx
      rw [Finset.sum_congr rfl fun W _ ↦ hG W x]
      refine (sum_flip_le hβ0 (Finset.singleton_subset_iff.2 hx) f).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (mul_nonneg zero_le_four hL)) hE
      have h₉ : ((bdry ({x} : Finset (Site d))).card : ℝ) ≤ n := by
        exact_mod_cast (card_bdry_singleton x).trans hn
      have h₁₀ := mul_le_mul_of_nonneg_left h₉ hβ0
      have h₁₁ := mul_nonneg hβ0 (Nat.cast_nonneg (α := ℝ) n)
      linarith
    refine (Finset.sum_le_sum h₈).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  -- the numbers
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Λ.card := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = Real.exp (3 * β * n) * flipEnergy β η Λ f := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = Real.exp (-(β - coldFrom d) * n) * (b - a) ^ 2 := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hEdef]
    exact mul_nonneg (Real.exp_pos _).le hE
  have hN0 := Nat.cast_nonneg (α := ℝ) N
  have hcube : L ^ 2 ≤ L ^ 3 := by
    rw [hLdef]
    have h₈ : Λ.card ^ 2 ≤ Λ.card ^ 3 := by
      rcases Nat.eq_zero_or_pos Λ.card with h | h
      · simp [h]
      · exact Nat.pow_le_pow_right h (by norm_num)
    exact_mod_cast h₈
  have a₁ : ∑ q ∈ I, varOf β η Λ f (U q.1 q.2) ≤ N * (L ^ 3 * E + L ^ 2 * Q) := by
    refine h₄.trans (le_of_eq ?_)
    rw [Nat.cast_mul, hLdef, hEdef, hQdef]
    ring
  have a₂ : ∑ q ∈ I, varOf β η Λ f (U q.1 (q.2 + 1)) ≤ N * (L ^ 3 * E + L ^ 2 * Q) := by
    refine h₅.trans (le_of_eq ?_)
    rw [Nat.cast_mul, hLdef, hEdef, hQdef]
    ring
  have a₃ : ∑ q ∈ I, T q ≤ N * (4 * L ^ 3 * E) := by
    refine h₆.trans (mul_le_mul_of_nonneg_left (h₇.trans ?_) hN0)
    have h₈ := mul_le_mul_of_nonneg_right hcube hE0
    calc (Λ.card : ℝ) * (4 * Λ.card * Real.exp (3 * β * n) * flipEnergy β η Λ f)
        = 4 * (L ^ 2 * E) := by
          rw [hLdef, hEdef]
          ring
      _ ≤ 4 * (L ^ 3 * E) := mul_le_mul_of_nonneg_left h₈ zero_le_four
      _ = 4 * L ^ 3 * E := by ring
  have a₄ : 0 ≤ (k : ℝ) * (6 * B) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hB0)
  refine h₃.trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add a₁ a₂) a₃) a₄).trans (le_of_eq ?_)
  rw [hLdef, hEdef, hQdef]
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
