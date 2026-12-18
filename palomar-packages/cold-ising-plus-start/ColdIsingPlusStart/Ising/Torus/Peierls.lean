/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.ClusterExpansion.LinkedSets
public import ColdIsingPlusStart.Ising.Contours
public import ColdIsingPlusStart.Ising.Torus.Contours
public import ColdIsingPlusStart.Ising.Torus.Defs
public import ColdIsingPlusStart.MarkovChain.Attractive

/-!
# Large components are rare on the torus

A configuration is `Short m` if no connected set of bonds with unequal spins has `m` or more
elements.

* `chance_not_short_le`: for `b ≥ 8 * d + 1` and `n ≥ 2 * m + 1`, a configuration is not short with
  probability at most `2 * d * n ^ d * exp (-m)`.

A single large component need not be a boundary, because it can wind around the torus.  But all
large components together are the boundary of a set of sites.  So they can be taken away together:
`strip m σ` has the small components of `σ` and no others.  With the family of the large components
it determines `σ`, by `eq_of_strip`, and the weight of `σ` is the weight of `strip m σ` times
`exp (-b * #A)` for each large component `A`.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Torus

open LinkedSets FiniteMarkov

noncomputable section

variable {d n : ℕ} [NeZero n]

/-! ## 1. Taking away the large components -/

section Strip

/-- The spin that belongs to an element of `ZMod 2`. -/
def unspin (z : ZMod 2) : Bool :=
  decide (z = 0)

theorem spin_unspin : ∀ z : ZMod 2, spin (unspin z) = z := by decide

/-- The configuration `σ` without its large components. -/
def strip (m : ℕ) (σ : Config d n) : Config d n :=
  fun x ↦ unspin (spin (σ x) + (ground m σ x + ground m σ 0))

theorem spin_strip (m : ℕ) (σ : Config d n) (x : Site d n) :
    spin (strip m σ x) = spin (σ x) + (ground m σ x + ground m σ 0) :=
  spin_unspin _

/-- The bonds with unequal spins in `strip m σ` are those of the small components of `σ`. -/
theorem ind_unequal_strip (hd : 2 ≤ d) {m : ℕ} (hn : 2 * m + 1 ≤ n) (σ : Config d n)
    (e : Bond d n) :
    Contours.ind (unequal (strip m σ)) e = ∑ A ∈ small m σ, Contours.ind A e := by
  have h₁ : Contours.ind (unequal (strip m σ)) e =
      spin (strip m σ e.1) + spin (strip m σ (tip e)) :=
    Contours.eq_ind (f := bd fun x ↦ spin (strip m σ x)) (fun _ ↦ mem_unequal_iff_bd) e
  have h₂ : ground m σ e.1 + ground m σ (tip e) = ∑ A ∈ large m σ, Contours.ind A e :=
    bd_ground hd hn σ e
  have h₃ : spin (σ e.1) + spin (σ (tip e)) =
      ∑ A ∈ small m σ, Contours.ind A e + ∑ A ∈ large m σ, Contours.ind A e :=
    (sum_ind_parts σ e).symm.trans (sum_small_add_large m σ fun A ↦ Contours.ind A e)
  rw [h₁, spin_strip, spin_strip]
  linear_combination h₃ + h₂ +
    (∑ A ∈ large m σ, Contours.ind A e + ground m σ 0) * Contours.two_eq_zero

omit [NeZero n] in
theorem card_biUnion_parts (hd : 2 ≤ d) {B : Finset (Bond d n)} {F : Finset (Finset (Bond d n))}
    (hF : F ⊆ parts near B) : (F.biUnion id).card = ∑ A ∈ F, A.card := by
  refine Finset.card_biUnion fun A hA A' hA' hne ↦ Finset.disjoint_left.2 fun e he he' ↦ ?_
  exact parts_apart near_symm (hF (Finset.mem_coe.1 hA)) (hF (Finset.mem_coe.1 hA')) hne e he e
    he' (near_refl hd e)

theorem card_unequal (hd : 2 ≤ d) {m : ℕ} (hn : 2 * m + 1 ≤ n) (σ : Config d n) :
    (unequal σ).card = (unequal (strip m σ)).card + ∑ A ∈ large m σ, A.card := by
  have h₁ : unequal (strip m σ) = (small m σ).biUnion id := by
    refine Contours.ext_ind fun e ↦ ?_
    rw [ind_unequal_strip hd hn, sum_ind (small_subset m σ)]
  have h₂ : (unequal σ).card = ∑ A ∈ parts near (unequal σ), A.card := by
    rw [← card_biUnion_parts hd (Finset.Subset.refl (parts near (unequal σ))),
      biUnion_parts near_symm]
  rw [h₂, h₁, card_biUnion_parts hd (small_subset m σ)]
  exact sum_small_add_large m σ fun A ↦ A.card

omit [NeZero n] in
/-- The weight of a set of bonds. -/
def bondWeight (b : ℝ) (A : Finset (Bond d n)) : ℝ :=
  Real.exp (-(b * (A.card : ℝ)))

omit [NeZero n] in
theorem bondWeight_nonneg (b : ℝ) (A : Finset (Bond d n)) : 0 ≤ bondWeight b A :=
  (Real.exp_pos _).le

theorem weight_eq (hd : 2 ≤ d) {m : ℕ} (hn : 2 * m + 1 ≤ n) (b : ℝ) (σ : Config d n) :
    weight b σ = (∏ A ∈ large m σ, bondWeight b A) * weight b (strip m σ) := by
  have h₁ : ∏ A ∈ large m σ, bondWeight b A =
      Real.exp (-(b * ((∑ A ∈ large m σ, A.card : ℕ) : ℝ))) := by
    rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    rfl
  unfold weight
  rw [h₁, ← Real.exp_add, card_unequal hd hn σ, Nat.cast_add]
  exact congrArg Real.exp (by ring)

/-- **The large components and the rest determine the configuration.** -/
theorem eq_of_strip (hd : 2 ≤ d) {m : ℕ} (hn : 2 * m + 1 ≤ n) {σ τ : Config d n}
    (h₁ : large m σ = large m τ) (h₂ : strip m σ = strip m τ) : σ = τ := by
  have h₃ : ∀ x, ground m σ x + ground m τ x = ground m σ 0 + ground m τ 0 := by
    intro x
    refine eq_of_step (f := fun y ↦ ground m σ y + ground m τ y) (fun y i ↦ ?_) x 0
    have h₄ : ground m σ y + ground m σ (y + (Pi.single i 1 : Site d n)) =
        ∑ A ∈ large m τ, Contours.ind A ((y, i) : Bond d n) := by
      rw [← h₁]
      exact bd_ground hd hn σ (y, i)
    have h₅ : ground m τ y + ground m τ (y + (Pi.single i 1 : Site d n)) =
        ∑ A ∈ large m τ, Contours.ind A ((y, i) : Bond d n) := bd_ground hd hn τ (y, i)
    have h₆ : ground m σ (y + (Pi.single i 1 : Site d n)) +
        ground m τ (y + (Pi.single i 1 : Site d n)) = ground m σ y + ground m τ y := by
      linear_combination h₄ + h₅ + ((∑ A ∈ large m τ, Contours.ind A ((y, i) : Bond d n)) -
        ground m σ y - ground m τ y) * Contours.two_eq_zero
    exact h₆
  funext x
  refine spin_injective _ _ ?_
  have h₄ := congrArg spin (congrFun h₂ x)
  rw [spin_strip, spin_strip] at h₄
  linear_combination h₄ + h₃ x + (ground m τ 0 - ground m σ x) * Contours.two_eq_zero

end Strip

/-! ## 2. The sum over the configurations with a large component -/

section Sum

open scoped Classical in
/-- The connected sets of at least `m` bonds. -/
def long (d n m : ℕ) [NeZero n] : Finset (Finset (Bond d n)) :=
  Finset.univ.filter fun A ↦ Linked near A ∧ m ≤ A.card

open scoped Classical in
theorem mem_long {m : ℕ} {A : Finset (Bond d n)} :
    A ∈ long d n m ↔ Linked near A ∧ m ≤ A.card := by
  unfold long
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ A, h⟩⟩

theorem large_subset_long (m : ℕ) (σ : Config d n) : large m σ ⊆ long d n m := by
  intro A hA
  have h := mem_large.1 hA
  exact mem_long.2 ⟨(mem_parts.1 h.1).2.2.1, h.2⟩

/-- The sum of the products of the weights over the nonempty families of long sets. -/
theorem sum_families_le (b : ℝ) (m : ℕ) :
    ∑ X ∈ (long d n m).powerset.erase ∅, ∏ A ∈ X, bondWeight b A ≤
      Real.exp (∑ A ∈ long d n m, bondWeight b A) - 1 := by
  have h₁ : (∑ X ∈ (long d n m).powerset.erase ∅, ∏ A ∈ X, bondWeight b A) +
      ∏ A ∈ (∅ : Finset (Finset (Bond d n))), bondWeight b A =
        ∑ X ∈ (long d n m).powerset, ∏ A ∈ X, bondWeight b A :=
    Finset.sum_erase_add _ (fun X ↦ ∏ A ∈ X, bondWeight b A) (Finset.empty_mem_powerset _)
  rw [Finset.prod_empty, ← Finset.prod_one_add] at h₁
  have h₂ : ∏ A ∈ long d n m, (1 + bondWeight b A) ≤
      Real.exp (∑ A ∈ long d n m, bondWeight b A) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun A _ ↦ add_nonneg zero_le_one (bondWeight_nonneg b A))
      fun A _ ↦ ?_
    rw [add_comm]
    exact Real.add_one_le_exp _
  linarith

/-- **Peierls' argument.**  The weights of configurations that are not short add up to a small part
of the sum of all weights. -/
theorem sum_not_short_le (hd : 2 ≤ d) {m : ℕ} (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ n) (b : ℝ)
    {S : Finset (Config d n)} (hS : ∀ σ ∈ S, ¬ Short m σ) : ∑ σ ∈ S, weight b σ ≤
      (Real.exp (∑ A ∈ long d n m, bondWeight b A) - 1) * ∑ σ : Config d n, weight b σ := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset (Finset (Bond d n)) × Config d n → ℝ,
      ∀ p, F p = (∏ A ∈ p.1, bondWeight b A) * weight b p.2 := ⟨_, fun _ ↦ rfl⟩
  have hF0 : ∀ p, 0 ≤ F p := by
    intro p
    rw [hF]
    exact mul_nonneg (Finset.prod_nonneg fun A _ ↦ bondWeight_nonneg b A) (Real.exp_pos _).le
  obtain ⟨φ, hφ⟩ : ∃ φ : Config d n → Finset (Finset (Bond d n)) × Config d n,
      ∀ σ, φ σ = (large m σ, strip m σ) := ⟨_, fun _ ↦ rfl⟩
  have hinj : Set.InjOn φ S := by
    intro σ _ τ _ h
    rw [hφ, hφ] at h
    exact eq_of_strip hd hn (congrArg Prod.fst h) (congrArg Prod.snd h)
  have h₁ : ∑ σ ∈ S, weight b σ = ∑ p ∈ S.image φ, F p := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hF, hφ]
    exact weight_eq hd hn b σ
  have h₂ : S.image φ ⊆ (long d n m).powerset.erase ∅ ×ˢ (Finset.univ : Finset (Config d n)) := by
    intro p hp
    obtain ⟨σ, hσ, e⟩ := Finset.mem_image.1 hp
    rw [← e, hφ]
    refine Finset.mem_product.2 ⟨Finset.mem_erase.2 ⟨?_, ?_⟩, Finset.mem_univ _⟩
    · exact (large_nonempty hm (hS σ hσ)).ne_empty
    · exact Finset.mem_powerset.2 (large_subset_long m σ)
  have h₃ : ∑ p ∈ (long d n m).powerset.erase ∅ ×ˢ (Finset.univ : Finset (Config d n)), F p =
      (∑ X ∈ (long d n m).powerset.erase ∅, ∏ A ∈ X, bondWeight b A) *
        ∑ σ : Config d n, weight b σ := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun σ _ ↦ hF (X, σ)
  calc ∑ σ ∈ S, weight b σ = ∑ p ∈ S.image φ, F p := h₁
    _ ≤ ∑ p ∈ (long d n m).powerset.erase ∅ ×ˢ (Finset.univ : Finset (Config d n)), F p :=
      Finset.sum_le_sum_of_subset_of_nonneg h₂ fun p _ _ ↦ hF0 p
    _ = (∑ X ∈ (long d n m).powerset.erase ∅, ∏ A ∈ X, bondWeight b A) *
        ∑ σ : Config d n, weight b σ := h₃
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_families_le b m)
      (Finset.sum_nonneg fun σ _ ↦ (Real.exp_pos _).le)

end Sum

/-! ## 3. The bound for low temperatures -/

section Bound

/-- The weights of the connected sets with at least `m` bonds have a small sum. -/
theorem sum_long_le {m : ℕ} (hm : 1 ≤ m) {b : ℝ} (hb : 8 * (d : ℝ) + 1 ≤ b) :
    ∑ A ∈ long d n m, bondWeight b A ≤ (d : ℝ) * (n : ℝ) ^ d * Real.exp (-(m : ℝ)) := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.exp (-((8 * d : ℕ) : ℝ)) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact (Real.exp_pos _).le
  have hxy : x * (1 + 1) ^ (8 * d) ≤ 1 := by
    have h₁ : (1 + 1 : ℝ) ^ (8 * d) ≤ Real.exp ((8 * d : ℕ) : ℝ) := by
      have h₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 + 1)
        (Real.add_one_le_exp (1 : ℝ)) (8 * d)
      rwa [← Real.exp_natCast_mul, mul_one] at h₂
    refine (mul_le_mul_of_nonneg_left h₁ hx0).trans (le_of_eq ?_)
    rw [hx, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.exp (-(m : ℝ)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact (Real.exp_pos _).le
  have h₁ : ∀ A ∈ long d n m, bondWeight b A ≤ c * x ^ A.card := by
    intro A hA
    have h₂ : (m : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.2 (mem_long.1 hA).2
    have h₃ := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) A.card)
    unfold bondWeight
    rw [hc, hx, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [h₂, h₃]
  have h₂ : ∀ e : Bond d n, ∑ A ∈ (long d n m).filter (fun A ↦ e ∈ A), x ^ A.card ≤ 1 := by
    intro e
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun A hA ↦ ?_) fun A _ _ ↦
      pow_nonneg hx0 _).trans (sum_linked_le hx0 zero_le_one hxy card_near_le Finset.univ e)
    have hA' := Finset.mem_filter.1 hA
    exact (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_powerset.2 (Finset.subset_univ A), hA'.2,
      (mem_long.1 hA'.1).1⟩
  calc ∑ A ∈ long d n m, bondWeight b A
      ≤ ∑ A ∈ long d n m, ∑ e : Bond d n, if e ∈ A then c * x ^ A.card else 0 := by
        refine Finset.sum_le_sum fun A hA ↦ (h₁ A hA).trans ?_
        obtain ⟨a, ha⟩ := Finset.card_pos.1
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (hm.trans (mem_long.1 hA).2))
        have h₃ : ∀ e : Bond d n, 0 ≤ if e ∈ A then c * x ^ A.card else 0 := by
          intro e
          by_cases he : e ∈ A
          · rw [ite_eq_left he]
            exact mul_nonneg hc0 (pow_nonneg hx0 _)
          · rw [ite_eq_right he]
        have h₄ : (if a ∈ A then c * x ^ A.card else 0) ≤
            ∑ e : Bond d n, if e ∈ A then c * x ^ A.card else 0 :=
          Finset.single_le_sum (f := fun e : Bond d n ↦ if e ∈ A then c * x ^ A.card else 0)
            (fun e _ ↦ h₃ e) (Finset.mem_univ a)
        rwa [ite_eq_left ha] at h₄
    _ = ∑ e : Bond d n, ∑ A ∈ (long d n m).filter (fun A ↦ e ∈ A), c * x ^ A.card := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ ↦ (Finset.sum_filter _ _).symm
    _ ≤ ∑ _e : Bond d n, c := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (h₂ e) hc0).trans (mul_one c).le
    _ = (d : ℝ) * (n : ℝ) ^ d * Real.exp (-(m : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, hc]
        ring

/-- **Large components are rare.**  At low temperature the probability of a configuration that is
not short is at most `2 * d * n ^ d * exp (-m)`. -/
theorem chance_not_short_le (hd : 2 ≤ d) {m : ℕ} (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ n) {b : ℝ}
    (hb : 8 * (d : ℝ) + 1 ≤ b) {S : Finset (Config d n)} (hS : ∀ σ ∈ S, ¬ Short m σ) :
    chance b S ≤ 2 * ((d : ℝ) * (n : ℝ) ^ d * Real.exp (-(m : ℝ))) := by
  have hw : ∀ σ : Config d n, 0 < weight b σ := fun σ ↦ Real.exp_pos _
  have hZ : 0 < ∑ σ : Config d n, weight b σ :=
    Finset.sum_pos (fun σ _ ↦ hw σ) Finset.univ_nonempty
  have hsum := sum_long_le (d := d) (n := n) hm hb
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (d : ℝ) * (n : ℝ) ^ d * Real.exp (-(m : ℝ)) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by
    rw [hu]
    positivity
  rw [← hu] at hsum ⊢
  by_cases h1 : u ≤ 1
  · have h₁ : chance b S = (∑ σ ∈ S, weight b σ) / ∑ σ : Config d n, weight b σ := by
      rw [Finset.sum_div]
      rfl
    rw [h₁, div_le_iff₀ hZ]
    refine (sum_not_short_le hd hm hn b hS).trans (mul_le_mul_of_nonneg_right ?_ hZ.le)
    have h₂ := Real.exp_le_exp.2 hsum
    have h₃ : |u| ≤ 1 := by rwa [abs_of_nonneg hu0]
    have h₄ := (le_abs_self _).trans (Real.abs_exp_sub_one_le h₃)
    rw [abs_of_nonneg hu0] at h₄
    linarith
  · have hp := isProbability_normalized hw
    have h₁ : chance b S ≤ ∑ σ : Config d n, normalized (weight b) σ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun σ _ _ ↦ hp.nonneg σ
    rw [hp.sum_eq_one] at h₁
    linarith [not_le.1 h1]

end Bound

end

end ColdIsing.Torus
