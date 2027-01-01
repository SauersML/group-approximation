/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Ising.Walls.Count
public import ColdIsingBox.Ising.Walls.Interfaces

/-!
# Counting families of walls with anchors in a given set

A family of standard walls, each with its own anchor in a finite set `U` of cells, and of total size
at most `M`, can be chosen in at most `exp (c (M + |U|))` ways.  Also, a field is fixed by one
column and by its vertical plaquettes.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Finset

/-- **A field is fixed by one column and its vertical plaquettes.** -/
theorem eq_of_ver {a a' : Cell 2 → Col} (ha : ∀ x z, a x z = 0 ∨ a x z = 1)
    (ha' : ∀ x z, a' x z = 0 ∨ a' x z = 1)
    (h : ∀ x i z, a x z ≠ a (x + dir i) z ↔ a' x z ≠ a' (x + dir i) z) {x₀ : Cell 2}
    (e : a x₀ = a' x₀) : a = a' := by
  have P : Facts 2 := facts_of_two_le le_rfl
  funext x z
  have step : ∀ y i, (a y z = a' y z) = (a (y + dir i) z = a' (y + dir i) z) := by
    intro y i
    have := h y i z
    rcases ha y z with p | p <;> rcases ha' y z with q | q <;>
      rcases ha (y + dir i) z with u | u <;> rcases ha' (y + dir i) z with v | v <;>
      rw [p, q, u, v] at this ⊢ <;> simp at this ⊢
  have := P.const (f := fun y ↦ (a y z = a' y z)) step x₀ x
  exact this.mp (congrFun e z)

/-- The sum of `exp (-m)` is at most `2`. -/
theorem sum_exp_neg_le (s : Finset ℕ) : ∑ m ∈ s, Real.exp (-(m : ℝ)) ≤ 2 := by
  have q : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by have := Real.add_one_le_exp (1 : ℝ); linarith)
  have each : ∀ m : ℕ, Real.exp (-(m : ℝ)) ≤ (1 / 2 : ℝ) ^ m := by
    intro m
    have e : Real.exp (-(m : ℝ)) = Real.exp (-1) ^ m := by
      rw [← Real.exp_nat_mul, mul_neg, mul_one]
    rw [e]
    exact pow_le_pow_left₀ (Real.exp_pos _).le q m
  exact (sum_le_sum fun m _ ↦ each m).trans
    (summable_geometric_two.sum_le_tsum s (fun _ _ ↦ by positivity) |>.trans
      tsum_geometric_two.le)

/-- **The number of families of anchored standard walls.** -/
theorem exists_count_families : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (𝔉 : Finset (Finset (Cell 2 → Col))) (U : Finset (Cell 2)) (M : ℕ),
      (∀ F ∈ 𝔉, (∀ b ∈ F, IsStandard b ∧ IsInterface b) ∧ ∑ b ∈ F, Walls.size b ≤ M ∧
        ∃ anc : (Cell 2 → Col) → Cell 2, Set.InjOn anc F ∧
          ∀ b ∈ F, anc b ∈ U ∧ anc b ∈ near (bad b)) →
      (𝔉.card : ℝ) ≤ Real.exp (c * (M + U.card)) := by
  obtain ⟨c₀, c0, count⟩ := Walls.exists_count (k := 2) le_rfl
  refine ⟨c₀ + 2, by linarith, fun 𝔉 U M h ↦ ?_⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = c₀ + 1 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Finset (Cell 2 → Col), W = 𝔉.biUnion id := ⟨_, rfl⟩
  have good : ∀ b ∈ W, IsStandard b ∧ IsInterface b := by
    intro b hb
    rw [hW, mem_biUnion] at hb
    obtain ⟨F, hF, m⟩ := hb
    exact (h F hF).1 b m
  obtain ⟨wt, hwt⟩ : ∃ wt : Cell 2 → Option W → ℝ, ∀ y o, wt y o =
      o.elim 1 fun b ↦ if y ∈ near (bad b.1) then Real.exp (-(l * Walls.size b.1)) else 0 :=
    ⟨_, fun _ _ ↦ rfl⟩
  have wt0 : ∀ y o, 0 ≤ wt y o := by
    intro y o
    rw [hwt]
    cases o with
    | none => exact zero_le_one
    | some b =>
      change 0 ≤ ite _ _ _
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
  -- the sum at one anchor
  have one : ∀ y, ∑ o, wt y o ≤ 3 := by
    intro y
    rw [Fintype.sum_option, hwt]
    change (1 : ℝ) + ∑ b : W, wt y (some b) ≤ 3
    have e : ∑ b : W, wt y (some b) =
        ∑ b ∈ W with y ∈ near (bad b), Real.exp (-(l * Walls.size b)) := by
      simp only [hwt, Option.elim]
      rw [sum_coe_sort W (fun b ↦ if y ∈ near (bad b) then Real.exp (-(l * Walls.size b)) else 0),
        sum_filter]
    have bound : ∑ b ∈ W with y ∈ near (bad b), Real.exp (-(l * Walls.size b)) ≤ 2 := by
      rw [← sum_fiberwise_of_maps_to (g := Walls.size)
        (t := (W.filter fun b ↦ y ∈ near (bad b)).image Walls.size)
        (fun b hb ↦ mem_image_of_mem _ hb)]
      refine (sum_le_sum fun m _ ↦ ?_).trans (sum_exp_neg_le _)
      have inner : ∀ b ∈ (W.filter fun b ↦ y ∈ near (bad b)).filter (fun b ↦ Walls.size b = m),
          Real.exp (-(l * Walls.size b)) = Real.exp (-(l * m)) := by
        intro b hb
        rw [(mem_filter.1 hb).2]
      rw [sum_congr rfl inner, sum_const, nsmul_eq_mul]
      have few := count ((W.filter fun b ↦ y ∈ near (bad b)).filter fun b ↦ Walls.size b = m) y m
        (fun b hb ↦ by
          rw [mem_filter, mem_filter] at hb
          exact ⟨good b hb.1.1, hb.2, hb.1.2⟩)
      refine (mul_le_mul_of_nonneg_right few (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, hl]
      congr 1
      ring
    linarith
  -- each family is coded by a function on `U`
  have code : ∀ F ∈ 𝔉, ∃ f : U → Option W,
      (∀ b, b ∈ F ↔ ∃ y, ∃ w : W, f y = some w ∧ w.1 = b) ∧
        Real.exp (-(l * M)) ≤ ∏ y : U, wt y.1 (f y) := by
    intro F hF
    obtain ⟨-, size, anc, inj, mem⟩ := h F hF
    have inW : ∀ b ∈ F, b ∈ W := fun b hb ↦ by
      rw [hW, mem_biUnion]
      exact ⟨F, hF, hb⟩
    have pick : ∀ y : U, ∃ o : Option W, (∀ w, o = some w → w.1 ∈ F ∧ anc w.1 = y.1) ∧
        ((∃ b ∈ F, anc b = y.1) → o.isSome) := by
      intro y
      by_cases e : ∃ b ∈ F, anc b = y.1
      · obtain ⟨b, hb, eb⟩ := e
        refine ⟨some ⟨b, inW b hb⟩, fun w hw ↦ ?_, fun _ ↦ rfl⟩
        cases hw
        exact ⟨hb, eb⟩
      · exact ⟨none, fun w hw ↦ (Option.some_ne_none w hw.symm).elim, fun q ↦ (e q).elim⟩
    choose f f1 f2 using pick
    have image : ∀ b, b ∈ F ↔ ∃ y, ∃ w : W, f y = some w ∧ w.1 = b := by
      intro b
      constructor
      · intro hb
        have y : anc b ∈ U := (mem b hb).1
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (f2 ⟨_, y⟩ ⟨b, hb, rfl⟩)
        obtain ⟨m, e⟩ := f1 _ w hw
        exact ⟨_, w, hw, inj m hb e⟩
      · rintro ⟨y, w, hw, rfl⟩
        exact (f1 y w hw).1
    refine ⟨f, image, ?_⟩
    obtain ⟨g, hg⟩ : ∃ g : U → ℕ, ∀ y, g y = (f y).elim 0 fun w ↦ Walls.size w.1 :=
      ⟨_, fun _ ↦ rfl⟩
    have val : ∀ y : U, wt y.1 (f y) = Real.exp (-(l * g y)) := by
      intro y
      rw [hwt, hg]
      cases e : f y with
      | none => simp
      | some w =>
        obtain ⟨m, a⟩ := f1 y w e
        change ite _ _ _ = Real.exp (-(l * Walls.size w.1))
        rw [if_pos (a ▸ (mem _ m).2)]
    have total : ∑ y : U, g y ≤ M := by
      refine le_trans ?_ size
      have split : ∑ y : U, g y = ∑ y ∈ univ.filter (fun y : U ↦ (f y).isSome), g y := by
        rw [sum_filter_of_ne]
        intro y _ ne
        cases e : f y with
        | none => exact (ne (by rw [hg, e]; rfl)).elim
        | some w => rfl
      have sur : ∀ y ∈ univ.filter (fun y : U ↦ (f y).isSome),
          ∃ b ∈ F, anc b = y.1 ∧ g y = Walls.size b := by
        intro y hy
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hy).2
        obtain ⟨m, a⟩ := f1 y w hw
        exact ⟨w.1, m, a, by rw [hg, hw]; rfl⟩
      choose! β β1 β2 β3 using sur
      have injβ : Set.InjOn β (univ.filter (fun y : U ↦ (f y).isSome) : Set U) := by
        intro y hy z hz e
        have a := β2 y (mem_coe.1 hy)
        rw [e, β2 z (mem_coe.1 hz)] at a
        exact (Subtype.ext a).symm
      rw [split, sum_congr rfl β3, ← sum_image injβ]
      refine sum_le_sum_of_subset fun b hb ↦ ?_
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
      exact β1 y hy
    rw [prod_congr rfl fun y _ ↦ val y, ← Real.exp_sum, Real.exp_le_exp, sum_neg_distrib,
      ← mul_sum, neg_le_neg_iff]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact_mod_cast total
  choose! f f1 f2 using code
  have inj : Set.InjOn f 𝔉 := by
    intro F hF G hG e
    ext b
    rw [f1 F hF, f1 G hG, e]
  have sum : (𝔉.card : ℝ) * Real.exp (-(l * M)) ≤ 3 ^ U.card := by
    have a : ∑ F ∈ 𝔉, Real.exp (-(l * M)) ≤ ∑ F ∈ 𝔉, ∏ y : U, wt y.1 (f F y) :=
      sum_le_sum fun F hF ↦ f2 F hF
    have b : ∑ F ∈ 𝔉, ∏ y : U, wt y.1 (f F y) ≤ ∑ g : U → Option W, ∏ y : U, wt y.1 (g y) := by
      rw [← sum_image (f := fun g : U → Option W ↦ ∏ y : U, wt y.1 (g y)) inj]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun g _ _ ↦ prod_nonneg fun y _ ↦ wt0 _ _
    have d : ∑ g : U → Option W, ∏ y : U, wt y.1 (g y) = ∏ y : U, ∑ o, wt y.1 o :=
      (Fintype.prod_sum fun (y : U) o ↦ wt y.1 o).symm
    have e : ∏ y : U, ∑ o, wt y.1 o ≤ 3 ^ U.card := by
      refine (prod_le_prod₀ (fun y _ ↦ sum_nonneg fun o _ ↦ wt0 _ _) fun y _ ↦ one y.1).trans_eq ?_
      rw [prod_const, card_univ, Fintype.card_coe]
    rw [sum_const, nsmul_eq_mul] at a
    exact a.trans (b.trans (d.trans_le e))
  have three : (3 : ℝ) ^ U.card ≤ Real.exp (2 * U.card) := by
    have : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    refine (pow_le_pow_left₀ (by norm_num) this _).trans_eq ?_
    rw [← Real.exp_nat_mul, mul_comm]
  have final : (𝔉.card : ℝ) ≤ Real.exp (l * M) * Real.exp (2 * U.card) := by
    have := sum.trans three
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at this
    rwa [mul_comm]
  refine final.trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, hl]
  have m : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have u : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
  nlinarith

end ColdIsing.Stepped
