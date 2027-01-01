/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.LineStatement
public import Mathlib.Analysis.SpecialFunctions.Choose

/-!
# Counting closed paths

A closed path on the ring `ZMod N` is given by its height at the site `0` and by the set `ups h` of its
steps up, which has `N / 2` elements.

* `card_paths`: the number of closed paths with a given height at `0` and given steps on a set `W` is
  the binomial coefficient `(N - #W).choose (N / 2 - #P)`, where `P` is the set of the steps up in `W`.
* `tendsto_ratio`: divided by the number of all closed paths with this height at `0` it tends to
  `(1 / 2) ^ #W` as the ring grows.
-/

@[expose] public section

set_option autoImplicit false

open Filter Finset Topology
open scoped Nat Asymptotics

namespace FiniteRangeExclusion.Growth.Window

variable {N : ℕ} [NeZero N]

/-! ### Paths and their steps up -/

/-- The steps up of a closed path. -/
def ups (h : RingHeight N) : Finset (ZMod N) :=
  univ.filter fun i ↦ Loops.Up h.1 i

/-- The step `i` of a path with the steps up `A`. -/
def stepOf (A : Finset (ZMod N)) (i : ZMod N) : ℤ :=
  if i ∈ A then 1 else -1

theorem sum_stepOf (A : Finset (ZMod N)) : ∑ i, stepOf A i = 2 * (#A : ℤ) - N := by
  have h1 : ∀ i, stepOf A i = 2 * (if i ∈ A then 1 else 0) - 1 := by
    intro i
    unfold stepOf
    split_ifs <;> norm_num
  have h2 : ∑ i : ZMod N, (if i ∈ A then (1 : ℤ) else 0) = #A := by simp
  have h3 : ∑ _i : ZMod N, (1 : ℤ) = N := by
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  rw [sum_congr rfl fun i _ ↦ h1 i, sum_sub_distrib, ← mul_sum, h2, h3]

theorem sum_range_stepOf (A : Finset (ZMod N)) :
    ∑ k ∈ range N, stepOf A (k : ZMod N) = 2 * (#A : ℤ) - N := by
  rw [← sum_stepOf]
  refine sum_nbij (fun k : ℕ ↦ (k : ZMod N)) (fun _ _ ↦ mem_univ _) ?_ ?_ fun _ _ ↦ rfl
  · intro a ha b hb e
    have e' : (a : ZMod N).val = (b : ZMod N).val := congrArg ZMod.val e
    rwa [ZMod.val_cast_of_lt (mem_range.1 (mem_coe.1 ha)),
      ZMod.val_cast_of_lt (mem_range.1 (mem_coe.1 hb))] at e'
  · intro i _
    exact ⟨i.val, mem_coe.2 (mem_range.2 (ZMod.val_lt i)), ZMod.natCast_zmod_val i⟩

/-- The path with the steps up `A` that starts at the height `0`. -/
def ofUps (A : Finset (ZMod N)) (j : ZMod N) : ℤ :=
  ∑ k ∈ range j.val, stepOf A (k : ZMod N)

omit [NeZero N] in
theorem ofUps_zero (A : Finset (ZMod N)) : ofUps A 0 = 0 := by
  unfold ofUps
  rw [ZMod.val_zero, range_zero, sum_empty]

theorem ofUps_succ {A : Finset (ZMod N)} (hA : 2 * #A = N) (i : ZMod N) :
    ofUps A (i + 1) = ofUps A i + stepOf A i := by
  have e1 : i + 1 = ((i.val + 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  have e2 : ofUps A i + stepOf A i = ∑ k ∈ range (i.val + 1), stepOf A (k : ZMod N) := by
    rw [sum_range_succ, ZMod.natCast_zmod_val]
    rfl
  rw [e2]
  rcases Nat.lt_or_ge (i.val + 1) N with hlt | hge
  · have e3 : (i + 1).val = i.val + 1 := by rw [e1, ZMod.val_cast_of_lt hlt]
    unfold ofUps
    rw [e3]
  · have h1 : i.val + 1 = N := le_antisymm (ZMod.val_lt i) hge
    have e3 : i + 1 = 0 := by rw [e1, h1, ZMod.natCast_self]
    rw [h1, sum_range_stepOf, e3, ofUps_zero]
    omega

/-- The closed path with the height `u` at `0` and the steps up `A`. -/
def ofSteps {u : ℤ} (hu : Even u) {A : Finset (ZMod N)} (hA : 2 * #A = N) : RingHeight N :=
  ⟨fun j ↦ u + ofUps A j, by
    constructor
    · change Even (u + ofUps A 0)
      rw [ofUps_zero, add_zero]
      exact hu
    · intro i
      change u + ofUps A (i + 1) = u + ofUps A i + 1 ∨ u + ofUps A (i + 1) = u + ofUps A i - 1
      have h1 := ofUps_succ hA i
      unfold stepOf at h1
      split_ifs at h1
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)⟩

theorem ups_ofSteps {u : ℤ} (hu : Even u) {A : Finset (ZMod N)} (hA : 2 * #A = N) :
    ups (ofSteps hu hA) = A := by
  ext i
  have h1 := ofUps_succ hA i
  unfold stepOf at h1
  have h2 : i ∈ ups (ofSteps hu hA) ↔ u + ofUps A (i + 1) = u + ofUps A i + 1 :=
    ⟨fun a ↦ (mem_filter.1 a).2, fun a ↦ mem_filter.2 ⟨mem_univ _, a⟩⟩
  rw [h2]
  split_ifs at h1 with a
  · exact ⟨fun _ ↦ a, fun _ ↦ by omega⟩
  · exact ⟨fun b ↦ absurd b (by omega), fun b ↦ absurd b a⟩

theorem path_succ (h : RingHeight N) (i : ZMod N) : h.1 (i + 1) = h.1 i + stepOf (ups h) i := by
  unfold stepOf
  rcases h.2.2 i with e | e
  · have h1 : i ∈ ups h := mem_filter.2 ⟨mem_univ _, e⟩
    rw [if_pos h1]
    exact e
  · have h1 : i ∉ ups h := fun a ↦ by
      have b : h.1 (i + 1) = h.1 i + 1 := (mem_filter.1 a).2
      omega
    rw [if_neg h1]
    omega

theorem path_natCast (h : RingHeight N) (n : ℕ) :
    h.1 (n : ZMod N) = h.1 0 + ∑ k ∈ range n, stepOf (ups h) (k : ZMod N) := by
  induction n with
  | zero => rw [Nat.cast_zero, range_zero, sum_empty, add_zero]
  | succ n ih => rw [Nat.cast_add, Nat.cast_one, path_succ, ih, sum_range_succ, add_assoc]

/-- Half of the steps go up. -/
theorem card_ups (h : RingHeight N) : 2 * #(ups h) = N := by
  have h1 := path_natCast h N
  rw [ZMod.natCast_self, sum_range_stepOf] at h1
  omega

theorem eq_of_ups {h g : RingHeight N} (h0 : h.1 0 = g.1 0) (e : ups h = ups g) : h = g :=
  Subtype.ext (funext fun j ↦ by
    have h1 := path_natCast h j.val
    have h2 := path_natCast g j.val
    rw [ZMod.natCast_zmod_val] at h1 h2
    rw [h1, h2, h0, e])

/-! ### The numbers -/

/-- **The number of closed paths with given steps on the set `W`.** -/
theorem card_paths {u : ℤ} (hu : Even u) {M : ℕ} (hM : N = 2 * M) {W P : Finset (ZMod N)}
    (hP : P ⊆ W) (hPM : #P ≤ M) :
    Nat.card {h : RingHeight N // h.1 0 = u ∧ ups h ∩ W = P} = (N - #W).choose (M - #P) := by
  have e1 : Nat.card {h : RingHeight N // h.1 0 = u ∧ ups h ∩ W = P} =
      Nat.card {A : Finset (ZMod N) // 2 * #A = N ∧ A ∩ W = P} := by
    refine Nat.card_eq_of_bijective (fun h ↦ ⟨ups h.1, card_ups h.1, h.2.2⟩) ⟨?_, ?_⟩
    · intro h g e
      exact Subtype.ext (eq_of_ups (h.2.1.trans g.2.1.symm) (congrArg Subtype.val e))
    · rintro ⟨A, hA, hW⟩
      refine ⟨⟨ofSteps hu hA, ?_, ?_⟩, Subtype.ext (ups_ofSteps hu hA)⟩
      · change u + ofUps A 0 = u
        rw [ofUps_zero, add_zero]
      · rw [ups_ofSteps]
        exact hW
  have e2 : #(univ \ W) = N - #W := by rw [card_univ_sdiff, ZMod.card]
  have key : ∀ B ∈ powersetCard (M - #P) (univ \ W), (B ∪ P) \ W = B ∧ (B ∪ P) ∩ W = P := by
    intro B hB
    have b : Disjoint B W := (subset_sdiff.1 (mem_powersetCard.1 hB).1).2
    constructor
    · rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint b, sdiff_eq_empty_iff_subset.2 hP, union_empty]
    · rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 b, empty_union, inter_eq_left.2 hP]
  rw [e1, Nat.subtype_card (univ.filter fun A : Finset (ZMod N) ↦ 2 * #A = N ∧ A ∩ W = P) fun A ↦
    ⟨fun a ↦ (mem_filter.1 a).2, fun a ↦ mem_filter.2 ⟨mem_univ _, a⟩⟩, ← e2, ← card_powersetCard]
  refine card_nbij' (fun A ↦ A \ W) (fun B ↦ B ∪ P) ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨-, a1, a2⟩ := mem_filter.1 (mem_coe.1 hA)
    have a3 := card_sdiff_add_card_inter A W
    rw [a2] at a3
    have a4 : #(A \ W) = M - #P := by omega
    exact mem_coe.2 (mem_powersetCard.2 ⟨sdiff_subset_sdiff (subset_univ _) subset_rfl, a4⟩)
  · intro B hB
    obtain ⟨c1, c2⟩ := key B (mem_coe.1 hB)
    have c3 := card_sdiff_add_card_inter (B ∪ P) W
    rw [c1, c2, (mem_powersetCard.1 (mem_coe.1 hB)).2] at c3
    have c4 : 2 * #(B ∪ P) = N := by omega
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, c4, c2⟩)
  · intro A hA
    obtain ⟨-, -, a2⟩ := mem_filter.1 (mem_coe.1 hA)
    change A \ W ∪ P = A
    rw [← a2, sdiff_union_inter]
  · intro B hB
    exact (key B (mem_coe.1 hB)).1

/-- The number of closed paths with a given even height at `0`. -/
theorem card_height {u : ℤ} (hu : Even u) {M : ℕ} (hM : N = 2 * M) :
    Nat.card {h : RingHeight N // h.1 0 = u} = N.choose M := by
  have h1 := card_paths hu hM (subset_rfl : (∅ : Finset (ZMod N)) ⊆ ∅) (Nat.zero_le M)
  rw [card_empty, Nat.sub_zero, Nat.sub_zero] at h1
  rw [← h1]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun h ↦ ⟨fun e ↦ ⟨e, inter_empty _⟩, And.left⟩)

theorem shapes_eq {M : ℕ} (hM : N = 2 * M) : shapes N = (N.choose M : ℝ) :=
  congrArg (Nat.cast (R := ℝ)) (card_height (⟨0, rfl⟩ : Even (0 : ℤ)) hM)

/-! ### Their ratio on large rings -/

theorem choose_mul_descFactorial {a p M : ℕ} (hp : p ≤ a) (hM : a ≤ M) :
    (2 * M - a).choose (M - p) * (2 * M).descFactorial a =
      (2 * M).choose M * (M.descFactorial p * M.descFactorial (a - p)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : M - p ≤ 2 * M - a)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : M ≤ 2 * M)
  have h3 := Nat.factorial_mul_descFactorial (by omega : a ≤ 2 * M)
  have h4 := Nat.factorial_mul_descFactorial (by omega : p ≤ M)
  have h5 := Nat.factorial_mul_descFactorial (by omega : a - p ≤ M)
  have e1 : 2 * M - a - (M - p) = M - (a - p) := by omega
  have e2 : 2 * M - M = M := by omega
  rw [e1] at h1
  rw [e2] at h2
  refine Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.factorial_pos (M - p)) (Nat.factorial_pos (M - (a - p)))) ?_
  calc (2 * M - a).choose (M - p) * (2 * M).descFactorial a * ((M - p)! * (M - (a - p))!)
      = (2 * M - a).choose (M - p) * (M - p)! * (M - (a - p))! * (2 * M).descFactorial a := by ring
    _ = (2 * M).choose M * M ! * M ! := by rw [h1, h3, h2]
    _ = (2 * M).choose M * ((M - p)! * M.descFactorial p) *
          ((M - (a - p))! * M.descFactorial (a - p)) := by rw [h4, h5]
    _ = (2 * M).choose M * (M.descFactorial p * M.descFactorial (a - p)) *
          ((M - p)! * (M - (a - p))!) := by ring

/-- **Given steps on `a` places have the share `(1 / 2) ^ a` on large rings.** -/
theorem tendsto_ratio {a p : ℕ} (hp : p ≤ a) :
    Tendsto (fun M : ℕ ↦ (((2 * M).choose M : ℕ) : ℝ)⁻¹ * (((2 * M - a).choose (M - p) : ℕ) : ℝ)) atTop
      (𝓝 ((1 / 2) ^ a)) := by
  have t2 : Tendsto (fun M : ℕ ↦ 2 * M) atTop atTop :=
    tendsto_atTop_mono (fun M ↦ (by omega : M ≤ 2 * M)) tendsto_id
  have e1 := ((isEquivalent_descFactorial p).mul (isEquivalent_descFactorial (a - p))).div
    ((isEquivalent_descFactorial a).comp_tendsto t2)
  have h1 : Tendsto (((fun M : ℕ ↦ ((M : ℝ) ^ p)) * fun M : ℕ ↦ ((M : ℝ) ^ (a - p))) /
      ((fun M : ℕ ↦ ((M : ℝ) ^ a)) ∘ fun M : ℕ ↦ 2 * M)) atTop (𝓝 ((1 / 2) ^ a)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    change (1 / 2 : ℝ) ^ a = (M : ℝ) ^ p * (M : ℝ) ^ (a - p) / ((2 * M : ℕ) : ℝ) ^ a
    rw [← pow_add, Nat.add_sub_cancel' hp, ← div_pow, Nat.cast_mul, Nat.cast_two]
    congr 1
    field_simp
  refine (e1.tendsto_nhds_iff.2 h1).congr' ?_
  filter_upwards [eventually_ge_atTop a] with M hM
  have h2 : (((2 * M - a).choose (M - p) : ℕ) : ℝ) * (((2 * M).descFactorial a : ℕ) : ℝ) =
      (((2 * M).choose M : ℕ) : ℝ) *
        (((M.descFactorial p : ℕ) : ℝ) * ((M.descFactorial (a - p) : ℕ) : ℝ)) := by
    exact_mod_cast choose_mul_descFactorial hp hM
  have h3 : (((2 * M).descFactorial a : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 (by omega)).ne'
  have h4 : (((2 * M).choose M : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  change ((M.descFactorial p : ℕ) : ℝ) * ((M.descFactorial (a - p) : ℕ) : ℝ) /
      (((2 * M).descFactorial a : ℕ) : ℝ) =
    (((2 * M).choose M : ℕ) : ℝ)⁻¹ * (((2 * M - a).choose (M - p) : ℕ) : ℝ)
  rw [div_eq_iff h3, mul_assoc, h2, inv_mul_cancel_left₀ h4]

end FiniteRangeExclusion.Growth.Window
