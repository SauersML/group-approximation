/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Twist.Annulus

/-!
# A thin strip around a line

A group `F` acts properly discontinuously on a plane `P`. A line in `P` is given
by a chart `Ψ` of the whole plane and an element `w` of `F` with `Ψ (w • x) = Ψ x + (1, 0)`; the
line is `ℝ × 0`.

* `exists_thin_strip`: if the line is disjoint from its translates, except for those by powers of
  `w`, then so is a thin strip around it. The strip also fits into any open set `V` that contains
  the line and is invariant under `w`. So the ring below it can be kept away from a given closed
  set.
* `isCompact_closedRing`: the image of a closed strip in the quotient is compact.

Both proofs move points by powers of `w` to the compact piece `[0, 1] × [-c, c]`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LochNessFiniteQuotients

open Set Topology

/-- A continuous function that is positive on a compact set is bounded below there. -/
theorem eventually_le_of_pos {P : Type*} [TopologicalSpace P] {K : Set P} (hK : IsCompact K)
    {f : P → ℝ} (hf : Continuous f) (h : ∀ x ∈ K, 0 < f x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ε ≤ f x := by
  rcases K.eq_empty_or_nonempty with h0 | hne
  · refine Filter.Eventually.of_forall fun ε x hx => ?_
    rw [h0] at hx
    exact absurd hx (notMem_empty x)
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
    filter_upwards [Ioc_mem_nhdsGT (h x₀ hx₀)] with ε hε x hx
    exact hε.2.trans (isMinOn_iff.1 hmin x hx)

section Strip

variable {P F X : Type*} [TopologicalSpace P] [TopologicalSpace X] [Group F] [MulAction F P]
  {Ψ : P ≃ₜ ℝ × ℝ} {w : F}

/-- A power of `w` moves a point of the closed strip to its compact piece. -/
theorem exists_shift (hw : ∀ x, Ψ (w • x) = ((Ψ x).1 + 1, (Ψ x).2)) {c : ℝ} {x : P}
    (hx : |(Ψ x).2| ≤ c) : ∃ n : ℤ, w ^ n • x ∈ Ψ.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (-c) c) := by
  refine ⟨-⌊(Ψ x).1⌋, Ψ (w ^ (-⌊(Ψ x).1⌋) • x), ?_, Ψ.symm_apply_apply _⟩
  rw [chart_zpow Ψ hw]
  have h1 := Int.floor_le (Ψ x).1
  have h2 := Int.lt_floor_add_one (Ψ x).1
  have h3 : ((-⌊(Ψ x).1⌋ : ℤ) : ℝ) = -(⌊(Ψ x).1⌋ : ℝ) := Int.cast_neg _
  refine ⟨⟨?_, ?_⟩, abs_le.1 hx⟩
  · change (0 : ℝ) ≤ (Ψ x).1 + ((-⌊(Ψ x).1⌋ : ℤ) : ℝ)
    rw [h3]
    linarith
  · change (Ψ x).1 + ((-⌊(Ψ x).1⌋ : ℤ) : ℝ) ≤ 1
    rw [h3]
    linarith

/-- The compact piece of the closed strip. -/
theorem isCompact_piece (Ψ : P ≃ₜ ℝ × ℝ) (c : ℝ) :
    IsCompact (Ψ.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (-c) c)) :=
  (isCompact_Icc.prod isCompact_Icc).image Ψ.symm.continuous

/-- **A thin strip.** It meets its translates only by powers of `w`, and it lies in `V`. -/
theorem exists_thin_strip [ContinuousConstSMul F P] [ProperlyDiscontinuousSMul F P]
    (hw : ∀ x, Ψ (w • x) = ((Ψ x).1 + 1, (Ψ x).2))
    (hd : ∀ g : F, g ∉ Subgroup.zpowers w → ∀ x, (Ψ x).2 = 0 → (Ψ (g • x)).2 ≠ 0)
    {V : Set P} (hV : IsOpen V) (hwV : ∀ (n : ℤ) (x : P), w ^ n • x ∈ V → x ∈ V)
    (h0V : ∀ x, (Ψ x).2 = 0 → x ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ x, |(Ψ x).2| < ε → x ∈ V) ∧
      ∀ (g : F) (x : P), |(Ψ x).2| < ε → |(Ψ (g • x)).2| < ε → g ∈ Subgroup.zpowers w := by
  have hK := isCompact_piece Ψ 1
  have hh : Continuous fun x => |(Ψ x).2| :=
    continuous_abs.comp (continuous_snd.comp Ψ.continuous)
  -- finitely many translates come near the compact piece
  have hfin : {g : F | g ∉ Subgroup.zpowers w ∧
      ((g • ·) '' (Ψ.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1) 1)) ∩
        Ψ.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1) 1)).Nonempty}.Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := F) hK hK).subset fun _ hg => hg.2
  have e1 := (Filter.eventually_all_finite (l := 𝓝[>] (0 : ℝ)) (p := fun (g : F) (ε : ℝ) =>
    ∀ x ∈ Ψ.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1) 1), ε ≤ max |(Ψ x).2| |(Ψ (g • x)).2|) hfin).2
    fun g hg => eventually_le_of_pos hK (hh.max (hh.comp (continuous_const_smul g))) fun x _ => by
      by_cases h : (Ψ x).2 = 0
      · exact lt_max_of_lt_right (abs_pos.2 (hd g hg.1 x h))
      · exact lt_max_of_lt_left (abs_pos.2 h)
  have e2 := eventually_le_of_pos (hK.diff hV) hh fun x hx =>
    abs_pos.2 fun h => hx.2 (h0V x h)
  have e3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨ε, h1, h2, h3, h4⟩ := (e1.and (e2.and e3)).exists
  refine ⟨ε, h3, fun x hx => ?_, fun g x hx hgx => ?_⟩
  · by_contra hxV
    obtain ⟨n, hn⟩ := exists_shift hw (hx.le.trans h4)
    have h5 := h2 _ ⟨hn, fun h => hxV (hwV n x h)⟩
    rw [chart_zpow Ψ hw] at h5
    exact absurd h5 (not_le.2 hx)
  · by_contra hg
    obtain ⟨n, hn⟩ := exists_shift hw (hx.le.trans h4)
    obtain ⟨m, hm⟩ := exists_shift hw (hgx.le.trans h4)
    have h5 : (w ^ m * g * w ^ (-n)) • w ^ n • x = w ^ m • g • x := by
      simp only [mul_smul, zpow_neg, inv_smul_smul]
    have h6 : w ^ m * g * w ^ (-n) ∉ Subgroup.zpowers w := by
      intro h
      have h7 := mul_mem (mul_mem (zpow_mem (Subgroup.mem_zpowers w) (-m)) h)
        (zpow_mem (Subgroup.mem_zpowers w) n)
      have h8 : w ^ (-m) * (w ^ m * g * w ^ (-n)) * w ^ n = g := by group
      rw [h8] at h7
      exact hg h7
    have h7 := h1 _ ⟨h6, w ^ m • g • x, ⟨w ^ n • x, hn, h5⟩, hm⟩ _ hn
    rw [h5, chart_zpow Ψ hw, chart_zpow Ψ hw] at h7
    exact absurd h7 (not_le.2 (max_lt hx hgx))

/-- The image of a closed strip is compact. If `X` is Hausdorff, the image is closed too, so a twist
in this ring is the identity near every point outside it, and near the ends of `X`. -/
theorem isCompact_closedRing (hw : ∀ x, Ψ (w • x) = ((Ψ x).1 + 1, (Ψ x).2)) {a : P → X}
    (ha : Continuous a) (haw : ∀ (n : ℤ) (x : P), a (w ^ n • x) = a x) (c : ℝ) :
    IsCompact (a '' {x | |(Ψ x).2| ≤ c}) := by
  have h : a '' {x | |(Ψ x).2| ≤ c} = a '' (Ψ.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (-c) c)) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨n, hn⟩ := exists_shift hw hx
      exact ⟨_, hn, haw n x⟩
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨_, ?_, rfl⟩
      change |(Ψ (Ψ.symm u)).2| ≤ c
      rw [Ψ.apply_symm_apply]
      exact abs_le.2 hu.2
  rw [h]
  exact (isCompact_piece Ψ c).image ha

end Strip

end LochNessFiniteQuotients

end
