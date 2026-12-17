/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Twist.Annulus

/-!
# Lifts of a Dehn twist to the covering plane

Let `p : P → X` be a covering by a plane `P` with group `F`. A circle in `X` is given by a
line in `P`: a chart `Ψ` of the whole plane and an element `w` of `F` with
`Ψ (w • x) = Ψ x + (1, 0)`. The line is `ℝ × 0`, and `ht Ψ g x` is the height of `x` over the
translate of the line by `g`. The strip of height `ε` around the line meets its translates only by
powers of `w`.

`T : X → X` is a power of a twist about the circle: in the strip it is `(t, r) ↦ (t + θ r, r)`, with
`θ = 0` below and `θ = m` above, and outside it is the identity. Let `k` be a lift of `T`.

* `lift_strip`: if `k` has this form at one point of the strip, it has it in the whole strip. So it
  is the identity below and `w ^ m` above.
* `exists_smul_eq_of_not_separated`: if `a` and `b` lie outside the strips in which `T` moves
  points, and no translate of the line separates `a` from `b`, then `k` acts at `a` and at `b` by
  the same element of `F`.
* `lift_strip_translate`: in every translate of the strip `k` is a translation along the lines,
  followed by an element `u` of `F`.
* `lift_half_plane`: so `k`, if it is injective, carries the half-planes on both sides of this
  translate of the line into their images under `u`. For the next translate above the line `u` is
  `w ^ m`.

The twists about all other translates play no role for the half-planes. The proofs only use that
lifts are unique, and that a path can be pushed off the strips which do not separate its ends.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LochNessFiniteQuotients

open Set Topology

/-- A connected set can be pushed off sets `U i` that do not separate two of its points `a`, `b`, if
it meets only finitely many different sets `U i`. The push `ρ i` moves points only to the edge `E i`
of `U i`, and fixes `a` and `b`. -/
theorem exists_avoiding {P ι : Type*} [TopologicalSpace P] {U E : ι → Set P} {ρ : ι → P → P}
    (hρ : ∀ i, Continuous (ρ i)) (h1 : ∀ i x, ρ i x = x ∨ ρ i x ∈ E i) (h2 : ∀ i x, ρ i x ∉ U i)
    (hE : ∀ i j x, x ∈ E i → x ∉ U j) {a b : P} (fa : ∀ i, ρ i a = a) (fb : ∀ i, ρ i b = b)
    (s : Finset ι) : ∀ C : Set P, IsPreconnected C → a ∈ C → b ∈ C →
      (∀ j, (C ∩ U j).Nonempty → ∃ i ∈ s, U j = U i) →
      ∃ C' : Set P, IsPreconnected C' ∧ a ∈ C' ∧ b ∈ C' ∧ ∀ j, ∀ x ∈ C', x ∉ U j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro C hC ha hb hs
    refine ⟨C, hC, ha, hb, fun j x hx hxj => ?_⟩
    obtain ⟨i, hi, -⟩ := hs j ⟨x, hx, hxj⟩
    exact absurd hi (Finset.notMem_empty i)
  | insert i t _ ih =>
    intro C hC ha hb hs
    refine ih (ρ i '' C) (hC.image _ (hρ i).continuousOn) ⟨a, ha, fa i⟩ ⟨b, hb, fb i⟩ ?_
    rintro j ⟨_, ⟨x, hx, rfl⟩, hxj⟩
    have h3 : ρ i x = x := (h1 i x).resolve_right fun h => hE i j _ h hxj
    obtain ⟨i', hi', h4⟩ := hs j ⟨x, hx, h3 ▸ hxj⟩
    rcases Finset.mem_insert.1 hi' with h5 | h5
    · rw [h5] at h4
      exact absurd (h4 ▸ hxj) (h2 i x)
    · exact ⟨i', h5, h4⟩

section Lift

variable {P F X : Type*} [TopologicalSpace P] [TopologicalSpace X] [Group F] [MulAction F P]
  (Ψ : P ≃ₜ ℝ × ℝ)

/-- The height of `x` over the translate by `g` of the line. -/
def ht (g : F) (x : P) : ℝ := (Ψ (g⁻¹ • x)).2

/-- Move `x` along the vertical direction of the translate by `g`: its height `r` becomes `f r`. -/
def slideTo (f : ℝ → ℝ) (g : F) (x : P) : P :=
  g • Ψ.symm ((Ψ (g⁻¹ • x)).1, f (ht Ψ g x))

theorem ht_slideTo (f : ℝ → ℝ) (g : F) (x : P) : ht Ψ g (slideTo Ψ f g x) = f (ht Ψ g x) := by
  change (Ψ (g⁻¹ • g • Ψ.symm ((Ψ (g⁻¹ • x)).1, f (ht Ψ g x)))).2 = _
  rw [inv_smul_smul, Ψ.apply_symm_apply]

theorem slideTo_of_eq {f : ℝ → ℝ} {g : F} {x : P} (h : f (ht Ψ g x) = ht Ψ g x) :
    slideTo Ψ f g x = x := by
  change g • Ψ.symm ((Ψ (g⁻¹ • x)).1, f (ht Ψ g x)) = x
  rw [h]
  change g • Ψ.symm (Ψ (g⁻¹ • x)) = x
  rw [Ψ.symm_apply_apply, smul_inv_smul]

variable [ContinuousConstSMul F P]

theorem continuous_ht (g : F) : Continuous (ht Ψ g) :=
  continuous_snd.comp (Ψ.continuous.comp (continuous_const_smul g⁻¹))

theorem continuous_slideTo {f : ℝ → ℝ} (hf : Continuous f) (g : F) :
    Continuous (slideTo Ψ f g) :=
  (Ψ.symm.continuous.comp ((continuous_fst.comp (Ψ.continuous.comp
    (continuous_const_smul g⁻¹))).prodMk (hf.comp (continuous_ht Ψ g)))).const_smul g

variable {Ψ} {w : F}

omit [ContinuousConstSMul F P] in
/-- The height over the translate by `g` depends only on the coset of `g`. -/
theorem ht_mul_zpow (hw : ∀ x, Ψ (w • x) = ((Ψ x).1 + 1, (Ψ x).2)) (g : F) (n : ℤ) (x : P) :
    ht Ψ (g * w ^ n) x = ht Ψ g x := by
  change (Ψ ((g * w ^ n)⁻¹ • x)).2 = (Ψ (g⁻¹ • x)).2
  rw [mul_inv_rev, ← zpow_neg, mul_smul, chart_zpow Ψ hw]

/-- **Two points that are not separated are moved by the same element.** `k` is a lift of a map `T`
that is the identity outside the strips of height `c`. Both points lie outside these strips, and no
translate of the line separates `a` from `b`. -/
theorem exists_smul_eq_of_not_separated [ProperlyDiscontinuousSMul F P] {p : P → X}
    (hp : IsQuotientCoveringMap p F) (hw : ∀ x, Ψ (w • x) = ((Ψ x).1 + 1, (Ψ x).2)) {ε c : ℝ}
    (hd : ∀ (g : F) (x : P), |(Ψ x).2| < ε → |(Ψ (g • x)).2| < ε → g ∈ Subgroup.zpowers w)
    (hc : 0 < c) (hcε : c < ε) {T : X → X} {k : P → P} (hk : Continuous k)
    (hkT : ∀ x, p (k x) = T (p x)) (hT : ∀ x, (∀ g : F, c ≤ |ht Ψ g x|) → T (p x) = p x) {a b : P}
    (hab : ∀ g : F, (c ≤ ht Ψ g a ∧ c ≤ ht Ψ g b) ∨ (ht Ψ g a ≤ -c ∧ ht Ψ g b ≤ -c)) :
    ∃ g : F, k a = g • a ∧ k b = g • b := by
  classical
  -- the push to the side on which `a` and `b` lie
  let f : F → ℝ → ℝ := fun g r => if c ≤ ht Ψ g a then max c r else min (-c) r
  have hf : ∀ g, Continuous (f g) := by
    intro g
    by_cases h : c ≤ ht Ψ g a
    · have h1 : f g = fun r => max c r := funext fun r => ite_eq_left h
      rw [h1]
      exact continuous_const.max continuous_id
    · have h1 : f g = fun r => min (-c) r := funext fun r => ite_eq_right h
      rw [h1]
      exact continuous_const.min continuous_id
  have hf1 : ∀ g r, f g r = r ∨ |f g r| = c := by
    intro g r
    by_cases h : c ≤ ht Ψ g a
    · have h1 : f g r = max c r := ite_eq_left h
      rw [h1]
      rcases max_choice c r with h2 | h2
      · rw [h2, abs_of_pos hc]
        exact Or.inr rfl
      · exact Or.inl h2
    · have h1 : f g r = min (-c) r := ite_eq_right h
      rw [h1]
      rcases min_choice (-c) r with h2 | h2
      · rw [h2, abs_neg, abs_of_pos hc]
        exact Or.inr rfl
      · exact Or.inl h2
  have hf2 : ∀ g r, c ≤ |f g r| := by
    intro g r
    by_cases h : c ≤ ht Ψ g a
    · have h1 : f g r = max c r := ite_eq_left h
      rw [h1]
      exact (le_max_left c r).trans (le_abs_self _)
    · have h1 : f g r = min (-c) r := ite_eq_right h
      rw [h1, le_abs]
      exact Or.inr (le_neg_of_le_neg (min_le_left (-c) r))
  have hfa : ∀ g, f g (ht Ψ g a) = ht Ψ g a := by
    intro g
    by_cases h : c ≤ ht Ψ g a
    · exact (ite_eq_left h).trans (max_eq_right h)
    · exact (ite_eq_right h).trans (min_eq_right ((hab g).resolve_left fun h1 => h h1.1).1)
  have hfb : ∀ g, f g (ht Ψ g b) = ht Ψ g b := by
    intro g
    by_cases h : c ≤ ht Ψ g a
    · refine (ite_eq_left h).trans (max_eq_right ((hab g).resolve_right fun h1 => ?_).2)
      linarith [h1.1]
    · exact (ite_eq_right h).trans (min_eq_right ((hab g).resolve_left fun h1 => h h1.1).2)
  -- the segment from `a` to `b`
  let γ : ℝ → P := fun s => Ψ.symm ((1 - s) • Ψ a + s • Ψ b)
  have hγ : Continuous γ := Ψ.symm.continuous.comp
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have hγ0 : γ 0 = a := by
    change Ψ.symm ((1 - (0 : ℝ)) • Ψ a + (0 : ℝ) • Ψ b) = a
    rw [sub_zero, one_smul, zero_smul, add_zero, Ψ.symm_apply_apply]
  have hγ1 : γ 1 = b := by
    change Ψ.symm ((1 - (1 : ℝ)) • Ψ a + (1 : ℝ) • Ψ b) = b
    rw [sub_self, one_smul, zero_smul, zero_add, Ψ.symm_apply_apply]
  -- finitely many strips meet it
  have hK : IsCompact (Ψ.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (-c) c)) :=
    (isCompact_Icc.prod isCompact_Icc).image Ψ.symm.continuous
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := F) hK
    (isCompact_Icc.image hγ : IsCompact (γ '' Icc 0 1))
  obtain ⟨C, hC, haC, hbC, hCU⟩ := exists_avoiding (U := fun g : F => {x | |ht Ψ g x| < c})
    (E := fun g : F => {x | |ht Ψ g x| = c}) (ρ := fun g => slideTo Ψ (f g) g)
    (fun g => continuous_slideTo Ψ (hf g) g)
    (fun g x => by
      rcases hf1 g (ht Ψ g x) with h | h
      · exact Or.inl (slideTo_of_eq Ψ h)
      · refine Or.inr ?_
        change |ht Ψ g (slideTo Ψ (f g) g x)| = c
        rw [ht_slideTo, h])
    (fun g x h => by
      have h1 : |ht Ψ g (slideTo Ψ (f g) g x)| < c := h
      rw [ht_slideTo] at h1
      exact absurd h1 (not_lt.2 (hf2 g _)))
    (fun i j x hi hj => by
      have hi' : |ht Ψ i x| = c := hi
      have hj' : |ht Ψ j x| < c := hj
      have h1 : j⁻¹ • x = (j⁻¹ * i) • i⁻¹ • x := by rw [mul_smul, smul_inv_smul]
      have h2 : |(Ψ ((j⁻¹ * i) • i⁻¹ • x)).2| < ε := by
        rw [← h1]
        exact hj'.trans hcε
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hd (j⁻¹ * i) (i⁻¹ • x) (hi'.trans_lt hcε) h2)
      have h3 : i = j * w ^ n := by rw [hn, mul_inv_cancel_left]
      rw [h3, ht_mul_zpow hw] at hi'
      exact hj'.ne hi')
    (fun g => slideTo_of_eq Ψ (hfa g)) (fun g => slideTo_of_eq Ψ (hfb g)) hfin.toFinset
    (γ '' Icc 0 1) (isPreconnected_Icc.image _ hγ.continuousOn)
    ⟨0, left_mem_Icc.2 zero_le_one, hγ0⟩ ⟨1, right_mem_Icc.2 zero_le_one, hγ1⟩
    (by
      rintro g ⟨x, hx, hxg⟩
      have hxg' : |(Ψ (g⁻¹ • x)).2| < c := hxg
      -- shift `x` to the compact piece of the strip
      let n : ℤ := ⌊(Ψ (g⁻¹ • x)).1⌋
      let y : P := w ^ (-n) • g⁻¹ • x
      have hy : Ψ y = ((Ψ (g⁻¹ • x)).1 + ((-n : ℤ) : ℝ), (Ψ (g⁻¹ • x)).2) := chart_zpow Ψ hw _ _
      refine ⟨g * w ^ n, ?_, ?_⟩
      · rw [Set.Finite.mem_toFinset]
        refine ⟨x, ⟨y, ⟨Ψ y, ⟨?_, ?_⟩, Ψ.symm_apply_apply y⟩, ?_⟩, hx⟩
        · rw [hy]
          change (0 : ℝ) ≤ (Ψ (g⁻¹ • x)).1 + ((-n : ℤ) : ℝ) ∧
            (Ψ (g⁻¹ • x)).1 + ((-n : ℤ) : ℝ) ≤ 1
          have h1 := Int.floor_le (Ψ (g⁻¹ • x)).1
          have h2 := Int.lt_floor_add_one (Ψ (g⁻¹ • x)).1
          rw [Int.cast_neg]
          constructor <;> linarith
        · rw [hy]
          exact ⟨(abs_lt.1 hxg').1.le, (abs_lt.1 hxg').2.le⟩
        · change (g * w ^ n) • w ^ (-n) • g⁻¹ • x = x
          rw [mul_smul, ← mul_smul (w ^ n), ← zpow_add, add_neg_cancel, zpow_zero, one_smul,
            smul_inv_smul]
      · ext z
        change |ht Ψ g z| < c ↔ |ht Ψ (g * w ^ n) z| < c
        rw [ht_mul_zpow hw])
  -- on `C` the map `k` is one element of the group
  have hCT : ∀ x ∈ C, p (k x) = p x := fun x hx =>
    (hkT x).trans (hT x fun g => not_lt.1 (hCU g x hx))
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 (hCT a haC)
  have hg' : g • a = k a := hg
  have h1 := hp.isCoveringMap.eqOn_of_comp_eqOn hC hk.continuousOn
    (continuous_const_smul g).continuousOn (fun x hx => (hCT x hx).trans (hp.map_smul g).symm) haC
    hg'.symm
  exact ⟨g, hg'.symm, h1 hbC⟩

omit [ContinuousConstSMul F P] in
/-- **The form of a lift in the strip.** -/
theorem lift_strip {p : P → X} (hp : IsQuotientCoveringMap p F) {ε : ℝ} {T : X → X} {θ : ℝ → ℝ}
    (hθ : Continuous θ) (hT : ∀ x, |(Ψ x).2| < ε →
      T (p x) = p (Ψ.symm ((Ψ x).1 + θ (Ψ x).2, (Ψ x).2))) {k : P → P} (hk : Continuous k)
    (hkT : ∀ x, p (k x) = T (p x)) {x₀ : P} (hx₀ : |(Ψ x₀).2| < ε)
    (h0 : k x₀ = Ψ.symm ((Ψ x₀).1 + θ (Ψ x₀).2, (Ψ x₀).2)) {x : P} (hx : |(Ψ x).2| < ε) :
    k x = Ψ.symm ((Ψ x).1 + θ (Ψ x).2, (Ψ x).2) := by
  have hS : IsPreconnected {x | |(Ψ x).2| < ε} := by
    have h1 : {x | |(Ψ x).2| < ε} = Ψ.symm '' (univ ×ˢ Ioo (-ε) ε) := by
      ext y
      constructor
      · intro hy
        exact ⟨Ψ y, ⟨mem_univ _, abs_lt.1 hy⟩, Ψ.symm_apply_apply y⟩
      · rintro ⟨u, ⟨-, hu⟩, rfl⟩
        change |(Ψ (Ψ.symm u)).2| < ε
        rw [Ψ.apply_symm_apply]
        exact abs_lt.2 hu
    rw [h1]
    exact (isPreconnected_univ.prod isPreconnected_Ioo).image _ Ψ.symm.continuous.continuousOn
  have h2 : Continuous fun x => Ψ.symm ((Ψ x).1 + θ (Ψ x).2, (Ψ x).2) := by
    have h3 : Continuous fun x => (Ψ x).2 := continuous_snd.comp Ψ.continuous
    exact Ψ.symm.continuous.comp
      (((continuous_fst.comp Ψ.continuous).add (hθ.comp h3)).prodMk h3)
  exact hp.isCoveringMap.eqOn_of_comp_eqOn hS hk.continuousOn h2.continuousOn
    (fun y hy => (hkT y).trans (hT y hy)) hx₀ h0 hx

omit [ContinuousConstSMul F P] in
/-- Where the angle is an integer `m`, the lift is the power `w ^ m`. -/
theorem symm_add_int (hw : ∀ x, Ψ (w • x) = ((Ψ x).1 + 1, (Ψ x).2)) (x : P) (m : ℤ) :
    Ψ.symm ((Ψ x).1 + m, (Ψ x).2) = w ^ m • x := by
  rw [← chart_zpow Ψ hw, Ψ.symm_apply_apply]

/-- **The lift in a translate of the strip.** Let `y` be a point of the translate by `g`, at a
height where `θ` is an integer `j`, and let `k` act at `y` as the element `u` of the group. Then in
this translate `u⁻¹ k` is a translation along the lines, by `θ r - j` at height `r`. -/
theorem lift_strip_translate {p : P → X} (hp : IsQuotientCoveringMap p F) {ε : ℝ} {T : X → X}
    {θ : ℝ → ℝ} (hθ : Continuous θ) (hw : ∀ x, Ψ (w • x) = ((Ψ x).1 + 1, (Ψ x).2))
    (hT : ∀ x, |(Ψ x).2| < ε → T (p x) = p (Ψ.symm ((Ψ x).1 + θ (Ψ x).2, (Ψ x).2)))
    {k : P → P} (hk : Continuous k) (hkT : ∀ x, p (k x) = T (p x)) {g u : F} {y : P}
    (hy : |ht Ψ g y| < ε) (hu : k y = u • y) {j : ℤ} (hj : θ (ht Ψ g y) = j) {x : P}
    (hx : |ht Ψ g x| < ε) :
    Ψ (g⁻¹ • u⁻¹ • k x) = ((Ψ (g⁻¹ • x)).1 + θ (ht Ψ g x) - j, ht Ψ g x) := by
  -- bring the translate back to the strip itself
  let k' : P → P := fun z => (w ^ j * g⁻¹ * u⁻¹) • k (g • z)
  have hk' : Continuous k' := (hk.comp (continuous_const_smul g)).const_smul _
  have hkT' : ∀ z, p (k' z) = T (p z) := fun z => by
    change p ((w ^ j * g⁻¹ * u⁻¹) • k (g • z)) = T (p z)
    rw [hp.map_smul, hkT, hp.map_smul]
  have h0 : k' (g⁻¹ • y) =
      Ψ.symm ((Ψ (g⁻¹ • y)).1 + θ (Ψ (g⁻¹ • y)).2, (Ψ (g⁻¹ • y)).2) := by
    have h1 : θ (Ψ (g⁻¹ • y)).2 = j := hj
    rw [h1, symm_add_int hw]
    change (w ^ j * g⁻¹ * u⁻¹) • k (g • g⁻¹ • y) = w ^ j • g⁻¹ • y
    rw [smul_inv_smul, hu, mul_smul, inv_smul_smul, mul_smul]
  have h2 := lift_strip hp hθ hT hk' hkT' (x₀ := g⁻¹ • y) hy h0 (x := g⁻¹ • x) hx
  have h3 : (w ^ j * g⁻¹ * u⁻¹) • k x =
      Ψ.symm ((Ψ (g⁻¹ • x)).1 + θ (Ψ (g⁻¹ • x)).2, (Ψ (g⁻¹ • x)).2) := by
    rw [← h2]
    change _ = (w ^ j * g⁻¹ * u⁻¹) • k (g • g⁻¹ • x)
    rw [smul_inv_smul]
  have h4 : g⁻¹ • u⁻¹ • k x = w ^ (-j) • (w ^ j * g⁻¹ * u⁻¹) • k x := by
    rw [← mul_smul, ← mul_smul]
    congr 1
    group
  rw [h4, h3, chart_zpow Ψ hw, Ψ.apply_symm_apply]
  refine Prod.ext ?_ rfl
  change (Ψ (g⁻¹ • x)).1 + θ (Ψ (g⁻¹ • x)).2 + ((-j : ℤ) : ℝ) =
    (Ψ (g⁻¹ • x)).1 + θ (Ψ (g⁻¹ • x)).2 - j
  rw [Int.cast_neg, sub_eq_add_neg]

/-- **The lift and the half-planes.** In the situation of `lift_strip_translate`, let `k` be
injective. Then `u⁻¹ k` maps each of the two open half-planes beside the translate by `g` of the
line into itself. -/
theorem lift_half_plane {p : P → X} (hp : IsQuotientCoveringMap p F) {ε : ℝ} (hε : 0 < ε)
    {T : X → X} {θ : ℝ → ℝ} (hθ : Continuous θ) (hw : ∀ x, Ψ (w • x) = ((Ψ x).1 + 1, (Ψ x).2))
    (hT : ∀ x, |(Ψ x).2| < ε → T (p x) = p (Ψ.symm ((Ψ x).1 + θ (Ψ x).2, (Ψ x).2)))
    {k : P → P} (hk : Continuous k) (hki : Function.Injective k) (hkT : ∀ x, p (k x) = T (p x))
    {g u : F} {y : P} (hy : |ht Ψ g y| < ε) (hu : k y = u • y) {j : ℤ} (hj : θ (ht Ψ g y) = j)
    (x : P) : (0 < ht Ψ g x → 0 < ht Ψ g (u⁻¹ • k x)) ∧
      (ht Ψ g x < 0 → ht Ψ g (u⁻¹ • k x) < 0) := by
  have key : ∀ {z : P}, |ht Ψ g z| < ε →
      Ψ (g⁻¹ • u⁻¹ • k z) = ((Ψ (g⁻¹ • z)).1 + θ (ht Ψ g z) - j, ht Ψ g z) := fun hz =>
    lift_strip_translate hp hθ hw hT hk hkT hy hu hj hz
  have hkey : ∀ {z : P}, |ht Ψ g z| < ε → ht Ψ g (u⁻¹ • k z) = ht Ψ g z := fun hz => by
    have h1 := congrArg Prod.snd (key hz)
    exact h1
  -- the point over `(t, r)`
  let q : ℝ → ℝ → P := fun t r => g • Ψ.symm (t, r)
  have hq : ∀ t r, Ψ (g⁻¹ • q t r) = (t, r) := fun t r => by
    change Ψ (g⁻¹ • g • Ψ.symm (t, r)) = (t, r)
    rw [inv_smul_smul, Ψ.apply_symm_apply]
  have hqh : ∀ t r, ht Ψ g (q t r) = r := fun t r => congrArg Prod.snd (hq t r)
  -- only points of the line go to the line
  have h0 : ∀ z, ht Ψ g (u⁻¹ • k z) = 0 → ht Ψ g z = 0 := by
    intro z hz
    let t : ℝ := (Ψ (g⁻¹ • u⁻¹ • k z)).1 - θ 0 + j
    have h1 : |ht Ψ g (q t 0)| < ε := by
      rw [hqh, abs_zero]
      exact hε
    have h2 : Ψ (g⁻¹ • u⁻¹ • k (q t 0)) = Ψ (g⁻¹ • u⁻¹ • k z) := by
      rw [key h1, hq, hqh]
      refine Prod.ext ?_ hz.symm
      change (Ψ (g⁻¹ • u⁻¹ • k z)).1 - θ 0 + j + θ 0 - j = (Ψ (g⁻¹ • u⁻¹ • k z)).1
      ring
    have h3 : q t 0 = z :=
      hki (smul_left_cancel u⁻¹ (smul_left_cancel g⁻¹ (Ψ.injective h2)))
    rw [← h3, hqh]
  have hc : Continuous fun z => ht Ψ g (u⁻¹ • k z) := (continuous_ht Ψ g).comp (hk.const_smul u⁻¹)
  -- a half-plane is connected, and its points near the line stay on their side
  have side : ∀ {I : Set ℝ}, IsPreconnected I → (0 : ℝ) ∉ I → ∀ r ∈ I, |r| < ε → ∀ z, ht Ψ g z ∈ I →
      (0 < r → 0 < ht Ψ g (u⁻¹ • k z)) ∧ (r < 0 → ht Ψ g (u⁻¹ • k z) < 0) := by
    intro I hI h0I r hr hrε z hz
    have h1 : IsPreconnected ((fun v : ℝ × ℝ => ht Ψ g (u⁻¹ • k (q v.1 v.2))) '' (univ ×ˢ I)) := by
      refine (isPreconnected_univ.prod hI).image _ (Continuous.continuousOn ?_)
      exact hc.comp (Ψ.symm.continuous.const_smul g)
    have h2 : r ∈ (fun v : ℝ × ℝ => ht Ψ g (u⁻¹ • k (q v.1 v.2))) '' (univ ×ˢ I) := by
      refine ⟨(0, r), ⟨mem_univ _, hr⟩, ?_⟩
      change ht Ψ g (u⁻¹ • k (q 0 r)) = r
      rw [hkey (by rw [hqh]; exact hrε), hqh]
    have h3 : ht Ψ g (u⁻¹ • k z) ∈
        (fun v : ℝ × ℝ => ht Ψ g (u⁻¹ • k (q v.1 v.2))) '' (univ ×ˢ I) := by
      refine ⟨Ψ (g⁻¹ • z), ⟨mem_univ _, hz⟩, ?_⟩
      change ht Ψ g (u⁻¹ • k (g • Ψ.symm (Ψ (g⁻¹ • z)))) = _
      rw [Ψ.symm_apply_apply, smul_inv_smul]
    have h4 : (0 : ℝ) ∉ (fun v : ℝ × ℝ => ht Ψ g (u⁻¹ • k (q v.1 v.2))) '' (univ ×ˢ I) := by
      rintro ⟨v, ⟨-, hv⟩, hv0⟩
      have h5 := h0 _ hv0
      rw [hqh] at h5
      exact h0I (h5 ▸ hv)
    constructor
    · intro h5
      by_contra h6
      exact h4 (h1.ordConnected.out h3 h2 ⟨not_lt.1 h6, h5.le⟩)
    · intro h5
      by_contra h6
      exact h4 (h1.ordConnected.out h2 h3 ⟨h5.le, not_lt.1 h6⟩)
  have hε2 : |ε / 2| < ε := by
    rw [abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  constructor
  · exact fun hx => (side isPreconnected_Ioi (lt_irrefl (0 : ℝ)) (ε / 2) (half_pos hε) hε2 x hx).1
      (half_pos hε)
  · exact fun hx => (side isPreconnected_Iio (lt_irrefl (0 : ℝ)) (-(ε / 2))
      (neg_neg_of_pos (half_pos hε)) (by rwa [abs_neg]) x hx).2 (neg_neg_of_pos (half_pos hε))

end Lift

end LochNessFiniteQuotients

end
