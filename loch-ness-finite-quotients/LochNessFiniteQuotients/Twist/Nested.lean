/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Twist.Ends

/-!
# Nested lines, and the next translate of a line

This file is about the lines of `Twist/Ends.lean`, in the plane only.

* `pos_of_nonneg`: disjoint lines are nested. If `m` lies above `l` and `l` below `m`, the closed
  half-plane above `m` lies above `l`.
* `pos_smul_of_ends`: if the end `w^+` is above the line `x` and `(w⁻¹)^+` below it, and `w` moves
  `x` off itself, then `w` maps the closed upper side of `x` into the open one. So the lines
  `w ^ i x` are ordered like the integers.
* `exists_next`: let the end `b^+` lie above `l` and `(b⁻¹)^+` below it. Among the translates of `l`
  that separate `l` from `b^+` there is a next one, `q`: no translate separates `l` from `q`.
* `neg_of_next`: the half-plane beyond `q` is disjoint from its images under the nonzero powers of
  the generator of `l`, if these powers move `q` off itself.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LochNessFiniteQuotients

open Set Topology Filter

/-- Two points of a plane are joined by a path. -/
theorem exists_path {P : Type*} [TopologicalSpace P] (Ψ : P ≃ₜ ℝ × ℝ) (x y : P) :
    ∃ γ : ℝ → P, Continuous γ ∧ γ 0 = x ∧ γ 1 = y := by
  have h0 : Ψ.symm ((1 - (0 : ℝ)) • Ψ x + (0 : ℝ) • Ψ y) = x := by
    rw [sub_zero, one_smul, zero_smul, add_zero, Ψ.symm_apply_apply]
  have h1 : Ψ.symm ((1 - (1 : ℝ)) • Ψ x + (1 : ℝ) • Ψ y) = y := by
    rw [sub_self, one_smul, zero_smul, zero_add, Ψ.symm_apply_apply]
  exact ⟨fun s : ℝ => Ψ.symm ((1 - s) • Ψ x + s • Ψ y), Ψ.symm.continuous.comp
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)), h0, h1⟩

variable {F P : Type*} [TopologicalSpace P] [Group F] [MulAction F P]

namespace Line

theorem exists_height (l : Line F P) (r : ℝ) : ∃ y, l.height y = r :=
  ⟨l.chart.symm (0, r), congrArg Prod.snd (l.chart.apply_symm_apply (0, r))⟩

/-- Lines, strips and half-planes are connected. -/
theorem isPreconnected_height (l : Line F P) {I : Set ℝ} (hI : IsPreconnected I) :
    IsPreconnected {y | l.height y ∈ I} := by
  have h : {y | l.height y ∈ I} = l.chart.symm '' (univ ×ˢ I) := by
    ext y
    constructor
    · intro hy
      exact ⟨l.chart y, ⟨mem_univ _, hy⟩, l.chart.symm_apply_apply y⟩
    · rintro ⟨u, ⟨-, hu⟩, rfl⟩
      change (l.chart (l.chart.symm u)).2 ∈ I
      rw [l.chart.apply_symm_apply]
      exact hu
  rw [h]
  exact (isPreconnected_univ.prod hI).image _ l.chart.symm.continuous.continuousOn

/-- A line that does not meet `l` lies on one side of `l`. -/
theorem side_of_line {l m : Line F P} (h : ∀ y, m.height y = 0 → l.height y ≠ 0) :
    (∀ y, m.height y = 0 → 0 < l.height y) ∨ ∀ y, m.height y = 0 → l.height y < 0 := by
  by_cases H : ∃ y, m.height y = 0 ∧ 0 < l.height y
  · obtain ⟨y, hy, hy'⟩ := H
    exact Or.inl fun z hz => l.pos_of_preconnected (C := {y | m.height y ∈ ({0} : Set ℝ)})
      (m.isPreconnected_height isPreconnected_singleton) h hy hz hy'
  · exact Or.inr fun y hy => lt_of_le_of_ne (not_lt.1 fun h1 => H ⟨y, hy, h1⟩) (h y hy)

/-- **Disjoint lines are nested.** -/
theorem pos_of_nonneg {l m : Line F P} (h1 : ∀ y, m.height y = 0 → 0 < l.height y)
    (h2 : ∀ y, l.height y = 0 → m.height y < 0) {y : P} (hy : 0 ≤ m.height y) :
    0 < l.height y := by
  obtain ⟨y₀, h0⟩ := m.exists_height 0
  exact l.pos_of_preconnected (C := {y | m.height y ∈ Ici (0 : ℝ)})
    (m.isPreconnected_height isPreconnected_Ici) (fun z hz h => absurd (h2 z h) (not_lt.2 hz))
    h0.ge hy (h1 y₀ h0)

section Shift

variable [ContinuousConstSMul F P]

/-- **The shift.** The ends of `w` are on different sides of `x`, and `w` moves `x` off itself. Then
`w` maps the closed upper side of `x` into the open upper side. -/
theorem pos_smul_of_ends {x : Line F P} {w : F} (h1 : x.Above w) (h2 : x.Below w⁻¹)
    (hd : ∀ y, x.height y = 0 → x.height (w • y) ≠ 0) {y : P} (hy : 0 ≤ x.height y) :
    0 < x.height (w • y) := by
  have d1 : ∀ z, (x.translate w).height z = 0 → x.height z ≠ 0 := fun z hz => by
    have h := hd (w⁻¹ • z) hz
    rwa [smul_inv_smul] at h
  have d2 : ∀ z, x.height z = 0 → (x.translate w).height z ≠ 0 := fun z hz h => d1 z h hz
  rcases side_of_line d1 with a | a <;> rcases side_of_line d2 with b | b
  · -- the lower sides would cover the plane
    exfalso
    obtain ⟨i, hi, hi'⟩ := ((h2 y).and ((tendsto_add_atTop_nat 1).eventually (h2 y))).exists
    have h3 : 0 < x.height (w⁻¹ ^ i • y) := by
      refine pos_of_nonneg (m := (x.translate w).flip) (fun z hz => a z (height_flip_eq_zero.1 hz))
        (fun z hz => height_flip_neg.2 (b z hz)) ?_
      rw [height_flip, height_translate, ← mul_smul, ← pow_succ']
      exact neg_nonneg.2 hi'.le
    exact lt_asymm h3 hi
  · refine pos_of_nonneg (m := x.translate w) a b ?_
    rw [height_translate, inv_smul_smul]
    exact hy
  · -- the wrong direction
    exfalso
    have h3 : ∀ z, x.height z ≤ 0 → x.height (w • z) < 0 := by
      intro z hz
      have h4 : 0 < x.flip.height (w • z) := by
        refine pos_of_nonneg (m := (x.translate w).flip)
          (fun v hv => height_flip_pos.2 (a v (height_flip_eq_zero.1 hv)))
          (fun v hv => height_flip_neg.2 (b v (height_flip_eq_zero.1 hv))) ?_
        rw [height_flip, height_translate, inv_smul_smul]
        exact neg_nonneg.2 hz
      rw [height_flip] at h4
      exact neg_pos.1 h4
    obtain ⟨y₀, h0⟩ := x.exists_height 0
    have h4 : ∀ i : ℕ, x.height (w ^ i • y₀) ≤ 0 := by
      intro i
      induction i with
      | zero => rw [pow_zero, one_smul, h0]
      | succ i ih =>
        rw [pow_succ', mul_smul]
        exact (h3 _ ih).le
    obtain ⟨i, hi⟩ := (h1 y₀).exists
    exact absurd hi (not_lt.2 (h4 i))
  · -- the upper sides would cover the plane
    exfalso
    obtain ⟨i, hi, hi'⟩ := ((h1 y).and ((tendsto_add_atTop_nat 1).eventually (h1 y))).exists
    have h3 : 0 < x.flip.height (w ^ (i + 1) • y) := by
      refine pos_of_nonneg (m := x.translate w) (fun z hz => height_flip_pos.2 (a z hz))
        (fun z hz => b z (height_flip_eq_zero.1 hz)) ?_
      rw [height_translate, pow_succ', mul_smul, inv_smul_smul]
      exact hi.le
    rw [height_flip] at h3
    exact lt_asymm (neg_pos.1 h3) hi'

omit [TopologicalSpace P] [ContinuousConstSMul F P] in
/-- A map of the closed upper side into the open one, iterated. -/
theorem iterate_pos {f : P → ℝ} {w : F} (h : ∀ y, 0 ≤ f y → 0 < f (w • y)) {i : ℤ} (hi : 0 < i)
    {y : P} (hy : 0 ≤ f y) : 0 < f (w ^ i • y) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi.le
  have h1 : ∀ k : ℕ, 0 < f (w ^ (k + 1) • y) := by
    intro k
    induction k with
    | zero =>
      rw [zero_add, pow_one]
      exact h y hy
    | succ k ih =>
      rw [pow_succ', mul_smul]
      exact h _ ih.le
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [zpow_natCast]
  exact h1 k

omit [TopologicalSpace P] [ContinuousConstSMul F P] in
theorem iterate_neg {f : P → ℝ} {w : F} (h : ∀ y, 0 ≤ f y → 0 < f (w • y)) {i : ℤ} (hi : i < 0)
    {y : P} (hy : f y ≤ 0) : f (w ^ i • y) < 0 := by
  by_contra h1
  have h2 := iterate_pos h (neg_pos.2 hi) (not_lt.1 h1)
  rw [zpow_neg, inv_smul_smul] at h2
  exact absurd h2 (not_lt.2 hy)

end Shift

/-- `q` is the translate of `l` by `g`, perhaps with above and below exchanged. This compares only
the heights, not the generators. -/
def IsTranslate (l q : Line F P) (g : F) : Prop :=
  (∀ y, q.height y = l.height (g⁻¹ • y)) ∨ ∀ y, q.height y = -l.height (g⁻¹ • y)

namespace IsTranslate

variable {l q : Line F P} {g : F}

theorem eq_zero_iff (h : l.IsTranslate q g) (y : P) : q.height y = 0 ↔ l.height (g⁻¹ • y) = 0 := by
  rcases h with h | h
  · rw [h]
  · rw [h, neg_eq_zero]

theorem abs_eq (h : l.IsTranslate q g) (y : P) : |q.height y| = |l.height (g⁻¹ • y)| := by
  rcases h with h | h
  · rw [h]
  · rw [h, abs_neg]

theorem flip (h : l.IsTranslate q g) : l.IsTranslate q.flip g := by
  rcases h with h | h
  · exact Or.inr fun y => by rw [height_flip, h]
  · exact Or.inl fun y => by rw [height_flip, h, neg_neg]

theorem mul_zpow (h : l.IsTranslate q g) (n : ℤ) : l.IsTranslate q (g * l.gen ^ n) := by
  have e : ∀ y : P, l.height ((g * l.gen ^ n)⁻¹ • y) = l.height (g⁻¹ • y) := fun y => by
    rw [mul_inv_rev, ← zpow_neg, mul_smul, l.height_zpow]
  rcases h with h | h
  · exact Or.inl fun y => by rw [h, e]
  · exact Or.inr fun y => by rw [h, e]

theorem translate [ContinuousConstSMul F P] (h : l.IsTranslate q g) (u : F) :
    l.IsTranslate (q.translate u) (u * g) := by
  rcases h with h | h
  · exact Or.inl fun y => by rw [height_translate, h, mul_inv_rev, mul_smul]
  · exact Or.inr fun y => by rw [height_translate, h, mul_inv_rev, mul_smul]

/-- A translate that lies on one side of `l` is not a translate by a power of the generator. -/
theorem notMem (h : l.IsTranslate q g) (h1 : ∀ y, l.height y = 0 → q.height y < 0) :
    g ∉ Subgroup.zpowers l.gen := by
  intro hg
  obtain ⟨y, hy⟩ := l.exists_height 0
  refine (h1 y hy).ne ((h.eq_zero_iff y).2 ?_)
  rw [l.height_of_mem (inv_mem hg)]
  exact hy

/-- If `g⁻¹ w g` has no power in the stabilizer of `l`, the generator `w` of `l` moves the translate
by `g` off itself. -/
theorem ne_zero (h : l.IsTranslate q g)
    (hm : ∀ j : ℤ, j ≠ 0 → g⁻¹ * l.gen ^ j * g ∉ Subgroup.zpowers l.gen) {j : ℤ} (hj : j ≠ 0)
    {y : P} (hy : q.height y = 0) : q.height (l.gen ^ j • y) ≠ 0 := by
  intro hy'
  have h1 := (h.eq_zero_iff y).1 hy
  have h2 := (h.eq_zero_iff _).1 hy'
  refine l.disjoint _ (hm j hj) (g⁻¹ • y) h1 ?_
  have e : (g⁻¹ * l.gen ^ j * g) • g⁻¹ • y = g⁻¹ • l.gen ^ j • y := by
    rw [mul_smul, mul_smul, smul_inv_smul]
  rw [e]
  exact h2

end IsTranslate

/-- **The next translate.** Let `b^+` lie above `l` and `(b⁻¹)^+` below it, and let `b` be no power
of the generator. Then some translate `q` of `l` separates `l` from the end `b^+`, and no translate
`r` of `l` separates `l` from `q`. -/
theorem exists_next [ContinuousConstSMul F P] [ProperlyDiscontinuousSMul F P] (l : Line F P) {b : F}
    (h1 : l.Above b) (h2 : l.Below b⁻¹) (hb : b ∉ Subgroup.zpowers l.gen) (p : P) :
    ∃ (g : F) (q : Line F P), l.IsTranslate q g ∧ (∀ y, l.height y = 0 → q.height y < 0) ∧
      (∀ᶠ i : ℕ in atTop, 0 < q.height (b ^ i • p)) ∧
      ∀ (h : F) (r : Line F P), l.IsTranslate r h → (∀ y, l.height y = 0 → r.height y < 0) →
        ∃ y, q.height y = 0 ∧ r.height y ≤ 0 := by
  classical
  obtain ⟨p₀, hp₀⟩ := l.exists_height 0
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := exists_path l.chart p₀ (b • p₀)
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := F)
    (isCompact_piece l.chart 0) (isCompact_Icc.image hγ : IsCompact (γ '' Icc 0 1))
  -- the translates between `l` and the end, as far as they meet the path
  let B : Line F P → Prop := fun q =>
    (∀ y, l.height y = 0 → q.height y < 0) ∧ ∀ᶠ i : ℕ in atTop, 0 < q.height (b ^ i • p)
  let G : Set F := {g | ((fun x => g • x) '' (l.chart.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (-0) 0)) ∩
    γ '' Icc 0 1).Nonempty ∧ ∃ q, l.IsTranslate q g ∧ B q}
  have hG : G.Finite := hfin.subset fun g hg => hg.1
  let S : Set ℝ := ⋃ g ∈ G, {t | t ∈ Icc (0 : ℝ) 1 ∧ l.height (g⁻¹ • γ t) = 0}
  have hS : IsCompact S := by
    refine isCompact_Icc.of_isClosed_subset (s := Icc (0 : ℝ) 1)
      (hG.isClosed_biUnion fun g _ => ?_) ?_
    · exact isClosed_Icc.inter
        (isClosed_eq (l.continuous_height.comp (hγ.const_smul g⁻¹)) continuous_const)
    · intro t ht
      obtain ⟨g, -, ht'⟩ := mem_iUnion₂.1 ht
      exact ht'.1
  have mem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (q : Line F P) (g : F), l.IsTranslate q g → B q →
      q.height (γ t) = 0 → t ∈ S := by
    intro t ht q g hq hB h0
    have h3 : |(l.chart (g⁻¹ • γ t)).2| ≤ 0 := by
      have h4 : (l.chart (g⁻¹ • γ t)).2 = 0 := (hq.eq_zero_iff _).1 h0
      rw [h4, abs_zero]
    obtain ⟨n, hn⟩ := exists_shift l.chart_gen h3
    have hq' := hq.mul_zpow (-n)
    have e : (g * l.gen ^ (-n))⁻¹ • γ t = l.gen ^ n • g⁻¹ • γ t := by
      rw [mul_inv_rev, zpow_neg, inv_inv, mul_smul]
    have e' : (g * l.gen ^ (-n)) • l.gen ^ n • g⁻¹ • γ t = γ t := by rw [← e, smul_inv_smul]
    exact mem_iUnion₂.2 ⟨g * l.gen ^ (-n), ⟨⟨γ t, ⟨_, hn, e'⟩, ⟨t, ht, rfl⟩⟩, q, hq', hB⟩, ht,
      (hq'.eq_zero_iff _).1 h0⟩
  -- the translate by `b` is one of them
  have hbl : ∀ y, 0 ≤ l.height y → 0 < l.height (b • y) := fun y hy =>
    pos_smul_of_ends h1 h2 (l.disjoint b hb) hy
  have hB1 : B (l.translate b) := by
    constructor
    · intro y hy
      rw [height_translate]
      by_contra h3
      have h4 := hbl _ (not_lt.1 h3)
      rw [smul_inv_smul, hy] at h4
      exact lt_irrefl _ h4
    · filter_upwards [h1 (b⁻¹ • p)] with i hi
      have e : b⁻¹ • b ^ i • p = b ^ i • b⁻¹ • p := by
        rw [← mul_smul, ← mul_smul, ((Commute.refl b).inv_left.pow_right i).eq]
      rw [height_translate, e]
      exact hi
  have h1S : (1 : ℝ) ∈ S := by
    refine mem 1 (right_mem_Icc.2 zero_le_one) (l.translate b) b (Or.inl fun y => rfl) hB1 ?_
    rw [hγ1, height_translate, inv_smul_smul]
    exact hp₀
  -- take the first one on the path
  obtain ⟨t₁, ht₁, hmin⟩ := hS.exists_isLeast ⟨1, h1S⟩
  obtain ⟨g, ⟨-, q, hq, hB⟩, ht₁', h0⟩ := mem_iUnion₂.1 ht₁
  refine ⟨g, q, hq, hB.1, hB.2, fun h r hr hrl => ?_⟩
  by_contra hcon
  have hcon' : ∀ y, q.height y = 0 → 0 < r.height y := fun y hy =>
    not_le.1 fun hy' => hcon ⟨y, hy, hy'⟩
  have hq0 : q.height (γ t₁) = 0 := (hq.eq_zero_iff _).2 h0
  have h3 : ∀ y, r.height y = 0 → q.height y < 0 := by
    rcases side_of_line (l := q) (m := r) (fun y hy hy' => (hcon' y hy').ne' hy) with h4 | h4
    · exfalso
      have h5 : 0 < r.height p₀ := r.pos_of_preconnected (C := {y | q.height y ∈ Iic (0 : ℝ)})
        (q.isPreconnected_height isPreconnected_Iic)
        (fun z hz hz' => absurd (h4 z hz') (not_lt.2 hz)) hq0.le (hB.1 p₀ hp₀).le (hcon' _ hq0)
      exact lt_asymm h5 (hrl p₀ hp₀)
    · exact h4
  have hBr : B r := ⟨hrl, hB.2.mono fun i hi => pos_of_nonneg hcon' h3 hi.le⟩
  have h4 : r.height (γ 0) ≤ 0 := by
    rw [hγ0]
    exact (hrl p₀ hp₀).le
  have h5 : (0 : ℝ) ∈ (fun t => r.height (γ t)) '' Icc 0 t₁ :=
    (isPreconnected_Icc.image _ (r.continuous_height.comp hγ).continuousOn).ordConnected.out
      ⟨0, left_mem_Icc.2 ht₁'.1, rfl⟩ ⟨t₁, right_mem_Icc.2 ht₁'.1, rfl⟩ ⟨h4, (hcon' _ hq0).le⟩
  obtain ⟨t, ht, ht0⟩ := h5
  have h6 : t₁ ≤ t := hmin (mem t ⟨ht.1, ht.2.trans ht₁'.2⟩ r h hr hBr ht0)
  have h7 : t = t₁ := le_antisymm ht.2 h6
  have h8 : r.height (γ t) = 0 := ht0
  rw [h7] at h8
  exact (hcon' _ hq0).ne' h8

/-- The half-plane beyond the next translate lies above `l`. -/
theorem pos_of_next {l q : Line F P} (h1 : ∀ y, l.height y = 0 → q.height y < 0) {z : P}
    (hz : 0 < l.height z) (hz' : 0 < q.height z) {y : P} (hy : 0 ≤ q.height y) :
    0 < l.height y := by
  rcases side_of_line (l := l) (m := q) (fun y hy hy' => (h1 y hy').ne hy) with h2 | h2
  · exact pos_of_nonneg h2 h1 hy
  · exfalso
    obtain ⟨p₀, hp₀⟩ := l.exists_height 0
    have h3 : 0 < q.height p₀ := q.pos_of_preconnected (C := {y | l.height y ∈ Ici (0 : ℝ)})
      (l.isPreconnected_height isPreconnected_Ici)
      (fun v hv h => absurd (h2 v h) (not_lt.2 hv)) hz.le hp₀.ge hz'
    exact lt_asymm h3 (h1 p₀ hp₀)

/-- **The images of the half-plane beyond the next translate are disjoint from it**, if the nonzero
powers of the generator of `l` move `q` off itself. -/
theorem neg_of_next [ContinuousConstSMul F P] {l q : Line F P} {g : F} (hq : l.IsTranslate q g)
    (h1 : ∀ y, l.height y = 0 → q.height y < 0)
    (hmin : ∀ (h : F) (r : Line F P), l.IsTranslate r h →
      (∀ y, l.height y = 0 → r.height y < 0) → ∃ y, q.height y = 0 ∧ r.height y ≤ 0)
    (hw : ∀ j : ℤ, j ≠ 0 → ∀ y, q.height y = 0 → q.height (l.gen ^ j • y) ≠ 0) {j : ℤ} (hj : j ≠ 0)
    {y : P} (hy : 0 ≤ q.height y) : q.height (l.gen ^ j • y) < 0 := by
  have key : ∀ j : ℤ, j ≠ 0 → ∀ y, q.height y = 0 → q.height (l.gen ^ (-j) • y) < 0 := by
    intro j hj
    have h2 := side_of_line (m := q) (l := q.translate (l.gen ^ j)) (fun y hy => by
      rw [height_translate, ← zpow_neg]
      exact hw _ (neg_ne_zero.2 hj) y hy)
    rcases h2 with h2 | h2
    · obtain ⟨y, hy, hy'⟩ := hmin (l.gen ^ j * g) (q.translate (l.gen ^ j)) (hq.translate _)
        (fun y hy => by
          rw [height_translate, ← zpow_neg]
          exact h1 _ (by rw [l.height_zpow]; exact hy))
      exact absurd (h2 y hy) (not_lt.2 hy')
    · intro y hy
      have h3 := h2 y hy
      rwa [height_translate, ← zpow_neg] at h3
  have h3 : ∀ z, (q.translate (l.gen ^ j)).height z = 0 → 0 < q.flip.height z := by
    intro z hz
    rw [height_translate, ← zpow_neg] at hz
    have h4 := key (-j) (neg_ne_zero.2 hj) _ hz
    rw [neg_neg, ← mul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul] at h4
    rw [height_flip]
    exact neg_pos.2 h4
  have h5 : ∀ z, q.flip.height z = 0 → (q.translate (l.gen ^ j)).height z < 0 := by
    intro z hz
    rw [height_flip, neg_eq_zero] at hz
    rw [height_translate, ← zpow_neg]
    exact key j hj z hz
  have h6 := pos_of_nonneg h3 h5 (y := l.gen ^ j • y) (by
    rw [height_translate, inv_smul_smul]
    exact hy)
  rw [height_flip] at h6
  exact neg_pos.1 h6

end Line

end LochNessFiniteQuotients

end
