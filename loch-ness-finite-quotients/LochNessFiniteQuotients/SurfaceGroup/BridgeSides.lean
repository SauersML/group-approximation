/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.SurfaceGroup.Malnormal
public import LochNessFiniteQuotients.SurfaceGroup.SurfaceLines

/-!
# A bridge outside a circle, seen from the translates of the circle

For `n < m` the bridge of level `m` lies outside the `n`-th circle. No translate of the axis, except
the axis itself, separates the bridge from the axis (`above_bridge_iff`), because the line at height
`1 / 2` meets both and misses all other translates.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients

open Set Filter

/-- No nontrivial power of `v` is a power of `w`. -/
def NoPower {F : Type*} [Group F] (v w : F) : Prop := ∀ i j : ℤ, v ^ i = w ^ j → i = 0

namespace Line

variable {F P : Type*} [TopologicalSpace P] [Group F] [MulAction F P]

theorem isPreconnected_line (l : Line F P) : IsPreconnected {x | l.height x = 0} := by
  have h1 : IsPreconnected (l.chart.symm '' (univ ×ˢ {(0 : ℝ)})) :=
    (isPreconnected_univ.prod isPreconnected_singleton).image _
      l.chart.symm.continuous.continuousOn
  have e : {x | l.height x = 0} = l.chart.symm '' (univ ×ˢ {(0 : ℝ)}) := by
    ext z
    constructor
    · intro h
      exact ⟨l.chart z, ⟨mem_univ _, h⟩, l.chart.symm_apply_apply z⟩
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      exact (congrArg Prod.snd (l.chart.apply_symm_apply p)).trans hp
  rw [e]
  exact h1

/-- An end is above a line if all points on the way to it are. -/
theorem above_conj_iff [ContinuousConstSMul F P] [ProperlyDiscontinuousSMul F P] {l : Line F P}
    {v g : F} {y : P} {Q : Prop} (hf : NoPower (g * v * g⁻¹) l.gen)
    (h : ∀ i : ℕ, 0 < l.height (g • v ^ i • y) ↔ Q) : l.Above (g * v * g⁻¹) ↔ Q := by
  have e : ∀ i : ℕ, (g * v * g⁻¹) ^ i • g • y = g • v ^ i • y := fun i => by
    rw [conj_pow, mul_smul, mul_smul, inv_smul_smul]
  constructor
  · intro H
    obtain ⟨i, hi⟩ := (H (g • y)).exists
    rw [e] at hi
    exact (h i).1 hi
  · intro hQ
    refine l.above_of_frequently hf (x := g • y) (Eventually.of_forall fun i => ?_).frequently
    rw [e]
    exact (h i).2 hQ

end Line

namespace PingPong

/-- The axis meets the line at height `1 / 2`. -/
theorem exists_mid_mem_arc {n : ℕ} (hn : 1 ≤ n) : ∃ u : ℝ, mid u ∈ arc n 0 := by
  obtain ⟨-, b2, -, b4⟩ := axis_bounds hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := axisSide_mid_neg hn (by linarith : -(n : ℝ) ≤ n) le_rfl
  have h2 : 0 < axisSide n (mid (n + 1)) := by
    change 0 < ((n : ℝ) + 1 - rgt n 0) * (n + 1 - lft n 0) + (1 / 2) ^ 2
    have h3 := mul_pos (by linarith : 0 < (n : ℝ) + 1 - rgt n 0)
      (by linarith : 0 < (n : ℝ) + 1 - lft n 0)
    linarith
  have hc : Continuous fun u : ℝ => axisSide n (mid u) := (continuous_side _ _).comp
    (Continuous.subtype_mk (continuous_id.prodMk continuous_const) _)
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc (by linarith : (n : ℝ) ≤ n + 1) hc.continuousOn
    ⟨h1.le, h2.le⟩
  exact ⟨u, axisSide_eq_zero_iff.1 hu⟩

/-- An even element that is not a power of the circle is not a power of `axisElt n`. -/
theorem ne_zpow_axisElt {n : ℕ} {g : surfaceGroup} (hg : g ∉ Subgroup.zpowers (circleGen n))
    (t : ℤ) :
    g.1 ≠ axisElt n ^ t := by
  intro h
  have ho : ¬ Even (2 * n + 1) := by
    rintro ⟨r, hr⟩
    omega
  have h1 : axisElt n ^ t ∈ evenGroup letters := by
    rw [← h]
    exact g.2
  obtain ⟨s, hs⟩ := (axisElt_word n).exists_zpow_of_mem outerPoint_not_mem ho h1
  exact hg (Subgroup.mem_zpowers_iff.2 ⟨s, Subtype.ext (h.trans hs).symm⟩)

theorem mid_mem_bridgeArc (m : ℕ) : mid m ∈ bridgeArc m := by
  change ((m : ℝ) - brL m) * (m - brR m) + (1 / 2) ^ 2 = 0
  unfold brL brR
  linear_combination (-1 : ℝ) * rad_sq

/-- The line of a bridge misses all translates of the axis of a lower level. -/
theorem bridge_avoid {n m : ℕ} (hn : 1 ≤ n) (h : n < m) (g : surfaceGroup) {z : Plane}
    (hz : z ∈ bridgeArc m) : g • z ∉ arc n 0 := by
  intro hz'
  have hm : 1 ≤ m := by omega
  refine (bridgeTrack m hm).smul_ne (axisTrack n hn) (fun k l x hx y hy e => ?_)
    (evenGroup_le (L := letters) g.2) hz hz' rfl
  have h1 : (bridgeProd m hm k)⁻¹ • x ∈ bridgeArc m := bridgeProd_smul_mem hm hx k
  have h2 : (prods n l)⁻¹ • y ∈ arc n (l % (2 * n + 1)) := prods_smul_mem hn hy l
  have e' : (bridgeProd m hm k)⁻¹ • x = (prods n l)⁻¹ • y := e
  rw [← e'] at h2
  generalize (bridgeProd m hm k)⁻¹ • x = w at h1 h2
  -- the first point lies to the right of all pieces
  obtain ⟨-, r1⟩ := rad_bounds
  have hw : side (brL m) (brR m) w = 0 := h1
  have u1 := (side_bounds (brL_lt_brR m).le hw.le).1
  unfold brL at u1
  have hnm : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
  have h3 := Int.emod_nonneg l (period_pos n).ne'
  have h4 := Int.lt_add_one_iff.1 (Int.emod_lt_of_pos l (period_pos n))
  rcases h3.eq_or_lt with h5 | h5
  · rw [← h5] at h2
    obtain ⟨-, b2, b3, b4⟩ := axis_bounds hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have u2 := (side_bounds (by linarith) (mem_axis_iff.1 h2).le).2
    linarith
  · obtain ⟨-, b2, b3, b4⟩ := piece_bounds hn (by omega) h4
    have h6 : side (lft n (l % (2 * n + 1))) (rgt n (l % (2 * n + 1))) w = 0 := h2
    have u2 := (side_bounds (by linarith) h6.le).2
    have h7 : ((l % (2 * n + 1) : ℤ) : ℝ) ≤ 2 * n := by exact_mod_cast h4
    linarith

/-- A bridge of higher level lies outside the circle. -/
theorem axisSide_bridge_pos {n m : ℕ} (hn : 1 ≤ n) (h : n < m) {z : Plane} (hz : z ∈ bridgeArc m) :
    0 < axisSide n z := by
  obtain ⟨-, b2, -, b4⟩ := axis_bounds hn
  obtain ⟨-, r1⟩ := rad_bounds
  have hz' : side (brL m) (brR m) z = 0 := hz
  have u1 := (side_bounds (brL_lt_brR m).le hz'.le).1
  unfold brL at u1
  have hnm : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hv := pow_pos z.2 2
  have h3 := mul_pos (by linarith : 0 < z.1.1 - rgt n 0) (by linarith : 0 < z.1.1 - lft n 0)
  unfold axisSide side
  linarith

/-- No conjugate of a power of a bridge is a power of `w`, if a conjugate of `w` is in the inner
group. -/
theorem bridge_noPower {n m : ℕ} (hm : 1 ≤ m) (h : n < m) {w g₁ : surfaceGroup}
    (hw : g₁ * w * g₁⁻¹ ∈ innerGroup n) (g : surfaceGroup) : NoPower (g * bridge m hm * g⁻¹) w := by
  intro i j e
  obtain ⟨η, h1, h2⟩ := exists_hom_bridge hm h
  have h3 : η w = 1 := by
    have h4 := h1 _ hw
    rw [map_mul, map_mul, map_inv] at h4
    exact conj_eq_one_iff.1 h4
  have h4 := congrArg η e
  rw [conj_zpow, map_mul, map_mul, map_inv, map_zpow, map_zpow, h3, one_zpow] at h4
  have h5 := conj_eq_one_iff.1 h4
  rw [h2] at h5
  exact (bridgeLine m hm).gen_zpow_eq_one (Subtype.ext h5)

/-- The powers of a bridge keep its line. -/
theorem bridge_pow_mem {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : bridge m hm ^ i • mid m ∈ bridgeArc m := by
  have h := (bridgeLine m hm).height_zpow i (mid m)
  rw [zpow_natCast, (bridgeLine_zero hm _).2 (mid_mem_bridgeArc m)] at h
  exact (bridgeLine_zero hm _).1 h

/-- The bridge lies below the circle of a lower level. -/
theorem below_bridge {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h : n < m) :
    (circleLine n hn).Below (bridge m hm) := by
  have hf : NoPower (bridge m hm) (circleGen n) := by
    have h1 := bridge_noPower hm h (w := circleGen n) (g₁ := 1)
      (by rw [one_mul, inv_one, mul_one]; exact circleGen_mem_innerGroup n) 1
    rwa [one_mul, inv_one, mul_one] at h1
  refine (circleLine n hn).above_flip.1 ((circleLine n hn).flip.above_of_frequently hf
    (x := mid m) (Eventually.of_forall fun i => ?_).frequently)
  rw [Line.height_flip]
  exact neg_pos.2 ((circleLine_neg hn _).2 (axisSide_bridge_pos hn h (bridge_pow_mem hm i)))

/-- **No other translate of the axis separates the axis from a bridge of higher level.** -/
theorem above_bridge_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h : n < m) {g : surfaceGroup}
    (hg : g ∉ Subgroup.zpowers (circleGen n)) :
    (circleLine n hn).Above (g * bridge m hm * g⁻¹) ↔
      (circleLine n hn).Above (g * circleGen n * g⁻¹) := by
  obtain ⟨u, hu⟩ := exists_mid_mem_arc hn
  have hm1 := mid_same hn (evenGroup_le (L := letters) g.2) (ne_zpow_axisElt hg) m u
  have f1 : NoPower (g * bridge m hm * g⁻¹) (circleGen n) :=
    bridge_noPower hm h (w := circleGen n) (g₁ := 1)
      (by rw [one_mul, inv_one, mul_one]; exact circleGen_mem_innerGroup n) g
  have f2 : NoPower (g * circleGen n * g⁻¹) (circleGen n) := by
    intro i j e
    by_contra hi
    have h1 := circle_malnormal hn (g := g⁻¹) (j := j) hi (by rw [inv_inv, ← conj_zpow]; exact e)
    have h2 := Subgroup.inv_mem _ h1
    rw [inv_inv] at h2
    exact hg h2
  have c1 : IsPreconnected (bridgeArc m) := by
    have e : bridgeArc m = {z | (bridgeLine m hm).height z = 0} :=
      Set.ext fun z => (bridgeLine_zero hm z).symm
    rw [e]
    exact (bridgeLine m hm).isPreconnected_line
  have c2 : IsPreconnected (arc n 0) := by
    have e : arc n 0 = {z | (circleLine n hn).height z = 0} :=
      Set.ext fun z => (circleLine_zero hn z).symm
    rw [e]
    exact (circleLine n hn).isPreconnected_line
  have hg' : g.1 ∉ Subgroup.zpowers (circleElt n) := by
    rintro ⟨t, ht⟩
    exact hg ⟨t, Subtype.ext ht⟩
  have a1 := Line.above_conj_iff (l := circleLine n hn) (y := mid m) f1 fun i =>
    (circleLine_pos hn _).trans (neg_iff_of_preconnected c1 (γ := g.1)
      (fun y hy => bridge_avoid hn h g hy) (bridge_pow_mem hm i) (mid_mem_bridgeArc m))
  have a2 := Line.above_conj_iff (l := circleLine n hn) (y := mid u) f2 fun i =>
    (circleLine_pos hn _).trans (neg_iff_of_preconnected c2 (γ := g.1)
      (fun y hy => axis_disjoint hn g.2 hg' hy) (by
        have h1 := (circleLine n hn).height_zpow i (mid u)
        rw [zpow_natCast, (circleLine_zero hn _).2 hu] at h1
        exact (circleLine_zero hn _).1 h1) hu)
  exact a1.trans (hm1.trans a2.symm)

end PingPong

end LochNessFiniteQuotients
