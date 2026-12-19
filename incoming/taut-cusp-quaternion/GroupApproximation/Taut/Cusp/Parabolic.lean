import GroupApproximation.Taut.Cusp.Exit
import Mathlib.Topology.Separation.Hausdorff

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Points on horospheres with a short parabolic element

Let `Γ` be a discrete subgroup without torsion of a group of rank one, with a `CuspFrame`. A point
`y` is a gate if some element of `Γ` other than `1` keeps the horosphere of `y P` through `y` and is
short at `y` (`IsGate`). This file has the facts on such points that are used for the shape of the
cusps:

* at a gate every element of `Γ` that fixes `y P` keeps the horospheres (`flat_of_flat`);
* a wild element that keeps the horospheres gets longer without bound on the way out
  (`tendsto_size_of_flat`);
* if it is short enough at one point, it is short on every other line to the same point at
  infinity, far inside (`exists_rotates`).
-/

open Filter Set Topology
open scoped Pointwise

namespace GroupApproximation.Taut.Cusp

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace CuspFrame

variable (F : CuspFrame G)

/-- A wild element that keeps the horospheres gets longer without bound on the way out. -/
theorem tendsto_size_of_flat {w : G} (hw : w ∈ F.flat) (hwild : Wild w) :
    Tendsto (fun s => F.size (F.a (-s) * w * F.a s)) atTop atTop := by
  have hpos := F.gauge_pos hw hwild
  refine tendsto_atTop.2 fun R => ?_
  obtain ⟨M, hM⟩ := F.exists_gauge_le _ (F.isCompact_size R)
  have h1 : Tendsto (fun s => Real.exp s * F.gauge w) atTop atTop :=
    Real.tendsto_exp_atTop.atTop_mul_const hpos
  filter_upwards [h1.eventually_gt_atTop M] with s hs
  by_contra h2
  have h3 := F.conj_a_mem_flat hw (-s)
  have h4 := F.gauge_conj w hw.1 hw.2 (-s)
  rw [neg_neg] at h3 h4
  have h5 := hM _ (not_le.1 h2).le h3.1 h3.2
  rw [h4] at h5
  exact absurd h5 (not_le.2 hs)

/-- The point at infinity that a wild element fixes, seen from any point. -/
theorem exists_turn {α : G} (hα : Wild α) (x : G) :
    ∃ k ∈ F.K, (x * k⁻¹)⁻¹ * α * (x * k⁻¹) ∈ F.P := by
  obtain ⟨g, hg⟩ := F.exists_fix α hα
  obtain ⟨p, hp, k, hk, h⟩ := F.exists_mul (g⁻¹ * x)
  have h1 : x * k⁻¹ = g * p := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← h, mul_inv_cancel_left]
  have h2 : (x * k⁻¹)⁻¹ * α * (x * k⁻¹) = p⁻¹ * (g⁻¹ * α * g) * p := by
    rw [h1]
    group
  refine ⟨k, hk, ?_⟩
  rw [h2]
  exact (F.conj_mem_P _ hp).2 hg

section Topological

variable [IsTopologicalGroup G]

/-- Conjugation by the elements of a compact set keeps short elements short. -/
theorem exists_size_conj_le {L : Set G} (hL : IsCompact L) {c : ℝ} (hc : 0 < c) :
    ∃ c', 0 < c' ∧ ∀ g, F.size g ≤ c' → ∀ l ∈ L, F.size (l⁻¹ * g * l) ≤ c := by
  obtain ⟨W, hW⟩ : ∃ W : Set (G × G), W = ({g | F.size g ≤ 1} ×ˢ L) ∩
      {x | c ≤ F.size (x.2⁻¹ * x.1 * x.2)} := ⟨_, rfl⟩
  have hWc : IsCompact W := hW ▸ ((F.isCompact_size 1).prod hL).inter_right
    (isClosed_le continuous_const (F.continuous_size.comp
      ((continuous_snd.inv.mul continuous_fst).mul continuous_snd)))
  rcases W.eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, one_pos, fun g hg l hl => ?_⟩
    by_contra h1
    have h2 : (g, l) ∈ W := by
      rw [hW]
      exact ⟨⟨hg, hl⟩, (not_le.1 h1).le⟩
    rw [h0] at h2
    exact h2
  · obtain ⟨⟨g₀, l₀⟩, hx, hmin⟩ := hWc.exists_isMinOn hne
      (F.continuous_size.comp continuous_fst).continuousOn
    have hx' := hx
    rw [hW] at hx'
    have h1 : g₀ ≠ 1 := fun h => by
      have h2 : c ≤ F.size (l₀⁻¹ * g₀ * l₀) := hx'.2
      rw [h, mul_one, inv_mul_cancel, F.size_one] at h2
      exact absurd hc (not_lt.2 h2)
    have h3 := F.isSize.size_pos g₀ h1
    refine ⟨min 1 (F.size g₀ / 2), lt_min one_pos (half_pos h3), fun g hg l hl => ?_⟩
    by_contra h4
    have h5 : (g, l) ∈ W := by
      rw [hW]
      exact ⟨⟨hg.trans (min_le_left _ _), hl⟩, (not_le.1 h4).le⟩
    have h6 : F.size g₀ ≤ F.size g := hmin h5
    have h7 := hg.trans (min_le_right _ _)
    linarith

/-- **At a point with a parabolic element** all elements that fix the point at infinity keep the
horospheres. -/
theorem flat_of_flat {Γ : Subgroup G} (hΓ : Sparse Γ) {z u q : G} (hu : u ∈ Γ) (hw : Wild u)
    (huz : z⁻¹ * u * z ∈ F.flat) (hq : q ∈ Γ) (hqz : z⁻¹ * q * z ∈ F.P) :
    z⁻¹ * q * z ∈ F.flat := by
  have key : ∀ q ∈ Γ, z⁻¹ * q * z ∈ F.P → ¬ 0 < F.lev (z⁻¹ * q * z) := fun q hq hqz hpos => by
    obtain ⟨Δ, hΔ⟩ : ∃ Δ : Subgroup G, ∀ x, x ∈ Δ ↔ z * x * z⁻¹ ∈ Γ :=
      ⟨Γ.comap (MulAut.conj z).toMonoidHom, fun _ => Iff.rfl⟩
    have e : ∀ γ, z * (z⁻¹ * γ * z) * z⁻¹ = γ := fun γ => by group
    have h1 : Sparse Δ := fun C hC => by
      refine ((hΓ.finite_conj hC z).image fun γ => z⁻¹ * γ * z).subset fun x hx => ?_
      have e2 : z⁻¹ * (z * x * z⁻¹) * z = x := by group
      exact ⟨z * x * z⁻¹, ⟨(hΔ x).1 hx.1, by rw [e2]; exact hx.2⟩, e2⟩
    exact F.not_wild_of_lev_pos h1 ((hΔ _).2 (by rwa [e])) hqz hpos ((hΔ _).2 (by rwa [e])) huz
      (hw.conj z)
  refine ⟨hqz, le_antisymm (not_lt.1 (key q hq hqz)) ?_⟩
  have e : z⁻¹ * q⁻¹ * z = (z⁻¹ * q * z)⁻¹ := by group
  have h1 := key q⁻¹ (Γ.inv_mem hq) (by rw [e]; exact F.P.inv_mem hqz)
  rw [e, F.lev_inv hqz] at h1
  linarith

/-- An element that keeps the horospheres and has size at most `c` at one point has size at most
`c'` on every other line to the same point at infinity, far inside. -/
def Rotates (c c' : ℝ) : Prop :=
  ∀ u ∈ F.flat, ∀ w ∈ F.flat, F.size w ≤ c →
    ∃ s, 0 ≤ s ∧ F.size (F.a s * (u⁻¹ * w * u) * F.a (-s)) ≤ c'

/-- **Elements that are short on one line** to the point at infinity are short on all lines, far
inside. -/
theorem exists_rotates [T2Space G] {c' : ℝ} (hc' : 0 < c') :
    ∃ c, 0 < c ∧ c ≤ c' ∧ F.Rotates c c' := by
  obtain ⟨c₁, hc₁, hcore⟩ := F.exists_size_conj_le (F.isCompact_ball 0) (half_pos hc')
  have hgrow : 0 < F.grow := zero_lt_one.trans_le F.one_le_grow
  refine ⟨min c' (c₁ / F.grow), lt_min hc' (div_pos hc₁ hgrow), min_le_left _ _,
    fun u hu w hw hwc => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Set (G × G), ∀ n, V n =
      ({v | v ∈ F.flat ∧ F.gauge v ≤ Real.exp (-(n : ℝ)) * F.gauge u} ×ˢ {x | F.size x ≤ c₁}) ∩
        {x | c' ≤ F.size (x.1⁻¹ * x.2 * x.1)} := ⟨_, fun _ => rfl⟩
  have hVc : ∀ n, IsCompact (V n) := fun n => by
    rw [hV]
    exact ((F.isCompact_ball _).prod (F.isCompact_size c₁)).inter_right
      (isClosed_le continuous_const (F.continuous_size.comp
        ((continuous_fst.inv.mul continuous_snd).mul continuous_fst)))
  have hVne : ∀ n, (V n).Nonempty := fun n => by
    refine ⟨(F.a n * u * F.a (-n), F.a n * w * F.a (-n)), ?_⟩
    rw [hV]
    refine ⟨⟨⟨F.conj_a_mem_flat hu n, (F.gauge_conj u hu.1 hu.2 n).le⟩, ?_⟩, ?_⟩
    · have h1 := F.size_le _ (F.conj_a_mem_flat hw n).1 n n.cast_nonneg
      have e : F.a (-n) * (F.a n * w * F.a (-n)) * F.a n = w := by
        rw [F.a_neg]
        group
      rw [e] at h1
      refine h1.trans ((mul_le_mul_of_nonneg_left (hwc.trans (min_le_right _ _))
        hgrow.le).trans_eq ?_)
      rw [mul_comm, div_mul_cancel₀ _ hgrow.ne']
    · have e : (F.a n * u * F.a (-n))⁻¹ * (F.a n * w * F.a (-n)) * (F.a n * u * F.a (-n)) =
          F.a n * (u⁻¹ * w * u) * F.a (-n) := by
        rw [F.a_neg]
        group
      change c' ≤ F.size ((F.a n * u * F.a (-n))⁻¹ * (F.a n * w * F.a (-n)) *
        (F.a n * u * F.a (-n)))
      rw [e]
      exact (hno n n.cast_nonneg).le
  have hVs : ∀ n, V (n + 1) ⊆ V n := fun n x hx => by
    rw [hV] at hx ⊢
    refine ⟨⟨⟨hx.1.1.1, hx.1.1.2.trans ?_⟩, hx.1.2⟩, hx.2⟩
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (F.gauge_nonneg u)
    push_cast
    linarith
  obtain ⟨⟨v, x⟩, hvx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed V hVs
    hVne (hVc 0) fun n => (hVc n).isClosed
  have h1 : ∀ n : ℕ, (v, x) ∈ ({v | v ∈ F.flat ∧ F.gauge v ≤ Real.exp (-(n : ℝ)) * F.gauge u} ×ˢ
      {x | F.size x ≤ c₁}) ∩ {x | c' ≤ F.size (x.1⁻¹ * x.2 * x.1)} := fun n => by
    rw [← hV n]
    exact mem_iInter.1 hvx n
  have h2 : F.gauge v ≤ 0 := by
    have h3 : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ)) * F.gauge u) atTop
        (𝓝 (0 * F.gauge u)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).mul_const _
    rw [zero_mul] at h3
    exact ge_of_tendsto' h3 fun n => (h1 n).1.1.2
  have h3 : c' ≤ F.size (v⁻¹ * x * v) := (h1 0).2
  have h4 := hcore x (h1 0).1.2 v ⟨(h1 0).1.1.1, h2⟩
  linarith

end Topological

/-- Some element of `Γ` other than `1` keeps the horosphere of `y P` through `y`, and its size at
`y` is at most `c`. -/
def IsGate (Γ : Subgroup G) (c : ℝ) (y : G) : Prop :=
  ∃ γ ∈ Γ, γ ≠ 1 ∧ y⁻¹ * γ * y ∈ F.flat ∧ F.size (y⁻¹ * γ * y) ≤ c

variable {F}

theorem IsGate.mono {Γ : Subgroup G} {c c' : ℝ} (h : c ≤ c') {y : G} (hy : F.IsGate Γ c y) :
    F.IsGate Γ c' y := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := hy
  exact ⟨γ, h1, h2, h3, h4.trans h⟩

theorem IsGate.smul {Γ : Subgroup G} {c : ℝ} {y δ : G} (hδ : δ ∈ Γ) (hy : F.IsGate Γ c y) :
    F.IsGate Γ c (δ * y) := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := hy
  have e : (δ * y)⁻¹ * (δ * γ * δ⁻¹) * (δ * y) = y⁻¹ * γ * y := by group
  refine ⟨δ * γ * δ⁻¹, Γ.mul_mem (Γ.mul_mem hδ h1) (Γ.inv_mem hδ), fun h => h2 ?_, ?_, ?_⟩
  · rwa [mul_inv_eq_one, mul_eq_left] at h
  · rwa [e]
  · rwa [e]

end CuspFrame

end GroupApproximation.Taut.Cusp
