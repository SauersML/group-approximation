/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# The vertex map of a coupling

For commuting actions of `G` and `H` and a fundamental domain `X` of `G`, the point `ω` gives a
map `H → G`: the `g` with `g⁻¹ h⁻¹ ω ∈ X`. It is equivariant for both groups, and for almost
every `ω` of a fundamental domain of `H` its fibres are finite.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory
open scoped ENNReal Pointwise

namespace RankOneMERigidity.Lib.Dim

variable {G H Ω : Type*} [Group G] [Group H] [MulAction G Ω] [MulAction H Ω] [SMulCommClass G H Ω]

open Classical in
/-- The `g` with `g⁻¹ h⁻¹ ω ∈ X`. -/
noncomputable def vmap (X : Set Ω) (w : Ω) (h : H) : G :=
  if e : ∃ g : G, g⁻¹ • h⁻¹ • w ∈ X then e.choose else 1

/-- Every translate of `w` has exactly one `G`-translate in `X`. -/
def Good (G : Type*) {H Ω : Type*} [Group G] [Group H] [MulAction G Ω] [MulAction H Ω]
    (X : Set Ω) (w : Ω) : Prop := ∀ h : H, ∃! g : G, g⁻¹ • h⁻¹ • w ∈ X

theorem vmap_spec {X : Set Ω} {w : Ω} (hw : Good G (H := H) X w) (h : H) :
    (vmap X w h : G)⁻¹ • h⁻¹ • w ∈ X := by
  have e : ∃ g : G, g⁻¹ • h⁻¹ • w ∈ X := (hw h).exists
  unfold vmap
  rw [dif_pos e]
  exact e.choose_spec

theorem vmap_eq {X : Set Ω} {w : Ω} (hw : Good G (H := H) X w) {h : H} {g : G}
    (hg : g⁻¹ • h⁻¹ • w ∈ X) : vmap X w h = g := (hw h).unique (vmap_spec hw h) hg

theorem good_smul_left {X : Set Ω} {w : Ω} (hw : Good G (H := H) X w) (s : G) :
    Good G (H := H) X (s • w) := by
  intro h
  obtain ⟨g, hg, hu⟩ := hw h
  have e : ∀ g' : G, g'⁻¹ • h⁻¹ • s • w = (s⁻¹ * g')⁻¹ • h⁻¹ • w := by
    intro g'
    rw [← smul_comm s h⁻¹ w, mul_inv_rev, inv_inv, mul_smul]
  refine ⟨s * g, ?_, fun g' hg' => ?_⟩
  · change (s * g)⁻¹ • h⁻¹ • s • w ∈ X
    rw [e, inv_mul_cancel_left]
    exact hg
  · change g'⁻¹ • h⁻¹ • s • w ∈ X at hg'
    rw [e] at hg'
    rw [← hu _ hg', mul_inv_cancel_left]

theorem vmap_smul_left {X : Set Ω} {w : Ω} (hw : Good G (H := H) X w) (s : G) (h : H) :
    vmap X (s • w) h = s * vmap X w h := by
  refine vmap_eq (good_smul_left hw s) ?_
  rw [← smul_comm s h⁻¹ w, mul_inv_rev, mul_smul, inv_smul_smul]
  exact vmap_spec hw h

theorem good_smul_right {X : Set Ω} {w : Ω} (hw : Good G (H := H) X w) (t : H) :
    Good G (H := H) X (t • w) := by
  intro h
  have e : h⁻¹ • t • w = (t⁻¹ * h)⁻¹ • w := by rw [mul_inv_rev, inv_inv, mul_smul]
  simp only [e]
  exact hw (t⁻¹ * h)

theorem vmap_smul_right {X : Set Ω} {w : Ω} (hw : Good G (H := H) X w) (t h : H) :
    (vmap X (t • w) (t * h) : G) = vmap X w h := by
  refine vmap_eq (good_smul_right hw t) ?_
  have e : (t * h)⁻¹ • t • w = h⁻¹ • w := by rw [mul_inv_rev, mul_smul, inv_smul_smul]
  rw [e]
  exact vmap_spec hw h

variable [MeasurableSpace Ω] (μ : Measure Ω)

theorem ae_good [Countable H] (hH : ∀ h : H, MeasurePreserving (fun w : Ω => h • w) μ μ)
    {X : Set Ω} (hX : ∀ᵐ w ∂μ, ∃! g : G, g • w ∈ X) : ∀ᵐ w ∂μ, Good G (H := H) X w := by
  refine ae_all_iff.2 fun h => ?_
  filter_upwards [(hH h⁻¹).quasiMeasurePreserving.ae hX] with w hw
  obtain ⟨g, hg, hu⟩ := hw
  refine ⟨g⁻¹, by simpa using hg, fun g' hg' => ?_⟩
  rw [← hu g'⁻¹ hg', inv_inv]

theorem isFundamentalDomain_of_ae {Y : Set Ω} (hYm : MeasurableSet Y)
    (hY : ∀ᵐ w ∂μ, ∃! h : H, h • w ∈ Y) : IsFundamentalDomain H Y μ where
  nullMeasurableSet := hYm.nullMeasurableSet
  ae_covers := hY.mono fun _ hx => hx.exists
  aedisjoint a b hab := by
    refine measure_mono_null (t := {x | ¬ ∃! h : H, h • x ∈ Y}) (fun x hx hu => hab ?_) (ae_iff.1 hY)
    exact inv_injective (hu.unique (Set.mem_smul_set_iff_inv_smul_mem.1 hx.1)
      (Set.mem_smul_set_iff_inv_smul_mem.1 hx.2))

/-- The fibres of the vertex map are finite in the mean over a fundamental domain of `H`. -/
theorem tsum_measure_vertex [Countable H]
    (hG : ∀ g : G, MeasurePreserving (fun w : Ω => g • w) μ μ)
    (hH : ∀ h : H, MeasurePreserving (fun w : Ω => h • w) μ μ)
    {X Y : Set Ω} (hXm : MeasurableSet X) (hYm : MeasurableSet Y)
    (hY : ∀ᵐ w ∂μ, ∃! h : H, h • w ∈ Y) (g : G) :
    ∑' h : H, μ (Y ∩ (fun w : Ω => g⁻¹ • h⁻¹ • w) ⁻¹' X) = μ X := by
  haveI : MeasurableConstSMul H Ω := ⟨fun h => (hH h).measurable⟩
  haveI : SMulInvariantMeasure H Ω μ := ⟨fun h s hs => (hH h).measure_preimage hs.nullMeasurableSet⟩
  have hFD := isFundamentalDomain_of_ae μ hYm hY
  set Z : Set Ω := (fun w : Ω => g⁻¹ • w) ⁻¹' X with hZ
  have hZm : MeasurableSet Z := hXm.preimage (hG g⁻¹).measurable
  have h1 : μ Z = μ X := (hG g⁻¹).measure_preimage hXm.nullMeasurableSet
  rw [← h1, hFD.measure_eq_tsum Z, ← (Equiv.inv H).tsum_eq]
  refine tsum_congr fun h => ?_
  simp only [Equiv.inv_apply, inv_inv]
  have e : (fun w : Ω => h • w) ⁻¹' (Z ∩ h • Y) =
      Y ∩ (fun w : Ω => g⁻¹ • h • w) ⁻¹' X := by
    ext w
    change g⁻¹ • h • w ∈ X ∧ h • w ∈ h • Y ↔ w ∈ Y ∧ g⁻¹ • h • w ∈ X
    rw [Set.smul_mem_smul_set_iff, and_comm]
  rw [← e]
  refine (hH h).measure_preimage (hZm.inter ?_).nullMeasurableSet
  rw [← Set.preimage_smul_inv]
  exact hYm.preimage (hH h⁻¹).measurable

end RankOneMERigidity.Lib.Dim
