/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft

/-!
# Sliding along a flow

Let `Φ` be a flow on a space `X`, and let `f` and `g` be two functions that are both zero on a compact
set `K` and both grow along the flow near `K`.  Then every flow line near `K` meets `f = 0` once and
`g = 0` once.  So the two zero sets are homeomorphic near `K`, by sliding along the flow lines, and
the points of `K` do not move.

* `IsFlow.exists_root`: the time at which a flow line meets `f = 0` is a continuous function.
* `IsFlow.exists_slide`: the partial homeomorphism between the two zero sets.
* `IsFlow.exists_slide_sub`: the same for subsets of a larger space.

Nothing is differentiable here.
-/

@[expose] public noncomputable section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology

/-- A flow on a space. -/
structure IsFlow {X : Type*} [TopologicalSpace X] (Φ : ℝ → X → X) : Prop where
  cont : Continuous fun q : ℝ × X ↦ Φ q.1 q.2
  zero : ∀ x, Φ 0 x = x
  add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x

/-- The function `f` grows along the flow in `N`, for times smaller than `ε`. -/
def Grows {X : Type*} (Φ : ℝ → X → X) (N : Set X) (ε : ℝ) (f : X → ℝ) : Prop :=
  ∀ x ∈ N, ∀ s, 0 < s → s < ε → Φ s x ∈ N → f x < f (Φ s x)

/-- **A partial homeomorphism between two subsets, from two formulas** that are continuous on an open
set `P` and inverse to each other there. -/
theorem exists_ofMaps {X : Type*} [TopologicalSpace X] {A B P : Set X} {F H : X → X}
    (hP : IsOpen P) (cF : ContinuousOn F P) (cH : ContinuousOn H P)
    (mF : ∀ x ∈ A, x ∈ P → F x ∈ B) (mH : ∀ x ∈ B, x ∈ P → H x ∈ A)
    (hHF : ∀ x ∈ A, x ∈ P → F x ∈ P → H (F x) = x) (hFH : ∀ x ∈ B, x ∈ P → H x ∈ P → F (H x) = x)
    (a₀ : A) (b₀ : B) : ∃ e : OpenPartialHomeomorph A B,
      (∀ a : A, a ∈ e.source ↔ (a : X) ∈ P ∧ F a ∈ P) ∧ ∀ a ∈ e.source, (e a : X) = F a := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : A → B, ∀ a : A, F a ∈ B → (f a : X) = F a :=
    ⟨fun a ↦ if h : F a ∈ B then ⟨F a, h⟩ else b₀, fun a h ↦ congrArg Subtype.val
      (dif_pos h : (if h : F a ∈ B then (⟨F a, h⟩ : B) else b₀) = ⟨F a, h⟩)⟩
  obtain ⟨g, hg⟩ : ∃ g : B → A, ∀ b : B, H b ∈ A → (g b : X) = H b :=
    ⟨fun b ↦ if h : H b ∈ A then ⟨H b, h⟩ else a₀, fun b h ↦ congrArg Subtype.val
      (dif_pos h : (if h : H b ∈ A then (⟨H b, h⟩ : A) else a₀) = ⟨H b, h⟩)⟩
  have ef : ∀ a : A, (a : X) ∈ P → (f a : X) = F a := fun a h ↦ hf a (mF a a.2 h)
  have eg : ∀ b : B, (b : X) ∈ P → (g b : X) = H b := fun b h ↦ hg b (mH b b.2 h)
  have c1 : ContinuousOn (fun a : A ↦ F a) {a : A | (a : X) ∈ P} :=
    cF.comp continuous_subtypeVal.continuousOn fun _ ha ↦ ha
  have c2 : ContinuousOn (fun b : B ↦ H b) {b : B | (b : X) ∈ P} :=
    cH.comp continuous_subtypeVal.continuousOn fun _ hb ↦ hb
  have key : ∃ e : OpenPartialHomeomorph A B, e.source = {a : A | (a : X) ∈ P ∧ F a ∈ P} ∧
      ∀ a, e a = f a := by
    refine ⟨{ toFun := f
              invFun := g
              source := {a : A | (a : X) ∈ P ∧ F a ∈ P}
              target := {b : B | (b : X) ∈ P ∧ H b ∈ P}
              map_source' := ?_
              map_target' := ?_
              left_inv' := ?_
              right_inv' := ?_
              continuousOn_toFun := ?_
              continuousOn_invFun := ?_
              open_source := c1.isOpen_inter_preimage (hP.preimage continuous_subtypeVal) hP
              open_target := c2.isOpen_inter_preimage (hP.preimage continuous_subtypeVal) hP },
      rfl, fun _ ↦ rfl⟩
    · rintro a ⟨h1, h2⟩
      change (f a : X) ∈ P ∧ H (f a) ∈ P
      rw [ef a h1, hHF a a.2 h1 h2]
      exact ⟨h2, h1⟩
    · rintro b ⟨h1, h2⟩
      change (g b : X) ∈ P ∧ F (g b) ∈ P
      rw [eg b h1, hFH b b.2 h1 h2]
      exact ⟨h2, h1⟩
    · rintro a ⟨h1, h2⟩
      apply Subtype.ext
      have h3 := ef a h1
      rw [eg (f a) (by rw [h3]; exact h2), h3, hHF a a.2 h1 h2]
    · rintro b ⟨h1, h2⟩
      apply Subtype.ext
      have h3 := eg b h1
      rw [ef (g b) (by rw [h3]; exact h2), h3, hFH b b.2 h1 h2]
    · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
      refine (c1.mono ?_).congr ?_
      · rintro a ⟨h1, _⟩
        exact h1
      · rintro a ⟨h1, _⟩
        exact ef a h1
    · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
      refine (c2.mono ?_).congr ?_
      · rintro b ⟨h1, _⟩
        exact h1
      · rintro b ⟨h1, _⟩
        exact eg b h1
  obtain ⟨e, h1, h2⟩ := key
  refine ⟨e, fun a ↦ by rw [h1]; exact Iff.rfl, fun a ha ↦ ?_⟩
  rw [h1] at ha
  rw [h2]
  exact ef a ha.1

namespace IsFlow

variable {X : Type*} [TopologicalSpace X] {Φ : ℝ → X → X} {K N M : Set X} {f g : X → ℝ} {ε δ : ℝ}

/-! ## 1. Short pieces of flow lines -/

/-- Near a compact subset of `N` the short pieces of the flow lines stay in `N`. -/
theorem exists_tube (h : IsFlow Φ) (hK : IsCompact K) (hN : IsOpen N) (hKN : K ⊆ N) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ 2 * δ < ε ∧
      ∃ M, IsOpen M ∧ K ⊆ M ∧ ∀ x ∈ M, ∀ s ∈ Icc (-δ) δ, Φ s x ∈ N := by
  have h1 : ({(0 : ℝ)} : Set ℝ) ×ˢ K ⊆ (fun q : ℝ × X ↦ Φ q.1 q.2) ⁻¹' N := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    have hs' : s = 0 := hs
    change Φ s x ∈ N
    rw [hs', h.zero]
    exact hKN hx
  obtain ⟨u, v, hu, hv, h0, hKv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hK (hN.preimage h.cont) h1
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.1 hu 0 (h0 (mem_singleton _))
  have h2 : 0 < min (r / 2) (ε / 3) := lt_min (half_pos hr) (div_pos hε three_pos)
  have h3 : min (r / 2) (ε / 3) ≤ r / 2 := min_le_left _ _
  have h4 : min (r / 2) (ε / 3) ≤ ε / 3 := min_le_right _ _
  refine ⟨min (r / 2) (ε / 3), h2, by linarith, v, hv, hKv, fun x hx s hs ↦ ?_⟩
  have h5 : |s| ≤ min (r / 2) (ε / 3) := abs_le.2 hs
  have h6 : s ∈ Metric.ball (0 : ℝ) r := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    linarith
  have h7 : (s, x) ∈ u ×ˢ v := ⟨hru h6, hx⟩
  exact huv h7

theorem strict (h : IsFlow Φ) (gr : Grows Φ N ε f) (hδ : 2 * δ < ε)
    (hM : ∀ x ∈ M, ∀ s ∈ Icc (-δ) δ, Φ s x ∈ N) {x : X} (hx : x ∈ M) {s t : ℝ} (hs : -δ ≤ s)
    (hst : s < t) (ht : t ≤ δ) : f (Φ s x) < f (Φ t x) := by
  have h1 : Φ (t - s) (Φ s x) = Φ t x := by rw [h.add, sub_add_cancel]
  have h2 : Φ (t - s) (Φ s x) ∈ N := by
    rw [h1]
    exact hM x hx t ⟨hs.trans hst.le, ht⟩
  have h3 := gr (Φ s x) (hM x hx s ⟨hs, hst.le.trans ht⟩) (t - s) (sub_pos.2 hst) (by linarith) h2
  rwa [h1] at h3

/-- **The time at which a flow line meets the zero set**, near a compact set of zeros. -/
theorem exists_root (h : IsFlow Φ) (hf : ContinuousOn f N) (gr : Grows Φ N ε f) (h0 : 0 < δ)
    (hδ : 2 * δ < ε) (hMo : IsOpen M) (hKM : K ⊆ M) (hM : ∀ x ∈ M, ∀ s ∈ Icc (-δ) δ, Φ s x ∈ N)
    (hK0 : ∀ x ∈ K, f x = 0) : ∃ M' ⊆ M, IsOpen M' ∧ K ⊆ M' ∧ ∃ σ : X → ℝ, ContinuousOn σ M' ∧
      (∀ x ∈ M', σ x ∈ Ioo (-δ) δ ∧ f (Φ (σ x) x) = 0) ∧
        ∀ x ∈ M', ∀ s ∈ Icc (-δ) δ, f (Φ s x) = 0 → s = σ x := by
  have cs : ∀ s ∈ Icc (-δ) δ, ContinuousOn (fun x ↦ f (Φ s x)) M := fun s hs ↦
    hf.comp (h.cont.comp (continuous_const.prodMk continuous_id)).continuousOn fun x hx ↦
      hM x hx s hs
  have e1 : -δ ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
  have e2 : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
  have st : ∀ x ∈ M, ∀ s t, -δ ≤ s → s < t → t ≤ δ → f (Φ s x) < f (Φ t x) :=
    fun x hx s t a b c ↦ h.strict gr hδ hM hx a b c
  obtain ⟨M', hM'⟩ : ∃ M', M' = (M ∩ (fun x ↦ f (Φ (-δ) x)) ⁻¹' Iio 0) ∩
      (M ∩ (fun x ↦ f (Φ δ x)) ⁻¹' Ioi 0) := ⟨_, rfl⟩
  have oM' : IsOpen M' := by
    rw [hM']
    exact ((cs _ e1).isOpen_inter_preimage hMo isOpen_Iio).inter
      ((cs _ e2).isOpen_inter_preimage hMo isOpen_Ioi)
  have sub : ∀ x ∈ M', x ∈ M := fun x hx ↦ by
    rw [hM'] at hx
    exact hx.1.1
  have neg : ∀ x ∈ M', f (Φ (-δ) x) < 0 := fun x hx ↦ by
    rw [hM'] at hx
    exact hx.1.2
  have pos : ∀ x ∈ M', 0 < f (Φ δ x) := fun x hx ↦ by
    rw [hM'] at hx
    exact hx.2.2
  have hKM' : K ⊆ M' := fun x hx ↦ by
    have h1 := st x (hKM hx) (-δ) 0 le_rfl (by linarith) h0.le
    have h2 := st x (hKM hx) 0 δ (by linarith) h0 le_rfl
    rw [h.zero, hK0 x hx] at h1 h2
    rw [hM']
    exact ⟨⟨hKM hx, h1⟩, hKM hx, h2⟩
  have root : ∀ x ∈ M', ∃ s, s ∈ Ioo (-δ) δ ∧ f (Φ s x) = 0 := fun x hx ↦ by
    have c : ContinuousOn (fun s ↦ f (Φ s x)) (Icc (-δ) δ) :=
      hf.comp (h.cont.comp (continuous_id.prodMk continuous_const)).continuousOn fun s hs ↦
        hM x (sub x hx) s hs
    have h1 : (0 : ℝ) ∈ Ioo (f (Φ (-δ) x)) (f (Φ δ x)) := ⟨neg x hx, pos x hx⟩
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Ioo (by linarith) c h1
    exact ⟨s, hs, hs0⟩
  choose! σ hσ using root
  refine ⟨M', sub, oM', hKM', σ, fun x₀ hx₀ ↦ ?_, hσ, fun x hx s hs h1 ↦ ?_⟩
  · have h0' := hσ x₀ hx₀
    refine ContinuousAt.continuousWithinAt (tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩)
    · have h1 : max a (-δ) < σ x₀ := max_lt ha h0'.1.1
      have h2 : max a (-δ) ∈ Icc (-δ) δ := ⟨le_max_right _ _, h1.le.trans h0'.1.2.le⟩
      have h3 : f (Φ (max a (-δ)) x₀) < 0 :=
        (st x₀ (sub x₀ hx₀) _ _ h2.1 h1 h0'.1.2.le).trans_eq h0'.2
      have h4 := (cs _ h2).isOpen_inter_preimage hMo (isOpen_Iio (a := (0 : ℝ)))
      filter_upwards [h4.mem_nhds ⟨sub x₀ hx₀, h3⟩, oM'.mem_nhds hx₀] with x h5 h6
      have h7 : f (Φ (max a (-δ)) x) < 0 := h5.2
      by_contra h8
      have h9 : σ x ≤ max a (-δ) := (not_lt.1 h8).trans (le_max_left _ _)
      rcases h9.eq_or_lt with h10 | h10
      · rw [← h10, (hσ x h6).2] at h7
        exact lt_irrefl _ h7
      · have h11 := st x (sub x h6) _ _ (hσ x h6).1.1.le h10 h2.2
        rw [(hσ x h6).2] at h11
        exact lt_asymm h7 h11
    · have h1 : σ x₀ < min b δ := lt_min hb h0'.1.2
      have h2 : min b δ ∈ Icc (-δ) δ := ⟨h0'.1.1.le.trans h1.le, min_le_right _ _⟩
      have h3 : 0 < f (Φ (min b δ) x₀) :=
        h0'.2.symm.trans_lt (st x₀ (sub x₀ hx₀) _ _ h0'.1.1.le h1 h2.2)
      have h4 := (cs _ h2).isOpen_inter_preimage hMo (isOpen_Ioi (a := (0 : ℝ)))
      filter_upwards [h4.mem_nhds ⟨sub x₀ hx₀, h3⟩, oM'.mem_nhds hx₀] with x h5 h6
      have h7 : 0 < f (Φ (min b δ) x) := h5.2
      by_contra h8
      have h9 : min b δ ≤ σ x := (min_le_left _ _).trans (not_lt.1 h8)
      rcases h9.eq_or_lt with h10 | h10
      · rw [h10, (hσ x h6).2] at h7
        exact lt_irrefl _ h7
      · have h11 := st x (sub x h6) _ _ h2.1 h10 (hσ x h6).1.2.le
        rw [(hσ x h6).2] at h11
        exact lt_asymm h7 h11
  · obtain ⟨⟨a, b⟩, c⟩ := hσ x hx
    rcases lt_trichotomy s (σ x) with h2 | h2 | h2
    · have h3 := st x (sub x hx) s (σ x) hs.1 h2 b.le
      rw [h1, c] at h3
      exact absurd h3 (lt_irrefl _)
    · exact h2
    · have h3 := st x (sub x hx) (σ x) s a.le h2 hs.2
      rw [h1, c] at h3
      exact absurd h3 (lt_irrefl _)

/-! ## 2. Sliding from one zero set to the other -/

/-- **Sliding.**  Two zero sets of functions that grow along a flow are homeomorphic near a compact
set `K` that lies in both, and the points of `K` do not move. -/
theorem exists_slide (h : IsFlow Φ) (hK : IsCompact K) (hne : K.Nonempty) (hN : IsOpen N)
    (hKN : K ⊆ N) (hε : 0 < ε) (hf : ContinuousOn f N) (hg : ContinuousOn g N)
    (gf : Grows Φ N ε f) (gg : Grows Φ N ε g) {A B : Set X} (hA : ∀ x ∈ N, x ∈ A ↔ f x = 0)
    (hB : ∀ x ∈ N, x ∈ B ↔ g x = 0) (hKA : K ⊆ A) (hKB : K ⊆ B) :
    ∃ e : OpenPartialHomeomorph A B, ∀ x (hx : x ∈ K),
      (⟨x, hKA hx⟩ : A) ∈ e.source ∧ e ⟨x, hKA hx⟩ = ⟨x, hKB hx⟩ := by
  obtain ⟨δ, h0, hδ, M, hMo, hKM, hM⟩ := h.exists_tube hK hN hKN hε
  have e0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, h0.le⟩
  have inN : ∀ x ∈ M, x ∈ N := fun x hx ↦ by
    have h1 := hM x hx 0 e0
    rwa [h.zero] at h1
  obtain ⟨M₁, s₁, o₁, k₁, σ, cσ, rσ, uσ⟩ := h.exists_root hg gg h0 hδ hMo hKM hM
    fun x hx ↦ (hB x (hKN hx)).1 (hKB hx)
  obtain ⟨M₂, s₂, o₂, k₂, τ, cτ, rτ, uτ⟩ := h.exists_root hf gf h0 hδ hMo hKM hM
    fun x hx ↦ (hA x (hKN hx)).1 (hKA hx)
  have flip : ∀ {s : ℝ}, s ∈ Ioo (-δ) δ → -s ∈ Icc (-δ) δ := fun hs ↦
    ⟨neg_le_neg hs.2.le, neg_le.1 hs.1.le⟩
  have back : ∀ s x, Φ (-s) (Φ s x) = x := fun s x ↦ by rw [h.add, neg_add_cancel, h.zero]
  have i1 : ∀ x ∈ A, x ∈ M₁ ∩ M₂ → Φ (σ x) x ∈ M₁ ∩ M₂ → τ (Φ (σ x) x) = -σ x :=
    fun x hx h1 h2 ↦ (uτ _ h2.2 _ (flip (rσ x h1.1).1) (by
      rw [back]
      exact (hA x (inN x (s₁ h1.1))).1 hx)).symm
  have i2 : ∀ x ∈ B, x ∈ M₁ ∩ M₂ → Φ (τ x) x ∈ M₁ ∩ M₂ → σ (Φ (τ x) x) = -τ x :=
    fun x hx h1 h2 ↦ (uσ _ h2.1 _ (flip (rτ x h1.2).1) (by
      rw [back]
      exact (hB x (inN x (s₁ h1.1))).1 hx)).symm
  have cF : ContinuousOn (fun x ↦ Φ (σ x) x) (M₁ ∩ M₂) :=
    h.cont.comp_continuousOn ((cσ.mono inter_subset_left).prodMk continuousOn_id)
  have cH : ContinuousOn (fun x ↦ Φ (τ x) x) (M₁ ∩ M₂) :=
    h.cont.comp_continuousOn ((cτ.mono inter_subset_right).prodMk continuousOn_id)
  obtain ⟨k, hk⟩ := hne
  obtain ⟨e, h1, h2⟩ := exists_ofMaps (A := A) (B := B) (o₁.inter o₂) cF cH
    (fun x _ h1 ↦ (hB _ (hM x (s₁ h1.1) _ (Ioo_subset_Icc_self (rσ x h1.1).1))).2 (rσ x h1.1).2)
    (fun x _ h1 ↦ (hA _ (hM x (s₁ h1.1) _ (Ioo_subset_Icc_self (rτ x h1.2).1))).2 (rτ x h1.2).2)
    (fun x hx h1 h2 ↦ by rw [i1 x hx h1 h2, back])
    (fun x hx h1 h2 ↦ by rw [i2 x hx h1 h2, back]) ⟨k, hKA hk⟩ ⟨k, hKB hk⟩
  refine ⟨e, fun x hx ↦ ?_⟩
  have h3 : Φ (σ x) x = x := by
    rw [← uσ x (k₁ hx) 0 e0 (by rw [h.zero]; exact (hB x (hKN hx)).1 (hKB hx)), h.zero]
  have h4 : (⟨x, hKA hx⟩ : A) ∈ e.source := by
    refine (h1 _).2 ⟨⟨k₁ hx, k₂ hx⟩, ?_⟩
    change Φ (σ x) x ∈ M₁ ∩ M₂
    rw [h3]
    exact ⟨k₁ hx, k₂ hx⟩
  exact ⟨h4, Subtype.ext ((h2 _ h4).trans h3)⟩

/-- A subset of a subset is the subset. -/
def subHomeo {E : Type*} [TopologicalSpace E] {Z A : Set E} (h : A ⊆ Z) :
    {x : Z | (x : E) ∈ A} ≃ₜ A where
  toFun x := ⟨x.1.1, x.2⟩
  invFun a := ⟨⟨a.1, h a.2⟩, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

/-- **Sliding in a subset** `Z` with a flow on it: the two zero sets are subsets of the larger
space. -/
theorem exists_slide_sub {E : Type*} [TopologicalSpace E] {Z A B : Set E} {Φ : ℝ → Z → Z}
    {K N : Set Z} {f g : Z → ℝ} (h : IsFlow Φ) (hK : IsCompact K) (hne : K.Nonempty)
    (hN : IsOpen N) (hKN : K ⊆ N) (hε : 0 < ε) (hf : ContinuousOn f N) (hg : ContinuousOn g N)
    (gf : Grows Φ N ε f) (gg : Grows Φ N ε g) (hAZ : A ⊆ Z) (hBZ : B ⊆ Z)
    (hA : ∀ x ∈ N, (x : E) ∈ A ↔ f x = 0) (hB : ∀ x ∈ N, (x : E) ∈ B ↔ g x = 0)
    (hKA : ∀ x ∈ K, (x : E) ∈ A) (hKB : ∀ x ∈ K, (x : E) ∈ B) :
    ∃ e : OpenPartialHomeomorph A B, ∀ x (hx : x ∈ K),
      (⟨x, hKA x hx⟩ : A) ∈ e.source ∧ e ⟨x, hKA x hx⟩ = ⟨x, hKB x hx⟩ := by
  obtain ⟨e, he⟩ := h.exists_slide hK hne hN hKN hε hf hg gf gg (A := {x : Z | (x : E) ∈ A})
    (B := {x : Z | (x : E) ∈ B}) hA hB hKA hKB
  refine ⟨((subHomeo hAZ).symm.transOpenPartialHomeomorph e).transHomeomorph (subHomeo hBZ),
    fun x hx ↦ ⟨(he x hx).1, ?_⟩⟩
  exact congrArg (subHomeo hBZ) (he x hx).2

end IsFlow

end AsphericalHopfQuestion.Aspherical
