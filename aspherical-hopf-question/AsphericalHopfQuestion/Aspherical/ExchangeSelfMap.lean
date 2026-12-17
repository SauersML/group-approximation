/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Collapse
public import AsphericalHopfQuestion.Aspherical.ExchangeMap
public import AsphericalHopfQuestion.Aspherical.RetractPieces
public import AsphericalHopfQuestion.Aspherical.Sheet

/-!
# A self-map of the space after the exchange that forgets a loop

Let `Y = h.Exchange` be the space of the file `Conical.lean`: the core of a conical open subset `O`
is taken out of `W` and out of `M`, and the rest is glued by the flip.  Let `p : E → W` be a
covering with group `N`, let `φ : N → Q` be a homomorphism, and let `c' : Y → Cls Q` be the map of
the file `ExchangeMap.lean`.  Suppose that the covering `Pull c'` of `Y` is simply connected and
weakly contractible.

Let `β` be a homeomorphism of `W` such that the loops of `β (O)` go to `1` in `Q`.  Then `β` gives a
self-map `f` of `Y` (`IsConical.exists_selfMap_exchange`):

* `W` is mapped to `Y` by a map `r` that is the identity outside of `ρ < 2`: extend this identity by
  `exists_collapse`.
* On the old part `f` is `r ∘ β`.  On the new part `f` is given by a null-homotopy of `r ∘ β` on
  `ρ ≤ 1`.
* So a loop near the core of `O` is contractible after `f`.  If its class is not `1` in `Q`, then
  it is not contractible in `Y`.
* The set `Z ⊆ W` (the union of the mirrors, in the application) is closed, it does not meet `O` and
  `β (O)`, and `β` maps it into itself.  Points of `Y` can be pushed away from `Z`.  So `f` can be
  changed such that all points where it is not simply `β` have values in a compact set that does not
  meet `Z`.  Hence `f` is a homeomorphism over some open set close to `Z`.

This is what is needed for a self-map of degree one that is not injective on the fundamental group.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology Construction.Detect
open scoped unitInterval NNReal

noncomputable section

namespace IsConical

variable {O W M : Type*} [TopologicalSpace O] [MulAction ℝ≥0 O] {ρ : O → ℝ≥0} [TopologicalSpace W]
  [TopologicalSpace M] {i : O → W} {i' : O → M}

/-! ## 1. The compact neighbourhoods `ρ ≤ s` in `W` -/

theorem isNbhdRetract_ball [Nonempty O] (h : IsConical ρ) (hi : IsOpenEmbedding i) {s : ℝ≥0}
    (hs : 0 < s) : IsNbhdRetract (i '' {x | ρ x ≤ s}) := by
  obtain ⟨r, hr, hr0⟩ := exists_continuousOn_range hi
    (hi.continuous.comp (h.continuous_trunc hs)) (i (Classical.arbitrary O))
  have hr1 : ∀ x, r (i x) = i (trunc ρ s x) := hr0
  refine ⟨range i, r, hi.isOpen_range, image_subset_range _ _, hr, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [hr1]
    exact ⟨trunc ρ s x, h.rho_trunc_le hs x, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hr1]
    exact congrArg i (trunc_eq hs hx)

theorem isPathConnected_ball [PathConnectedSpace O] (h : IsConical ρ) (hi : IsOpenEmbedding i)
    {s : ℝ≥0} (hs : 0 < s) : IsPathConnected (i '' {x | ρ x ≤ s}) := by
  have e : i '' {x | ρ x ≤ s} = range fun x ↦ i (trunc ρ s x) := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, congrArg i (trunc_eq hs hx)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨trunc ρ s x, h.rho_trunc_le hs x, rfl⟩
  rw [e]
  exact isPathConnected_range (hi.continuous.comp (h.continuous_trunc hs))

/-! ## 2. The two closed parts of the new space -/

omit [TopologicalSpace W] [TopologicalSpace M] in
/-- Every point of the new space lies in one of the two old spaces, outside of `ρ < 1`. -/
theorem exchange_cases (h : IsConical ρ) (hi : Function.Injective i) (hi' : Function.Injective i')
    (y : h.Exchange hi hi') :
    (∃ w : Off i ρ, w.1 ∉ i '' {x | ρ x < 1} ∧ h.old hi hi' w = y) ∨
      ∃ b : Off i' ρ, b.1 ∉ i' '' {x | ρ x < 1} ∧ h.new hi hi' b = y := by
  rcases Glued.exists_rep _ _ y with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · by_cases ha : a.1 ∈ i '' {x | ρ x < 1}
    · obtain ⟨x, hx, e⟩ := ha
      have hx0 : ρ x ≠ 0 := fun e' ↦ a.2 ⟨x, e', e⟩
      have h1 : rimMap hi (⟨x, hx0⟩ : Rim ρ) = a := Subtype.ext e
      refine Or.inr ⟨rimMap hi' (h.flip ⟨x, hx0⟩), h.flip_far hi' ⟨x, hx0⟩ hx, ?_⟩
      rw [← h1]
      exact (Glued.left_glue _ _ (⟨x, hx0⟩ : Rim ρ)).symm
    · exact Or.inl ⟨a, ha, rfl⟩
  · by_cases hb : b.1 ∈ i' '' {x | ρ x < 1}
    · obtain ⟨x, hx, e⟩ := hb
      have hx0 : ρ x ≠ 0 := fun e' ↦ b.2 ⟨x, e', e⟩
      have h1 : rimMap hi' (h.flip (h.flip (⟨x, hx0⟩ : Rim ρ))) = b := by
        rw [h.flip_apply_flip]
        exact Subtype.ext e
      refine Or.inl ⟨rimMap hi (h.flip ⟨x, hx0⟩), h.flip_far hi ⟨x, hx0⟩ hx, ?_⟩
      rw [← h1]
      exact Glued.left_glue _ _ (h.flip ⟨x, hx0⟩)
    · exact Or.inr ⟨b, hb, rfl⟩

omit [TopologicalSpace W] [TopologicalSpace M] in
/-- A point of the old part that lies in the new part, outside of `ρ < 1`, has `ρ ≤ 1` in `W`. -/
theorem mem_ball_of_old_eq_new (h : IsConical ρ) (hi : Function.Injective i)
    (hi' : Function.Injective i') {w : Off i ρ} {b : Off i' ρ} (hb : b.1 ∉ i' '' {x | ρ x < 1})
    (e : h.new hi hi' b = h.old hi hi' w) : w.1 ∈ i '' {x | ρ x ≤ 1} := by
  obtain ⟨x, h1, h2⟩ := (Glued.left_eq_right _ _).1 e.symm
  refine ⟨x.1, ?_, congrArg Subtype.val h1⟩
  change ρ x.1 ≤ 1
  have h3 : 1 ≤ (ρ x.1)⁻¹ := by
    rw [← h.rho_flip_val x]
    exact not_lt.1 fun h4 ↦ hb ⟨(h.flip x).1, h4, congrArg Subtype.val h2⟩
  calc ρ x.1 = ρ x.1 * 1 := (mul_one _).symm
    _ ≤ ρ x.1 * (ρ x.1)⁻¹ := mul_le_mul' le_rfl h3
    _ = 1 := mul_inv_cancel₀ x.2

end IsConical

/-! ## 3. The self-map -/

namespace IsConical

variable {O W M E N Q : Type} [TopologicalSpace O] [MulAction ℝ≥0 O] {ρ : O → ℝ≥0}
  [TopologicalSpace W] [TopologicalSpace M] {i : O → W} {i' : O → M} [TopologicalSpace E] [Group N]
  [Group Q] [MulAction N E] {p : E → W} {φ : N →* Q} {F : C(E, StepFun Q)} {c : C(W, Cls Q)}

/-- **The self-map of the space after the exchange.**  See the head of this file.  In words:

* `hloop`: a path of `E` over `O` without the core goes from some `e` to `n • e` with `φ n ≠ 1`.
* `hβ`: every loop of `O`, mapped to `W` by `β`, lifts to a path from some `e` to `n • e` with
  `φ n = 1`.
* `hZi`, `hZβ`, `hβi`: the closed set `Z` does not meet `O` and `β (O)`, and `β` maps it into
  itself.
* `hpush`: near every point of `Z` the new space can be pushed away from `Z`.

The self-map `f` agrees with `β` on `Z`, there is a loop that is not contractible but has a
contractible image, and `f` is a homeomorphism over some nonempty open set that does not meet
`Z`. -/
theorem exists_selfMap_exchange [CompactSpace W] [T2Space W] [LocallyPathConnectedSpace W]
    [CompactSpace M] [T2Space M] [PathConnectedSpace O] (h : IsConical ρ) (hi : IsOpenEmbedding i)
    (hi' : IsOpenEmbedding i') (hW : IsEuclideanRetract W) (hp : IsQuotientCoveringMap p N)
    (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e) (hc : ∀ e, c (p e) = proj (F e))
    {c' : C(h.Exchange hi.injective hi'.injective, Cls Q)}
    (hc' : ∀ w : Off i ρ, w.1 ∉ i '' {x | ρ x < 1} →
      c' (h.old hi.injective hi'.injective w) = c w.1)
    [SimplyConnectedSpace (Pull c')] (hT : WeaklyContractible (univ : Set (Pull c')))
    (hloop : ∃ (e : E) (n : N) (Γ : Path e (n • e)),
      (∀ t, p (Γ t) ∈ i '' {x | ρ x ≠ 0}) ∧ φ n ≠ 1)
    (β : W ≃ₜ W) (hβ : ∀ (x : O) (δ : Path x x), ∃ (e : E) (n : N) (Γ : Path e (n • e)),
      (∀ t, p (Γ t) = β (i (δ t))) ∧ φ n = 1)
    {Z : Set W} (hZ : IsClosed Z) (hZne : Z.Nonempty) (hZi : ∀ x, i x ∉ Z)
    (hZβ : ∀ w ∈ Z, β w ∈ Z) (hβi : ∀ x, β (i x) ∉ Z)
    (hpush : ∀ y ∈ h.old hi.injective hi'.injective '' {w | w.1 ∈ Z}, ∀ A ∈ 𝓝 y,
      ∃ H : C(I × h.Exchange hi.injective hi'.injective, h.Exchange hi.injective hi'.injective),
        (∀ y, H (0, y) = y) ∧ (∀ t, ∀ y ∉ A, H (t, y) = y) ∧
          (∀ t y, H (t, y) = y ∨
            H (t, y) ∈ (h.old hi.injective hi'.injective '' {w | w.1 ∈ Z})ᶜ) ∧
              ∀ᶠ y' in 𝓝 y, H (1, y') ∈ (h.old hi.injective hi'.injective '' {w | w.1 ∈ Z})ᶜ) :
    ∃ f : C(h.Exchange hi.injective hi'.injective, h.Exchange hi.injective hi'.injective),
      (∀ w w' : Off i ρ, w.1 ∈ Z → w'.1 = β w.1 →
        f (h.old hi.injective hi'.injective w) = h.old hi.injective hi'.injective w') ∧
      (∃ (y : h.Exchange hi.injective hi'.injective) (l : Path y y),
        ¬ l.Homotopic (Path.refl y) ∧ (l.map f.continuous).Homotopic (Path.refl (f y))) ∧
      ∃ U : Set (h.Exchange hi.injective hi'.injective), IsOpen U ∧ U.Nonempty ∧
        U ⊆ (h.old hi.injective hi'.injective '' {w | w.1 ∈ Z})ᶜ ∧
          ∃ e : ↥(f ⁻¹' U) ≃ₜ ↥U, ∀ x, (e x : h.Exchange hi.injective hi'.injective) = f x := by
  classical
  haveI : T2Space (h.Exchange hi.injective hi'.injective) := h.t2Space_exchange hi hi'
  haveI : CompactSpace (h.Exchange hi.injective hi'.injective) := h.compactSpace_exchange hi hi'
  obtain ⟨old, hold_eq⟩ : ∃ g, g = h.old hi.injective hi'.injective := ⟨_, rfl⟩
  rw [← hold_eq] at hpush hc'
  rw [← hold_eq]
  have hold : IsOpenEmbedding old := by
    rw [hold_eq]
    exact h.isOpenEmbedding_old hi hi'
  have hval : IsOpenEmbedding (Subtype.val : Off i ρ → W) := h.isOpenEmbedding_val hi.continuous
  obtain ⟨z, hz⟩ := hZne
  -- some facts on subsets of `W`
  have hoff : ∀ w, w ∉ i '' {x | ρ x < 1} → w ∉ i '' {x | ρ x = 0} := by
    rintro w hw ⟨x, hx, e⟩
    refine hw ⟨x, ?_, e⟩
    change ρ x < 1
    rw [show ρ x = 0 from hx]
    exact one_pos
  have hoff2 : ∀ w, w ∉ i '' {x | ρ x < 2} → w ∉ i '' {x | ρ x < 1} := by
    rintro w hw ⟨x, hx, e⟩
    exact hw ⟨x, (show ρ x < 1 from hx).trans one_lt_two, e⟩
  have hZr : ∀ w ∈ Z, ∀ s : Set O, w ∉ i '' s := by
    rintro _ hw s ⟨x, -, rfl⟩
    exact hZi x hw
  -- the way back from the old part to `W`
  obtain ⟨back, hback, hbk'⟩ := exists_continuousOn_range hold
    (k := fun w : Off i ρ ↦ w.1) continuous_subtypeVal z
  have hbk : ∀ w : Off i ρ, back (old w) = w.1 := hbk'
  /- Step 1: the map `r` from `W` to the new space -/
  obtain ⟨j, hj, hj0⟩ := exists_continuousOn_range hval hold.continuous (old ⟨z, hZr z hz _⟩)
  have hj1 : ∀ w : Off i ρ, j w.1 = old w := hj0
  have hO1 : IsOpen (i '' {x | ρ x ≤ 1})ᶜ :=
    ((h.compact 1).image hi.continuous).isClosed.isOpen_compl
  have hO2 : IsClosed (i '' {x | ρ x < 2})ᶜ :=
    (hi.isOpenMap _ (isOpen_lt h.continuous continuous_const)).isClosed_compl
  have hO12 : (i '' {x | ρ x < 2})ᶜ ⊆ (i '' {x | ρ x ≤ 1})ᶜ := by
    rintro w hw ⟨x, hx, e⟩
    exact hw ⟨x, (show ρ x ≤ 1 from hx).trans_lt one_lt_two, e⟩
  have hO1' : ∀ w ∈ (i '' {x | ρ x ≤ 1})ᶜ, w ∉ i '' {x | ρ x < 1} := by
    rintro w hw ⟨x, hx, e⟩
    exact hw ⟨x, (show ρ x < 1 from hx).le, e⟩
  obtain ⟨r, R, r1, R1, r2⟩ := exists_collapse hW hp hF hc hT hO2 hO1 hO12 (j := j)
    (hj.mono fun w hw ↦ ⟨⟨w, hoff w (hO1' w hw)⟩, rfl⟩) fun w hw ↦
      (congrArg c' (hj1 ⟨w, hoff w (hO1' w hw)⟩)).trans (hc' ⟨w, hoff w (hO1' w hw)⟩ (hO1' w hw))
  have r3 : ∀ w : Off i ρ, w.1 ∉ i '' {x | ρ x < 2} → r w.1 = old w := fun w hw ↦
    (r2 w.1 hw).trans (hj1 w)
  /- Step 2: the map `r ∘ β` on the compact neighbourhood `ρ ≤ 1` -/
  haveI : Nonempty O := PathConnectedSpace.nonempty
  have hVr : IsNbhdRetract (i '' {x | ρ x ≤ 1}) := h.isNbhdRetract_ball hi one_pos
  have hVc : IsPathConnected (i '' {x | ρ x ≤ 1}) := h.isPathConnected_ball hi one_pos
  haveI : CompactSpace ↥(i '' {x | ρ x ≤ 1}) :=
    isCompact_iff_compactSpace.1 ((h.compact 1).image hi.continuous)
  haveI : PathConnectedSpace ↥(i '' {x | ρ x ≤ 1}) := isPathConnected_iff_pathConnectedSpace.1 hVc
  haveI : LocallyPathConnectedSpace ↥(i '' {x | ρ x ≤ 1}) := hVr.locallyPathConnectedSpace
  have hVe : IsEuclideanRetract ↥(i '' {x | ρ x ≤ 1}) := hVr.isEuclideanRetract hW hVc.nonempty
  obtain ⟨v₀⟩ : Nonempty ↥(i '' {x | ρ x ≤ 1}) := hVc.nonempty.to_subtype
  let u : C(↥(i '' {x | ρ x ≤ 1}), h.Exchange hi.injective hi'.injective) :=
    ⟨fun v ↦ r (β v.1), r.continuous.comp (β.continuous.comp continuous_subtypeVal)⟩
  have hu0 : ∀ (v : ↥(i '' {x | ρ x ≤ 1})) (γ : Path v v),
      (γ.map u.continuous).Homotopic (Path.refl (u v)) := by
    intro v γ
    let κ : ↥(i '' {x | ρ x ≤ 1}) → O := fun v ↦
      hi.isEmbedding.toHomeomorph.symm ⟨v.1, image_subset_range _ _ v.2⟩
    have hκ : Continuous κ := hi.isEmbedding.toHomeomorph.symm.continuous.comp
      (continuous_subtypeVal.subtype_mk _)
    have hκ1 : ∀ v, i (κ v) = v.1 := fun v ↦ congrArg Subtype.val
      (hi.isEmbedding.toHomeomorph.apply_symm_apply ⟨v.1, image_subset_range _ _ v.2⟩)
    obtain ⟨e, n, Γ, h1, h2⟩ := hβ (κ v) (γ.map hκ)
    have h3 : R (n • e) = R e := by rw [R1, h2, one_smul]
    refine homotopic_refl_of_closed_lift (c := c') (γ.map u.continuous)
      ((Γ.map R.continuous).cast rfl h3.symm) fun t ↦ ?_
    change (R (Γ t)).down = r (β (γ t).1)
    rw [← r1, h1]
    exact congrArg (fun w ↦ r (β w)) (hκ1 (γ t))
  /- Step 3: a first self-map -/
  have hAc : IsCompact (old '' {w | w.1 ∉ i '' {x | ρ x < 1}}) :=
    (h.isCompact_far hi).image hold.continuous
  have hBc : IsCompact (h.new hi.injective hi'.injective '' {b | b.1 ∉ i' '' {x | ρ x < 1}}) :=
    (h.isCompact_far hi').image (h.isOpenEmbedding_new hi hi').continuous
  obtain ⟨A, hA⟩ : ∃ A, A = old '' {w | w.1 ∉ i '' {x | ρ x < 1}} := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = h.new hi.injective hi'.injective '' {b | b.1 ∉ i' '' {x | ρ x < 1}} :=
    ⟨_, rfl⟩
  rw [← hA] at hAc
  rw [← hB] at hBc
  have hAo : ∀ w : Off i ρ, w.1 ∉ i '' {x | ρ x < 1} → old w ∈ A := fun w hw ↦ by
    rw [hA]
    exact ⟨w, hw, rfl⟩
  have hAr : A ⊆ range old := by
    rw [hA]
    exact image_subset_range _ _
  have hAB : A ∪ B = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    rcases h.exchange_cases hi.injective hi'.injective y with ⟨w, hw, rfl⟩ | ⟨b, hb, rfl⟩
    · rw [← hold_eq]
      exact Or.inl (hAo w hw)
    · rw [hB]
      exact Or.inr ⟨b, hb, rfl⟩
  have hBV : ∀ w : Off i ρ, old w ∈ B → w.1 ∈ i '' {x | ρ x ≤ 1} := by
    intro w hw
    rw [hB] at hw
    obtain ⟨b, hb, e⟩ := hw
    rw [hold_eq] at e
    exact h.mem_ball_of_old_eq_new hi.injective hi'.injective hb e
  let ι : h.Exchange hi.injective hi'.injective → ↥(i '' {x | ρ x ≤ 1}) := fun y ↦
    if hy : back y ∈ i '' {x | ρ x ≤ 1} then ⟨back y, hy⟩ else v₀
  have hι1 : ∀ w : Off i ρ, old w ∈ B → (ι (old w)).1 = back (old w) := by
    intro w hw
    have h1 : back (old w) ∈ i '' {x | ρ x ≤ 1} := by
      rw [hbk]
      exact hBV w hw
    have h2 : ι (old w) = ⟨back (old w), h1⟩ := dif_pos h1
    exact congrArg Subtype.val h2
  have hι : ContinuousOn ι (range old ∩ B) := by
    refine IsEmbedding.subtypeVal.isInducing.continuousOn_iff.2 ?_
    refine (hback.mono inter_subset_left).congr ?_
    rintro _ ⟨⟨w, rfl⟩, hy⟩
    exact hι1 w hy
  have hq : IsQuotientCoveringMap (Pull.down : Pull c' → _) Q := Pull.isQuotientCoveringMap_down
  have hg : ContinuousOn (fun y ↦ r (β (back y))) A :=
    (r.continuous.comp β.continuous).comp_continuousOn (hback.mono hAr)
  have huA : ∀ y ∈ A ∩ B, u (ι y) = r (β (back y)) := by
    rintro y ⟨hyA, hyB⟩
    obtain ⟨w, rfl⟩ := hAr hyA
    exact congrArg (fun x ↦ r (β x)) (hι1 w hyB)
  obtain ⟨f₀, f₀A, -⟩ := exists_extension_of_loops hAc.isClosed hBc.isClosed hAB
    hold.isOpen_range (inter_subset_left.trans hAr) hg hι (u := u) huA hVe hq.isCoveringMap
    hq.surjective hT v₀ (hu0 v₀) (c := ContinuousMap.id _) fun _ ↦ rfl
  have f₀o : ∀ w : Off i ρ, w.1 ∉ i '' {x | ρ x < 1} → f₀ (old w) = r (β w.1) := fun w hw ↦
    (f₀A _ (hAo w hw)).trans (congrArg (fun x ↦ r (β x)) (hbk w))
  /- Step 4: push the values away from `Z`, on the part where the map is not `β` -/
  have hGc : IsCompact (old '' ({w | w.1 ∉ i '' {x | ρ x < 1}} ∩
      (fun w : Off i ρ ↦ β w.1) ⁻¹' (i '' {x | ρ x < 2})ᶜ)) :=
    ((h.isCompact_far hi).inter_right
      (hO2.preimage (β.continuous.comp continuous_subtypeVal))).image hold.continuous
  have hB2 : IsClosed (i '' {x | ρ x ≤ 2}) := ((h.compact 2).image hi.continuous).isClosed
  have hDc : IsCompact (B ∪ old '' ({w | w.1 ∉ i '' {x | ρ x < 1}} ∩
      (fun w : Off i ρ ↦ β w.1) ⁻¹' (i '' {x | ρ x ≤ 2}))) :=
    hBc.union (((h.isCompact_far hi).inter_right
      (hB2.preimage (β.continuous.comp continuous_subtypeVal))).image hold.continuous)
  obtain ⟨G, hG⟩ : ∃ G, G = old '' ({w | w.1 ∉ i '' {x | ρ x < 1}} ∩
      (fun w : Off i ρ ↦ β w.1) ⁻¹' (i '' {x | ρ x < 2})ᶜ) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = B ∪ old '' ({w | w.1 ∉ i '' {x | ρ x < 1}} ∩
      (fun w : Off i ρ ↦ β w.1) ⁻¹' (i '' {x | ρ x ≤ 2})) := ⟨_, rfl⟩
  rw [← hG] at hGc
  rw [← hD] at hDc
  have hGo : ∀ w : Off i ρ, w.1 ∉ i '' {x | ρ x < 1} → β w.1 ∉ i '' {x | ρ x < 2} → old w ∈ G := by
    intro w h1 h2
    rw [hG]
    exact ⟨w, ⟨h1, h2⟩, rfl⟩
  have hGe : ∀ y ∈ G, ∃ w : Off i ρ, old w = y ∧ w.1 ∉ i '' {x | ρ x < 1} ∧
      β w.1 ∉ i '' {x | ρ x < 2} := by
    intro y hy
    rw [hG] at hy
    obtain ⟨w, ⟨h1, h2⟩, e⟩ := hy
    exact ⟨w, e, h1, h2⟩
  have hGD : G ∪ D = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    have hy : y ∈ A ∪ B := by
      rw [hAB]
      exact mem_univ y
    rcases hy with hy | hy
    · rw [hA] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      by_cases h1 : β w.1 ∈ i '' {x | ρ x < 2}
      · obtain ⟨x, hx, e⟩ := h1
        refine Or.inr ?_
        rw [hD]
        exact Or.inr ⟨w, ⟨hw, x, (show ρ x < 2 from hx).le, e⟩, rfl⟩
      · exact Or.inl (hGo w hw h1)
    · refine Or.inr ?_
      rw [hD]
      exact Or.inl hy
  -- the points of `Z` are not in `D`
  have hZD : ∀ w : Off i ρ, old w ∈ D → w.1 ∉ Z := by
    intro w hw hwZ
    rw [hD] at hw
    rcases hw with hw | ⟨w', ⟨-, h1⟩, e⟩
    · exact hZr _ hwZ _ (hBV w hw)
    · rw [hold.injective e] at h1
      have h2 : β w.1 ∈ i '' {x | ρ x ≤ 2} := h1
      exact hZr _ (hZβ _ hwZ) _ h2
  have hPc : IsClosed (old '' {w | w.1 ∈ Z}) :=
    (((h.isCompact_far hi).of_isClosed_subset (hZ.preimage continuous_subtypeVal)
      fun w hw ↦ hZr w.1 hw _).image hold.continuous).isClosed
  have hPo : ∀ w : Off i ρ, w.1 ∉ Z → old w ∈ (old '' {w | w.1 ∈ Z})ᶜ := by
    rintro w hw ⟨w', hw', e⟩
    rw [hold.injective e] at hw'
    exact hw hw'
  have f₀G : ∀ w w' : Off i ρ, w.1 ∉ i '' {x | ρ x < 1} → w'.1 = β w.1 →
      w'.1 ∉ i '' {x | ρ x < 2} → f₀ (old w) = old w' := by
    intro w w' h1 h2 h3
    rw [f₀o w h1, ← h2]
    exact r3 w' h3
  have hCP : f₀ '' (G ∩ D) ⊆ (old '' {w | w.1 ∈ Z})ᶜ := by
    rintro _ ⟨y, ⟨hyG, hyD⟩, rfl⟩
    obtain ⟨w, rfl, h1, h2⟩ := hGe y hyG
    rw [f₀G w ⟨β w.1, hoff _ (hoff2 _ h2)⟩ h1 rfl h2]
    refine hPo _ fun h3 ↦ ?_
    have h4 : β w.1 ∈ Z := h3
    rw [hD] at hyD
    rcases hyD with h5 | ⟨w', ⟨-, h5⟩, e⟩
    · obtain ⟨x, -, e⟩ := hBV w h5
      rw [← e] at h4
      exact hβi x h4
    · rw [hold.injective e] at h5
      have h6 : β w.1 ∈ i '' {x | ρ x ≤ 2} := h5
      exact hZr _ h4 _ h6
  obtain ⟨H, H0, HC, HP⟩ := exists_push_homotopy hPc.isOpen_compl
    ((hGc.inter_right hDc.isClosed).image f₀.continuous).isClosed hCP fun y hy ↦
      hpush y (not_not.1 hy)
  obtain ⟨f, ⟨K⟩, fG, fD⟩ := exists_pushed f₀ H H0 hGc.isClosed hDc.isClosed hGD
    fun t y hy ↦ HC t _ (mem_image_of_mem f₀ hy)
  have fo : ∀ w w' : Off i ρ, w.1 ∉ i '' {x | ρ x < 1} → w'.1 = β w.1 →
      w'.1 ∉ i '' {x | ρ x < 2} → f (old w) = old w' := by
    intro w w' h1 h2 h3
    have h4 : β w.1 ∉ i '' {x | ρ x < 2} := by
      rw [← h2]
      exact h3
    exact (fG _ (hGo w h1 h4)).trans (f₀G w w' h1 h2 h3)
  have fZ : ∀ w w' : Off i ρ, w.1 ∈ Z → w'.1 = β w.1 → f (old w) = old w' := by
    intro w w' h1 h2
    have h3 : w'.1 ∈ Z := by
      rw [h2]
      exact hZβ _ h1
    exact fo w w' (hZr _ h1 _) h2 (hZr _ h3 _)
  refine ⟨f, fZ, ?_, ?_⟩
  · /- Step 5: the loop that is forgotten; first move it to `ρ = 1` -/
    obtain ⟨e₁, n, Γ, hΓ, hn⟩ := hloop
    obtain ⟨H', hH'⟩ := h.exists_radial hi (a := fun r ↦ r⁻¹) continuousOn_inv₀
    obtain ⟨L, -, L1, L2⟩ := exists_lift_deformation hp H' (by
      rintro ⟨_, x, hx, rfl⟩
      rw [hH' 0 x hx, mix_zero, one_smul])
    have L3 : ∀ (e : ↥(p ⁻¹' (i '' {x | ρ x ≠ 0}))) (x : O), p e = i x → ρ x ≠ 0 →
        p (L (1, e)) = i ((ρ x)⁻¹ • x) := by
      intro e x he hx
      have h1 : (⟨p e, e.2⟩ : ↥(i '' {x | ρ x ≠ 0})) = ⟨i x, mem_image_of_mem i hx⟩ :=
        Subtype.ext he
      rw [L1, h1, hH' 1 x hx, mix_one]
    have L4 : ∀ e : ↥(p ⁻¹' (i '' {x | ρ x ≠ 0})), ∃ x, ρ x = 1 ∧ i x = p (L (1, e)) := by
      intro e
      obtain ⟨x, hx, he⟩ := e.2
      have hx' : ρ x ≠ 0 := hx
      refine ⟨(ρ x)⁻¹ • x, ?_, (L3 e x he.symm hx').symm⟩
      rw [h.smul, inv_mul_cancel₀ hx']
    have he₁ : e₁ ∈ p ⁻¹' (i '' {x | ρ x ≠ 0}) := by
      have h1 := hΓ 0
      rw [Γ.source] at h1
      exact h1
    have hne₁ : n • e₁ ∈ p ⁻¹' (i '' {x | ρ x ≠ 0}) := by
      have h1 := hΓ 1
      rw [Γ.target] at h1
      exact h1
    have hL : ∀ a b : ↥(p ⁻¹' (i '' {x | ρ x ≠ 0})), (a : E) = b →
        L (1, a) = L (1, b) := fun a b hab ↦ by rw [Subtype.ext hab]
    let Λ : Path (L (1, ⟨e₁, he₁⟩)) (n • L (1, ⟨e₁, he₁⟩)) :=
      ⟨⟨fun t ↦ L (1, ⟨Γ t, hΓ t⟩), L.continuous.comp
        (continuous_const.prodMk (Γ.continuous.subtype_mk _))⟩,
        hL ⟨Γ 0, hΓ 0⟩ ⟨e₁, he₁⟩ Γ.source, (hL ⟨Γ 1, hΓ 1⟩ ⟨n • e₁, hne₁⟩ Γ.target).trans
          (L2 n ⟨e₁, he₁⟩ ⟨n • e₁, hne₁⟩ rfl 1)⟩
    have hΛ : ∀ t, ∃ x, ρ x = 1 ∧ i x = p (Λ t) := fun t ↦ L4 ⟨Γ t, hΓ t⟩
    have hΛ1 : ∀ t, p (Λ t) ∉ i '' {x | ρ x < 1} := by
      rintro t ⟨y, hy, e⟩
      obtain ⟨x, hx, e'⟩ := hΛ t
      have h1 : ρ y < 1 := hy
      rw [hi.injective (e.trans e'.symm), hx] at h1
      exact lt_irrefl _ h1
    have hΛ2 : ∀ t, p (Λ t) ∈ i '' {x | ρ x ≤ 1} := fun t ↦ by
      obtain ⟨x, hx, e'⟩ := hΛ t
      exact ⟨x, le_of_eq hx, e'⟩
    have hΛc : Continuous fun t ↦ p (Λ t) := hp.isCoveringMap.continuous.comp Λ.continuous
    have hΛ3 : p (Λ 1) = p (Λ 0) := by
      rw [Λ.source, Λ.target]
      exact hp.map_smul n
    let w : I → Off i ρ := fun t ↦ ⟨p (Λ t), hoff _ (hΛ1 t)⟩
    let l : Path (old (w 0)) (old (w 0)) := ⟨⟨fun t ↦ old (w t), hold.continuous.comp
      (hΛc.subtype_mk _)⟩, rfl, congrArg old (Subtype.ext hΛ3)⟩
    let δ : Path (⟨p (Λ 0), hΛ2 0⟩ : ↥(i '' {x | ρ x ≤ 1})) ⟨p (Λ 0), hΛ2 0⟩ :=
      ⟨⟨fun t ↦ ⟨p (Λ t), hΛ2 t⟩, hΛc.subtype_mk _⟩, rfl, Subtype.ext hΛ3⟩
    have hlA : ∀ t, l t ∈ A := fun t ↦ hAo (w t) (hΛ1 t)
    refine ⟨old (w 0), l, ?_, ?_⟩
    · refine not_homotopic_refl_of_lift hF hc (c' := c') (A := A) (j := back) ?_ l hlA Λ
        (fun t ↦ (hbk (w t)).symm) hn
      intro y hy
      rw [hA] at hy
      obtain ⟨w', hw', rfl⟩ := hy
      rw [hc' w' hw', hbk]
    · exact homotopic_refl_of_homotopy c' K l (map_homotopic_refl_of_extension (u := u) f₀A l δ hlA
        (fun t ↦ (congrArg (fun x ↦ r (β x)) (hbk (w t))).symm) (hu0 _ δ))
  · /- Step 6: the open set over which the map is a homeomorphism -/
    have hN : IsOpen {y | y ∉ D ∧ f y ∉ D} :=
      hDc.isClosed.isOpen_compl.inter (hDc.isClosed.isOpen_compl.preimage f.continuous)
    -- outside of `D` the map is `β`
    have key : ∀ y, y ∉ D → ∃ w w' : Off i ρ, old w = y ∧ w'.1 = β w.1 ∧ f y = old w' := by
      intro y hy
      have hyG : y ∈ G := by
        have h1 : y ∈ G ∪ D := by
          rw [hGD]
          exact mem_univ y
        exact h1.resolve_right hy
      obtain ⟨w, rfl, h1, h2⟩ := hGe y hyG
      exact ⟨w, ⟨β w.1, hoff _ (hoff2 _ h2)⟩, rfl, rfl, fo w _ h1 rfl h2⟩
    have hfN : IsOpenEmbedding (Set.domRestrict {y | y ∉ D ∧ f y ∉ D} f) := by
      refine .of_continuous_injective_isOpenMap (f.continuous.comp continuous_subtypeVal) ?_ ?_
      · rintro ⟨y, hy⟩ ⟨y', hy'⟩ e
        have e' : f y = f y' := e
        obtain ⟨w₁, w₁', h1, h2, h3⟩ := key y hy.1
        obtain ⟨w₂, w₂', k1, k2, k3⟩ := key y' hy'.1
        have h4 : w₁' = w₂' := hold.injective (h3.symm.trans (e'.trans k3))
        have h5 : w₁ = w₂ := Subtype.ext (β.injective (by rw [← h2, ← k2, h4]))
        refine Subtype.ext ?_
        change y = y'
        rw [← h1, ← k1, h5]
      · intro U hU
        have hU' : IsOpen (Subtype.val '' U) := hN.isOpenMap_subtypeVal U hU
        have e : Set.domRestrict {y | y ∉ D ∧ f y ∉ D} f '' U =
            old '' {a | β.symm a.1 ∈ Subtype.val '' (old ⁻¹' (Subtype.val '' U))} := by
          ext y
          constructor
          · rintro ⟨⟨y', hy'⟩, hu, rfl⟩
            obtain ⟨w, w', h1, h2, h3⟩ := key y' hy'.1
            refine ⟨w', ⟨w, ⟨⟨y', hy'⟩, hu, h1.symm⟩, ?_⟩, h3.symm⟩
            rw [h2, β.symm_apply_apply]
          · rintro ⟨a, ⟨w, ⟨⟨y', hy'⟩, hu, e1⟩, e2⟩, rfl⟩
            refine ⟨⟨y', hy'⟩, hu, ?_⟩
            obtain ⟨w₁, w₁', h1, h2, h3⟩ := key y' hy'.1
            have e1' : y' = old w := e1
            have h4 : w₁ = w := hold.injective (h1.trans e1')
            have h5 : w₁' = a := Subtype.ext (by rw [h2, h4, e2, β.apply_symm_apply])
            change f y' = old a
            rw [h3, h5]
        rw [e]
        exact hold.isOpenMap _ ((hval.isOpenMap _ (hU'.preimage hold.continuous)).preimage
          (β.symm.continuous.comp continuous_subtypeVal))
    -- a point of `Z`
    have hz' : β z ∈ Z := hZβ z hz
    have h1 : f (old ⟨z, hZr z hz _⟩) = old ⟨β z, hZr _ hz' _⟩ := fZ _ _ hz rfl
    refine exists_sheet hDc.isClosed hPc.isOpen_compl
      (c := ⟨fun y ↦ H (1, y), H.continuous.comp (continuous_const.prodMk continuous_id)⟩) HP
      (fun y hy ↦ ⟨f₀ y, (fD y hy).symm⟩) hfN (y₀ := old ⟨z, hZr z hz _⟩) ?_ ?_ ?_ ?_
    · exact fun h2 ↦ hZD _ h2 hz
    · rw [h1]
      exact fun h2 ↦ hZD _ h2 hz'
    · rw [h1]
      exact fun h2 ↦ h2 ⟨⟨β z, hZr _ hz' _⟩, hz', rfl⟩
    · rw [h1]
      obtain ⟨T, T0, -, T1, T2⟩ := hpush (old ⟨β z, hZr _ hz' _⟩) ⟨⟨β z, hZr _ hz' _⟩, hz', rfl⟩
        univ Filter.univ_mem
      exact mem_closure_of_push T (T0 _) (fun t ↦ T1 t _) T2.self_of_nhds

end IsConical

end

end AsphericalHopfQuestion.Aspherical
