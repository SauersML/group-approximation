/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.CornerPush
public import AsphericalHopfQuestion.Aspherical.ExchangeSelfMap
public import AsphericalHopfQuestion.Aspherical.MirrorExchange

/-!
# The self-map after the exchange, for a space with mirrors

Let `W` be a compact space with mirrors, the zeros of functions `m j ≥ 0`, and with corner
coordinates at every point (`CornerAt`).

* `isEuclideanRetract_of_cornerAt`: then `W` is a neighbourhood retract of some `ℝ^ι`.  It is a
  retract of the reflected space, and this is a closed manifold.
* `IsConical.exists_mirrorMap_exchange`: exchange the core of a conical open subset `O` of `W` that
  is far from the mirrors.  A homeomorphism `β` of `W` that keeps the mirrors gives a self-map of
  the new space that keeps the mirrors, that forgets a loop, and that is a homeomorphism over some
  nonempty open set that meets no mirror.

These are the last three conditions of `IsChamber`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology Construction.Detect
open scoped unitInterval NNReal

noncomputable section

/-! ## 1. Retracts of retracts -/

section Retracts

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A retract of a neighbourhood retract of `ℝ^ι` is one. -/
theorem IsEuclideanRetract.of_retraction (hY : IsEuclideanRetract Y) {j : X → Y} {r : Y → X}
    (hj : Continuous j) (hr : Continuous r) (h : ∀ x, r (j x) = x) : IsEuclideanRetract X := by
  obtain ⟨ι, hι, e, U, R, hU, hR, he⟩ := hY
  exact ⟨ι, hι, ⟨fun x ↦ e (j x), e.continuous.comp hj⟩, U, fun z ↦ r (R z), hU,
    hr.comp_continuousOn hR, fun x ↦ ⟨(he (j x)).1, (congrArg r (he (j x)).2).trans (h x)⟩⟩

theorem IsEuclideanRetract.locallyPathConnectedSpace (hX : IsEuclideanRetract X) :
    LocallyPathConnectedSpace X := by
  obtain ⟨ι, _, e, U, R, hU, hR, he⟩ := hX
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  have c : Continuous fun z : U ↦ R z := continuousOn_iff_continuous_domRestrict.1 hR
  have d : Continuous fun x : X ↦ (⟨e x, (he x).1⟩ : U) := e.continuous.subtype_mk _
  have h : IsQuotientMap fun z : U ↦ R z := IsQuotientMap.of_inverse d c fun x ↦ (he x).2
  exact h.locallyPathConnectedSpace

end Retracts

/-- **A compact space with corners is a neighbourhood retract of some `ℝ^ι`.** -/
theorem isEuclideanRetract_of_cornerAt {n : ℕ} {W J : Type} [TopologicalSpace W] [CompactSpace W]
    [T2Space W] [Nonempty W] [Finite J] {F : J → Set W} (hF : ∀ j, IsClosed (F j))
    (h : ∀ w, CornerAt n F w) : IsEuclideanRetract W := by
  obtain ⟨hc⟩ := nonempty_chartedSpace_reflected (F := F) (H := EuclideanSpace ℝ (Fin n)) h
  haveI : CompactSpace (Reflected F) := compactSpace_reflected hF
  haveI : Nonempty (Reflected F) := ⟨Reflected.base F (Classical.arbitrary W)⟩
  have h1 : IsEuclideanRetract (Reflected F) :=
    isEuclideanRetract_of_chartedSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
  exact h1.of_retraction Reflected.continuous_base Reflected.continuous_retract
    Reflected.retract_base

/-! ## 2. The self-map -/

namespace IsConical

variable {O W M E N Q J : Type} [TopologicalSpace O] [MulAction ℝ≥0 O] {ρ : O → ℝ≥0}
  [TopologicalSpace W] [TopologicalSpace M] {i : O → W} {i' : O → M} [TopologicalSpace E] [Group N]
  [Group Q] [MulAction N E] {p : E → W} {φ : N →* Q} {F : C(E, StepFun Q)} {c : C(W, Cls Q)}
  {m : J → W → ℝ} {ε : ℝ}

/-- **The self-map of the space after the exchange, for a space with mirrors.**  In words:

* `hε`, `hne`: the functions `m j` are at least `ε > 0` on `O`, and there is a point on a mirror.
* `hcW`, `hcM`: `W` has corner coordinates with the mirrors as walls, and `M` is a manifold.
* `hc'`, `hT`: `c'` agrees with `c` on the old part, outside of `ρ < 1`, and its covering `Pull c'`
  is simply connected and weakly contractible.
* `hloop`: a path of `E` over `O` without the core goes from some `e` to `n • e` with `φ n ≠ 1`.
* `hβ`: every loop of `O`, mapped to `W` by `β`, lifts to a path from some `e` to `n • e` with
  `φ n = 1`.
* `hβm`, `hβi`: `β` maps every mirror into itself, and `β (O)` meets no mirror. -/
theorem exists_mirrorMap_exchange [Finite J] [CompactSpace W] [T2Space W] [CompactSpace M]
    [T2Space M] [PathConnectedSpace O] (h : IsConical ρ) (hi : IsOpenEmbedding i)
    (hi' : IsOpenEmbedding i') (hm : ∀ j, Continuous (m j)) (hm0 : ∀ j w, 0 ≤ m j w)
    (hε : ∀ j x, ε ≤ m j (i x)) (h0 : 0 < ε) (hne : ∃ j w, m j w = 0) {n : ℕ}
    (hcW : ∀ w, CornerAt n (fun j ↦ {w | m j w = 0}) w)
    (hcM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    (hp : IsQuotientCoveringMap p N) (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e)
    (hc : ∀ e, c (p e) = proj (F e)) {c' : C(h.Exchange hi.injective hi'.injective, Cls Q)}
    (hc' : ∀ w : Off i ρ, w.1 ∉ i '' {x | ρ x < 1} →
      c' (h.old hi.injective hi'.injective w) = c w.1)
    [SimplyConnectedSpace (Pull c')] (hT : WeaklyContractible (univ : Set (Pull c')))
    (hloop : ∃ (e : E) (n : N) (Γ : Path e (n • e)),
      (∀ t, p (Γ t) ∈ i '' {x | ρ x ≠ 0}) ∧ φ n ≠ 1)
    (β : W ≃ₜ W) (hβ : ∀ (x : O) (δ : Path x x), ∃ (e : E) (n : N) (Γ : Path e (n • e)),
      (∀ t, p (Γ t) = β (i (δ t))) ∧ φ n = 1)
    (hβm : ∀ j w, m j w = 0 → m j (β w) = 0) (hβi : ∀ j x, m j (β (i x)) ≠ 0) :
    ∃ f : C(h.Exchange hi.injective hi'.injective, h.Exchange hi.injective hi'.injective),
      (∀ j y, h.mirrorAfter hi.injective hi'.injective hm hε j y = 0 →
        h.mirrorAfter hi.injective hi'.injective hm hε j (f y) = 0) ∧
      (∃ (y : h.Exchange hi.injective hi'.injective) (l : Path y y),
        ¬ l.Homotopic (Path.refl y) ∧ (l.map f.continuous).Homotopic (Path.refl (f y))) ∧
      ∃ U : Set (h.Exchange hi.injective hi'.injective), IsOpen U ∧ U.Nonempty ∧
        (∀ j, ∀ y ∈ U, 0 < h.mirrorAfter hi.injective hi'.injective hm hε j y) ∧
          ∃ e : ↥(f ⁻¹' U) ≃ₜ ↥U, ∀ x, (e x : h.Exchange hi.injective hi'.injective) = f x := by
  haveI : T2Space (h.Exchange hi.injective hi'.injective) := h.t2Space_exchange hi hi'
  haveI : CompactSpace (h.Exchange hi.injective hi'.injective) := h.compactSpace_exchange hi hi'
  obtain ⟨j₀, w₀, hw₀⟩ := hne
  haveI : Nonempty W := ⟨w₀⟩
  have hcl : ∀ j, IsClosed {w | m j w = 0} := fun j ↦ isClosed_eq (hm j) continuous_const
  have hW : IsEuclideanRetract W := isEuclideanRetract_of_cornerAt hcl hcW
  haveI : LocallyPathConnectedSpace W := hW.locallyPathConnectedSpace
  -- the union of the mirrors
  have hZ : IsClosed {w | ∃ j, m j w = 0} := by
    have e : {w | ∃ j, m j w = 0} = ⋃ j, {w | m j w = 0} := by
      ext w
      simp only [mem_iUnion, mem_ofPred_eq]
    rw [e]
    exact isClosed_iUnion_of_finite hcl
  have hpos : ∀ j x, m j (i x) ≠ 0 := fun j x ↦ (h0.trans_le (hε j x)).ne'
  have hZi : ∀ x, i x ∉ {w | ∃ j, m j w = 0} := by
    rintro x ⟨j, hj⟩
    exact hpos j x hj
  have hZβ : ∀ w ∈ {w | ∃ j, m j w = 0}, β w ∈ {w | ∃ j, m j w = 0} := by
    rintro w ⟨j, hj⟩
    exact ⟨j, hβm j w hj⟩
  have hZβi : ∀ x, β (i x) ∉ {w | ∃ j, m j w = 0} := by
    rintro x ⟨j, hj⟩
    exact hβi j x hj
  -- a point on no mirror of the new space does not come from the union of the mirrors
  have hP : ∀ y, (∀ j, y ∉ {y | h.mirrorAfter hi.injective hi'.injective hm hε j y = 0}) →
      y ∈ (h.old hi.injective hi'.injective '' {w | w.1 ∈ {w | ∃ j, m j w = 0}})ᶜ := by
    rintro y hy ⟨w, ⟨j, hj⟩, rfl⟩
    exact hy j ((h.mirrorAfter_old_eq_zero_iff hi.injective hi'.injective hm hε j h0 w).2 hj)
  obtain ⟨f, f1, f2, U, hU, hUne, hUZ, e, he⟩ := h.exists_selfMap_exchange hi hi' hW hp hF hc hc' hT
    hloop β hβ hZ ⟨w₀, j₀, hw₀⟩ hZi hZβ hZβi fun y _ A hA ↦
      (h.cornerAt_exchange hi hi' hm hε h0 hcW hcM y).exists_push hP hA
  refine ⟨f, fun j y hy ↦ ?_, f2, U, hU, hUne, fun j y hy ↦ ?_, e, he⟩
  · obtain ⟨a, rfl, h1⟩ := h.exists_old_of_mirror hi.injective hi'.injective hm hε j h0 hy
    have h2 : m j (β a.1) = 0 := hβm j a.1 h1
    have h3 : β a.1 ∉ i '' {x | ρ x = 0} := by
      rintro ⟨x, -, e'⟩
      rw [← e'] at h2
      exact hpos j x h2
    rw [f1 a ⟨β a.1, h3⟩ ⟨j, h1⟩ rfl]
    exact (h.mirrorAfter_old_eq_zero_iff hi.injective hi'.injective hm hε j h0 ⟨β a.1, h3⟩).2 h2
  · refine lt_of_le_of_ne
      (h.mirrorAfter_nonneg hi.injective hi'.injective hm hε j h0 hm0 y) fun h1 ↦ ?_
    obtain ⟨a, h2, h3⟩ := h.exists_old_of_mirror hi.injective hi'.injective hm hε j h0 h1.symm
    exact hUZ hy ⟨a, ⟨j, h3⟩, h2⟩

end IsConical

end

end AsphericalHopfQuestion.Aspherical
