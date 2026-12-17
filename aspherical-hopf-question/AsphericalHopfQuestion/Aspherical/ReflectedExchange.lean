/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.FiniteCopies
public import AsphericalHopfQuestion.Aspherical.MirrorExchange
public import AsphericalHopfQuestion.Aspherical.ReflectedConnected
public import AsphericalHopfQuestion.Aspherical.ReflectedOver
public import AsphericalHopfQuestion.ManifoldDegree.TopCut

/-!
# Top homology is kept by the exchange of a piece that meets no mirror

Let `W` be a space with finitely many mirrors, the zeros of the functions `m j`.  Let the conical space `O`
be an open piece of `W` and also an open piece of a space `M`.  Take the core of `O` out of `W`, and glue
in the complement of the core in `M`, by the flip (`Conical.lean`, `MirrorExchange.lean`).  Reflect both
`W` and the new space in their mirrors.

`IsConical.not_isZero_exchange`: suppose that
* `W` is compact, Hausdorff and path connected, and `M` is Hausdorff;
* no mirror is empty, and all `m j` are at least some `ε > 0` on `O`, so `O` meets no mirror;
* the core is not empty, and `O` is not all of `W`;
* `W` reflected is a manifold of dimension `k + 1 ≥ 2` with `H_{k+1} ≠ 0`;
* the complement of the core in `M` has `H_k = 0`.

Then the new space reflected has `H_{k+1} ≠ 0` too.

Outside of the core both reflected spaces are the same.  Since the piece meets no mirror, the part over it
consists of finitely many copies of the piece.  So this is `ManifoldDegree.not_isZero_of_exchange`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology CategoryTheory CategoryTheory.Limits
open AsphericalHopfQuestion.Construction AsphericalHopfQuestion.ManifoldDegree
open scoped NNReal

noncomputable section

namespace IsConical

variable {O W M J : Type} [TopologicalSpace O] [MulAction ℝ≥0 O] {ρ : O → ℝ≥0}
  [TopologicalSpace W] [TopologicalSpace M] {i : O → W} {i' : O → M} {m : J → W → ℝ} {ε : ℝ}

omit [TopologicalSpace W] [TopologicalSpace M] in
/-- A point outside of the core lies in the piece exactly if it lies in the new piece after the
exchange. -/
theorem old_mem_range_new (h : IsConical ρ) (hi : Function.Injective i) (hi' : Function.Injective i')
    (a : Off i ρ) : a.1 ∈ range i ↔ h.old hi hi' a ∈ range (h.new hi hi') := by
  constructor
  · rintro ⟨x, hx⟩
    have hx0 : ρ x ≠ 0 := fun e ↦ a.2 ⟨x, e, hx⟩
    have h1 : rimMap (ρ := ρ) hi ⟨x, hx0⟩ = a := Subtype.ext hx
    have h2 := Glued.left_glue (rimMap_injective (ρ := ρ) hi)
      ((rimMap_injective (ρ := ρ) hi').comp h.flip.injective) ⟨x, hx0⟩
    exact ⟨_, h2.symm.trans (congrArg (h.old hi hi') h1)⟩
  · rintro ⟨b, hb⟩
    obtain ⟨p, hp, -⟩ := (Glued.left_eq_right (rimMap_injective (ρ := ρ) hi)
      ((rimMap_injective (ρ := ρ) hi').comp h.flip.injective)).1 hb.symm
    have h3 := congrArg Subtype.val hp
    exact ⟨p.1, h3⟩

/-- **The exchange of a piece that meets no mirror keeps the top homology of the reflected space**, if
the complement of the core in `M`, which comes in, has no homology one degree lower.  Here `W` is compact,
Hausdorff and path connected, `M` is Hausdorff, there are finitely many mirrors, and none is empty.  The
functions of the mirrors are at least `ε > 0` on the piece.  The core is not empty, and the piece is not
all of `W`. -/
theorem not_isZero_exchange [CompactSpace W] [T2Space W] [PathConnectedSpace W] [T2Space M] [Finite J]
    (h : IsConical ρ)
    (hi : IsOpenEmbedding i) (hi' : IsOpenEmbedding i') (hm : ∀ j, Continuous (m j))
    (hε : ∀ j x, ε ≤ m j (i x)) (h0 : 0 < ε) (hne : ∀ j, ∃ w, m j w = 0) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (hk : 1 ≤ k) (hE : Module.finrank ℝ E = k + 1)
    (hB : HasBalls E (Reflected fun j ↦ {w | m j w = 0}))
    (hT : ¬ IsZero (Homology (k + 1) (Reflected fun j ↦ {w | m j w = 0})))
    (hcore : ∃ x, ρ x = 0) (hout : ∃ w, w ∉ range i) (hz : IsZero (Homology k (Off i' ρ))) :
    ¬ IsZero (Homology (k + 1)
      (Reflected fun j ↦ {y | h.mirrorAfter hi.injective hi'.injective hm hε j y = 0})) := by
  let F : J → Set W := fun j ↦ {w | m j w = 0}
  let F' : J → Set (h.Exchange hi.injective hi'.injective) := fun j ↦
    {y | h.mirrorAfter hi.injective hi'.injective hm hε j y = 0}
  let F₀ : J → Set (Off i ρ) := fun j ↦ {a | m j a.1 = 0}
  haveI : CompactSpace (Reflected fun j ↦ {w | m j w = 0}) :=
    compactSpace_reflected fun j ↦ isClosed_eq (hm j) continuous_const
  haveI : PathConnectedSpace (Reflected fun j ↦ {w | m j w = 0}) := Reflected.pathConnectedSpace hne
  have hval := h.isOpenEmbedding_val hi.continuous
  have hold := h.isOpenEmbedding_old hi hi'
  have hnew := h.isOpenEmbedding_new hi hi'
  -- outside of the core both spaces are the same
  let e₁ : Reflected F₀ ≃ₜ {z : Reflected F | z.1.1 ∈ range (Subtype.val : Off i ρ → W)} :=
    Reflected.over hval.isEmbedding fun _ _ ↦ Iff.rfl
  let e₂ : Reflected F₀ ≃ₜ {z : Reflected F' | z.1.1 ∈ range (h.old hi.injective hi'.injective)} :=
    Reflected.over hold.isEmbedding fun a j ↦
      (h.mirrorAfter_old_eq_zero_iff hi.injective hi'.injective hm hε j h0 a).symm
  -- the new piece meets no mirror
  let e₃ : Off i' ρ × (J → Bool) ≃ₜ
      {z : Reflected F' | z.1.1 ∈ range (h.new hi.injective hi'.injective)} :=
    Reflected.overFree hnew.isEmbedding fun _ _ e ↦ h0.ne' e
  have c : Continuous fun z : Reflected F ↦ z.1.1 := continuous_fst.comp continuous_subtypeVal
  have c' : Continuous fun z : Reflected F' ↦ z.1.1 := continuous_fst.comp continuous_subtypeVal
  have hAB : {z : Reflected F | z.1.1 ∈ range (Subtype.val : Off i ρ → W)} ∪
      {z : Reflected F | z.1.1 ∈ range i} = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    by_cases h1 : z.1.1 ∈ range i
    · exact Or.inr h1
    · exact Or.inl ⟨⟨z.1.1, fun ⟨x, _, e⟩ ↦ h1 ⟨x, e⟩⟩, rfl⟩
  have hA : {z : Reflected F | z.1.1 ∈ range (Subtype.val : Off i ρ → W)} ≠ univ := by
    obtain ⟨x, hx⟩ := hcore
    refine (ne_univ_iff_exists_notMem _).2 ⟨⟨(i x, 1), fun _ ↦ Or.inr abs_one⟩, ?_⟩
    rintro ⟨a, ha⟩
    exact a.2 ⟨x, hx, ha.symm⟩
  have hB' : {z : Reflected F | z.1.1 ∈ range i} ≠ univ := by
    obtain ⟨w, hw⟩ := hout
    exact (ne_univ_iff_exists_notMem _).2 ⟨⟨(w, 1), fun _ ↦ Or.inr abs_one⟩, hw⟩
  have hAB' : {z : Reflected F' | z.1.1 ∈ range (h.old hi.injective hi'.injective)} ∪
      {z : Reflected F' | z.1.1 ∈ range (h.new hi.injective hi'.injective)} = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    rcases Glued.exists_rep _ _ z.1.1 with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact Or.inl ⟨a, ha⟩
    · exact Or.inr ⟨b, hb⟩
  refine not_isZero_of_exchange hB hk hE (hval.isOpen_range.preimage c) (hi.isOpen_range.preimage c)
    hAB hA hB' hT (hold.isOpen_range.preimage c') (hnew.isOpen_range.preimage c') hAB'
    (e₁.symm.trans e₂) (fun x ↦ ?_) ?_
  · obtain ⟨a, rfl⟩ := e₁.surjective x
    have h1 : e₂ (e₁.symm (e₁ a)) = e₂ a := congrArg e₂ (e₁.symm_apply_apply a)
    change (e₁ a).1.1.1 ∈ range i ↔
      (e₂ (e₁.symm (e₁ a))).1.1.1 ∈ range (h.new hi.injective hi'.injective)
    rw [h1]
    exact h.old_mem_range_new hi.injective hi'.injective a.1.1
  · haveI := isIso_homologyMap_of_homeomorph k e₃.symm
    exact (isZero_homology_prod_finite k hk hz).of_iso
      (asIso (homologyMap k (⟨e₃.symm, e₃.symm.continuous⟩ : C(_, _))))

end IsConical

end

end AsphericalHopfQuestion.Aspherical
