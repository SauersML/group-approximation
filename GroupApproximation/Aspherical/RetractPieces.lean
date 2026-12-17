import GroupApproximation.Aspherical.Pieces

/-!
# Changing a map on a piece that is a neighbourhood retract

* `IsNbhdRetract.isEuclideanRetract`: let `X` be a neighbourhood retract of some `ℝ^ι`.  Then every
  nonempty neighbourhood retract `A` of `X` is one too.
* `IsNbhdRetract.locallyPathConnectedSpace`: a neighbourhood retract of a locally path connected
  space is locally path connected.
* `homotopicRel_of_retract_piece`: the statement of `homotopicRel_of_manifold_piece` for a piece `Q`
  that is only a neighbourhood retract of `X`, such that `P ∩ Q` is a neighbourhood retract of `Q`.
  No charts of a manifold with boundary are needed.  But here `X` itself is compact, locally path
  connected and a neighbourhood retract of some `ℝ^ι`; `homotopicRel_of_manifold_piece` assumes
  nothing of this kind about the part of `X` outside `Q`.
-/

namespace GroupApproximation.Aspherical

open Set Topology

section Retract

variable {X : Type*} [TopologicalSpace X] {A : Set X}

/-- A nonempty neighbourhood retract of a neighbourhood retract of `ℝ^ι` is one. -/
theorem IsNbhdRetract.isEuclideanRetract (hA : IsNbhdRetract A) (hX : IsEuclideanRetract X)
    (hne : A.Nonempty) : IsEuclideanRetract A := by
  classical
  obtain ⟨ι, _, e, U, R, hU, hR, he⟩ := hX
  obtain ⟨O, r, hO, hAO, hr, hrA, hr1⟩ := hA
  obtain ⟨a₀, ha₀⟩ := hne
  have hW : IsOpen (U ∩ R ⁻¹' O) := hR.isOpen_inter_preimage hU hO
  let g : (ι → ℝ) → A := fun z ↦ if h : r (R z) ∈ A then ⟨r (R z), h⟩ else ⟨a₀, ha₀⟩
  have hg : ∀ z, r (R z) ∈ A → (g z : X) = r (R z) := fun z h ↦
    congrArg Subtype.val (dif_pos h)
  have hgc : ContinuousOn g (U ∩ R ⁻¹' O) := by
    refine IsEmbedding.subtypeVal.isInducing.continuousOn_iff.2 ?_
    have c : ContinuousOn (fun z ↦ r (R z)) (U ∩ R ⁻¹' O) :=
      hr.comp (hR.mono inter_subset_left) fun z hz ↦ hz.2
    exact c.congr fun z hz ↦ hg z (hrA hz.2)
  have hec : Continuous fun a : A ↦ e (a : X) := e.continuous.comp continuous_subtype_val
  refine ⟨ι, inferInstance, ⟨_, hec⟩, U ∩ R ⁻¹' O, g, hW, hgc, fun a ↦ ?_⟩
  have h1 : R (e (a : X)) = a := (he a).2
  have h2 : r (R (e (a : X))) = a := by
    rw [h1]
    exact hr1 a a.2
  have h3 : R (e (a : X)) ∈ O := by
    rw [h1]
    exact hAO a.2
  have h4 : r (R (e (a : X))) ∈ A := by
    rw [h2]
    exact a.2
  exact ⟨⟨(he a).1, h3⟩, Subtype.ext ((hg _ h4).trans h2)⟩

/-- A neighbourhood retract of a locally path connected space is locally path connected. -/
theorem IsNbhdRetract.locallyPathConnectedSpace [LocallyPathConnectedSpace X]
    (hA : IsNbhdRetract A) : LocallyPathConnectedSpace A := by
  obtain ⟨O, r, hO, hAO, hr, hrA, hr1⟩ := hA
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  have c : Continuous fun x : O ↦ (⟨r x, hrA x.2⟩ : A) :=
    (continuousOn_iff_continuous_restrict.1 hr).subtype_mk _
  have d : Continuous fun a : A ↦ (⟨a, hAO a.2⟩ : O) := continuous_subtype_val.subtype_mk _
  have h : IsQuotientMap fun x : O ↦ (⟨r x, hrA x.2⟩ : A) :=
    IsQuotientMap.of_inverse d c fun a ↦ Subtype.ext (hr1 a a.2)
  exact h.locallyPathConnectedSpace

end Retract

/-- **Two maps that differ only on a piece.**  Let `X` be compact, locally path connected and a
neighbourhood retract of some `ℝ^ι`, and let `X = P ∪ Q` with closed sets `P` and `Q`.  Let `Q` be
path connected and a neighbourhood retract of `X`, and let `P ∩ Q` be connected, contain `x₀`, and
be a neighbourhood retract of `Q`.  Let `q` be a surjective covering map from a weakly contractible
space to `Z`.  Two maps from `X` to `Z` that agree on `P` and make all loops of `Q` at `x₀`
contractible are homotopic relative to `P`. -/
theorem homotopicRel_of_retract_piece {X T Z : Type*} [TopologicalSpace X] [TopologicalSpace T]
    [TopologicalSpace Z] [CompactSpace X] [LocallyPathConnectedSpace X] (hX : IsEuclideanRetract X)
    {q : T → Z} (hq : IsCoveringMap q) (hq' : Function.Surjective q)
    (hT : WeaklyContractible (univ : Set T)) {P Q : Set X} (hP : IsClosed P) (hQ : IsClosed Q)
    (hPQ : P ∪ Q = univ) (hQr : IsNbhdRetract Q) (hQc : IsPathConnected Q)
    (hB : IsNbhdRetract {y : Q | (y : X) ∈ P}) (hBc : IsPreconnected {y : Q | (y : X) ∈ P})
    {x₀ : Q} (hx₀ : (x₀ : X) ∈ P) (f₀ f₁ : C(X, Z)) (h : ∀ x ∈ P, f₀ x = f₁ x)
    (h0 : ∀ γ : Path x₀ x₀,
      (γ.map (f₀.restrict Q).continuous).Homotopic (Path.refl (f₀.restrict Q x₀)))
    (h1 : ∀ γ : Path x₀ x₀,
      (γ.map (f₁.restrict Q).continuous).Homotopic (Path.refl (f₁.restrict Q x₀))) :
    f₀.HomotopicRel f₁ P := by
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ.isCompact
  have : PathConnectedSpace Q := isPathConnected_iff_pathConnectedSpace.1 hQc
  have : LocallyPathConnectedSpace Q := hQr.locallyPathConnectedSpace
  exact homotopicRel_of_pieces hP hQ hPQ f₀ f₁ h (homotopicRel_of_loops
    (hQr.isEuclideanRetract hX ⟨x₀, x₀.2⟩) hq hq' hT (hP.preimage continuous_subtype_val) hB hBc
    hx₀ (f₀.restrict Q) (f₁.restrict Q) (fun y hy ↦ h y hy) h0 h1)

end GroupApproximation.Aspherical
