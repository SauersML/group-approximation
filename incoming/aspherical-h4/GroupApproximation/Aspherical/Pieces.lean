import GroupApproximation.Aspherical.NbhdExtensor
import GroupApproximation.Aspherical.RelHomotopy

/-!
# Changing a map on one piece of a space

Let `X` be the union of two closed sets `P` and `Q`, and let `f₀` and `f₁` be two maps from `X` to
`Z` that agree on `P`.

* `homotopicRel_of_pieces`: if the restrictions to `Q` are homotopic relative to `P ∩ Q`, then `f₀`
  and `f₁` are homotopic relative to `P`.
* `homotopicRel_of_manifold_piece`: this is so if `Q` is a compact path connected manifold with
  boundary, `P ∩ Q` is given by the equation `x 0 = 0` in charts of `Q` around its points and is
  connected and not empty, there is a surjective covering map from a weakly contractible space to
  `Z`, and both maps make all loops of `Q` contractible.

Mathlib's `boundary` is not used; see `NbhdExtensor.lean`.  By the invariance of the boundary, which
is not proved here, `P ∩ Q` is one component of the boundary of `Q`.  There may be others, outside
`P`.
-/

namespace GroupApproximation.Aspherical

open Set Topology
open scoped unitInterval

/-- A homotopy on the piece `Q` that is fixed on `P ∩ Q` is continued by the constant homotopy on
`P`. -/
theorem homotopicRel_of_pieces {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {P Q : Set X}
    (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : P ∪ Q = univ) (f₀ f₁ : C(X, Z))
    (h : ∀ x ∈ P, f₀ x = f₁ x)
    (hr : (f₀.restrict Q).HomotopicRel (f₁.restrict Q) {y : Q | (y : X) ∈ P}) :
    f₀.HomotopicRel f₁ P := by
  classical
  obtain ⟨F⟩ := hr
  have cF : Continuous F := F.continuous_toFun
  let G : I × X → Z := fun p ↦ if hp : p.2 ∈ Q then F (p.1, ⟨p.2, hp⟩) else f₀ p.2
  have GQ : ∀ (p : I × X) (hp : p.2 ∈ Q), G p = F (p.1, ⟨p.2, hp⟩) := fun p hp ↦ dif_pos hp
  have GP : ∀ p : I × X, p.2 ∈ P → G p = f₀ p.2 := by
    intro p hp
    by_cases hq : p.2 ∈ Q
    · have h1 : F (p.1, ⟨p.2, hq⟩) = f₀.restrict Q ⟨p.2, hq⟩ := F.eq_fst p.1 hp
      exact (GQ p hq).trans h1
    · exact dif_neg hq
  have cP : ContinuousOn G (Prod.snd ⁻¹' P) :=
    (f₀.continuous.comp continuous_snd).continuousOn.congr GP
  have cQ : ContinuousOn G (Prod.snd ⁻¹' Q) := by
    refine continuousOn_iff_continuous_restrict.2 ?_
    have c1 : Continuous fun p : (Prod.snd ⁻¹' Q : Set (I × X)) ↦ (⟨p.1.2, p.2⟩ : Q) :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have c2 : Continuous fun p : (Prod.snd ⁻¹' Q : Set (I × X)) ↦ F (p.1.1, ⟨p.1.2, p.2⟩) :=
      cF.comp ((continuous_fst.comp continuous_subtype_val).prodMk c1)
    exact c2.congr fun p ↦ (GQ p.1 p.2).symm
  have hG : Continuous G := by
    refine continuousOn_univ.1 ?_
    have e : (Prod.snd ⁻¹' P ∪ Prod.snd ⁻¹' Q : Set (I × X)) = univ := by
      rw [← preimage_union, hPQ, preimage_univ]
    rw [← e]
    exact cP.union_of_isClosed cQ (hP.preimage continuous_snd) (hQ.preimage continuous_snd)
  have hx : ∀ x, x ∈ P ∨ x ∈ Q := fun x ↦ by
    have h1 : x ∈ P ∪ Q := by
      rw [hPQ]
      exact mem_univ x
    exact h1
  have G0 : ∀ x, G (0, x) = f₀ x := by
    intro x
    rcases hx x with h1 | h1
    · exact GP (0, x) h1
    · exact (GQ (0, x) h1).trans (F.map_zero_left ⟨x, h1⟩)
  have G1 : ∀ x, G (1, x) = f₁ x := by
    intro x
    rcases hx x with h1 | h1
    · exact (GP (1, x) h1).trans (h x h1)
    · exact (GQ (1, x) h1).trans (F.map_one_left ⟨x, h1⟩)
  exact ⟨{
    toFun := G
    continuous_toFun := hG
    map_zero_left := G0
    map_one_left := G1
    prop' := fun t x h1 ↦ GP (t, x) h1 }⟩

/-- **Two maps that differ only on a manifold piece.**  Let `X = P ∪ Q`, where `Q` is a compact path
connected manifold with boundary.  Let `P ∩ Q` be connected, contain `x₀`, and be given by the
equation `x 0 = 0` in charts of `Q` around its points (`hB`).  Let `q` be a surjective covering map
from a weakly contractible space to `Z`.  Two maps from `X` to `Z` that agree on `P` and make all
loops of `Q` at `x₀` contractible are homotopic relative to `P`. -/
theorem homotopicRel_of_manifold_piece {X T Z : Type*} [TopologicalSpace X] [TopologicalSpace T]
    [TopologicalSpace Z] {q : T → Z} (hq : IsCoveringMap q) (hq' : Function.Surjective q)
    (hT : WeaklyContractible (univ : Set T)) {P Q : Set X} (hP : IsClosed P) (hQ : IsClosed Q)
    (hPQ : P ∪ Q = univ) [CompactSpace Q] [T2Space Q] [PathConnectedSpace Q] {n : ℕ} [NeZero n]
    [ChartedSpace (EuclideanHalfSpace n) Q]
    (hB : ∀ b : Q, (b : X) ∈ P → ∃ φ : OpenPartialHomeomorph Q (EuclideanHalfSpace n),
      b ∈ φ.source ∧ ∀ y ∈ φ.source, (y : X) ∈ P ↔ (φ y).1 0 = 0)
    (hBc : IsPreconnected {y : Q | (y : X) ∈ P}) {x₀ : Q} (hx₀ : (x₀ : X) ∈ P) (f₀ f₁ : C(X, Z))
    (h : ∀ x ∈ P, f₀ x = f₁ x)
    (h0 : ∀ γ : Path x₀ x₀,
      (γ.map (f₀.restrict Q).continuous).Homotopic (Path.refl (f₀.restrict Q x₀)))
    (h1 : ∀ γ : Path x₀ x₀,
      (γ.map (f₁.restrict Q).continuous).Homotopic (Path.refl (f₁.restrict Q x₀))) :
    f₀.HomotopicRel f₁ P := by
  have : LocallyPathConnectedSpace Q :=
    ChartedSpace.locallyPathConnectedSpace (H := EuclideanHalfSpace n) (M := Q)
  have : Nonempty Q := ⟨x₀⟩
  have hD : IsClosed {y : Q | (y : X) ∈ P} := hP.preimage continuous_subtype_val
  have hQ' : IsEuclideanRetract Q :=
    isEuclideanRetract_of_chartedSpace (modelWithCornersEuclideanHalfSpace n)
  exact homotopicRel_of_pieces hP hQ hPQ f₀ f₁ h (homotopicRel_of_loops hQ' hq hq' hT hD
    (isNbhdRetract_boundary hD hB) hBc hx₀ (f₀.restrict Q) (f₁.restrict Q)
    (fun y hy ↦ h y hy) h0 h1)

end GroupApproximation.Aspherical
