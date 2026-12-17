/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Construction.Degree
public import AsphericalHopfQuestion.Construction.Filling
public import AsphericalHopfQuestion.Construction.Loops
public import AsphericalHopfQuestion.Construction.StepSpace
public import AsphericalHopfQuestion.Construction.Transport
public import AsphericalHopfQuestion.Topology.Paths
public import AsphericalHopfQuestion.Construction.ZeroUnion
public import AsphericalHopfQuestion.Aspherical.CornerAt
public import AsphericalHopfQuestion.Aspherical.Davis
public import AsphericalHopfQuestion.Aspherical.OntoAnswer
public import AsphericalHopfQuestion.ManifoldDegree.TopClass

/-!
# From a space with mirrors and a self-map to a closed aspherical manifold

Let `W` be a compact Hausdorff space with corners, of dimension `n ≥ 2`, and let the mirrors `F j` be its
walls.  There are finitely many of them.  Let `f` be a self-map of `W` that maps every mirror into itself,
that forgets a loop, and that is a homeomorphism over some nonempty open set `U` that meets no mirror.  Then `f` gives a self-map of the reflected space.

* `Reflected.existsUnique_map`: over the points of `U` with all signs positive it is one to one.
* `Reflected.killsLoop_map`: it forgets a loop, because `W` is a retract of the reflected space.
* `ontoAnswerIn_of_mirrors`: suppose that the mirrors and their lifts to a weakly contractible covering of `W`
  are as in Davis' theorem, and that the top homology of the reflected space is not zero.  Then the
  reflected space is a closed orientable aspherical manifold, and the square of the self-map has degree one
  and is onto, but not injective, on the fundamental group.

Nothing here says that such a `W` exists.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory CategoryTheory.Limits Set Topology
open AsphericalHopfQuestion.Construction AsphericalHopfQuestion.ManifoldDegree

noncomputable section

section Map

variable {W J : Type} [TopologicalSpace W] {F : J → Set W} {f : C(W, W)}

/-- The self-map of the reflected space, as a continuous map. -/
def Reflected.mapC (f : C(W, W)) (hf : ∀ j, MapsTo f (F j) (F j)) : C(Reflected F, Reflected F) :=
  ⟨Reflected.map f hf, Reflected.continuous_map f.continuous hf⟩

/-- The points over `U` with all signs positive. -/
def Reflected.sheet (F : J → Set W) (U : Set W) : Set (Reflected F) :=
  {z | z.1.1 ∈ U ∧ ∀ j, 0 < z.1.2 j}

theorem Reflected.isOpen_sheet [Finite J] {U : Set W} (hU : IsOpen U) :
    IsOpen (Reflected.sheet F U) := by
  have e : Reflected.sheet F U =
      {z : Reflected F | z.1.1 ∈ U} ∩ ⋂ j, {z : Reflected F | 0 < z.1.2 j} := by
    ext z
    exact ⟨fun h ↦ ⟨h.1, mem_iInter.2 h.2⟩, fun h ↦ ⟨h.1, mem_iInter.1 h.2⟩⟩
  rw [e]
  exact (hU.preimage (continuous_fst.comp continuous_subtypeVal)).inter
    (isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const
      ((continuous_apply j).comp (continuous_snd.comp continuous_subtypeVal)))

/-- **Over the sheet the self-map is one to one**, if `f` is one to one over `U`. -/
theorem Reflected.existsUnique_map (hf : ∀ j, MapsTo f (F j) (F j)) {U : Set W}
    (hU : ∀ u ∈ U, ∃! x, f x = u) (hUF : ∀ j, ∀ u ∈ U, u ∉ F j) :
    ∀ z ∈ Reflected.sheet F U, ∃! m, Reflected.mapC f hf m = z := by
  intro z hz
  obtain ⟨x, hx, hx'⟩ := hU z.1.1 hz.1
  have hs : ∀ j, |z.1.2 j| = 1 := fun j ↦ (z.2 j).resolve_left fun h ↦ hUF j _ hz.1 h.1
  refine ⟨⟨(x, z.1.2), fun j ↦ Or.inr (hs j)⟩, Subtype.ext (Prod.ext hx rfl), fun m hm ↦ ?_⟩
  have hm' : Reflected.mapC f hf m = z := hm
  have h1 : f m.1.1 = z.1.1 := congrArg (fun q : Reflected F ↦ q.1.1) hm'
  have h2' := congrArg (fun q : Reflected F ↦ q.1.2) hm'
  have h2 : m.1.2 = z.1.2 := h2'
  exact Subtype.ext (Prod.ext (hx' _ h1) h2)

/-- **The self-map of the reflected space forgets a loop**, if `f` does. -/
theorem Reflected.killsLoop_map (hf : ∀ j, MapsTo f (F j) (F j)) {x : W} (l : Path x x)
    (hl : ¬ l.Homotopic (Path.refl x)) (hfl : (l.map f.continuous).Homotopic (Path.refl (f x))) :
    KillsLoop (Reflected.mapC f hf) := by
  let b : C(W, Reflected F) := ⟨Reflected.base F, Reflected.continuous_base⟩
  let r : C(Reflected F, W) := ⟨Reflected.retract, Reflected.continuous_retract⟩
  refine killsLoop_of_path (l.map b.continuous) (fun h ↦ hl ?_) ?_
  · exact h.map r
  · exact hfl.map b

end Map

/-- **A space with mirrors and a self-map gives a closed aspherical manifold with a self-map of degree one
that is onto, but not injective, on the fundamental group.**

`W` is compact and Hausdorff, there are finitely many mirrors `F j`, and `n ≥ 2`.
* `hF`, `hcorner`: the mirrors are closed, and they are the walls of corner coordinates of `ℝ^n`.
* `hp`, `hZ`, `hne`, `hord`, `hlift`: the hypotheses of Davis' theorem (`davis_manifold`).
* `htop`: the top homology of the reflected space is not zero.
* `hf`, `hloop`, `hsheet`: `f` keeps the mirrors, forgets a loop, and is a homeomorphism over a nonempty
  open set that meets no mirror. -/
theorem ontoAnswerIn_of_mirrors {n : ℕ} (hn : 2 ≤ n) {W Z J : Type} [TopologicalSpace W] [TopologicalSpace Z]
    [CompactSpace W] [T2Space W] [Finite J] [PartialOrder J] {F : J → Set W} (hF : ∀ j, IsClosed (F j))
    (hcorner : ∀ x, CornerAt n F x) {p : Z → W} (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hZ : WeaklyContractible (univ : Set Z)) (hne : ∀ j, (F j).Nonempty)
    (hord : ∀ i j x, x ∈ F i → x ∈ F j → i ≤ j ∨ j ≤ i)
    (hlift : ∀ (j : J) (s : Finset J), (∀ i ∈ s, i ≤ j) → (∀ i ∈ s, ∀ i' ∈ s, i ≤ i' ∨ i' ≤ i) →
      ∀ x, p x ∈ F j →
        WeaklyContractible {z | z ∈ connectedComponentIn (p ⁻¹' F j) x ∧ ∀ i ∈ s, p z ∈ F i})
    (htop : ¬ IsZero (Homology n (Reflected F))) (f : C(W, W)) (hf : ∀ j, MapsTo f (F j) (F j))
    (hloop : ∃ (x : W) (l : Path x x), ¬ l.Homotopic (Path.refl x) ∧
      (l.map f.continuous).Homotopic (Path.refl (f x)))
    (hsheet : ∃ U : Set W, IsOpen U ∧ U.Nonempty ∧ (∀ j, ∀ x ∈ U, x ∉ F j) ∧
      ∃ e : ↥(f ⁻¹' U) ≃ₜ ↥U, ∀ x, (e x : W) = f x) : OntoAnswerIn n := by
  obtain ⟨⟨h1, h2, ⟨h3⟩⟩, h4, h5⟩ := davis_manifold (H := EuclideanSpace ℝ (Fin n)) hp hps hZ hF hcorner
    hne hord hlift
  have h6 : ConnectedSpace (Reflected F) := inferInstance
  obtain ⟨x, l, hl, hfl⟩ := hloop
  obtain ⟨U, hU, ⟨u, hu⟩, hUF, e, he⟩ := hsheet
  -- over `U` every point has exactly one preimage
  have hU1 : ∀ u ∈ U, ∃! x, f x = u := by
    intro u hu
    refine ⟨(e.symm ⟨u, hu⟩).1, ?_, fun y hy ↦ ?_⟩
    · show f (e.symm ⟨u, hu⟩).1 = u
      rw [← he, e.apply_symm_apply]
    · have hy' : y ∈ f ⁻¹' U := by
        show f y ∈ U
        rw [hy]
        exact hu
      have h7 : e ⟨y, hy'⟩ = ⟨u, hu⟩ := Subtype.ext ((he ⟨y, hy'⟩).trans hy)
      rw [← h7, e.symm_apply_apply]
  have hS := Reflected.existsUnique_map hf hU1 hUF
  have hSne : (Reflected.sheet F U).Nonempty := ⟨Reflected.base F u, hu, fun _ ↦ one_pos⟩
  have hons := surjective_map_of_coversOnce hn htop (Reflected.isOpen_sheet hU) hSne hS
  have hkill : KillsLoop ((Reflected.mapC f hf).comp (Reflected.mapC f hf)) :=
    (Reflected.killsLoop_map hf l hl hfl).comp_left _
  exact ⟨Reflected F, inferInstance, (Reflected.mapC f hf).comp (Reflected.mapC f hf),
    { compact := h1
      hausdorff := h2
      connected := h6
      charts := ⟨h3⟩
      orientable := (isZero_or_nonempty_iso_int (M := Reflected F) hn).resolve_left htop },
    ⟨h6, h5⟩,
    { degree := hasDegreeOne_comp_self hn (Reflected.isOpen_sheet hU) hSne hS
      notInjective := hkill.exists_not_injective
      notEquivalence := hkill.not_isHomotopyEquivalence },
    fun z ↦ surjective_map_comp (hons z) (hons _)⟩

end

end AsphericalHopfQuestion.Aspherical
