/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.LocalChart
public import AsphericalHopfQuestion.Aspherical.ReflectionManifold

/-!
# Corner coordinates at a point

Let `F j` be subsets of a space `X`, the mirrors. `CornerAt n F x` says that near `x` the space `X` is a corner of `ℝ^n`, and
that the mirrors are its walls (`CornerChart`). This is the hypothesis of the reflection theorem (`davis_manifold`), at one
point.

* `CornerAt.of_chart`: corner coordinates go over along a chart that matches the mirrors. So they stay when another piece of
  the space is exchanged.
* `CornerAt.of_inside`: a chart to `ℝ^n` that meets no mirror gives corner coordinates without walls.
* `CornerAt.of_half`: suppose that `X` lies in a larger space `Y` that has coordinates `(a, o)`, `a : L → ℝ`, near the point,
  that `X` is the part where all `a r ≥ 0`, and that the mirrors are the sets `a r = 0`. Then `X` has corner coordinates.
-/

@[expose] public noncomputable section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology

/-- Near `x` the space is a corner of `ℝ^n`, and the walls of the corner are the mirrors `F j`. -/
def CornerAt (n : ℕ) {X J : Type} [TopologicalSpace X] (F : J → Set X) (x : X) : Prop :=
  ∃ (s : Set J) (O : Type) (_ : TopologicalSpace O) (c : CornerChart F s O), x ∈ c.source ∧
    ∀ z : (s → ℝ) × O, ∃ e : OpenPartialHomeomorph ((s → ℝ) × O) (EuclideanSpace ℝ (Fin n)), z ∈ e.source

/-! ## Three homeomorphisms -/

/-- A condition on the second coordinate only. -/
def sndHomeo (P : Type*) {Z : Type*} [TopologicalSpace P] [TopologicalSpace Z] (K : Set Z) :
    ↥{q : P × Z | q.2 ∈ K} ≃ₜ P × K where
  toFun q := (q.1.1, ⟨q.1.2, q.2⟩)
  invFun q := ⟨(q.1, q.2.1), q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtypeVal).prodMk
    ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

/-- Put the coordinate in the middle first. -/
def middleFirst (P A O : Type*) [TopologicalSpace P] [TopologicalSpace A] [TopologicalSpace O] :
    P × (A × O) ≃ₜ A × (P × O) where
  toFun q := (q.2.1, (q.1, q.2.2))
  invFun q := (q.2.1, (q.1, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  continuous_invFun := (continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd))

/-- Coordinates `(a, o)` of `Y` give coordinates `(a, (p, o))` of `P × Y`. -/
theorem exists_prod_left (P : Type*) {Y A O : Type*} [TopologicalSpace P] [TopologicalSpace Y] [TopologicalSpace A]
    [TopologicalSpace O] (E : OpenPartialHomeomorph Y (A × O)) :
    ∃ E' : OpenPartialHomeomorph (P × Y) (A × (P × O)), (∀ q, q ∈ E'.source ↔ q.2 ∈ E.source) ∧
      ∀ q, (E' q).1 = (E q.2).1 := by
  refine ⟨((OpenPartialHomeomorph.refl P).prod E).trans (middleFirst P A O).toOpenPartialHomeomorph,
    fun q => ?_, fun _ => rfl⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨fun h => h.1.2, fun h => ⟨⟨mem_univ _, h⟩, mem_univ _⟩⟩

/-! ## Corner coordinates -/

namespace CornerAt

variable {n : ℕ} {X Y J : Type} [TopologicalSpace X] [TopologicalSpace Y] {F : J → Set X}

/-- **Corner coordinates go over along a chart** that matches the mirrors. -/
theorem of_chart {F' : J → Set Y} (e : OpenPartialHomeomorph X Y) (h : ∀ x ∈ e.source, ∀ j, x ∈ F j ↔ e x ∈ F' j)
    {x : X} (hx : x ∈ e.source) (hc : CornerAt n F' (e x)) : CornerAt n F x := by
  obtain ⟨s, O, tO, c, hxc, hO⟩ := hc
  obtain ⟨N, hN, hNe⟩ := continuousOn_iff'.1 c.continuousOn_invFun e.target e.open_target
  have h1 : ∀ x ∈ e.source ∩ e ⁻¹' c.source, e x ∈ c.source := fun _ hx => hx.2
  refine ⟨s, O, tO,
    { toFun := fun x => c.toFun (e x)
      invFun := fun p => e.symm (c.invFun p)
      source := e.source ∩ e ⁻¹' c.source
      target := c.target ∩ c.invFun ⁻¹' e.target
      map_source' := fun x hx => ⟨c.map_source' (h1 x hx), ?_⟩
      map_target' := fun p hp => ⟨e.map_target hp.2, ?_⟩
      left_inv' := fun x hx => ?_
      right_inv' := fun p hp => ?_
      continuousOn_toFun := c.continuousOn_toFun.comp (e.continuousOn.mono inter_subset_left) h1
      continuousOn_invFun :=
        e.continuousOn_symm.comp (c.continuousOn_invFun.mono inter_subset_left) fun _ hp => hp.2
      open_source := e.isOpen_inter_preimage c.open_source
      domain := c.domain ∩ N
      open_domain := c.open_domain.inter hN
      target_eq := ?_
      mem_iff := fun x hx r => (h x hx.1 r).trans (c.mem_iff (e x) (h1 x hx) r)
      notMem := fun x hx j hj hu => c.notMem (e x) (h1 x hx) j hj ((h x hx.1 j).1 hu) }, ⟨hx, hxc⟩, hO⟩
  · show c.invFun (c.toFun (e x)) ∈ e.target
    rw [c.left_inv' (h1 x hx)]
    exact e.map_source hx.1
  · have h2 : c.invFun p ∈ e.target := hp.2
    show e (e.symm (c.invFun p)) ∈ c.source
    rw [e.right_inv h2]
    exact c.map_target' hp.1
  · show e.symm (c.invFun (c.toFun (e x))) = x
    rw [c.left_inv' (h1 x hx)]
    exact e.left_inv hx.1
  · have h2 : c.invFun p ∈ e.target := hp.2
    show c.toFun (e (e.symm (c.invFun p))) = p
    rw [e.right_inv h2]
    exact c.right_inv' hp.1
  · calc c.target ∩ c.invFun ⁻¹' e.target = N ∩ c.target := (inter_comm _ _).trans hNe
      _ = (c.domain ∩ N) ∩ {p : (s → ℝ) × O | ∀ r, 0 ≤ p.1 r} := by
          rw [c.target_eq, ← inter_assoc, inter_comm N]

/-- **A chart that meets no mirror** gives corner coordinates without walls. -/
theorem of_inside (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))) (h : ∀ x ∈ e.source, ∀ j, x ∉ F j) {x : X}
    (hx : x ∈ e.source) : CornerAt n F x := by
  have no : ∀ r : (∅ : Set J), False := fun r => notMem_empty _ r.2
  refine ⟨∅, EuclideanSpace ℝ (Fin n), inferInstance,
    { toFun := fun x => (0, e x)
      invFun := fun p => e.symm p.2
      source := e.source
      target := {p | p.2 ∈ e.target}
      map_source' := fun _ hx => e.map_source hx
      map_target' := fun _ hp => e.map_target hp
      left_inv' := fun _ hx => e.left_inv hx
      right_inv' := fun _ hp => Prod.ext (funext fun r => (no r).elim) (e.right_inv hp)
      continuousOn_toFun := continuousOn_const.prodMk e.continuousOn
      continuousOn_invFun := e.continuousOn_symm.comp continuous_snd.continuousOn fun _ hp => hp
      open_source := e.open_source
      domain := {p | p.2 ∈ e.target}
      open_domain := e.open_target.preimage continuous_snd
      target_eq := Set.ext fun _ => ⟨fun hp => ⟨hp, fun r => (no r).elim⟩, fun hp => hp.1⟩
      mem_iff := fun _ _ r => (no r).elim
      notMem := fun x hx j _ => h x hx j }, hx, fun z => ?_⟩
  exact ⟨(Homeomorph.uniqueProd ((∅ : Set J) → ℝ) (EuclideanSpace ℝ (Fin n))).toOpenPartialHomeomorph, mem_univ z⟩

/-- **Corner coordinates from coordinates beyond the walls.** Let `X` lie in `Y` by `i`, and let `E` be coordinates `(a, o)`
of `Y` in which `X` is the part `a ≥ 0` and the mirrors are the sets `a r = 0`. The walls are numbered by `L`. -/
theorem of_half {L O : Type} [TopologicalSpace O] {i : X → Y} (hi : IsEmbedding i)
    (E : OpenPartialHomeomorph Y ((L → ℝ) × O)) {κ : L → J} (hκ : Function.Injective κ)
    (hX : ∀ y ∈ E.source, y ∈ range i ↔ ∀ r, 0 ≤ (E y).1 r)
    (hF : ∀ x, i x ∈ E.source → ∀ r, x ∈ F (κ r) ↔ (E (i x)).1 r = 0)
    (hF' : ∀ x, i x ∈ E.source → ∀ j, x ∈ F j → ∃ r, κ r = j)
    (hO : ∀ o : O, ∃ e : OpenPartialHomeomorph ((L → ℝ) × O) (EuclideanSpace ℝ (Fin n)),
      ((0 : L → ℝ), o) ∈ e.source) {x : X} (hx : i x ∈ E.source) : CornerAt n F x := by
  -- number the walls by the range of `κ`
  obtain ⟨R, hR⟩ : ∃ R : (range κ → ℝ) ≃ₜ (L → ℝ), ∀ a r, R a r = a ⟨κ r, mem_range_self r⟩ :=
    ⟨{ toFun := fun a r => a ⟨κ r, mem_range_self r⟩
       invFun := fun b r => b ((Equiv.ofInjective κ hκ).symm r)
       left_inv := fun a => funext fun r => congrArg a (Subtype.ext (Equiv.apply_ofInjective_symm hκ r))
       right_inv := fun b => funext fun r => congrArg b (Equiv.ofInjective_symm_apply hκ r)
       continuous_toFun := continuous_pi fun _ => continuous_apply _
       continuous_invFun := continuous_pi fun _ => continuous_apply _ }, fun _ _ => rfl⟩
  have hb : ∀ (b : L → ℝ) (l : L), R.symm b ⟨κ l, mem_range_self l⟩ = b l := fun b l =>
    (hR (R.symm b) l).symm.trans (congrFun (R.apply_symm_apply b) l)
  -- the way back from `Y` to `X`
  haveI : Nonempty X := ⟨x⟩
  obtain ⟨g, hg⟩ : ∃ g : Y → X, ∀ y, y ∈ range i → i (g y) = y :=
    ⟨Function.invFun i, fun _ h => Function.invFun_eq h⟩
  obtain ⟨T, hT, hTc⟩ : ∃ T : (range κ → ℝ) × O → (L → ℝ) × O, (∀ p, T p = (R p.1, p.2)) ∧ Continuous T :=
    ⟨fun p => (R p.1, p.2), fun _ => rfl, (R.continuous.comp continuous_fst).prodMk continuous_snd⟩
  have key : ∀ p, T p ∈ E.target → (∀ r, 0 ≤ p.1 r) → i (g (E.symm (T p))) = E.symm (T p) := by
    intro p h1 h2
    refine hg _ ((hX _ (E.map_target h1)).2 fun r => ?_)
    rw [E.right_inv h1, hT p]
    show 0 ≤ R p.1 r
    rw [hR]
    exact h2 _
  have key' : ∀ y, T (R.symm (E y).1, (E y).2) = E y := fun y =>
    (hT _).trans (Prod.ext (R.apply_symm_apply _) rfl)
  have h0 : ∀ x', i x' ∈ E.source → ∀ r, 0 ≤ R.symm (E (i x')).1 r := by
    rintro x' h ⟨_, l, rfl⟩
    rw [hb]
    exact (hX _ h).1 (mem_range_self x') l
  have hE : ContinuousOn (fun x' => E (i x')) (i ⁻¹' E.source) :=
    E.continuousOn.comp hi.continuous.continuousOn fun _ h => h
  refine ⟨range κ, O, inferInstance,
    { toFun := fun x' => (R.symm (E (i x')).1, (E (i x')).2)
      invFun := fun p => g (E.symm (T p))
      source := i ⁻¹' E.source
      target := {p | T p ∈ E.target ∧ ∀ r, 0 ≤ p.1 r}
      map_source' := fun x' h => ⟨?_, h0 x' h⟩
      map_target' := fun p hp => ?_
      left_inv' := fun x' h => hi.injective ?_
      right_inv' := fun p hp => ?_
      continuousOn_toFun := (R.symm.continuous.comp_continuousOn (continuous_fst.comp_continuousOn hE)).prodMk
        (continuous_snd.comp_continuousOn hE)
      continuousOn_invFun := ?_
      open_source := E.open_source.preimage hi.continuous
      domain := {p | T p ∈ E.target}
      open_domain := E.open_target.preimage hTc
      target_eq := rfl
      mem_iff := ?_
      notMem := fun x' h j hj h' => hj (hF' x' h j h') }, hx, fun z => ?_⟩
  · show T (R.symm (E (i x')).1, (E (i x')).2) ∈ E.target
    rw [key']
    exact E.map_source h
  · show i (g (E.symm (T p))) ∈ E.source
    rw [key p hp.1 hp.2]
    exact E.map_target hp.1
  · have h1 : T (R.symm (E (i x')).1, (E (i x')).2) ∈ E.target := by
      rw [key']
      exact E.map_source h
    show i (g (E.symm (T (R.symm (E (i x')).1, (E (i x')).2)))) = i x'
    rw [key _ h1 (h0 x' h), key']
    exact E.left_inv h
  · show (R.symm (E (i (g (E.symm (T p))))).1, (E (i (g (E.symm (T p))))).2) = p
    rw [key p hp.1 hp.2, E.right_inv hp.1, hT p]
    exact Prod.ext (R.symm_apply_apply _) rfl
  · refine hi.toIsInducing.continuousOn_iff.2 ?_
    have h1 : ContinuousOn (fun p => E.symm (T p)) {p | T p ∈ E.target ∧ ∀ r, 0 ≤ p.1 r} :=
      E.continuousOn_symm.comp hTc.continuousOn fun _ hp => hp.1
    exact h1.congr fun p hp => key p hp.1 hp.2
  · rintro x' h ⟨_, l, rfl⟩
    show x' ∈ F (κ l) ↔ R.symm (E (i x')).1 ⟨κ l, mem_range_self l⟩ = 0
    rw [hb]
    exact hF x' h l
  · obtain ⟨e, he⟩ := hO z.2
    refine ⟨((R.trans (Homeomorph.addRight (-(R z.1)))).prodCongr
      (Homeomorph.refl O)).toOpenPartialHomeomorph.trans e, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨mem_univ _, ?_⟩
    show (R z.1 + -(R z.1), z.2) ∈ e.source
    rw [add_neg_cancel]
    exact he

end CornerAt

end AsphericalHopfQuestion.Aspherical
