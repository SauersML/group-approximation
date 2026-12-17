/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Lifts
public import AsphericalHopfQuestion.Aspherical.ReflectionManifold

/-!
# Davis' reflection theorem

Let `W` be a space with finitely many closed subsets `F j`, the mirrors.  The reflected space
`Reflected F` consists of one copy of `W` for each choice of signs `J → {1, -1}`; two copies whose
signs differ at `j` only are joined by a collar `F j × [-1, 1]`.

* `davis_aspherical`: suppose that `W` has a weakly contractible covering space, that the set `J` is
  ordered and only comparable mirrors meet, and that each component of a lift of `F j` meets the lifts
  of the mirrors in a chain below `j` in a weakly contractible set.  Then the reflected space is path
  connected and its homotopy groups in degrees at least two vanish.
* `davis_manifold`: if moreover `W` is a compact manifold with corners whose faces are the mirrors,
  then the reflected space is a closed manifold.
* `davis_manifold_of_lifts`: the same without an order on the mirrors, with the hypotheses on the lifts
  as in `Reflection.lean`.  This is the general form.

The order is convenient for the mirrors that come from a triangulation of the boundary, one for each
simplex, but it is a restriction: the condition on the components contains that `F i` meets `F j` if
`i ≤ j`, so two mirrors meet if and only if they are comparable.  The right-angled pentagon has no such
order; `davis_manifold_of_lifts` applies to it.

The condition that the mirrors are locally path connected is automatic for a manifold with corners
(`locallyJoined_of_corners`).
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Metric Topology Filter

section Corners

variable {W J : Type*} [TopologicalSpace W] {F : J → Set W}

/-- A factor of a space with charts in a locally path connected space is locally path connected. -/
theorem locallyPathConnectedSpace_of_charts {s : Set J} {O H : Type*} [TopologicalSpace O]
    [TopologicalSpace H] [LocallyPathConnectedSpace H]
    (h : ∀ z : (s → ℝ) × O, ∃ e : OpenPartialHomeomorph ((s → ℝ) × O) H, z ∈ e.source) :
    LocallyPathConnectedSpace O := by
  obtain ⟨hc⟩ := nonempty_chartedSpace h
  haveI : LocallyPathConnectedSpace ((s → ℝ) × O) :=
    ChartedSpace.locallyPathConnectedSpace H ((s → ℝ) × O)
  have h1 : IsQuotientMap (Prod.snd : (s → ℝ) × O → O) :=
    isOpenMap_snd.isQuotientMap continuous_snd Prod.snd_surjective
  exact h1.locallyPathConnectedSpace

/-- The mirrors of a manifold with corners are locally path connected. -/
theorem locallyJoined_of_corners [Finite J]
    (h : ∀ x : W, ∃ (s : Set J) (O : Type) (_ : TopologicalSpace O) (c : CornerChart F s O),
      x ∈ c.source ∧ LocallyPathConnectedSpace O) (j : J) : LocallyJoined (F j) := by
  classical
  intro w hw U hU
  obtain ⟨s, O, _, c, hc, hO⟩ := h w
  haveI : Fintype s := Fintype.ofFinite s
  have hj : j ∈ s := by_contra fun hj => c.notMem w hc j hj hw
  -- the point in the chart
  obtain ⟨a, ha⟩ : ∃ a, a = (c.toFun w).1 := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, o = (c.toFun w).2 := ⟨_, rfl⟩
  have hao : c.toFun w = (a, o) := Prod.ext ha.symm ho.symm
  have ht : (a, o) ∈ c.target := by
    rw [← hao]
    exact c.map_source' hc
  have hinv : c.invFun (a, o) = w := by
    rw [← hao]
    exact c.left_inv' hc
  have ht' := ht
  rw [c.target_eq] at ht'
  have ha0 : a ⟨j, hj⟩ = 0 := by
    rw [ha]
    exact (c.mem_iff w hc ⟨j, hj⟩).1 hw
  -- a box around it that goes to `U`
  have h1 : c.invFun ⁻¹' U ∈ 𝓝[c.target] (a, o) := by
    have h2 : ContinuousWithinAt c.invFun c.target (a, o) := c.continuousOn_invFun (a, o) ht
    refine h2.preimage_mem_nhdsWithin ?_
    rw [hinv]
    exact hU
  obtain ⟨N, hN, hNU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
  have h3 : N ∩ c.domain ∈ 𝓝 (a, o) := inter_mem hN (c.open_domain.mem_nhds ht'.1)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 h3
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 hA
  obtain ⟨P, ⟨hP, hPc⟩, hPB⟩ := (path_connected_basis o).mem_iff.1 hB
  -- the part of the box in the mirror
  obtain ⟨K, hK⟩ : ∃ K : Set (s → ℝ), K = {b | b ∈ ball a ε ∧ (∀ r, 0 ≤ b r) ∧ b ⟨j, hj⟩ = 0} :=
    ⟨_, rfl⟩
  have haK : a ∈ K := by
    rw [hK]
    exact ⟨mem_ball_self hε, ht'.2, ha0⟩
  have hKconv : Convex ℝ K := by
    rw [hK]
    intro b hb b' hb' α β hα hβ hαβ
    refine ⟨convex_ball a ε hb.1 hb'.1 hα hβ hαβ, fun r => ?_, ?_⟩
    · show 0 ≤ α * b r + β * b' r
      exact add_nonneg (mul_nonneg hα (hb.2.1 r)) (mul_nonneg hβ (hb'.2.1 r))
    · show α * b ⟨j, hj⟩ + β * b' ⟨j, hj⟩ = 0
      rw [hb.2.2, hb'.2.2, mul_zero, mul_zero, add_zero]
  have hKc : IsPathConnected K := hKconv.isPathConnected ⟨a, haK⟩
  have hbox : ∀ z ∈ K ×ˢ P, z ∈ N ∧ z ∈ c.target := by
    intro z hz
    have hz1 := hz.1
    rw [hK] at hz1
    have h4 : z ∈ N ∩ c.domain := hAB ⟨hεA hz1.1, hPB hz.2⟩
    refine ⟨h4.1, ?_⟩
    rw [c.target_eq]
    exact ⟨h4.2, hz1.2.1⟩
  refine ⟨c.source ∩ c.toFun ⁻¹' (ball a ε ×ˢ P), inter_mem (c.open_source.mem_nhds hc) ?_, ?_⟩
  · have h4 : ContinuousAt c.toFun w := c.continuousOn_toFun.continuousAt (c.open_source.mem_nhds hc)
    refine h4.preimage_mem_nhds ?_
    rw [hao]
    exact prod_mem_nhds (ball_mem_nhds a hε) hP
  · rintro w' ⟨hc', hw'1, hw'2⟩ hw'
    have h4 : c.toFun w' ∈ c.target := c.map_source' hc'
    rw [c.target_eq] at h4
    have h5 : (c.toFun w').1 ∈ K := by
      rw [hK]
      exact ⟨hw'1, h4.2, (c.mem_iff w' hc' ⟨j, hj⟩).1 hw'⟩
    have h6 : JoinedIn (K ×ˢ P) (a, o) ((c.toFun w').1, (c.toFun w').2) :=
      (hKc.joinedIn a haK _ h5).prod (hPc.joinedIn o (mem_of_mem_nhds hP) _ hw'2)
    have h7 := h6.map (f := c.invFun) (c.continuousOn_invFun.mono fun z hz =>
      (hbox z hz).2)
    have h8 : c.invFun ((c.toFun w').1, (c.toFun w').2) = w' := c.left_inv' hc'
    rw [hinv, h8] at h7
    refine h7.mono ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hzN, hzt⟩ := hbox z hz
    have hz1 := hz.1
    rw [hK] at hz1
    refine ⟨(c.mem_iff _ (c.map_target' hzt) ⟨j, hj⟩).2 ?_, hNU ⟨hzN, hzt⟩⟩
    exact (congrFun (congrArg Prod.fst (c.right_inv' hzt)) ⟨j, hj⟩).trans hz1.2.2

end Corners

section Davis

variable {W Z J : Type*} [TopologicalSpace W] [TopologicalSpace Z] {p : Z → W}

/-- **Davis' reflection theorem.**  Let `p : Z → W` be a covering map from a weakly contractible space.
Let the finitely many mirrors `F j` be locally path connected and not empty, and let `J` be ordered such
that only comparable mirrors meet.  Suppose that each component of the preimage of `F j` meets the
preimages of the mirrors in a chain below `j` in a weakly contractible set.  Then the reflected space
is path connected, and its homotopy groups in degrees at least two vanish.  The last hypothesis contains
that `F i` meets `F j` if `i ≤ j`. -/
theorem davis_aspherical [Finite J] [PartialOrder J] (hp : IsCoveringMap p)
    (hps : Function.Surjective p) (hZ : WeaklyContractible (univ : Set Z)) {F : J → Set W}
    (hloc : ∀ j, LocallyJoined (F j)) (hne : ∀ j, (F j).Nonempty)
    (hord : ∀ i j x, x ∈ F i → x ∈ F j → i ≤ j ∨ j ≤ i)
    (hlift : ∀ (j : J) (s : Finset J), (∀ i ∈ s, i ≤ j) → (∀ i ∈ s, ∀ i' ∈ s, i ≤ i' ∨ i' ≤ i) →
      ∀ x, p x ∈ F j →
        WeaklyContractible {z | z ∈ connectedComponentIn (p ⁻¹' F j) x ∧ ∀ i ∈ s, p z ∈ F i}) :
    PathConnectedSpace (Reflected F) ∧
      ∀ k : ℕ, 2 ≤ k → ∀ m : Reflected F, Subsingleton (HomotopyGroup.Pi k (Reflected F) m) := by
  have h : IsLift (Lift.index : Lift (fun j => p ⁻¹' F j) → J) Lift.carrier :=
    isLift_of_order hZ (fun j z hz => (hloc j).eventually_preimage hp hz)
      (fun i j hij => by
        obtain ⟨z, h1, h2⟩ := hij
        exact hord i j (p z) h1 h2) hlift
  have hr : Function.Surjective (Lift.index : Lift (fun j => p ⁻¹' F j) → J) :=
    Lift.index_surjective fun j => (hne j).preimage hps
  have hE : ∀ j, p ⁻¹' F j = colour (Lift.index : Lift (fun j => p ⁻¹' F j) → J) Lift.carrier j :=
    fun j => (Lift.colour_eq (fun j => p ⁻¹' F j) j).symm
  exact ⟨pathConnectedSpace_reflected hp hps hr hE h,
    fun _ hk m => subsingleton_homotopyGroup_reflected hp hps hr hE h hk m⟩

/-- **Davis' reflection theorem for manifolds, the general form.**  Let `W` be a compact Hausdorff space
with corners, whose faces are the mirrors `F j`.  Let `p : Z → W` be a covering map, and let the sets
`E b` be the lifts of the mirrors, such that lifts that meet in pairs have a weakly contractible
intersection (`IsLift`; for no lifts this says that `Z` is weakly contractible).  Then the reflected
space is compact and Hausdorff with charts in `H`, so a closed manifold if `H` is a Euclidean space; it
is path connected, and its homotopy groups in degrees at least two vanish. -/
theorem davis_manifold_of_lifts [CompactSpace W] [T2Space W] [Finite J] {B : Type*}
    (hp : IsCoveringMap p) (hps : Function.Surjective p) {F : J → Set W} {r : B → J} {E : B → Set Z}
    {H : Type*} [TopologicalSpace H] (hr : Function.Surjective r)
    (hE : ∀ j, p ⁻¹' F j = colour r E j) (h : IsLift r E) (hF : ∀ j, IsClosed (F j))
    (hcorner : ∀ x : W, ∃ (s : Set J) (O : Type) (_ : TopologicalSpace O)
      (c : CornerChart F s O), x ∈ c.source ∧
        ∀ z : (s → ℝ) × O, ∃ e : OpenPartialHomeomorph ((s → ℝ) × O) H, z ∈ e.source) :
    (CompactSpace (Reflected F) ∧ T2Space (Reflected F) ∧
      Nonempty (ChartedSpace H (Reflected F))) ∧ PathConnectedSpace (Reflected F) ∧
        ∀ k : ℕ, 2 ≤ k → ∀ m : Reflected F, Subsingleton (HomotopyGroup.Pi k (Reflected F) m) :=
  ⟨⟨compactSpace_reflected hF, inferInstance, nonempty_chartedSpace_reflected hcorner⟩,
    pathConnectedSpace_reflected hp hps hr hE h,
    fun _ hk m => subsingleton_homotopyGroup_reflected hp hps hr hE h hk m⟩

/-- **Davis' reflection theorem for manifolds, with ordered mirrors.**  Let `W` be a compact Hausdorff
space with corners, whose faces are the mirrors, and suppose the rest as in `davis_aspherical`.  Then
the reflected space is compact and Hausdorff with charts in `H`, so a closed manifold if `H` is a
Euclidean space; it is path connected, and its homotopy groups in degrees at least two vanish. -/
theorem davis_manifold [CompactSpace W] [T2Space W] [Finite J] [PartialOrder J]
    (hp : IsCoveringMap p) (hps : Function.Surjective p) (hZ : WeaklyContractible (univ : Set Z))
    {F : J → Set W} {H : Type*} [TopologicalSpace H] [LocallyPathConnectedSpace H]
    (hF : ∀ j, IsClosed (F j)) (hcorner : ∀ x : W, ∃ (s : Set J) (O : Type) (_ : TopologicalSpace O)
      (c : CornerChart F s O), x ∈ c.source ∧
        ∀ z : (s → ℝ) × O, ∃ e : OpenPartialHomeomorph ((s → ℝ) × O) H, z ∈ e.source)
    (hne : ∀ j, (F j).Nonempty) (hord : ∀ i j x, x ∈ F i → x ∈ F j → i ≤ j ∨ j ≤ i)
    (hlift : ∀ (j : J) (s : Finset J), (∀ i ∈ s, i ≤ j) → (∀ i ∈ s, ∀ i' ∈ s, i ≤ i' ∨ i' ≤ i) →
      ∀ x, p x ∈ F j →
        WeaklyContractible {z | z ∈ connectedComponentIn (p ⁻¹' F j) x ∧ ∀ i ∈ s, p z ∈ F i}) :
    (CompactSpace (Reflected F) ∧ T2Space (Reflected F) ∧
      Nonempty (ChartedSpace H (Reflected F))) ∧ PathConnectedSpace (Reflected F) ∧
        ∀ k : ℕ, 2 ≤ k → ∀ m : Reflected F, Subsingleton (HomotopyGroup.Pi k (Reflected F) m) := by
  refine ⟨⟨compactSpace_reflected hF, inferInstance, nonempty_chartedSpace_reflected hcorner⟩,
    davis_aspherical hp hps hZ (locallyJoined_of_corners fun x => ?_) hne hord hlift⟩
  obtain ⟨s, O, _, c, hc, hO⟩ := hcorner x
  exact ⟨s, O, _, c, hc, locallyPathConnectedSpace_of_charts hO⟩

end Davis

end AsphericalHopfQuestion.Aspherical
