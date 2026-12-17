import GroupApproximation.Aspherical.Extension
import GroupApproximation.Aspherical.SelfMap

/-!
# A self-map that is a homeomorphism over some open set

A map `g`, given on a closed part `A` of a space `Y`, is extended over the other part `B` by a
null-homotopy, as in `SelfMap.lean`.  The null-homotopy may sweep over all of `Y`.  Then there may
be no nonempty open set over which the extension is a homeomorphism, even if `g` is injective.  To
avoid this, compose the null-homotopy with a map `c` that fixes its first values, those of `u`
below, and has all its values in a smaller open set `P`.  So `u` must have its values in `P`
already.  In the application `P` is `Y` without its mirrors.

* `exists_pushOff`: such a map `c` exists if there are local ones at the points outside `P`.
* `exists_extension_of_loops`: the extension, with values in the image of `c` on `B`.
* `exists_homeomorph_over`: a map that is an open embedding on the open set `N` is a homeomorphism
  over every open set `U` whose preimage lies in `N` and that lies in the image of `N`.
* `exists_sheet`: the extension is a homeomorphism over some nonempty open subset of `P`.
-/

namespace GroupApproximation.Aspherical

open Set Topology

section PushOff

variable {Y : Type*} [TopologicalSpace Y]

/-- **Pushing a compact space into an open subset `P`.**  Suppose that for every point `x` outside
`P` and every neighbourhood `N` of `x` there is a map that is the identity outside `N`, that moves
points only to points of `P`, and that sends a neighbourhood of `x` to `P`.  Then there is a map
from `Y` to `P` that is the identity on a given closed subset `C` of `Y` that lies in `P`. -/
theorem exists_pushOff [CompactSpace Y] {P C : Set Y} (hP : IsOpen P) (hC : IsClosed C)
    (hCP : C ⊆ P) (h : ∀ x ∉ P, ∀ N ∈ 𝓝 x, ∃ c : C(Y, Y), (∀ y ∉ N, c y = y) ∧
      (∀ y, c y = y ∨ c y ∈ P) ∧ ∀ᶠ y in 𝓝 x, c y ∈ P) :
    ∃ c : C(Y, Y), (∀ y ∈ C, c y = y) ∧ ∀ y, c y ∈ P := by
  let p : Set Y → Prop := fun t ↦ ∃ c : C(Y, Y), (∀ y ∈ C, c y = y) ∧
    (∀ y, c y = y ∨ c y ∈ P) ∧ ∀ y ∈ t, c y ∈ P
  obtain ⟨c, h1, h2, h3⟩ : p Pᶜ := by
    refine hP.isClosed_compl.isCompact.induction_on (p := p) ?_ ?_ ?_ ?_
    · exact ⟨ContinuousMap.id Y, fun _ _ ↦ rfl, fun _ ↦ Or.inl rfl, fun y hy ↦
        absurd hy (notMem_empty y)⟩
    · rintro s t hst ⟨c, h1, h2, h3⟩
      exact ⟨c, h1, h2, fun y hy ↦ h3 y (hst hy)⟩
    · rintro s t ⟨c, h1, h2, h3⟩ ⟨d, k1, k2, k3⟩
      -- a point that is in `P` after the first map stays there
      have key : ∀ y, c y ∈ P → d (c y) ∈ P := by
        intro y hy
        rcases k2 (c y) with h4 | h4
        · rw [h4]
          exact hy
        · exact h4
      refine ⟨d.comp c, fun y hy ↦ ?_, fun y ↦ ?_, fun y hy ↦ ?_⟩
      · change d (c y) = y
        rw [h1 y hy]
        exact k1 y hy
      · change d (c y) = y ∨ d (c y) ∈ P
        rcases h2 y with h4 | h4
        · rw [h4]
          exact k2 y
        · exact Or.inr (key y h4)
      · change d (c y) ∈ P
        rcases hy with hy | hy
        · exact key y (h3 y hy)
        · rcases h2 y with h4 | h4
          · rw [h4]
            exact k3 y hy
          · exact key y h4
    · intro x hx
      obtain ⟨c, h1, h2, h3⟩ := h x hx Cᶜ (hC.isOpen_compl.mem_nhds fun h' ↦ hx (hCP h'))
      exact ⟨{y | c y ∈ P}, mem_nhdsWithin_of_mem_nhds h3, c, fun y hy ↦ h1 y fun h' ↦ h' hy, h2,
        fun _ hy ↦ hy⟩
  refine ⟨c, h1, fun y ↦ ?_⟩
  by_cases hy : y ∈ P
  · rcases h2 y with h4 | h4
    · rw [h4]
      exact hy
    · exact h4
  · exact h3 y hy

end PushOff

/-- **Extension of a map over the piece `B`.**  Let `Y = A ∪ B` be normal, with `A` and `B` closed,
and let `g : Y → Z` be continuous on `A`.  Let `u : V → Z` be a map, where `V` is compact, path
connected, locally path connected and a neighbourhood retract of some `ℝ^ι`.  Near `A ∩ B` the piece
`B` is mapped by `i` to `V`, and on `A ∩ B` the map `g` is `u ∘ i`.  Suppose that `u` makes all
loops of `V` at `v₀` contractible, that there is a surjective covering map from a weakly
contractible space to `Z`, and that `c` fixes the values of `u`.  Then `g` extends from `A` to `Y`,
with values in the image of `c` on `B`. -/
theorem exists_extension_of_loops {Y V T Z : Type*} [TopologicalSpace Y] [NormalSpace Y]
    [TopologicalSpace V] [CompactSpace V] [PathConnectedSpace V] [LocallyPathConnectedSpace V]
    [TopologicalSpace T] [TopologicalSpace Z] {A B O : Set Y} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = univ) (hO : IsOpen O) (hABO : A ∩ B ⊆ O) {g : Y → Z} (hg : ContinuousOn g A)
    {i : Y → V} (hi : ContinuousOn i (O ∩ B)) {u : C(V, Z)} (hu : ∀ y ∈ A ∩ B, u (i y) = g y)
    (hV : IsEuclideanRetract V) {q : T → Z} (hq : IsCoveringMap q) (hq' : Function.Surjective q)
    (hT : WeaklyContractible (univ : Set T)) (v₀ : V)
    (hloops : ∀ γ : Path v₀ v₀, (γ.map u.continuous).Homotopic (Path.refl (u v₀)))
    {c : C(Z, Z)} (hc : ∀ v, c (u v) = u v) :
    ∃ f : C(Y, Z), (∀ y ∈ A, f y = g y) ∧ ∀ y ∈ B, f y ∈ range c := by
  obtain ⟨z, ⟨H⟩⟩ := nullhomotopic_of_loops hV hq hq' hT u v₀ hloops
  let H' : u.Homotopy (ContinuousMap.const V (c z)) :=
    { toFun := fun p ↦ c (H p)
      continuous_toFun := c.continuous.comp H.continuous_toFun
      map_zero_left := fun v ↦ (congrArg c (H.map_zero_left v)).trans (hc v)
      map_one_left := fun v ↦ congrArg c (H.map_one_left v) }
  obtain ⟨f, hfA, hfB⟩ := exists_extension_of_homotopy hA hB hAB hO hABO hg hi hu H'
  refine ⟨f, hfA, fun y hy ↦ ?_⟩
  rcases hfB y hy with h | ⟨p, h⟩
  · exact ⟨z, h.symm⟩
  · exact ⟨H p, h.symm⟩

section Sheet

/-- A map that is an open embedding on the open set `N` is a homeomorphism over the open set `U` if
the preimage of `U` lies in `N`, and `U` lies in the image of `N`. -/
theorem exists_homeomorph_over {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) {N : Set Y} (hN : IsOpen N) (hfN : IsOpenEmbedding (N.restrict f)) {U : Set Z}
    (hU : IsOpen U) (hUN : f ⁻¹' U ⊆ N) (hUf : U ⊆ f '' N) :
    ∃ e : ↥(f ⁻¹' U) ≃ₜ ↥U, ∀ x, (e x : Z) = f x := by
  let i : ↥(f ⁻¹' U) → N := fun x ↦ ⟨x, hUN x.2⟩
  have h1 : IsOpenEmbedding (Subtype.val ∘ i) :=
    (hU.preimage f.continuous).isOpenEmbedding_subtypeVal
  have hi : IsOpenEmbedding i := IsOpenEmbedding.of_comp i hN.isOpenEmbedding_subtypeVal h1
  have hj : IsOpenEmbedding (N.restrict f ∘ i) := hfN.comp hi
  have hr : range (N.restrict f ∘ i) = U := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact x.2
    · intro hz
      obtain ⟨y, -, rfl⟩ := hUf hz
      exact ⟨⟨y, hz⟩, rfl⟩
  exact ⟨hj.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr), fun _ ↦ rfl⟩

/-- **A sheet.**  Let `f` be a self-map of a compact Hausdorff space `Y` that sends the closed set
`B` to the image of a map `c` from `Y` to the open set `P`, and that is an open embedding on the set
of all points outside `B` with values outside `B`.  Suppose that some point `y₀` of this set has its
value in the closure of `P`, but not in `P`.  Then `f` is a homeomorphism over some nonempty open
subset of `P`. -/
theorem exists_sheet {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {B P : Set Y}
    (hB : IsClosed B) (hP : IsOpen P) {c f : C(Y, Y)} (hc : ∀ y, c y ∈ P)
    (hf : ∀ y ∈ B, f y ∈ range c)
    (hfN : IsOpenEmbedding (Set.restrict {y | y ∉ B ∧ f y ∉ B} f)) {y₀ : Y} (h0 : y₀ ∉ B)
    (h1 : f y₀ ∉ B) (h2 : f y₀ ∉ P) (h3 : f y₀ ∈ closure P) :
    ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ U ⊆ P ∧
      ∃ e : ↥(f ⁻¹' U) ≃ₜ ↥U, ∀ x, (e x : Y) = f x := by
  have hN : IsOpen {y | y ∉ B ∧ f y ∉ B} :=
    hB.isOpen_compl.inter (hB.isOpen_compl.preimage f.continuous)
  have hR : IsClosed (range c) := (isCompact_range c.continuous).isClosed
  have hI : IsOpen (f '' {y | y ∉ B ∧ f y ∉ B}) := by
    rw [← range_restrict]
    exact hfN.isOpen_range
  -- the values of `f` that are not hit from `B`
  let M : Set Y := (range c)ᶜ ∩ Bᶜ ∩ f '' {y | y ∉ B ∧ f y ∉ B}
  have hM : IsOpen M := (hR.isOpen_compl.inter hB.isOpen_compl).inter hI
  have h4 : f y₀ ∉ range c := by
    rintro ⟨y, hy⟩
    exact h2 (hy ▸ hc y)
  have h5 : f y₀ ∈ M := ⟨⟨h4, h1⟩, mem_image_of_mem f ⟨h0, h1⟩⟩
  refine ⟨M ∩ P, hM.inter hP, mem_closure_iff.1 h3 M hM h5, inter_subset_right,
    exists_homeomorph_over f hN hfN (hM.inter hP) (fun y hy ↦ ?_) fun z hz ↦ hz.1.2⟩
  have h6 : f y ∈ M := hy.1
  exact ⟨fun h ↦ h6.1.1 (hf y h), h6.1.2⟩

end Sheet

end GroupApproximation.Aspherical
