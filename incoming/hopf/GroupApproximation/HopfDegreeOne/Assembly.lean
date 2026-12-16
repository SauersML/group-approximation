import GroupApproximation.HopfDegreeOne.Statement
import GroupApproximation.HopfDegreeOne.SelfMap
import GroupApproximation.HopfDegreeOne.Loops

/-!
# The parts fit together

`DegreeOneAnswer` follows from five statements, each proved in a file of its own, and
`SmoothDegreeOneAnswer` from one more.  They are
propositions here, so that this file shows that the parts fit before they are finished.  The file
`Main` puts the proofs in.
-/

namespace GroupApproximation.HopfDegreeOne

open CategoryTheory ContinuousMap
open scoped Manifold ContDiff

/-! ## The statements -/

/-- Every finite simplicial complex is, up to homotopy, a compact domain. -/
def DomainExists : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (L : FinComplex V),
    ∃ D : Domain V, Nonempty (D.carrier ≃ₕ L.space)

/-- The product of a compact domain with a cube is a compact domain with the same number of
boxes. -/
def CubeExists : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (D : Domain ι),
    ∃ Q : Domain (ι ⊕ κ), D.IsCube Q ∧ Q.num = D.num

/-- The double of a connected compact domain is a closed connected topological manifold. -/
def DoubleIsManifold : Prop :=
  ∀ (ι : Type) [Fintype ι] (D : Domain ι), 1 ≤ Fintype.card ι → ConnectedSpace D.carrier →
    CompactSpace D.double ∧ T2Space D.double ∧ ConnectedSpace D.double ∧
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (Fintype.card ι))) D.double)

/-- The double of a compact domain is a smooth manifold. -/
def DoubleIsSmooth : Prop :=
  ∀ (ι : Type) [Fintype ι] (D : Domain ι),
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin (Fintype.card ι))) D.double,
      IsManifold (𝓡 (Fintype.card ι)) ∞ D.double

/-- The top homology of the double, and the degree of a map that covers the open top once. -/
def DoubleHomology : Prop :=
  ∀ (ι : Type) [Fintype ι] (D : Domain ι) (k : ℕ), Fintype.card ι = k + 1 → 1 ≤ k → D.num ≤ k →
    ConnectedSpace D.carrier → Nonempty (Homology (k + 1) D.double ≅ ModuleCat.of ℤ ℤ) ∧
      ∀ f : C(D.double, D.double), D.CoversTopOnce f → HasDegreeOne (k + 1) (f.comp f)

/-- There is a finite connected complex that dominates itself by a map that kills a loop. -/
def SelfDominationExists : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (L : FinComplex V) (r s : C(L.space, L.space)),
    ConnectedSpace L.space ∧ (r.comp s).Homotopic (.id L.space) ∧ KillsLoop r

/-! ## Two small facts on homotopy equivalences -/

theorem connectedSpace_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (hX : ConnectedSpace X) : ConnectedSpace Y := by
  obtain ⟨H⟩ := e.right_inv
  obtain ⟨x₀⟩ := hX.toNonempty
  have h1 : IsPreconnected (Set.range e.toFun) := isPreconnected_range e.toFun.continuous
  have h2 : ∀ y : Y, y ∈ connectedComponent (e.toFun x₀) := by
    intro y
    have h3 : IsPreconnected (Set.range fun t : unitInterval ↦ H (t, y)) :=
      isPreconnected_range ((map_continuous H).comp (continuous_id.prodMk continuous_const))
    have h4 : e.toFun (e.invFun y) ∈ connectedComponent (e.toFun x₀) :=
      h1.subset_connectedComponent ⟨x₀, rfl⟩ ⟨e.invFun y, rfl⟩
    have h5 : y ∈ connectedComponent (e.toFun (e.invFun y)) :=
      h3.subset_connectedComponent ⟨0, H.apply_zero y⟩ ⟨1, H.apply_one y⟩
    rwa [connectedComponent_eq h4]
  have h6 : connectedComponent (e.toFun x₀) = Set.univ := Set.eq_univ_of_forall h2
  have h7 : IsPreconnected (Set.univ : Set Y) := by
    rw [← h6]
    exact isPreconnected_connectedComponent
  exact { toPreconnectedSpace := ⟨h7⟩, toNonempty := ⟨e.toFun x₀⟩ }

/-- A self-domination that kills a loop is carried along a homotopy equivalence. -/
theorem exists_transport {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y)
    (r s : C(X, X)) (h : (r.comp s).Homotopic (.id X)) (hr : KillsLoop r) :
    ∃ r' s' : C(Y, Y), (r'.comp s').Homotopic (.id Y) ∧ KillsLoop r' := by
  refine ⟨e.toFun.comp (r.comp e.invFun), e.toFun.comp (s.comp e.invFun), ?_, ?_⟩
  · have h1 : ((e.toFun.comp r).comp ((e.invFun.comp e.toFun).comp (s.comp e.invFun))).Homotopic
        ((e.toFun.comp r).comp ((ContinuousMap.id X).comp (s.comp e.invFun))) :=
      (Homotopic.refl _).comp (e.left_inv.comp (Homotopic.refl _))
    have h2 : (e.toFun.comp ((r.comp s).comp e.invFun)).Homotopic
        (e.toFun.comp ((ContinuousMap.id X).comp e.invFun)) :=
      (Homotopic.refl _).comp (h.comp (Homotopic.refl _))
    exact (h1.trans h2).trans e.right_inv
  · refine KillsLoop.of_retract (i := e.toFun) (k := e.invFun) e.left_inv ?_ hr
    have h1 : ((e.toFun.comp r).comp (e.invFun.comp e.toFun)).Homotopic
        ((e.toFun.comp r).comp (ContinuousMap.id X)) :=
      (Homotopic.refl _).comp e.left_inv
    exact h1

/-- A map that kills a loop is not a homotopy equivalence. -/
theorem KillsLoop.not_isHomotopyEquivalence {M : Type} [TopologicalSpace M] {f : C(M, M)}
    (hf : KillsLoop f) : ¬ IsHomotopyEquivalence f := by
  rintro ⟨e, rfl⟩
  exact hf.not_leftInverse e.invFun e.left_inv

/-! ## The answer from the parts -/

/-- In every large dimension there is a double with a self-map that covers the open top once and
kills a loop. -/
theorem exists_double_selfMap (h1 : DomainExists) (h2 : CubeExists) (h3 : SelfDominationExists) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∃ (k : ℕ) (ι : Type) (_ : Fintype ι) (Q : Domain ι)
      (f : C(Q.double, Q.double)), n = k + 1 ∧ Fintype.card ι = k + 1 ∧ 1 ≤ k ∧ Q.num ≤ k ∧
        ConnectedSpace Q.carrier ∧ KillsLoop f ∧ Q.CoversTopOnce f := by
  obtain ⟨V, _, _, L, r₀, s₀, hL, hrs₀, hr₀⟩ := h3
  obtain ⟨D, ⟨e⟩⟩ := h1 V L
  obtain ⟨r, s, hrs, hr⟩ := exists_transport e.symm r₀ s₀ hrs₀ hr₀
  have hD : ConnectedSpace D.carrier := connectedSpace_of_homotopyEquiv e.symm hL
  refine ⟨2 * Fintype.card V + (D.num + 2), fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨Q, hQ, hnum⟩ := h2 V (V ⊕ Fin (D.num + 2 + m)) D
  have hcard : Fintype.card (V ⊕ (V ⊕ Fin (D.num + 2 + m))) =
      2 * Fintype.card V + (D.num + 1 + m) + 1 := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
    ring
  have hQc : ConnectedSpace Q.carrier := connectedSpace_of_homotopyEquiv
    { toFun := hQ.zero
      invFun := hQ.proj
      left_inv := Homotopic.refl (.id D.carrier)
      right_inv := hQ.zero_comp_proj } hD
  obtain ⟨f, hf, htop⟩ := D.exists_selfMap Q hQ r s hrs hr
  exact ⟨2 * Fintype.card V + (D.num + 1 + m), _, inferInstance, Q, f, by ring, hcard, by omega,
    by omega, hQc, hf, htop⟩

/-- The statements give closed manifolds with self-maps of degree one that are not injective on the
fundamental group, in every large dimension. -/
theorem degreeOneAnswer_of_parts (h1 : DomainExists) (h2 : CubeExists) (h3 : DoubleIsManifold)
    (h4 : DoubleHomology) (h5 : SelfDominationExists) : DegreeOneAnswer := by
  obtain ⟨N, hN⟩ := exists_double_selfMap h1 h2 h5
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨k, ι, _, Q, f, rfl, hcard, hk, hnum, hQ, hf, htop⟩ := hN n hn
  obtain ⟨hcomp, hT2, hconn, hcharts⟩ := h3 ι Q (by omega) hQ
  obtain ⟨hZ, hdeg⟩ := h4 ι Q k hcard hk hnum hQ
  have hff : KillsLoop (f.comp f) := hf.comp_left f
  rw [hcard] at hcharts
  exact ⟨Q.double, inferInstance, f.comp f, ⟨hcomp, hT2, hconn, hcharts, hZ⟩, hdeg f htop,
    hff.exists_not_injective, hff.not_isHomotopyEquivalence⟩

/-- The same with smooth manifolds. -/
theorem smoothDegreeOneAnswer_of_parts (h1 : DomainExists) (h2 : CubeExists)
    (h3 : DoubleIsManifold) (h4 : DoubleHomology) (h5 : SelfDominationExists)
    (h6 : DoubleIsSmooth) : SmoothDegreeOneAnswer := by
  obtain ⟨N, hN⟩ := exists_double_selfMap h1 h2 h5
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨k, ι, _, Q, f, rfl, hcard, hk, hnum, hQ, hf, htop⟩ := hN n hn
  obtain ⟨hcomp, hT2, hconn, hcharts⟩ := h3 ι Q (by omega) hQ
  obtain ⟨hZ, hdeg⟩ := h4 ι Q k hcard hk hnum hQ
  have hff : KillsLoop (f.comp f) := hf.comp_left f
  have hsmooth := h6 ι Q
  rw [hcard] at hcharts hsmooth
  exact ⟨Q.double, inferInstance, f.comp f, ⟨hcomp, hT2, hconn, hcharts, hZ⟩, hsmooth, hdeg f htop,
    hff.exists_not_injective, hff.not_isHomotopyEquivalence⟩

end GroupApproximation.HopfDegreeOne
