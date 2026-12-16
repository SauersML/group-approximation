import GroupApproximation.HomotopyDomination.Groups
import GroupApproximation.HopfDegreeOne.Tietze
import GroupApproximation.HopfDegreeOne.Triangulate

/-!
# Two finite complexes that dominate each other and are not homotopy equivalent

* `exists_pair`: there are two finite presentations whose complexes dominate each other and whose
  groups are not isomorphic.
* `answer_of_parts`: the answer to Borsuk's question, from `exists_pair` and three statements that
  are proved in files of their own.  They are propositions here, so that this file shows that the
  parts fit before they are finished.

The chain of `exists_pair`.  Let `A` present `U(G)`, let `L` be the presentation of `U(G) × G`, and
let `M` be the second step, which presents `U(G)` again (`exists_two_steps`).  With enough spheres,

* the complex of `M` dominates the complex of `L` (`dominates_killPres`);
* the complex of `L` dominates the complex of `A` (`productSplits`);
* the complex of `A` is equivalent to the complex of `M` (`tietzeEquivalence`), because the groups
  are the same and the numbers of spheres agree.
-/

namespace GroupApproximation.HomotopyDomination

open HopfDegreeOne
open scoped ContinuousMap

/-! ## Domination -/

namespace Dominates

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem trans (h : Dominates X Y) (h' : Dominates Y Z) : Dominates X Z := by
  obtain ⟨r, s, h1⟩ := h
  obtain ⟨r', s', h2⟩ := h'
  have h3 : (r'.comp ((r.comp s).comp s')).Homotopic
      (r'.comp ((ContinuousMap.id Y).comp s')) :=
    (ContinuousMap.Homotopic.refl r').comp (h1.comp (ContinuousMap.Homotopic.refl s'))
  exact ⟨r'.comp r, s.comp s', h3.trans h2⟩

theorem of_homotopyEquiv (e : X ≃ₕ Y) : Dominates X Y := ⟨e.toFun, e.invFun, e.right_inv⟩

/-- Domination does not change under homotopy equivalence. -/
theorem congr {X' Y' : Type*} [TopologicalSpace X'] [TopologicalSpace Y'] (h : Dominates X Y)
    (e : X ≃ₕ X') (e' : Y ≃ₕ Y') : Dominates X' Y' :=
  ((of_homotopyEquiv e.symm).trans h).trans (of_homotopyEquiv e')

end Dominates

/-! ## More spheres do not change the group -/

theorem normalClosure_sph {S R : Type} (rel : R → List (S × Bool)) (κ : Type) :
    Subgroup.normalClosure (Set.range fun r ↦ FreeGroup.mk (PC.sph rel κ r)) =
      Subgroup.normalClosure (Set.range fun r ↦ FreeGroup.mk (rel r)) := by
  refine le_antisymm (Subgroup.normalClosure_le_normal (Set.range_subset_iff.mpr ?_))
    (Subgroup.normalClosure_mono (Set.range_subset_iff.mpr fun r ↦ ⟨Sum.inl r, rfl⟩))
  rintro (r | _)
  · exact Subgroup.subset_normalClosure ⟨r, rfl⟩
  · exact Subgroup.one_mem (Subgroup.normalClosure (Set.range fun r ↦ FreeGroup.mk (rel r)))

/-- An empty relator does not change the group. -/
noncomputable def spheresEquiv (P : PresData) (κ : Type) [Fintype κ] :
    (P.withSpheres κ).group ≃* P.group :=
  QuotientGroup.quotientMulEquivOfEq (normalClosure_sph P.rel κ)

/-! ## The pair -/

/-- **Two finite presentations whose complexes dominate each other and whose groups are not
isomorphic.** -/
theorem exists_pair : ∃ P P' : PresData, Dominates (PC P.rel) (PC P'.rel) ∧
    Dominates (PC P'.rel) (PC P.rel) ∧ IsEmpty (P.group ≃* P'.group) := by
  obtain ⟨D, g, ⟨eK⟩, hne⟩ := exists_two_steps
  obtain ⟨M, hM⟩ : ∃ M, M = killPres (over D D.L) g := ⟨_, rfl⟩
  have hcard : Fintype.card ((D.K ⊕ (D.A.S × D.T)) ⊕
      ((D.K ⊕ (((D.T ⊕ D.T) ⊕ D.T) × D.T)) ⊕ (D.A.R ⊕ M.S))) = Fintype.card (M.R ⊕ D.A.S) := by
    subst hM
    change Fintype.card ((D.K ⊕ (D.A.S × D.T)) ⊕
      ((D.K ⊕ (((D.T ⊕ D.T) ⊕ D.T) × D.T)) ⊕ (D.A.R ⊕ ((D.A.S ⊕ D.T) ⊕ D.T)))) =
      Fintype.card (((((D.A.R ⊕ (D.T ⊕ D.K)) ⊕ (D.A.S × D.T)) ⊕ (D.T ⊕ D.K)) ⊕
        (((D.T ⊕ D.T) ⊕ D.T) × D.T)) ⊕ D.A.S)
    simp only [Fintype.card_sum, Fintype.card_prod]
    ring
  -- `M` dominates `L`
  have h1 : Dominates (PC (PC.sph M.rel (D.A.R ⊕ M.S))) (PC (PC.sph D.L.rel
      ((D.K ⊕ (((D.T ⊕ D.T) ⊕ D.T) × D.T)) ⊕ (D.A.R ⊕ M.S)))) := by
    subst hM
    exact dominates_killPres (over D D.L) g _
  -- `L` dominates `A`
  have h2 : Dominates (PC (PC.sph D.L.rel
      ((D.K ⊕ (((D.T ⊕ D.T) ⊕ D.T) × D.T)) ⊕ (D.A.R ⊕ M.S)))) (PC (PC.sph D.A.rel
        ((D.K ⊕ (D.A.S × D.T)) ⊕
          ((D.K ⊕ (((D.T ⊕ D.T) ⊕ D.T) × D.T)) ⊕ (D.A.R ⊕ M.S))))) := by
    obtain ⟨ρ, τ, h, _⟩ := productSplits D
      ((D.K ⊕ (((D.T ⊕ D.T) ⊕ D.T) × D.T)) ⊕ (D.A.R ⊕ M.S))
    exact ⟨ρ, τ, h⟩
  -- `A` is equivalent to `M`
  have eM : M.group ≃* D.A.group := by
    subst hM
    exact eK
  obtain ⟨E⟩ := PresData.tietzeEquivalence M D.A ⟨eM⟩
  have h3 := Dominates.of_homotopyEquiv
    ((PC.relabelEquiv D.A.rel (Fintype.equivOfCardEq hcard)).trans E.symm)
  exact ⟨M.withSpheres (D.A.R ⊕ M.S), D.L.withSpheres
    ((D.K ⊕ (((D.T ⊕ D.T) ⊕ D.T) × D.T)) ⊕ (D.A.R ⊕ M.S)), h1, h2.trans h3, ⟨fun e ↦
      hne.false (eM.symm.trans ((spheresEquiv M _).symm.trans (e.trans (spheresEquiv D.L _))))⟩⟩

/-! ## The answer, from three more statements -/

/-- Presentations with homotopy equivalent complexes have isomorphic groups. -/
def GroupInvariance : Prop :=
  ∀ P P' : PresData, Nonempty (PC P.rel ≃ₕ PC P'.rel) → Nonempty (P.group ≃* P'.group)

/-- The realization of a finite complex is the space of a finite complex in some `ℝⁿ`. -/
def Geometric : Prop :=
  ∀ (V : Type) [Fintype V] (L : FinComplex V),
    ∃ (n : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))),
      K.faces.Finite ∧ Nonempty (L.space ≃ₜ K.space)

/-- The realization of a finite complex is a compact ANR. -/
def PolyhedraAreANR : Prop :=
  ∀ (V : Type) [Fintype V] (L : FinComplex V), IsCompactANR L.space

/-- Two finite complexes that dominate each other and are not homotopy equivalent. -/
theorem exists_finComplex_pair (h : GroupInvariance) :
    ∃ (V V' : Type) (_ : Fintype V) (_ : Fintype V') (L : FinComplex V) (L' : FinComplex V'),
      ConnectedSpace L.space ∧ ConnectedSpace L'.space ∧ Dominates L.space L'.space ∧
        Dominates L'.space L.space ∧ IsEmpty (L.space ≃ₕ L'.space) := by
  obtain ⟨P, P', h1, h2, h3⟩ := exists_pair
  obtain ⟨V, hV, L, ⟨e⟩⟩ := triangulable P
  obtain ⟨V', hV', L', ⟨e'⟩⟩ := triangulable P'
  refine ⟨V, V', hV, hV', L, L', connectedSpace_of_homotopyEquiv e inferInstance,
    connectedSpace_of_homotopyEquiv e' inferInstance, h1.congr e e', h2.congr e' e, ⟨fun E ↦ ?_⟩⟩
  obtain ⟨φ⟩ := h P P' ⟨e.trans (E.trans e'.symm)⟩
  exact h3.false φ

/-- **The answer to Borsuk's question**, from the three statements. -/
theorem answer_of_parts (h1 : GroupInvariance) (h2 : Geometric) (h3 : PolyhedraAreANR) :
    PolyhedraAnswer ∧ ¬ BorsukQuestion := by
  obtain ⟨V, V', _, _, L, L', hL, hL', h4, h5, h6⟩ := exists_finComplex_pair h1
  refine ⟨?_, fun hB ↦ ?_⟩
  · obtain ⟨m, K, hK, ⟨e⟩⟩ := h2 V L
    obtain ⟨n, K', hK', ⟨e'⟩⟩ := h2 V' L'
    exact ⟨m, n, K, K', hK, hK', connectedSpace_of_homotopyEquiv e.toHomotopyEquiv hL,
      connectedSpace_of_homotopyEquiv e'.toHomotopyEquiv hL',
      h4.congr e.toHomotopyEquiv e'.toHomotopyEquiv, h5.congr e'.toHomotopyEquiv e.toHomotopyEquiv,
      ⟨fun E ↦ h6.false (e.toHomotopyEquiv.trans (E.trans e'.toHomotopyEquiv.symm))⟩⟩
  · obtain ⟨E⟩ := hB L.space L'.space (h3 V L) (h3 V' L') h4 h5
    exact h6.false E

end GroupApproximation.HomotopyDomination
