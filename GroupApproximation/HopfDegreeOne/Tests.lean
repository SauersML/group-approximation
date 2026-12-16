import GroupApproximation.HopfDegreeOne.Statement

/-!
# Each answer refutes the question, and tests of the statement

This file does not prove `DegreeOneAnswer`.  It shows two things about the statement itself.

* `SmoothDegreeOneAnswer` implies `DegreeOneAnswer`, and `DegreeOneAnswer` implies that the answer to
  `KirbyProblem526` is no.
* Two tests that would catch a wrong definition.  A constant map of a closed manifold of positive
  dimension does not have degree one.  One point is a closed orientable manifold of dimension zero,
  and its identity has degree one.
-/

namespace GroupApproximation.HopfDegreeOne

open CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff

/-- The smooth answer is the stronger one. -/
theorem SmoothDegreeOneAnswer.degreeOneAnswer (h : SmoothDegreeOneAnswer) : DegreeOneAnswer := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨M, t, f, hM, -, hf, hx, he⟩ := hN n hn
  exact ⟨M, t, f, hM, hf, hx, he⟩

/-- A map of degree one that is not a homotopy equivalence answers the printed question with no. -/
theorem DegreeOneAnswer.not_kirbyProblem526 (h : DegreeOneAnswer) : ¬ KirbyProblem526 := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨M, t, f, hM, hf, -, he⟩ := hN N le_rfl
  intro q
  refine he (q N M hM f ?_)
  have hf' : homologyMap N f = 𝟙 (Homology N M) := hf
  rw [hf']
  infer_instance

/-! ## Tests -/

/-- A constant map of a closed manifold of positive dimension does not have degree one: it factors
through a point, whose homology in positive degrees is zero. -/
theorem not_hasDegreeOne_const {n : ℕ} (hn : n ≠ 0) {M : Type} [TopologicalSpace M]
    (hM : IsClosedOrientableManifold n M) (x : M) :
    ¬ HasDegreeOne n (ContinuousMap.const M x) := by
  intro h
  have h0 : homologyMap n (ContinuousMap.const M x) = 𝟙 (Homology n M) := h
  have h1 : homologyMap n (ContinuousMap.const M x) =
      homologyMap n (ContinuousMap.const M ()) ≫ homologyMap n (ContinuousMap.const Unit x) :=
    Functor.map_comp _ (TopCat.ofHom (ContinuousMap.const M ()))
      (TopCat.ofHom (ContinuousMap.const Unit x))
  haveI : TotallyDisconnectedSpace (TopCat.of Unit) :=
    inferInstanceAs (TotallyDisconnectedSpace Unit)
  have hz : IsZero (Homology n Unit) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℤ) n (ModuleCat.of ℤ ℤ) (TopCat.of Unit) hn
  have h2 : 𝟙 (Homology n M) = 0 := by
    rw [← h0, h1, hz.eq_of_tgt (homologyMap n (ContinuousMap.const M ())) 0, zero_comp]
  obtain ⟨e⟩ := hM.orientable
  have h3 : IsZero (ModuleCat.of ℤ ℤ) := ((IsZero.iff_id_eq_zero _).2 h2).of_iso e.symm
  have h4 : Subsingleton ℤ := ModuleCat.subsingleton_of_isZero h3
  exact one_ne_zero (h4.elim (1 : ℤ) 0)

/-- One point is a closed connected orientable manifold of dimension zero. -/
theorem isClosedOrientableManifold_unit : IsClosedOrientableManifold 0 Unit where
  compact := inferInstance
  hausdorff := inferInstance
  connected := inferInstance
  charts := by
    haveI : Unique (EuclideanSpace ℝ (Fin 0)) := (WithLp.equiv 2 (Fin 0 → ℝ)).unique
    exact ⟨(Homeomorph.homeomorphOfUnique Unit
      (EuclideanSpace ℝ (Fin 0))).isOpenEmbedding.singletonChartedSpace⟩
  orientable := by
    haveI : TotallyDisconnectedSpace (TopCat.of Unit) :=
      inferInstanceAs (TotallyDisconnectedSpace Unit)
    haveI : Unique (TopCat.of Unit) := inferInstanceAs (Unique Unit)
    exact ⟨AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace
      (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of Unit) ≪≫ coproductUniqueIso _⟩

/-- The identity has degree one, in every dimension and for every space. -/
theorem hasDegreeOne_id (n : ℕ) (M : Type) [TopologicalSpace M] :
    HasDegreeOne n (ContinuousMap.id M) :=
  CategoryTheory.Functor.map_id _ (TopCat.of M)

end GroupApproximation.HopfDegreeOne
