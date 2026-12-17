import GroupApproximation.SectionConjecture.MatrixGroup
import GroupApproximation.SectionConjecture.PropertyT
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# A group of matrices with one `p`-adic entry that is not sofic, although a section of its action is

L. Bowen and P. Burton, *Locally compact sofic groups*, arXiv:2106.09118v3, Problem 2 (page 26) and
Problem 18 (page 30):

> "If `G` is linear and unimodular then is `G` sofic?"

> "We conjecture: if there exists a pmp action `G ↷ (X, μ)` and a section `S ⊂ X` as above such that
> the discrete measured equivalence relation `(S, ν, R^S_G)` is sofic then `G` is sofic."

One group is a counterexample to the conjecture of Problem 18, and to Problem 2 if "linear" means
that there is an injective continuous homomorphism to a group of matrices over a local field
(`exists_not_isSofic_with_sofic_section`). For closed subgroups of one group `GL_n(k)` Problem 2
stays open here. The definitions are in `Defs.lean`. No hypothesis is left open.
`not_linearUnimodularSofic` and `not_soficSectionConjecture` are the negations of the two
statements.

The example. Let `p` be a prime. The group `G` consists of the matrices

```
1 u d
0 A v        A ∈ SL_3(ℤ), u, v ∈ ℤ³, d ∈ ℤ_p
0 0 1
```

where `A`, `u`, `v` are discrete and `d` has the topology of `ℤ_p`. The corner entries `d` form a
compact open central subgroup of `G`: the clock. The group `G` acts by left translations on the
profinite group of all such matrices with entries in `ℤ_p`, and `S` is the set of the matrices with
corner `0`.

* The relation on `S` is sofic because the profinite group has many finite quotients
  (`isSoficRelation`). It is the orbit relation of a free action of the residually finite group
  `G / clock` (`isFreeOrbitRelation`): the section forgets the central extension.
* The group `G` is not sofic (`not_isSofic`). A sofic approximation is cut along the orbits of the
  clock. This gives almost actions of `thomG0 ℤ` on finite sets, together with an almost cocycle
  with values in the clock. The group `thomG0 ℤ` has property (T), so by the theorem of G. Kun
  (arXiv:1606.04471) the almost actions are close to disjoint unions of expanders; but the clock,
  read in finite cyclic groups of even order, gives almost invariant halves.
* The inclusion of `G` in `GL_5(ℚ_p)` is continuous and injective, but its image is not closed.
  With the two diagonal blocks `(1 u; 0 A)` and `(A v; 0 1)` as real matrices added, `G` becomes a
  closed subgroup of `GL_8(ℝ) × GL_5(ℚ_p)` (`isClosedEmbedding_realPadicHom`).

The nearest earlier results. The second step is close to Lemma 18 of Kun's paper (version 5), where
long cyclic covers of a sofic approximation are cut into halves in the same way. The group `G` here
is not discrete. For a single action the opposite direction fails too, by an earlier result: a sofic
group can have a free action whose orbit relation is not sofic. G. Kun and A. Thom
(arXiv:2608.06222, Corollary 3.2 and the paragraph after it) give such an action of a residually
finite group.
-/

set_option linter.unusedSectionVars false

namespace SectionConjecture

open GroupApproximation.Full.A2Endpoint
open MeasureTheory Set Topology

section Padic

variable (p : ℕ) [Fact p.Prime]

/-! ### The topology of the `p`-adic integers -/

instance : PolishSpace ℤ_[p] := by
  haveI : TopologicalSpace.SeparableSpace ℤ_[p] :=
    TopologicalSpace.isSeparable_univ_iff.mp isCompact_univ.isSeparable
  haveI : SecondCountableTopology ℤ_[p] := UniformSpace.secondCountable_of_separable ℤ_[p]
  infer_instance

instance : TotallyDisconnectedSpace ℤ_[p] := by
  haveI : TotallySeparatedSpace ℤ_[p] := by
    refine totallySeparatedSpace_iff_exists_isClopen.mpr fun x y hxy ↦
      ⟨Metric.ball x (dist y x), IsUltrametricDist.isClopen_ball _ _,
        Metric.mem_ball_self (dist_pos.mpr hxy.symm), fun h ↦ ?_⟩
    exact lt_irrefl _ (Metric.mem_ball.mp h)
  infer_instance

/-! ### The two homomorphisms to matrices -/

/-- The matrices of `thomG0 ℤ_[p]` as elements of `GL_5(ℚ_p)`. -/
noncomputable def thomGL : thomG0 ℤ_[p] →* GL (Fin 5) ℚ_[p] :=
  (Matrix.SpecialLinearGroup.mapGL ℚ_[p]).comp (thomG0 ℤ_[p]).subtype

theorem isClosedEmbedding_thomGL : IsClosedEmbedding (thomGL p) := by
  haveI : ContinuousSMul ℤ_[p] ℚ_[p] :=
    continuousSMul_of_algebraMap ℤ_[p] ℚ_[p] continuous_subtype_val
  haveI : FaithfulSMul ℤ_[p] ℚ_[p] :=
    (faithfulSMul_iff_algebraMap_injective ℤ_[p] ℚ_[p]).mpr Subtype.val_injective
  haveI : T2Space (Matrix (Fin 5) (Fin 5) ℚ_[p]) :=
    inferInstanceAs (T2Space (Fin 5 → Fin 5 → ℚ_[p]))
  have h1 : Continuous (thomGL p) :=
    Matrix.SpecialLinearGroup.continuous_mapGL.comp continuous_subtype_val
  have h2 : Function.Injective (thomGL p) :=
    Matrix.SpecialLinearGroup.mapGL_injective.comp Subtype.val_injective
  exact h1.isClosedEmbedding h2

/-- The group `G` as a group of matrices over `ℚ_p`. -/
noncomputable def padicHom : (thomClock ℤ_[p]).G →* GL (Fin 5) ℚ_[p] :=
  (thomGL p).comp ((MonoidHom.snd (thomClock ℤ_[p]).Q (thomG0 ℤ_[p])).comp
    (thomClock ℤ_[p]).G.subtype)

theorem continuous_padicHom : Continuous (padicHom p) :=
  (isClosedEmbedding_thomGL p).continuous.comp (continuous_snd.comp continuous_subtype_val)

theorem padicHom_injective : Function.Injective (padicHom p) :=
  (isClosedEmbedding_thomGL p).injective.comp (thomClock ℤ_[p]).snd_injective

/-- The group `G` as a group of pairs of a real and a `p`-adic matrix. -/
noncomputable def realPadicHom : (thomClock ℤ_[p]).G →* GL (Fin (4 + 4)) ℝ × GL (Fin 5) ℚ_[p] :=
  (MonoidHom.prodMap (castHom ℝ (quotientHom ℤ_[p])) (thomGL p)).comp (thomClock ℤ_[p]).G.subtype

/-- The group `G` is a closed subgroup of `GL_8(ℝ) × GL_5(ℚ_p)`. -/
theorem isClosedEmbedding_realPadicHom : IsClosedEmbedding (realPadicHom p) := by
  have h1 := (isClosedEmbedding_castHom (quotientHom ℤ_[p])
    (quotientHom_injective ℤ_[p])).prodMap (isClosedEmbedding_thomGL p)
  exact h1.comp (thomClock ℤ_[p]).isClosed_G.isClosedEmbedding_subtypeVal

/-! ### The theorem -/

/-- **A unimodular group of matrices which is not sofic, although a section of its action is.**
For every prime `p` there is a locally compact second countable group `G` such that

* `G` is unimodular and not sofic;
* `G` has an injective continuous homomorphism to a group `GL_n(ℚ_p)`, and it is isomorphic to a
  closed subgroup of a group `GL_m(ℝ) × GL_n(ℚ_p)`;
* `G` has a free action on a standard probability space which preserves the measure, and a complete
  lacunary section with a sofic relation. This relation is the orbit relation of a free action of a
  countable residually finite group which preserves the measure. -/
theorem exists_not_isSofic_with_sofic_section :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : T2Space G)
      (_ : LocallyCompactSpace G) (_ : SecondCountableTopology G) (_ : MeasurableSpace G)
      (_ : BorelSpace G),
      (Measure.haar : Measure G).IsMulRightInvariant ∧ ¬IsSofic G ∧
      (∃ (n : ℕ) (f : G →* GL (Fin n) ℚ_[p]), Continuous f ∧ Function.Injective f) ∧
      (∃ (m n : ℕ) (f : G →* GL (Fin m) ℝ × GL (Fin n) ℚ_[p]), IsClosedEmbedding f) ∧
      ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μ : Measure X)
        (_ : IsProbabilityMeasure μ) (_ : MulAction G X) (_ : MeasurableSMul₂ G X)
        (_ : SMulInvariantMeasure G X μ) (U : Set G) (S : Set X) (ν : Measure S),
        (∀ (x : X) (g : G), g • x = x → g = 1) ∧ IsCompleteLacunarySection μ U S ∧
        IsSectionMeasure μ U S ν ∧ IsSoficRelation ν (orbitRelOn G S) ∧
        IsFreeOrbitRelationOfResiduallyFinite ν (orbitRelOn G S) := by
  let D := thomClock ℤ_[p]
  letI : MeasurableSpace (Multiplicative ℤ_[p]) := borel _
  haveI : BorelSpace (Multiplicative ℤ_[p]) := ⟨rfl⟩
  haveI : T2Space (Multiplicative ℤ_[p]) := inferInstanceAs (T2Space ℤ_[p])
  letI : MeasurableSpace (thomG0 ℤ_[p]) := borel _
  haveI : BorelSpace (thomG0 ℤ_[p]) := ⟨rfl⟩
  letI : MeasurableSpace D.G := borel _
  haveI : BorelSpace D.G := ⟨rfl⟩
  exact ⟨D.G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, D.isMulRightInvariant_haar,
    D.not_isSofic hasKazhdanPropertyT_thomG0_int,
    ⟨5, padicHom p, continuous_padicHom p, padicHom_injective p⟩,
    ⟨4 + 4, 5, realPadicHom p, isClosedEmbedding_realPadicHom p⟩,
    thomG0 ℤ_[p], inferInstance, inferInstance, unitHaar (thomG0 ℤ_[p]), inferInstance,
    inferInstance, inferInstance, inferInstance, range D.clock, D.S, D.sectionMeasure,
    fun x g hg ↦ D.eq_one_of_smul_eq g x hg, D.isCompleteLacunarySection, D.isSectionMeasure,
    D.isSoficRelation, D.isFreeOrbitRelation
      (residuallyFinite_of_integral (quotientHom ℤ_[p]) (quotientHom_injective ℤ_[p]))⟩

/-- **Linear unimodular groups need not be sofic**, for every prime `p`, if "linear" is read as in
`Defs.lean`: there is an injective continuous homomorphism to a group `GL_n(ℚ_p)`, whose image need
not be closed. -/
theorem not_linearUnimodularSofic : ¬LinearUnimodularSofic p := by
  intro h
  obtain ⟨G, _, _, _, _, _, _, _, _, hu, hs, hl, -, -⟩ := exists_not_isSofic_with_sofic_section p
  exact hs (h G hu hl)

end Padic

/-- **The section conjecture of Bowen and Burton is false.** There are a locally compact second
countable group `G`, a free action of `G` on a standard probability space which preserves the
measure, and a complete lacunary section of it with a sofic relation, such that `G` is not sofic. -/
theorem not_soficSectionConjecture : ¬SoficSectionConjecture := by
  intro h
  obtain ⟨G, _, _, _, _, _, _, _, _, -, hs, -, -, X, _, _, μ, _, _, _, _, U, S, ν, hf, hS, hν, hR,
    -⟩ := exists_not_isSofic_with_sofic_section 2
  exact hs (h G X μ (Filter.Eventually.of_forall hf) U S hS ν hν hR)

end SectionConjecture
