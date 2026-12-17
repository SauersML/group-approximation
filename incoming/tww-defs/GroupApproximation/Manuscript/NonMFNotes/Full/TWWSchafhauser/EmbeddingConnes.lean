import GroupApproximation.Manuscript.NonMFNotes.Full.TWWSchafhauser.EmbeddingConnesRoundingEndpoint
import GroupApproximation.Manuscript.NonMFNotes.Full.TWWSchafhauser.EmbeddingConnesDensity
import GroupApproximation.Manuscript.NonMFNotes.Full.TWWSchafhauser.EmbeddingConnesCPAP
import GroupApproximation.Manuscript.NonMFNotes.Full.TWWSchafhauser.EmbeddingConnesSqrt
import GroupApproximation.Manuscript.NonMF.TWWLanes.NuclearAmenable.LocAmenTraceOutright

/-!
# Nuclear C⋆-algebras have amenable traces

Lane TWWSch3b1 (work order WO-TWWSch-3b-1).  Manuscript: `non_mf_group_notes.tex`, the
Tikuisis--White--Winter input "every faithful trace on a separable nuclear C⋆-algebra is
amenable".

This is known mathematics; only the formal proof is ours.  Amenable traces and their
description by finite-dimensional approximations go back to A. Connes (injective factors) and
E. Kirchberg.  That every trace on a nuclear C⋆-algebra is amenable is due to Connes and
U. Haagerup by way of M.-D. Choi and E. G. Effros; it is Theorem 4.2.1 of
N. P. Brown, *Invariant means and finite representation theory of C⋆-algebras*, Mem. Amer.
Math. Soc. 184 (2006), no. 865.  The general description of amenable traces is Theorem 3.1.6
there; see also N. P. Brown and N. Ozawa, *C⋆-algebras and finite-dimensional
approximations*, Section 6.2 (and Prop 2.2.6 for unital maps).

The chain is:

1. nuclear ⇒ matrix left-bimodule CPAP
   ⇒ matrix CPAP (`Connes.isMatrixCPAP_of_leftBimodule`);
2. Powers--Størmer for one contraction
   ⇒ square-root control (`Connes.hasSqrtCommutatorControl_of_contraction`);
3. these give approximately invariant densities (`Connes.hasApproxInvariantDensities_of_gap`);
4. Connes' trick gives a locally amenable trace
   (`Connes.isLocallyAmenableTrace_of_hasApproxInvariantDensities`);
5. separability and a diagonal argument give an amenable trace
   (`isAmenableTrace_of_isLocallyAmenableTrace`).

Steps 1--4 are proved, with no hypotheses, in
`NonMF/TWWLanes/NuclearAmenable/LocAmenTraceOutright.lean`
(`locAmenTrace_nuclearLocallyAmenableTraceStatement`); the proof below uses that theorem.
-/

namespace GroupApproximation.Full.TWWSchafhauser

universe u

/-- **Tikuisis--White--Winter input** (known; Connes, Haagerup, Choi--Effros, Kirchberg, Brown).
Every faithful tracial state
on a separable nuclear C⋆-algebra is amenable.  (Faithfulness is not used.) -/
theorem isAmenableTrace_of_isNuclearCStarAlgebra {A : Type u} [CStarAlgebra A]
    [TopologicalSpace.SeparableSpace A]
    (hnuc : CStarExactness.IsNuclearCStarAlgebra A) (τ : FaithfulTracialState A) :
    Quasidiagonal.IsAmenableTrace (fun a : A => τ a) :=
  Manuscript.NonMF.TWWLanes.NuclearAmenable.isAmenableTrace_of_isLocallyAmenableTrace
    ‹TopologicalSpace.SeparableSpace A› τ.toLinearMap τ.map_one
    (Manuscript.NonMF.TWWLanes.NuclearAmenable.locAmenTrace_nuclearLocallyAmenableTraceStatement
      A inferInstance inferInstance hnuc τ)

end GroupApproximation.Full.TWWSchafhauser
