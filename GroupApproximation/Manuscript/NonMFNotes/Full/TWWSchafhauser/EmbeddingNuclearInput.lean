import GroupApproximation.Manuscript.NonMFNotes.Full.TWWSchafhauser.EmbeddingConnes
import GroupApproximation.Analysis.TikuisisWhiteWinterDerivation
import GroupApproximation.Manuscript.NinetyNineProblems.ProblemXImpliesIX
import GroupApproximation.Meta.AxiomGuard

/-!
# The input `NuclearAmenableTraceInput`, proved

`QuasidiagonalMF.NuclearAmenableTraceInput` asks that every faithful trace on a separable
nuclear C⋆-algebra is amenable. This is known mathematics: Connes and Haagerup by way of
Choi--Effros; amenable traces go back to Connes and Kirchberg;
N. P. Brown, *Invariant means and finite representation theory of
C⋆-algebras*, Mem. Amer. Math. Soc. **184** (2006), no. 865, Theorem 4.2.1. It is proved in
`EmbeddingConnes`, and here it is put into the form of the input.

So the theorems of `Analysis/TikuisisWhiteWinterCore.lean`,
`Analysis/TikuisisWhiteWinterDerivation.lean` and
`Manuscript/NinetyNineProblems/ProblemXImpliesIX.lean` that take this input hold without it.
The end results are stated below. They still assume what they name:
`TikuisisWhiteWinterCoreInput` (the theorem of Tikuisis, White and Winter for amenable
traces, in its local form) is **not** proved in this repository.
-/

namespace GroupApproximation.Full.TWWSchafhauser

open QuasidiagonalMF NinetyNineProblems

universe u

/-- **Every faithful trace on a separable nuclear C⋆-algebra is amenable**, in the form of the
input. -/
theorem nuclearAmenableTraceInput : NuclearAmenableTraceInput.{u} where
  amenableTrace A _ hsep hnuc τ :=
    haveI : TopologicalSpace.SeparableSpace A := hsep
    isAmenableTrace_of_isNuclearCStarAlgebra hnuc τ

#audit_axioms GroupApproximation.Full.TWWSchafhauser.nuclearAmenableTraceInput

/-- The Tikuisis--White--Winter statement from its core alone. -/
theorem tikuisisWhiteWinterStatement_of_coreInput {UCT : Type u → Prop}
    (core : TikuisisWhiteWinterCoreInput.{u} UCT) : TikuisisWhiteWinterStatement UCT :=
  tikuisisWhiteWinterStatement_of_core nuclearAmenableTraceInput core

#audit_axioms GroupApproximation.Full.TWWSchafhauser.tikuisisWhiteWinterStatement_of_coreInput

/-- The Tikuisis--White--Winter theorem at the defined UCT, from its core alone. -/
theorem tikuisisWhiteWinterTheorem_of_coreInput {T : KK.KasparovTheory.{u}}
    (core : TikuisisWhiteWinterCoreInput.{u} (uctExists T)) : TikuisisWhiteWinterTheorem T :=
  tikuisisWhiteWinterTheorem_of_core_uctExists nuclearAmenableTraceInput core

#audit_axioms GroupApproximation.Full.TWWSchafhauser.tikuisisWhiteWinterTheorem_of_coreInput

/-- Countable amenable groups are operator-MF, from the core, Lance and Tu. -/
theorem isOperatorMF_of_isAmenable_of_coreInput {UCT : Type u → Prop}
    (core : TikuisisWhiteWinterCoreInput.{u} UCT)
    (lance : AmenableNuclearInput.{u}) (tu : AmenableUCTInput.{u} UCT)
    (G : Type u) [Group G] [Countable G] (hA : Amenability.IsAmenable G) : IsOperatorMF G :=
  isOperatorMF_of_isAmenable_of_core nuclearAmenableTraceInput core lance tu G hA

#audit_axioms GroupApproximation.Full.TWWSchafhauser.isOperatorMF_of_isAmenable_of_coreInput

/-- **Problem X(1) implies Problem IX(1)**, with the Blackadar--Kirchberg converse as the only
citation left. (Problem X(1) has the answer no, `not_problemX1Statement`, so this records the
implication and settles nothing.) -/
theorem problemIX1Statement_of_problemX1Statement_of_nfConverse
    (bk : Manuscript.NonMF.PriorWork.BlackadarKirchbergNFConverseInput.{u})
    (hX : ProblemX1Statement.{u}) : ProblemIX1Statement.{u} :=
  problemIX1Statement_of_problemX1Statement nuclearAmenableTraceInput bk hX

#audit_axioms
  GroupApproximation.Full.TWWSchafhauser.problemIX1Statement_of_problemX1Statement_of_nfConverse

end GroupApproximation.Full.TWWSchafhauser
