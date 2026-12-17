import GroupApproximation.Manuscript.NonMFNotes.Full.TWWSchafhauser.EmbeddingConnes
import GroupApproximation.Manuscript.NonMFNotes.Full.TWWSchafhauser.EmbeddingEndpoint

/-!
# Separable nuclear C⋆-algebras embed into a tracial ultraproduct of matrix algebras

Lane TWWSch3b1 (work order WO-TWWSch-3b-1).  Manuscript: `non_mf_group_notes.tex`, the
Tikuisis--White--Winter input.  This is known mathematics; only the formal proof is ours.
Sources: C. Schafhauser, *A new proof of the Tikuisis--White--Winter theorem*, J. reine
angew. Math. 759 (2020), Proposition 1.3(1) (numbers of arXiv:1701.02180), and, for the
amenable trace, the references in `EmbeddingConnes.lean`.

The target is `Q^ω`, the quotient of bounded matrix sequences by the sequences that tend to
zero in the trace norm `‖·‖₂` along `ω`.  This is not quasidiagonality: that would need an
embedding into the quotient `Q_ω` by the sequences that tend to zero in operator norm.

A faithful trace on a separable nuclear C⋆-algebra is amenable
(`isAmenableTrace_of_isNuclearCStarAlgebra`), so it has a trace-preserving embedding with
a ucp lift (`hasTracialEmbedding_of_isAmenableTrace`).
-/

namespace GroupApproximation.Full.TWWSchafhauser

universe u

/-- **Tracial embedding of a separable nuclear C⋆-algebra** (known;
Schafhauser, Proposition 1.3(1)). -/
theorem hasTracialEmbedding_of_isNuclearCStarAlgebra {A : Type u} [CStarAlgebra A]
    [TopologicalSpace.SeparableSpace A]
    (hnuc : CStarExactness.IsNuclearCStarAlgebra A) (τ : FaithfulTracialState A) :
    HasTracialEmbedding (fun a : A => τ a) :=
  hasTracialEmbedding_of_isAmenableTrace (isAmenableTrace_of_isNuclearCStarAlgebra hnuc τ)
    τ.map_one

end GroupApproximation.Full.TWWSchafhauser
