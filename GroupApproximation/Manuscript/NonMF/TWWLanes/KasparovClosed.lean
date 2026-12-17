import GroupApproximation.Manuscript.NonMF.TWWLanes.KasparovClosedCounter
import GroupApproximation.Manuscript.NonMF.TWWLanes.KasparovStab.Polar.Closed
import GroupApproximation.Meta.AxiomGuard

/-!
# Closing Kasparov stabilization, lane `nm-tww-24`: endpoints

## Where stabilization and polar decomposition appear

`PolarUnitaryStatement` and `KasparovStabilizationStatement` are closed by
`KasparovStab.polarUnitaryStatement_holds` and
`KasparovStab.kasparovStabilizationStatement_holds`. The other "polar" corrections in the
corpus are finite-dimensional and not Hilbert-module statements.

## Complete modules are needed

`H_B ⊕ E ≅ H_B` makes `E` complete (`KasparovStab.completeModule_of_stabilization`), and
for nontrivial unital `B` the module `c₀₀(B)` is countably generated and not complete
(`not_isCompleteModule_c00`, imported here). So the theorem is stated for complete `E`.

* `absorbs_of_isCompleteModule`: `H_B ⊕ E ≅ H_B` for countably generated, complete `E`,
  over every `B`.
* `isCompleteModule_of_subsingleton`: over the zero algebra every module is complete.
-/

set_option linter.unusedSectionVars false

namespace GroupApproximation
namespace Manuscript
namespace NonMF
namespace TWWLanes
namespace KasparovClosed

open GroupApproximation.HilbertModule GroupApproximation.Manuscript.NonMF.TWWLanes.KasparovStab

universe v

section NonUnital

variable {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- **Kasparov stabilization** (unconditional): `H_B ⊕ E ≅ H_B` for countably generated,
complete `E`. -/
theorem absorbs_of_isCompleteModule (E : CStarModule.{v, v} B)
    (hgen : IsCountablyGenerated E) (hE : IsCompleteModule E) :
    ∃ U : Adjointable (prod (standardModule ℕ B) E) (standardModule ℕ B), U.IsUnitaryAdj :=
  kasparovStabilizationStatement_holds (B := B) E hgen hE

#audit_axioms
  GroupApproximation.Manuscript.NonMF.TWWLanes.KasparovClosed.absorbs_of_isCompleteModule

/-- Over a trivial algebra every module is complete, since every vector is `0`. -/
theorem isCompleteModule_of_subsingleton [Subsingleton B] (E : CStarModule.{v, v} B) :
    IsCompleteModule E := by
  have h0 : ∀ x : E.carrier, x = 0 := fun x => E.inner_self_eq_zero x (Subsingleton.elim _ _)
  intro u _
  refine ⟨0, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  rw [(E.norm_eq_zero_iff _).mpr (h0 _)]
  exact hε.le

#audit_axioms
  GroupApproximation.Manuscript.NonMF.TWWLanes.KasparovClosed.isCompleteModule_of_subsingleton

end NonUnital

end KasparovClosed
end TWWLanes
end NonMF
end Manuscript
end GroupApproximation
