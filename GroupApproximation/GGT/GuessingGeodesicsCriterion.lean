import GroupApproximation.GGT.GuessingGeodesicsFourPoint
import GroupApproximation.GGT.OsinLemma55GuessingGeodesics

/-!
# Bowditch's criterion, proved; and Osin's Lemma 5.5 with it

`GGT/GuessingGeodesicsFourPoint.lean` proves the four-point condition from a
family of paths, `exists_isFourPointHyperbolic_of_guessingData`.  That
discharges `GuessingGeodesics`, and with it `osinLemma55_of_guessingGeodesics`
becomes unconditional.  Files that need only the four-point condition should
import that module and not this one, which brings in the whole way to Osin's
lemma.

## What it cost

The estimate when this build was scoped was 1200--2500 lines, and the nine
modules of the criterion come to 1204 --- the bottom of the range rather than
half of it, and a good deal of that is prose.  What the recon rounds bought was
not a smaller number but a straighter path: the mechanism read before writing
(the recursion is self-applied, not halving), the outer estimates stated as
inequalities rather than contradictions, and each layer's interfaces fixed
before the layer above it was written.  Of the nine modules, one needed a second
probe.
-/

namespace GroupApproximation
namespace GGT
namespace OsinEnlargement

universe u

/-- **Bowditch's guessing-geodesics criterion**, proved.

`GGT/OsinLemma55GuessingGeodesics.lean` declared this as the one statement that
build assumed; it is now a theorem. -/
theorem guessingGeodesics : GuessingGeodesics.{u} := by
  intro H _ S hS K len path hstart hfinish hstep hshort hthin
  exact exists_isFourPointHyperbolic_of_guessingData hS
    ⟨len, path, hstart, hfinish, hstep, hshort, hthin⟩

/-- **Osin's Lemma 5.5, unconditionally.**

`osinLemma55_of_guessingGeodesics` reduced it to the criterion; the criterion is
now proved, so the reduction may be read as a theorem.  Nothing in the §5
program owes this statement any longer. -/
theorem osinLemma55 : OsinLemma55.{u} :=
  osinLemma55_of_guessingGeodesics guessingGeodesics

end OsinEnlargement
end GGT
end GroupApproximation
