import GroupApproximation.LochNess.CircleFamily
import GroupApproximation.LochNess.InterlaceLines

/-!
# The mapping class group of the Loch Ness monster surface has a subgroup of index 2

The question is Question 2.4 in Chandran, Patel and Vlamis, "Infinite-type surfaces and mapping
class groups: open problems": "Does the mapping class group of the Loch Ness monster surface have
any proper finite-index subgroups? Does the abelianization have any torsion?" The theorem below
answers the first sentence. It says nothing about torsion.

`Surface` is the set of all `(z, w)` in `ℂ × ℂ` with `w ^ 2 = sin (π z)`, and `MappingClassGroup` is
the group of its orientation-preserving homeomorphisms up to isotopy. There is no assumption.
-/

namespace GroupApproximation.LochNess

/-- **The group of orientation-preserving mapping classes has a subgroup of index 2.** -/
theorem mappingClassGroup_exists_index_two : ∃ K : Subgroup MappingClassGroup, K.index = 2 :=
  HalfPlane.exists_index_two_of_comparison Interlace.isRep_mat fun l _ hg =>
    Interlace.crosses_iff_cr l hg

end GroupApproximation.LochNess
