import GroupApproximation.Treeable.Bound
import GroupApproximation.Treeable.Shift

/-!
# A treeable group that is not strongly treeable

`treeableNotStronglyTreeable`: there is a finitely presented group with a free treeable action of cost less
than `3` whose Bernoulli shift is free, has cost at least `3` and is not treeable. So not every treeable
group is strongly treeable (`notAllTreeableStronglyTreeable`). Nothing is assumed.

The reason is a gap in the cost. The group has a free action with a treeing of cost less than `3`, and
this action maps onto the Bernoulli shift. A treeing of the shift would lift to it with the same cost.
Treeings have the least cost of all graphings, so this cost would be less than `3`. But every graphing of
the shift costs at least `3`.

This answers Question VI.2 of D. Gaboriau, *Coût des relations d'équivalence et des groupes*, Invent.
Math. 139 (2000), where it is also proved that treeings have the least cost. The method of the lower bound
for the Bernoulli shift (`exists_blocks`) is that of OpenAI, *A group without fixed price* (2026).
-/

set_option autoImplicit false

namespace GroupApproximation.Treeable

/-- **A treeable group need not be strongly treeable.** -/
theorem treeableNotStronglyTreeable : TreeableNotStronglyTreeable := by
  obtain ⟨N, hN, hb⟩ := exists_blocks
  exact treeableNotStronglyTreeable_of hN hb

/-- There is a finitely presented group that is treeable and not strongly treeable. -/
theorem notAllTreeableStronglyTreeable : NotAllTreeableStronglyTreeable :=
  treeableNotStronglyTreeable.notAll

end GroupApproximation.Treeable
