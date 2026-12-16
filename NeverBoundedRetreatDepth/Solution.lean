/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NeverBoundedRetreatDepth.Main

/-!
# Proof of the statement in `NeverBoundedRetreatDepth/Challenge.lean`

The definitions are repeated byte for byte in `Defs.lean`. The proof is in the other files:

* `WordLength.lean`: the distance in the Cayley graph is the length of a shortest word. A region
  whose exits all lie in a ball encloses its elements (`not_inInfiniteComponent`).
* `Tree.lean`: common beginnings of words in the free group `F` on two letters.
* `Words.lean`: the far points `pt Y i`, one for each state `i` of a finite set `Y` of states.
* `Config.lean`: functions on `F` that satisfy all relations, by recursion on the length
  (`exists_conf`).
* `Metric.lean`: word lengths on `F` for an arbitrary finite generating set (`exists_far_bound`).
* `Lamps.lean`: the group, lamps at the points of `F` modulo the relations, and a walker on `F`.
* `Main.lean`: for each finite generating set and each `d` there is an element that is enclosed by
  elements of length at most `|x| - d - 1` (`exists_trapped`).
-/

@[expose] public section

set_option autoImplicit false

namespace NeverBoundedRetreatDepth

/-- **There is a group that never has bounded retreat depth.** There is an infinite finitely
generated group `G` such that for each finite generating set `S` of `G` the retreat depth is
unbounded on `G`. This is the answer "yes" to the second half of Question 9.2 of Brieussel and
Gournay. -/
theorem main_result : SomeGroupNeverHasBoundedRetreatDepth := never_bounded

end NeverBoundedRetreatDepth
