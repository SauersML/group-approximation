/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FirstOrderRadicalClass.Main

/-!
# Kourovka Notebook, Problem 6.39, first question: the compared theorems

The two theorems have the statements of `FirstOrderRadicalClass/Challenge.lean`, word for word. The
definitions stand in the shared block of `FirstOrderRadicalClass/Defs.lean`, which is the same as in the
Challenge. The proofs are in `FirstOrderRadicalClass/Main.lean`.
-/

@[expose] public section

universe u

namespace FirstOrderRadicalClass

/-- **The first question of Problem 6.39, answered yes:** there is a set of first-order sentences such that
the class of all groups satisfying them is radical, contains a group that is not locally finite, and is
not the class of all groups. -/
theorem first_question : FirstQuestion.{u} := 
  firstQuestion

/-- **The stronger form:** a single first-order sentence is enough, and the class is also closed under
Cartesian products. -/
theorem one_sentence : StrongAnswer.{u} := 
  strongAnswer

end FirstOrderRadicalClass
