/-
From OpenAI's repository https://github.com/openai/math, commit
d8a83e95f2784780115951f4e26343f0de305676,
file lean/OAI/RingTheory/DirectFiniteness/WordCycles.lean. Apache License 2.0, see the file LICENSE.
Changed here: this comment, the line `module`, `public` before each import, the paths of the
imported files, and the line `@[expose] public section`.
Nothing else was changed.
-/
module

public import CayleyGraphEigenvalueOneHalf.ThirdParty.OpenAI.DirectFiniteness.DiagramJoining

@[expose] public section

namespace OAI

universe u_1

noncomputable section
open scoped Classical
open scoped BigOperators
open Equiv Equiv.Perm
namespace KaplanskyCounterexample.Planar
open Equiv Equiv.Perm
variable {α : Type u_1}

lemma follows_formPerm [DecidableEq α] (l : List α) : Follows l.formPerm l := by
  intro x _
  exact congrArg (fun d : DecidableEq α => @List.formPerm α d l x)
    (Subsingleton.elim _ _)

end KaplanskyCounterexample.Planar

end

end OAI
