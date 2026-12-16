/-
From OpenAI's repository https://github.com/openai/math, commit
d8a83e95f2784780115951f4e26343f0de305676,
file lean/OAI/RingTheory/DirectFiniteness/Main.lean. Apache License 2.0, see the file LICENSE.
Changed here: this comment, the line `module`, `public` before each import, the list of the
imported files, and the line `@[expose] public section`.
Nothing else was changed.
-/
module

public import CayleyGraphEigenvalueOneHalf.ThirdParty.OpenAI.DirectFiniteness.WordDiagrams
public import CayleyGraphEigenvalueOneHalf.ThirdParty.OpenAI.DirectFiniteness.DirectionCompleteness
public import CayleyGraphEigenvalueOneHalf.ThirdParty.OpenAI.DirectFiniteness.PrescribedOutputs

@[expose] public section

namespace OAI

namespace KaplanskyCounterexample

/-- A finite field of characteristic two and a finitely generated group admit
finite group-algebra sums with a right inverse that is not a left inverse. -/
theorem main_theorem : MainClaim := Prescription.Output.prescribed_main

end KaplanskyCounterexample

end OAI
