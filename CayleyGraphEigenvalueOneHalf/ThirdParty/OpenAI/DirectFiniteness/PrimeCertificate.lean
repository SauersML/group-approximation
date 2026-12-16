/-
From OpenAI's repository https://github.com/openai/math, commit
d8a83e95f2784780115951f4e26343f0de305676,
file lean/OAI/RingTheory/DirectFiniteness/PrimeCertificate.lean. Apache License 2.0, see the file LICENSE.
Changed here: this comment, the line `module`, `public` before each import, the paths of the
imported files, and the line `@[expose] public section`.
Nothing else was changed.
-/
module

public import CayleyGraphEigenvalueOneHalf.ThirdParty.OpenAI.DirectFiniteness.Model

@[expose] public section

namespace OAI

/-- A Lucas–Lehmer certificate for the Mersenne prime used in the degree bound. -/
theorem mersenne_21701_prime : (mersenne 21701).Prime := by
  apply lucas_lehmer_sufficiency
  · norm_num
  · norm_num

end OAI
