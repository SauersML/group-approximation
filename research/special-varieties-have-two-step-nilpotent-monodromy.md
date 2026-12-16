---
rg: 2
id: special-varieties-have-two-step-nilpotent-monodromy
kind: claim
title: "Every complex linear image of the fundamental group of a smooth special quasi-projective variety is virtually nilpotent of class at most two (Cao, Deng, Hacon and Paun; OpenAI)"
---
**ESTABLISHED (literature import)** by `special-varieties-two-step-monodromy-citation`. The theorem was announced
first by J. Cao, Y. Deng, C. D. Hacon and M. Paun, *Two-step nilpotent monodromy of local systems on special varieties*, [arXiv:2603.14539](https://arxiv.org/abs/2603.14539) (version 2 of 7 April 2026).
An independent proof is in OpenAI, [*Two-step monodromy of special quasi-projective varieties*](https://github.com/openai/math/tree/main/preprints/Two-step-monodromy-of-special-quasi-projective-varieties-September-24-2026), 24 September 2026.

**In plain words.** Among algebraic varieties, the special ones in the sense of Campana are those that are far from hyperbolic: they do
not map onto anything of general type, even when missing points and multiple fibres of the map are counted. For example, the
projective line without two points is special, without three points it is not. Seen through matrices, the fundamental groups of
special varieties are almost commutative: after passing to a subgroup of finite index, all commutators commute with everything.

**Statement.** Let `V` be a connected smooth special complex quasi-projective variety. For every `d` and every homomorphism
`rho : pi_1(V) -> GL_d(C)` the image has a subgroup of finite index that is nilpotent of class at most two.

The bound two is optimal: Cadorel, Deng and Yamanoi have a special surface whose group is a Heisenberg group.

**History, as told in OpenAI's paper.** Cadorel, Deng and Yamanoi proved that the images are virtually nilpotent. Cao, Deng, Hacon and
Paun announced the sharp class two; "Priority for that conclusion belongs to their work." OpenAI gives a different proof, which
uses results of Cadorel, Deng and Yamanoi. OpenAI's paper also has a counterexample to another theorem in the same version of the
earlier preprint (Theorem E, on the fibres of the quasi-Albanese map); it calls Theorem A, the one used here, a separate assertion.
For special *compact* Kaehler manifolds Campana conjectured that the whole group is virtually abelian. Campana and Claudon proved
it in dimension three, and OpenAI in every dimension (*The abelianity conjecture for special compact Kaehler manifolds*, 23 September 2026).

**What it gives us.** A restriction on groups: if `G` is linear over the complex numbers and is the group of a smooth special
quasi-projective variety, then `G` is virtually nilpotent of class at most two. So such a `G` has polynomial growth. If `G` is not
linear, only its linear quotients are restricted.
