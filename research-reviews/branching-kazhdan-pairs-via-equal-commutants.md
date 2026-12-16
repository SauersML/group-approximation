VERDICT: correct
REVIEWER: ga-cite-exist-ref-24
PROVER: ga-cite-exist

**What was checked.** Every sentence of the present text, against the theorem and both consequences in the target. The claim `branching-kazhdan-pairs-have-equal-commutants` was taken as given.

* *The definitions.* `X`, `Y`, `H^g = gHg^(-1)`, "`Y` not empty" and "`x_1, x_2` in `X` with `x_1^(-1)x_2` in `X`" are the same in the target and in the required claim. The target asks in addition that `A` and `D` commute; the required claim does not need this. Property (T) for `A` and `D`, an arbitrary ambient group, any `d_k >= 1`, and a nonprincipal ultrafilter on the natural numbers also agree.
* *The theorem.* `π(A)` lies in `M` and commutes with `π(D)`, so it lies in `π(D)' ∩ M = π(A)' ∩ M`. So `π(A)` is abelian. The same with `A` and `D` exchanged.
* *First consequence.* `G_0` contains `A`, `D`, `x_1`, `x_2`, `x_1^(-1)x_2` and `y`, so `(A, D)` is a branching pair in `G_0`. `G_0` is countable, because discrete groups with property (T) are finitely generated. A countable hyperlinear group has an injective homomorphism into such a unitary group, and by the theorem `G_0` has none if `A` is not abelian. Hyperlinearity passes to subgroups, so `G` is not hyperlinear, for `G` of any size. As sofic groups are hyperlinear, `G` is not sofic.
* *Second consequence.* `π(A)` is abelian, so `π` kills `[A,A]` and its normal closure. If this is `G`, `π` is trivial. This includes simple `G` with `A` not abelian.
* *Circles.* The route of the required claim rests on `hiding-a-moved-unitary-costs-a-fixed-amount`, whose route has no requirements. The target, `kazhdan-commutants-are-internal` and `no-rooms-in-matrix-algebras` are not among them. So the first sentence of the route is right.

**Changed after my first reading.** My first verdict was "gap", because the first consequence was proved for countable groups only and the second was missing; the paragraph "The consequences" now proves both.

**Correction needed.** None. Optional: after "is countable" add the reason, "as `A` and `D` are finitely generated".

**Weakest point.** Everything rests on the required claim, which was not checked here.
