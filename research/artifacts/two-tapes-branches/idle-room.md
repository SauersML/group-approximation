# Throw out the empty seats

Here is how to make **one** obstruction do three jobs. The bridge below is elementary; the [mean-square obstruction](../two-tapes-choi-game.md) it uses for two tapes is a separate research argument under review.

Imagine a machine with r switches. Pressing any switch twice does nothing. A rule is a string of presses that should return everything to its starting point. You win if you can make the rules arbitrarily accurate without all the switches becoming idle.

**One test.** For finite unitary matrices, suppose that whenever the rules work up to vanishing root-mean-square error, every switch approaches the identity in the same sense. Here the square of that error is the average squared displacement of an orthonormal basis, independent of the basis. Dimensions may vary arbitrarily. Then:

* Hyperlinear models fail this test of nontriviality by hypothesis.
* Permutations are unitary matrices. Their squared error is exactly twice the fraction of points moved. So sofic models fail as well.
* Even a switch moving just **one** direction out of a billion cannot evade the conclusion in worst-direction error. Here is why.

Include the double-press rules. For worst-direction error δ, round each switch to a genuine switch by moving its unit-circle eigenvalues to the nearer of +1 and −1. The cost is at most δ: the product of the two distances is at most δ and the larger is at least one. A rule of length L now costs at most (L+1)δ, by changing one letter at a time.

**Keep only the span of all the minus spaces.** Perpendicular to it every switch is idle; consequently it is invariant under every switch. If its dimension is k>0, some switch flips at least k/r directions, since the dimension of a sum is at most the sum of the dimensions. On this smaller room that switch has root-mean-square displacement at least 2/√r. Yet all rule errors there, even worst-direction ones, still vanish. This contradicts the one test. So for all sufficiently accurate models the room is empty. Each original switch was within δ of the identity.

For example, ten switches each flipping a line in a billion-dimensional room use a room of dimension at most ten. The lines need not be perpendicular. No almost-invariant subspace is cut out: first round, then restrict an **exactly** invariant space.

## Scope

This proves a conditional lemma for any finite list of involutions with qualitative mean-square collapse, even with infinitely many fixed rules interpreted one at a time. It requires neither a quantitative mean-square bound nor a rank estimate on the original errors. The restriction step is specific to the worst-direction case. Small average errors can get bigger on restriction. Merely lacking a faithful tracial model is weaker than the collapse hypothesis in general.

For ordinary Brin 2V, take a finite generating list of switches. Equivalently, simplicity makes the conjugates of one nonidentity transposition generate, and finite generation lets us take finitely many. No presentation change costs precision: new generators are fixed words, old generators are fixed words in the new ones, and each fixed identity follows by multiplying finitely many conjugated rules or their inverses. Error costs add. Thus the linear worst-direction conclusion holds with a presentation-dependent constant also for the original generators. In the permutation case the marked cycle's fixed fraction tends to one. A finite obstruction follows by contradiction along a sequence. See [the short ending](choi-final-audit.md) for the one-test premise, which remains the difficult part. This is a second route, not a dependency of the earlier direct proofs.
