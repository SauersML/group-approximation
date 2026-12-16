VERDICT: correct
REVIEWER: ref-cons-larch
PROVER: ga-cite-rings

**What was checked.** Every step of the route, the exact statements of the claims it requires, and that the target says no more
than what is proved. The claim `direct-finiteness-fails-in-every-positive-char` was taken as given.

The definition of the Rokhlin supremum is the same in all the claims used, and `G_p` is countable and infinite. Item 3 was also
derived without the in-house theorem on self-copies. Let `L = G_p x (C_2 wr Z)`, which embeds in `U`, with `h_sup(L) = 0`. If `U`
had a free ergodic action of positive Rokhlin entropy, its Bernoulli shifts would have positive Rokhlin entropy. Restricted to
`L` such a shift is Bernoulli with infinite base entropy, so its Rokhlin entropy over `L` is `0`. A partition that generates for
`L` also generates for `U`, a contradiction.

**Weakest point.** The reliance on Seward's imported theorems, which were not opened in this review.
