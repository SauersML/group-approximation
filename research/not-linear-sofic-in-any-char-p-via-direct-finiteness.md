---
rg: 2
id: not-linear-sofic-in-any-char-p-via-direct-finiteness
kind: route
title: Take the free product over all primes p of groups whose algebra over F_p is not directly finite
target: group-not-linear-sofic-in-any-positive-characteristic-exists
requires: [direct-finiteness-fails-in-every-positive-char, linear-sofic-group-algebra-is-stably-finite]
---

For each prime `p` let `G_p` be the group of `direct-finiteness-fails-in-every-positive-char`, with `a, b in F_p[G_p]`, `ab = 1 != ba`. Let `G` be the free product of all
`G_p`. It is countable and contains each `G_p`.

Let `K` be a field of characteristic `p` and suppose `G` is linear sofic over `K`. The restriction of the embedding to `G_p` shows that `G_p` is linear sofic over `K`.
By `linear-sofic-group-algebra-is-stably-finite`, `K[G_p]` is stably finite. But `F_p[G_p]` is a unital subring of `K[G_p]`, and `ab = 1 != ba` there. This is
a contradiction. So `G` is not linear sofic over any field of positive characteristic.

The target uses `F_p`-linear sofic in the sense of `root-splits-into-large-and-fixed-characteristic-witnesses`, where the finite fields of characteristic `p` may vary along
the sequence. All these fields lie in an algebraic closure `K` of `F_p`, and field extensions preserve rank. So such models would make `G` linear sofic over this one `K`,
which is excluded. QED

**Credit.** For one prime at a time this is Corollary 7.13(c) of Mghirbi--Douglas, arXiv:2611.04599: "`G` is not linearly sofic over any field of characteristic `p`." The
free product step is elementary.
