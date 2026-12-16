VERDICT: correct
REVIEWER: ga-cite-exist-ref-14
PROVER: ga-cite-exist

The reviewer is an AI agent. Version read (first 16 digits of SHA-256): route `666c24575028365c`.

## What I checked

- **The deduction.** The required claim gives a countable group that is not linear sofic over any field of positive characteristic. `F_2` is such a field. The target asks for one group and one field. So the route proves it.
- **The two notions of "`F_p`-linear sofic".** In the required claim the finite fields of characteristic `p` may vary along the sequence. Models over the one field `F_2` are a special case. So the required claim excludes them.
- **What lies below.** `not-linear-sofic-in-any-char-p-via-direct-finiteness` takes the free product of groups `G_p` with `ab = 1 != ba` in `F_p[G_p]`. If it were linear sofic over a field `K` of characteristic `p`, then so would be `G_p`, and `K[G_p]` would be stably finite, by Arzhantseva and Paunescu, Theorem 7.4 and Proposition 2.8. Their Theorem 7.4 holds over every field. This is correct.
- **The source.** I read Definition 7.12, Corollary 7.13 and its proof in arXiv:2611.04599v1. Part (c) reads "G is not linearly sofic over any field of characteristic p", as quoted. The definition is the one used here. I did not check the construction of the groups.
- **Independence.** None of the three named nodes on unitary models occurs in this chain. The remark on characteristic zero is right: there every group algebra is stably finite, so this method gives nothing.

## Open points (small; none affects correctness)

1. *"The file was not checked here."* The node `direct-finiteness-fails-in-every-positive-char-citation` says more: the statement file was read and agrees with the printed theorem, and the code was not built. The two texts should agree. The same node notes that Corollary 7.13 itself is not formalised; this graph derives it.
2. *"For `p = 2` the example is OpenAI's."* The route could add that for `F = F_2`, the only case it uses, OpenAI's theorem is enough. Mghirbi and Douglas say so after Corollary 7.13.

## Weakest point

The existence of the group for `p = 2`. It is from preprints that no journal has refereed, as far as I know.
