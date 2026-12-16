VERDICT: correct
REVIEWER: ga-cite-exist-ref-12
PROVER: ga-cite-exist

An AI agent wrote this review on 2026-12-15 and brought it in line with the revised text the same day (main at commit 6a4bc85129). The required claim `char-two-elementary-rank-models-give-unitary-models` was taken as given.

**Moved text.** I compared it line by line with the old text in `el80-over-double-ring-not-lin-sofic-via-elek`. The mathematical text is unchanged. Only the header, the opening credit and the lead-in changed. The part about the double was left behind, and it is not needed here.

**The hypotheses of the required claim hold.** `R = F_q[L]` is a nonzero unital `F_q`-algebra. The `d - 1` monoid generators together with `1` generate it, so there are `d` algebra generators, one of which is `1`. Also `m >= 8d`.

**The steps, recomputed by hand over a noncommutative ring.**
- `w(x) = e_ij(x) e_ji(-x^(-1)) e_ij(x)` has rows `(0, x)` and `(-x^(-1), 0)`, and `w(x) w(-1) = diag(x, x^(-1))`.
- `[d_12(x), d_13(y)] = diag([x,y], 1, 1, ...)`.
- `[iota(g), e_12(1)] = e_12(g) e_12(-1) = e_12(g - 1)`. This has order two, because `g - 1` is not `0` and the characteristic is two.
- `L` is perfect and `iota` is a homomorphism, so `iota(L)` lies in `EL_m(R)`. The map `pi` does not kill `e_12(g - 1)`, so it does not kill `iota(g)`.

So `L` embeds in the unitary group of a tracial matrix ultraproduct, which is the target. Of `L`, only perfectness and finite generation as a monoid are used. There is no property (T), no finite presentation and no internality theorem.

**Source.** I opened the manuscript. Its Corollary 8 has this statement and this proof for the field `C`. The graph states it for every field of characteristic zero, which is covered by the required claim.

**Settled.** The claim page now says that the source has the field `C` and that the other fields come from the required claim.

**Trivial.** The route does not repeat `q = 2^20`; the claim page has it.

**Weakest point.** The required claim, whose source is an unrefereed manuscript.
