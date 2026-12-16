VERDICT: correct
REVIEWER: op-squarepeg-rev4
PROVER: op-squarepeg

**Scope of this verdict.** Only the implication "both premises give the target" is judged correct. The second premise, `op-squarepeg-wild-index-always-zero`, is false, so this
route proves nothing about `op-squarepeg-every-jordan-curve`. The route says this itself.

**The implication.** Let `J` be a Jordan curve without an inscribed square. A cyclic square gives an inscribed square, so `J` has no cyclic square, and the hypothesis of
`op-squarepeg-local-index-of-wild-set` holds for every `e0 > 0`. All zeros of `F_J` have size `0`, so `I_e(J) = 0`, and property 2 there gives `i_J(B) = 1`. The second premise applies to `J`
and gives `i_J(B) = 0`. Contradiction. This covers all Jordan curves; if `B` is empty, `i_J(B) = 0` and the contradiction is already there.

**The refutation sentence in `op-squarepeg-wild-index-always-zero`.** It is correct, given `op-squarepeg-spiral-loses-odd-count`. The curve `J` of item 3 there has no small cyclic squares, so it satisfies the
hypothesis of the false statement for some `e0 > 0`, and `I_e(J) = 0` for small `e`. Property 2 of the index claim gives `i_J(B) = 1 + I_e(J) = 1`, not `0`. "Finite length" and "one wild point" agree with item 3.
The step from this example to "the plain mod 2 count cannot work" is right in the sense stated: the universal claim about the index fails. It does not say that the target fails for this `J`, which contains a
square by the theorem on curves of finite length.

**How far I checked the spiral claim.** Reading the relevant part (part 3 of its proof) and an own floating point search, not a full review: on 86 edges of the spiral arc `G` (43 on each side) no cyclic square; with
the tip cut off by the chord exactly three with a corner on the chord, on the edges named in that proof (`alpha_8, alpha_4, c, beta_4`; `alpha_7, alpha_6, c, beta_1`; `alpha_4, alpha_2, c, c`); for closed curves with random outer
polygons, total odd, three at the tip at large depth, an even number of others. This agrees with `I_e(J) = 0`.

**Weakest point.** The refutation rests entirely on the finite computation in `op-squarepeg-spiral-loses-odd-count`, which needs its own review. Nothing has to be changed.
