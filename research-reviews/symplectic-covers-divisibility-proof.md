VERDICT: correct
REVIEWER: ga-inclusions-ref-9
PROVER: ga-inclusions

This review describes the final version (shasum):

- `3d1f9bd77ec2c422ac938574071ba7a759b23901` T10-claim.md (`symplectic-covers-are-ordered-by-divisibility`)
- `6169308d331b7395210f80ec3cf2b9f10b4e67f8` T10-proof.md (`symplectic-covers-divisibility-proof`)

The first version (`37682b69de304ead7f30b3b229ae98b3570dd175` and `eee059c1f920fe3c9d2b2bebab9c31d841f5ed03`) had the verdict "gap". The gap is closed. All differences between the two versions were read.

Thom, arXiv:2612.24298, and Deligne's theorem are taken as correct. Section 5.2 of Thom's preprint and the note of D. W. Morris on Deligne's theorem were read for the statements, not refereed.

## The gap in the first version, and its repair

Part 1 cited a page on Deligne's theorem for all `m`. That page is for covers of degree at least `3`, and for the universal cover it gives only one inclusion. So the cases `m = 1, 2` and the infinite cover were not covered. The case `m = 2` was used again in part 4, although the claim said that the direction "if" does not depend on Deligne. The final version

- proves part 1 for `1 <= m <= oo` from the end of Section 5.2 of Thom's preprint, where it is shown, for `g >= 5`, that every homomorphism from `E_g` to a sofic group factors through `E_g/<z^2>` and that this group is residually finite;
- says in "Trust" and in part 4 that the direction "if" uses that `E_(g,2)` is residually finite, which is a part of Deligne's theorem.

Both are correct.

## New in the final version: every genus `h >= 1`

Parts 2 and 5 now allow every `h >= 1` for the group of labels. The new paragraph "An upper bound for all genera" says that the sofic radical of `E_(h,n)` is contained in `<z^2>`, for `1 <= h <= oo` and `1 <= n <= oo`. It was checked as new mathematics.

- *`2 <= h < oo`.* The quotient of `E_(h,n)` by `<z^2>` is `E_h/<z^n, z^2>`, which is `E_(h,1)` for odd `n` and `E_(h,2)` for even `n` and for `n = oo`. Both are residually finite: Deligne's theorem says that the intersection of all subgroups of finite index of `E_h` is exactly `<z^2>`. Correct.
- *`h = oo`.* The quotient is the union of an ascending chain of these groups. The maps between them are injective, since the block embeddings respect `z`. So it is sofic. Correct. (It need not be residually finite, and the proof does not say so.)
- *`h = 1`.* `SL(2,Z)` has a free subgroup of finite index. Its preimage in `E_(1,n)` is a central extension of a free group by the cyclic group `<z>`, so it splits and is a direct product. This group is residually finite and has finite index, so `E_(1,n)` is residually finite, and its radical is trivial. Correct, also for `n = oo`.
- *Consequences.* For finite `n` the radical `C` is a subgroup of the cyclic group `<z^2>` of order `n'`. So its order divides `n'`, and `p^k` divides `n'` as soon as `C` has an element of order `p^k`. For `n = oo` it is trivial or infinite cyclic, so its ultrapower is torsion-free. The group whose radical must be known exactly is only the first one, and it has genus at least `5`. Correct.

## What was checked

**Part 1, `g = oo`.** A homomorphism to a sofic group kills `z^2` by restriction to a finite genus. The quotient is an ascending union of groups `E_(g,1)` or `E_(g,2)`, and unions of chains of sofic groups are sofic. Correct. The order of `z^2` in `Z/m` is `m'`. Correct.

**Parts 2 and 5.** The radical `C` of `E_(h,n)` is cyclic, and for finite `n` its order divides `n'`. If `r` has order `p^k` and `r^(p^(k-1))` survives in a homomorphism, then the image of `r` has order exactly `p^k`. So `p^k` divides `n'` for each prime power that divides `m'`. This uses the prime powers one at a time, each with its own homomorphism, which is what Theorem 2, part 2, gives. An infinite cyclic radical cannot map to `C` with the `|C|`-th power of the generator surviving. A torsion element cannot survive in an ultrapower of an infinite cyclic group, and `m' >= 2` for `m >= 3`. Correct.

**Part 3.**
- The standard block embedding induces an isomorphism on fundamental groups (on maximal compact subgroups it is `U(g) -> U(g+1)`, and the determinant is preserved). The other blocks are conjugate to it by a permutation of the symplectic planes, which lies in the connected group. A lift of this element conjugates the lifts, and it fixes `z`. So each `f_j` sends `z` to `z`.
- The commutator of elements of two images covers `1`, so it lies in the discrete group `<z>`. It is continuous on a connected space and is `1` at the identity. So the images commute.
- `f` is a homomorphism with `f(z) = z^k`, and it covers the diagonal embedding, which is injective and integral. The preimage of `<z^n>` in `E_g` is `<z^m>`, for `n = km`. So `E_(g,m)` embeds in `E_(gk,km)`. Correct, for every finite `g >= 1`.

**Part 4.** The cases are complete. If `m` is odd, `m = m'` divides `n'`, so it divides `n`. If both are even, `m = 2m'` divides `2n' = n`. The remaining case has `m` even, `n` odd, `n' = n`, and `m'` odd as a divisor of `n`. Then `<z^2>` and `<z^(m')>` meet in `<z^m>`, so `E_(oo,m)` embeds in the product. The product step is right: with `s(1) = 1` the label `l` is constant on `V`, so the defect is the one of `s`. An element with `a = 1`, `l != 1` is trivial at no point, and one with `a != 1` moves almost all points. The conclusion that the share is `0` or `1` follows.

*Example.* `E_(oo,6)` and `E_(oo,3)` are below each other in one piece: `m' = 3` for both.

**Which parts depend on Thom.** Part 1, parts 2 and 4 ("only if") and 5. Part 3 depends on nothing. The direction "if" depends on Deligne for `E_(g,2)` only.

## Changes made after the first reading

Required by the referee, and made: the two changes described under "The gap in the first version, and its repair".

Recommended by the referee, and made: every `h >= 1` in parts 2 and 5; the range `1 <= g < oo` in part 3; a sentence in "Meaning" removed. The claim now has a paragraph "What is known". What it says about Thom's Corollary C and the remark after it is right.

## Changes still open

None is required. One small wording: in part 1 of the proof, the sentence in parentheses "(For `m >= 3` this is also item 2 of ...)" should say "for finite `m >= 3`", since the proof allows `m = oo` and the cited page does not give the exact finite residual of the infinite cover.

## Prior art

No source was found that compares the covers with each other. Queries on 2026-12-16 with the built-in web search:

- Deligne central extension Sp(2g,Z) nonsofic Thom 2026 covers degree m comparison relative soficity metaplectic "sofic" arXiv 2612.24298
- preimage of Sp(2g,Z) in m-fold cover of Sp(2g,R) embeds in km-fold cover of Sp(2gk,R) diagonal block embedding central extension divisibility non-residually finite quotients

Closest:

- A. Thom, arXiv:2612.24298: Corollary C and the remark after it (`E_g` and `E_g/mZ`, `m >= 3`, are not sofic for `g >= 5`), and the end of Section 5.2. The word "cover" occurs in the text only for the covering group and the covering map; different quotients are not compared.
- P. Deligne 1978; D. W. Morris's note (2009); arXiv:2105.11158, which states that the finite residual of `E_g` is `2Z` for `g >= 2` (read in a summary).
- The step in part 3, that the diagonal map into `k` blocks multiplies the generator of the fundamental group by `k`, is standard. No page with the embedding of the covers was found.

This is a short search, not a proof of novelty.

## Weakest point

Everything except part 3 and the direction "if" rests on one preprint of December 2026.
