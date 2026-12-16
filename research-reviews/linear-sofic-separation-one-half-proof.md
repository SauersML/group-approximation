VERDICT: correct
REVIEWER: ga-inclusions-ref-5
PROVER: ga-inclusions

This is the second version of the review. It covers the files with the checksums below, which replace `e1f0fdc8...` (claim) and `012aa85f...` (proof).

## Files read (shasum, SHA-1)

- A-claim.md `02ad60f3bb02d51cf45b961211847ec626f9620f`
- A-proof.md `b746a81126178f1296efe0d4ef31878a2a566627`
- Text of arXiv:1212.6780v1 `498eb2eb363f419519cc7a3944cc5b5f42d56992`
- Text of arXiv:1309.7830 `1b1689f9ac8982bbbd07de6bf99db7a43c5b147c`
- Text of arXiv:2112.10111v3 `77b3b041ad1d905b2798b248f1c9d951275fb7c6`

## What changed since the first version

- A-claim.md: only the credit paragraphs. A-proof.md: only Step 4. I undid the new passages and got the old checksums back, so nothing else changed, and the earlier check of Steps 1 to 3 still applies.
- The three points of the first review are settled: Theorem C, Proposition 6.2 and Proposition 6.4 of arXiv:2112.10111 are now credited for part 3; Step 4 now uses `c - eps`; the first credit sentence now speaks of the rank metric.

Nothing further needs a change.

## Smaller points, optional

- Lemma 1 for two single Jordan blocks (the tensor product of blocks of sizes `s <= t` has `s` blocks, in every characteristic) is known: Stolz, Theorem 3.7, and Hayes and Sale, arXiv:1608.02610, Theorem 4.5; both refer to Iima and Iwamatsu for positive characteristic. The proof by counting homomorphisms is short and complete, but a pointer would be fair.
- Adding an identity block before taking tensor powers is also in arXiv:2112.10111 (Section 2.1, operation 3, and Proposition 2.4). The recursion `x -> x^2 + (1 - x)^2` is in arXiv:1212.6780, Proposition 5.3, and in Stolz, Proposition 3.11.
- Hayes and Sale, in the proof of their Proposition 4.4, use the constant `1/4` over an arbitrary field, quoting Theorem 5.10 of arXiv:1212.6780, which is stated and proved over `C`. It is not `1/2`, but it is an earlier printed constant for every field besides `1/8`.
- The credit says that Proposition 6.4 is "stated there over `C`". The same is true of Proposition 6.2; the authors say in the proof of Theorem C that its proof works over every field.
- Step 3, "We may assume `delta <= 1`": this is automatic, since `l <= 1` always.

## What was checked, and how

**Step 1.** By hand, line by line.
- `a(b, k)` counts blocks of size at least `k`; the sum over `k` of these numbers is the sum of the block sizes, so the total is 1. The maximum is reached at `k = 1`.
- Lemma 1: `(A x)(B y)^T = A (x y^T) B^T`, so the action is `X -> A X B^T`; the kernel condition is `A X = X (c B^(-T))`. The identity `c B^(-1) - b = -b B^(-1) (B - c/b)` is right and the factors commute, so the block sizes agree. A matrix and its transpose have the same Jordan type in every characteristic. The dimension `min(i, j)` of the space of homomorphisms holds over every field. The double count of `min(i_s, j_u)` is right.
- No separability is used, since the argument takes place over an algebraic closure and ranks do not change under field extension. Tested on the inseparable case: characteristic 2, `A` the companion matrix of `x^2 - t` over the rational functions in `t`, one block of size 2 with eigenvalue `sqrt(t)`. For `c = t` Lemma 1 gives `4 (1/4 + 1/4) = 2`. Directly, the condition is `A X = X A^T`, whose solution space has dimension 2.
- Lemma 2: `(b, k) -> (c/b, k)` is a bijection of the index set for `c != 0`; Cauchy-Schwarz gives `q`. In the case `x < 1/2` one gets `2q - 1 < 0`, so the value is 0. In the case `x >= 1/2` the other terms are nonnegative with sum `1 - x`, and the algebra is right.

**Step 2 (part 1).** `M(C) = 1 - l(A)/2` holds because the eigenvalue 1 has share at least `1/2` and every other at most `1/2`. The induction uses that squaring is monotone on `[0, 1]`. Edge cases: `m = 0` gives equality `l(A)/2`; `A = 1` gives 0 on both sides; `l(A) = 1` gives `1/2` for all `m`.

Direct computation compared with part 1:

| field, matrix `A` | m | value of `l` | bound |
|---|---|---|---|
| characteristic 2, block of size 2, eigenvalue 1 | 0, 1, 2 | 1/4, 3/8, 15/32 | 1/4, 3/8, 15/32 |
| characteristic 3, block of size 2, eigenvalue 1 | 0, 1, 2 | 1/4, 3/8, 65/128 | 1/4, 3/8, 15/32 |
| characteristic 3, block of size 3, eigenvalue 1 | 0, 1 | 1/3, 1/2 | 1/3, 4/9 |
| characteristic 2, blocks of sizes 1 and 2, eigenvalue 1 | 0, 1 | 1/6, 5/18 | 1/6, 5/18 |
| characteristic 3, eigenvalue -1, size 1 | 0, 1 | 1/2, 1/2 | 1/2, 1/2 |
| field of 2 elements, companion matrix of `x^2 + x + 1` | 1 | 5/8 | 1/2 |

I did the last row by hand only. The others come from a small program with exact arithmetic; I also did the `m = 1` entries of rows 1, 3 and 4 and the `m = 2` entry of row 2 by hand. The bound is reached in several cases, so part 1 cannot be improved as a statement about `l(A)` alone.

The program also checked:
- Lemma 1 on 180 random pairs (420 values of `c`) over the fields with 2, 3 and 5 elements, sizes up to 4, all eigenvalues in the field, conjugated by random invertible matrices;
- part 1 for `m = 0, 1` on every element of `GL_2` and `GL_3` over the field with 2 elements and of `GL_2` over the field with 3 elements (222 matrices).

No failure.

**Step 3 (part 2).** The three rules for `l` are right. The choice of `m` is possible because `delta > 0`. Error: at most `2^m` times half of `2^(-m) eps`. Separation: at least `1/2 - (1/2)(2 eps)`. The change to `phi(1) = 1` was checked in all cases, including `g, h != 1` with `gh = 1`, and `gh` outside `F` (harmless, since `phi_0` is defined on all of `N`). `F` with or without 1, `F` empty, `N` trivial, and `N` infinite or uncountable make no difference. All matrices stay over `K`, also when `K` is finite.

**Step 4 (part 3), new version.**
- The assumption "part 2 holds with some `c > 1/2` in place of `1/2`" is exactly the negation of part 3, and it gives `l(phi(g)) >= c - eps`, as written.
- The regular representation gives `l = 1 - 1/ord(g)`, at least `1/2`, over every field, so finite groups are K-linear sofic.
- `W` is invariant: for `v` in `W` the three equalities use the relations for the pairs `(h, x)`, `(g, hx)` and `(gh, x)`, all available because all of `G` is used. `phi(x)` is injective and `W` has finite dimension, so the restriction is invertible, and `rho(1) = 1` follows.
- The last display: the rank drops by at most the codimension of `W`, which is at most `|G|^2 eps n`; this gives the first two inequalities. The third uses `n >= dim W` and that the factor is positive, which is now stated. `W != 0` holds as soon as `|G|^2 eps < 1`.
- Characteristic 2: `(rho(g) - 1)^2 = 2 - 2 rho(g) = 0`, so the rank is at most `(dim W)/2`. With `|G| = 2` the display gives at least `(c - 5 eps) dim W`, a contradiction for small `eps`.
- Other characteristics: commuting involutions are diagonalizable together over `K`; a nontrivial character takes the value `-1` exactly `2^(k-1)` times. First choose `k` with `2^(k-1)/(2^k - 1) < c`, then `eps`; the order in the text is right. The letter `k` now has one meaning in this step.

## Credit against the sources

- Arzhantseva and Paunescu: Section 5 is over `C`; Theorem 5.10 and Proposition 5.13 give `1/4`. Correct.
- Stolz: Theorem 3.13 gives `1/8 - eps` in rank length over every field `K`. Correct.
- Mallahi-Karai and Mohammadi Yekta: Theorem A gives `1/2`, its optimality, and `1` for torsion-free groups, over `C`; Remark 5.1 extends this to characteristic zero. Correct. Remark 5.2 is reported fairly. Title, journal, volume and year agree with the published record (Glasgow Math. J. 67 (2025), 245-268).
- Part 3 in characteristic 2: their Theorem C says that `kappa_F(G) = 1 - 1/p` if `F` has characteristic `p` and `p` is the smallest prime dividing the order of the finite group `G`. For `p = 2` and `G` of order 2 this is part 3. "Computes the best constant of some finite groups in characteristic `p`" is a correct description.
- Invariant subspace: Proposition 6.2, same computation. Averaging: the second half of the proof of Proposition 6.4, for `p = 2`. Correct. "Mostly theirs" is fair: in odd characteristic I did not find the statement there, but the same proof gives it.
- "What we did not find in print is part 2 in positive characteristic": this agrees with my own search.
- `1/2` in positive characteristic: I found no source for the lower bound. A recent preprint, Alekseev and Bradford, arXiv:2601.18742, Lemma 3.16, still quotes only constants below `1/8` for a general field, from Stolz. This is evidence, not proof, that nothing better was in print.

Search queries used:
1. linear sofic groups fields of positive characteristic rank metric amplification
2. Mallahi-Karai Mohammadi Yekta "Optimal linear sofic approximations of countable groups" Glasgow Mathematical Journal
3. linear sofic group amenable quotient extension arbitrary field Stolz "Properties of linearly sofic groups" cited by optimal constant positive characteristic
4. number of Jordan blocks tensor powers unipotent matrix positive characteristic normalized rank linear sofic approximation
5. linear sofic groups over finite fields separation constant rank metric "linear sofic" 2025 2026 arXiv characteristic p
6. papers citing Mallahi-Karai Mohammadi Yekta optimal linear sofic approximations; linear sofic approximation fields of characteristic p torsion-free groups
7. Amy Needham linear sofic groups free products Stolz gap thesis 2025

## Weakest point

Nothing in the proof is weak now. The least certain sentence is the last one of the credit: that part 2 in positive characteristic was not found in print rests on a search, and a search cannot prove it.
