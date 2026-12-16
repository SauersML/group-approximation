VERDICT: correct
REVIEWER: ga-actions-ref-2
PROVER: ga-actions

## Taken as given

The statement of `trace-mf-lifts-through-amenable-normal-subgroups`; MF of the spatial tensor product of two separable MF algebras, one of them exact; property A for
countable linear groups over a commutative ring; MF of the reduced algebra passes to subgroups. The files of the last three were not in the folder, so I used the wording in my
instructions.

From `reduced-trace-mf-passes-to-free-product-with-z` the proof uses only that `C*_r(K * Z)` is MF. I marked that proof "incorrect" for a gap in the part on the amenable radical. The part
used here is complete, so this verdict does not depend on the gap.

## What I checked, by hand

**Logic.** 1 => 3 => 4 => 2 => 1 is a full cycle.

**Amenable radical of `S`.** Tits' alternative holds for all linear groups in characteristic zero, also those that are not finitely generated. The identity component of the closure of `M` is connected, solvable and
normalized by the Zariski dense group `S_1`, so it is trivial. `M` is then finite, and a finite-index subgroup of `S_1` centralizes it and is still dense, since `SL_3` is connected.
So `M` consists of scalars `c` in `Z[1/l]` with `c^3 = 1`, and `c = 1`. Projection to the factors handles `S`. The map `K -> S` is onto and `N` is nilpotent, so the
amenable radical of `K` is exactly `N`.

**Dimension.** The projection onto `V_(p,a)` is `(1/p) sum_t exp(-2 pi i a t/p) z(t)`, with trace `|G_p|/p` for every `a`. So the dimensions agree, and the normalized trace on the sum is the
plain average over `a`.

**Trace on `V_(p,a)`.** Only the term with `g z(t) = 1` contributes. This gives `exp(2 pi i a s/p)` for `g = z(s)` and `0` for `g` outside the corner group. I confirmed the
dimension, the sign and the zeros with matrices in a smaller group of the same type, the Heisenberg group mod 3 and mod 5. I did not build `K_0(Z/p)`.

**Central characters.** Example: `l = 2`, `t = 1/2`, `p = 7`. Then `u = 1`, `s = 4`, and `exp(2 pi i 4/7) = exp(pi i) exp(2 pi i/14)`, as the formula says. In general `l^k s = c + p u`, and `l` does not
divide `u` because it does not divide `c`. So `exp(2 pi i u/l^k)` is a primitive `l^k`-th root of unity, and its powers over `0 <= a < l^(k_p)` sum to `0` once `k_p >= k`. The other factor differs from `1` by at most `2 pi A_p |c|/(l^k p)`.
A small script checked the factorization for `l = 2, 3, 5`, five values of `t` for each `l` and five primes from 101 to 1000003. The averages at `p = 1000003` were all below `0.0001`. For small `p` with `k_p < k` they can be large (0.94 for
`l = 5`, `t = 1/25`, `p = 101`), so the condition `k_p -> infinity` is needed.

**Multiplicativity of the section.** `f(g) f(h) = f(gh) z(m)` with `m` an integer that depends on `g, h` and not on `p`. So the defect is `||pi_p(z(m)) - 1||`, at most `2 pi |m| A_p/p`, which tends to `0`. Both requirements on `k_p` can be met, for instance with `A_p`
at most the square root of `p`.

**Traces on `K`.** For `g != 1`, `f(g)` is either not of the form `z(t)`, or it is `z(t)` with `t` not an integer. The two cases are covered by the second and third property. This gives more
than part (b) needs, which asks only for `n` in `N`.

**2 => 1.** The copy `diag(1, B', I_3, 1)` meets `z(Z)` only in the identity.

**Remarks in the statement file.** Magee and de la Salle say, in version 2 of arXiv 2312.03220 and in the published version, that it does not seem to be known whether `C*_r(SL_3(Z))` is MF. The
remark that `K_l * Z` has trivial amenable radical is true; its proof in the other file has the gap named above.

**Counterexamples.** I looked for a failure at `p = l` (excluded), at integer `t` (trivial in `K`), at `a = 0`, and at small `p`. I found none.

## Smaller corrections

1. Ozawa's Theorem 3 (I opened arXiv math/0002185) says that exactness is equivalent to nuclearity of the uniform Roe algebra. The link to property A is due to Higson and Roe. Cite both.
2. For the remark on `SL_3(Z)`, name version 2 of arXiv 2312.03220. The introduction of version 1, as I read it, does not have the sentence.
3. Say that `k_p -> infinity` and `A_p/p -> 0` are used for different properties, and give one explicit choice.

## Weakest point

Part (b) of `trace-mf-lifts-through-amenable-normal-subgroups`, which I took as given. It carries all the information on norms; the construction here supplies only traces and asymptotic multiplicativity.
