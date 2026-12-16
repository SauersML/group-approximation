VERDICT: correct
REVIEWER: ga-inclusions-ref-8
PROVER: ga-inclusions

This is a second reading. It describes the final versions with the checksums below. The first reading was of `df2b9810...` (claim) and `74ed17bf...` (proof). Both files were read again as a whole.

## Files read (shasum, SHA-1)

- T3-claim.md `2f7e78404be78f975edeb3ff42c6b33b6dd628bc`
- T3-proof.md `c1c4d634bcdad76773be14c0f021acf68465e956`
- used from T1: T1-claim.md `b13437ecb25bb44e369838749715efdddda39d6c`, T1-proof.md `66b152e5f02890600bb2e4a7fff31af44c6c77b8`

The theorems of Kun and Thom, arXiv:2608.06222v3, were taken as correct. Only the quotation and the hypotheses were checked.

## What was checked, and how

By hand. The survival probability `1 - 1/p` of random characters was also computed exactly for five small groups.

**Theorem 4.1 of Kun and Thom.** It reads: if `Gamma` is infranormal in `G`, both have property (T), and `sigma : G -> S_U` is a sofic representation (Definition 2.1: trace `0` on all `g != 1`), then the centralizer of `sigma(Gamma)` is normalized by `sigma(G)`. It does not ask that `Gamma` is not normal, nor that `G` is infinite or residually finite. If `Gamma_1` is normal in `G_1`, the statement is true for a trivial reason, since `sigma(G_1)` normalizes `sigma(Gamma_1)`. So the use for the images is safe. The hypotheses hold: property (T) passes to quotients; `rho(t) Gamma_1 rho(t)^(-1)` is in `Gamma_1` for each compressor `t`, and these `rho(t)` generate `G_1`; and the inclusion of `G_1` in the universal sofic group has trace `0` off `1`, because this was arranged for all of `L`.

**`N`.** `EL_r` of the Laurent ring is the normal closure of `Gamma`: every nonzero exponent vector is `A(k e_1)` with `A` in `SL_d(Z)` and `k >= 1`. The quotient `G/N` is `SL_d(Z)`.

**Section 1.** The substitution `g = h^(-1) g'` is correct and gives invariance of `rho(a_x)` under all `h Gamma h^(-1)`, so under `N`. The `N`-orbits on `G/Gamma` are the fibres over `G/N`. Differences `a_x - a_y` in one fibre generate the configurations with fibre sums `0`, for every abelian `A`. The argument does not need `a` to be an involution. The quotient is `A wr_(G/N) G`, and `(f, g) -> ((f, gN), g)` is an injective homomorphism to `(A wr G/N) x G`. Both factors are sofic (Hayes and Sale, arXiv:1601.03286, for the restricted wreath product; `G` is residually finite by Theorem E). `A` may be infinitely generated.

**Section 2.** For order `p^k`: `f` is multiplicative on the cyclic group of `r`, so `f(r)` has order exactly `p^k` in a direct sum of copies of `B`, and some coordinate has this order. For infinite order: `M! b != 0` excludes all orders `<= M`. Both correct.

**Section 3.** `chi_p(t)` is uniform on the image of the evaluation map, which is a nontrivial `p`-group, so it is `0` with probability at most `1/p`. Different primes do not cancel in `B`. For `u != 0`, `|T| f(u, t) = |T| l(u) b != 0` by the choice of `b`. The random homomorphism is uniform on a finite set. `f_*` is a homomorphism of wreath products because `G` only permutes coordinates. The model has defect `0`. The bound `1/2`, and `1` for torsion-free `A`, are correct. The case that `A_0` is trivial is harmless.

**Quasi-identities.** Both directions are correct.

**Examples, one by one.**
- `Z/m` against `Z/n`: correct (also for `m = 1` or `n = 1`, directly). The chain of the `W_(Z/2^k)` is strict.
- `W_Z` against `W_(Z/n)`: correct in both directions. The two groups with sums of all `Z/2^k` and of all `Z/3^k` are incomparable and both lie above `W_Z`.
- `A_P`: correct for all sets, also infinite ones, because `A_P` has no elements of infinite order. For empty `P` the group is `G`, which is sofic; this is outside the theorem ("nontrivial `A` and `B`") but clear.
- `W_(Q/Z)` is above all `W_A`: correct.

**Free products.** `R = Rad(W_A)` is infinite, since there are infinitely many fibres with at least two points. `Rad(C)` contains `R * R`, which contains a free group of rank 2. Correct.

**Open question.** The radical would satisfy `x^2 = 1`, so it is an elementary abelian 2-group. Correct.

## Changes since the first reading

Nothing was required. The three suggestions on wording were taken: "a set of continuum many pairwise incomparable degrees", with the remark that these groups are not finitely generated; the proof now says that Theorem 4.1 needs only property (T) and infranormality; and `q` is a prime power. The new wording is correct. The mathematics did not change. Nothing further is required.

## Prior art

Kun and Thom treat lamps `Z/2` only and prove that the group is not sofic. No computation of the sofic radical for general lamps and no comparison of different lamps was found. The queries are in the review of `imitation-order-carries-the-sofic-radical`.

## Weakest point

Everything rests on Theorem 4.1 of a recent preprint, used for quotients of the pair. The use is within its statement.
