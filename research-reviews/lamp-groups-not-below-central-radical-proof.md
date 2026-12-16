VERDICT: correct
REVIEWER: ga-inclusions-ref-9
PROVER: ga-inclusions

This review describes the final version (shasum):

- `55f89c9430770283825a613d8f94d00cc8cf66da` T11-claim.md (`lamp-groups-are-not-below-groups-with-central-radical`)
- `4edfdf34c24de9285c7f13e6a2ffc831b5bf666b` T11-proof.md (`lamp-groups-not-below-central-radical-proof`)

The proof is unchanged since the first reading. The first version of the claim had the shasum `db3d33b0d19ef308320f81c22ad03fb8bf56daf7`; all differences were read.

The proof uses Sections 1 and 2 of `lamps-in-the-radical-keep-the-full-degree-proof`, read in the version with shasum `8261f2b7085266605df6a9a269cfab26e68899ca`. The parts of these two sections that are used here were checked, and they are right. The rest of that proof was not refereed here. The theorems of Kun and Thom (arXiv:2608.06222) are taken as correct.

## What was checked

All by hand.

**The point `sigma Gamma`.** All entries of `sigma^(-1)` are positive. So each `x_i` is a product of positive powers of all `y_l`, hence `S` is contained in `O`, and `Gamma = SL_r(S)` is contained in `SL_r(O)`, the stabilizer of `sigma Gamma` in `N`. (Suslin's theorem gives `SL_r = EL_r` for both rings.) So `Gamma` fixes `sigma Gamma`.

**Finite orbits.** Let `n` be any element of `N`. As `R = O[y^(-1)]`, there is an `e` such that `n` and `n^(-1)` have entries in `y^(-e) O`. The ideal `(x_1, ..., x_d)` of `S` lies in `y O`. So if `gamma` is `1` modulo its `2e`-th power, `n^(-1) gamma n` has entries in `O`, and `gamma` fixes `n sigma Gamma`. These `gamma` have finite index in `Gamma`. So the argument given for `P_k` does hold for every point of the fibre, as the proof says. Nothing about the special choice of `n_k` is used.

**The configuration `m`.**
- `Gamma P` does not contain `sigma Gamma`, since this point is fixed by `Gamma`.
- `Gamma P` and `sigma Gamma` are in one fibre, and the sum of `m` over it is `0`. So `m` is in the radical.
- `Gamma` permutes `Gamma P`, so it fixes `m`. The value at `P` is `a`, so `m` is not `0`, also if `|Gamma P| a = 0`.
- If all of `N` fixed `m`, then its support would be a finite nonempty `N`-invariant subset of an infinite orbit. So some `n` in `N` moves `m`. Correct. The fibre is infinite, since the points `e_12(y_1^(-j)) sigma Gamma` are different for different `j >= 0`.

**Labels in the radical do not change when the point moves.** At `s_k(q) i` the label of `phi_k(q) phi_k(r) phi_k(q)^(-1)` is `h_i(q) h_i(r) h_i(q)^(-1)`, for almost all `i`. By the Lemma `h_i(r)` is in `Rad(H)`, which is central, so this is `h_i(r)`. Here it matters that the whole of `H` centralizes `Rad(H)`, since `h_i(q)` is an arbitrary element of `H`. Correct.

**The two functions.** The permutation part of `m` fixes almost all `i`, so `h_i(n m) = h_i(n m - m) h_i(m)` without a shift. `n m - m` is in the radical and is not `1`, so its label is not `1` at a share at least `c - o(1)`. Correct.

**The random function `chi`.** Two different labels get independent values, which differ with probability `1/2`. The mean share is at least `(c - o(1))/2`, so some `chi_k` is good enough. The sets of exceptional points in `h_(s_k(q) i)(q r) = h_i(r)` do not depend on `chi_k`, so one choice serves all `q` and `r`. It is not claimed, and not needed, that `r -> z_r` is a homomorphism. Correct.

**Theorem 4.1.** `s` has trace `0` on `q != 1`, because of the sofic approximation of `Q`. `z_m` commutes with `s(Gamma)`, as `Gamma` fixes `m`. So it commutes with `s(g Gamma g^(-1))` for all `g` in `Q`, and these generate `N`. Then `z_(n m) = z_m`, which contradicts the distance `c/2`. Correct.

**A test of the hypothesis.** If the radical of `H` is abelian but not central, the proof stops at `h_i(q) h_i(r) h_i(q)^(-1) = h_i(r)`. It has to stop there: `W_A` is below itself, and its radical is abelian.

**The example.** For `m = 4` and `g >= 5` the radical of `E_(g,4)` has order `2`, and the radical of `W_(Z/2)` is an elementary abelian 2-group. It embeds in a power of `Z/2`, so it satisfies every quasi-identity of `Z/2`. So Theorem 2, part 2, of `imitation-order-carries-the-sofic-radical` gives no obstruction to `W_(Z/2) <= E_(g,4)`. The first statement of that theorem gives none either: a random homomorphism to `Z/2` keeps each element `!= 0` with probability `1/2`. The sentence is right for the relation `<=`. (For `<=_1` the radicals do decide, since an infinite group does not embed in `Z/2`.)

**The consequence.** Right: if `L` is below `W_(Z/2)` and has central radical, then `W_(Z/2)` is not below `L`.

## Required changes

None.

## Changes made after the first reading

All were recommended by the referee.

- The title now says "by a central extension of a sofic group". The claim explains why these are exactly the groups with central sofic radical: if `H/Z` is sofic with `Z` central, then `Rad(H)` is contained in `Z`; and `H/Rad(H)` is always sofic. Correct.
- The example now holds for all `g` and `m`, also for the infinite cover and the stable groups, because `Sp(2g,Z)` is residually finite and the stable group is a union of such groups. It does not depend on Thom's preprint. Only the statement that the radical has order `2` for `m = 4` and `g >= 5` does, and the claim says so. Correct.

## Changes still open

None is required. Two small wordings: in the example, "since they are central extensions of `Sp(2g,Z)`, which is residually finite"; in the proof, after "some `n` in `N` moves `m`", the reason "since otherwise its support would be a finite `N`-invariant set".

## Prior art

No separate search was made for this result. In the searches made for the related claims (see the reviews of `sofic-radical-does-not-determine-the-imitation-degree` and `symplectic-covers-are-ordered-by-divisibility`) no source on imitation between lamp groups and central extensions was seen.

## Weakest point

The proof depends on the first two sections of another new proof. The part that is needed is short and was checked here. The rest is the argument of `sofic-radical-does-not-determine-the-imitation-degree` with a central label in place of a coordinate set.
