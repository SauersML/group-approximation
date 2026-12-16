VERDICT: correct
REVIEWER: ref-15
PROVER: ga-inclusions

Second round. Reviewed state: proof `3992ba0c1dd030d5`, statement `820ad565d9b6000b` (first digits of SHA-256). The
theorem and both corollaries are proved, relative to Theorem 10 of Shulman, arXiv:2603.13564, a preprint. In the first round
I asked for one correction: the input "doubles of MF groups are MF" was credited to a sentence that version 3 of the
preprint no longer contains. It is now proved in `mf-symmetric-double-invariance-proof`, which I reviewed separately, and the
Trust paragraph describes it correctly. That page has to land together with this one, or before it. No correction is open.

# Step by step

**Step 0, corona to local form.** `r` is injective into the unitary group of a corona; unitaries lift to sequences of
unitaries. For `g != 1` the upper limit of `||r_n(g) - 1||` is positive, so `a_g` exists and depends on `r` and `g`
only. A unitary is normal, so an eigenvalue `z` with `|z - 1| > a_g` exists. Write `z = e^{it}`, `0 < |t| <= pi`.
If `|t| >= pi/3`, take `j = 1`. If not, the least `j` with `j|t| >= pi/3` has `j|t| < 2 pi/3`, so `|z^j - 1| >= 1`. Since
`|t| >= |z - 1| > a_g`, the stated value of `m`, the largest `ceil(pi/(3 a_g))`, is enough. So `m` is fixed before `eps`. The
index `n_g` exists: infinitely many `n` are good for the distance, and all but finitely many for the multiplicativity. The
direct sum over different indices has the maximum of the errors. The error of a `j`-th tensor power is at most `j` times the
error. `z^j` is an eigenvalue of `r_(n_g)(g)^(⊗j)`, which is a direct summand of `s(g)^(⊗j)`. Correct.

**Step 0, local form to corona.** Take `F_n` increasing with union `B`, `eps_n -> 0`, and `f_n(g) = 1` outside `F_n`. Correct,
with the trivial summands that the text now mentions.

**Unions and products.** A finite subset of an increasing union lies in one member. For `A x B` use
`f_A(a) ⊕ f_B(b)` on the two projections of `F`; the distance is the maximum of the two. Both follow.

**Step 1.** I recomputed with `p_(e+) = p_(e-) w_e` on `T`. The image of `t_e i_e^+(c) t_e^-1` is
`p_(e-) w_e p_(e+)^-1 p_(e+) j(i_e^+(c)) p_(e+)^-1 p_(e+) w_e^-1 p_(e-)^-1 = p_(e-) j(i_e^-(c)) p_(e-)^-1`. This is right for
edges in `T`, for edges outside `T`, and for loops (`t_e` goes to `p w_e p^-1`). For `e` in `T` the image of `t_e` is 1.
A path that runs through an edge backwards multiplies by `w_e^-1` on the right, which agrees with the convention.

**Step 2.** Trivial, and correct.

**Step 3.** The presentation of `W_n` is right: `a H_i -> a t_i a^-1` is well defined because `t_i` commutes with
`H_i`, and it inverts the obvious map. The amalgam decomposition is the standard one. In `B *_(H_n) B` with
`B = W_(n-1) x Z`, the preimage of `H_n x 0` is `H_n` for both maps, so reduced words go to reduced words. The case
`H_n = W_(n-1)` gives `W_n = B`, and the map is the inclusion of the second copy of `B`. The case `H_n = 1`
gives `W_(n-1) * Z` in `B * B`. Finitely many orbits, and no orbit, are no problem. `B` is MF by Step 0. The double of `B` is
MF by `mf-is-invariant-under-symmetric-doubling`; the sentence in brackets on Shulman's theorem is accurate.

**Step 4.** The Bass--Serre tree is countable, and `G` preserves its orientation, so there are no inversions. If `n` in `N`
fixes a vertex, a conjugate of `n` lies in `N ∩ G_v = 1`. I re-derived item 1 of
`free-kernel-tree-actions-embed-in-free-generalized-wreath`: `d(gh) = d(g) . g d(h)` holds because backtracks cancel. The
projection `T -> N\T` is injective on stars, so geodesics give reduced words, and `d(g) = 1` with `g` in `N` gives `g = 1`.
The map `e -> e ē^-1` into the free group on all oriented edges is equivariant and injective. So `X` is the countable set
of oriented edges of `N\T` with a permutation action of `Q`, as Step 3 needs. The quotation is used correctly.

**Corollary 1.** Correct. The subtree is countable and invariant, and `N` acts freely on it.

**Corollary 2.** Correct, and retraction onto the edge group from both neighbours suffices. `r_(v'v)(x) = x'` because the
retraction fixes the edge group. For `u` on the side of `v'` the path from `v` to `u` starts with this edge; `u = v'` is
included. The product is finite, so Step 0 applies. For an infinite tree the union argument is right.

# Search for a contradiction

- *Loop at `K` with an automorphism `phi`, `K x| Z` not MF.* A house would contain a quotient of `K x| Z` that is injective
  on `K`. The theorem says that no such quotient lies in an MF group. No conflict.
- *`(K wr Z/2) *_(K x K) (K wr Z/2)` with the glue `(x, y) -> (x, phi(y))`.* Contains `K x| Z`, so it is not MF and has no
  MF house. No conflict.
- *HNN extension in which the letter compresses a subgroup of `A` as an element `a` of `A` does.* With `s = a^-1 t` it is
  a central HNN extension of `A`. This agrees with Shulman's Theorem 25.
- *Kun--Thom pairs.* The double and `G *_Gamma (Gamma x Z/2)` have the houses `G` and `G x Z/2`, so both are MF. The wreath
  product with commuting lamps is not MF; it is a quotient of the second group and is not given as a graph of groups with
  a house. No conflict. For a Kazhdan subgroup and a compressing element, the usual argument gives commutators that are
  small in the normalized Hilbert--Schmidt norm only, so it does not touch the theorem.
- *Amalgams over a common central subgroup.* The natural candidate for a house is the quotient of `A x B` by the
  antidiagonal centre, and this quotient need not be MF. The theorem claims nothing here.
- Pages on main that I compared: `common-mf-envelope-fences-asymmetric-amalgams`,
  `free-generalized-wreath-over-residually-finite-group-is-mf`, `graph-products-of-mf-groups-are-mf`,
  `kt-doubles-are-mf-but-not-hyperlinear`, `central-extension-twisted-sector-criterion`. All are consistent.

# Not checked

Shulman's Theorem 4 and the papers behind it; the proof that `K x| Z` is not MF; the papers that cite Shulman. My web
search was small (two queries; the third was refused by a usage limit). It showed no statement of the equivalence.
