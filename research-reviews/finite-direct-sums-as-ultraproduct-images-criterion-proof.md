VERDICT: correct
REVIEWER: an AI agent (general-purpose) that had no part in the proof
PROVER: ga-logic

# Review of finite-direct-sums-as-ultraproduct-images-criterion-proof

The reader saw the statement and the proof, not the claim page. The verdict below is printed as the reader wrote it. R1 to R4 and R6 are now in the text. R5 concerns a note to the reader that is not on main.

---

CORRECT AFTER SMALL REPAIRS

I found no error. All the repairs are added sentences. No step has to change.

Repair that should be made:

R1. Section 4, Step 4. The text says that `R_(n,m) Z` on `E ⊗ M_i` "is a square matrix" with respect to a basis of `E`.
As written, `R_(n,m) Z` is an `r_n x dim E` matrix. Its values lie in `E ⊗ M_i`, but its columns need not lie in `E`.
Fix: choose a linear projection `pi : (k_p)^(r_n) -> E`. On `E ⊗ M_i` the maps `R_(n,m) Z` and `pi R_(n,m) Z` agree, because the
values already lie in `E ⊗ M_i`. The second one is a square matrix, and its augmentation is `pi e(R_(n,m)) Z = 1`.

Repairs that only help the reader:

R2. Step 3. Say why the limit can be taken over a sequence: a countable module over a countable ring is countably presented,
and a map from a finitely presented module to a flat module factors through a finitely generated free module.
R3. Step 2. Say that each `Q_a` in the chain is pure in `Q'`, that one picks a countable pure submodule of the flat module `Q'/Q_a`,
that its preimage is again pure, and that unions of chains of pure submodules are pure.
R4. Section 2. If only finitely many `j` lie outside `E`, fill up with trivial groups. Theorem 3 is stated for `i in N`.
R5. statement.md, Theorem 2, last bracket. The clause "unless the derived lengths are bounded after leaving out finitely many"
is empty: each summand has a finite derived length, so leaving out finitely many changes nothing. It can also be misread as
"if bounded, then it is an image", which is not claimed and not proved for infinite summands. Delete the clause.
R6. The header of proof.md has `requires: []`, but the proof uses Theorem A of the other page. I do not know the convention.

## 1. Line by line

**Lemma 1: correct.** Each `W_n` has finitely many coefficients, so representatives can be chosen. The equation for `y_n` holds
at all `i >= n`. This set is cofinite, so it is in `U`. The downward recursion starts at `y_(i+1)(i) = 1`.

**The sets L: correct.** Nontrivial elements of different free factors generate a free group freely. `d_s * d_t = d_(s+t)`
follows by induction on `s`. `x^m * x^n = x^(mn)`.

**Theorem 2: correct.** `v_n` is in `L` for `n >= 1`, so it fails in infinitely many `A_j`, and a new `j_n` exists. For `n = 0`:
if almost all `A_j` were trivial, every word of `L` would be a law in almost all of them. In the coordinate `j_n` the word `u_n` is a
law, so `h_n = B_n`. The earlier `B_m` are 1 there because the `j_m` are different. So `h_0 = v_n(B_n) != 1` there, for every `n`.

**"Only if": correct.** Theorem A is cited correctly. It is stated for any family with infinitely many finite, not nilpotent members,
and for images of nonprincipal ultraproducts of countable families. Passing to a quotient is allowed. Finite nilpotent groups have
laws of both kinds. The union of the three finite sets is `E`. Countability of `J` is not used.

**Section 2: correct.** Bounded exponents give finitely many primes. The product trick uses the same `U` for all factors, and this is
possible. `K_(te) = 1` follows by going down the derived series. `H_k` has a series of length `k` with factors of exponent `p`, so it is
solvable of finite exponent, so locally finite. The `n(y)` generate `G`. The case `k = 1` is linear algebra.

**(3.1): correct.** I recomputed it. `D = I(K)/I(R)I(K)`, and the kernel of `D -> I(K/R)` is `I(R)/I(R)^2 = R/Phi(R)`, by `r -> r - 1`.
The map to pairs is a homomorphism by the product rule. The coset argument shows that it is onto. The map `R/Phi(R) -> D` is linear
for conjugation: `d(g r g^-1) = g d(r)`. Section 5 needs this. The text for free groups is correct too. Different elements of `H` are
different at almost all places, so `A` embeds in `*(k_p[F_k])`. `W_0` is an `A`-submodule, and all pairs over `H` have `w in W_0`.

**(3.2): correct.** Finite subgroups of the locally finite group `H` are directed, and `A ⊗_A Q` is the limit of `A ⊗_(k_p[B]) Q`.

**(3.3): correct.** `B(n)` has the right multiplication table at almost all places. `k_p[B]` is finite, so the ultraproduct commutes with
`k_p[B] ⊗ -`. The ultrapower of `k_p` is `k_p`.

**(3.4): correct.** `k_p[B]` is Noetherian and self-injective, so free modules of any rank are injective, and `A` splits off over `k_p[B]`.
The splitting depends on `B`, but (3.2) needs no common splitting.

**(3.5): correct.** `A ∩ *I(F_k) = I(H)` because the augmentations agree on `A`. The kernel of a map from a flat module onto a flat
module is flat.

**(3.6): correct.** The image of `F(X_0)` in `F_k` is a finite `p`-group, so `I(Q_0)` is nilpotent and Nakayama works. A surjective
endomorphism of the finite module `C` is bijective. Independence of `m` elements of `H_1` is a finite condition, because `k_p` is finite.
So it holds at almost all places. The quotient by `A^(Y)` is a limit over finite subsets of `Y`. `Y` may be uncountable; no harm.

**Lemma 4, Step 1: correct.** `Q` is flat, so `A' ⊗_A P` stays exact. The adjunction is the usual one. `G^k` is countable.

**Lemma 4, Step 2: correct.** Standard facts, valid over every ring and for left modules. See R3. Eklof's lemma needs no commutativity.

**Lemma 4, Step 3: correct.** `Ext^1` of a direct sum of free modules is 0, so `Ext^1(Q',N)` is `lim^1`. I checked the order of the products:
for left modules `phi(e_i) = sum_j a_ij phi(e'_j)`, so the matrices act from the left on columns, in the order `R_n R_(n+1) ...`.
The tower consists of abelian groups, so Mittag-Leffler gives `lim^1 = 0`. See R2.

**Lemma 4, Step 4: correct after R1.** For `i > q` the image of `N^(r_l)` is exactly `E ⊗ M_i`, and `1 + (nilpotent)` is bijective. The nilpotency
index may grow with `i`; this does no harm, because `l` and `q` do not depend on it. The images are direct sums of their coordinates, because `N^(r_m)`
is a direct sum and the matrices act coordinatewise. So equality in every coordinate gives equality.

**Section 5: correct.** `W_0 -> D` exists by the pullback, since `W_0` is flat. The correction on `A^(Y)` has values in `N` and extends, since
`W_0/A^(Y)` is flat. `f_(k+1)` is a homomorphism: `t(w + h w') = t(w) + h t(w')` for `h in H`, by `A`-linearity. It is defined on all of `H_(k+1)`,
because every pair `(w,h)` has `w in W_0`. It takes `y` to `n(y)`.

**Section 6: correct.** The `(c+1)`-fold commutators vanish, so `z V = 0`. `z != 0` in the group algebra of `<b_1..b_c>`. The elements `z b''`
have disjoint supports. `|B''| >= p^n/(q p^c)` tends to infinity.

## 2. Attempts to break it

- **Abelian groups.** A torsion abelian group is cotorsion exactly if it is bounded plus divisible. For sums of finite abelian groups this gives
  "bounded after finitely many", the same as the theorem. `sum of Z/p over all p` is excluded, `sum of Z/p^2` is allowed.
- **One infinite group.** Let `V = k_p[B]` with `B` infinite elementary abelian with basis `b_0, b_1, ...`, and `K = V x| B`. `K` is not an image.
  Proof: take `h_n = 1_V [h_(n+1), b_n]`, where `1_V` is the unit element of `k_p[B]`. Then `h_0 = 1 + z_1 + ... + z_m + z_(m+1) v` with
  `z_j = (1-b_0)...(1-b_(j-1))`. `h_0` lies in the group algebra of a finite subgroup. Killing all `b_i`, `i >= m`, for large `m`
  gives `h_0 = 1 + z_1 + ... + z_m` for all large `m`. So `z_(m+1) = 0`, which is false.
  The proof under review fails here at the right place: in Step 4 the coordinates `i <= q` need `M_i` finite. For `V` the images `z_m V` decrease for ever.
- **Consistency.** `K` must not be a quotient of the group `G` of Section 6. It is not: images of the `N_n` in `K` would commute with each other
  and generate `K`, so they would be finite normal subgroups. But every nontrivial normal subgroup of `K` is infinite.
- **Same trick against Section 6.** In `G` each `b_n` acts on finitely many summands only. In almost all coordinates `1 - b_0` is 0, so `h_0` has
  finite support. No contradiction arises. If the factors are units, one can solve forward from `h_0 = 1`, again with finite support.
- **Unbounded derived length.** Then no `s` exists and Section 2 stops. Theorem 2 shows that the statement is false there. The condition is not empty:
  for some `p` there are finite groups of exponent `p` with unbounded derived lengths (Razmyslov).
- **`k = 1` to `k = 2` by hand.** For `F` of rank 2 and `p = 2`: `|F_2| = 4 * 2^5 = 128`, and the pairs also give `4 * 2^(8-3) = 128`. Infinite systems
  `v = c_1 + (1-h_1)(c_2 + (1-h_2)(...))` in the kernel of `H_2 -> H_1`, with `c_i, h_i` made from `Y`, have finitely supported images, because
  the `T_i` are disjoint. Nonstandard products of commutators are not products of finitely many commutators, so `f_2` has free choices there.
- **Is "direct sum" used?** Yes. The kernel `N` is the direct sum, `G^k` is countable because it is a direct sum, and in Step 4 the finitely many
  matrix entries act trivially on almost all `M_i`. For a product all three fail.
- **External and internal.** `A`, `A^(Y)`, `I(H)`, `W_0`, `t` and `f_k` are external. The proof never treats them as internal. Only finite sums
  over `A` are used. Los is applied only to finitely many elements at a time.
- **Computation** (`ref_step4.py`, started by `ref_r.py`): random towers for Step 4 with `p = 2`. Klein four group: 1115 cases, dihedral group of order 8:
  1087 cases, no failure. `E` was not 0 in about 330 of each. Control with a group of order 3, not a 2-group: 63 failures in 1106. So "p-group" is needed.

## 3. Literature

Searches (four):
1. homomorphic images of nonprincipal ultraproducts of groups Bergman
2. flat modules countable ring Ext vanishing Mittag-Leffler lim^1 cotorsion direct sum of finite modules
3. Bergman question torsion groups homomorphic image of ultraproduct finite exponent solvable locally finite groups
4. Corson "homomorphic images of ultraproducts" direct sum of finite groups cotorsion torsion groups not image

I also opened two papers: Corson, arXiv:2503.09228v2 (J. Algebra 681 (2025) 306-317), through an automatic summary; and
Conner, Corson, Kent, arXiv:2607.01411, pages 6 to 11.

- **The exponent part of "only if" is published.** Corson, Corollary 23 in v2: a direct sum of bounded torsion groups with unbounded exponents is not such an image.
  Theorem 2 for the powers `x^m` gives this again. It must be credited. Corollary 18 of 2607.01411 overlaps with it.
- **Lemma 1** is a version with several unknowns of a known property ("Higman-complete", Corson, Definition 8 and Lemma 11). Credit it.
- **The abelian case** is known: cotorsion groups (Corson, Proposition 10).
- I found nothing on laws in general, derived length, nilpotent summands, or positive results for infinite nonabelian torsion groups.
  So the "if" part and the derived length part were not found in print. No published theorem that I saw contains the result, or gives it in a few lines.
- Lemma 4 uses standard tools (flat modules over countable rings, Eklof, Mittag-Leffler). The use here seems to be new.
- According to the summary, Corson asks if there is a bounded torsion group that is not such an image. Theorem A and Theorem 2 both answer this with yes.

## 4. What I did not check

- The proof of Theorem A was only skimmed. I checked the statement and the citation.
- Standard theorems were used from memory: Lazard, Eklof, purity, Mittag-Leffler, Razmyslov.
- I did not read Corson's paper myself, only the summary, and pages 1 to 5 of 2607.01411 not at all. I did not open arXiv:2607.22303.
- Four searches do not settle novelty.
- Uncountable families in the "if" direction are not claimed and were not studied.

---

**Afterwards (author).** The author checked R1: the values of the map lie in the subspace already, so the projection changes nothing. The author also read the corollary on direct sums of bounded torsion groups and the definition of Higman-complete groups in the source of arXiv:2503.09228. The numbers of the corollaries differ between versions, so the page quotes them without a number. The scripts named above are not on main. The reader has not seen the claim page, nor the text after the repairs.

The reader's proof that the wreath product of `Z/p` with an infinite elementary abelian group is not an image was checked by the author, step by step.

Searches of the author (WebSearch, only summaries read):

1. direct sum of finite groups homomorphic image of ultraproduct of groups
2. infinite systems of equations over solvable groups of finite exponent, locally finite p-groups
3. ultrapower of a free group, solvable quotients, relation modules, flat modules over group rings
4. countable cotorsion modules over group rings, direct sums, Mittag-Leffler, locally finite groups

The section titles and theorems of *Nonstandard free groups*, [arXiv:2602.02933](https://arxiv.org/abs/2602.02933), were looked through as well. It describes ultrapowers of free groups, but we saw nothing on their solvable quotients.
