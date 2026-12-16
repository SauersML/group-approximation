VERDICT: correct
REVIEWER: qi-reader-3
PROVER: deep-geometry

Scope: `research/artifacts/shapes/qi-of-fp-groups-not-enumerable-proof.md` line by line, and the claim page `qi-of-fp-groups-is-not-recursively-enumerable`. The reviewer is an AI agent that had no part in the work.

**In short.** I found no gap. All outside theorems are used inside their hypotheses. Two citations must be corrected (section 4, points 1 and 2), and one sentence in the Attempts section says more than is known (point 3). None of this touches the proof.

## 1. The outside theorems

- **(U), Boone and Britton, by Collins and Miller.** I read the publisher's abstract, not the chapter. It says: the finitely presented groups with unsolvable word problem from the Boone and Britton construction have cohomological dimension 2; they are built from a free group by successive HNN extensions whose associated subgroups are finitely generated free groups; the presentations are aspherical. This is all that (U) claims. Bridson (arXiv 0810.0390, section 3) reports the same, with amalgamated products as well as HNN extensions among the steps, and says that the group is torsion-free. If amalgamated products occur, (D) still holds, by the other half of the same theorem. All groups in the tower are finitely generated.
- **(D).** Finite asymptotic dimension of an HNN extension: Bell and Dranishnikov, *On asymptotic dimension of groups*, Theorem 7, with no condition on the associated subgroups. Used rightly. For nilpotent groups see point 2 below. Only "at least" is needed here: `asdim N >= k + 3`.
- **(Q).** Right. For Brooks's counting quasi-morphism of the word `aba^(-1)b^(-1)` one sees the value directly: its inverse `bab^(-1)a^(-1)` does not occur in the powers of the word, so after making it homogeneous the value at `[a,b]` is 1. Additivity on commuting elements is standard.
- **(W).** Used for groups that contain a free group. Right.
- Adian and Rabin: finiteness is a Markov property. Right.

## 2. The proof line by line

**Section 1.** The two forms of `A_w` and `B_w` agree with the presentations. For `w != 1` the element `w` has infinite order, so `<wt, t>` and `<[a,b], t>` are both `Z^2`. The algorithm does not have to know whether `w = 1`: it writes down the same presentation in both cases. The number `k` is fixed once for `U`; it only has to exist.

**Lemma 1 (merging the factors).** Right.
- `val` is the same on both sides of `E`: `i + j` at `(wt)^i t^j`.
- If more than one factor is left, their product `t^h` is in `E`, so not all factors can be outside `E`. The factor in `E` changes sides without a change of `val`. With its neighbours it becomes one factor of the other group, and the factors stay in turns.
- Each step costs at most `2D`, and there are fewer than `l` steps. If only one factor is there at the start, then `h` is its value, and this is covered.
- The distortion of `w` in `U` plays no role, since `val = 0` on all words in `X`.

**Lemma 2.** Right. `psi` is finite by Lemma 1, `psi(xt) = psi(x) + 1` because `t` is central, and it changes by at most `C` for each other generator.

**Proposition 3.**
- (3): the way from `yL` to `ysL` for `s` in `M` is `yC, ysC`. Right.
- (4): linear growth near a coset of `<t>`, because `<t>` is a direct factor of `Y`; the constant is the same for all edges.
- (5): I checked the count. There are at least `min * V(R)/2` pairs, at most `V(2R)` elements `g`, and for each `g` at most `4R` starting points for each edge. Together `min <= 8R (V(2R)/V(R)) d`. The way stays even in `B(v,2R)`.
- (6) and "fills": right. The three steps (larger radius, neighbouring centre, smaller radius) use `V(R-1) > 2c_2(R+1)^2`, which holds for large `R` because `q >= 5 > 2`. The bound `rho` is the same for all edges.
- *One side is small.* If a point of `H` is farther than `rho` from `P_e`, then `H` fills all balls of radius at least `rho`; so each point of `H'` has a point of `P_e` within `rho`. Not both sides are small, by (4). Right.
- *All edges point to one vertex.* Same argument as in the first of the three proofs; I checked it again here. The ray cannot turn back, since at most one edge points away from each vertex. An edge at the vertex `x` is, as a coset, a subset of `x`.
- *The end.* `asdim N = k + 3 > asdim(U x Z)` by the choice of `k`; growth of degree `k + 4` does not fit into `Z^(k+3)`. Right.

**Section 4.** Right.
- The set of words with `w != 1` is not recursively enumerable, and the argument needs only this.
- The theory `T`: if `w = 1`, then `T` proves this equation and so proves "not quasi-isometric". By consistency the pair is not in `E`. So no soundness of `T` is assumed. Good.
- The complement: right.
- *Upper bound.* The condition `c(m + 2c) <= n` is the right one: `d(f(x),y) <= c` and `|y| <= m` give `|x| <= c(m + 2c)`. The limit map exists because the values lie in finite balls. Finite balls are computable with an oracle for the halting problem. So "there is `c`, for all `n`, `Delta_2`" is `Sigma_3`. Right.
- The claim page also says "the same holds for bi-Lipschitz equivalence". True: for the pairs by the same words `w`; for the complement because a group is bi-Lipschitz equivalent to the trivial group only if it is trivial.

## 3. Small tests by hand

- *Proposition 3 with too little growth.* Replace `N` by `Z^2` and `Y` by `F_2 x Z = (Z x Z) *_Z (Z x Z)`. A plane (line in the tree times `Z`) is not near any vertex coset. The argument rightly fails there: (6) allows `c_2 R^2` points, and that is the whole ball. So the growth condition does real work.
- *Proposition 3 with an abelian group.* For `N = Z^(k+3)` all steps hold up to the end, `N` lands near a coset of `M`, and there is no contradiction, as it should be.
- *Lemma 1.* `W = w^(-1)[a,b]` has `h = 1`. As an element of `A` the first factor is `(wt)^(-1) t` with value 0; as an element of `B` it is `[a,b]^(-1) t` with value `-1 + 1 = 0`. The merged factor is `t` with value 1. Correct.
- *Trivial `U`.* Then `A_w = Heis x Z^k` and `B_w = Z^(k+3)`, not quasi-isometric, as known.

## 4. What should change

1. **The title of Collins and Miller.** The page and the proof say "cohomological dimension less than four". Two bibliographies print *The word problem in groups of cohomological dimension 2* (Groups St Andrews 1997 in Bath, I, LMS Lecture Note Series 260, 1999, pp. 211-218): Bridson, arXiv 0810.0390, and arXiv 2501.18306. The abstract also speaks of dimension 2. Correct both places.
2. **asdim of nilpotent groups.** The equality with the Hirsch length is from A. Dranishnikov and J. Smith, *Asymptotic dimension of discrete groups*, arXiv math/0603055, Theorem 3.5. Bell and Dranishnikov gave the upper bound, and here the lower bound is needed. Add the citation.
3. **Attempts, "Up to Sigma^0_3".** "With central extensions by `Z` one cannot go beyond `Sigma^0_2`" is shown only for quasi-isometries that lie over the base, as for rigid bases. In general a quasi-isometry of the extensions need not lie over the base. Say so.
4. (U): add "or amalgamated products" or say that the abstract speaks of HNN extensions only; both are enough.
5. One sentence in section 4 for bi-Lipschitz equivalence (end of section 2 above), since the claim page states it.

## 5. What I did not check

- The chapter of Collins and Miller itself: only the abstract and two reports.
- The proofs of the outside theorems. From memory only: Whyte, Bavard, Adian and Rabin, and that asdim of a product is at most the sum.
- Lemma 6.1 of Arzhantseva, Lafont and Minasyan (arXiv 1109.2225) was read; the page quotes it correctly.
- Novelty: not searched by me.
- Nothing was calculated by machine, and there is no formal proof.
