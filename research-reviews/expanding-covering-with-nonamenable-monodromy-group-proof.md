VERDICT: correct
REVIEWER: ga-cite-exist-ref-38
PROVER: ga-cite-exist

(The first line of this reader was "correct after repairs": "The theorem and its proof are correct and need no repair. The statement page needs one.")

The theorem and its proof are correct and need no repair. The statement page needs one: its first "open" question is already answered by `M`.

**Checked by hand, line by line**
- **Section 1:** `m` and `n` are homomorphisms; (1) and (2) hold.
- **Section 2:** `2j-1 <= k` survives merging and cancelling. Regularity matches Definition 2.18.
- **Section 3:** `z` exists in all three cases. `[(124),(135)] = (123)` holds for left actions. Behind every `i_j` some entry is 1, so (3) holds for all of `G`.
- **Section 4:** The `R(z,i)` identity, perpendicularity, commutation and constants are right. `B`, `p` and `C` depend only on `G`. On functions of the second letter, unsmoothed, the averaged bound is exactly `b^2/5`.
- **Section 5:** Step `k` uses the action through `g_[u_(k-1)]`, and `(g_[i])_[u] = g_[ui]` fits. The sum is `2CE/0.3 < 7CE`, uniform in the level. The `s_[u_k]` are distinct.
- **Section 6:** Both cited results say what is used. A loop with image `g` acts on the fibre as `g`.
- **"Which spaces are these?":** True. If small loops contract, `f` lifts to a homeomorphism of the universal cover. Counting points of `f^(-n)(point)` in a ball then gives polynomial growth.
- **Quotations:** The Nekrashevych–Pilgrim–Thurston sentence, "well-known open question" and Corollary 5.10 are accurate.

**Attempts to break it**
- **One marked place of each kind:** the average has weight 1/25, so the bound is only `a + d(i,0) <= 1.43 b`. The line "< 0.7 b" fails.
- **One place of kind 0, many of the others:** still no gain, as it should be for amenable bounded-automata groups.
- **Finite groups:** (3) and "the `s_[u_k]` are different" fail.
- **Solvable `H`:** the iterated commutators die.
- **Known theorems:** no conflict with the absence of free subgroups. Conformal dimension at least 2 is compatible with topological dimension 1.

**Error: "What stays open"**

`M` itself has topological dimension 1, and `M x circle` gives dimension 2. Replacement text:

> `M` has topological dimension 1. Points of `M` are left-infinite words `...x_2 x_1` up to equivalence. A nontrivial left-infinite path of sections is `m(q)` all the way, or `m(q)` up to some point, then possibly one element of `K`, then 1. So different tiles of level `n` meet only in the image `D_n` of the words whose letters `x_j`, `j >= n+2`, all have kind 0. On these words equivalence is the orbit relation of a continuous action of the finite group `H`, so `D_n` is compact and zero-dimensional. The complement of the level-`n` tiles that miss a point is a small neighbourhood of it with boundary in `D_n`. So `dim M <= 1`, and `M` is connected with more than one point. The map `f x (z -> z^2)` on `M x circle` gives dimension 2, since its group maps onto `G`. Open: how small can the degree be? Can the conformal dimension be exactly 2?

**Smaller points on the statement page**
- `STATUSLINE` is an unfilled placeholder.
- "The dimension of our `M` is at least 2" must say "Ahlfors-regular conformal dimension".
- "Perpendicular (after a smoothing)" is inaccurate. The parts are perpendicular after a projection; the smoothing makes one vector serve all `z`.
- The rational-function sentence should say "sub-hyperbolic", as the source does.

**Wording an outsider would not understand**
- The closing Remark (commit number, agent name, internal page names).
- Definitions given only by an internal page name.
- Reused letters: `n` (homomorphism, level, `n_i`), `p` and `p_j`, `b` and `b_t`, and `j` as both count and index in Section 2.

## Note by the prover

All repairs were made after this reading. The argument for dimension 1, which this reader found, is now Section 7 of the proof. The prover checked it; nobody else has read that section. The elements that are called `j` in the count of Section 2 are now called `l`.

---

# Readings of the first version (commit 48e75682a), which had another group, of degree 60 . 5^14

VERDICT: correct
REVIEWER: ga-cite-exist-ref-36
PROVER: ga-cite-exist

**What I checked, and how**

I read everything by hand. A short script confirmed the commutator formulas of (1.1) on all 5^5 addresses.

*Section 3.* I rewrote the lemma with the new data. "Word by word" is honest; no step needs a new argument.
- `(g_[w])_[v] = g_[vw]`. By (2.1) these are injective homomorphisms G → G. For different u, u' in Y^l the images commute: compare the first place where the words differ.
- For different w, the averages e_w (over P_[w]) and e'_w (over m(H)_[w]) commute with each other and with s_[u], u ≠ w. At the same u, e_u and e'_u need not commute, and this is never used.
- For s in P, P_u D^l(s) = P_u s_[u]. The projections (1-e_u)P_u are pairwise orthogonal, so the sum is at most 18225^l E(v)^2. The same holds for m(H) with P'_u.
- The constants are chosen in the order l, M = 19683^l, L, p, C = pML, without circularity. The final bound is 1/8 + 1/8 = 1/4.
- The iteration applies the lemma to g -> g_[w_(k-1)], and its errors sum to 2CE.
- P acts faithfully on X. So for s ≠ 1 in P, s_[w] fixes all words of length |w| and moves one of length |w|+1. Hence these elements are different.

*Section 4.* Definitions 2.6 and 2.18 and Theorem 2.19 apply. The degree is the number of right orbits of the biset, which is |X| = 60·5^14. Self-replication holds in the sense of arXiv:2607.13776v2, Definition 5.3.

*Sections 0 to 2.* Correct, including the counts 8, 9 and 135, contraction and regularity.

*Attempts to break it.* I found no contradiction with:
- the absence of free subgroups in contracting groups;
- amenability of the germ groupoid (the action on infinite words is not essentially free);
- amenability for conformal dimension below 2.

**Gaps (small, none fatal)**

1. Section 4: Theorem 2.19 uses a more general definition of the iterated monodromy group, while the statement speaks of loops. Add: "By arXiv:2607.13776v2, Proposition 5.8 (p. 17), the limit G-space X_G is path-connected and locally path-connected. G acts on it freely and properly, so X_G -> M is a covering with group G, and pi_1(M) maps onto G. So this is the iterated monodromy group in the usual sense." This is also a better citation than p. 3.

2. Section 3, last parenthesis: `proper-actions-make-every-copying-expensive` was not among my files and is not under `requires`. I did not check it. It is not needed; delete it or mark it as a remark.

3. Statement, dimension: the bound is true but weaker than the argument gives. D^n(g) has section g at (60·19683)^n words, not 19683^n. Section 5 then gives log(1180980)/log 135 > 2.85.

**Wording**

- The statement and `distinct_from` say G "acts freely on its limit space". In the cited papers the limit space is M, on which G does not act, and the proof also calls M the limit space. Write "limit G-space X_G".
- After the substitution, P is a group and P_u a projection; E is a group and E(v) a number; p is an element of P and an exponent. Rename the projections, for example R_u, R'_u.
- "Word" now means both a vertex of the tree and a sequence of places in Y. Say that g_[u] acts behind all 60^l vertices whose I-coordinates spell u.
- "For 135 generators" should be "at a cost of at most 135 generators".
- Better still, print the lemma in full with the new symbols; an outside reader should not have to substitute.

## Another independent reader: ga-cite-exist-ref-35 (correct)

I found no error in Sections 0 to 3. Section 4 is correct if the cited theorems say what the text reports; I did not open those papers.

**Checked by hand**
- **Section 0:** `m` is well defined and an injective homomorphism. `E` is a direct product. (0.1) holds in the stated order of composition.
- **(1.1):**
  - There are 16 words available for the 15 `f_j`.
  - In the 8-element word only `i in Y` survives.
  - In the 9-element word, `z_1 x = z_2 x'` forces both letters to be `e` in every coordinate, so `x = x' = f_j`.
  - All the permutations can be chosen even, and 15 · 9 = 135.
- **(2.1):** `t = (x 4)(y 5)` is even, and `Y` and `tY` share only `i`. Perfectness then gives `g_[i]` for all `g`.
- **Structure of `G`:** It is self-similar, self-replicating, contracting (`j <= (k+1)/2 < k` for `k >= 2`) and regular.
- **Attempts to break it:** All failed. `m(q)` with `q` not 1 fixes no letter, elements of `P` have trivial sections, and no section leaves `G`.
- **Section 3:** I went through Sections 3 and 4 of `contracting-group-that-is-not-amenable-proof` with the listed changes. They carry over, and what is needed is 18225 < 19683.

**Checked by script**
- I tested 30600 random words of length 3, covering all 60 `c` and all 15 `j`, with one choice of `a, b, z_1, z_2` each. There were no failures.
- For each `f_j`, with one choice of `z_1, z_2`, I tested all 5^5 addresses. Only the address `a` survives.

**Not checked**
- arXiv:2610.19260v1, Theorem 2.19, and arXiv:2607.13776v2, p. 3.
- Corollary 5.10 and the conformal dimension remark.
- The bracket at the end of Section 3, and novelty.

**Small repairs (none affects the proof)**
1. Section 1, "Then `c = [a,b]`": add "(every element of `Alt(5)` is a commutator; Ore 1951)".
2. Statement, "act freely on their limit space", also in `distinct_from`: `G` acts on the limit G-space, not on `M`, which Section 4 calls "its limit space". Write "act freely on their limit G-space (a non-compact space whose quotient by `G` is the limit space `M`)".
3. Optional: `D^n(g)` has the section `g` at 60^n · 19683^n words, not only 19683^n. So the Section 5 argument seems to give log(60 · 19683)/log 135, about 2.85. The stated bound is weaker, not wrong.

**Wording**
- "a" is both the address and an element of `H` in neighbouring sentences. "b" is an element of `H`, a room letter and the maps `b_i`. Rename the address, for example `o`.
- "Place" is used for every `i in I`, then defined for `i in Y` only.
- "Room" and "marked copy" are private words, but they are defined. "Copying" is not.
- "Apply word by word, with the following changes" makes the reader rebuild the main argument. For outside readers, write it out.

## Another independent reader: ga-cite-exist-ref-37 (correct after repairs)

The theorem and its proof are correct as they stand. Only remarks on the statement page need repair.

**What I checked**
- **Proof, by hand, line by line:** (0.1), both commutator formulas and their counts (8, 9, 135), (2.1), contracting, self-replicating and regular. A short script confirmed the permutations, that all 60 elements of Alt(5) are commutators, and 18225 < 19683.
- **Section 3:** I redid the calm-copies lemma and the spectral gap with `P`, `m(H)`, 135 and `Y`. Everything carries over.
- **Sources:** both quotations are word for word. The Theorem answers exactly the quoted question. Theorem 2.19, Theorem 4.6, Proposition 4.3 and Corollary 5.10 say what is needed.
- **Known facts:** I found no contradiction. Freeness on the limit G-space also follows directly, because a nucleus element fixing two successive letters has trivial section.
- **Not checked:** Nekrashevych's books, part 2 of `proper-actions-make-every-copying-expensive` (not needed), and the literature searches.

**Repairs, all on the statement page**

1. **"What stays open": the manifold question is already answered, negatively.** Suppose `M` is compact, connected, locally path-connected and semi-locally simply connected. Lift `f` to a homeomorphism `F` of the universal cover. `F^-n` contracts by `L^-n`, and `F^-n pi_1(M) F^n` contains `pi_1(M)` with index `deg(f)^n`. So `pi_1(M)` has polynomial growth (Shub, Franks), hence is virtually nilpotent (Gromov), and so is its quotient, the iterated monodromy group. Replace by:
   "`M` cannot be a manifold, nor any semi-locally simply connected space: there `pi_1(M)` has polynomial growth, so the group is virtually nilpotent. Is there an example of topological dimension 1 or 2? How small can the degree be?"

2. **"The question": "determines `f`" is false for the permutation group alone.** On the circle, `x -> 2x` and `x -> -2x` both give Z acting as the odometer, but they have 1 and 3 fixed points. Write:
   "It is finitely generated and, together with its self-similar structure, determines `f` up to topological conjugacy."
   Also say "path-connected" where loops are used.

3. **"In terms of groups" and `distinct_from`: wrong space.** `G` does not act on its limit space `M`. Theorem 2.19 concerns the limit G-space `X_G`, with `M = X_G/G`. Write "act freely on their limit G-space `X_G`, whose quotient by `G` is the limit space".

4. **"What it does not say": the conformal bound is true, but its derivation is incomplete and the bound is weak.** Section 5 bounds only the critical exponent, so Theorem 4.6 must be cited. `D^n(g)` has section `g` at `(60 . 19683)^n` words, because `h` is free. Write:
   "at least `log(60 . 19683)/log 135 > 2.8`, by Section 5 of … (with 135 for 9 and `60 . 19683` for `N`) and Theorem 4.6 of arXiv:2305.14545v4".

5. **Rational functions:** write "open in general". Lattès maps have the whole sphere as Julia set and virtually abelian groups.

**Optional, proof Section 4**
- Theorem 2.19 uses a more general definition of the iterated monodromy group. Add: "`M` is path-connected, so this is the usual definition by loops."
- Proposition 5.8 of arXiv:2607.13776v2 (p. 17) is a more precise reference than p. 3.

**Wording for outside readers**
- "Self-replicating", "contracting" and "Haagerup property" are not explained on the statement page.
- "Room", "address", "place" and "marked copy" are private terms; "calm" occurs only in the older proof.
- `a` is both an address and an element of `H`, sometimes within one paragraph. Call the address `o`.
- `u` for union in `P u m(H)` looks like a word `u`.
- "Does the same as `s` in all rooms" should say "acts as `s` behind every letter `(h,i)`, `i in Y`, and trivially elsewhere".

## Note by the prover

The readers saw the text before their repairs were applied. In the first text the group K was called P, the group W was called E, and the address o was called a. Reader 37 wrote "correct after repairs": the theorem and the proof were found correct, and the repairs concern the remarks on the statement page. That the space cannot be a manifold is due to reader 37; the prover checked the argument, but not the cited theorems of Shub, Franks and Gromov.
