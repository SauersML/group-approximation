VERDICT: correct
REVIEWER: ga-inclusions-ref-8
PROVER: ga-inclusions

This is a third reading. It describes the final versions with the checksums below.

Record of the earlier readings. The first reading was of `3dd20030...` (claim) and `81567de8...` (proof), before part 4 was added. The second reading was of the claim `c5daffcf...` with the present proof, and its verdict was "incorrect": the last sentence of part 4 said that "this part holds for every torsion-free hyperbolic group that is not cyclic". That was false, because part 4 also says that `D x D` is strictly higher, and this fails for a free group of rank 2. Since then only this sentence of the claim was replaced (putting the old sentence back gives the old checksum), and the proof is unchanged.

## Files read (shasum, SHA-1)

- T4-claim.md `33565859dd05e6066ac82881a181f4fa325a16b0`
- T4-proof.md `dc5e31e400d8357e6fa428e1c8a4db41d4e22fb6`
- used: T1-claim.md `b13437ecb25bb44e369838749715efdddda39d6c`, T3-claim.md `2f7e78404be78f975edeb3ff42c6b33b6dd628bc`

Sandhu and Thom, arXiv:2610.24836v1, Corollary B, was taken as correct. It is quoted correctly: a nontrivial torsion-free word-hyperbolic group without nontrivial sofic quotient. The image of a homomorphism to a sofic group is sofic, so this is the hypothesis on `D`. The version with property (T) is in another entry that was not reviewed here; nothing in the proof depends on it.

## The changed sentence

The claim now says: "The equality `c(D * D | D) = 1` holds for every torsion-free hyperbolic group that is not cyclic." This is what the proof shows, and it is right. The statement that `D x D` is strictly higher now refers only to the group `D` of the claim, for which it follows from part 1.

The credit is new too. Baumslag, Myasnikov and Remeslennikov, *Algebraic geometry over groups I*, J. Algebra 219 (1999), say in the proof of Proposition 13, with reference to their *Discriminating completions of hyperbolic groups*, that `G[X] = G * F(X)` is `G`-discriminated by `G` for a nonabelian torsion-free hyperbolic group `G`. So `D * Z` is discriminated by `D`, and so is its subgroup `D * D`. The claim says this correctly. More exactly it is the proof of Proposition 13, not its statement (optional change).

Nothing further is required.

## What was checked, and how

By hand. The construction of part 4 was also run on 3000 random alternating words in a free group of rank 2: with `u` as chosen and `N = 12` no word was killed, and a `u` that commutes with an inner element does kill words.

**Facts.** In a torsion-free hyperbolic group, centralizers of elements `!= 1` are virtually cyclic and torsion-free, so infinite cyclic. Abelian groups are sofic, so nontrivial quotients of `D` are not abelian. `Rad(D^k) = D^k` and `Rad(D^m) = D^m`.

**Upper bound.** Theorem 2 of the required claim gives an exactly multiplicative map on `F`, with one probability space for all `g_i` at once. This is what the count needs. Prefixes `p_j = p_(j-1) x_j` with `p_(j-1), x_j` in `F` give the values of the relators and of the words for `g_i`, so `f` agrees on the generators and on the `g_i` with a homomorphism `f'`. A coordinate `D^k -> D` that is nontrivial on two factors would put a nonabelian group into a cyclic centralizer. So at most `m` of the `f(g_i)` are `!= 1`, always. Taking expectations, `k(c - eps) <= m`. Correct.

**Lower bound.** The share of `m`-subsets that contain a given `i` is `m/k`. Correct.

**Part 2.** `c(D^(k+1) | D^k) = k/(k+1) < 1`, so the chain is strict for `<=_1`; all shares are positive, so there is one degree for `<=`. Correct.

**Part 3.** Solubility of bounded length is a law, so it passes to ultrapowers. Soluble groups are sofic. That `Rad(W_(Z/n))` is not trivial is now taken from part 1 of `lamp-degrees-are-ordered-by-divisibility`, for all `n >= 2`. There is no circle. Correct.

**Part 4 (new).**
- *Reduction.* A homomorphism that kills none of the quotients `x^(-1) y`, `x != y`, of a finite set is injective on this set. So every finite piece of the table of `D * D` occurs in `D`, and Theorem 1, part 2, gives share `1`. Correct.
- *Normal form.* In `D * <t>` the subgroups `D` and `t D t^(-1)` generate their free product. The image of an alternating word with syllables `a_0, b_1, a_1, b_2, ...` is `a_0 u^N b_1 u^(-N) a_1 u^N b_2 u^(-N) ...`. Its inner elements are the syllables `b_1, a_1, b_2, ...`, all in `E`; the outer ones may be `1`. A word with one syllable from the first factor is mapped to itself. Correct.
- *Choice of `u`.* `u` commutes with `e` only if it lies in the cyclic centralizer of `e`. By B. H. Neumann a group that is a finite union of subgroups has one of them of finite index. A torsion-free group with a cyclic subgroup of finite index is cyclic. So the choice is possible. If `E` is not empty, `u != 1` is automatic. It is not used that `u` generates its centralizer.
- *Big powers.* The form used is true and is in the source. *Discriminating completions*, section 5.1: a group satisfies condition (S) if `w_1 u_1^(m_1) w_2 ... u_n^(m_n) w_(n+1) != 1` for all `|m_i| >= m`, whenever the conjugate of `u_i` by `w_(i+1)` does not commute with `u_(i+1)`. For a nonabelian CSA group and `u_1 = ... = u_n = u` the condition is that `u` does not commute with `w_2, ..., w_n`. It is stated there that every torsion-free hyperbolic group satisfies (S), with reference to Olshanskii, *On residualing homomorphisms and G-subgroups of hyperbolic groups*, Internat. J. Algebra Comput. 3 (1993), 365--409. So both signs of the exponents are allowed, the outer elements are arbitrary, and `u` need not be a generator of its centralizer. (Independent reason: `u` and `g` do not commute exactly if `g` moves the pair of fixed points of `u` at infinity to a disjoint pair. Then the segments along the translated axes have bounded overlap, and for long segments the path is a quasi-geodesic.)
- *Choice of `N`.* `N_0` depends on the word, and `F` is finite. Correct.

**Edge cases.** `k <= m`: share `1`. `m = 1`; `k = m + 1`: fine. Part 4 for cyclic `D`: excluded, and `c(Z * Z | Z) = 1` holds anyway, since both groups are sofic.

## Changes since the first reading

All required changes were made: the lamp entry is in `requires` and is cited in part 3; "Meaning" says "can fail", with a correct reason; the sentence in part 4 is replaced as described above. The title has `k >= m`, and the finite set `F` contains `1` and inverses.

## Prior art

No computation of the shares `m/k` was found. For part 4 see above. The queries are in the review of `imitation-order-carries-the-sofic-radical`.

## Weakest point

Part 4 rests on a quoted theorem on hyperbolic groups. It is quoted in a true form.

## Note by the author, added after this review

After the review the author made these changes of wording, all of them suggested in it, and no other: the credit in part 4 of the claim now says "in the proof of Proposition 13". No step of a proof changed. The checksums above are those of the versions that the referee read.
