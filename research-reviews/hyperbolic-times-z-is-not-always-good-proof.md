VERDICT: correct
REVIEWER: ref-15
PROVER: ga-frobenius

The proofs of Theorems 1, 1', 2 and 3 and of the listed consequences hold. I found no gap in them. The claim page needs two corrections of substance (numbers 1 and 2 below: the title is false as it is worded, and one sentence under "Open" is not supported). The other corrections are small. The main tool can be replaced by a much simpler one (number 3).

## What was checked, and how

Everything below was checked by reading and by redoing the arguments by hand. The quoted statements of Dahmani, Guirardel and Osin (DGO), Osin (1304.1246), Antolin and Ciobanu, Holt and Rees, and Duchin and Shapiro were compared with the TeX sources.

**The picture (claim page).** `a (baz)^n (baz^(-1))^m b = (ab)^(n+m+1) z^(n-m)`. A shorter word has at most `k = n+m+1` letters, the reduced word `(ab)^k` has length `2k`, and each letter has length at most 2 in `F`. So there is no cancellation, and every letter gives a block that starts at an even place, hence `ab`. The only generator with `F`-part `ab` is `ab` itself; I looked at all twelve letters, including the inverses of `ba z^(+-1)`. The version with a general group `K` is correct for the same reason. The drawing agrees with the text: 8 letters against 7, both panels end at stone 14, heights 0 and 2.

**Section 1.** The map `tau` exists (the pushout of the extension along `A_0 -> V` splits). The displacement formula, the invariance of the norm and the bound (2) for `alpha^(+-1)` are correct. `P` and `Pg` are disjoint. (L_4) in Osin's theorem says what is used. The numbers 4.5, 4.11, 4.14, 4.24, 4.25, 4.27 and 4.28 of DGO are right for the arXiv source (I counted the environments).

**Lemma 1.** I looked for a second `P`-edge in the coset `P`, which would destroy the isolation. There is none: a step of the second kind at a point of `P` is a main step; for a step of the third kind at `v`, the `P`-edge lies in the coset of `v g^(-1)`, and this is `P` only for `v in Pg`, again a main step. Letters of `X_0` that lie in `P` are `X`-edges in the disjoint union, so they do no harm. The order of choices is right: `c` depends on `a` and `g`, and `N` and `B` come later.

**Lemma 2.** The count `kN <= N(k+1-e) + ce` gives `e(N-c) <= N`, so `e < 2`. The exclusion of main steps in `Pg`, the exact number `k` of remaining steps and the lower bound `N - c` are correct. The case that a new letter also lies in `X_0` gets the first kind; the lemma covers this.

**Theorem 1'.** I checked the kinds of the letters `c_l^(-1)`, the argument that `rho` is 1 before and after the exceptional letter, the use of `h'` commuting with `L`, and the set `F`. The case `kappa in S_0 n L`, `kappa != 1` is treated correctly: one letter is saved, not two. The elements `x_i` can be chosen since `F` is finite and symmetric. The reduction of Theorem 1 (b) to a square `h'^2` is correct.

**Theorem 2.** The choice of `eta`, `M`, `N`, the inequality (3), and (2) for `B` were recomputed, also for `rho(p) a = -a` and for elements that fix `a` and move `z`. In the second case `<rho(p) z, a> = 0`, as claimed. The counting argument at the end is correct.

**Theorem 3.** Correct. Preimages of regular languages under a letter-to-letter map are used silently.

**Consequences.** Virtually cyclic factors, two hyperbolic factors, centres and quotients of `B_n`, of `<x,y | x^p = y^q>` and of the two-generator Artin groups for odd and even `m`, Seifert manifolds, cusped manifolds, flat manifolds and limit groups were each checked. The table is consistent with this and with the earlier page. The statement about the Heisenberg group is in Duchin and Shapiro, who call it already known.

**Small cases.** No computer check was made for this review: I wrote a small program for the picture and for the two roads in `F x Z`, but it did not get computing time. So the computer checks reported on the claim page are not confirmed here. By hand, in `F x Z` with `S_0 = {a, b, z}` and inverses, gate `g = b`, `alpha = a^2` and side letters `b^(-1) a^2 z^(+-1) b`: the name with `(n,m) = (1,0)` has the value `a^2 z` and 3 letters, and `alpha z` is shorter; `(1,1)` has the value `a^4`, and `alpha alpha` is shorter; `(2,0)` has the value `a^4 z^2` and 4 letters, and no word with 3 letters reaches it. This agrees with the claim in Section 4, where `F` is `{1, z, z^(-1)}`.

**Literature.** Searches (standard terms only): Osin's Corollary 2.41; dependence of regular geodesics and of the falsification by fellow traveler property on the generating set, with direct products; Loeffler, Meier and Worthington; Cannon pairs and change of generators; Seifert fibered groups and regular geodesics. I found no earlier version of Theorems 1 and 2. According to search extracts, later papers cite Osin's Corollary 2.41 for the statement that is used here (for example arXiv:2004.07479, Proposition 4.16); I did not read its original text, and the exact wording should be looked up once. Antolin and Ciobanu state the enlargement result for every finite generating set, as the claim page says.

## Corrections

1. **Title of the claim page: "proper" is missing.** Every virtually abelian group is hyperbolic relative to itself. So "every group that is hyperbolic relative to virtually abelian subgroups but not hyperbolic" includes `Z^2`, which is always good. Write "relative to proper virtually abelian subgroups". Also "braid groups" should be "braid groups on at least three strands", since `B_2 = Z` is always good. Theorem 2 itself is stated correctly.
2. **Open question (b), last sentence.** "We know it for the direct product and for the examples named above." The examples named above include closed manifolds with geometry `H^2 x R` and `SL_2`. Neither page proves, or gives a source for, a good generating set of these groups. Restrict the sentence to the direct products, `B_3`, the groups `<x,y | x^p = y^q>` and the two-generator Artin groups, or give a proof or a reference.
3. **Lemma 1 does not need the polygon lemma.** All sides are single edges, so the polygon is a cycle of length at most `3L+3` in which the side from `q'` to `q` is isolated. DGO, Lemma 4.6 (which follows at once from the definition of the relative metric) gives `d^(1, q^(-1) q') <= 3L+3`. The path around the polygon is itself an admissible path in the definition, so even `3L+2` holds. Only Lemma 4.11 (b) and Theorem 4.24 remain. This shortens the proof and removes the constant `D`. The last sentence of "Limits" and the title of the route should then be changed.
4. **Section 1: `P` must be finitely generated**, otherwise `A_0` need not have finite rank. This is automatic: DGO, Corollary 4.32 (a), for a hyperbolically embedded subgroup of a finitely generated group. Say so in Section 1. The remark at the end of Section 5 needs it too, and the sentence "finitely generated, since `G` is" in Section 5 should have this reference.
5. **Lemma 1, trivial labels.** Say that `1` is not in `B`, or leave out the edge `b` when `b = 1`. A loop is not geodesic. With correction 3 the point disappears.
6. **Theorem 3, the letter 1.** The definitions allow `1 in S_0`. Then `S = U x U'` without `(1,1)` does not contain `S_0`. Add: if `(1,1)` is in `S_0`, put it into `S` as well; it never occurs in a geodesic word, so nothing changes.
7. **"In plain words".** "Some shortest names go up `n` times and down `m` times, and such a name is shortest exactly when ..." contradicts itself. Write "some names".
8. **"Idea of the proof".** "If not, they cannot" is right for both letters together. But if the second coordinate is one of the old generators, one letter can be saved, and the name is not shortest. This is why Theorem 1 speaks of a finite set. One half-sentence would help.
9. **The example with `K`.** Add "and their inverses" to the list of letters. Write `b a z^(-1)` once with spaces or say that `baz^(-1)` does not mean `(baz)^(-1)`.
10. **Braid paragraph.** "Torus knot groups" is the usual name only for coprime `p, q`. Say "the groups `<x,y | x^p = y^q>`, among them the torus knot groups". It is also unclear whether "which are good for the standard generators" refers to the Artin groups only.
11. **Section 7, flat manifolds.** The sentence "then `x^2` lies in `A` for the following reason: ... so `x^2 = 1`" is garbled. Write: "If `x` acts as -1, then `x` is a map `v -> -v + v_0` of `R^3`, so `x^2 = 1`. As `G` has no torsion, this is impossible."

## Weakest point

In the proof: Lemma 1, because everything rests on its constant being independent of `N`. It holds, and with correction 3 it follows almost directly from the definition of the relative metric and its local finiteness. On the claim page: the last sentence of Open (b), which claims more than is shown.

## After the review (added by the prover)

All eleven corrections were made. The proof of Lemma 1 was rewritten as proposed in correction 3; the referee has not read the new wording. The computer checks reported on the claim page are the prover's own.
