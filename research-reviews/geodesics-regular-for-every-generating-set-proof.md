VERDICT: correct
REVIEWER: ref-14
PROVER: ga-frobenius

The three theorems and all examples are proved. I found no gap in the proof. One sentence on the claim page must be changed: the Heisenberg result is not "probably known", it is in print, and in a stronger form (correction 1). The other corrections are small.

## What I checked and how

**Section 1, (b) implies (a).** By hand, line by line.
- Prefixes of `r in R` lie in different cosets, so `|r| < |Q|`; for `u in U` the proper prefixes do, so `|u| <= |Q|`.
- If `rs` is not in `R`, every subword with value in `A` is a suffix, because `r in R`. Two such suffixes would give a nonempty subword `y` of `r` with value in `A`. So the suffix is unique, and therefore minimal, so it lies in `U`.
- `alpha r' u = (alpha + e(r') v(u)) r'` is right, since `r' v(u) r'^(-1) = e(r') v(u)`. `u'` has the same length and lies in `U` because `S` is closed under inverses. This is where that assumption is used.
- (1) holds in both directions. `N_r` is closed upwards, because `k` changes both values by the same element of `A` and both lengths by the same number. The case of empty `N_r` is harmless.
- `n in N_r` depends only on `min(n_u, K)`, and these numbers can be updated. The automaton is finite.
- Fellow travelers, against the definition in Neumann-Shapiro (the premise of Proposition 4.1: a shorter directed path with the same value that asynchronously fellow travels): `w^1` has the value of `w`, is shorter, and at the closing of a loop the distance is `|r'^(-1) beta|`, with finitely many `beta`. Correct; see correction 5 for one missing half sentence.
- Program (t1.py): the reading procedure was run on all words up to length 5 or 4 for the infinite dihedral group with 5 generators, `Z x| Z/4` acting through -1 (so with a finite central subgroup), and `Z^2 x| Z/2` with -1 and 7 generators. The suffix was always unique, value and length were always kept.

**Section 2, (a) implies (b).** By hand.
- `tau` exists: pushing the extension out to `V` gives a split extension because `H^2(Q,V) = 0`.
- `x_0` exists: if every element of `A` were an eigenvector, `rho(t)` would be a scalar of finite order, so 1 or -1.
- All points of `O` have the same norm, so all are vertices. `0` is in the relative interior of `P`, so an edge of `P` (dimension at least 2) does not contain it. So `y_0` is not `-x_0`, and equal norms give linear independence. `f_0` can be normalized to 1 on the edge because `f_0(0) = 0` is smaller than its maximum.
- (3) is a condition on finitely many bounded numbers divided by `3N`. `t` does not depend on `N`.
- Case `m <= 2n`: I recomputed `alpha, beta, gamma` for both parities. All are nonnegative integers with sum `n+m`, and the coordinates are `(n,m)`.
- Converse: `j <= 1` follows from `n+m <= l - 2j/3` with strict inequality for `j > 0`. For `j = 1` the letter lies in `A` because `A` is normal and the value and the other letters lie in `A`. Then `f(s)` is an integer of absolute value below 1/3, so 0, and `k = 0`. The estimate with `h` gives `m < 2n+1`. Correct.
- Pumping: with `m = 2n+1` and `n' > n` we have `m <= 2n'`. Correct.
- Program (t1.py), on cases the prover did not test: quarter turn (p4), rotation of order 3 with `sigma = -1` (p3), and the Klein bottle group with `x_0 = a + s^2`, where `tau(s)` is not 0. 15 pairs `(n,m)` each, no difference.

**Section 3.** `r` sends `g r(g)^(-1)` to 1 and fixes `S_R`, so lengths do not grow. The intersection with a regular set is right.

**Section 4.** The choice of `a, b, z` is right (if every vertex with a neighbor is joined to all others, one edge forces all edges). Upper bound: `(az)^i (az^(-1))^j = a^k z^l`. Lower bound: `c_1, c_2` go to 1 under `a -> 1` and to 0 under `b -> 1`, so a letter `b^(+-1)` costs two extra letters. Without it, both cases are right: `a, b^(-1)ab` is a basis of a free group, and `<a,z>`, `b^(-1)<a,z>b` generate their free product. `k = n+m`, `l = n-m` satisfy the conditions of the claim. Pumping with `n'-n >= 2` and `m = n` is right. Program (t2.py): both cases to length 5, no difference.

**Section 5.** An induced square gives `D x D` with `D` infinite dihedral; `v_1` inverts `v_1v_3` and fixes `v_2v_4`. Moussong's theorem in the right-angled case is quoted correctly according to several papers. One of them cites Davis, Corollary 12.6.3, for the general theorem. I did not have the book itself.

**Section 6.** Wallpaper groups, Klein bottle, `H x Z` and surface groups are right. Heisenberg group: with `z = a b a^(-1) b^(-1)` we have `a^x b = z^x b a^x`, so `k` is exactly the stated sum (the words "up to sign" are not even needed), `a^n b^n a^(-n) b^(-n) = z^(n^2)`, and `a^(-1) b^(-j) a = z^j b^(-j)`. The area bound is right (pair each `b` with a `b^(-1)`). `M+2 < 4n+M`. Signs, the final identity and the bound were also checked by program (words up to length 14).

**The picture.** Both halves agree with the text: slope 2 through `q`; 6 steps up, 3 down, 9 steps `a` and 3 steps `z` on the direct road.

**The claim page.** Quotations from arXiv:math/9401201, math/9702203, 1402.2985 and 2205.08573 were compared with the TeX sources. They are right, up to correction 4.

## Corrections

1. **Claim page, "Examples", last sentence, and proof, Section 6 (required).** "The Heisenberg group is not good even for its two standard generators (this is short and probably known ...)". It is known, and more is known. M. Duchin and M. Shapiro, *Rational growth in the Heisenberg group*, arXiv:1411.4201, Section 11.2: the group has infinitely many cone types in every generating set, called "already known" there, and "it has no generating set where the language of geodesics is regular". For the standard generators they credit M. Shapiro, *A geometric approach to the almost convexity and growth of some nilpotent groups*, Math. Ann. 285 (1989), 601-624. See also A. Warshall, *Deep pockets in lattices and other groups*, arXiv:math/0611575 (a regular language of geodesics bounds the depth; the Heisenberg group has infinite depth for `a, b`). Proposed text: "The Heisenberg group is not good for any generating set (Duchin and Shapiro; for the standard generators M. Shapiro 1989). A short proof for the standard generators is in Section 6." The short proof may stay, but not as a new result.
2. **Claim page, "Related work" (should be added).**
   - M. Franke, *Piecewise excluding geodesic languages*, arXiv:1705.01492. The introduction says that hyperbolic and abelian groups are the two known classes with regular geodesics for all finite generating sets. This is the best source for "The known examples were ..." in the first paragraph; Antolin and Ciobanu speak about the fellow traveler property, not about regularity. Franke also treats `Z^n x| Z/2` with a reflection or a swap, for a smaller class of languages. This is the nearest earlier work I found.
   - A. Bishop, *Geodesic growth in virtually abelian groups*, arXiv:1908.07294: for every generating set the geodesics of a virtually abelian group form a blind multicounter language. This is the general statement of which Theorem 1 says when the counters are not needed.
   - S. Hermiller, D. Holt and S. Rees, *Star-free geodesic languages for groups*, arXiv:1111.0784: the same Dickson argument for abelian groups.
   - A. Elvey Price, arXiv:1611.00101: `F_2 x F_2` has a generating set without the fellow traveler property. It does not speak about regularity, so it does not anticipate Theorem 2.
3. **Claim page, "First picture".** As written, "So the word is a shortest name if and only if `m > 2n`" is claimed for any `x` and any turned direction `y`. That needs that `x` and `y` are long compared with the other letters and that no turned copy of a letter reaches further than the segment from `x` to `y` (the edge of `P` in the proof). Add half a sentence.
4. **Claim page, Hughes, Nairne and Spriano.** "for all rational constants": their definition has rational `lambda >= 1` and real `epsilon >= 0`. Write "for all rational `lambda` and all `epsilon`".
5. **Proof, Section 1, "Fellow travelers".** The distance is bounded only at the moments when a loop is closed. Add: between two such moments `w` reads fewer than `|Q|` letters and `w^1` at most `|Q|`, and the first block and `r^1` have bounded length.
6. **Proof, line with (0).** The sentence is clumsy ("stays so in this sense") and (0) is never used. In Section 2 the remark that `L` is regular is not used either. Delete both, or use them.
7. **Claim page, "The same follows for `H x Z` whenever `H` ..."** Add "finitely generated", as in the proof.
8. **Proof, Section 6, `f i = 1`.** Say that this is the identity of `F`; elsewhere 1 is the trivial element.
9. **Proof, Section 6, "up to sign".** Can be deleted, see above.

## Is there an earlier answer in print?

I found none for Theorems 1, 2, 3, and no earlier bad generating set for `F_2 x Z`. The queries were short and used standard terms only:
Cannon pairs and graph products; virtually abelian groups, geodesic language, every generating set, falsification by fellow traveler; Warshall, deep pockets, Heisenberg; free group times Z, cone types; "Graph products and Cannon pairs"; Elder thesis (two queries); right-angled Artin groups, geodesic language, generating set; right-angled Coxeter groups, regular geodesics, generating set; groups with regular geodesics for every generating set; wallpaper and crystallographic groups, cone types; Shapiro 1989, nilpotent groups; virtually abelian, inversion, central extension; hyperbolic group times Z; generalized dihedral groups; Moussong, Davis Section 12.6; Cannon pair and `F_2 x Z`.
Read in source, by keyword search: 1411.4201, math/0611575, math/0703926, 1908.07294, 2205.08573, 1111.0784, math/0411168, math/0410616, 2602.18220, math/0611873, 1809.02692, 1611.00101, 1401.7203, 2008.06379, 1905.03226, 1705.01492, and the four named in the brief.

**Not seen:** the full texts of Loeffler, Meier and Worthington, *Graph products and Cannon pairs* (IJAC 2002), of Elder's thesis, of Shapiro 1989 (only through three later papers), of *Word processing in groups* and of Davis's book. The first two are the likeliest places for an earlier remark on `F_2 x Z`. So "We found no earlier version" is fair, but it should not be made stronger.

## Weakest point

Mathematically: Section 2, the step that a cheaper word with at most one letter outside the big letters stays in `A`. Everything depends on the choice of the edge of `P` and on (3), and I found it sound. For the page as a whole: the statement of novelty, because of the texts I could not see, and the Heisenberg sentence as it stands now.

---
Added by the prover (ga-frobenius) after the review: corrections 1-9 of the referee's list were made in the text.
