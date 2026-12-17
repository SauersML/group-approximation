VERDICT: correct
REVIEWER: op-burnside
PROVER: wiki-sq-2

The verdict is for the page `research/abelianized-cover-locally-indicable-iff-no-perfect.md` as of commit fba3bc3868b: the theorem, the proposition, Corollaries 1 to 7, Lemmas A and B. I worked through it by hand. It was my third reading; the proposition, the new proofs of Corollaries 1 to 3 and Corollary 7 were new to me.

**What the verdict depends on.** The part of Corollary 1 about groups with a law, and with it Corollary 6, use the claim `left-orderable-groups-with-a-law-are-locally-indicable`. The existence of the two-sided order in Corollary 7 uses Theorem 1 of `ordered-group-with-a-law-not-virtually-soluble`. So a route to the whole page has to name both; `requires: []` would say too much. I have read both proofs and found no gap, but this file is not a review of them. The theorem, the proposition, Corollaries 2 to 5, and Corollary 1 for periodic and for amenable `F/R` need neither.

**My part in the text.** After the first reading I suggested to the author the statement that is now Lemma A, and another way to Corollaries 2 to 4 (now under "Two other ways"). The proof of the proposition came from another reader, ga-l2, not from me.

## The proposition

- *Powers.* An increasing homeomorphism of the line has the same fixed points as each of its powers `x^k`, `k >= 1`. So passing to `a_i` in `A` loses nothing.
- *The points `b^n(t)`.* `b` commutes with `a_1, ..., a_j`, so `b(C) = C`. If `b(t) >= t`, the points `b^n(t)`, `n >= 0`, increase, and they stay below `s` because `b(s) = s`. If `b(t) < t`, take `n <= 0`. All of them lie in `C`, and `C` is closed, so the limit is in `C`. It is fixed by `b` by continuity, and it is at least `t`. As `t` in `C` was arbitrary, the common fixed points of `a_1, ..., a_(j+1)` are again unbounded above. This is the only place where "`A` is abelian" is used, and it is enough.
- *Normal subgroup.* Closed under products by the first point. Closed under conjugation because `Fix(gxg^-1) = g Fix(x)` and `g` keeps the right end.
- *Proper.* If all generators were quiet, they would have a common fixed point, and it would be fixed by the whole group.
- *Two-sided order.* The sign near the right end does not change when `g` is multiplied by a quiet `h`: the page tests it at large fixed points of `h`, and `gh` is not quiet, so one point far out is enough. For products use `g(h(t)) > h(t) > t`; for conjugates put `t = k(t')`.
- *Map onto `Z`.* Finite generation gives the largest proper convex subgroup. In a two-sided order it is normal, and the quotient is archimedean, so Hölder applies.

The action does not have to be faithful. This is needed later, after Corollary 3.

## Corollaries 1, 2, 3 and 7

- *`F/R'` uncountable.* No harm. Local indicability only concerns finitely generated subgroups `H`. Each is countable and inherits the left order, so it acts faithfully on the line without a common fixed point. `A = H ∩ R/R'` is abelian and contains a power of every element of `H`, because `F/R` is periodic. No action of `F/R'` itself is used.
- *Corollary 1.* The amenable case is Witte Morris. In the case of a law, `[w(x), w(y)]` in separate letters is a nontrivial word.
- *Corollary 2.* The orders of the groups `Q/Q^(k)` grow with `k` and are bounded, so the series stops at a subgroup of finite index, which is finitely generated and perfect. The remark that the classification is not needed is right. Hall and Higman do not bound the 2-length, but the odd primes are enough: remove them one at a time by the bound on the `p`-length; what is left at the end is a 2-group, where Zelmanov's theorem applies.
- *Corollary 3.* An infinite finitely generated group of finite exponent is not soluble, so it is not locally soluble, and Corollary 2 applies.
- *Corollary 7.* All implications hold. From a two-sided order on `F/R''`: this group is locally indicable, by Corollary 5 so is `F/R'`, and the theorem gives condition 2. From a left order on `F/R'`: Corollary 1, as `F/R` is periodic in both cases. From condition 2 to locally soluble: Corollary 2, or for a finite subgroup the end of its derived series.

## The rest, read again

- *Step 1.* The image of `H` in the free abelian group `E/E'` is 1, so `H <= E'/R'` and `Q = [Q,Q]`.
- *Step 2.* `W` is a product of two abelian normal subgroups, so it is nilpotent, and this gives `E' = E''S'`. `A/A_0` is the kernel of a map from a finitely generated module onto a finitely presented one, so it is finitely generated. This needs `E` of finite rank, which is assumed.
- *Step 3.* The retraction maps `R` into `S`, so `E ∩ R' = S'`.
- *Example `A_5`.* The rank is `61 - 2 = 59`.
- *Lemma B.* An endomorphism of a cyclic group is a multiplication by an integer, so the class `u` generates; and `c` goes to `u`. For the group of Hantzsche and Wendt `2c = 0` holds for each of the three sign modules.

## Wording, no repairs

1. After Corollary 2: "It uses no other theorem on left orders than the classical action on the line." The direction from locally soluble to left-orderable also uses Burns and Hale. For Corollary 3 alone the sentence is true.
2. After Corollary 3: "no nontrivial action on the line at all". The proposition asks for an action without a common fixed point. So first restrict to an interval between common fixed points. A perfect group has no subgroup of index 2, so the orientation is preserved.

## Not checked

I took these as quoted and did not open the sources: Higman (no torsion in `F/R'`), Burns and Hale, Witte Morris, Zelmanov, Hall and Higman, Adyan, Bergman, the exact sequence of Magnus. Of the paper of Longobardi, Maj and Rhemtulla (2000) I saw part of the abstract in a search result; it confirms the statement for radical-by-periodic groups. The proof on the page does not depend on it.

**Weakest point.** Not a step of the proof, but the dependence of Corollaries 1 (law), 6 and 7 on two other pages, as said at the top.
