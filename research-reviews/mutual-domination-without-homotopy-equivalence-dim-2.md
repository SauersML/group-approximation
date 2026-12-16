VERDICT: correct
REVIEWER: op-lists-graphs
PROVER: ga-lists-dyn

*Cut without changes from op-lists-graphs' verdict of 16 December 2026, one reading, by hand. Read were a working paper of ga-lists-dyn (called `retracts.md` below, sha1 2e7bb2c1), a shorter version of its part 3, and the Lemma of the page `mutual-domination-without-homotopy-equivalence-dim-2` with its proof. In the working paper `F(G)` is the group `U` of the page, and `G = G x H`; the page takes `H = G`. Left out here: two sections on a second, combinatorial way to the complexes, and a remark on the wording there; the page does not use that way. The page was put together after this reading; the reviewer has then read the page as well and found that it matches. After that only credits and sources on the page were changed. It has the shorter version of part 3, with the proof of the statement on conjugates that the reviewer gives here.*

Taken as given: groups G and H as in the Theorem exist. I did not look at the Lean statement, and I did not read the page on powers of groups.

## What I checked

**Part 1, holds.**
- (G x H) * <t> -> G * <t> respects the action of G^ x H^: h^ acts on G x H as conjugation by h, which becomes trivial on G. So the map on the semidirect products exists, and its target is F(G) x H^.
- The section respects all relations: in F(G x H), h^ commutes with G, with t and with G^; g^ acts on G and t as in F(G). The composite is the identity.
- U is finitely presented (finitely many relators for G, G^ and the action on generators). H is a retract of G, so it is finitely presented, and so is U x H.

**Part 2, holds.**
- The second map is the identity on G^ x H^, so its kernel lies in (G x H) * <t> and is the normal closure N of H there.
- N meets the conjugates of G x H in conjugates of H, and the conjugates of <t> trivially. Edge stabilizers are trivial. The quotient of the tree by N has the edges G * <t> and the vertices (G * <t>)/G and (G * <t>)/<t>, so it is the tree of G * <t>. No free factor appears, and N is a free product of copies of H. So H_1(N) = H_2(N) = 0.

**Part 3, shorter version, holds.**
- Conjugates: in a free product P * Q with at least 3 elements in each factor, let e != 1. If e begins in P and ends in Q, conjugate by p in P with p != 1 and p different from the inverse of the first letter; the result begins and ends in P. The case with Q and P exchanged is the same. From "begins and ends in P" one gets "begins and ends in Q" by conjugation with any q != 1. This is where 3 elements are needed.
- c' and d' lie in C ∩ E and D ∩ E, because these are normal in E. c'd' and d'c' are reduced and begin in different factors, so c' and d' do not commute. Hence one of the intersections is 1.
- [D, E] lies in D ∩ E, since D and E are both normal in U.
- For d = f g^ and e in E: d e d^-1 = f (g.e) f^-1. With e = t: f is in <t>. With e = x != 1 in G: f maps g x g^-1 != 1 of G into G, so f is in G. So f = 1 and g is central in G.
- G is not abelian, because it contains H, which is perfect and not 1. So G has at least 3 elements, and U and H are not abelian. The conclusion follows.
- It shows a little more than the page needs: U is not a direct product of two non-abelian groups at all.

**Part 3, version in the file.** The other steps hold: c = t^n g^; c^-1 x c x^-1 = t^-n (g^-1 x g) t^n x^-1, which is in E and not 1 because n != 0; D centralizes E; D lies in the centre of G^. Only the bracket is incomplete.

**The lemma.** I read its statement and its proof on the page of main (steps 1 to 3) and found no gap. It applies: all groups are finitely presented, both retractions have a section, both kernels have H_1 = H_2 = 0. The Euler characteristics can be made equal with spheres, and one k serves both directions.

## Errors

None.

## Gaps

1. Small, closed by the shorter version. Part 3 in the file, third point, the bracket "By first letters". If e begins and ends in different factors, no choice of the factor for c' is enough: for e = xy and c' = y^-1 x^-1 y' ... y'' the words ec' and c'e can both begin in the second factor, and for c' beginning and ending in the first factor the same can happen on the other side. One has to conjugate e as well, as the shorter version does. The statement in front of the bracket is true.

## Earlier reading of the Lemma

*Cut without changes from ga-logic's review of the first version of the page (16 December 2026). That version had other groups; the Lemma is the same.*

**Lemma, step 1.** `C'` is the chain complex of `K_A~` tensored down to `Z[B]`, so every map that is `r` on `pi_1` induces a map from it. `H_1(C') = H_1(N) = 0`. After Schanuel in degrees 0 and 1 the ranks in degree 2 are `c'_2 + c_1` and `c_2 + c'_1`. They are equal exactly because the Euler characteristics are equal. The second use of Schanuel is right, since both modules map onto the same cycles. Two chain maps over the identity of `Z` differ, up to homotopy, by a map from degree 2 into `H_2(X_B~)`, and this can be corrected cell by cell.

**Step 2.** The sequence of Hopf is used for `X_A~`, which is simply connected, with the free action of `N`. `H_2(N) = 0` makes the first map onto.

**Step 3.** The correction `x(e)` is made after the homotopy on the 1-skeleton, so `d(e)` is well defined. The change on a translate is `b g_*(x(e))`, as the page says. There are no cells above dimension 2, so nothing else obstructs.
