---
rg: 2
id: currents-of-a-group-need-not-come-from-splittings
kind: claim
title: Which elements of H_1 of a group survive in uniformly finite homology, with a survivor that no splitting over an amenable group explains
---
**What is known, and to whom the objects belong.** Let H_n^(∞)(G; ℤ) be the homology of bounded integral chains on G (uniformly finite homology, J. Block and S. Weinberger). A. Dranishnikov studies the kernel of H_n(G; ℤ) → H_n^(∞)(G; ℤ) for every n: a closed orientable n-manifold with fundamental group G has a universal cover of macroscopic dimension less than n exactly if its class lies in this kernel. Here the macroscopic dimension is his modification of Gromov's, defined with Lipschitz maps ("small classes", [arXiv 1005.0424](https://arxiv.org/abs/1005.0424), [arXiv 1208.0524](https://arxiv.org/abs/1208.0524)). For amenable G the map is injective over ℝ (Attie, Block and Weinberger; Attie; M. Blank and F. Diana, [arXiv 1309.6097](https://arxiv.org/abs/1309.6097)). For closed aspherical 3-manifolds the case n = 1 is dual to the weakly bounded classes of degree two, which R. Frigerio and A. Sisto determine ([arXiv 2003.01146](https://arxiv.org/abs/2003.01146)). The group in part 7 is a variation of a group of A. Minasyan ([arXiv 1403.1149](https://arxiv.org/abs/1403.1149)). This page is about degree one: which elements of G die?

**Setting.** Let G be infinite and finitely generated. The *flow* of s in G is the bounded 1-cycle Σ_x (x → xs) on G. Let S(G) be the set of all s whose flow is the boundary of a bounded integral 2-chain: a sum of triangles of diameter at most r, for some r, with bounded integer coefficients. This is a normal subgroup that contains [G, G]. Call s a *current* if no power sⁿ, n ≥ 1, is in S(G), and let c(G) be the rank of G/S(G). So c(G) ≤ b_1(G).

**A picture.** In every house x in G live 1 + K people. One person of each house moves from x to xs, and the others are at home again at the end. A *round* is a set of disjoint exchanges between people in the same house or in neighbouring houses.

**Theorem.**

1. *(Exchanges.)* s is in S(G) if and only if for some finite K the step x ↦ xs can be done in finitely many rounds.
2. *(Splittings make currents.)* Let G act on a tree without inversions, and let e be an edge with amenable stabilizer. Let φ_e(s) be the number of edges in the orbit of e that the path from p to sp crosses, counted with sign. If φ_e(s) ≠ 0, then s is a current.
3. *(Room kills currents.)* If s commutes with a finitely generated non-amenable subgroup, then s is in S(G).
4. *(Right-angled Artin groups.)* For G = A_Γ an element s is in S(G) if and only if the exponent sum of v in s is 0 for every vertex v of Γ whose neighbours are pairwise joined. So c(G) is the number of these vertices.
5. *(Free-by-cyclic groups.)* Let N be free of rank n ≥ 2 and G = N ⋊ ⟨t⟩. Then t^{2(n−1)} z is in S(G) for some z in N. If b_1(G) = 1, then c(G) = 0.
6. *(Limits.)* Let G be the limit of surjections G_1 → G_2 → … of finitely generated groups, and let s_i in G_i be mapped to each other, with limit s. If s_i is a current of G_i for infinitely many i, then s is a current of G.
7. *(A current without a splitting.)* There is a finitely generated group Q with b_1(Q) = c(Q) = 1 such that every action of Q on a tree without inversions and with amenable edge stabilizers fixes a vertex.

By part 7 the converse of part 2 is false. Q is a limit of groups that split over finite groups, and it is not finitely presented: otherwise it would be one of these groups. **For finitely presented groups we do not know whether every current comes from a splitting over an amenable group.** For amenable groups, for right-angled Artin groups and for the groups in part 5 with b_1(G) = 1 this is so, by parts 2, 4 and 5; for amenable groups see the end of the proof page.

**Examples.**

- ℤⁿ and the free group of rank n have n currents. The group of a closed orientable surface of genus g ≥ 1 has 2g: cut along simple closed curves (see the end of the proof page). The Baumslag–Solitar group BS(m, n) with 1 ≤ m < n has one, its stable letter.
- In F_2 × ℤ the elements of S(G) are those with trivial image in the abelianization of F_2. So growth, the number of ends and amenability do not decide which elements die.
- The figure-eight knot group is F_2 ⋊ ℤ with b_1 = 1, so it has no current. Braid groups on at least three strands have none by part 3: a power of each element is central modulo commutators.
- *Thompson's group F.* By parts 2 and 3, S(F) = [F, F] if F is amenable, and S(F) = F if it is not. This is a dichotomy, not progress on the amenability of F.

**Idea.** A person who walks along a path and changes places at each step pushes everybody on the path one step back. If the flow is 0 on every edge, these pushes cancel in pairs; if it is a boundary, it can be made 0 by turning triangles. An amenable edge group carries Følner sets, and these give finitely supported cochains that see the flow but have a small coboundary. A non-amenable centralizer has a flow of its own with a source at every point, and this fills the flow of s. For part 7 two copies of a group M are glued along finite groups that grow, and a loop is folded in two ways in turn. Each stage splits over a finite group, and the loop crosses it once, so by part 6 the loop stays a current. In the limit the distances in a tree would have to be divisible for ever, so there is no such tree.

**Search for earlier answers (2026-12-16).** Besides the papers above we looked at R. Bottinelli and T. Kaiser ([arXiv 2001.04857](https://arxiv.org/abs/2001.04857)), who ask when the whole group H_1^(∞) is 0, at the index map of H. Matui for topological full groups ([arXiv 0909.1624](https://arxiv.org/abs/0909.1624)), and at two papers on cellular automata as a coarse homology theory ([arXiv 2602.16572](https://arxiv.org/abs/2602.16572), [arXiv 2603.10501](https://arxiv.org/abs/2603.10501)); of these four we searched the text and did not read all. We made eight short web searches. MathSciNet and zbMATH were not searched. We found no earlier version of parts 2 and 4 to 7. Part 3 is an easy use of the theorem of Block and Weinberger, and we do not claim that it is new.

## Attempts

- We first took S(G) for a new object. It is Dranishnikov's kernel in degree one.
- *A current without a splitting, first try.* If only one of the two kinds of foldings in part 7 is used, then the limit is an HNN extension over an infinite locally finite group. This group is amenable, so the current comes from a splitting. Both kinds have to occur infinitely often.
- *After the review.* The reviewer found all parts proved and listed ten points of wording and missing half-sentences. We repaired them in the way the review proposes; the reviewer has not read the pages again after that.
- *Finitely presented groups.* Part 6 gives nothing new for them, since a finitely presented limit is reached after finitely many steps.
