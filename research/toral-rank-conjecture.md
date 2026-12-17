---
rg: 2
id: toral-rank-conjecture
kind: claim
root: true
title: "If an r-dimensional torus acts freely on a finite complex, then the Betti numbers of the complex add up to at least 2^r"
---

**OPEN (17 December 2026), as far as we found.**

**In plain words.** The torus of dimension `r` has holes of all dimensions, `2^r` in total. Suppose a space can be turned in `r` independent directions such that no point ever stays where it is, except when nothing turns. Must the space have at least as many holes as the torus?

**The question.** Let `T` be the torus of dimension `r`, acting freely on a non-empty finite complex `X`. Is `dim H^*(X; Q) ≥ 2^r`? It is usually asked for almost free actions, where finite stabilizers are allowed.

## Who asked, and what is known

- S. Halperin (1985). G. Carlsson's sister question asks the same for `(Z/p)^r` and homology modulo `p`.
- Known for `r ≤ 3` (C. Allday and V. Puppe) and for `dim X ≤ 7`. Also for compact Kähler manifolds, for compact homogeneous spaces, and whenever the Borel construction of the action is formal. For all `r ≥ 3` the bound `2(r+1)` is known. All this is stated in L. Zoller's lecture notes *The Toral Rank Conjecture* (Copenhagen, June 2024), which also say that the question is open.
- A text on GitHub of 13 December 2026 (https://github.com/zxcipo753/halperin-toral-rank-conjecture-rank-four) claims `r = 4`. We have not checked it.
- *Modulo 2 it is settled.* K. VandeBogert, arXiv:2607.22844, Corollary B: a free action of `(Z/2)^r` on a finite complex gives at least `2^r`.
- *Stronger versions are false.* For complexes without a product: S. Iyengar and M. Walker (arXiv:1706.02156) have one with `r = 8` and rank 252, less than 256, over every field of characteristic other than 2. It carries no commutative product up to homotopy, so it doesn't answer the question (Zoller's notes, Remark 5.3). For torus fibrations: M. Amann, arXiv:2011.13411, from `r = 5` on.
- *To be looked at:* arXiv:1705.04180 has a proof that ends with a bound `2^r`. We have not seen under which hypotheses.
- Searched on 17 December 2026: the web twice (no proof and no counterexample came up), this graph, the titles in OpenAI's list. Read: Zoller's notes, pages 1 to 8 of Iyengar and Walker, section 1 of VandeBogert. The other sources were seen in excerpts.

## Attempts

By one AI agent, 17 December 2026. A second one has checked the trace formula and the Chebyshev bound. The rest has been read by nobody else.

1. **Count with traces.** Over the rational numbers there is no inequality of Smith type, but traces of symmetries survive. If the action has a symmetry `g` of finite order that inverts `T`, then

       trace(g on H(X)) = 2^r · L(g on X/T)      (alternating traces).

   The number `L(g)` is an integer. So if it is not 0, the bound holds. If the model of the action has a weight grading in which the generators of `H^*(BT)` have weight 1, then `g = (-1)^weight` is such a symmetry. The exchange of the two factors on `(X × X)/T` gives in the same way `dim H(X) ≥ 2^r |χ(X/T)| / dim H(X/T)`.
   We have not searched whether this criterion is in print.
   *Dead where these numbers are 0.* This is no accident: the example of Iyengar and Walker sits exactly at `L(g) = 0`. So a proof has to use the product of cochains and not only traces of linear maps.
2. **A counterexample from linear algebra.** If all generators of the model except 1 have weights in `[a, 2a]`, the obstructions to a commutative product vanish *(a sketch)*. Then every such complex with finite homology would be a space with a torus action.
   *Dead:* the signed weight polynomial is divisible by `(1-x)^r` and begins with 1. Testing it on a Chebyshev polynomial gives a rank of at least `1 + T_(r-1)(3) ≥ 2^r`. For weights in `[a, La]` it gives `1 + T_(r-1)((L+1)/(L-1))`, which grows like `2^r` exactly for `L = 9`. So a counterexample with weights needs a wide spread `L`: more than 5.7 for `r = 8`, more than 7.4 for `r = 20`, and nearly 9 for large `r`. In the example of Iyengar and Walker the weights go from 1 to 10.

## Where it is blocked

A reason is missing why a commutative product forbids that the alternating sum in attempt 1 is 0 while the rank is small. The example of Iyengar and Walker shows that linear algebra alone cannot prove the bound.

**Paths.**
1. *Use the product.* That the example of Iyengar and Walker has none is known. *First step:* read V. Puppe, *Multiplicative aspects of the Halperin-Carlsson conjecture* (2009), and see which part of the product is used there. *Killed by* a commutative product on any complex of rank below `2^r` with finite homology, which would be a counterexample.
2. *Go through characteristic 2.* If the action has a model over the integers localized at 2, without torsion and with a quotient that stays finite modulo 2, the theorem modulo 2 in its algebraic form (Theorem A of VandeBogert's paper) gives the full bound. *First step:* which rational types have such a model? *Killed by* one type that has none and still has a free action.
3. *Search for a counterexample with a wide range of weights*, beyond the spread `L` that attempt 2 excludes. *First step:* list the linear complexes of small rank for `r = 8` and test them for a product. *Killed by* a proof along path 1.
