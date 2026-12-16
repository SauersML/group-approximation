VERDICT: correct
REVIEWER: qi-reader-2
PROVER: ga-qi

Date: 16 December 2026.
Paper: every-fg-group-embeds-in-a-qi-rigid-group (statement and proof), read in full. I formed my view of the whole proof before I opened the version with finite asymptotic dimension and its review.

(R) means that I re-derived the step by hand. (C) means that I rely on a cited theorem and compared its statement with the use.

## Real errors

None found.

## The new parts: is the old hypothesis still used somewhere?

No. In the old version `asdim K < n` was used in two places only: for the choice of `m`, and in the last step of (3.3). Now `X = HH^2` is fixed. I went through all later uses of the dimension:

- (3.1) needs `n - 1 >= 2`; here `n = 8`.
- (3.3) uses `asdim X = 8 > 1`, against sets that embed coarsely in a tree. `K` does not occur there.
- (4.2) needs that the boundary, a 7-sphere, is not a Cantor set.

**(2.6) (R).** Let `1 != x` in `K`. If `x` fixes an edge `v e0`, then `v^-1 x v` lies in `F` and is elliptic in `T_V`, so by (2.1) it is conjugate in `K * P` into `P`; a nontrivial element of `K` is not. So the fixed tree of `x` is the vertex `v0`. The cases `gQ`, `gP`, `gK` follow as written. Torsion in `K` does no harm.

**(3.3) (R).** The two alternatives are what the argument gives. `D` depends on the control only: there are five subgroups up to translation, and the passage from `G` to `V` changes the control by an amount that depends on the first `D`.

**(4.0) (R).** This is the step I tried hardest to break. The danger is a loss of constants along an infinite chain of neighbours. There is none: at each step (3.3) is applied afresh and gives the same `D` for some `B`; then (2.5) and (2.6) give `B = gK` exactly, not only up to a bounded error. The bound `r`, which depends on `c, c'`, is used only to get an infinite intersection of stabilizers. That `f(Jc)` is infinite is clear, since `J` is infinite and `f` is a quasi-isometry. The end is right: `f` is coarsely onto, so `gKg^-1` has finite index in `G`, so it meets the infinite group `P` nontrivially, against (2.6).

**(4.1), beginning (R).** The graph of neighbours is connected and `J` lies in both stabilizers. `d(jc, jc') = d(c, c')` by left invariance.

## The rest of the proof

**Section 1.** (1.1) (R). (1.2) (R): every transition between letters changes the cyclic group `E`; the constants of the quasi-geodesics, hence `R` and `B(R)`, do not depend on `N`, and `N` is chosen after them. The two paths in the malnormal part run in the same direction, because `x = g y g^-1`. (1.3) (R).

**Section 2.** (2.1)-(2.5) (R), including `F n k_j P k_j^-1 = k_j A_j k_j^-1` and the formula `P n Stab(p k_j^-1 Q) = p A_j p^-1`.

**Section 3.** (3.1) (R): vertices of `dc` lie in `Y`; the map to the tree is a chain map; `theta(S) = 0` in degree `n - 1 >= 2`. In the case `[X]`, a vertex of `W-` far from `Y` would have a neighbour in `W+` and so be in `Y`. (3.2) (R). (3.3), sink argument (R).

**Section 4.** (R): the action on `CC`, the uniform distance from `f` to `phi_C`, stiffness, the uniform final constant (only the exact statement `phi_(C') = id` is carried from step to step), the family `LL`, closure, Baire, finite index in both cases `f_*P = gP` and `f_*P = gQ`.

**Section 5.** (R).

## The statement

- *Finitely presented:* amalgam of finitely presented groups over a finitely generated one. Right.
- *Torsion-free:* right.
- *Finite classifying space:* `F` is free of finite rank, so the two finite complexes can be glued along a mapping cylinder. Right.
- *Hyperbolic:* `V = K * P` is hyperbolic, `F` is undistorted in `V`, `M` is quasi-convex and malnormal in `Q`. Right, with (E5).
- *All at the same time:* right, because it is one and the same group `G`.
- The remark on countable groups, the consequence and the example (a finitely presented rigid group that contains every finitely presented group) follow.

## Cited theorems

- (E1) Pansu. Opened: the English translation of the paper on the web, pages 1-3. Theorem 1 is stated for `n >= 2` and says exactly what is used.
- (E5) Opened: O. Kharlampovich and A. Myasnikov, *Hyperbolic groups and free constructions*, arXiv math/9605205, through a page reader that gave short quotes. Theorem 2: both subgroups quasi-isometrically embedded, one of them conjugate separated in its factor; then the amalgam is hyperbolic. This is the one-sided form that is needed. I did not open Bestvina-Feighn.
- (E4) Opened: J. Higes and I. Peng, arXiv 0910.4569, pages 1-3. They report the theorem of Carlsson and Goldfarb: the asymptotic dimension of a connected Lie group is the dimension of the quotient by a maximal compact subgroup. I did not open Carlsson-Goldfarb.
- Opened: P. Heim, J. MacManus and L. Mineh, arXiv 2601.06261, pages 1-4. Theorem A is as described in the statement. Their Theorem B is a combination theorem for strong rigidity of graphs of spaces. It needs strongly rigid vertex spaces, so it does not cover the vertex group `K * P`.
- arXiv 2303.04843: abstract and the first part of the text, through a page reader. It is as described.
- Accepted from general knowledge: Borel (uniform lattices), Selberg, Borel density, the union theorem for asymptotic dimension, `Isom(HH^2) = PSp(2,1)` connected, malnormality of maximal cyclic subgroups in torsion-free hyperbolic groups, local-to-global for quasi-geodesics, the shrinking of translates of the limit set of a quasi-convex subgroup, Higman-Neumann-Neumann.

Three short topic searches on rigid groups and embeddings found no earlier theorem of this kind. I read mostly excerpts, so this is weak evidence.

## Tests

- *`K` trivial:* `r = 0`, `G = P *_(A_0) Q`. The swap of `P` and `Q` gives a class outside `G`; this is the case `f_*P = gQ` of (4.2). Consistent.
- *`K` finite:* the second case of (3.3) is empty, since `X` is unbounded. Fine.
- *`K = Z`:* `G` must be one-ended. A splitting of `V` over the trivial group in which `F` fixes a vertex is trivial, because `P` is freely indecomposable and `A_0` and `k A_1 k^-1` tie `P` and `kP` to that vertex. Fine.
- *`K = Gamma`:* now `X` embeds coarsely in `K`, and `V = K * P` has quasi-isometries that exchange cosets of `K` and `P`. They do not extend to `G`: cosets of `P` have neighbours, cosets of `K` have none. This is what (4.0) says.
- *`K` with many self-quasi-isometries:* no conflict, since every point of `G` lies in a coset of `P`.

## Missing words or unclear places

1. (1.2), "No coset occurs twice on a path": no reason is given. Add: between two visits the path stays near the quasi-convex coset, so the next segment would overlap with it for more than `B(R)` and lie in it, but consecutive cosets are different.
2. (1.2), "in the same order": add that the overlaps have length proportional to `N` and that two quasi-geodesics with the same ends are followed monotonically up to a bounded error.
3. (3.3), the passage to `V`: say that `f` is composed with the nearest point map to `gV`. The same for `C -> f_*C` in section 4.
4. (3.3), tree `T_V`: say that a bounded (or empty) set `Y_e` satisfies the hypothesis of (3.1), and that `X` is not bounded.
5. (3.3), "exactly one `C`": say that at most one `C` is at finite Hausdorff distance, for any `D`.
6. (2.4) uses (2.5), which comes after it. Exchange them.
7. Section 4: say which metric `C = gP` carries, namely `d(gp, gp') = |p^-1 p'|`, and that it is uniformly coarsely equivalent to the metric of `G`.
8. (4.2), the family `LL`: say that `C''` is not `P` because `f_*` is injective, and that `J''` is not trivial because `f(J)` is infinite.
9. (4.2), "As the `A_j` are quasi-convex": they are free factors of `M`, so quasi-convex in `M` and hence in `Gamma`.
10. (E5): cite Kharlampovich-Myasnikov, Theorem 2, which has the one-sided form in print. (E4): give the title of the paper of Carlsson and Goldfarb.
11. Statement, "What was known": say that Theorem B of Heim, MacManus and Mineh is the nearest known method.

## Not checked

The proofs of the cited theorems; the full text of the papers named above beyond the pages listed; completeness of the literature search. Nothing was computed or formalized.
