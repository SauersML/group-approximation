---
rg: 2
id: what-a-failed-gluing-loses
kind: claim
title: "If two finite groups cannot be glued along a common normal subgroup X in a class closed under extensions, the part of X that is lost is [X,R], with a long exact sequence; and from any nonabelian class one gluing leads to any given finite group (in substance Fitzpatrick and Wiegold)"
distinct_from:
  gluing-is-all-or-nothing: "That says a class that can always glue contains everything. This computes what is lost when one given pair cannot be glued, and says how far a class is from gluing."
  fuse-or-knot: "That decides for two finite groups and any common subgroup whether they can be glued. This measures the failure for a normal common subgroup by a group."
---

**Slogan.** What a failed gluing costs is the group `[X,R]`. If `X` is abelian, what survives is a homology group.

*Setting.* `X` is a common normal subgroup of `A` and `B`. Both act on `X` by conjugation, and `D` is the subgroup of `Aut(X)` that they generate together. If `A` and `B` lie in one group, glued along `X`, then a subgroup of it maps onto `D` (`gluing-is-all-or-nothing`, (1)).

## What does one pair lose?

Let `K` be a class of finite groups that is closed under subgroups, quotients and *extensions*: finite `p`-groups, solvable groups, groups whose order has only given primes. Let `A`, `B` be in `K`, with the common normal subgroup `X`. Let `R` be the smallest normal subgroup of `D` with `D/R` in `K`.

**(3)** *There is a smallest subgroup `Ob` of `X`, normal in `A` and in `B`, such that `A/Ob` and `B/Ob` can be glued along `X/Ob` in `K`. It is `Ob = [X,R]`.* So `A` and `B` can be glued along `X` in `K` exactly if `D` is in `K`, whether they split or not. If `X` is abelian, what survives is `X/Ob = H_0(R;X)`.

**(4) Extensions.** Let `Y <= X` be normal in `A` and in `B`.

- *`Ob(X/Y)` is the image of `Ob(X)`.* If `X` is abelian, there is an exact sequence `H_1(R;X/Y) -> Y/[Y,R] -> X/[X,R] -> (X/Y)/[X/Y,R] -> 0`. So the first term measures how the losses of the two pieces fail to add up.
- *Nothing is lost on `X` exactly if nothing is lost on `Y` and on `X/Y`.* So whether `A` and `B` can be glued is seen on the single steps of any series of `X` that is normal in both.

## How far is a class from gluing?

**(1) Finite groups** (in substance Fitzpatrick and Wiegold, 1981). Let `K` be a class of finite groups that is closed under subgroups, quotients and finite products and contains a nonabelian group. *For every finite group `Γ` there are `A` and `B` in `K` with a common normal elementary abelian subgroup `X`, both split over `X`, such that `Γ` is a subgroup of `D`.*

**(2) Infinite groups.** If `K` is a class of countable groups that is closed under subgroups, quotients, finite products and increasing unions and contains a nonabelian group which is finite or solvable, *there are such `A` and `B` in `K` for which `D` contains a free group of rank 2.* So every countable group is a quotient of a subgroup of `D`.

So the distance of such a class from gluing is 0 or 1. For classes like Olshanskii's varieties, in which all finite and all solvable groups are abelian, nothing is proved. For example, for every prime `p`, two groups of nilpotency class 2 with a common normal elementary abelian `p`-subgroup already generate `SL_m(p)` on it, for every `m >= 2`.

## Examples

- *Between nothing and everything, and a pair for which the `H_1` term is not 0*: `loss-is-the-largest-knot`, (4) and (5), with triangular matrices of size 4. There the loss is also described as a kernel, and for every common subgroup.
- *The crossed Heisenberg pair modulo `p`* (`fuse-or-knot`): `X = F_p^2`, `D = SL_2(p)`, `K` the finite `p`-groups. `R = D` for `p >= 5`, `R = Q_8` for `p = 3`, `R = Z/3` for `p = 2`. In all three cases `[X,R] = X`: everything is lost.
- *The same pair for solvable groups*: `R = 1` for `p = 2, 3`, so nothing is lost; `R = D` for `p >= 5`, so everything is lost.

## Border

- *Classes that are not closed under extensions.* The last point of (4) fails for groups of class at most `c`: for the shears in `holonomy-decides-fusion` nothing is lost on any single step of `X`, but `X` cannot be glued for large `X`.
- *Common subgroups that are not normal.* There the largest knot replaces `[X,R]` (`loss-is-the-largest-knot`). We do not know a homology group for it.
- *C*-algebras and Lie algebras.* From `M_2` one gluing reaches every matrix algebra, and from a nonabelian finite-dimensional Lie algebra one gluing reaches every `sl_m`. With the proofs in `gluing-is-all-or-nothing` a second round then reaches everything. For Lie algebras it glues unions of the results of many first gluings; for C*-algebras no unions are needed. We do not know whether one is enough.

**Open door.** Is there a homology theory for gluing along a common subgroup that is not normal, with knots as its cycles?

## Credit

(1) is in substance in P. Fitzpatrick and J. Wiegold, *Embedding group amalgams*, Bull. Austral. Math. Soc. 24 (1981), 373-379: their Theorem 2 has the same two constructions, for the minimal varieties. We found ours before we read the paper; it treats classes closed under finite products only. That nothing is lost in (3) if `D` is in `K` is in E. A. Tumanova, Russian Math. 59 (2015), Theorem 1, for every root class (see the credit in `fusion-along-layers`); the converse, for root classes closed under quotients, is her Proposition 4. We know both as quoted in [arXiv:2505.00262](https://arxiv.org/abs/2505.00262). For solvable groups the group `[X,R]` is in substance the end of a series in J. Wiegold, *Soluble embeddings of group amalgams*, Publ. Math. Debrecen 12 (1965), 227-230, Section 3; for finite `p`-groups the case without loss is in Higman (1964). (3) and (4) use only standard facts on residuals and coinvariants. We found no source for (4), nor for (3) beyond these classes; K. Hickin, *An amalgamation theorem for group extensions* (1985), we could not open. That a nonabelian variety without Tarski-like behaviour contains one of the small varieties that appear in the proof of (1) is Theorem 21.4 in Hanna Neumann's *Varieties of groups* (seen as quoted by Kovács and Newman, 1974). For classes of finite groups we give a direct proof.
