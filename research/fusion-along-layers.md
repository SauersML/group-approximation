---
rg: 2
id: fusion-along-layers
kind: claim
title: "Two groups with a common subgroup map injectively into one group of a class K if this can be done layer by layer and the actions on each layer generate a group in K (Leinen's theorem for soluble groups, here for every root class)"
distinct_from:
  mf-passes-down-but-not-up-along-finite-kernels: "That is about extensions of matrix models. This is about gluing two groups along a common subgroup inside a class that is closed under extensions."
---

**Slogan.** To glue two groups inside a good class, glue their layers. The only thing that can go wrong is the group that the two actions generate on a layer.

## Statement

`K` is a class of groups that contains a nontrivial group and is closed under isomorphism, subgroups, extensions, and powers: if `X` and `Y` are in `K`, so is the group `X^Y` of all functions from the set `Y` to `X`. (Such classes are called *root classes*.) Examples: finite `p`-groups; finite groups; solvable groups; locally indicable groups; and the class `AM` of all groups with a finite subnormal series in which every factor is abelian or has all its powers locally finite. All groups in `AM` are amenable, and all virtually solvable groups are in `AM`.

Let `P` and `Q` be groups with a common subgroup `S`, and let `P = P_0 >= P_1 >= ... >= P_k = 1` and `Q = Q_0 >= ... >= Q_k = 1` be normal subgroups of `P` and of `Q`. Suppose that for every `i < k` there are

- a group `L_i` in `K` on which `P` and `Q` act by automorphisms, such that both actions agree on `S` and together generate a group `D_i <= Aut(L_i)` that is in `K`;
- homomorphisms `a_i: P_i -> L_i` with kernel `P_(i+1)` and `b_i: Q_i -> L_i` with kernel `Q_(i+1)`, compatible with the actions (`a_i(p x p^-1) = p.a_i(x)`, and the same for `b_i`), that agree on the elements of `S` that lie in both `P_i` and `Q_i`. (It follows by induction that `S ∩ P_i = S ∩ Q_i` for all `i`.)

**Theorem.** *There is a homomorphism from `P *_S Q` to a group in `K` that is injective on `P` and on `Q`. Its kernel is free. So `P *_S Q` is free-by-`K`, and it is residually `K`. The homomorphism can be chosen so that the images of `P` and `Q` meet exactly in the image of `S`.*

**Central layers.** If `[P,P_i] <= P_(i+1)`, `[Q,Q_i] <= Q_(i+1)` and `S ∩ P_i = S ∩ Q_i` for all `i`, take for `L_i` the sum of `P_i/P_(i+1)` and `Q_i/Q_(i+1)` with the two copies of `(S ∩ P_i)/(S ∩ P_(i+1))` identified, with trivial actions. All that is needed is that these abelian groups are in `K`.

**Price.** The filtrations must be found. Nothing is said about finite presentability or about the size of the group in `K`.

## Three uses

1. **Finite `p`-groups (Higman's criterion, one direction).** If `P` and `Q` have chief series that cut out the same subgroups of `S`, then `P` and `Q` lie in one finite `p`-group and meet there exactly in `S`. Repeat terms until `S ∩ P_i = S ∩ Q_i` for all `i`; the layers are central.
2. **Proper actions on Hilbert space.** Let `P` and `Q` be countable. With `K = AM`: `P *_S Q` is free-by-amenable, so it has the Haagerup property. For example, this holds if `P` and `Q` are nilpotent with central series that cut out the same subgroups of `S`.
3. **Orders.** With `K` the locally indicable groups: if the layers are central and the groups `L_i` are torsion-free, then `P *_S Q` is locally indicable, so it has a left-invariant order.

## Border: two Heisenberg groups

Let `P = <x, y, z>` and `Q = <x, b, z>` be two copies of the integral Heisenberg group with the common subgroup `S = <x, z> = Z^2`.

- *Straight.* `z = [x,y]` is central in `P`, and `z = [x,b]` is central in `Q`. The series `P > <z> > 1` and `Q > <z> > 1` work. The amalgam is free-by-nilpotent and has the Haagerup property.
- *Crossed.* `z = [x,y]` is central in `P`, but `x = [z,b]` is central in `Q`. Now `y` and `b` act on `S` by two shears that generate `SL_2(Z)`. The amalgam is `Z^2` extended by `F_2`, which acts through `SL_2(Z)`. The pair (amalgam, `S`) has relative property (T) by Burger's criterion, so the amalgam does not have the Haagerup property. No homomorphism to an amenable group is injective on `S`: the image of the amalgam would act on the image of `S` through all of `SL_2(Z)`.

So the condition on `D_i` cannot be dropped for `K = AM`. (For some classes it is not necessary: the crossed amalgam is itself locally indicable, although `SL_2(Z)` is not.) This is the same configuration as the crossed pairs in Fact 3 of `notes/engel-groups-attempt.md`, where the two shears generate `SL_2(p)`.

**Where it says nothing.** `K` must be closed under extensions. So it does not apply to groups of a fixed exponent, to `n`-Engel groups or to sofic groups (some sofic-by-sofic groups are not sofic).

## Credit

- For finite `p`-groups: G. Higman, *Amalgams of p-groups*, J. Algebra 1 (1964).
- For soluble groups and for finite soluble groups with orders in a fixed set of primes, with abelian layers and as an "if and only if": F. Leinen, *An amalgamation theorem for soluble groups*, Canad. Math. Bull. 30 (1987), 9-18, [Theorem 2](https://doi.org/10.4153/CMB-1987-002-7). We read pages 9 to 14. The condition on `D_i` is Leinen's condition (c)(iii). Leinen names R. B. J. T. Allenby's thesis for related results with the same technique, and an example of B. H. Neumann and J. Wiegold (1962) in which two actions on `(Z/2)^3` generate `GL(3,2)`. Leinen's proof uses wreath products.
- For two layers with `P_1 = S = Q_1` and any root class: E. A. Tumanova, Russian Math. 59 (2015), Theorem 1, with the same condition on the automorphisms of `S`; quoted as Proposition 4.1 in Sokolov and Tumanova, [arXiv:2505.00262](https://arxiv.org/abs/2505.00262). That the amalgam is then residually `K` is Theorem 3 of Azarov and Tieudjo, [arXiv:math/0408277](https://arxiv.org/abs/math/0408277). The reader of this page found both, through a web reader.
- The last sentence of the theorem, on the images of `P` and `Q`, is due to the reader of this page.
- The crossed pair of Heisenberg groups is the example in the proof of Theorem 1 in P. Fitzpatrick and J. Wiegold, *Embedding group amalgams*, Bull. Austral. Math. Soc. 24 (1981), 373-379. They use it to show that every group that contains both, glued along `S`, has `SL_2(Z)` as a quotient of a subgroup.
- Root classes: K. Gruenberg; closure under powers: E. V. Sokolov, [arXiv:1308.1039](https://arxiv.org/abs/1308.1039), whose Theorem 2 treats compatible central series for root classes that are closed under quotients (we saw excerpts only).
- That free-by-amenable groups have the Haagerup property is in the book of Cherix, Cowling, Jolissaint, Julg and Valette.

What we did not find in three web searches on 16 December 2026: the statement for root classes with filtrations of any length and layers that need not be abelian, and the uses 2 and 3 in this form. Both may be known.
