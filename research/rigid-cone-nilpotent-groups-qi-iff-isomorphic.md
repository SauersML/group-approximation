---
rg: 2
id: rigid-cone-nilpotent-groups-qi-iff-isomorphic
kind: claim
title: If the asymptotic cone is rigid and has only affine bilipschitz maps, then quasi-isometric nilpotent Lie groups with this cone are isomorphic, at least up to class 5
---
**In plain words.** Two groups can look the same from very far away and still be different: the far view (the *asymptotic cone*) forgets the finer rules of multiplication. Is there a map between them that distorts all large distances by a bounded factor only? If the cone is flexible, such a map has many ways to bend, and this is what makes the question hard. Here the cone is stiff in two ways: its smooth symmetries, even the local ones, form a family of finite dimension, and every map of the cone to itself that distorts distances by a bounded factor is a translation followed by an automorphism. Then the coarsest part of the map between the two groups cannot bend either. It is linear, up to an error that is bounded in the mean. The finer parts may still wobble, but if the groups have class at most 5, one finds a true isomorphism by averaging them.

**Setting.** `C` is a Carnot group with Lie algebra `c = V_1 + ... + V_s`. *Affine* maps of `C` are the compositions of left translations and graded automorphisms. We assume

- (A) every bilipschitz homeomorphism `C -> C` is affine;
- (B) there is no `v`, not 0, in the complexification of `V_1` such that `ad v` has rank at most 1 on the complexification of `c`.

By a theorem of A. Ottazzi and B. Warhurst (J. Lie Theory 21 (2011), 787-811, Theorem 1, quoted in the proof of Lemma 3.2 of M. Cowling and A. Ottazzi, https://arxiv.org/abs/1408.1778v1), (B) says that the contact vector fields on `C` form a space of finite dimension, that is, `C` is *rigid*. On a simply connected nilpotent Lie group `G`, `|g|` is the distance from 1 for a left-invariant Riemannian metric.

**Theorem.** Let `G`, `H` be simply connected nilpotent Lie groups with asymptotic cone `C`, and `f : G -> H` a quasi-isometry.

1. *(The first layer does not bend.)* There are a graded automorphism of `C`, with first layer `L : V_1 -> V_1`, and a constant `K` with `|f(zg)_1 - f(z)_1 - L g_1| <= K log(2+|g|)` for all `z, g` in `G`. Here `h_1` is the class of `h` in `H/[H,H] = V_1`.
2. *(Bounded in the mean.)* Let `f` be Lipschitz (every quasi-isometry is at bounded distance from such a map). For every probability measure on the closure of the translates `g -> f(z)^-1 f(zg)` (uniform convergence on compact sets) that is invariant under `G`, the functions `F -> F(g)_1 - L g_1` are bounded in every `L^p`, `p < infinity`, uniformly in `g`, with a bound that does not depend on the measure.
3. If the commutator subgroup `[H,H]` is nilpotent of class at most 2, then `G` and `H` are isomorphic.

The condition in 3 holds if `C` has class at most 5, and for metabelian `H` of every class.

The logarithm in 1 is needed: if `C` has class 2 and `v` in `V_1` is not 0, then `z -> exp(log(2+|z|)v) z` is a quasi-isometry of `C`. In the last layer a quasi-isometry can bend much more: if `s >= 2`, then `z -> z exp(y(z))` is a quasi-isometry of `C` for every Lipschitz function `y : C -> V_s`. If `y` depends only on `z_1`, these are the shear maps of X. Xie (https://arxiv.org/abs/1308.3034).

**Which cones satisfy (A) and (B)?**

- The *ultrarigid* ones: `c` is not abelian and its only graded automorphisms are the dilations `v -> t^i v` for `v` in `V_i`, `t` real and not 0. For them (A) is Theorem 1.2 of E. Le Donne, A. Ottazzi and B. Warhurst (https://arxiv.org/abs/1104.3071v2), and (B) is easy (see the route).
- The groups of real unipotent upper triangular `n x n` matrices, `n >= 4`: (A) is Theorem 1.3 of B. Kleiner, S. Mueller and X. Xie (https://arxiv.org/abs/2201.01648), (B) is easy. Their class is `n-1`, so part 3 applies for `n <= 6`; for all `n >= 4` see `stiff-cone-qi-are-affine-modulo-second-centre`.
- All `C` with (B) whose graded automorphisms are conformal on `V_1` for some inner product: then bilipschitz maps are smooth (L. Capogna and M. Cowling, Duke Math. J. 135 (2006), 455-479), and smooth ones are affine (Cowling and Ottazzi, Corollary 5.2).

In general (B) gives (A) for maps of class `C^2` (Cowling and Ottazzi). That quasiconformal maps of rigid groups are always smooth is a conjecture (Regularity Conjecture 1.11 in Kleiner, Mueller and Xie, https://arxiv.org/abs/2004.09271). (A) does not imply (B): the complex Heisenberg groups satisfy only (A) (Theorem 1.9 there).

**Corollary 1.** A simply connected nilpotent Lie group of class at most 5 whose cone satisfies (A) and (B) is quasi-isometric to its cone only if it is isomorphic to it. Two finitely generated torsion-free nilpotent groups of class at most 5 whose cones satisfy (A) and (B) are quasi-isometric if and only if their real Malcev completions are isomorphic.

**Corollary 2.** There is a family of simply connected nilpotent Lie groups of dimension 17 and class 3, with 32 real parameters, that all have the same asymptotic cone and no two of which are quasi-isometric.

*The family.* Let `c` be the algebra in Example 3.5 of Le Donne, Ottazzi and Warhurst: `V_1 = <e1,...,e10>`, `V_2 = <e11,...,e16>`, `V_3 = <e17>`; it is ultrarigid. For a skew form `w` on `V_1` let `c_w` have the brackets of `c` and in addition the term `w(x,y) e17` in `[x,y]` for `x, y` in `V_1`. The isomorphism classes of the `c_w` correspond to a point and the points of a real projective space of dimension 32 (see the route).

*What was known about such families.* The real cohomology ring is a quasi-isometry invariant (R. Sauer, https://arxiv.org/abs/math/0312129v2, for finitely generated groups; T. Gotfredsen and D. Kyed, https://arxiv.org/abs/1904.03862, for Lie groups). By a hand computation of one referee (in the third review of the route; nobody has checked it) it determines `c_w` up to isomorphism whenever the coefficient of `e3* ∧ e4*` in `w` is not 0. These `w` already form a family with 32 parameters. So the statement of Corollary 2 also follows from the theorem of Gotfredsen and Kyed and that computation, and Corollary 2 is an illustration, not a new fact. We do not know whether the ring separates the other `c_w`. Our theorem treats all pairs at once, and no invariant has to be computed. We do not have an explicit pair of groups with a cone that satisfies (A) and (B) which the theorem separates and the cohomology ring does not.

**Relation to earlier results.** Le Donne, Ottazzi and Warhurst show that a group with an ultrarigid tangent cone is locally quasiconformal to it only if it is isomorphic to it. That is a statement about small distances. There the maps `f^-1 o (translation) o f` are quasiconformal, hence affine. For a quasi-isometry they are only quasi-isometries, and this says nothing about bounded distances. M. Amann (https://arxiv.org/abs/1710.04542) proves that quasi-isometric groups are isomorphic for some families, with the cone and the cohomology ring, and shows that these two together do not suffice in general. M. Mukherjee, S. Samanta and S. Thandar (https://arxiv.org/abs/2610.13055) study averages of the first layer of a quasi-isometry; if the first layer is linear up to a bounded error, with linear part `L`, they get an isomorphism of the real cohomology rings that is the transpose of `L` in degree one. Our earlier result `abelian-by-line-cone-first-deformation-qi-invariant` treats cones with an abelian ideal of codimension 1. None of them satisfies (B): every `v` in the first layer of the ideal has `ad v` of rank at most 1. So the two theorems have no cone in common.

**What was searched (16 December 2026).** Our own graph; the web for quasi-isometry together with rigid and ultrarigid Carnot groups, Tanaka prolongation, nilpotent groups with the same cone, and displacement cocycles; ten papers that cite arXiv:1104.3071, by title (up to six more could not be listed); the papers named above. We found no earlier proof. MathSciNet and zbMATH were not searched. D. Kyed and H. D. Petersen announced the full conjecture in version 1 of https://arxiv.org/abs/1503.04068 and took it back in version 2. K. Das (https://arxiv.org/abs/2611.12009v1) announces it for finitely generated groups; why we do not use this is said in `nilpotent-l56-and-l57-are-not-quasi-isometric`.

**What is open.** Part 3 if `[H,H]` has class 3 or more. (If the cone is stiff not only in the first layer but also in higher ones, `stiff-cone-qi-are-affine-modulo-second-centre` gives the isomorphism in every class, and the logarithm in part 1 becomes a constant for class at least 3.) Cones that satisfy only one of (A) and (B). Cones that are neither rigid nor of the kind in our earlier theorem; for all of these except `R^n` and the real and complex Heisenberg groups, Kleiner, Mueller and Xie show that quasiconformal maps, after composition with one of finitely many graded automorphisms, locally preserve the foliation by the cosets of a closed subgroup that is neither trivial nor everything (Theorem 1.12 in https://arxiv.org/abs/2004.09271). We do not know whether this can replace (A).
