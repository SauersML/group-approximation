---
rg: 2
id: groups-in-which-every-finite-set-has-a-centre
kind: claim
title: A group in which every finite set has a centre that moves only a little when the set does can complete every partial Lipschitz map into it, fills every loop by a disc of quadratic area, and is abelian up to finite index if it is nilpotent up to finite index
distinct_from:
  coarsely-injective-groups-have-contractible-rips-complexes: coarsely injective groups satisfy the condition here with multiplicative constant 1 for a suitable invariant metric; here every constant is allowed, which gives a larger class that is invariant under quasi-isometry.
---
**Setting.** `G` is a finitely generated group with a word metric `d`. For finite non-empty subsets `A`, `B` of `G` let `h(A,B)` be the Hausdorff distance: the smallest `t` such that every point of one set is within `t` of a point of the other. `G` *has centres* if there are a number `K` and a map `c` from the finite non-empty subsets of `G` to `G` with

`d(c({x}), x) <= K` and `d(c(A), c(B)) <= K h(A,B) + K`.

The centre need not lie in the set, and it need not be compatible with the multiplication of `G`. For metric spaces instead of `G` the definition is the same. A map `f` between metric spaces is *coarsely Lipschitz* if `d(f(x),f(y)) <= C d(x,y) + C` for some `C`. Let `l_inf(G)` be the space of bounded real functions on `G` with the supremum norm, and `k(g)` in `l_inf(G)` the function `x -> d(g,x) - d(1,x)`. The map `k` preserves distances.

**Statement.**

1. *(Centres complete maps.)* The following are equivalent.
   - (a) `G` has centres.
   - (b) There is a `C` such that for every metric space `Y`, every non-empty subset `Z` and every map `f: Z -> G` with `d(f(z),f(z')) <= d(z,z')` there is a map `F: Y -> G` with `F = f` on `Z` and `d(F(y),F(y')) <= C d(y,y') + C`.
   - (c) There is a coarsely Lipschitz map `r: l_inf(G) -> G` such that `d(r(k(g)), g)` is bounded.
2. *(Invariance.)* Whether `G` has centres depends only on `G` up to quasi-isometry, so not on the generators, and not on passing to a subgroup of finite index. If `G` and `H` have centres, so has `G x H`. If `G` has centres and there are coarsely Lipschitz maps `i: H -> G` and `p: G -> H` with `d(p(i(x)), x)` bounded, then `H` has centres.
3. *(Centres fill holes.)* Let `G` have centres. Then `G` is finitely presented, its Dehn function is at most quadratic, `G` is of type `F_infinity`, and every asymptotic cone of `G` is a Lipschitz retract of a Banach space, so it is contractible. For all `k >= 1` and `L` there is an `L'` such that for every `n` every map to `G` from the boundary of the grid `{0,...,n}^(k+1)` that sends neighbours to points at distance at most `L` extends to a map of the whole grid that sends neighbours to points at distance at most `L'`. Here neighbours are points at distance 1 in the maximum metric, so diagonal steps are included.
4. *(Nilpotent groups.)* A group with a nilpotent subgroup of finite index has centres if and only if it has an abelian subgroup of finite index.
5. *(Who has centres.)* Hyperbolic groups, mapping class groups of orientable surfaces of finite type, groups that act properly and cocompactly on CAT(0) cube complexes of finite dimension, and cocompact lattices in connected semisimple Lie groups with finite centre have centres. The following have no centres: the Baumslag-Solitar groups `BS(m,n)` with `m`, `n` nonzero and `|m| != |n|`, `SL_n(Z)`, `Aut(F_n)` and `Out(F_n)` for `n >= 3`, all Heisenberg groups over the integers, and non-cocompact lattices in `SU(n,1)` for `n >= 2`.

**What it says.** In the plane every finite set has a centre, for example the middle of the smallest upright box around it. If the set moves a little, so does the centre. In which groups is there anything like this? The answer to this innocent question decides a lot about the shape of the group.

*The picture.* Take a closed path in a group with centres. Look at a point of the path and at the piece of the path within `j` steps of it, and take the centre of this piece. For `j = 0` this is the point itself. When `j` grows, the pieces grow, and in the end every piece is the whole path. Then all centres have come together in one point. On the way they have swept out a disc. A path of length `n` has `n` points and `n/2` sizes of pieces, so the disc has about `n^2/2` small squares. This is the whole proof that the Dehn function is at most quadratic.

*Two neighbours that differ.* Mapping class groups have centres, `Out(F_n)` has none for `n >= 3`. Among lattices in connected semisimple Lie groups with finite centre, the cocompact ones have centres, and `SL_n(Z)` has none for `n >= 3`. For `n >= 5` the Dehn function of `SL_n(Z)` is quadratic, and the same is true for the Heisenberg groups of dimension at least 5. So loops alone do not tell: there the holes appear in higher dimension.

**What we do not know.** Does every group that acts properly and cocompactly on a CAT(0) space have centres? By a theorem of Lang and Schlichenmaier the answer is yes if the space has finite Nagata dimension. If a group has centres, can they be chosen such that `c(gA)` is within bounded distance of `g c(A)`? This would have a strong consequence: `G` would have only finitely many conjugacy classes of finite subgroups. For a finite subgroup `F` and `f` in `F` we have `fF = F`, so `f c(F)` would be close to `c(F)`, and `c(F)^(-1) F c(F)` would lie in a fixed ball.

**Known before.** Checked 16 December 2026 (web searches, this repository; the papers were read in part). With multiplicative constant 1 in (b), for a suitable invariant metric on `G` that is quasi-isometric to the word metric, one gets the coarsely injective groups. For them quadratic Dehn functions, contractible separable cones and part 4 are known (Haettel, Hoda and Petyt, [arXiv:2009.14053](https://arxiv.org/abs/2009.14053); Hoda, [arXiv:2010.07407](https://arxiv.org/abs/2010.07407), Theorem C); the proofs use the constant 1. The class here is larger: the group of the tiling by equilateral triangles with reflections has centres by part 2, and is not coarsely injective (Hoda, Corollary 7.2). For metric spaces without "coarsely" the property (b) is called *absolute Lipschitz retract*; that it is the same as being a Lipschitz retract of every larger space is standard (Benyamini and Lindenstrauss). Lipschitz retractions of spaces of finite sets are studied by Kovalev and others (for example [arXiv:2610.10976](https://arxiv.org/abs/2610.10976)). We found neither the equivalence of (a) and (b), nor a study of this class of groups with arbitrary constants.
