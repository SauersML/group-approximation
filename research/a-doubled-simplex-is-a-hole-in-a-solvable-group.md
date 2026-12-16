---
rg: 2
id: a-doubled-simplex-is-a-hole-in-a-solvable-group
kind: claim
title: A group Z^n x| Z^k is either nilpotent up to finite index, or a simplex doubled along its walls gives a sphere in each of its asymptotic cones that cannot be filled; so its finite sets have centres only if it is abelian up to finite index
distinct_from:
  groups-in-which-every-finite-set-has-a-centre: there nilpotent groups are excluded because volume grows faster than the dimension allows; here the groups Z^n x| Z^k of exponential growth are excluded by an explicit sphere, whose dimension is read off from the weights.
---
**Setting.** Let `rho: Z^k -> GL_n(Z)` be a homomorphism and `Gamma` the semidirect product of `Z^n` and `Z^k` with respect to `rho`. The space `R^n` is the direct sum of subspaces `V_lambda`, for finitely many linear functions `lambda: R^k -> R`, such that all eigenvalues of `rho(a)` on `V_lambda` have absolute value `e^(lambda(a))`, for every `a` in `Z^k`. The functions `lambda` with `V_lambda != 0` are the *weights*. As `det rho(a) = +-1`, the sum of all `dim(V_lambda) lambda` is 0. So if some weight is not zero, there are nonzero weights `lambda_0, ..., lambda_j` and numbers `c_i > 0` with

`c_0 lambda_0 + ... + c_j lambda_j = 0`.

We choose such a relation with the smallest possible number `j + 1` of weights. Then `1 <= j <= k`.

**Statement.**

1. *(The hole.)* If some weight is not zero, then every asymptotic cone of `Gamma` contains an embedded sphere of dimension `j` that is not contractible in the cone. It consists of `2^(j+1)` simplices, each bi-Lipschitz to a flat one, which are glued like the sides of the octahedron and its analogues in dimension `j + 1`.
2. *(The hole at finite size.)* If some weight is not zero, then there is an `L` such that for every `L'` there are an `m` and a map from the boundary of the grid `{0,...,m}^(j+1)` to `Gamma` that sends neighbours to points at distance at most `L`, and that has no extension to the whole grid that sends neighbours to points at distance at most `L'`. Neighbours are points at distance 1 in the maximum metric.
3. *(Either, or.)* The following are equivalent: some asymptotic cone of `Gamma` is contractible; all asymptotic cones of `Gamma` are contractible; all weights are zero; `Gamma` has a nilpotent subgroup of finite index.
4. *(Centres.)* The finite sets of `Gamma` have centres, in the sense of `groups-in-which-every-finite-set-has-a-centre`, if and only if `Gamma` has an abelian subgroup of finite index.
5. *(Not even pairs.)* Let `k' >= 2`. Suppose that there are a number `K` and a map `c: Gamma^(k') -> Gamma` such that `d(c(x,...,x), x) <= K`, such that `c` changes by at most `K` if its arguments are permuted, and such that `d(c(x_1,...,x_(k')), c(y_1,...,y_(k'))) <= K max d(x_i,y_i) + K`. Then `Gamma` has a nilpotent subgroup of finite index. So if `Gamma` has no such subgroup, there is not even a midpoint for pairs that moves only a little when the two points do.

Parts 3, 4 and 5 also hold for all groups with a subgroup of finite index of the form `Gamma`.

**What it says.** Take three directions in the plane that add up to zero, and the triangle that they cut out. The group `R^n x| Z^k`, which looks the same from far away up to bounded distortion, has a flat plane for every choice of a point in `R^n`. In the direction of a weight `lambda_i` two such planes come closer and closer, if the points differ only in `V_(lambda_i)`. They practically meet behind a wall, and this wall can be put wherever we like. So take the triangle in eight planes, one for each choice of "move or do not move" in the three directions. Two triangles that differ in one direction meet along the wall of this direction. Eight triangles that are glued along their sides in this way form an octahedron. It is empty: seen from far away the group has only two dimensions here, and in two dimensions there is no room to fill a sphere.

*Which hole comes first to mind.* If two weights are opposite to each other, `j = 1`, and the sphere is a loop made of four segments. This is the well-known loop that makes the Dehn function of the group `Sol` exponential. The units of a totally real cubic field give a group of the form `Z^3 x| Z^2` with three weights that add up to zero, any two of them independent. Its Dehn function is known to be quadratic, so loops are harmless. The hole is the octahedron, `j = 2`.

**What we do not know.** Is a polycyclic group in which every finite set has a centre always abelian up to finite index? The proof here needs that the points which are moved in the different directions commute with each other. For Heisenberg groups, where there is no hole, midpoints for pairs are excluded in another way: `heisenberg-groups-have-no-midpoints-for-pairs`.

**Known before.** Checked 16 December 2026 (web searches, this repository; the papers were read in part). For the groups `Sol_(2n-1)`, where `n` weights add up to zero, spheres that are exponentially hard to fill are due to Gromov, and Young showed that all fillings below this dimension are cheap ([arXiv:1303.1162](https://arxiv.org/abs/1303.1162)). For loops, `j = 1`, Cornulier and Tessera have a general theory of the Dehn function by weights ([arXiv:1310.5373](https://arxiv.org/abs/1310.5373)). Cornulier determined the dimension of the asymptotic cones ([arXiv:math/0703192](https://arxiv.org/abs/math/0703192)). For coarsely injective groups it is known that polycyclic subgroups are virtually abelian (Haettel, Hoda and Petyt, [arXiv:2009.14053](https://arxiv.org/abs/2009.14053), Corollary H). Maps as in part 5 are the *stable barycenters for `k'` points* of Durham, Minsky and Sisto ([arXiv:2009.13647](https://arxiv.org/abs/2009.13647), Definition 6.2), with the condition on `c(x,...,x)` added. Lipschitz means on metric spaces are studied by Kovalev ([arXiv:2208.03818](https://arxiv.org/abs/2208.03818)). That spheres have no symmetric means is classical (Aumann, Eckmann). We did not find the statement for all `Z^n x| Z^k`, or parts 3 to 5.
