---
rg: 2
id: total-collapse-holds-for-every-matrix-ideal-proof
kind: route
title: "The counting inequality at all thresholds turns negligible rule errors into negligible generators, for any ideal"
target: total-collapse-holds-for-every-matrix-ideal
requires: [total-collapse-finite-test, brin-2v-tracial-collapse, brin-groups-nv-are-fp-and-simple]
---

Notation is that of the claim. For a matrix `x` and `t >= 0` let `n_t(x)` be the number of singular values of `x` that are larger than `t`.

**2 implies 1.** Suppose `G` has a nontrivial hyperlinear quotient `Q`. Then `Q` is countable and embeds in the unitary group of a tracial ultraproduct of matrix algebras. This ultraproduct is `A/J`, where `J` consists of the bounded families whose normalized Hilbert-Schmidt norm tends to 0 along the ultrafilter. `J` is a proper *-ideal.
So `G` has a nontrivial homomorphism to `U(A/J)`.

**1 implies 2.** The image of `G` in a tracial matrix ultraproduct is a hyperlinear quotient. So by 1 every such homomorphism is trivial. Let `S` be a finite generating set. By `total-collapse-finite-test` there are finitely many words `w_1, ..., w_m` that are trivial in `G`, and `c >= 1`, such that for unitary tuples `U = (U_s)` of every size

    (1)   sum_s n_t(U_s - 1)  <=  c sum_j n_{t/c}(w_j(U) - 1)      for all t >= 0.

Let `f : G -> U(A/J)` be a homomorphism.

*Lifting.* Let `x` in `A` represent `f(s)`. In each coordinate write `x = u|x|` with `u` unitary. Then `x - u = u(|x| - 1) = u(x*x - 1)(|x| + 1)^{-1}` is in `J`, since `x*x - 1` is. So `f(s)` is represented by a family `U_s` of unitaries. Since `w_j` is trivial in `G`, the family `r_j = w_j(U) - 1` is in `J`.

*Domination.* Fix a coordinate. List the singular values of all `r_j`, each repeated `c` times (we may take `c` to be an integer), in decreasing order as `y_1 >= y_2 >= ...`. Let `x_1 >= x_2 >= ...` be the singular values of `U_s - 1`. Then `x_k <= c y_k` for all `k`, where missing terms are read as 0. Indeed, put `t = c y_k` in (1).
The right side is the number of list entries larger than `y_k`, which is at most `k - 1`. So at most `k - 1` singular values of `U_s - 1` exceed `c y_k`.

So every `k` with `x_k > 0` is matched with a singular value `y_k > 0` of one of the `cm` copies. For one copy of `r_j`, let `Q` be the partial isometry that carries the right singular vectors of `U_s - 1` for the matched `k` to those of `r_j`, and `P` the map that carries the matching left singular vectors of `r_j` to those of `U_s - 1`,
multiplied by `x_k/y_k <= c`. Both are 0 on the orthogonal complement of the vectors named. Then `U_s - 1` is the sum of the `cm` terms `P r_j Q`, with `|P| <= c` and `|Q| <= 1` in operator norm. These bounds and the number of terms do not depend on the coordinate. So the `P` and `Q` form elements of `A`, and `U_s - 1` is in `J`. So `f(s) = 1` for all `s` in `S`. QED

**Corollary 1.** Every nontrivial quotient of a simple group is the group itself.

**Corollary 2.** The restriction of a homomorphism `N -> U(A/J)` to `H` is trivial by the theorem. Its kernel is a normal subgroup of `N` that contains `H`, so it is `N`. The group 2V is finitely generated and simple by `brin-groups-nv-are-fp-and-simple`, and it is not hyperlinear by `brin-2v-tracial-collapse`. In a simple group the normal closure of a nontrivial subgroup is everything. QED
