---
rg: 2
id: a-local-rule-can-tell-infinite-from-finite-proof
kind: route
title: Keep only the deceived places; they form a finite network again, in which again only a fixed share is deceived
target: a-local-rule-can-tell-infinite-from-finite
requires:
  - cayley-graphs-can-have-the-eigenvalue-one-half
  - rigid-graphs-are-limits-iff-their-group-is-sofic
---
The two required pages are used only for the examples.

**A remark on balls.** `B_R(v)` is the graph induced on the vertices at distance at most `R` from `v`. A shortest path from `v` to a vertex of `B_R(v)` stays in `B_R(v)`. So distances from `v` up to `R` can be measured inside `B_R(v)`, and an isomorphism `B_R(v) -> B_R(v')` with `v -> v'` restricts to isomorphisms `B_k(v) -> B_k(v')` for `k <= R`. In particular `R`-deceived vertices are `k`-deceived for `k <= R`.

## Theorem 1

**The product rule.** Let `H` be a finite network with `n` vertices, and `V_R` the set of its `R`-deceived vertices. We show `|V_(R+r)| <= a_r |V_R|`. If `V_(R+r)` is empty, this is clear. Otherwise `V_R` is not empty, because `V_(R+r)` is a part of it. Let `H'` be the graph induced on `V_R`. This is a finite network.

*Claim: every `v` in `V_(R+r)` is `r`-deceived in `H'`.* Let `f` be an isomorphism from the ball of radius `R+r` around `v` in `H` to the ball of the same radius around `f(v)` in `X`. Let `w` be a vertex of `H` with `d(v,w) <= r`. All vertices at distance at most `R` from `w`, and all shortest paths from `w` to them, lie in the ball of radius `R+r` around `v`. The same holds in `X` for `f(w)`, which has distance at most `r` from `f(v)`. So `f` restricts to an isomorphism from `B_R(w)` to the ball of radius `R` around `f(w)` in `X`, and `w -> f(w)`. As all vertices of `X` look alike, this ball is isomorphic to `B_R` with its centre. So `w` is `R`-deceived, that is, `w` is in `V_R`.

Hence the whole ball of radius `r` around `v` in `H` lies in `V_R`. Shortest paths from `v` of length at most `r` lie in this ball, and distances in `H'` are not smaller than in `H`. So the ball of radius `r` around `v` is the same in `H'` and in `H`. Since `v` is `r`-deceived in `H`, it is `r`-deceived in `H'`. This proves the claim.

By the definition of `a_r`, at most `a_r |V_R|` vertices of `H'` are `r`-deceived in `H'`. So `|V_(R+r)| <= a_r |V_R| <= a_r a_R n`. Take the supremum over `H`.

**The lower bound.** `B_R` is itself a finite network, and its centre is `R`-deceived. So `a_R >= 1/|B_R|`.

**The rate.** The numbers `L_R = -log a_R` are finite, not negative, and `L_(R+r) >= L_R + L_r`. By Fekete's lemma `L_R / R` converges to its supremum over `R >= 1`. Since `L_R <= log |B_R|`, the limit is at most `v(X)`, which is finite and exists for the same reason: `|B_(R+r)| <= |B_R| |B_r|`. The supremum is 0 exactly if all `a_R` are 1, that is, if for all `R` and `eps > 0` there is a finite network in which at least the share `1 - eps` of the vertices is `R`-deceived. This is the definition of a limit of finite networks. If `a_r < 1` for some `r`, put `q = a_r`; then `r >= 1`, because `a_0 = 1`, and `a_(mr) <= q^m`. ∎

## Theorem 2

*Part 1.* At an `R`-deceived vertex `v` the rule sees the same ball as in `X`, with independent uniform numbers on it. So it says "infinite" with probability `1 - alpha`. In a finite network with the share `s` of `R`-deceived vertices the probability of the answer "infinite" at a random vertex is at least `s (1 - alpha)`. Take the supremum. By Theorem 1, `-(1/R) log a_R <= delta(X)` for `R >= 1`, so `a_R >= e^(-delta(X) R)`; for `R = 0` both sides are 1.

*Part 2.* Then `a_R = 1`, and part 1 says `beta >= 1 - alpha`.

*Part 3.* The errors of the rule are clear. Let `delta = delta(X) > 0`. By Theorem 1, `a_R = e^(-(delta + o(1)) R)`, so there is an `R = (1 + o(1)) log(1/eps)/delta` with `a_R <= eps`. Conversely, let a rule of radius `R` have `alpha, beta <= eps < 1/2`. By part 1, `eps >= (1 - eps) e^(-delta R)`, so `R >= (log(1/eps) - log 2)/delta`. ∎

## Labels

Nothing changes in these proofs if isomorphisms respect directions and labels of edges. (The number of labelled edges at a vertex of a finite network plays no role.) The Cayley diagram of `Gamma` has the vertex set `Gamma` and for `g` in `Gamma`, `s` in `S` an edge with the label `s` from `g` to `gs`; left multiplications are symmetries that carry every vertex to every other one. That it is a limit of finite `S`-labelled networks exactly if `Gamma` is sofic is the definition of B. Weiss; see D. Aldous and R. Lyons, https://arxiv.org/abs/math/0603062, Section 10.

## Theorem 3

We may assume `R >= 1`. Let `F` be the free group on a set in bijection with `S`, and `N` the kernel of `F -> Gamma`. Free groups are residually finite. So there is a normal subgroup `M` of finite index in `F` that contains no nontrivial word of length at most `2R + 1`. Let `Gamma' = F/(N ∩ M)`, with the image `S'` of the free generators.

*It looks like a free group.* No nontrivial word of length at most `2R + 1` is trivial in `Gamma'`. So `F -> Gamma'` is injective on the ball of radius `R`, and there are no edges between the images of this ball except those that come from `F`: such an edge would give a relation of length at most `2R + 1`. In the same way the generators remain different. Hence `a_R(Gamma',S')` is `a_R` of the free group with its free generators. The free group is sofic, so this number is 1.

*It is not sofic.* The subgroup `M/(N ∩ M)` of `Gamma'` is isomorphic to `MN/N`, a subgroup of finite index in `Gamma`. If `Gamma'` were sofic, then so would be this subgroup, and then `Gamma`, because a group with a sofic subgroup of finite index is sofic. (G. Elek and E. Szabo, *On sofic groups*, J. Group Theory 9 (2006), Theorem 1: a group with a sofic normal subgroup and an amenable quotient is sofic. Here `MN/N` is normal in `Gamma`, because `M` and `N` are normal in `F`.)

*No common rule.* Suppose one rule of radius `R` had `alpha <= eps` for all these worlds and `beta <= eps`, with `eps < 1/2`. Take `Gamma'` for this `R`. By Theorem 2, part 1, `beta >= (1 - eps) a_R(Gamma',S') = 1 - eps > eps`. ∎

## Theorem 4

Write `a_R` for the unlabelled network `X` and `b_R` for the labelled one, so `b_R = a_R(Gamma,S)`.

*`b_R <= a_R`.* Forget the labels, directions, loops and double edges of a finite labelled network. A deceived vertex stays deceived, because an isomorphism of labelled balls is one of the underlying balls.

*There is `rho` with `a_(R+rho) <= b_R` for all `R`.* For large `rho` every automorphism of `B_rho(1)` that fixes the centre 1 also fixes all neighbours of 1. If not, then for every `rho` there is one that moves a neighbour of 1; these restrict to smaller balls, all balls are finite, and by compactness there is an automorphism of `X` that fixes 1 and moves a neighbour of 1, against the assumption. Fix such a `rho >= 1`.

Let `H` be a finite unlabelled network. For each `rho`-deceived vertex `w` choose an isomorphism `h_w` from its ball of radius `rho` to `B_rho(1)`, `w -> 1`. By the choice of `rho` its values at the neighbours of `w` do not depend on the choice. For each neighbour `w'` of `w` with `h_w(w') = s` in `S` draw an edge with the label `s` from `w` to `w'`. This is a finite labelled network `H^+` on the same vertices.

Let `v` be `(R+rho)`-deceived in `H`, by the isomorphism `f` from its ball to the ball around `f(v) = 1` in `X`. Let `d(v,w) <= R`. Then `f` maps the ball of radius `rho` around `w` isomorphically to that around `f(w)`, and `u -> f(w)^-1 f(u)` is an isomorphism to `B_rho(1)`. So `w` is `rho`-deceived, and `h_w(w') = f(w)^-1 f(w')` for the neighbours `w'` of `w`. So `H^+` has an edge with the label `s` from `w` to `w'` exactly if `f(w') = f(w) s`, that is, exactly if the Cayley diagram has one from `f(w)` to `f(w')`. In a labelled network distances are measured without regard to directions. Every edge `{g, gs}` of `X` carries at least one label in one direction, so within distance `R` of `v` the graphs `H` and `H^+` have the same pairs of neighbours, and `H^+` has no edges between vertices that are not neighbours in `H`. So `f` is an isomorphism of labelled balls of radius `R`, and `v` is `R`-deceived in `H^+`. Hence `a_(R+rho) <= b_R`.

Both inequalities together give `delta(X) = delta(Gamma,S)`. ∎

## Theorem 5 (proof by the referee `ref-uses-2`)

*Part 1.* Write `a_R`, `a'_R` for the numbers of `X` and `Y`, and `delta`, `delta'` for the rates. Take finite networks `H`, `H'` with `n`, `n'` vertices in which at least the shares `a_R/2`, `a'_R/2` are `R`-deceived. Let `V_i`, `V'_i` be the sets of their `i`-deceived vertices. In `H x H'` keep only the graph induced on

    K = the union of V_i x V'_(R-i) for 0 <= i <= R.

Let `(v,w)` be in `V_R x V'_R`, and let `i = d(v,x)` and `j = d(w,y)` with `i + j <= R`. By the claim in the proof of Theorem 1, `x` is in `V_(R-i)` and `y` is in `V'_(R-j)`. As `R - j >= i`, `y` is in `V'_i`. So `(x,y)` is in `K`. Hence `K` contains the whole ball of radius `R` around `(v,w)` in `H x H'`, which is isomorphic to the ball in `X x Y`, and `(v,w)` is `R`-deceived in `K`. The set `K` has at most `n n' sum_i a_i a'_(R-i)` elements. Therefore

    a_R(X x Y) >= a_R a'_R / (4 sum_i a_i a'_(R-i)).

Here `a_R a'_R >= e^(-(delta + delta') R)`. Since `a_i = e^(-(delta + o(1)) i)` and `a'_i = e^(-(delta' + o(1)) i)`, the sum is at most `e^(-(min(delta, delta') - o(1)) R)`. So `delta(X x Y) <= delta + delta' - min(delta, delta') = max(delta, delta')`.

*Part 2.* The proof of part 1 holds with labels. For the other inequality keep only the edges with labels from `S` in a finite network. If `v` is `R`-deceived for `(Gamma x Delta, S ⊔ T)`, then the vertices that can be reached from `v` by at most `R` edges with labels from `S` correspond to the ball in `Gamma x {1}`. So `v` is `R`-deceived for `(Gamma,S)`, and `a_R(Gamma x Delta, S ⊔ T) <= a_R(Gamma,S)`. The same holds for `(Delta,T)`.

*Part 3.* The distance of `(g,h)` from 1 is now the maximum of the two lengths, so the balls are the products of the balls of radius `R`. We show

    a_R(Gamma,S) a_R(Delta,T) <= a_R(Gamma x Delta, U)   and   a_(R+1)(Gamma x Delta, U) <= a_R(Gamma,S) a_R(Delta,T).

For the first, take the product of a network for `(Gamma,S)` and one for `(Delta,T)`, with an edge labelled `(s,t)` where the first coordinate moves along an edge `s`, or stays if `s = 1`, and the second along `t`, or stays if `t = 1`. A pair of `R`-deceived vertices is `R`-deceived. For the second, let `H` be a finite network with labels from `U`, and `N` the set of its vertices that are `R`-deceived for `(Delta,T)` when only the edges with labels `(1,t)` are kept. So `|N| <= a_R(Delta,T) |H|`. Let `v` be `(R+1)`-deceived in `H`, and let `w` be reached from `v` by at most `R` edges with labels `(s,1)`. It corresponds to a pair `(g,1)`, where `g` has length at most `R`. Walk at most `R` steps from `w` along edges `(1,t)`. Before each step one is at distance at most `R` from `v`, so the step ends inside the ball of radius `R+1` and corresponds to a step in the Cayley diagram. So these walks see exactly the ball of `(Delta,T)` in `{g} x Delta`, and `w` is in `N`. So `v` is `R`-deceived for `(Gamma,S)` in the network on `N` with the edges `(s,1)`. There are at most `a_R(Gamma,S) |N|` such `v`. ∎

*Growth.* The ball of `X x Y` of radius `R` has at least as many elements as each of the two balls of radius `R`, and at most `sum_i |B_i| |B'_(R-i)|`, where `B_i` and `B'_i` are balls. This sum is at most `R + 1` times its largest term, which is `e^((max(v,v') + o(1)) R)`. This gives the maximum. In part 3 the balls are products, which gives the sum.

## Theorem 6 (proof by the referee `ref-uses-2`)

Every vertex has 8 neighbours: its parent, 2 children, its grandparent and 4 grandchildren. The graph is homogeneous.

*The ball of radius 2 around `v` shows which vertex is the grandparent of `v`.* A vertex and its parent have 3 common neighbours (the grandparent and the two children); a vertex and its grandparent have 1 (the parent). So at `v` and at the neighbours of `v` one can tell the edges of the tree from the others, inside the ball of radius 2. Among the three neighbours of `v` in the tree the parent is the only one that has a further neighbour in the tree that is not joined to `v`, namely the sibling of `v`. The grandparent is the one tree neighbour of the parent that is joined to `v`.

*Upper bound.* Let `R >= 2`, and let `v` be `(R+1)`-deceived in a finite network. The four neighbours that correspond to its grandchildren are `R`-deceived, by the claim in the proof of Theorem 1. Each of them sees in its ball of radius 2 that `v` is its grandparent. So different `v` have different grandchildren, and `4 |V_(R+1)| <= |V_R|`. Hence `a_R <= 4^(2-R)` and `delta(X) >= log 4`.

*Growth.* One step moves at most 2 in the tree. So each vertex of `B_R` is reached from the centre by going `a` levels up and then `b` levels down, `a + b <= 2R`. For given `a` and `b` there are at most `2^b` such vertices, so `|B_R| <= sum_a 2^(2R-a+1) <= 4 * 4^R`. So `delta(X) <= v(X) <= log 4`. ∎

## The same rate with permutations

In `finite-worlds-fool-nearly-all-or-exponentially-few` a *world* is a finite set with one permutation for each `s` in `S`, and a point `x` is *`r`-right* if for all words `u`, `w` of length at most `r` in the letters and their inverses `u x = w x` exactly if `u = w` in the group. Let `a(r)` be the supremum of the shares of `r`-right points. (There the group acts from the left. This reverses the direction of all arrows and changes nothing.) We show, for `a_R = a_R(Gamma,S)`,

    a(R+1) <= a_R        and        a_(R+1) <= a(R).

So both have the same exponential rate.

*First inequality.* A world is a labelled network, with an edge `s` from `x` to `s x`. Let `x` be `(R+1)`-right. Send `u x`, for a word `u` of length at most `R`, to the element `u`. This is a bijection from the ball of radius `R` around `x` to that of the Cayley diagram. If `s u x = w x` for words `u`, `w` of length at most `R`, then `s u = w` in the group, and conversely. So the bijection respects all labelled edges, and `x` is `R`-deceived.

*Second inequality.* Let `H` be a finite labelled network. Keep an edge with the label `s` from `x` to `y` only if it is the only edge `s` that starts at `x` and the only edge `s` that ends at `y`. For each `s` the edges that are left form a bijection between two subsets of the vertices, and we extend it to a permutation. Now let `v` be `(R+1)`-deceived in `H`. All edges at a vertex with distance at most `R` from `v` lie in the ball of radius `R+1`. So at such a vertex exactly one edge `s` starts and exactly one ends, for each `s`. So every edge between two such vertices was kept. Before each step of a walk of at most `R` steps from `v` the distance from `v` is at most `R-1`. So the edge that the step needs, forwards or backwards, joins two such vertices and was kept, and the permutation follows it. Hence the walk is the same as in the Cayley diagram. So `v` is `R`-right.

## Examples

- For the Cayley graph with the eigenvalue `1/p`, Theorem 3 on the page `cayley-graphs-can-have-the-eigenvalue-one-half` says that in every finite simple graph at least the share `theta/2` of the vertices is not `R`-deceived, for the `R` given there.
- If `Gamma` is finitely generated and not sofic, its Cayley diagram is not a limit, so `delta(Gamma,S) > 0`. By Corollary 3 of `rigid-graphs-are-limits-iff-their-group-is-sofic` it has an unlabelled Cayley graph that is not a limit.
- A homogeneous graph that has finite pieces with relatively small boundary is a limit of such pieces; a regular tree is a limit of finite regular graphs of large girth; and a finite labelled network that is good for a sofic group stays good when the labels are erased. ∎
