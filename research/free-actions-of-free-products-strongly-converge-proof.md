---
rg: 2
id: free-actions-of-free-products-strongly-converge-proof
kind: route
title: "Repair the random action of Barbieri and Jezernik at its few points with nontrivial stabilizer, and localize near and far from these points"
target: free-actions-of-free-products-strongly-converge
requires: []
---

**Quoted.** (BJ) M. Barbieri and U. Jezernik, arXiv:2602.11905, Theorem 1.1: for a uniformly random homomorphism from `L` to the permutations of `N` points, for each `z` in `C[L]`, the norm of `z` on the functions with sum 0 tends to `|z|_L`, the norm on `l^2(L)`, in probability. (Am) If `A` is an amenable subgroup of `L`, then the norm of `z` on `l^2(L/A)` is at most `|z|_L`.

**Notation.** `d_i = |G_i|`. `|g|` is the length of `g` in `L` as a reduced product of elements of the factors. `C` is a constant that does not depend on `N`; it may change. "Almost surely" means: with probability tending to 1. All homomorphisms `L -> Sym(N)` are families of actions of the `G_i`; for a random homomorphism `f` these actions `f_i` are independent and uniform among all actions.

## Step 1. Few points have a nontrivial stabilizer

*Let `D_i` be the set of points whose stabilizer in `G_i` under `f_i` is not trivial. Almost surely `|D_i| <= C N^(1/2)`.*

*Proof.* Write `G = G_i`, `d = d_i`. Let `K` be a nontrivial subgroup of `G`, up to conjugation, and `k0 = |K|`. Let `p_k` be the probability that exactly `k` orbits look like `G/K`. Let `k >= k0`. Take an action with `k` such orbits, choose `k0` of them (together they have `d` points), and replace the action there by a free one. The chosen points can be recognized afterwards, since at each of them the action has changed. So the action has at least `binom(k, k0)` results. A result has `k - k0` orbits like `G/K`, and it comes from at most `c N/d` actions: choose a free orbit and one of the `c` actions of `G` on its `d` points. All actions are equally probable, so

    p_k binom(k, k0)  <=  p_(k - k0) c N/d.

Hence `p_k <= p_(k - k0)/2` for all `k >= T = C N^(1/k0)`. So the probability of `k >= 2T` tends to 0. Such orbits have `k d/k0` points, and `k0 >= 2`. Sum over the finitely many `K`. QED

## Step 2. The repair

From now on `N` is divisible by all `d_i`. All `f_i`-orbits outside `D_i` have `d_i` points, so `|D_i|` is divisible by `d_i`. Put a uniformly random free action of `G_i` on `D_i`, independently, and keep `f_i` elsewhere. This gives a free action `h_i`. Let `h` be the action of `L` made of the `h_i`, and `D` the union of the `D_i`. For a point `u` not in `D` and `s` in a factor, `f(s)u = h(s)u`.

- *`h_i` is uniform among all free actions.* The construction is invariant under renaming the points, and all free actions of `G_i` on `N` points are the same up to renaming. The `h_i` are independent.
- *Given `h` and the sizes `|D_i|`, the `D_i` are independent, and `D_i` is a uniformly random union of `|D_i|/d_i` orbits of `h_i`.* The joint law of `h_i` and `D_i` is invariant under renaming, and the renamings that keep `h_i` permute its orbits in all possible ways.

So `h` is the random action of the theorem.

## Step 3. Small pieces of `h`

A *piece* is a finite nonempty set `P` of orbits of `h`, each with the index `i` of its group, such that the following graph is connected: its vertices are the orbits in `P` and the points in them, and each point is joined to the orbits in `P` that contain it. Let `b(P)` be the number of independent cycles of this graph. If `P` has `v` points and `e_i` orbits of `G_i`, then

    1 - b(P)  =  (v + sum e_i) - sum e_i d_i  =  v - sum e_i (d_i - 1).

*Counting.* Fix `q`. *The expected number of pieces with at most `q` orbits and `b(P) = b` is at most `C N^(1-b)`.* Indeed there are finitely many shapes (a shape is a piece with the actions on its orbits, up to renaming the points). A shape can be put on the `N` points in at most `N^v` ways. The number of free actions of a group of order `d` on `n` points is `n!/((n/d)! d^(n/d))`, so the probability that `h_i` agrees with given free transitive actions on `e` given disjoint sets of `d_i` points is at most `C N^(-e(d_i - 1))`. Multiply over `i`.

So almost surely, for a fixed `q`:

- **(a)** each piece with at most `q` orbits has `b(P) <= 1`;
- **(b)** no piece with at most `q` orbits contains three orbits that lie in `D` (more exactly: orbits of `h_i` that lie in `D_i`). For by Steps 1 and 2, given `h` and the sizes `|D_i|`, if these are at most `C N^(1/2)`, three given orbits lie in `D` with probability at most `C (N^(-1/2))^3`, and there are at most `C N` pieces on average.

## Step 4. What a small ball looks like

The *distance* of two points `u`, `u'` is the least `|g|` with `h(g)u = u'`.

*Fix `r` and `l < r`. Let (a) hold for a `q` that is large enough for `r`. Let `w` be in `C[L]` with `|g| <= l` for all `g` in its support, and let `V` be a function on the points that is 0 at distance more than `r - l` from a point `y`. Then `|<h(w)V, V>| <= |w|_L |V|^2`.*

*Proof.* Let `A` be the subgroup of `L` generated by all `g` with `h(g)y = y` and `|g| <= 2r`. Let `P` be the piece of all orbits that contain a point at distance at most `2r` from `y`. A step from a point `u` to a point `u'` through a common orbit of `G_i` belongs to exactly one element of `G_i`, since the action is free. So each closed path from `y` in the graph of `P` gives an element of `L` that fixes `y`. This is a homomorphism (up to the order of the factors) from the fundamental group of the graph. All generators of `A` are in its image. By (a) the fundamental group is trivial or infinite cyclic, so `A` is cyclic.

If `|g|, |g'| <= r` and `h(g)y = h(g')y`, then `g^(-1)g'` fixes `y` and has length at most `2r`, so `gA = g'A`. Conversely, `gA = g'A` gives `h(g)y = h(g')y`, since `A` fixes `y`. So the ball of radius `r` around `y` is the same as the ball of radius `r` around the point `A` in `L/A`, and steps of length at most `l` from the smaller ball of radius `r - l` agree. Carry `V` over to a function `V'` on `L/A`. Then `<h(w)V, V> = <w V', V'>`, and `|V'| = |V|`. By (Am) the claim follows. QED

## Step 5. Upper bound

Let `z` be in `C[L]`, `w = z*z`, `|g| <= l` on the support of `w`, and `|w|_1` the sum of the absolute values of its coefficients. Let `eps > 0` and `R > 0`. We show that almost surely

    <h(w)V, V>  <=  |w|_L + eps + C_w/R^2        for all V with sum 0 and |V| = 1,

where `C_w` depends only on `w`. As `<h(w)V, V> = |h(z)V|^2`, and as `R` and `eps` are arbitrary, this gives the upper bound for the norm of `z`. If `D` is empty, then `h = f` and there is nothing to do.

*Cut.* Let `t(u)` be `pi/2` times `max(0, min(1, (dist(u, D) - l)/R))`. Let `V_1 = cos(t) V` and `V_2 = sin(t) V`. Then `|V_1|^2 + |V_2|^2 = 1`. For each `g` in the support of `w` the numbers `t(u)` and `t(g^(-1)u)` differ by at most `pi l/(2R)`, and `cos s cos t + sin s sin t = cos(s - t) >= 1 - (s - t)^2/2`. So

    |<h(w)V, V> - <h(w)V_1, V_1> - <h(w)V_2, V_2>|  <=  |w|_1 (pi l/(2R))^2 / 2.

*Near `D`.* `V_1` is 0 at distance `R + l` or more from `D`. Divide the points where `V_1` is not 0 into classes: two points are in the same class if one can go from one to the other through such points by steps of length at most `l`. For each point `u` of a class choose a point of `D` nearer than `R + l`, and an orbit of `h_i` in `D_i` that contains it. For two neighbours in a chain these orbits are at distance at most `2R + 3l`. If one class had three different such orbits, then follow a chain until the third one appears: there would be a piece with a bounded number of orbits that contains all three. This contradicts (b). So each class has at most two such orbits, and the class lies in the ball of radius `4R + 5l + 2` around each of its points. By Step 4 with `r = 4R + 6l + 2` the part of `V_1` on one class contributes at most `|w|_L` times the square of its norm. Different classes do not meet under `w`. So `<h(w)V_1, V_1> <= |w|_L |V_1|^2`.

*Far from `D`.* `V_2` is 0 at distance at most `l` from `D`. A path of at most `l` steps that starts at a point where `V_2` is not 0 takes each step from a point outside `D`. So `h` and `f` agree there, and `<h(w)V_2, V_2> = <f(w)V_2, V_2>`. Write `V_2 = c + V_0` with a constant `c` and `V_0` with sum 0. As `V` has sum 0, `<V_2, 1> = <V, sin(t) - 1>`, and `sin(t) - 1` is 0 at distance `R + l` or more from `D`. So the constant function `c` has

    |c|^2  =  |<V_2, 1>|^2/N  <=  #{u : dist(u, D) < R + l}/N  <=  C |D|/N  <=  C N^(-1/2).

Hence `<f(w)V_2, V_2> <= |w|_1 C N^(-1/2) + |f(w) on sum 0| · |V_0|^2`. By (BJ) this is almost surely at most `(|w|_L + eps/2)|V_2|^2 + eps/2`.

Add the three parts. QED

## Step 6. Lower bound

Let `g` in `L`, `g` not 1. If `g` is conjugate into a factor, it has no fixed points under `h`. Otherwise a conjugate of `g` is cyclically reduced of length at least 2, and each fixed point of it lies on a closed path without turning back, so in a piece of bounded size with `b(P) >= 1`. By the counting in Step 3 the expected number of fixed points of `g` is at most `C`. So for each `p` the normalized trace of `h(w)^p` on the functions with sum 0 tends in probability to the trace of `w^p` in `l^2(L)`. The norm of `h(z)` is at least the `2p`-th root of the first number, and for large `p` the `2p`-th root of the second one is near `|z|_L`. QED
