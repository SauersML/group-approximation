---
rg: 2
id: thompson-monoid-right-algebra-o-infinity-proof
kind: route
title: "Remove carets from an infinite forest at the rings of independent clocks: the head start of one caret is a random walk that dies out, so the partial action of F on forests is amenable"
target: thompson-monoid-right-regular-algebra-is-o-infinity
requires: []
---

## 1. Forests

A *tree* is a finite ordered rooted binary tree with at least two leaves, whose leaves are consecutive numbers `l, l+1, ..., r` in `{0, 1, 2, ...}`. If the left subtree has the leaves `l, ..., m` and the right one `m+1, ..., r`, then `m` is the *gap* of the tree. The *subtrees* of a tree
are the trees that hang from its inner vertices, the tree itself included. A *forest* is a finite or infinite set `omega` of trees that contains with each tree all its subtrees, and in which any two trees either have disjoint sets of leaves or are nested, one being a subtree of the other. So the elements of a forest are its
inner vertices ("carets"). Different trees of a forest have different gaps.

Let `Omega` be the set of all forests, with the topology of pointwise convergence as subsets of the countable set of all trees. It is compact, metrizable and totally disconnected. The empty forest is written `0`.

Thompson's monoid `P` is the set of finite forests. The product `rq` puts the forest `r` on top of `q`: the leaf `k` of `r` is glued to the `k`-th root of `q`, where numbers not covered by `q` count as roots. The generator `x_i` is the forest with one tree, whose leaves are `i` and `i+1`. (Check: for `k < n`, both `x_n x_k` and `x_k x_{n+1}` are the forest with
the two trees on `{k, k+1}` and `{n+1, n+2}`.) In the same way `omega q` is defined for `omega` in `Omega`; this gives an injective continuous map `T_q : Omega -> Omega` with image `Omega(q) = { omega : q is contained in omega }`, which is open and compact.

For `p, q` in `P`: `p` lies in `Pq` exactly when `q`, as a set, is contained in `p`. So `Pp` and `Pq` are disjoint, or their intersection is `P(p u q)`, where `p u q` is the union; the second case occurs exactly when the union is a forest. (1)

This model of `P` by forests is standard (see for instance J. Belk's thesis, *Thompson's group F*, 2004). `P` is cancellative with trivial units. Any two elements `p, q` of `P` have a common right multiple `pa = qb`: add carets below until both become the same forest. So `F = P P^-1` is the group of right fractions of `P`.

**Lemma 1.** Let `g` be in `F` and suppose that `sg` lies in `P` for some `s` in `P`. Then `g = q^-1 p` with `p, q` in `P` such that `{ s in P : sg in P } = Pq`.

*Proof.* Write `g = q^-1 p` with `p, q` in `P` that have no common left factor except 1; this is possible, since cancelling a common left factor makes `p` and `q` shorter. Let `s` and `t = sg` be in `P`. Then `h = s q^-1 = t p^-1` in `F`. Write `h = u v^-1` with `u, v` in `P` without common right factor except 1. We claim: if `y` and `z = hy` are in `P`, then `y`
lies in `vP`. Choose `a, b` in `P` with `va = yb`. Then `ua = hva = hyb = zb`. By (1) `Pa` and `Pb` have an intersection `Pc` with `c = a'a = b'b`. As `va` and `ua` lie in it, `v` and `u` lie in `Pa'`. So `a' = 1`, `a = b'b`, and `yb = v b' b` gives `y = v b'`. This proves the claim. Applied to `y = q` and `y = p` it shows that `v` is a common left factor of `q`
and `p`. So `v = 1`, `h = u` is in `P`, and `s = uq`. Conversely `uq g = up` is in `P`. QED

## 2. The algebra as a groupoid algebra

`C*_rho(P)` is `C*_lambda` of the opposite monoid of `P`. Its constructible ideals are, in terms of `P`, left ideals; by (1) they are the empty set and the principal left ideals `Pq`. If a principal ideal is a finite union of principal ideals, it is one of them; so the independence condition holds. Therefore the spectrum of the diagonal subalgebra is the space of all
characters of the semilattice `{Pq} u {empty set}` that vanish at the empty set (Li, arXiv:1707.05940, Corollaries 6.28 and 6.29). Such a character is given by the set of all `q` with value 1 at `Pq`; this is a nonempty family of finite forests, closed under subforests and unions; and it is determined by its union, an arbitrary element of `Omega`. So the spectrum is `Omega`.

By Lemma 1 the partial action of `F` on `Omega` is as follows: `g = q^-1 p`, as in the Lemma, maps `omega` in `Omega(q)` to `omega g = T_p T_q^-1 (omega)`; if `Pg` does not meet `P`, the domain of `g` is empty. Let `G` be the groupoid of all pairs `(omega, g)` with `omega` in the domain of `g`, with range `omega`, source `omega g`, and product `(omega, g)(omega g, h) = (omega, gh)`. It
is etale, Hausdorff and second countable. By Li, Theorem 6.41, `C*_rho(P)` is isomorphic to the reduced C*-algebra of `G`.

## 3. The groupoid is amenable

*The removal process.* Let `omega` be a forest, `W >= 0` an integer and `t_0 > 0` a time. Take independent Poisson processes of rate 1 on `[0, t_0]`, one "clock" for each of the numbers `0, 1, ..., W`. Start with the empty set `A`. When clock `j` rings, look at the tree `v` of `omega` with gap `j`, if there is one. If `v` is not in `A` and all proper
subtrees of `v` are in `A`, add `v` to `A`. Let `A_t(omega, W)` be the set at time `t`. It is a finite forest contained in `omega`. All its trees have their leaves in `{0, ..., W+1}`, so its law depends only on the finitely many trees of `omega` with leaves in this set.

For an integer `L >= 1` let `mu^omega`, a probability measure on the set of finite forests contained in `omega`, be the law of `A_{t_0}(omega, W)` with `W` uniformly distributed in `{1, ..., L}` and independent of the clocks. For each finite forest `p` the number `mu^omega(p)` is a locally constant function of `omega`.

**Lemma 2.** Let `omega' in Omega` and `omega = omega' x_i`. Then the total variation distance between `mu^omega` and the image of `mu^{omega'}` under `p' -> p' x_i` is at most `(i+1)/L + pi(t_0)`. Here `pi(t_0)` is the probability that a symmetric random walk on the integers in continuous time, with rate 1 for a step up and rate 1 for a step down, started at 1, does not
visit 0 before time `t_0`. It tends to 0 as `t_0` grows.

*Proof.* The trees of `omega` are `c_0 = x_i` and the trees `v^`, for `v` in `omega'`, where `v^` arises from `v` by replacing the leaf `i` by the caret with leaves `i, i+1` and renumbering the leaves `k > i` as `k+1`. If `v` has gap `m`, then `v^` has gap `m` if `m < i` and `m+1` if `m >= i`. The tree `c_0` has gap `i`.

Let `W >= max(i, 1)`. Run the process for `omega` with `W` and the process for `omega'` with `W-1`, and use the same clocks: clock `j` of `omega` for `j != i` is the clock of the corresponding gap of `omega'`. This is a bijection between `{0, ..., W}` without `i` and `{0, ..., W-1}`. Let `A_t = A_t(omega, W)` and let `B_t = { c_0 } u { v^ : v in A_t(omega', W-1) }`, that is, `B_t = A_t(omega', W-1) x_i`. In other words `B_t`
is the process for `omega` in which `c_0` has a head start: it is there from time 0.

Let `c_0, c_1, c_2, ...` be the trees of `omega` that contain `c_0`, ordered by inclusion. (There may be finitely or infinitely many.) A tree of `omega` that is not in this list has no subtree in this list. So it enters `A` and `B` at the same time. Also `A_t` is contained in `B_t`, by induction over the rings. Both are closed under subtrees, so the difference is a run `B_t \ A_t = { c_a, c_{a+1}, ..., c_b }`, with `a = a(t)`, `b = b(t)`, or empty. Let `D_t`
be its number of elements; `D_0 = 1`. As long as `D_t > 0`:

- `D_t` drops by 1 whenever the clock of `c_a` rings. Indeed the gap of `c_a` is at most `W`, since `c_a` is in `B_t`. The proper subtrees of `c_a` are `c_0, ..., c_{a-1}`, their subtrees, and trees that are not in the list and lie in `B_t`, hence in `A_t`. So all are in `A_t`, and `c_a` is added to `A`.
- `D_t` grows by 1 only when the clock of `c_{b+1}` rings, which is a different clock (and only if the gap of `c_{b+1}` is at most `W`).
- No other ring changes `D_t`.

If `D_t = 0`, then `A = B` from then on. So `D_t` goes down at rate exactly 1 and up at rate at most 1 until it reaches 0. Adding independent extra steps up gives the random walk of the Lemma, which stays above `D_t`. So `A_{t_0} = B_{t_0}` except with probability at most `pi(t_0)`.

Finally the law of `W - 1` differs from that of `W` by at most `1/L` in total variation, and `W < max(i,1)` has probability at most `i/L`. The random walk is recurrent, so `pi(t_0)` tends to 0. QED

*Conclusion.* For `omega` in `Omega` let `m^omega` be the probability measure on the fibre `{ (omega, g) }` of `G` that gives `(omega, p^-1)` the mass `mu^omega(p)`. For `gamma = (omega, x_i^-1)` with `omega = omega' x_i`, the source is `omega'`, and `gamma (omega', p'^-1) = (omega, (p' x_i)^-1)`. So Lemma 2 says that `gamma m^{s(gamma)}` and `m^{r(gamma)}` are close, uniformly in `omega`, if `L` and `t_0` are large. The same
holds for inverses, and for products of a bounded number of such elements. A compact subset of `G` contains pairs `(omega, g)` for finitely many `g = q^-1 p` only, and `(omega, q^-1 p) = (omega, q^-1)(omega q^-1, p)`, where `q` and `p` are products of generators. So the convergence is uniform on compact subsets of `G`, and `omega -> m^omega` is continuous. Hence `G` is (topologically) amenable, and `C*_rho(P)` is nuclear; it
satisfies the universal coefficient theorem (Tu).

## 4. The algebra is simple and purely infinite

**Lemma 3.** For every nonempty open subset `U` of `Omega` there is `r != 1` in `P` with `T_r(Omega)` contained in `U`.

*Proof.* We may assume that `U` is the set of all forests that contain given trees `u_1, ..., u_a` and do not contain given trees `v_1, ..., v_b`. Take a forest in `U` and let `q` be the set of all subtrees of the `u_j`. It is a finite forest that contains no `v_j`. Let `M` be larger than all leaves of the `u_j` and `v_j`. Let `c` be the right comb on the leaves `0, ..., M+2`, that is, `[0,[1,[2,...[M+1, M+2]...]]]`, and `r = cq`. Let `omega` contain `r`; we
show that `v = v_j` is not in `omega`. Otherwise, as `v` is not in `q`, there is a subtree `w` of `v` that is not in `q` while all its proper subtrees are in `q`. Then `omega` contains both `q` and `w`, so the two children of `w` are roots of `q`, the `k`-th and the `(k+1)`-st, with `k <= M`: a child that is a tree of `q` or a single leaf and is contained in a larger tree `w'` of `q` would force `w'` and `w` to be nested, and `w` is not in `q`, so `w'` would be a proper
subtree of `w` larger than its child, which is impossible. But `r` contains the tree with left child the `(k+1)`-st root of `q` and right child the comb on the roots `k+2, ..., M+2`. It has leaves in common with `w` and is not nested with it, as `w` contains the `k`-th root and not the `(k+2)`-nd. This contradicts that `omega` is a forest. QED

- *Minimality.* For every `omega`, the orbit of `omega` contains `T_r(omega)`, for all `r`. By Lemma 3 it is dense.
- *Trivial isotropy on a dense set.* If `0 g = 0` with `g = q^-1 p` as in Lemma 1, then `0` lies in `Omega(q)`, so `q = 1`, and `0 = T_p(0) = p`, so `p = 1`. So the isotropy group of `0` is trivial, and that of every point of its orbit. The orbit contains all finite forests, which are dense.
- *Local contraction.* Let `U` be open and nonempty, `r` as in Lemma 3, and `V = T_r(Omega)`, an open compact subset of `U`. Then `T_r(V) = T_{rr}(Omega)` is contained in `V`, and not equal to it, since it does not contain `T_r(0)`.

So the reduced C*-algebra of `G` is simple, by the first two points (Renault, *A groupoid approach to C*-algebras*, 1980, Chapter II, Proposition 4.6), and purely infinite, by all three (Anantharaman-Delaroche, *Purely infinite C*-algebras arising from dynamical systems*, Bull. SMF 125 (1997), Proposition 2.4). Together with Section 3, `C*_rho(P)` is a unital Kirchberg algebra that satisfies the universal coefficient theorem.

## 5. K-theory

`F` has the Haagerup property (Farley), so it satisfies the Baum--Connes conjecture with coefficients (Higson and Kasparov). The opposite monoid of `P` satisfies independence (Section 2), it has trivial units, all its nonempty constructible ideals are principal, and its embedding is Toeplitz: by Lemma 1, the partial bijection `s -> sg` of `P` is `uq -> up`, a product of a generator and an inverse of a generator of the left inverse hull.
So by a theorem of Cuntz, Echterhoff and Li (Theorem 10.1 in Li, arXiv:1707.05940, and the lines after it, where Thompson's monoid is mentioned) the unital inclusion of the complex numbers into `C*_rho(P)` induces an isomorphism in K-theory. So `K_0` is infinite cyclic, generated by the class of the unit, and `K_1 = 0`. These are the invariants of `O_infinity`. By the
classification theorem of Kirchberg and Phillips, `C*_rho(P)` is isomorphic to `O_infinity`. QED

**Remark (a second proof of amenability, by the referee).** Split `Omega` into two invariant Borel sets. If all components of `omega` are finite, removing the first `n` components completely (single leaves count as components) gives measures that are invariant in the limit. Otherwise there is exactly one infinite component. It contains all large numbers as leaves; let `N` be its first leaf. Its trees that contain `N` form an
increasing sequence. Remove the finitely many carets to the left of `N` and the `k`-th of these trees with all its subtrees, averaged over `k = 1, ..., n`. So `G` is Borel amenable, and by Renault (*Topological amenability is a Borel property*, Math. Scand. 117 (2015)) it is topologically amenable. The random walk proof is explicit and uniform.

**Remark.** The process also explains why the left algebra behaves differently. There one removes carets from the top of a forest instead of the leaves, a removed caret can free two new ones, and the head start of one caret is no longer a random walk on a line. In fact the forest space for the left algebra has a point fixed by all of `F`, so amenability there would make `F` amenable.
