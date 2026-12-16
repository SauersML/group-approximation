---
rg: 2
id: local-rules-cannot-single-out-a-point-on-a-group-proof
kind: route
title: Let a colour stand for a pattern, settle it on a tree-like quotient, and pull it back
target: local-rules-cannot-single-out-a-point-on-a-group
requires: [decidable-domino-on-a-one-ended-nonamenable-group]
---
`G` is the group from the proof page of `decidable-domino-on-a-one-ended-nonamenable-group`. `S` is its finite set of generators, and all groups and homomorphisms are marked by `S`, as there. A rule list `D` consists of a finite set `A` of colours and finitely many forbidden patterns `(w_1,a_1), ..., (w_k,a_k)`, with words `w_j`. For a marked group `Q`, `X_D(Q)` is the set of all `x : Q -> A` such that for no `g in Q` and no forbidden pattern `x(g w_j) = a_j` for all `j`. For a colour `a` let `X_D^a(Q)` be the set of the `x in X_D(Q)` with `x(1) = a`. `G` acts by `(h x)(g) = x(h^(-1) g)`.

**What we use from that page.** In its Section 4 all pairs of a rule list and a colour, up to the names of the colours, are numbered as `(D_1,a_1), (D_2,a_2), ...`, and there are homomorphisms `G -> W_i` onto virtually free groups with infinite kernels, such that

- (S) if `X_D^a(G)` is not empty and `(D,a) = (D_i,a_i)`, then `X_D^a(W_i)` is not empty.

(In step `i` the question is decided for a group `U`. If `X_D^a(U)` is empty, then `U` maps to `G` and `X_D^a(G)` is empty, since colourings can be pulled back. If it is not empty, then `W_i = U`. The kernel is infinite: if it were finite, `G` would be virtually free, by fact (V3) there.)

**Lemma.** *Let `D` be a rule list with colours `A`, let `z in X_D(G)`, and `n >= 0`. There are a `z' in X_D(G)` and an infinite normal subgroup `K` of `G` with `G/K` virtually free such that `z'` is invariant under `K` and `z' = z` on the ball of radius `n` around 1.*

*Proof.* Let `P` be the set of reduced words of length at most `n` in the elements of `S` and their inverses, and let `A' = A^P`. So a colour in `A'` is a map `P -> A`. Let `D'` be the following rule list for colourings `y : Q -> A'`:

- (a) `y(g)(sv) = y(gs)(v)` for all `g`, all `s in S ∪ S^(-1)` and all `v in P` such that `sv` is reduced and in `P`;
- (b) for no `g` and no forbidden pattern `(w_1,a_1), ..., (w_k,a_k)` of `D` we have `y(g w_j)(1) = a_j` for all `j`.

These are finitely many local rules, and they do not depend on `Q`. (As forbidden patterns: for (a) all pairs of colours at the words `1` and `s` that do not fit together; for (b) all patterns `(w_1,b_1), ..., (w_k,b_k)` with `b_j(1) = a_j` for all `j`.) Let `y in X_(D')(Q)`, and `x(g) = y(g)(1)`. By (b), `x in X_D(Q)`. By (a) and induction on the length of `v`, `y(g)(v) = x(gv)` for all `g in Q`, `v in P`. Conversely each `x in X_D(Q)` gives a `y in X_(D')(Q)` by this formula.

Let `p in A'` be the colour with `p(v) = z(v)` for `v in P`, where `z(v)` is the value of `z` at the element of `G` given by `v`. The colouring that belongs to `z` is in `X_(D')^p(G)`. So this set is not empty. Let `(D',p) = (D_i,a_i)`. By (S) there is a `y_0 in X_(D')^p(W_i)`. Let `y` be the composition of `G -> W_i` and `y_0`. Then `y in X_(D')^p(G)`. Let `K = ker(G -> W_i)`. It is infinite, `G/K = W_i` is virtually free, and `y(k g) = y(g)` for `k in K`. So `z'(g) = y(g)(1)` is in `X_D(G)`, it is invariant under `K`, and `z'(v) = y(1)(v) = p(v) = z(v)` for `v in P`. QED

**Item 1.** Let `X = phi(X_D(G))`, where `phi` is given by a local rule. (By the theorem of Curtis, Hedlund and Lyndon these are all continuous maps that commute with `G`.) So there are a finite set `M` in `G` and a map `f` with `phi(z)(g) = f((z(gm))_(m in M))`. Then `phi` commutes with the action of `G`. Let `x = phi(z)`, and let `F` be finite. Choose `n` such that the ball of radius `n` contains `FM`. Take `z'` and `K` from the Lemma, and `y = phi(z')`. Then `y = x` on `F`, and `y` is invariant under `K`.

**Item 2.** If `x` is isolated in `X`, there is a finite `F` such that `x` is the only element of `X` that agrees with `x` on `F`. So `y = x` in item 1.

**Item 3.** Let `H` be a subgroup of `G`, let `chi` be its indicator function, and `X` the closure of its orbit. The points `h chi` of the orbit are the indicator functions of the cosets `hH`. If such a coset contains 1, it is `H`. So `chi` is the only point of the orbit with value 1 at 1. This is an open and closed condition, so `chi` is also the only point of `X` with this property. Hence `chi` is isolated. Its stabilizer is `H`. If `X` is sofic, item 2 gives `K` in `H`. For `H = {1}`, `X = X_1(G)`: the orbit consists of the indicator functions of single points, and the only further point in the closure is 0, which is a limit of them because `G` is infinite. Since `{1}` has no infinite subgroup, `X_1(G)` is not sofic.

**Item 4.** Let `X` be minimal, that is, not empty and without closed `G`-invariant subsets other than itself and the empty set. Take `y in X` and `K` from item 1. The set of all points of `X` that are fixed by `K` is closed. It is invariant under `G`, since `K` is normal. It contains `y`. So it is `X`. QED

*Changes after the review.* Only wording and credits were changed, as the reader proposed. The new text was not read again.
