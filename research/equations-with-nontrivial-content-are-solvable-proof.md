---
rg: 2
id: equations-with-nontrivial-content-are-solvable-proof
kind: route
title: "Put one copy of the unknowns at each place of the group that the contents present; the equation becomes an infinite nonsingular system"
target: equations-with-nontrivial-content-are-solvable
requires: [nonsingular-systems-over-groups-are-solvable]
---

The argument is that of Nitsche and Thom, arXiv:1811.07737, Section 2, with OpenAI's theorem in place of the theorem of Gerstenhaber, Rothaus and Pestov.

**Outside facts.**
(a) `nonsingular-systems-over-groups-are-solvable`: let `(v_i)`, `i` in `I`, be a finite or infinite family in `G * F(T)` whose exponent vectors in `Z^(T)` are linearly independent over `Q`. Then the family is solvable over `G`, for every group `G`.
(b) Lyndon: if `u` in a free group is not trivial and not a proper power, the presentation complex of `<X | u>` is aspherical.

Notation is as in the claim. `Z^(T)` is the free abelian group on the set `T`. The *exponent vector* of an element of `G * F(T)` is its image under the homomorphism to `Z^(T)` that kills `G` and sends each letter to its basis vector.

## 1. A group that moves the unknowns around

Let `D` be a group with a homomorphism `F -> D`, `x -> x'`, and let `D` act on a nonempty set `O` from the right. For a group `H` let `H^O` be the group of all functions `O -> H`, and let `H^O x| D` be the set of pairs `(a, s)`, `a` in `H^O`, `s` in `D`, with

    (a, s)(b, t) = ( q -> a(q) b(qs),  st ).

This is a group: both ways to multiply three elements give `q -> a(q) b(qs) c(qst)`, and the inverse of `(a, s)` is `( q -> a(q s^-1)^-1, s^-1 )`.

Let `T = O x X`. Let `H_0 = G * F(T)`, and define a homomorphism

    z : G * F -> H_0^O x| D,     z(g) = (constant function g, 1),     z(x) = ( q -> (q,x),  x' ).

For `w` in `G * F` and `q` in `O` let `w_q` in `G * F(T)` be the value at `q` of the first component of `z(w)`. In words: read `w` from left to right and start at the place `q`. A constant is copied. A letter `x` read at the place `r` is replaced by the unknown `(r,x)`, and one moves to `r x'`. A letter `x^-1` read at `r` is replaced by `(r x'^-1, x)^-1`, and one moves to `r x'^-1`.

**Lemma.** Let `W` be a family in `G * F` such that the content `e(w)` of each `w` in `W` is mapped to `1` in `D`. If the family of all `w_q` (`w` in `W`, `q` in `O`) is solvable over `G`, then `W` is solvable over `G`.

*Proof.* Let `f : H_0 -> H` be a homomorphism to a group `H` that contains `G`, with `f(g) = g` for `g` in `G` and `f(w_q) = 1` for all `w`, `q`. Applying `f` to the values gives a homomorphism `f' : H_0^O x| D -> H^O x| D`. The second component of `z(w)` is the image of `e(w)` in `D`, so it is `1`. The first component of `f'(z(w))` is `q -> f(w_q) = 1`. So `f' z` kills `W`, and it maps `g` to the constant function `g`, so it is injective on `G`. QED

**The exponent vectors.** The exponent vector of `w_q` depends only on `e(w)` and `q`. To see this, compose `z` with the homomorphism `H_0 -> Z^(T)`, applied to the values: the result kills `G`, so it factors through `e`. Consider the graph with the set `O` of vertices and an edge `(r,x)` from `r` to `r x'` for each `(r,x)` in `T`. Then the exponent vector of `w_q` is the sum of the edges, with signs, along the path that starts at `q` and reads the word `e(w)`. Call it `d(e(w), q)`.

## 2. Systems (item 2)

Let `D = <X | e(w), w in W>`, let `Y` be its presentation complex, and let `Y'` be a covering of `Y` with `H_2(Y') = 0`. We may take `Y'` connected (a component). It belongs to a subgroup `C` of `D`. Let `O = C\D` with the right action of `D`. Then `Y'` has the vertices `O`, the edges `T = O x X` as above, and one 2-cell for each pair `(w, q)`, attached along the path that starts at `q` and reads `e(w)`. So its cellular boundary is `d(e(w), q)`, and

    H_2(Y') = kernel of  Z^(W x O) -> Z^(T),   (w,q) -> d(e(w), q).

This is `0`. So the vectors `d(e(w), q)` are linearly independent over `Z`, hence over `Q`. (If two members of `W` had the same content, or a content were `1`, this kernel would not be `0`.) By (a) the family of all `w_q` is solvable over `G`, and the Lemma gives the statement.

If `Y` is aspherical, its universal covering is contractible and has `H_2 = 0`.

## 3. One equation (item 1)

Let `e(w) = u^k` with `k >= 1` and `u` not a proper power. Here take `D = <X | u>` and let `O = D` with right multiplication. The content of `w` is mapped to `1` in `D`, so the Lemma applies. The path that starts at `q` and reads `u` is closed, since `u = 1` in `D`. So reading `u^k` means going around it `k` times, and `d(u^k, q) = k d(u, q)`. The vectors `d(u, q)`, `q` in `D`, are the cellular boundaries of the 2-cells of the universal covering of the presentation complex of `<X | u>`. By (b) this covering is contractible, so its `H_2` is `0` and the vectors are linearly independent. So are their `k`-fold multiples. By (a) the family of the `w_q` is solvable over `G`, in a group `H`, and the proof of the Lemma gives a solution of `w = 1` in `H^D x| D`, which is the unrestricted wreath product of `H` and `<X | u>`. QED

## 4. Spaces (item 3)

A connected graph of new cells can be contracted into `K` without changing the homotopy type of the pair: as `L` is connected, there is a forest of new edges that contains all new vertices and of which each tree meets `K` in exactly one point. Contract each tree to that point. This is a homotopy equivalence of `L` that is the identity on `K`, and it induces one of `L/K`. So we may assume that there are no new vertices. Moving the ends of the new edges along paths in `K` to one point of `K` also changes neither homotopy type. Then, with `G = pi_1(K)`,
`X` the set of new edges and `W` the family of the attaching maps of the new 2-cells, `pi_1(L) = (G * F)/<<W>>`, and `L/K` has one vertex, the edges `X`, and 2-cells attached along the `e(w)`. So `L/K` is homotopy equivalent to the presentation complex of `<X | e(w)>`. It is aspherical, so item 2 applies: `G -> pi_1(L)` is injective. QED

## Two checks

*A case that must fail.* For the content `1` the Lemma still holds, but `d(1, q) = 0`, so (a) does not apply. This is right: `g = 1` has no solution.

*A case that can be seen by hand.* Let `w = a g b a^-1 b^-1` with `g` of order `n`. Here `u = [a,b]`, `D = Z^2`, and the unknowns `(q,a)`, `(q,b)` sit on the edges of the square lattice. The equation at `q = (i,j)` is `a_(i,j) g b_(i+1,j) a_(i,j+1)^-1 b_(i,j)^-1 = 1`. Put `b_(i,j) = 1` for all `i, j`. The equation says `a_(i,j+1) = a_(i,j) g`, which is solved by `a_(i,j) = g^j`. So here one can take `H = G`, and the solution lies in `G Wr Z^2`.
