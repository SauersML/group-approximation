---
rg: 2
id: gem-bounded-pigeonhole-gives-nothing-proof
kind: route
title: Pile up the conditions given by the queue; by Sela's theorem one of them is not new, and then the next member of the queue is related to itself
target: gem-bounded-pigeonhole-gives-nothing
requires:
  - gem-diophantine-sets-are-equational
---
Notation as in the target. `D(.,q)` is the set of all `p` with `D(p,q)`.

## Step 0. "Costs at most C" is Diophantine, and "or" is allowed
"And" and "there is" clearly keep relations Diophantine. For "or" let `a, b` be two free generators of `F`. For `e, f` in `F`:

    e = 1 or f = 1      if and only if      [e, f] = [e, a f a^-1] = [e, b f b^-1] = 1.

One direction is clear. Suppose the three equations hold and `e, f != 1`. The centralizer `Z` of `e` is a maximal cyclic group and contains `f`, so it is also the
centralizer of `f`. It contains `a f a^-1`, whose centralizer is `a Z a^-1`. So `a Z a^-1 = Z`. A maximal cyclic subgroup of a free group is its own normalizer, so `a` is
in `Z`. In the same way `b` is in `Z`. But `a` and `b` do not commute. Contradiction.
By distributing, "system 1 or system 2" is a system, and so is any finite "or".

So "`w` costs at most `C`" is Diophantine in `w`: it is the finite "or", over all lists of at most `C` elements `r_1, r_2, ...` of `R` and their inverses, of "there are `g_1, g_2, ...` with
`w = g_1 r_1 g_1^-1 g_2 r_2 g_2^-1 ...`". In the same way "`z` is a product of at most `C` conjugates of elements of `R`, of `w`, and of their inverses" is
Diophantine in `w`. Put a word in other variables for `w`, and it is Diophantine in those.

## Step 1. Theorem A
Let `N(D)` be Sela's number and `N = N(D) + 2`. Let `A_i` be the set of all `p` with `D(p,q_1), ..., D(p,q_i)`. The sets `A_1, A_2, ..., A_(N-1)` cannot all be different, since
`N - 1 > N(D)`. So `A_(j-1) = A_j` for some `2 <= j <= N - 1`. Now `D(p_j, q_i)` holds for all `i < j`, so `p_j` is in `A_(j-1) = A_j`. So `D(p_j, q_j)` holds.

## Step 2. Theorem B
Sela's theorem, applied to `E` in both orders, gives a number `m` with this property: *for every set `A` of tuples, the set of all `y` with `E(a,y)` for all `a` in `A` is already
given by at most `m` of the `a`; and for every set `B`, the set of all `x` with `E(x,b)` for all `b` in `B` is already given by at most `m` of the `b`.* Indeed, choose elements
one after the other, each making the set strictly smaller, as long as possible.

Fix `1 < j < L`. Define

    B_j = all y with E(x_(ij), y) for every i < j,           A_j = all x with E(x, b) for every b in B_j.

Then
- (i) `x_(jk)` is in `B_j` for `k > j`, by hypothesis;
- (ii) `x_(ij)` is in `A_j` for `i < j`, by the definition of `B_j`;
- (iii) `E(x,y)` holds for all `x` in `A_j` and `y` in `B_j`, by the definition of `A_j`.

By the property of `m` there are `a_1, ..., a_m` among the `x_(ij)`, `i < j`, and `b_1, ..., b_m` in `B_j`, repetitions allowed, such that `B_j` is the set of all `y` with
`E(a_h,y)` for all `h`, and `A_j` is the set of all `x` with `E(x,b_h)` for all `h`. (`B_j` is not empty by (i), and there is an `i < j`.) Put `q_j = (a_1, ..., a_m, b_1, ..., b_m)`.

Consider the relation between two such lists, `q = (a,b)` and `q' = (a',b')`:

    T(q', q):   there is an x with E(a_h, x) for all h and E(x, b'_h) for all h.

It is Diophantine, and it does not depend on `L`. For `1 < i < j < L` the relation `T(q_j, q_i)` holds with `x = x_(ij)`: by (i) for `i`, `x_(ij)` is in `B_i`, and by (ii)
it is in `A_j`. By Theorem A, if `L` is large enough, `T(q_j, q_j)` holds for some `j`. So there is an `x` in `B_j` and in `A_j`. By (iii), `E(x,x)` holds.

## Step 3. The consequences
Let `z != 1` in `G`.

1. Let `D(p,q)` say that `z` is a product of at most `C` conjugates of elements of `R`, of `q^-1 p`, and of their inverses. If it held for `p = x_j`, `q = x_i` and all `i < j <= N`, then by
   Theorem A it would hold for some `p = q`. Then `z` is a product of conjugates of relators and of 1, so `z = 1` in `G`.
2. The same with `E(x,y)`: `z` is a product of at most `C` conjugates of elements of `R`, of `x^-1 y`, and of their inverses. Theorem B gives `E(x,x)`, so `z = 1` in `G`.
3. Vertices carry pairs `v = (c,h)`. Let `E(v,w)` say: `[c_w,h_v]` costs at most `C`, and for `v` and for `w` some `a` makes `[c,h](a z a^-1)^-1` cost at most `C`.
   This is Diophantine. On the complete graph (all edges `(v_i,v_j)` with `i < j` are enough) Theorem A, and on the shift graph (points `(i,j)`, edges from `(i,j)` to `(j,k)`) Theorem B
   gives a pair `(c,h)` with `E` to itself. In `G` this says `[c,h] = 1` and `[c,h] = a z a^-1`. So `z = 1` in `G`.
4. Let `E(g,k)` say, with `u = g z g^-1` and `v = k z k^-1`: `u^3` and `(uv)^2` cost at most `C`. Theorem A gives `g` with `E(g,g)`, so `u^3 = u^4 = 1` in `G`, so `u = 1` and `z = 1`. QED

If `F` has rank 1, add one letter to `F` and to `R`.
