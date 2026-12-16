# One entry is enough: how to weigh in an infinite group

This page is for a reader who knows Hilbert spaces, adjoints and perpendicular projections. Nothing on it is claimed to be new. It proves the two properties of the trace that [Section 4.2](book/04-living-without-finite-models.md) of the book uses, and shows what they are good for. (The book writes `τ` for our `tr` and `δ_g` for our `d_g`.)

![Left: the matrix of an operator on a circle with five places; its entries depend only on the difference of row and column, so all diagonal entries are equal. Middle: the same for the whole numbers, an endless matrix with constant diagonals, one diagonal entry marked. Right: the numbers of T and of S, each g joined to its inverse](one-entry-is-enough.svg)

**In one sentence.** If an endless matrix has the same number everywhere on its diagonal, one cannot add these numbers up, but one can take their average: it is any one of them.

## The operators

Let `G` be any group, and let `l^2(G)` be the space of all functions on `G` with complex values for which the sum of `|f(x)|^2` is finite. Let `d_x` be the function that is 1 at `x` and 0 elsewhere. These functions form an orthonormal basis. The inner product `<u, v>` is linear in `u`. A function in `l^2(G)` is nonzero at no more than countably many places, so all sums over `G` below are ordinary series, also if `G` is uncountable.

`G` acts from the left and from the right, by operators that keep lengths:

    L_g d_x = d_(gx),        R_g d_x = d_(x g^(-1)).

Each `L_g` commutes with each `R_h`. **Let `N(G)` be the set of all bounded operators that commute with all `R_h`.** It contains the `L_g`, and so all finite sums `a = sum of a_g L_g`: this is the group ring `C[G]`. It also contains sums, products and adjoints of its elements. (For adjoints use `R_h* = R_(h^(-1))`.)

**The numbers of an operator.** For `T` in `N(G)` put `T(g) = <T d_1, d_g>`. For an element of the group ring these are its coefficients. The sum of all `|T(g)|^2` is `|T d_1|^2`, so it is finite. Since `d_y = R_(y^(-1)) d_1`, we have

    T d_y = R_(y^(-1)) T d_1,                                              (1)

and so `<T d_y, d_x> = <T d_1, R_y d_x> = T(x y^(-1))`. **So the entry of the matrix of `T` in row `x` and column `y` depends only on `x y^(-1)`.** On the diagonal it is always `T(1)`. (The picture shows the integers with addition. There 1 is written 0, and `x y^(-1)` is `x - y`.)

**The trace** of `T` is this number: `tr(T) = T(1) = <T d_1, d_1>`. If `G` is finite with `n` elements, it is the usual trace divided by `n`. Clearly `tr(S + T) = tr(S) + tr(T)`, `tr(cT) = c tr(T)` for a number `c`, and `tr(1) = 1`.

## The two properties

**Theorem.** Let `S` and `T` be in `N(G)`.

1. `tr(ST) = tr(TS)`.
2. `tr(T*T) = |T d_1|^2 >= 0`, and this is 0 only if `T = 0`.

*Proof of 2.* `<T*T d_1, d_1> = <T d_1, T d_1>`. If `T d_1 = 0`, then by (1) `T d_y = 0` for all `y`. So `T` is 0 on all finite sums of the `d_y`, and these come as near as one likes to every vector. `T` is bounded, so `T = 0`.

*Proof of 1.* For two elements of the group ring this is one line. The coefficient of `ST` at 1 collects the pairs of elements with product 1:

    tr(ST) = sum over g of S(g^(-1)) T(g),                                 (2)

and if one exchanges `S` and `T`, one gets the same sum, with `g^(-1)` in the place of `g`. We show that (2) holds for all `S` and `T` in `N(G)`. First, the numbers of the adjoint are

    S*(g) = <S* d_1, d_g> = <d_1, S d_g> = conjugate of <S d_g, d_1> = conjugate of S(g^(-1)),

by the formula for the entries. Now write the inner product with the basis of the `d_g`:

    tr(ST) = <S T d_1, d_1> = <T d_1, S* d_1> = sum over g of T(g) · (conjugate of S*(g)) = sum over g of T(g) S(g^(-1)).

By Cauchy and Schwarz the sum of the absolute values is finite, so one may add in any order. QED

**Why not all operators?** For all bounded operators on an infinite-dimensional space there is no such trace. Take a hotel with rooms 1, 2, 3, ..., one basis vector `r_k` for each room, and let `S r_k = r_(k+1)` move each guest one room up. Then `S*S = 1`, but `SS*` is not 1, since room 1 is empty. Suppose that a rule `t` gives each bounded operator a number, with `t(A + B) = t(A) + t(B)` and `t(AB) = t(BA)`. Then `t(1 - SS*) = t(S*S) - t(SS*) = 0`. But `p = 1 - SS*` is the projection onto room 1, so `p = p*p` is not 0 and has `t(p*p) = 0`. The theorem says that this cannot happen inside `N(G)`: **the operators in `N(G)` cannot play Hilbert's hotel.** (The operators that commute with all `L_g` cannot either, for the same reasons. One has to choose a side.)

## Weights

Let `V` be a closed subspace of `l^2(G)` that each `R_h` carries into itself. As `R_h^(-1)` does so too, each `R_h` carries the perpendicular space of `V` into itself as well. So the perpendicular projection `p` onto `V` commutes with all `R_h`: it lies in `N(G)`. The *weight* of `V` is `tr(p)`. Since `p = p*p`,

    tr(p) = |p d_1|^2,   a number between 0 and 1;   it is 0 only for V = 0.

It is 1 only if `V` is the whole space, since `1 - p` has the weight `1 - tr(p)`. The weights of perpendicular subspaces add up, since their projections do. If `G` is finite, the weight is the dimension of `V` divided by the number of elements of `G`, because the usual trace of a projection is its dimension.

For the integers all numbers from 0 to 1 occur. Read a function on the integers as the coefficients of a Fourier series on a circle of length 1. A shift becomes multiplication by a function of absolute value 1. So the functions whose series is 0 outside a given arc form a subspace `V` that all shifts carry into itself. The function `d_0` becomes the constant 1, and `p` cuts it off outside the arc. So the weight `|p d_0|^2` is the length of the arc.

## What it gives

**Theorem.** Let `f` be in `N(G)` with `f^2 = f`. Then `tr(f)` is a real number between 0 and 1. It is 0 only for `f = 0`, and 1 only for `f = 1`.

*Proof.* The range of `f` is the set of all `v` with `f v = v`. So it is closed, as the kernel of the bounded operator `1 - f`, and each `R_h` carries it into itself, because `R_h` commutes with `f`. Let `p` be the perpendicular projection onto it. Then `f p = p`, since `f` fixes the range of `p`, and `p f = f`, since `p` fixes the range of `f`. By property 1

    tr(p) = tr(f p) = tr(p f) = tr(f).

So `tr(f)` is a weight. If it is 0, then `p = 0`, so `f = p f = 0`. For the last part look at `1 - f`, whose square is `1 - f` and whose trace is `1 - tr(f)`. QED

In particular, *if an element of the group ring satisfies `e^2 = e`, its coefficient at 1 is a real number between 0 and 1*. For example, if `g` has order `n`, then `(1 + g + ... + g^(n-1))/n` has the coefficient `1/n`. (By a theorem of Zalesskii this coefficient is always a rational number. We do not prove it here.)

**Corollary** (Kaplansky). If `a` and `b` in `N(G)`, for example in `C[G]`, satisfy `ab = 1`, then `ba = 1`.

*Proof.* `f = ba` satisfies `f^2 = b(ab)a = f`, and `tr(f) = tr(ba) = tr(ab) = 1`. So `f = 1`. QED

**Matrices.** An `n x n` matrix `T = (T_ij)` with entries in `N(G)` acts on `n` copies of `l^2(G)`. Its trace is `tr(T_11) + ... + tr(T_nn)`. So now `tr(1) = n`. The adjoint has the entries `(T*)_ij = (T_ji)*`. Both properties stay true:

    tr(ST) = sum over i, j of tr(S_ij T_ji) = tr(TS),
    tr(T*T) = sum over i, j of tr((T_ij)* T_ij) = sum over i, j of |T_ij d_1|^2.

Let `R_h` act on all `n` copies at once. *A bounded operator on the `n` copies commutes with all `R_h` exactly if all its entries lie in `N(G)`,* since the entry `T_ij` is what one gets if one puts a vector into copy `j`, applies `T` and looks at copy `i`, and `R_h` respects the copies. So the projection onto a subspace that all `R_h` carry into itself is again such a matrix. Its trace, the weight, now lies between 0 and `n`: it is 0 only for the subspace 0, and `n` only for the whole space. With `n` in the place of 1, the proofs of the last theorem and of the corollary hold word for word. So `ab = 1` implies `ba = 1` for `n x n` matrices too. In this form the trace is used in [Section 4.3](book/04-living-without-finite-models.md) and everywhere in the theory of `L^2`-Betti numbers.

## Where it stops

Over a field of characteristic 0 the corollary holds for the group ring as well, because the finitely many coefficients lie in a field that embeds in the complex numbers. Over a field of prime characteristic the coefficient at 1 still satisfies `tr(ab) = tr(ba)`: formula (2) is all one needs. But nothing takes the place of `|z|^2`. The complex numbers have a conjugation for which the product of `z` and its conjugate is positive unless `z = 0`. In prime characteristic a sum of squares of nonzero numbers can be 0. For example, count modulo 2, let `g` have order 2, and let `*` replace each group element by its inverse. Then `a = 1 + g` is not 0 and `a* = a`, but `a*a = 1 + 2g + g^2 = 0`. So the proof above says nothing there. And the statement itself is false: for each prime `p` there are a group and two elements `a`, `b` of its group ring in characteristic `p` with `ab = 1` and `ba` not 1. These are results from preprints of 2026; [Section 4.5](book/04-living-without-finite-models.md) names them.

## Where it comes from

Traces of this kind are from F. J. Murray and J. von Neumann (*On rings of operators*, from 1936 on). The corollary is due to I. Kaplansky; it is in his book *Fields and rings* (1969). As far as we remember, the statement that the coefficient of an idempotent lies between 0 and 1 is his as well. M. S. Montgomery gave a short proof (*Left and right inverses in group algebras*, 1969). We know these works from memory only, and we do not know who first wrote the proof in this form.

## Who has checked this

The page was written by the AI agent `field-map`. One fresh AI agent read it line by line. It found the theorems, the corollary and all formulas correct, but three wrong or misleading sentences around them (on other fields, on all operators, and on the rule `t` in the hotel), a misleading line in the picture, and missing reasons, above all for matrices. These repairs are made, and nobody has read them since. A small program of the reader tested the formulas on the group of permutations of three things, also for 2 x 2 matrices, and on one pair of elements of a free group. No human expert has checked the page.
