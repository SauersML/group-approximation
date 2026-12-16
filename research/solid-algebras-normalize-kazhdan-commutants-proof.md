---
rg: 2
id: solid-algebras-normalize-kazhdan-commutants-proof
kind: route
title: Split the generated algebra into atomic and diffuse parts, and use two trace invariants of atomic algebras
target: solid-algebras-normalize-kazhdan-commutants
requires: []
---

All von Neumann algebras below are finite with a faithful normal tracial state, usually a normalized restriction of the
trace `tau` of `N`. Subalgebras of `pNp` have unit `p`. "Amenable" means injective. A von Neumann subalgebra of a finite
amenable algebra is amenable, because a trace-preserving conditional expectation exists. The same holds for direct
summands.

An algebra is **atomic** if every nonzero projection dominates a minimal projection. A finite atomic algebra with a
faithful normal tracial state is a countable direct sum of matrix algebras `M_(n_i)`.

## Lemma 1 (atomic part)

*Every `R` has a unique central projection `a(R)` with `R a(R)` atomic and `R(1 - a(R))` diffuse. If `c in Z(R)` and `Rc` is
atomic, then `c <= a(R)`. A unital von Neumann subalgebra of an atomic algebra is atomic.*

*Proof.* Let `a(R)` be the supremum of the minimal projections of `R`. It is invariant under conjugation by unitaries of
`R`, so it is central. The first two statements follow, since minimal projections of `Rc` are minimal in `R`. For the
last one let `R = sum_i M_(n_i)` with central units `z_i`, let `R_1` be a subalgebra, and suppose `c = 1 - a(R_1) != 0`.
Choose `i` with `c z_i != 0`. Then `x -> x z_i` is a nonzero normal homomorphism from `R_1 c` into the
finite-dimensional algebra `R z_i`. Its kernel is `R_1(c - c')` with a nonzero central projection `c' <= c` of `R_1`, and
`R_1 c'` is finite-dimensional, so it has a minimal projection. This contradicts diffuseness of `R_1 c`. `QED`

## Lemma 2 (central supports)

*Let `R` be a unital subalgebra of `N` and let `z in R' cap N` be a projection. There is a unique `c = c_R(z) in Z(R)` such that
`x -> xz` has kernel `R(1-c)`; so `Rz` is isomorphic to `Rc`, and `z <= c`. If `z <= p` with `p in Z(R)`, then `c <= p`.*

*Proof.* The kernel of a normal homomorphism is `R(1-c)` for a central projection `c`. Since `(1-c)z = 0`, `z <= c`. If
`z <= p` then `(1-p)z = 0`, so `1-p <= 1-c`. `QED`

## Lemma 3 (two invariants of atomic algebras)

For an atomic algebra `Q = sum_i M_(n_i)` let `t_i` be the trace of a minimal projection in the `i`-th summand. Then
`sum_i n_i t_i = 1`. Put

```text
S(Q) = sum_i n_i t_i^2 ,        W(Q) = sum_i (n_i t_i)^2 .
```

Both are at most 1, and both are invariant under trace-preserving isomorphisms.

*Let `P` be a unital von Neumann subalgebra of `Q`, with the restricted trace. Then:*

1. *`S(P) >= S(Q)`.*
2. *If `S(P) = S(Q)`, then `W(P) <= W(Q)`.*
3. *If `S(P) = S(Q)` and `W(P) = W(Q)`, then `P = Q`.*

*Proof.* `P` is atomic by Lemma 1. Let `(p_a)` be a countable partition of 1 into minimal projections of `P`. In any atomic
algebra, such a partition contains exactly `n_i` projections from the `i`-th summand. So `S(P) = sum_a tau(p_a)^2`. Write each
`p_a` as a sum of minimal projections `q_(ab)` of `Q`. The `q_(ab)` form such a partition for `Q`. Hence

```text
S(P) = sum_a ( sum_b tau(q_(ab)) )^2  >=  sum_(a,b) tau(q_(ab))^2 = S(Q),
```

with equality only if every `p_a` is a single `q_(ab)`, that is, minimal in `Q`. This proves 1.

Assume equality. Write `a ~_P b` if `p_a` and `p_b` lie in the same summand of `P`, and `a ~_Q b` likewise. Then
`a ~_P b` implies `a ~_Q b`, because a partial isometry in `P` from `p_a` to `p_b` lies in `Q`. Since
`W(P) = sum_(a ~_P b) tau(p_a) tau(p_b)`, and similarly for `Q`, and all terms are positive with finite sums, `W(P) <= W(Q)`,
with equality only if the two relations agree. This proves 2.

Assume both equalities. If `a ~_P b`, then `p_b Q p_a` is one-dimensional, since `p_a, p_b` are minimal in `Q`, and it
contains the nonzero space `p_b P p_a`. So the two are equal. If not `a ~_P b`, both are zero. Every `x in Q` is the strong
limit of finite sums of `p_b x p_a in P`. So `x in P`. `QED`

**Consequence (3').** If `P` is a unital subalgebra of an atomic algebra `Q` and `Q` is isomorphic to `P` by a trace-preserving
isomorphism, then `P = Q`.

## Lemma 4 (property (T) and amenable algebras)

*Let `H` be a countable group with property (T), `R != 0` a finite amenable von Neumann algebra and `sigma : H -> U(R)` a
homomorphism with `sigma(H)'' = R`. Then `R` is not diffuse. In fact `R` is atomic.*

*Proof.* Let `R` act on `K = L^2(R)`, and let `E : B(K) -> R` be a conditional expectation. The state `phi = tau . E`
satisfies `phi(u T u*) = phi(T)` for `u in U(R)`. Let `a_i` be positive trace-class operators of trace 1 whose normal states
converge to `phi` in the weak* topology of `B(K)*`. For each `h in H`, `sigma(h) a_i sigma(h)* - a_i -> 0` weakly in the
trace class. By Mazur's theorem, after passing to convex combinations, it tends to 0 in trace norm for all `h` in any
given finite set. The Powers--Stormer inequality gives, for `xi_i = a_i^(1/2)`,

```text
|| sigma(h) xi_i sigma(h)* - xi_i ||_HS^2  <=  || sigma(h) a_i sigma(h)* - a_i ||_1 .
```

So the unitary representation `h -> sigma(h) . sigma(h)*` of `H` on the Hilbert--Schmidt operators on `K` has almost
invariant unit vectors. By (T) it has a nonzero invariant vector `xi`. Then `xi` commutes with `sigma(H)`, so `xi in R'`, and
`xi* xi in R'` is a nonzero positive trace-class operator. It has a nonzero spectral projection `e in R'` of finite rank. The
map `x -> xe` is a nonzero normal homomorphism from `R` into `B(eK)`, which is finite-dimensional. So `Rc` is
finite-dimensional for some nonzero `c in Z(R)`, and `R` has a minimal projection.

If `R` were not atomic, apply this to the diffuse summand `R(1 - a(R))`, which is amenable and generated by
`h -> sigma(h)(1 - a(R))`. This is a contradiction. `QED`

## Lemma 5 (atomic parts under compression)

*Let `R` and `R_0` be unital von Neumann subalgebras of `N` with `R_0` contained in `R`. Then `a(R) <= a(R_0)`.*

*Proof.* Put `f = a(R)`. It commutes with `R_0`. The algebra `R_0 f` is a unital subalgebra of the atomic algebra `Rf`, so
it is atomic by Lemma 1. By Lemma 2, `R_0 f` is isomorphic to `R_0 c` with `c = c_(R_0)(f)` and `f <= c`. So `R_0 c` is atomic,
and `c <= a(R_0)` by Lemma 1. `QED`

## Proof of Theorem A

Put `v = rho(t)`, `R = rho(H)''`, `B = R' cap N`, `R_1 = vRv*` and `B_1 = vBv* = R_1' cap N`. Since `t H t^-1 <= H`,
`R_1` is contained in `R`, so `B` is contained in `B_1`. We must show `B = B_1`. Put `f = a(R)`.

**Step 1: `v f v* = f`.** Clearly `a(R_1) = v f v*`. By Lemma 5, `f <= v f v*`. The traces are equal and `tau` is faithful.

So `f` is central in both `R` and `R_1`. Hence `f` lies in `B` and in `B_1`, and it is central in both, because it lies in `R`
and in `R_1`. It suffices to prove `Bf = B_1 f` and `B(1-f) = B_1(1-f)`.

**Step 2: `Bf = B_1 f`.** We may assume `f != 0`. The algebra `R_1 f = v(Rf)v*` is a unital subalgebra of the atomic
algebra `Rf`, and `Ad v` is a trace-preserving isomorphism of `Rf` onto it. By (3'), `R_1 f = Rf`. Therefore
`Bf = (Rf)' cap fNf = (R_1 f)' cap fNf = B_1 f`.

**Step 3: `B(1-f)` is atomic.** Suppose not. Then there is a nonzero projection `z <= 1-f`, central in `B`, with `Bz` diffuse.
The algebra `Rz` commutes with `Bz` and has unit `z`. By hereditary solidity `(Bz)' cap zNz` is amenable, so `Rz` is amenable.
The homomorphism `h -> rho(h)z` maps `H` into `U(Rz)` and generates `Rz`. By Lemma 4, `Rz` is not diffuse. But by Lemma 2,
`Rz` is isomorphic to `Rc` with `c <= 1-f`, and `R(1-f)` is diffuse. This is a contradiction.

**Step 4: `B(1-f) = B_1(1-f)`.** We may assume `f != 1`. By Step 1, `B_1(1-f) = v(B(1-f))v*`, so both algebras are atomic and
isomorphic by a trace-preserving map, and `B(1-f)` is a unital subalgebra of `B_1(1-f)`. By (3') they are equal.

So `B = B_1`. The elements of `P_H` normalize `B`, hence so does the group they generate. `QED`

## Proof of Theorem B

Put `R_A = rho(A)''`, `R_D = rho(D)''`, `f_A = a(R_A)`, `f_D = a(R_D)`. The algebras `R_A` and `R_D` commute.

**Step 1: `1 - f_D <= f_A`.** Put `e = 1 - f_D` and suppose `e != 0`. Then `e in R_D` commutes with `R_A`, and `R_D e` is diffuse
with unit `e`. By hereditary solidity `(R_D e)' cap eNe` is amenable, so `R_A e` is amenable. It is generated by
`g -> rho(g)e`, `g in A`. By Lemma 4 it is atomic. By Lemma 2 it is isomorphic to `R_A c` with `e <= c in Z(R_A)`, and
`c <= f_A` by Lemma 1.

**Step 2: `f_A = f_D = 1`.** For `x in {x_1, x_2, x_1^-1 x_2}` the algebra `rho(x) R_D rho(x)*` is contained in `R_A`. By Lemma 5,
`f_A <= rho(x) f_D rho(x)*`. In the same way `f_D <= rho(y) f_A rho(y)*`. So `f_A` and `f_D` have equal trace, and
`f_A = rho(x) f_D rho(x)*` for the three elements `x`. Therefore

```text
f_A = rho(x_1)* rho(x_2) f_D rho(x_2)* rho(x_1) = rho(x_1)* f_A rho(x_1) = f_D .
```

With Step 1, `1 - f_D <= f_D`, so `f_D = 1`, and `f_A = 1`.

**Step 3: `R_A = R_D`.** Both algebras are atomic. By Lemma 3(1), `S(R_A) <= S(rho(x) R_D rho(x)*) = S(R_D)` and
`S(R_D) <= S(rho(y) R_A rho(y)*) = S(R_A)`. So these numbers agree. Lemma 3(2), applied to the same inclusions, gives
`W(R_D) <= W(R_A)` and `W(R_A) <= W(R_D)`. By Lemma 3(3), `rho(x) R_D rho(x)* = R_A` for the three elements `x`. As in Step 2,

```text
R_A = rho(x_1)* rho(x_2) R_D rho(x_2)* rho(x_1) = rho(x_1)* R_A rho(x_1) = R_D .
```

The two algebras commute, so `R_A = R_D` is abelian. `QED`
