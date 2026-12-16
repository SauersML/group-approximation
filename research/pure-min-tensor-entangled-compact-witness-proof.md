---
rg: 2
id: pure-min-tensor-entangled-compact-witness-proof
kind: route
title: Glue matrix blocks over the Jiang-Su algebra to the reduced free group algebra and use the limit trace
target: pure-min-tensor-entangled-compact-witness
requires: []
---

**The idea in four sentences.** Take the reduced C\*-algebra of the free group
and lift it to sequences of larger and larger matrices, with the Jiang--Su
algebra inside every matrix block. The lifted algebra `A` is an extension of
one pure algebra by another, so it is pure. The canonical trace becomes a limit
of traces that factor through nuclear algebras, and this makes the
left-right representation on `l^2(F_2)` continuous for the *minimal* tensor
norm, although it is not continuous for that norm on the reduced algebra
itself. By Akemann and Ostrand the image of the left-right representation
contains the compact operators.

## Notation

`F` is the free group on `x,y`, `C=C*_r(F)`, `tau` its canonical trace, `Z` the
Jiang--Su algebra with trace `tau_Z`. All products `prod` are bounded
sequences, all sums `sum` are `c_0`-sums. Tensor products without index are
minimal.

## Step 1: the algebra `A`

By Haagerup and Thorbjornsen (arXiv:math/0212265, the section on
`Ext(C*_red(F_r))`) there are unitary representations `pi_n:F -> U(n)` with

```text
lim_n || sum_g f(g) pi_n(g) || = || sum_g f(g) lambda(g) ||
```

for all finitely supported `f`. So `lambda(g) -> (pi_n(g))_n` extends to an
injective unital homomorphism `C -> prod_n M_n / sum_n M_n`. Put
`N_n = M_n tensor Z`. The norm of a class in `prod/sum` is the limes superior
of the norms of the coordinates, so `m -> m tensor 1` gives an injective
homomorphism

```text
j : C -> prod_n N_n / sum_n N_n.
```

Let `A` be the preimage of `j(C)` in `prod_n N_n`, let `J=sum_n N_n`, and let
`q:A -> C` be the quotient map. Then

```text
0 -> J -> A -> C -> 0                                              (1)
```

is exact, and `A` is separable and unital.

**`A` is pure.** `J tensor Z` is isomorphic to `J`, so `J` is pure (Rordam,
arXiv:math/0408020, for almost unperforation; almost divisibility is
immediate from the unital copies of `Z`). `C` is selfless
(Amrutam--Gao--Kunnawalkam Elayavalli--Patchell, arXiv:2412.06031), hence pure
(Robert, arXiv:2309.14188, with Antoine--Perera--Thiel--Vilalta,
arXiv:2406.11052; see `gould-selfless-dichotomy-and-purity`). An extension of a pure algebra by a
pure algebra is pure (Perera--Thiel--Vilalta, arXiv:2506.10529).

**`A^op` is pure.** The identity map on positive elements respects Cuntz
comparison: `r b r*` computed in `A` equals `r* . b . r` computed in `A^op`. So
`Cu(A^op)` is isomorphic to `Cu(A)`.

## Step 2: the trace is a limit of traces through nuclear algebras

Let `e_n:A -> N_n` be the `n`-th coordinate, a homomorphism, and
`t_n=tr_n tensor tau_Z` the trace of `N_n`. Fix a free ultrafilter and put

```text
theta(a) = lim_n t_n(e_n(a)).
```

This is a tracial state on `A` and vanishes on `J`. So it comes from a tracial
state of `C`, and `C` has only one (Powers). Hence `theta=tau o q`.

The functional `u tensor v^op -> t_n(uv)` is a vector state of the left-right
representation of `N_n` on `L^2(N_n,t_n)`, so it is a state on the maximal
tensor product of `N_n` and `N_n^op`. As `N_n` is nuclear, it is a state on
`N_n tensor N_n^op`. Composing with `e_n tensor e_n^op`, which is a
homomorphism between minimal tensor products, gives states on `A tensor A^op`,

```text
mu_n(a tensor b^op) = t_n(e_n(a) e_n(b)) = t_n(e_n(ab)).
```

Their limit along the ultrafilter is a state `mu` on `A tensor A^op` with

```text
mu(a tensor b^op) = tau(q(a) q(b)).                                 (2)
```

(In the usual words: `tau o q` is an amenable trace on `A`. The trace `tau`
itself is not amenable on `C`, because `F` is not amenable.)

## Step 3: the representation

For `c in C` let `L(c)` be left and `R(c)` right multiplication by `c` on
`l^2(F)=L^2(C,tau)`. On the algebraic tensor product put

```text
sigma(a tensor b^op) = L(q(a)) R(q(b)).
```

`delta_e` is a cyclic vector and `<sigma(d) delta_e, delta_e> = mu(d)` by (2),
because `L(c)R(c') delta_e` is the vector `c c'`. So `sigma` is the GNS
representation of the state `mu`. As `mu` is continuous for the minimal norm,
`sigma` extends to a representation of `A tensor A^op` on `l^2(F)`. Its image is

```text
E = C*( L(lambda(g)), R(lambda(g)) : g in F ).
```

**Irreducible.** The commutant of `E` is `L(C)' cap R(C)'`, the centre of the
free group factor, which is `C 1`, because `F` has infinite conjugacy classes.

## Step 4: a compact operator in the image

Let `u_g delta_h = delta_(g h g^-1)`; this unitary lies in `E`. Put

```text
T = (u_x + u_x* + u_y + u_y*)/4.
```

`T delta_e = delta_e`. On the orthogonal complement of `delta_e` the
representation `u` is the direct sum of the representations on `l^2(F/F_h)`,
where `F_h` is the centralizer of `h`, one for each conjugacy class different
from `{e}`. Each `F_h` is infinite cyclic, hence amenable, so each of them is
weakly contained in the regular representation. Kesten's theorem gives

```text
|| T restricted to delta_e^perp || <= sqrt(3)/2 < 1.
```

Choose a continuous `f` on `[-1,1]` with `f(1)=1` and `f=0` on
`[-sqrt(3)/2, sqrt(3)/2]`. Then `f(T) in E` is the projection onto
`C delta_e`. This is Akemann and Ostrand's theorem (1975) in the form needed.

So `A` and `B=A^op` are pure, and `sigma` is an irreducible representation of
`A tensor_min B` on an infinite-dimensional space whose image contains a
projection of rank one. QED

**Consequence.** `A tensor_min B` is not pure. Its quotient `E` contains the
compact operators `K` as an ideal. Pureness passes to quotients and to ideals,
but `Cu(K)={0,1,2,...,infinity}` is not almost divisible: no `y` satisfies
`2y <= 1 <= 3y`. So the minimal tensor product of pure C\*-algebras need not be
pure, a negative answer to the general part of Problem XCV in arXiv:2506.10902.

## Remarks

* **One algebra is enough.** Replace `pi_n` by `pi_n + conj(pi_n)` in `M_(2n)`,
  where `conj` is the entrywise complex conjugate; the limits of the norms in
  Step 1 do not change. Entrywise conjugation, combined with a conjugate-linear automorphism
  of `Z` (it exists because `Z` is isomorphic to `Z^op`) and with the swap of
  the two blocks, maps `J` to `J` and fixes the lifts of the generators. So it
  is a conjugate-linear automorphism of `A`, and `a -> a*` turns it into an
  isomorphism of `A` with `A^op`. For this `A` the square `A tensor_min A` is
  not pure.
* **Where the known positive results stop.** `C` is exact and selfless, and
  `C tensor C^op` is pure (Ozawa, arXiv:2508.07938). `A` is not exact: for exact
  `A` the kernel of `q tensor q^op` would be
  `J tensor A^op + A tensor J^op`, which `sigma` kills, so `sigma` would live on
  the simple algebra `C tensor C^op`. This agrees with
  `separable-exact-nowhere-scattered-tensor-permanence`, and `A` is not simple,
  as `stw95-simple-pure-factors-exclude-compact-corridor` demands.
* `A` has stable rank one: `J` and `C` have, and the generators of `K_1(C)` lift
  to unitaries of `A`, so the index map vanishes (Lin--Rordam, *Extensions of
  inductive limits of circle algebras*, Proposition 4). So all its quotients are stably finite. Seth and Vilalta
  (arXiv:2602.14809) prove that such an `A` tensored with a unital separable
  ASH algebra is pure; the second factor cannot be an arbitrary pure algebra.
