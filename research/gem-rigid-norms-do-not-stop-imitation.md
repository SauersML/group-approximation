---
rg: 2
id: gem-rigid-norms-do-not-stop-imitation
kind: claim
title: An infinite sofic group can have no invariant length except multiples of the trivial one, so no rigidity of the lengths of a group alone excludes imitation
distinct_from:
  weak-soficity-survives-every-corpus-obstruction: "That goes through the obstructions used in this graph. This is about one more hope, that a group with too few invariant lengths cannot be imitated."
  gem-one-error-for-all-pairs-is-impossible: "That shows what rigid lengths do forbid, namely one error bound for all pairs. This shows that they forbid nothing else."
---
**Status.** Part 1 is proved below from nothing. Parts 2 and 3 rest on theorems that are named there. Reviewed by a second AI agent of this project
(`research-reviews/gem-rigid-norms-do-not-stop-imitation.md`), not by a human expert. After the review only sources and one explanation were added, as the reviewer had asked.

A *length* on a group `G` is a function `L: G -> [0, infinity)` with `L(1) = 0`, `L(g^-1) = L(g)`, `L(hgh^-1) = L(g)`, `L(gh) <= L(g) + L(h)`, and
`L(g) > 0` for `g != 1`. Lengths are the same thing as bi-invariant distances. The *trivial* length is 1 on all `g != 1`.

## The hope that this page closes

A weakly sofic group gets its lengths from finite groups. So perhaps a group with very few lengths, none unbounded and none with small values, is
not weakly sofic. This is false in the strongest possible form.

## Statement

1. Let `k` be the algebraic closure of a finite field, and `G = PSL_2(k)`. Then `max L <= 4 L(g)` for every length `L` on `G` and every `g != 1`. But `G`
   is a union of an increasing sequence of finite groups. So it is sofic, hyperlinear, MF and weakly sofic, and even amenable.
2. There is a finitely generated infinite group, not residually finite, on which every length is bounded and is bounded below off 1 by a positive constant (which depends on the length),
   and which is weakly sofic.
3. There is a countable infinite sofic group in which all nontrivial elements are conjugate. Every length on it is a multiple of the trivial length.

## Proof of 1

**Lemma.** Let `k` be an algebraically closed field and `g` in `SL_2(k)` with `g != 1, -1`. Every element of `SL_2(k)` is a product of four elements, each of
them a conjugate of `g` or of `g^-1`.

*Step 1. Every element whose trace is not 2 or -2 is a conjugate of `g` times a conjugate of `g^-1`.* Since `g` is not a scalar, some vector `v` is not an
eigenvector. In the basis `v, gv`, scaled so that the change of basis has determinant 1, and with `t` the trace of `g`,

    g = [0, -1; 1, t].     For D = diag(s, 1/s):   D g D^-1 = [0, -s^2; s^-2, t],
    g (D g D^-1)^-1 = [0, -1; 1, t] [t, s^2; -s^-2, 0] = [s^-2, 0; t - t s^-2, s^2].

Put `a = s^-2`. This can be any element of `k` except 0, and the product has eigenvalues `a` and `1/a`. Given a trace `T`, solve `a + 1/a = T`. If `T` is not 2 or -2,
then `a != 1/a`, and all elements of `SL_2(k)` with trace `T` are conjugate to each other.

*Step 2. Every `x` in `SL_2(k)` is a product of two elements of the same trace `T`, with `T` not 2 or -2.* Take `T = 0` if the characteristic is not 2, and any
`T != 0` if it is 2. If `x = 1`, write `x = y y^-1` with `y` of trace `T`. If `x = -1` and the characteristic is not 2, take `y` of trace 0; then `y y = -1`. In all other
cases `x = [0, -1; 1, S]` in a suitable basis. Take `b` in `k` with `b^2 + T b + 1 = 0` and

    y = [0, b; T + b, T],     det y = -b(T + b) = 1,     y^-1 x = [-b, -T - bS; 0, T + b].

The trace of `y` is `T`, and that of `y^-1 x` is `T`. QED

By the lemma `L(x) <= 4 L(g)` for all `x` and all `g != 1` in `PSL_2(k)`. And `k` is the union of the finite fields with `p^(m!)` elements, so `PSL_2(k)` is the
union of the finite groups `PSL_2` over them. QED

## Proof of 2

Let `n >= 3`, `p` a prime, and `E` the preimage of `SL_n(Z[1/p])` in Moore's twofold central cover of `SL_n(Q_p)`. Polterovich, Shalom and Shem-Tov
(*Norm rigidity for arithmetic and profinite groups*, arXiv:2105.04125v6, Theorem 1.17) prove that every conjugation-invariant norm on `E` is discrete and
bounded. That `E` is not residually finite is quoted there from Shalom and Willis, *Commensurated subgroups of arithmetic groups, totally disconnected groups and
adelic rigidity*, Theorem 7.4; we have not looked at that source. `E` is an extension of the finitely generated residually finite group `SL_n(Z[1/p])` by a group of order 2. So it
is finitely generated, and it is weakly sofic by `gem-abelian-by-sofic-is-weakly-sofic`. QED

The authors suggest that the uniformity of the possible approximations of `E` might help to contradict their existence. For finite groups with arbitrary
bi-invariant distances the approximations exist. For permutations and unitary matrices this page says nothing.

## Proof of 3

This is the construction of Higman, Neumann and Neumann. Start with `G_0 = Z`. Let `G_i` be countable, torsion-free and sofic, with nontrivial elements `a_1, a_2, ...`. Add letters
`t_2, t_3, ...` with `t_j a_1 t_j^-1 = a_j`. The result `G_(i+1)` is countable and torsion-free, contains `G_i`, and in it all nontrivial elements of `G_i` are conjugate.

`G_(i+1)` is sofic: it is a union of groups made by adding one letter at a time, and each such step is an HNN extension of a sofic group along infinite cyclic
subgroups. The normal subgroup generated by the old group is a union of iterated free products of copies of it amalgamated along infinite cyclic groups. Those are sofic by
`elek-szabo-amalgams-over-amenable-subgroups-are-sofic`. The quotient by it is `Z`, and an extension of a sofic group by an amenable quotient is sofic (`amenable-quotient-preserves-metric-approximability`). The
union of all `G_i` is sofic, and any two nontrivial elements of it are conjugate. QED

## What it means for the search

- *Commutators and quasimorphisms.* In part 1 every element is a product of boundedly many conjugates of any other one, and every
  homogeneous quasimorphism is zero, since every element has finite order. None of this is an obstacle to imitation.
- *What is left.* A length of `G` says only which elements of `G` build which others exactly. The trivial length obeys all these laws. An obstruction has to use
  the errors, that is, products of relators in a free group. See `gem-every-distance-inequality-is-bounded-width`.

## Attempts

- **Rigid lengths as an obstruction.** Dead, by this page.
- **Rigid lengths together with one error bound for all pairs.** This is a contradiction, for a short reason: `gem-one-error-for-all-pairs-is-impossible`. The groups
  in parts 1 and 3 show that the second hypothesis cannot be dropped.
- **The finitely generated case.** Is some infinite finitely generated group with all nontrivial elements conjugate weakly sofic? If not, the big question is solved,
  since such groups exist. See `gem-fg-group-with-two-classes-is-imitable`.
