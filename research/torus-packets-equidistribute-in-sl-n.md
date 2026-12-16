---
rg: 2
id: torus-packets-equidistribute-in-sl-n
kind: claim
title: "Full packets of compact diagonal orbits in SL_n(Z)\\SL_n(R) become equidistributed for prime n >= 5, and for n = 4 and 6 over primitive fields (OpenAI)"
---

**ESTABLISHED (literature import)** by `torus-packets-equidistribute-in-sl-n-citation`. The result is OpenAI's, not ours.

Let `X_n = SL_n(Z)\SL_n(R)`, the space of lattices of covolume 1 in `R^n`, with its invariant probability measure `m_n`, and let `A_n` be the group of positive diagonal matrices of determinant 1. A full lattice `M` in a totally real field `K` of degree `n` gives,
after ordering the real embeddings and scaling, a point of `X_n` whose `A_n`-orbit is compact. Take all lattices `M'` in `K` that are locally at every prime `l` of the form `c M` with `c` invertible in `K tensor Q_l`, and with each of them all lattices that arise by changing an even number of signs of coordinates. The finite set of the
different orbits of these lattices is the packet of `M`. Give it the measure that
weights each orbit by its volume, and total mass 1. Let `D(M) = |disc O(M)|`, where `O(M)` is the ring of all `a` in `K` with `aM` in `M`.

**Theorem.** For every prime `n >= 5` and every sequence of such `(K_i, M_i)` with `D(M_i) -> infinity` the packet measures converge weakly to `m_n`. No mass escapes to infinity.

Two further papers of 5 October 2026 treat fields with no field strictly between them and the rationals: degree 4, with all orders and their invertible ideals ([*quartic*](https://github.com/openai/math/tree/main/preprints/Equidistribution-of-Primitive-Quartic-Torus-Packets-for-Arbitrary-Orders-October-5-2026)),
and degree 6, with rings of integers ([*sextic*](https://github.com/openai/math/tree/main/preprints/Equidistribution-of-Primitive-Sextic-Torus-Packets-October-5-2026)). There all changes of signs are used.

**What it gives us.**

- Each of these orbits is a torus of dimension `n - 1`: the stabilizer of the lattice in `A_n` is the group of totally positive units of `O(M)`, which is `Z^(n-1)` by Dirichlet's unit theorem.
- The field may stay fixed while the order gets smaller: the theorem asks only that `D(M_i)` tends to infinity.

**What it does not say.** Nothing is said about a single orbit, and no rate is given. For other composite `n`, and for quartic or sextic fields with a subfield in between, limits on smaller homogeneous sets are not excluded here.

Source: OpenAI, *Equidistribution of Prime-Degree Torus Packets with Arbitrary Local Type*, 24 September 2026, https://github.com/openai/math/tree/main/preprints/Equidistribution-of-Prime-Degree-Torus-Packets-with-Arbitrary-Local-Type-September-24-2026
