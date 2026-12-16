---
rg: 2
id: local-group-systems-obstruct-rank-models
kind: claim
title: A group in which a balanced system of local groups embeds is not linear sofic in the characteristic of the system, and over a finite field an iterated HNN extension of its product with a finite cyclic group is not surjunctive
distinct_from:
  direct-finiteness-fails-in-every-positive-char: that gives particular groups whose group algebras are not directly finite; this says which property of the base group is used, so that it applies to every quotient of the base group in which the local groups still embed.
  linear-sofic-group-algebra-is-stably-finite: that is a general theorem on linear sofic groups; this excludes linear soficity for a class of base groups by a direct rank count, without passing to a larger group.
---

**Balanced system.** Let `l` be an odd prime and `A = (Z/l)^2`. A *balanced system* consists of

- a finite set `V` with `t` elements and a finite family `F` of nonempty subsets of `V`, such that every `v` in `V` lies in exactly `l + 1` members of `F`;
- for `v` in `f` in `F` an injective homomorphism `i_(v,f) : Z/l -> A`, such that for fixed `v` the images are the `l + 1` subgroups of order `l` of `A`;
- a field `k` of characteristic `p > 0`, an integer `m` with `m < t < m l^2`, and column vectors `x_v` in `k^m` with

  `sum_(v in V) x_v x_v^T = -I_m`, and `sum_(v in f) x_v x_v^T = 0` for every `f` in `F`.

A *realization* of the system in a group `Gamma` is a family of injective homomorphisms `theta_v : A -> Gamma`, `v` in `V`, with
`theta_v i_(v,f) = theta_w i_(w,f)` whenever `v, w` are in `f`.

**Linear sofic over a field `E`** means here that every countable subgroup embeds in an ultraproduct of groups `GL_n(E)` modulo the elements at normalized rank distance zero from `1`. Arzhantseva and
Paunescu (arXiv:1212.6780, Definition 4.1) define this for `E = C`.

**Theorem, parts 1 to 3.** Let `Gamma` be a group with a realization of a balanced system.

1. `Gamma` is not linear sofic over any field of characteristic `p`. In particular it is not sofic. Nothing is said about linear soficity over `C`.
2. If `h : Gamma -> Delta` is a homomorphism to a group that is linear sofic over a field of characteristic `p`, then `h theta_v` is not
   injective for some `v`. This applies to every sofic group `Delta`, and to every finite-dimensional representation of `Gamma` over any field.
3. If `k` is finite, then a certain group `L`, made from `Gamma x Z/l` by `t` successive HNN extensions over finite subgroups, is not surjunctive.

**Theorem, part 4.** This part is about the system and not about a given group.

4. A balanced system has a realization in some hyperlinear group if and only if there is `delta > 0` such that for every `eps > 0` there are an `n` and unitary
   representations `rho_v : A -> U(n)`, `v` in `V`, with

   `||rho_v(i_(v,f)(c)) - rho_w(i_(w,f)(c))||_2 <= eps` for `v, w` in `f` and `c` in `Z/l`, and `||rho_v(a) - 1||_2 >= delta` for `a != 0`,

   where `||.||_2` is the normalized Hilbert--Schmidt norm. By part 2 this can never be reached with `eps = 0`.

**Existence.** Balanced systems with `k` finite of characteristic two, together with a realization in a finitely presented group, are constructed in
OpenAI, *A Counterexample to Kaplansky's Direct-Finiteness Conjecture in Characteristic Two* (23 September 2026, not refereed): Proposition 2.3,
Lemma 3.2, Theorem 5.1. There `t/m <= (l+1)^2/2 - 1`, which is less than `l^2`. The theorem above does not use this.

**Credit.** The identities, the packing and part 3 are OpenAI's (Sections 4.1 to 4.4 and 7 of the paper). They are stated there in characteristic two, for the universal group of a system whose incidence graph has girth at
least 12. In that criterion the girth is used only to show that the local groups embed. The version for every `p` that divides `l + 1` is an easy extension made here. That `Gamma` is not sofic follows quickly from the paper, since
HNN extensions over finite subgroups preserve soficity. Added here: `Gamma` is not linear sofic in characteristic `p`, by a direct rank count, and part 4.

The method of the count is not new. Amplification by tensor powers is due to Arzhantseva and Paunescu over `C`, and to Stolz, arXiv:1309.7830, Theorem 3.13, over every field. Adding a trivial summand first, and following the tensor
powers by a random walk, is in Mallahi-Karai and Mohammadi Yekta, arXiv:2112.10111, for the eigenvalues of a single matrix in characteristic zero. Here the walk is on the characters of a finite abelian group.
