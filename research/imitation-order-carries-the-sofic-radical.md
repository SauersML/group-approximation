---
rg: 2
id: imitation-order-carries-the-sofic-radical
kind: claim
title: Groups are ordered by "G can be imitated with finitely many copies of H"; the best share is multiplicative along chains, and the sofic radical of G must be carried by the sofic radical of H
distinct_from:
  local-approximation-properties-are-decided-by-ec-groups: that is about one approximation property at a time; this compares any two groups with each other.
  relative-soficity-extension-theorem-withdrawn: that records a withdrawn theorem of Ji, Ogle and Ramsey on residually amenable quotients; this uses their notion of relative soficity, not that theorem, and proves what it needs.
  sofic-radical-localizes-bernoulli-deficit-witnesses: that locates witnesses of an entropy deficit in the sofic radical of one group; this maps the sofic radical of one group into that of another.
---

All groups are countable. `Rad(G)` is the smallest normal subgroup of `G` with sofic quotient (the sofic radical).

**Definition.** Let `H` be a group and `n >= 1`. The group `H wr Sym(n)` acts on `n` labelled points: an element `u` has a permutation `s` and labels `h_1, ..., h_n` in `H`, and it is *trivial at `i`* if `s(i) = i` and `h_i = 1`. Let `d(u, v)` be the share of points `i` at which `u^(-1) v` is not trivial. This is the
normalized Hamming distance of two bijections of `n` free `H`-orbits, so it is bi-invariant.

For `0 < c <= 1` say that `G` is **imitated by `H` with share `c`** if for every finite `F` in `G` and every `eps > 0` there are `n` and `phi : G -> H wr Sym(n)` with `d(phi(g) phi(h), phi(gh)) <= eps` for `g, h` in `F` and `d(phi(g), 1) >= c - eps` for `1 != g` in `F`. Let `c(G|H)` be the largest such `c`, and `0` if there is none. Write

- `G <= H` (**G is below H**) if `c(G|H) > 0`,
- `G <=_1 H` (**G is below H in one piece**) if `c(G|H) = 1`.

For `H = 1` both say that `G` is sofic. Two groups have the same **degree** if each is below the other.

In pictures, for finitely generated `G`: `G <=_1 H` means that for every radius there are graphs with a free action of `H` with finitely many orbits, in which almost every point has the same labelled ball as the Cayley graph of `G`.

**Theorem 1 (the order).**
1. `c(G|K) >= c(G|H) c(H|K)`. So both relations are transitive, and `-log c(G|H)`, with values in `[0, infinity]`, satisfies the triangle inequality.
2. If `G` is a subgroup of `H`, or if every finite piece of the multiplication table of `G` occurs in `H`, then `c(G|H) = 1`.
3. If `H` is sofic, then `c(G|H)` is `1` if `G` is sofic and `0` if not. So the sofic groups form the lowest degree.
4. If `M` is a co-amenable subgroup of `G` (for example normal with amenable quotient, or of finite index), then `c(G|M) = c(M|G) = 1`.
5. For the relation `<=`, the direct product `G x H` is the least upper bound of `G` and `H`.

**Theorem 2 (labels carry the radical).** Suppose that `G` is imitated by `H` with share `c > 0`. Then for every finite `F` in `Rad(G)` and every `eps > 0` there is a random map `f : F u FF -> Rad(H)`, with finitely many values, such that always `f(g) f(h) = f(gh)` for `g, h` in `F`, and `f(g) != 1` with probability at least `c - eps` for every
`g != 1` in `F`. In particular:

1. If `G <=_1 H`, then every finite piece of the multiplication table of `Rad(G)` occurs in `Rad(H)`; that is, `Rad(G)` embeds in an ultrapower of `Rad(H)`.
2. If `G <= H`, then every `g != 1` in `Rad(G)` survives in some homomorphism from `Rad(G)` to an ultrapower of `Rad(H)`. So every law and every quasi-identity of `Rad(H)` holds in `Rad(G)`. For example, if `Rad(H)` is abelian, torsion-free, or of exponent dividing `n`, then so is `Rad(G)`.
3. If `G` is simple and not sofic, then `G <= H` if and only if `G <=_1 H` if and only if `G` embeds in an ultrapower of `H`. If moreover `G` is finitely presented, this holds if and only if `G` is isomorphic to a subgroup of `H`.

**What is known.**
- *The relation `<=_1` is in print.* It is equivalent to "`G` is relatively sofic with respect to `H`" in R. Ji, C. Ogle and B. Ramsey, *Relative amenability and relative soficity*, arXiv:1807.07600v3, Definition 2.3 (the equivalence is checked in the review of this claim). They also prove for it transitivity (Theorem 2.6), that sofic labels give sofic groups
  (Theorem 2.7), and the case of co-amenable subgroups (Proposition 3.4). They withdrew the paper because of an error in the proof of Theorem 3.15, on residually amenable quotients. The results listed here do not use that theorem, and Theorem 1 proves them again.
- *The metric* is the one of Holt and Rees, arXiv:1601.01836, Section 5, for the discrete metric on `H`; see also Brude and Sasyk, arXiv:2004.05735, formula (3.1). Approximation by a metric family with a constant `c` is Definition 3.1 of Alekseev and Bradford, arXiv:2601.18742. The induction over Folner sets goes back to Elek and Szabo.
- *Not found in print:* the share `c(G|H)` for a fixed `H` and its product rule, the weak relation `<=` and its least upper bounds, and Theorem 2. Searches of the web and of this repository on 2026-12-16; the queries are in the review. This is not a claim of priority.
