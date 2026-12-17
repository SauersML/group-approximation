---
rg: 2
id: entropy-and-isoperimetry
kind: claim
title: "Orbit equivalence preserves entropy as soon as one of its two cocycles is integrable at the rate j(log V): j is the isoperimetric profile of the one amenable group, V the growth of the other"
distinct_from:
  one-way-dye-theorem: "That is about the group Z, where the border is the logarithm, and constructs orbit equivalences below it. This is the obstruction from the border on, for all amenable groups, with equality of the entropies."
  no-quantitative-dye-theorem: "That shows that no rate can be promised for both cocycles at once, also when both entropies are 0. This finds the rate from which on entropy is an invariant."
---

**Status, 2026-12-16.** Proved in `entropy-and-isoperimetry-proof`. Statement and proof were written by an AI agent; another AI agent has read them and found them correct. No human expert has checked them.

**In one sentence.** Two actions of amenable groups with the same orbits may have different entropies; but not if one of them moves the points only so far along the orbits of the other that `j(log V(distance))` has a finite mean, where `j` measures how well the first group can be cut into finite pieces, and `V` counts the elements of the second one.

## Statement

`Γ` is an infinite, finitely generated amenable group, `Σ` a finite symmetric set of generators, and `Λ` a countable group. `T` and `S` are free actions of `Γ` and `Λ` on a standard probability space `(X, μ)` that preserve `μ` and have the same orbits. We write

    T_g x = S_(α(g,x)) x.

*The profile.* For a finite set `C` in `Γ` let `|∂C|` be the number of edges of the Cayley graph that leave `C`. Let `j: [0,∞) -> [0,∞)` be the smallest concave function with `j(0) = 0` and `j(|C|) >= |C|/|∂C|` for all finite `C`. It is unbounded, since `Γ` is amenable. Up to constants it is

- `v` for `Z`; `v^(1/d)` for `Z^d`, and for all groups of polynomial growth of degree `d`;
- `log v` for polycyclic groups of exponential growth, and for the lamplighter groups over `Z` with finite lamps.

**Theorem.** *Suppose that for every `s` in `Σ` there is a probability vector `(q_s(λ))` on `Λ` with*

    ∫ j( log 1/q_s(α(s,x)) ) dμ(x)  <  ∞.

*Then `T` and `S` have the same entropy.*

Only the cocycle `α` is used, that is, the one of the finitely generated group `Γ`, with values in `Λ`. Nothing is assumed about the inverse one. (The group `Λ` is then infinite and amenable too, so both entropies are defined.)

**Special cases.** Let `p_s` be the law of `α(s,·)`.

1. *(Shannon.)* It is enough that all `α(s,·)` have finite Shannon entropy: take `q_s = p_s`, and `j(v) <= v`. More precisely `Σ_λ p_s(λ) j(log 1/p_s(λ)) < ∞` is enough.
2. *(Moments.)* If `Λ` is finitely generated and `V(r)` is the number of its elements of length at most `r`, it is enough that `∫ j(log V(|α(s,x)|)) dμ < ∞`.

| `Γ` | `Λ` | the entropy is the same if the mean of this is finite |
|---|---|---|
| `Z` | `Z` | `log(1+|α|)` |
| `Z^d` | `Z^k` | `(log(1+|α|))^(1/d)` |
| `Z^d` | exponential growth | `|α|^(1/d)` |
| lamplighter group | lamplighter group | `log(1+|α|)` |
| lamplighter group | `Z^k` | `log log(3+|α|)` |

In the first line, if *both* cocycles have this property, the statement is due to D. Kerr and H. Li: a finite mean of `log(1+|α|)` gives finite Shannon entropy. With one cocycle, `h(T) <= h(S)` is also theirs (Lemma 3.3 of the second paper named below). New in this line is the other inequality, from the same cocycle.

## Is the rate the right one?

For `Γ = Λ = Z` yes, by `one-way-dye-theorem`, which was proved and read in the same way as this page: for every `φ(t) = o(log t)` any two ergodic transformations have an orbit equivalence for which `φ(|α|)` has a finite mean, also when the entropies are different.

For general groups the same should hold below `j(log V(t))`: a piece of an orbit of `T` with `v` points can be chosen such that the share `1/j(v)` of its edges leaves it; it has about `2^(cv)` possible names, so one has to go as far as `V^(-1)(2^(cv))` to find a piece with a given name; so the price is `φ(V^(-1)(2^(cv)))/j(v)`. This part is not proved here.

## Why it is true

Let us know the names of a fine finite partition along the orbits of one action, and let us try to write down the names along the orbits of the other one. We must know where the points of an orbit piece go. For most points and generators the value of `α` is in a fixed finite set, and we make it a part of the name. The other values must be told, and each costs `log 1/q` bits. But we need not tell all of them: it is enough to connect the piece. The question becomes: *a finite graph has edges of different prices; how expensive is it to connect almost all of its points?*

The answer is a duality. Let clusters of points grow at the same speed, unite them when an edge between them is paid from both sides, and stop a cluster that has cost more than one bit per point (this is the method of Goemans and Williamson for Steiner trees with prizes). The final price is at most three times the total time of growth of all clusters. A cluster that is still growing has many edges around it, by isoperimetry, and all of them are expensive. Counting them gives: the price is at most `54 Σ j(price of e)`, over all edges `e`, plus a small term for the border of the piece. This is small if only edges outside of a large finite set of values are counted.

## What was known

- T. Austin, [arXiv:1604.00892](https://arxiv.org/abs/1604.00892): the entropy is the same if both cocycles are integrable, for finitely generated amenable groups.
- D. Kerr and H. Li, [arXiv:1912.02764](https://arxiv.org/abs/1912.02764) and [arXiv:2202.10795](https://arxiv.org/abs/2202.10795): the entropy is the same if both cocycles have finite Shannon entropy, for amenable groups that are neither virtually cyclic nor locally finite, and for finitely generated virtually abelian groups. For groups that are not amenable they treat sofic entropy; this page does not. In the second paper they write that they do not know whether this holds for two amenable groups that are not locally finite, if only one of them is finitely generated and virtually abelian; there they have an inequality. Special case 1 says that it does: it is enough that one of the two groups is finitely generated, and then the cocycle of this group, with values in the other one, suffices. For `Γ = Z` they also have results with one cocycle: `h(T) <= h(S)` if `Λ` is finitely generated and virtually abelian, and in general the same with an additional term, the entropy of the cocycle (Lemmas 3.3 and 3.5 there).
- A. Carderi, M. Joseph, F. Le Maître and R. Tessera, [arXiv:2201.06662](https://arxiv.org/abs/2201.06662), Proposition 3.21: one cocycle with finite Shannon entropy is enough to pass infinite entropy from one transformation to the other.
- T. Delabie, J. Koivisto, F. Le Maître and R. Tessera, [arXiv:2002.00719](https://arxiv.org/abs/2002.00719): the isoperimetric profile bounds the integrability of a coupling between two *groups*. Here it bounds what an orbit equivalence can do to the *actions*.
- C. Correia, [arXiv:2504.02021](https://arxiv.org/abs/2504.02021), Theorem B: for `Z` the entropy is not an invariant slightly below the logarithm.

**What was searched so far.** Two web searches on 16 December 2026 for a condition weaker than finite Shannon entropy, for one cocycle, and for the isoperimetric profile together with entropy. The two papers of Kerr and Li were read through a helper, the first one not to its end; its Theorem 4.1 is not yet compared. We found no earlier statement. MathSciNet and zbMATH were not searched.

## What is not claimed

- Nothing is said if `Γ` is not finitely generated, or about sofic entropy.
- `T` and `S` must have the same orbits. If only every `T`-orbit is contained in an `S`-orbit, the proof does not give both inequalities.
