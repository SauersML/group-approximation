---
rg: 2
id: no-quantitative-ornstein-weiss-theorem
kind: claim
title: "There is no quantitative Ornstein-Weiss theorem: for every infinite finitely generated amenable group G, every free ergodic action S and every φ that tends to infinity, some free ergodic action of G with entropy 0 is not φ-integrably orbit equivalent to S"
distinct_from:
  no-quantitative-dye-theorem: "That is the case of the group Z with any odometer as the second action, by a direct construction. This is for all infinite finitely generated amenable groups and every second action; it is derived from one pair of Z-actions by two short lemmas."
  one-transformation-far-from-all-finite-rank: "That finds one transformation that is far from all transformations of finite rank at once, for the group Z. This finds, for each single action of any amenable group, an action far from it."
---

**Status, 2026-12-16.** Proved in `no-quantitative-ornstein-weiss-theorem-proof`. Statement and proof were written by an AI agent and read by three others, the first two independently of each other; the third reading, of 17 December 2026, is `research-reviews/no-quantitative-ornstein-weiss-theorem-second-reading.md`. No human expert has checked them. No earlier answer was found.

**In one sentence.** By the theorem of Ornstein and Weiss any two free ergodic actions of an infinite amenable group have the same orbits after an isomorphism of the spaces; but there is no bound, however weak, on how far points must be moved along the orbits that holds for all pairs. This is so for every such group, and also if one of the two actions is given.

**Whose question this is.** T. Delabie, J. Koivisto, F. Le Maître and R. Tessera, *Quantitative measure equivalence between amenable groups*, Ann. H. Lebesgue 5 (2022), [arXiv:2002.00719](https://arxiv.org/abs/2002.00719), Question 1.5 of the arXiv text, Question 1.12 in the journal: *"Let Γ be an amenable finitely generated group. Does there exist a single unbounded increasing function φ such that any two free measure-preserving ergodic actions of Γ are φ orbit equivalent?"* We read this as a condition on both cocycles, as in Section 4.6 of the same paper, "Can there be a quantitative version of the Ornstein-Weiss theorem?". An unbounded increasing `φ` tends to infinity, so Theorem A answers this question in full. For `Γ = Z` it is also Question 40 in the thesis of C. Correia (Université Paris Cité, 2025); there `φ` is only asked to be unbounded, and we prove it for `φ(t) -> ∞`. The pattern of the blocks in the construction is due to J. Feldman (1976); see `no-quantitative-dye-theorem`.

## Statement

All actions preserve a probability measure on a standard space without atoms. All groups are finitely generated, and `|g|` is the word length. Let `T` and `S` be free ergodic actions of groups `G` and `Λ`. An *orbit equivalence* is an isomorphism of the spaces that maps orbits onto orbits. After it we have two actions on one space with the same orbits, and two cocycles:

    T_g x = S_(α(g,x)) x,        S_h x = T_(β(h,x)) x        (g in G, h in Λ).

For `φ: [0,∞) -> [0,∞)` we call `S` and `T` *`φ`-integrably orbit equivalent* if there is an orbit equivalence and a constant `C` such that `∫ φ(|α(g,x)|/C) dμ` and `∫ φ(|β(h,x)|/C) dμ` are finite for all generators `g` and `h`. **Both** cocycles count.

**Theorem A.** *Let `G` be an infinite amenable group, `S` a free ergodic action of a group `Λ`, and `φ(t) -> ∞` for `t -> ∞`. There is a free ergodic action of `G` with entropy 0 that is not `φ`-integrably orbit equivalent to `S`.*

The case `Λ = G` answers the question: *no, for every infinite `G`.* All of it is hidden in one pair of `Z`-actions.

**Theorem B.** *Let `φ` be nondecreasing and unbounded, and let `R` be the dyadic odometer, the translation by 1 on the inverse limit of the groups `Z/2^n`. Then `R` has an ergodic extension `T` with entropy 0 that is not `φ`-integrably orbit equivalent to `R`.*

For countably many functions `φ_n -> ∞` one action serves all of them: there is a nondecreasing unbounded `φ` with `φ <= φ_n + n` for all `n`.

## Two tools that can be used elsewhere

- **Loss lemma.** If `T ~ S` with rate `φ` and `S ~ R` with rate `ψ`, then `T ~ R` with a rate `ω` that depends only on `φ`, `ψ` and the group that acts in the middle, not on the actions. So "for every `S` and every `φ` there is a bad `T`" follows from the case of one single `S`.
- **Lifting lemma.** Let a `Z`-action `R` and an action `σ` of `G` have the same orbits. Then `σ` lifts to every ergodic extension `T` of `R`, through the same cocycle: the lift has the orbits of `T`, and the two cocycles have the same distributions as before. So a bad extension `T` of `R` gives a bad action of `G`, without any tilings of `G`.

## Why it is true

Theorem B is proved as `no-quantitative-dye-theorem`: `T` is built from many types of blocks that differ only in the length of their runs; the lengths are chosen after `φ`; two large tiles in different types look different at most places, and in an odometer all large tiles look alike.

For Theorem A fix one action `σ` of `G` with entropy 0 and the orbits of `R`, *before* `T` is chosen. If every action of `G` with entropy 0 were `φ`-integrably orbit equivalent to `S`, then every extension `T` of `R` with entropy 0 would be linked to `R` by the chain

    T  ~  lift of σ  ~  S  ~  σ  ~  R

in which the rates are the same for all `T`. By the loss lemma one rate would serve all `T`, against Theorem B.

## What was known

- D. Ornstein and B. Weiss (1980), with A. Connes, J. Feldman and B. Weiss (1981), after H. Dye (1959) for `Z`: any two free ergodic actions of infinite amenable groups are orbit equivalent. For each single pair there is some unbounded `φ` that works (Proposition 4.24 in 2002.00719).
- Corollary 5 in 2002.00719 is about pairs of *groups*: for every amenable `Λ` and every increasing unbounded `φ` there is an amenable group without a `φ`-integrable measure equivalence coupling to `Λ`. There the groups change; here the group is fixed.
- For transformations A. M. Vershik stated in 1973 that no order of growth serves all pairs, for one cocycle and another kind of bound, which a slow `φ` does not give (*Four definitions of the scale of an automorphism*, Funct. Anal. Appl. 7 (1973), 169-181, Proposition 4.2.1; we found no printed proof). See `no-quantitative-dye-theorem`. Section 5 of Vershik's paper remarks that its constructions extend to the countable groups that allow a uniform approximation.
- *The loss lemma* is close to Proposition 2.26 in 2002.00719, a composition rule for couplings of groups, with `φ∘ψ` for concave functions. There the two spaces are independent of each other; in the loss lemma both cocycles live on one space. The plan, to compose with one fixed coupling and to contradict a theorem about `Z`, is also that of their Corollary 5.
- *The lifting lemma* for `Z` is in C. Correia and S. Petrakos, [arXiv:2609.24820](https://arxiv.org/abs/2609.24820), proof of Theorem B in Section 4.
- For `Z` and `φ(t) >= c log(1+t)` a `φ`-integrable orbit equivalence preserves the entropy (D. Kerr and H. Li, [arXiv:2202.10795](https://arxiv.org/abs/2202.10795); see A. Carderi, M. Joseph, F. Le Maître and R. Tessera, [arXiv:2201.06662](https://arxiv.org/abs/2201.06662)). So the content is in slower functions, and in entropy 0.
- In the other direction, for every sublinear `φ` any two transformations of rank one are `φ`-integrably orbit equivalent (C. Correia and S. Petrakos, [arXiv:2609.24820](https://arxiv.org/abs/2609.24820); for odometers P. Naryshkin and S. Petrakos, [arXiv:2510.16749](https://arxiv.org/abs/2510.16749)).
- D. Rudolph and B. Weiss ([arXiv:math/0005304](https://arxiv.org/abs/math/0005304)) lift an action in the same way in their Section 2, for direct products.

**What was searched so far.** The web, DataCite's records of arXiv papers, and zbMATH Open, on 16 December 2026. We found no earlier answer. On 17 December 2026 two of arXiv's own listings and four more web searches were added, again without an earlier answer. MathSciNet was not searched.

## What is not claimed

- Nothing is said about functions that are unbounded but do not tend to infinity, or about groups that are not finitely generated.
- If only one of the two cocycles has to be `φ`-integrable, the proof says nothing. For `Z` a rate exists in this case, exactly below the logarithm: `one-way-dye-theorem`.
- For one fixed pair of actions there is always some `φ`.
