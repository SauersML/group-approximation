---
rg: 2
id: bernoulli-entropy-or-paradox
kind: claim
title: Over every countably infinite group either an additive entropy gives every Bernoulli shift its base entropy, or some Bernoulli shift has a larger Bernoulli shift as a direct factor
distinct_from:
  bernoulli-isomorphism-collapse-set-is-a-subgroup: that studies the differences of base entropies of isomorphic Bernoulli shifts; this studies direct factors, a weaker relation, and gives an alternative that holds for every group.
  bernoulli-collapse-is-null-or-eventually-total: that is a dichotomy for the set of isomorphic levels; this is Tarski's alternative between a measure of size and a paradox, for actions in place of sets.
  kmp-tarski-theorem-preordered-monoids: that is the theorem on abstract monoids used in the proof; this applies it to actions and identifies the paradox.
  rokhlin-supremum-dichotomy-with-centralized-self-copies: that makes a number, the Rokhlin supremum, zero; item 3 here makes all Bernoulli shifts isomorphic, from a stronger hypothesis.
---
**ESTABLISHED** by [[bernoulli-entropy-or-paradox-proof]].

**The picture.** Independent dice at the elements of a group behave like a free module, and their entropy like its rank. So we look at the
"projective" actions, the direct factors of Bernoulli shifts, and ask when they have a rank.

**Earlier work this page rests on.** This is not a claim of priority.
- *The relation.* L. Bowen and R. Tucker-Drob, https://arxiv.org/abs/1805.03552, define direct factors of actions of countable groups, and the weak Pinsker entropy `h_WP(X)`, the supremum of the base entropies of the Bernoulli shifts that are direct factors of `X`. In their words `G` is paradoxical (see below) if and
  only if `h_WP(B_h) > h` for some finite `h`.
- *In this repository before.* `stable-finiteness-failure-is-algebraic-bernoulli-absorption` (a one-sided inverse over a finite field is the same as an absorbed algebraic factor), `coinduced-finite-subgroup-shifts-add-entropy-to-bernoulli` (finite subgroups count only through their order), and
  `bernoulli-isomorphism-collapse-set-is-a-subgroup`, `bernoulli-collapse-is-null-or-eventually-total` (which base entropies can be isomorphic).
- *Collapse.* P. Burton found the first group over which all nontrivial Bernoulli shifts are isomorphic (`burton-group-has-all-bernoulli-shifts-isomorphic`), and has a monoid of linear bundles with a swindle in the Lean files of that work, and a collapse relative to a common factor (Lemma 7.1 there). Burton has announced an
  article on nonsoficity and paradoxical ergodic theory; its text is not public, and we have not seen it. The use of finite subgroups in 3(b) is B. Seward's, for Rokhlin entropy (https://arxiv.org/abs/1501.03367, Theorem 1.11). R. Malcolm has the entropy form of it for a one-sided inverse (`Legendary`, finding 001, on GitHub).
- *The algebra.* Item 1 is Tarski's theorem, item 2 is the argument of Cuntz for `K_0` of purely infinite simple C*-algebras. The steps "no ghosts, entropic, base entropy is an invariant" copy Cohn's "stably finite, rank condition, invariant basis number" for rings; see also P. Malcolmson, Proc. AMS 80 (1980).
- *Cancellation over the integers:* J.-P. Thouvenot, and T. Austin, https://arxiv.org/abs/1705.00302, Propositions 16.1 and 16.4.
- *Actions under products:* P. Burton, https://arxiv.org/abs/1501.04373, studies the monoid of weak equivalence classes.
- What we did not find in earlier sources: `K(G)`, ghosts, items 1, 2 and 3(a) for actions, and item 5 for a base that is not free and groups without torsion. The search was wide but not complete.

**Setting.** `G` is countably infinite. Actions are probability-measure-preserving on standard probability spaces, up to isomorphism off null sets, and `x` is
the product with the diagonal action. `B_h` is the Bernoulli shift of base entropy `h`; it depends only on `h`
(`bernoulli-shifts-with-equal-base-entropy-are-isomorphic`). `B_0` is the point.

- An action `X` is *projective* if `X x Y = B_h` for some action `Y` and some finite `h`. Classes of projective actions form a commutative monoid `P(G)` under `x`.
- `K(G)` is the Grothendieck group of `P(G)`.
- A *ghost* is a projective action, not a point, with `X x B_h = B_h` for some finite `h`. These are the projective actions, other than the point, whose class in `K(G)` is `0`.
- `G` is *paradoxical* if `B_h = B_h' x Z` for some action `Z` and some finite `h < h'`.

**Theorem.**

1. **Entropy or paradox.** Exactly one of these holds:
   - there is an additive map `v: P(G) -> [0, infinity)` with `v(B_h) = h` for all finite `h`;
   - `G` is paradoxical.
2. **The paradoxical case.** If `G` is paradoxical, then `P(G)` has a smallest ideal. It is a group, isomorphic to `K(G)`, so the elements of `K(G)` are actions. Its neutral element `E` is the
   only projective action with `E x E = E` that has every projective action as a direct factor.
3. **When everything collapses.** Let `h_0(G)` be the infimum of the `h` for which `B_h = B_h' x Z` with some `h' > h` (infinity if there is none).
   - (a) `h_0(G) = 0` if and only if all `B_h` with `0 < h <= infinity` are isomorphic.
   - (b) If `G` is paradoxical and `L` is a countable group with finite subgroups of unbounded order, then `h_0(G x L) = 0`. So over `G x L` all nontrivial Bernoulli shifts are isomorphic.
4. **Overgroups.** If a countable group contains a paradoxical group, it is paradoxical, and `h_0` does not go up.
5. **Without torsion.** Let `G` be paradoxical and `L` any countably infinite group. Let `G x L` act on `Y = {0,1}^L` through `L` alone. Then `Y x B_h = Y x B_k` over `G x L`, as extensions of `Y`, for all
   `0 < h, k <= infinity`. So over the torsion-free group `G x Z`, `G` torsion-free, the 2-shift and the 3-shift become isomorphic when both are multiplied by the same action `Y`.
   This does not show that the shifts themselves are isomorphic: `Y` is not mixing, so it is not a factor of a Bernoulli shift over `G x L`.

**Values.** `K(G) = R` for infinite amenable `G`, by entropy (Ornstein and Weiss). `K = 0` for the groups `G x L` of 3(b), and for every countable group that contains one of them.
We know no other value: for free groups, for example, we know only that `K(G)` contains `R` as a direct summand.

**Status.** The proof was written by an AI and redone by others, also AI. No human has checked it.
