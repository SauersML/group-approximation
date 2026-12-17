---
rg: 2
id: stable-finiteness-failure-gives-bernoulli-paradox
kind: claim
title: If ST = 1 and TS != 1 for matrices over F[G], F a finite field, then large Bernoulli shifts over G are direct factors of each other, and over G x (C_2 wr Z) all nontrivial ones are isomorphic
distinct_from:
  stable-finiteness-failure-is-algebraic-bernoulli-absorption: that makes a Bernoulli shift absorb an algebraic factor, which is not Bernoulli; this extracts a coin from that factor beside an arbitrarily cheap second coin, so that Bernoulli shifts of different entropy enter.
  burton-group-has-all-bernoulli-shifts-isomorphic: that is Burton's theorem for one group N, from a splitting with finite subgroups; this needs only a failure of stable finiteness over some finite field, and covers torsion-free groups G.
  tester-host-has-zero-rokhlin-entropy: that computes the Rokhlin entropy of these shifts; this gives isomorphisms and direct factors.
  simple-ring-stably-finite-iff-unit-not-paradoxical: that is the algebra behind the proof, for simple rings; here it is used for the ring of a measured orbit relation, and carried back to actions of G.
---
**ESTABLISHED** by [[stable-finiteness-failure-gives-bernoulli-paradox-proof]].

**The printed question.** B. Seward, *Bernoulli shifts with bases of equal entropy are isomorphic* (2018, https://arxiv.org/abs/1805.08279), introduction: "if non-sofic countable groups `G` exist, then it
is still unknown whether `(2^G, u_2^G)` and `(3^G, u_3^G)` are isomorphic." P. Burton (October and November 2026, `burton-group-has-all-bernoulli-shifts-isomorphic`) answered it with one group and its overgroups, built on OpenAI's group of
23 September 2026; the theorem below answers it for every group `G x (C_2 wr Z)` where `F[G]` is not stably finite, and such `G`, even torsion-free and hyperbolic, exist for every prime by N. Mghirbi and S. Douglas
(November 2026, https://arxiv.org/abs/2611.04599).

**Theorem.** Let `G` be a countable group, `F` a finite field, and `S, T` in `M_n(F[G])` with `ST = 1` and `TS != 1`. Write `B_h` for the Bernoulli shift of base entropy `h`.

1. For every `h > n log|F|` and every finite `k`, `B_k` is a direct factor of `B_h`: there is an action `W` with `B_h = B_k x W`. So any two Bernoulli shifts of finite entropy above `n log|F|` are direct
   factors of each other.
2. No additive map from the direct factors of Bernoulli shifts over `G` to `[0, infinity)` gives every `B_h` the value `h`.
3. Let `L` be a countable group with finite subgroups of unbounded order, for example `C_2 wr Z`. Over `G x L`, and over every countable group that contains it, all nontrivial Bernoulli shifts are isomorphic, whatever
   their base entropies, infinity included.

**For a stranger.** Take a group in which some linear rule can be undone in one order but not in the other. Then over this group a large system of independent dice contains, as an independent part, systems of dice
with as much information as you like. Over the integers, and over every group with finite pictures (sofic), this is impossible.

**The idea.** `q = 1 - TS` is a nonzero idempotent, and the full shift is itself times `X = q F[G]^n`, read as configurations. Over `F[G]` the piece `X` contains no fair die, because the
augmentation sends `q` to 0. But put a second, arbitrarily cheap random coin `Y` beside it. The ring of the orbit relation of `Y` is simple, so `q` generates it as
an ideal. This means that several copies of `X` beside `Y` contain a full fair die at every point. The die is worth more than `Y`.

**What is not decided.** Over `G` itself, for example over a torsion-free `G`, we do not know whether the 2-shift and the 3-shift are isomorphic
(`a-ghost-makes-all-bernoulli-shifts-isomorphic`).

**Credit.** The absorption `B = B x X` and its converse: `stable-finiteness-failure-is-algebraic-bernoulli-absorption`. Burton's text and Lean files use bundles over a free action in the same way. The algebraic core, a full idempotent in a simple
ring, is Malcolmson's (Proc. Amer. Math. Soc. 80, 1980): for simple rings stable finiteness and Cohn's rank condition coincide. For Rokhlin entropy in place of isomorphism, item 3 is Seward's
Theorem 1.11 (https://arxiv.org/abs/1501.03367); see also R. Malcolm, https://github.com/LmeowLaunchpad/Legendary, finding 001 (October 2026). We found no earlier source for items 1 and 2, or for item 3 in this generality.

**Status.** The proof was written by an AI and redone line by line by two others, also AI. No human has checked it. The existence of the groups is taken from the source named above.
