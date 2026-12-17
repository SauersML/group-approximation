---
rg: 2
id: noisy-channels-over-groups-follow-rokhlin-entropy
kind: claim
title: "Over every countably infinite group a free ergodic source passes a noisy channel if its Rokhlin entropy is below the capacity, and only if it is not above; so Shannon's theorem holds over a group exactly if its Rokhlin supremum is infinite"
---

**Credits.** This theorem rests on B. Seward's Rokhlin entropy and his formula `min(H, s(G))` for independent letters ([arXiv:1405.3604](https://arxiv.org/abs/1405.3604), [1501.03367](https://arxiv.org/abs/1501.03367), [1602.06680](https://arxiv.org/abs/1602.06680)). The simulation of the channel with shared dice is the reverse Shannon theorem of C. Bennett, P. Shor, J. Smolin and A. Thapliyal ([arXiv:quant-ph/0106052](https://arxiv.org/abs/quant-ph/0106052)). Groups with finite `s(G)` are due to OpenAI (2026) and to Mghirbi and Douglas ([arXiv:2611.04599](https://arxiv.org/abs/2611.04599)), and the collapse of all Bernoulli shifts over one group to P. Burton. Over the integers the theorem is Shannon's.

**Status, 2026-12-16.** Proved in `noisy-channels-over-groups-follow-rokhlin-entropy-proof`. AI proof, AI review of the proof of Theorem 2.1 and Corollary 2.2, no human expert. The search for earlier work is not finished.

**In one sentence.** Put a sender and a receiver at every element of a group and let all of them follow one rule; then what counts for a noisy channel is how far the source can be compressed by such a rule, over every group, and over some groups everything can be compressed to nothing.

## Definitions and statement

Let `G` be a countably infinite group. A **source** is a `G`-invariant random field `M = (M(g))`, `g` in `G`, on a finite alphabet `A`. A **channel** `W` has finite alphabets and capacity `C`; it is used once at every site `g`, independently.
A **code** consists of two measurable equivariant maps: the input `X` is a function of `M`, and the guess `M'` is a function of the output `Y`. So all sites follow the same rule. **Dice** are independent, identically distributed variables at the sites, independent of `M`.
A code *with dice* may use them, at the sender, at the receiver, or known to both; we shall see that this makes no difference. `M` **passes** `W` if for every `ε > 0` there is a code with `P(M'(1) != M(1)) < ε`. One may then take
local rules, in which each site looks at finitely many others.

`R(M)` is the Rokhlin entropy: the infimum of `H(P)` over the partitions `P` that generate `M` under `G`. It is the best rate at which `M` can be compressed without loss by an equivariant rule. `R(M | K)` is the same when `K` is known: the infimum of `H(P | K)` over the `P` that generate
`M` together with `K`. Following Seward, `s(G)` in `[0, oo]` is the supremum of the finite values of `R` on free ergodic actions of `G`. All logarithms have base 2.

**Theorem 2.1.** *Let `M` be a free ergodic source on a finite alphabet. If `R(M) < C`, then `M` passes `W`, without dice. If `M` passes `W`, even with dice that both ends know, then `R(M) <= C`.*

So a source passes if it can be compressed below capacity. This separation of source and channel is true over every group. For independent letters of entropy `H < oo`, Seward proved `R(M) = min(H, s(G))` (1501.03367, Theorem 1.10). This gives

**Corollary 2.2.** *An independent source of entropy `H`, `0 < H <= oo`, on a finite or countable alphabet, passes `W` if `min(H, s(G)) < C`, and only if `min(H, s(G)) <= C`. Hence Shannon's theorem holds over `G` if and only if `s(G) = oo`. If `s(G) < oo`, every independent source passes
every channel with `C > s(G)`.*

So the infinite Shannon groups, those with `s(G) = oo`, are exactly the infinite groups with a limit for codes that follow a rule. It is not known whether `0 < s(G) < oo` is possible (Seward). If not, then over each group either Shannon's theorem holds, or no channel has a limit except pure noise.

## Groups with and without a limit

This section repeats what is known or follows from the sources named; it was not part of the review.

*Sofic groups are Shannon groups* (Bowen; Kerr-Li; Seward). For readers of information theory here is the converse in one paragraph. Take a local code with error `ε` and a finite set `V` on which `G` almost acts. Put independent messages on `V`, encode by the local rule, use the channel `|V|` times, and decode by the local rule. At almost
all points the picture is the one in `G`, so the average error is at most `2ε`. This is an ordinary code of length `|V|`. By Fano's inequality `|V| H <= |V| C + |V|(h(2ε) + 2ε log|A|)`. So `H <= C`. Shannon's converse is a statement about finite pictures. That is why it can fail when there are none.

*Groups without a limit.* Let `F` be a finite field and `ab = 1`, `ba != 1` in the group ring `F[G]`. Then `x -> xa` is an injective and not surjective cellular automaton on `F^G`, and Seward's argument for Gottschalk's problem (1501.03367, Corollary 4.1) gives `s(G) < log|F|`. Such groups exist: OpenAI (2026) in characteristic 2,
Mghirbi and Douglas (arXiv:2611.04599) in every characteristic, torsion-free and hyperbolic. If `s(G) < oo` and `P` has arbitrarily large finite subgroups, then `s(G x P) = 0` (Seward, 1501.03367, Theorem 1.11; for `P = C_2 wr Z` see also Burton). So over `G x (C_2 wr Z)` a channel that flips one bit per site with probability 0.49 carries a million
bits per site, with an error as small as one likes.

## What was known

Over `Z` Theorem 2.1 is due to Shannon, and for stationary codes to Gray and Ornstein (1976), Gray, Ornstein and Dobrushin (1980) and Kieffer (1980, 1981). Steps 1 and 2 of 2.2 are the "reverse Shannon theorem" of Bennett, Shor, Smolin and Thapliyal (arXiv:quant-ph/0106052), here in an equivariant form. The formula for `R(M)`, the value
of dice and subadditivity are Seward's. A different question, how to keep one bit in a noisy cellular automaton on a tree, was studied by McCann and Pippenger (arXiv:0709.0967). We found no paper on channels over groups. We could not see Kieffer's thesis (Illinois, 1970), whose title suggests a coding theorem over amenable groups.

## Links

- `rokhlin-maximality-is-an-exact-pigeonhole-principle`: the same condition, `s(G) = oo`, as a pigeonhole principle for one local rule without noise.
- `ghosts-bound-the-rokhlin-supremum`: an action that disappears in a Bernoulli shift makes `s(G)` finite, so Shannon's theorem fails.
- `seward-per-group-rokhlin-entropy-of-bernoulli-shifts`: the formula `min(H, s(G))`.
- `notes/new-branches/entropy-or-paradox.md`: the map of the question.

## What is not claimed

- *Error exactly 0.* If `G` has an element of infinite order, codes of infinite memory should give `M' = M` almost surely for independent sources with `R(M) < C`, by using the code of Gray, Ornstein and Dobrushin on every coset of a cyclic subgroup. This was not reviewed in full and is not part of the theorem.
- Whether a source passes if `R(M) = C` is not decided in general.
- Whether `0 < s(G) < oo` is possible is Seward's question; nothing is said about it.
