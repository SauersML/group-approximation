---
rg: 2
id: noise-a-group-can-resist
kind: claim
title: "A cellular automaton can remember a bit against small noise driven by a group action exactly if the action is strongly ergodic; so non-amenable, non-Haagerup and Kazhdan groups are the groups that resist three natural kinds of noise"
---

**What is meant.** `G` is a countably infinite group; every element carries a cell with a letter from a finite alphabet `A`.
- A *rule* gives all cells new letters at once, the same way everywhere: `F(x)(g) = f((x(gk))_(k ∈ S))` for a finite set `S ⊂ G`.
- *Noise* changes some letters after every step. It may be correlated in space and time and may know everything, but it is stationary, and its randomness comes from an ergodic measure-preserving action of `G` on a probability space `(X, μ)`. Formally, noise of density `ε`, `0 < ε <= 1`, driven by `X` is a sequence of measurable equivariant maps `z_t: X → A^G`
  such that for every `t` the set of `ω` with `z_(t+1)(ω)(e) ≠ F(z_t(ω))(e)` has measure at most `ε`.
- A rule *remembers a bit* against a class of noise if there are `ε > 0`, two constant configurations and a set `A_0` of letters such that, for all noise of the class with density at most `ε` and at all times, the letter at `e` is in `A_0` with probability at least `2/3` after the first start and at most `1/3` after the second.

So the rule is chosen first and has to withstand *all* small noise of the class.

**The groups that resist.**

| noise of small density | some rule remembers a bit exactly if |
|---|---|
| computed from independent coins at the elements of `G` (a factor of i.i.d.) | `G` is not amenable |
| driven by mixing actions | `G` does not have the Haagerup property |
| all stationary noise, of small density on each ergodic part | `G` has Kazhdan's property (T) |

In the last row it is the same to ask for all noise driven by weakly mixing actions. The nearest earlier result for the first row is that of Jonasson and Steif, *Amenability and phase transition in the Ising model* (J. Theoret. Probab. 12 (1999), 549-559): `G` is not amenable exactly if the Ising model on its Cayley graphs has a phase transition at some nonzero field.

**Theorem behind the table.** Let `𝒞` consist of a single ergodic action, or let it be a class of ergodic actions closed under countable products with the diagonal action.
1. If every action in `𝒞` is strongly ergodic, then a weighted majority rule on two letters remembers a bit against `𝒞`. It does so for density `1/128`, and at all times the letter at `e` is right with probability at least `63/64`.
2. If some action `X` in `𝒞` is not strongly ergodic, then for every rule and every `ε` there is noise of density `ε` driven by `X` that makes the whole configuration independent of the start within `5/ε` steps. This also holds for rules that change with time.

So nothing depends on how exactly "remembers" is defined, and a group that resists one of these kinds of noise at all resists it at density `1/128`. In the last row density has to be measured on each ergodic part: with average density, noise can reset one invariant part after the other, over every group.

**Independent noise is a different question.** Some automaton with positive rates has two invariant measures exactly if `G` is not locally finite, see `some-automaton-remembers-iff-not-locally-finite`. That concerns one suitable noise for each group. For one rule against *all* small noise that is independent in space and time we know: no rule if `G` is locally finite; some rule if `G` is not amenable (first
row), has an element of infinite order (Gács), or has a subgroup that maps onto a product of two infinite finitely generated groups, as Grigorchuk's group does (`two-infinite-directions-protect-any-automaton`, `product-quotients-are-enough-for-reliable-computation`). For the other amenable torsion groups that are not locally finite this is open.

**Finite quotients.** For finite connected Cayley graphs of bounded degree and size tending to infinity, with the adversary of `networks-hold-bits-for-ever-or-lose-one-at-once`: for some `ε, r` all graphs of the sequence hold a bit for more than `5/ε` steps exactly if they form an expander family, and then they hold it for ever.

**Known part.** The facts about strong ergodicity are those of Schmidt, of Losert and Rindler, of Connes and Weiss, and of Jolissaint. Percolation has similar tables, with connectivity in place of memory: Benjamini, Lyons, Peres and Schramm for amenability, Glasner and Weiss for (T), Mukherjee and Recke for the Haagerup property and (T)
(https://arxiv.org/abs/2303.17429). For independent noise there are memories on structures that contain regular trees (Pippenger and McCann, https://arxiv.org/abs/0709.0967) and on regular trees and graphs with enough expansion (Ding and Huang, https://arxiv.org/abs/2501.16202; De Gaspari, https://arxiv.org/abs/2508.06935). Swart, Szabó and Toninelli develop Toom contours with an
arbitrary countable group as the lattice (https://arxiv.org/abs/2501.09660). Abért and Elek compare strong ergodicity and spectral gap for profinite actions (https://arxiv.org/abs/1005.3188). We found no earlier statement of the theorem or of the table in web searches on 16 December 2026.
