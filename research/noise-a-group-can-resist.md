---
rg: 2
id: noise-a-group-can-resist
kind: claim
title: "A cellular automaton can remember a bit against small noise driven by a group action exactly if the action is strongly ergodic; so non-amenable, non-Haagerup and Kazhdan groups are the groups that resist three natural kinds of noise"
---

**Setting.** `G` is a countably infinite group. A *rule* is a cellular automaton `F: A^G → A^G`, `A` finite: `F(x)(g) = f((x(gk))_(k ∈ S))` for a finite set `S`. Let `G` act ergodically on a probability space `(X, μ)` and preserve `μ`. *Noise driven by `X`, of density `ε`*, `0 < ε <= 1`: a sequence of measurable equivariant maps `z_t: X → A^G` such that for every `t` the
set of `ω` with `z_(t+1)(ω)(e) ≠ F(z_t(ω))(e)` has measure at most `ε`. So the noise may be correlated in space and time, and it may know everything, but it has to be stationary, and its randomness is that of `X`.

`F` *remembers a bit against* a class `𝒞` of actions if there are `ε > 0`, two constant configurations `a, b` and a letter set `A_0 ⊂ A` such that for all noise of density `ε` driven by a member of `𝒞` and for all `t`: `z_t(e)` lies in `A_0` with probability at least `2/3` if `z_0 = a`, and with probability at most `1/3` if `z_0 = b`.

**Theorem.** Let `𝒞` consist of a single ergodic action, or let it be a class of ergodic actions closed under countable products with the diagonal action.
1. If every action in `𝒞` is strongly ergodic, then a weighted majority rule on two letters remembers a bit against `𝒞`, with `ε = 1/128`.
2. If some action `X` in `𝒞` is not strongly ergodic, then for every rule and every `ε` there is noise of density `ε` driven by `X` that makes the configuration independent of the start within `5/ε` steps.

**The groups that resist.** For a countably infinite group `G`:

| noise of small density | some rule remembers a bit exactly if |
|---|---|
| computed from independent coins at the elements of `G` (a factor of i.i.d.) | `G` is not amenable |
| driven by mixing actions | `G` does not have the Haagerup property |
| all stationary noise (of density at most `ε` on each ergodic part) | `G` has Kazhdan's property (T) |

Compare noise that is independent in space and time: some automaton with positive rates has two invariant measures exactly if `G` is not locally finite, see `some-automaton-remembers-iff-not-locally-finite`. That is a statement about one suitable noise, not about all noise of small density.

**Finite quotients.** For finite connected Cayley graphs of bounded degree and size tending to infinity, with the adversary of `networks-hold-bits-for-ever-or-lose-one-at-once`: for some `ε, r` all graphs of the sequence hold a bit for more than `5/ε` steps exactly if they form an expander family after finitely many are left out, and then they hold it for ever.

**Known part.** The facts about strong ergodicity are those of Schmidt, of Losert and Rindler, of Connes and Weiss, and of Jolissaint. Percolation has similar tables, with connectivity in place of memory: Benjamini, Lyons, Peres and Schramm for amenability, Glasner and Weiss for (T), Mukherjee and Recke for the Haagerup property and (T)
(https://arxiv.org/abs/2303.17429). For independent noise there are memories on structures that contain regular trees (McCann and Pippenger, https://arxiv.org/abs/0709.0967), on graphs with enough expansion (De Gaspari, https://arxiv.org/abs/2508.06935), and Toom contours over arbitrary countable groups (Swart, Szabó and Toninelli, https://arxiv.org/abs/2501.09660). Abért and Elek compare strong ergodicity and spectral gap for profinite actions (https://arxiv.org/abs/1005.3188). We found no earlier statement of the theorem or of the table in web searches on 16 December 2026.
