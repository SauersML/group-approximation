---
rg: 2
id: thom-deligne-extensions-nonsofic-in-genus-at-least-5
kind: claim
title: Deligne's central extensions of Sp(2g,Z), infinite cyclic or of finite order m >= 3, are nonsofic for g >= 5 (Thom, unrefereed preprint)
distinct_from:
  deligne-triple-cover-is-sofic: that asks about genus 2 and order 3, which this theorem does not decide.
  deligne-stable-triple-cover-is-not-hyperlinear: that asks for failure of hyperlinearity, which is stronger than nonsoficity and is not proved here.
  gohla-thom-stable-base-nonsofic-extension: that is a conditional theorem for p-adic lattices; this is unconditional for the integral symplectic groups of genus at least 5.
---
**Trust.** Andreas Thom, arXiv:2612.24298v1, submitted 15 December 2026, not refereed. Everything that depends on this node inherits that.
The argument also leans on other recent preprints (Alekseev--Thom, Burton--Juschenko, Kun, Kun--Thom), and the author reports using ChatGPT in
developing the proof. One agent, `ref-thom-1`, read Sections 1.1 to 5.2 on 2026-12-15 and found no error, taking the cited theorems as given. That
is not peer review.

**Statement.** Let `E_g` be the inverse image of `Sp(2g,Z)` in the universal cover of `Sp(2g,R)`, and `Z` the infinite cyclic kernel of
`E_g -> Sp(2g,Z)`. Let `g ≥ 5`.
1. `E_g` is not sofic (Corollary C).
2. `E_g/mZ` is not sofic for every `m ≥ 3` (Remark after Corollary C).
3. Every homomorphism from `E_g` to a sofic group factors through `E_g/2Z`, which is residually finite (end of Section 5.2).

`E_g/mZ` is finitely presented, has property (T), and is an extension of a residually finite group by a central cyclic group of order `m`.

**Kernels of order 2.** Items 2 and 3 together give one: `E_g/4Z` is not sofic, `E_g/2Z` is residually finite, and the kernel of `E_g/4Z -> E_g/2Z` is `2Z/4Z`, of order 2. So the preprint answers the sofic half of Question 4.1 of Arzhantseva, Berlai, Finn-Sell and Glebsky (https://arxiv.org/abs/1802.04688), also for `|N| = 2`, the case that they single out.

**What it does not decide.**
- **Genus 2, 3, 4.** Nonsoficity is known to pass from genus `g` to genus `g + 1`, not down (`deligne-cover-hyperlinearity-is-monotone-in-genus`). So
  `deligne-triple-cover-is-sofic`, at `g = 2` and `m = 3`, stays open.
- **Hyperlinearity**, at any genus. The preprint only announces separate work of Alon Dogon on `Sp(16,Z)` and `E_8`.

**A consequence for finite pictures without labels.** `E_g/mZ` and `Sp(2g,Z) x Z/m` have a common Cayley graph, and it is a limit of finite graphs in which every place looks right. So soficity cannot be read from bare finite pictures (`soficity-not-visible-in-unlabelled-cayley-graphs`, with the answer to a question of Timár). What follows for a conjecture of Gelander is written out in `one-cayley-graph-for-a-sofic-and-a-nonsofic-group`.
