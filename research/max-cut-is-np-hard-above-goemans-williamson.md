---
rg: 2
id: max-cut-is-np-hard-above-goemans-williamson
kind: claim
title: "For every fixed factor above the Goemans--Williamson constant 0.878567... it is NP-hard to approximate Max-Cut, also on simple unweighted graphs (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A Direct Proof of Optimal Max-Cut Hardness*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-Direct-Proof-of-Optimal-Max-Cut-Hardness-September-23-2026/paper.pdf), 23 September 2026, Theorems 1.1 and 1.2.

**Statement.** Let `α_GW` be the minimum of `2 arccos(ρ) / (π (1 - ρ))` over `-1 <= ρ < 1`, which is `0.878567...`. For every fixed `α` with `α_GW < α <= 1` it is NP-hard to approximate the largest number of edges in a cut within the factor `α`, also for simple unweighted graphs. More precisely (Theorem 1.2): let `t` be rational in `(0, 1)`, `B(t) = (2/π) arcsin t` and
`0 < ε < (t - B(t))/4`. For graphs with a rational probability distribution on the edges it is NP-hard to tell those with a cut of weight at least `(1 + t)/2 - ε` from those in which every cut has weight at most `(1 + B(t))/2 + ε`.

**The question it answers.** Whether the algorithm of Goemans and Williamson, whose expected ratio comes as close to `α_GW` as one likes, is optimal. NP-hardness was known for ratios above `16/17` (Håstad, with gadgets of Trevisan, Sorkin, Sudan and Williamson). Under the Unique Games Conjecture the optimality was known (Khot, Kindler, Mossel and O'Donnell, with the theorem of Mossel, O'Donnell and Oleszkiewicz).

**What it gives us.** Together with `unique-games-conjecture`, now a theorem, the older conditional proof gives the same threshold. The proof here does not use that theorem: it starts from the published theorem on 2-to-1 games with imperfect completeness (compare `two-to-two-games-theorem`). No page of ours uses the theorem yet.

**What it leaves open.** The theorem is about the worst-case ratio. The full curve that relates the best cut to the cut that can be found in polynomial time is not part of it; O'Donnell and Wu determined this curve under the Unique Games Conjecture, so together with `unique-games-conjecture` it is known as well.
