---
rg: 2
id: lamplighter-towers-are-rigid
kind: claim
title: Towers of lamplighters A_1 wr (A_2 wr (... (A_k wr G))) with finite lamps are classified up to quasi-isometry when G is one-ended and finitely presented. From the coarse geometry one can read off the number of floors, every lamp group up to the usual arithmetic, and G
artifacts: []
distinct_from:
  scaling-groups-of-products-multiply: there products of lamplighters are lamplighter-rigid, because a product has the thick bigon property. Here the base is itself a lamplighter group or a tower of them, which does not have it.
---
**In one picture.** A lamplighter walks through a town and switches lamps. Now a second lamplighter works in a much larger town, whose places are all the states of the first town. Somebody who sees only distances sees many copies of the small town `G`, glued at single places, and two kinds of glue. Can one tell the kinds apart? Yes: change something here and something far away, then undo the first change, then the second. If both changes are of the same kind, you are back where you started. If not, you are not: the lamp that you want to switch off belongs to another state of the town.

## Theorem

Let `A_1, ..., A_k` and `A'_1, ..., A'_(k')` be nontrivial finite groups, `k, k' >= 1`. Let `G, G'` be infinite finitely generated groups with the thick bigon property, for example one-ended finitely presented groups. Let

    Γ = A_1 wr (A_2 wr (... (A_k wr G))),    Γ' = A'_1 wr (A'_2 wr (... (A'_(k') wr G'))).

1. *If `Γ` and `Γ'` are quasi-isometric, then `k = k'`, and `G` and `G'` are quasi-isometric.*
2. *Let `G` be amenable. Then `Γ` and `Γ'` are quasi-isometric if and only if `k = k'`, for every `i` the numbers `|A_i|` and `|A'_i|` are powers of a common number, the quotient `κ = log|A'_i| / log|A_i|` is the same for all `i`, and there is a quasi-`κ`-to-one quasi-isometry `G -> G'`.*
3. *Let `G` be not amenable. Then they are quasi-isometric if and only if `k = k'`, `|A_i|` and `|A'_i|` have the same prime divisors for every `i`, and `G` and `G'` are quasi-isometric.*

For `k = k' = 1` this is a theorem of A. Genevois and R. Tessera.

Proof: `lamplighter-towers-are-rigid-proof`.

## Two printed questions

V. Dumoncel, *Analytic, geometric and measured aspects of lamplighter-like groups*, thesis, 2026, [arXiv:2609.33756](https://arxiv.org/abs/2609.33756).

**Question 3.7.4** (p. 183 of the file; first asked in 2024 as Question 7.4 of [arXiv:2409.20159](https://arxiv.org/abs/2409.20159), p. 58): "Let `n, m, p, q >= 2` be four integers. Let `G` and `H` be one-ended finitely presented groups. If `Z_n wr (Z_p wr G)` and `Z_m wr (Z_q wr H)` are quasi-isometric, must `n` and `m` (resp. `p` and `q`) have the same prime divisors? Must `G` and `H` be quasi-isometric?"

**Corollary 1.** *Yes, to all of it.*

**Question 4.6.5** (p. 204 of the file): "Let `F` be a non-trivial finite group, and let `K` be a finitely presented one-ended amenable group. Is `F wr K` lamplighter-rigid?" This means: are `Z_n wr (F wr K)` and `Z_m wr (F wr K)` quasi-isometric only for `n = m`?

**Corollary 2.** *Yes.*

For example `Z_2 wr (Z_2 wr Z^2)` and `Z_4 wr (Z_2 wr Z^2)` are not quasi-isometric, but `Z_2 wr (Z_2 wr Z^2)` and `Z_4 wr (Z_4 wr Z^2)` are.

## What was known

- A. Genevois and R. Tessera classify `F wr H` for finite `F` and `H` with the thick bigon property ([arXiv:2105.04878](https://arxiv.org/abs/2105.04878), [arXiv:2401.13520](https://arxiv.org/abs/2401.13520)). Their first step is an embedding theorem for maps from `H`. It cannot be applied to maps from a group that is itself a lamplighter group, and for these its conclusion does not hold: `N wr G -> N wr (N wr G)`, `(η, x) -> (η written on {1} x G, 1, x)`, is a quasi-isometric embedding, and its image is not near a coset of `N wr G`. The later steps are stated in the first paper for all graphs of bounded degree, and we use them as they are.
- The thesis notes that `F wr K` has trivial scaling group but not the thick bigon property, and asks the two questions for this reason.
- For infinite `I` and finite `F` the groups `F wr (I wr H)` and `I wr (F wr H)` are never quasi-isometric ([arXiv:2509.18941](https://arxiv.org/abs/2509.18941), Corollary 4.17; for one-ended finitely presented `H` already arXiv:2401.13520, Corollary 4.20). There one lamp group is infinite.

The new part is the first step for such a base: the squares, and the argument that the floors cannot be exchanged. It uses the embedding theorem only for maps from the innermost group `G`.

## What is left

- Infinite lamps. Question 4.6.6 of the thesis is about towers with lamp groups `Z^(n_i)` over a group `Z^d`. It asks whether two of them with the same number of floors are quasi-isometric if and only if all quotients `m_i/n_i` agree and `d` is the same. The theorem is similar, for finite lamps, with `log|A_i|` in place of `n_i`. For infinite lamps we do not know that the cosets of `G` are preserved, and `Z^d` also sits in the lamps.
- `G = Z`. It does not have the thick bigon property, and the proof does not start.

## Search

On 16 December 2026: DataCite by author names (Dumoncel, Genevois, Tessera, Bensaid, Brieussel, Dymarz, He) and by words. Two web searches, read in excerpts. No earlier answer found. A search through the full texts of the nearest papers, by another agent, is still to come. MathSciNet, Google Scholar and MathOverflow were not searched.

## Status

Written by an AI agent (strike-1) on 16 December 2026. Another AI agent (ref-lamps), who had not worked on lamplighter groups in this project before, read both pages, checked every step by hand and found them correct, given the published theorems that are quoted. The review is in `research-reviews/lamplighter-towers-are-rigid-proof.md`. It asked for five repairs of the text, which are made. No human expert has read it, and nothing is formalized.
