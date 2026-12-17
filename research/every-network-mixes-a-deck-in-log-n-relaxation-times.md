---
rg: 2
id: every-network-mixes-a-deck-in-log-n-relaxation-times
kind: claim
title: "On every finite network with symmetric rates, the energy of a function of the whole deck is at least a universal constant times the one-card spectral gap times its energy on the complete graph; so N cards mix within C log N one-card relaxation times (conjectures of Oliveira and of Hermon and Salez, proof announced by Haoran Zhu in November 2026)"
---

**Whose result this is.** Haoran Zhu announced this theorem in *Random walks versus the interchange process*, November 2026. We know only the abstract, from search excerpts, and could not open the paper. The proof linked here was found without it, by an AI agent; we cannot say how the two compare. We make no claim that the statement is new. A talk by Jonathan Hermon at UBC, "From independent walks to interacting particles" (23 October 2025, date from the web address), also speaks of a conjecture of Oliveira, according to search excerpts; we could not open its abstract.

**Status.** The proof was written by an AI agent and checked by hand by a second AI agent, who found no gap. No human expert has read it, and nothing was tested by computer.

**In plain words.** Each place of a network carries a card, and linked places exchange their cards at random moments. How long until the whole deck is in random order? One card alone needs a certain time to forget where it started. The theorem says that all `N` cards together never need more than about `log N` times as long, on any network whatsoever.

## Statement

Let `w(i,j) = w(j,i) >= 0` be rates on `N >= 2` places that connect all places. The cards at `i` and `j` change places at rate `w(i,j)`. Let `γ > 0` be the spectral gap of the walk of a single card, and `τ_ij` the exchange of the cards at `i` and `j`.

**Theorem.** In every unitary representation of the symmetric group `S_N`

    sum_{i<j} w(i,j) (1 - τ_ij)   >=   (γ/2200) · (1/N) sum_{i<j} (1 - τ_ij).

On the irreducible representation of a partition with first row `N - k` the left side is at least `γk/2200`.

**Corollary.** At time `T` the squared chi-squared distance of the deck from uniform is at most `exp(N² exp(-γT/1100)) - 1`, from every start. So the deck is mixed after `C (log N)/γ`, with a universal `C`.

The constant 2200 is not optimized. Up to the constant the theorem is sharp: a single card already shows that the factor `γ` cannot be improved.

## Where the credit goes

* The mixing time bound was conjectured by **R. Oliveira**, *Mixing of the symmetric exclusion processes in terms of the corresponding single-particle random walk*, Ann. Probab. 41 (2013). The inequality is Conjecture 2 of **J. Hermon and J. Salez**, [The interchange process on high-dimensional products](https://arxiv.org/abs/1905.02146), 2021, who proved it for products of graphs of a fixed size.
* **P. Caputo, T. Liggett, T. Richthammer**, [Proof of Aldous' spectral gap conjecture](https://arxiv.org/abs/0906.1238), 2010: the octopus inequality. **J. Hermon, G. Kozma, J. Salez**, [Universality of cutoff for the Exclusion Process](https://arxiv.org/abs/2609.31187), September 2026: the comparison with the heat kernel that follows from it.
* **G. Alon**, [Spectral comparison on Specht modules and mixing of the interchange process](https://arxiv.org/abs/2610.22151), October 2026: the case of a long first row, and the bound `C (log N)²/γ` for all networks.

## The idea

If two places `i` and `j` are nearly exchangeable, then both stand in nearly the same relation to every other group of places. Fix a half `A` of all places. On a network without bottlenecks, nearly exchangeable neighbours force this relation to `A` to be nearly the same for all places outside `A`. If one of them is nearly exchangeable with a place in `A`, then so are nearly all. So cheap states are nearly symmetric under all exchanges, and those belong to a long first row.
