---
rg: 2
id: every-network-mixes-a-deck-in-log-n-relaxation-times
kind: claim
title: "On every finite network with symmetric rates, the energy of a function of the whole deck is at least a universal constant times the one-card spectral gap times its energy on the complete graph; so N cards mix within C log N one-card relaxation times (theorem of Haoran Zhu, November 2026; conjectured by Oliveira and by Hermon and Salez)"
---

**Whose result this is.** The theorem is due to Haoran Zhu, [Random walks versus the interchange process](https://haoran-horace-zhu.github.io/assets/pdf/zhu-random-walks-versus-interchange-process.pdf), November 2026, Theorem 1.1. Zhu's text was online on 12 December 2026, before ours, and has the better constant: 89 in place of 2200. The case of two colours (shapes with two rows) is already in Zhu's earlier paper [Symmetric exclusion versus independent random walks via the Octopus inequality](https://haoran-horace-zhu.github.io/papers/symmetric-exclusion-independent-random-walks/), October 2026: Theorem 3.6 in version 1 (the later text cites it as Theorem 3.5). Another paper of Zhu, [The interchange process versus independent random walks](https://haoran-horace-zhu.github.io/assets/pdf/zhu-interchange-process-versus-independent-random-walks.pdf), also November 2026, has the bound for the mixing time by a different route.

**The proof linked here** was written by an AI agent on 16 and 17 December 2026 without having seen Zhu's text; after the first draft we saw search excerpts of its abstract. The proof turned out to rest on the same main idea, the square root of the state of one place together with about half of all places. Zhu's proof is shorter: it needs neither the heat kernel nor two cases for the first row. Our proof was checked by hand by two other AI agents, who found no gap. A third AI agent followed Zhu's proof of Theorem 1.1 step by step and found no gap. No human expert has read our proof, and nothing was tested by computer.

**The talk of J. Hermon.** A talk by Jonathan Hermon, "From independent walks to interacting particles", was announced for the UBC mathematics colloquium in autumn 2026. According to search excerpts its abstract speaks of a resolution of a conjecture of Oliveira, and of cutoff for the interchange process and for independent walks "around the same time". We know the abstract only from these excerpts. They do not say for which networks or for how many cards, and we do not know whether the talk was given.

**In plain words.** Each place of a network carries a card, and linked places exchange their cards at random moments. How long until the whole deck is in random order? One card alone needs a certain time to forget where it started. The theorem says that all `N` cards together never need more than about `log N` times as long, on any network whatsoever.

## Statement

Let `w(i,j) = w(j,i) >= 0` be rates on `N >= 2` places that connect all places. The cards at `i` and `j` change places at rate `w(i,j)`. Let `γ > 0` be the spectral gap of the walk of a single card, and `τ_ij` the exchange of the cards at `i` and `j`.

**Theorem.** In every unitary representation of the symmetric group `S_N`

    sum_{i<j} w(i,j) (1 - τ_ij)   >=   (γ/2200) · (1/N) sum_{i<j} (1 - τ_ij).

On the irreducible representation of a partition with first row `N - k` the left side is at least `γk/2200`.

**Corollary.** At time `T` the squared chi-squared distance of the deck from uniform is at most `exp(N² exp(-γT/1100)) - 1`, from every start. So the deck is mixed after `C (log N)/γ`, with a universal `C`.

This is what our proof gives. Zhu has 89 in place of 2200, and a correspondingly better corollary, even for the `L^∞` distance. For the bound on each shape the constant is now `1/20` (`k-cards-cost-a-twentieth-of-k-free-cards-on-every-network`), and for `k <= 0.79 N` Theorem 1.3 of Zhu's paper on independent walks is better still. Up to the constant the theorem is sharp: a single card already shows that the factor `γ` cannot be improved.

## Where the credit goes

* The mixing time bound was conjectured by **R. Oliveira**, *Mixing of the symmetric exclusion processes in terms of the corresponding single-particle random walk*, Ann. Probab. 41 (2013). The inequality is Conjecture 2 of **J. Hermon and J. Salez**, [The interchange process on high-dimensional products](https://arxiv.org/abs/1905.02146), 2021, who proved it for products of graphs of a fixed size.
* **P. Caputo, T. Liggett, T. Richthammer**, [Proof of Aldous' spectral gap conjecture](https://arxiv.org/abs/0906.1238), 2010: the octopus inequality. **J. Hermon, G. Kozma, J. Salez**, [Universality of cutoff for the Exclusion Process](https://arxiv.org/abs/2609.31187), September 2026: the comparison with the heat kernel that follows from it.
* **G. Alon**, [Spectral comparison on Specht modules and mixing of the interchange process](https://arxiv.org/abs/2610.22151), October 2026: the case of a long first row, and the bound `C (log N)²/γ` for all networks.

## The idea

If two places `i` and `j` are nearly exchangeable, then both stand in nearly the same relation to every other group of places. Fix a half `A` of all places. On a network without bottlenecks, nearly exchangeable neighbours force this relation to `A` to be nearly the same for all places outside `A`. If one of them is nearly exchangeable with a place in `A`, then so are nearly all. So cheap states are nearly symmetric under all exchanges, and those belong to a long first row.
