---
rg: 2
id: mean-payoff-games-in-quasipolynomial-time
kind: claim
title: "Who wins a mean-payoff game can be computed in quasipolynomial time, also with very large weights (OpenAI)"
---
**ESTABLISHED (literature import)** by `mean-payoff-games-in-quasipolynomial-time-via-openai`. The theorem is due to
OpenAI, [*Deterministic quasipolynomial-time mean-payoff games*](https://github.com/openai/math/tree/main/preprints/Deterministic-quasipolynomial-time-mean-payoff-games-September-25-2026), 25 September 2026.

A randomized algorithm with the same bound is in OpenAI, [*Randomized quasipolynomial-time mean-payoff games*](https://github.com/openai/math/tree/main/preprints/Randomized-quasipolynomial-time-mean-payoff-games-September-25-2026), 25 September 2026.

**In plain words.** Two players push a token along the arrows of a finite map, forever. Each arrow has a price; one player wants the average price to be at least zero, the
other one wants it below zero. Who wins from where? This is easy to state, answers are easy to check, and no fast method was known when the prices are long
numbers. Now there is one that is almost polynomial.

**Statement.** Let a finite directed graph be given in which every vertex has an outgoing edge and belongs to one of the two players, with integer weights
on the edges, written in binary. Let `L` be the length of the whole input. There is a deterministic algorithm that uses at most

```text
2^( C (log(L + 2))^2 )
```

bit operations, with an absolute constant `C`, and finds all vertices from which the first player can force that the lower limit of the averages is at least zero. Within the same
kind of bound it finds the exact value of every vertex and optimal strategies for both players that only look at the present vertex.

**History, as told in the papers.** Ehrenfeucht and Mycielski proved that optimal strategies of this simple kind exist, so the problem lies in NP and in coNP. Zwick and Paterson had
algorithms that are polynomial in the size of the numbers, not of their length; Bjoerklund and Vorobyov had a randomized one with an expected number of `2^(O(sqrt(n log n)))` arithmetic operations, for graphs without parallel edges. For parity
games, which reduce to mean-payoff games, Calude, Jain, Khoussainov, Li and Stephan had a quasipolynomial algorithm. The proof of the deterministic result
takes two lemmas on comparing vectors from the randomized paper of the same day; otherwise the two proofs are independent. The paper names an algorithm of
Parys for parity games as the closest model for its recursion.

**What it gives us.** No page here depends on it yet.

**Not said.** Whether polynomial time suffices is left open by the papers. Truffet has claimed algorithms that are even strongly polynomial. The randomized paper has
an example on which a rule in version 4 of Truffet's preprint arXiv:2603.26423 goes wrong; it makes no statement about a separate text from 2025, which its authors could not see. By their abstracts, two OpenAI papers of 5 October 2026 have the same kind of bound for games with chance moves and for
games with an additional parity condition; we have not read them.
