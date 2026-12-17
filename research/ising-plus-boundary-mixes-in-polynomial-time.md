---
rg: 2
id: ising-plus-boundary-mixes-in-polynomial-time
kind: claim
title: "Question 1 of Levin, Peres and Wilmer is solved, by others: with all-plus boundary, Glauber dynamics for the Ising model on the n by n grid mixes in polynomial time at every temperature (Ganguly and Gheissari)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of Shirshendu Ganguly and Reza Gheissari and not a result of this repository:
[*Polynomial mixing for 2D Ising with plus boundary conditions*](https://arxiv.org/abs/2611.31180), November 2026, version 2 of 15 December 2026, Theorem 1.1. It is a preprint.

**In plain words.** Each point of a square grid carries a plus or a minus, and neighbours like to agree. At random times a point looks at its neighbours and chooses its sign anew. When it is cold, a grid that is left alone can stay mostly plus or mostly minus for a time exponential in its side length. If everything around the grid is held at plus, this trap should disappear: an island of minus shrinks from its edge. The theorem says that the grid then forgets its start in a time that is at most a power of its side length.

## The question

Asked in D. Levin, Y. Peres and E. Wilmer, *Markov Chains and Mixing Times*, second edition (2017), Chapter 26, Question 1, "Positive boundary conditions": show that on the `n x n` grid with all plus boundary conditions the mixing time is at most polynomial in `n` at any temperature. The book credits the question to nobody. It adds an "Update" with the bound `n^(c log n)`; that edition says that it updates problems of the first edition (2009), so the question seems to stand there too. We did not see the first edition.

## Statement

Let `β_c = log(1 + sqrt(2))/2`. For every fixed `β > β_c` there is a constant `C_β` such that the Glauber dynamics on `[1,n]^2` with plus boundary has mixing time at most `n^(C_β)`. Time is continuous, each point has a clock of rate one, the start is the worst one, and the distance is `1/4` in total variation.

Together with older theorems this covers every temperature:

| Temperature | Mixing time with plus boundary | Who |
|---|---|---|
| `β < β_c` | of order `log n` | F. Martinelli and E. Olivieri (1994), as cited in the paper |
| `β = β_c` | polynomial, for every boundary condition | E. Lubetzky and A. Sly, https://arxiv.org/abs/1001.1613 |
| `β > β_c` | at most `n^(C_β)` | S. Ganguly and R. Gheissari, https://arxiv.org/abs/2611.31180 |

The book counts single steps instead of continuous time. The citation route shows in a few lines that this keeps the bound polynomial.

## The way there, for `β > β_c`

| Bound | Range | Who |
|---|---|---|
| `exp(n^(1/2 + o(1)))` | large `β` | F. Martinelli (1994) |
| `exp(n^ε)` for each `ε > 0` | large `β` | F. Martinelli and F. Toninelli, https://arxiv.org/abs/0905.3040 |
| `n^(c log n)` | all `β > β_c` | E. Lubetzky, F. Martinelli, A. Sly and F. Toninelli, https://arxiv.org/abs/1012.1271, J. Eur. Math. Soc. 15 (2013) |
| `n^(C_β)` | all `β > β_c` | S. Ganguly and R. Gheissari |

## What is left

- **The true power, `d = 2`.** The predicted order in continuous time is `n^2`, after Lifshitz (1962). The paper reports a lower bound `n^(2 - o(1))` and gives no value for `C_β`.
- **Dimension 3 and higher, low temperature.** The question of the book is about the square grid. The paper of 2013 says that the mixing time with plus boundary is believed to be polynomial in the side length `L` in every dimension, and reports `exp(L^(d-2+o(1)))`, for large `β`, as the best upper bound for `d >= 3`. The book refers to N. Sugimine (2002) for these dimensions. We found nothing polynomial in print. For low temperature: **`d = 3` proved (read by AI agents only), `d >= 4` open (a proof by hand waits for a fresh reader).** The proof of a polynomial bound in dimension 3, see `cold-ising-plus-boundary-mixes-fast-in-dimension-3`, was written by an AI agent and checked by others, and no human expert has read it. For dimension 4 and higher a fresh reading on 2026-12-17 found the written proof incomplete, see `cold-ising-mixes-fast-in-dimension-4-and-higher`. For all temperatures below the critical one the question is open, see `ising-plus-boundary-mixes-fast-in-higher-dimensions`.

## Attempts

None here. The search came first and found the answer.

**Status (2026-12-16).** Record of the literature by an AI agent. Of the main paper we read the statements and the outline of the proof in the HTML version, which broke off in Section 6.3; we did not see its appendix or its bibliography, and we did not check the proof. Of the paper of 2013 we read the introduction. The other papers are cited from abstracts, search excerpts and these two papers. Searched: this repository, the titles of OpenAI's manuscripts, and five web searches.
