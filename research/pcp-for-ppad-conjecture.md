---
rg: 2
id: pcp-for-ppad-conjecture
kind: claim
title: "End-of-Line reduces, with almost no growth in size, to generalized circuits in which a fixed fraction of the gates may fail (OpenAI)"
---
**ESTABLISHED (literature import)** by `pcp-for-ppad-conjecture-via-openai`. The theorem is due to
OpenAI, [*The PCP-for-PPAD conjecture: a quasilinear reduction*](https://github.com/openai/math/tree/main/preprints/The-PCP-for-PPAD-conjecture-a-quasilinear-reduction-September-25-2026), 25 September 2026.

**In plain words.** Some search problems always have a solution, but nobody knows how to find it fast; market prices and equilibria in games are examples. Many of them are as hard as following a long path to its end. This theorem says the same of networks of simple conditions between numbers, even if one only asks for numbers that satisfy the conditions approximately and if a small fixed part of all conditions may be violated.

**Statement.** An instance of End-of-Line is a directed graph in which each vertex has at most one successor and one predecessor, given by two Boolean circuits, together with a start of a path; one looks for another end of a path. A generalized circuit is a list of simple arithmetic, comparison and Boolean conditions ("gates") between numbers in `[0, 1]`.

There are fixed rational numbers `e, d > 0` and a deterministic polynomial-time algorithm that turns every instance of End-of-Line of length `N` into a generalized circuit of length at most `N (log N)^C`, with a fixed `C`, such that:
1. from all rational values for the variables, written with polynomially many digits, that satisfy all but a fraction `d` of the gates up to an error `e`, one can compute in polynomial time a solution of the instance;
2. such values exist.

**History, as told in the paper.** This is a conjecture of Babichenko, Papadimitriou and Rubinstein. Generalized circuits come from Chen, Deng and Teng. Rubinstein proved hardness with some constant error if all gates have to be satisfied, and Deligkas, Fearnley, Hollender and Melissourgos for every error below `1/10`. The use of encoded paths has a close predecessor in a paper of Rubinstein on games with two players (2016), which left the conjecture open. A weaker form of the conjecture asks only for polynomial size.

**What it gives us.** No page here depends on it yet.

**Not said.** The theorem does not say that End-of-Line is hard. Lower bounds for the time to find approximate equilibria need a further hypothesis. With reductions of others, Section 11 of the paper derives that some kinds of approximate equilibria in games and markets are as hard as End-of-Line; this is not part of our statement.
