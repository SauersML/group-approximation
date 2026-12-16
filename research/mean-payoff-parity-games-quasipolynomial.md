---
rg: 2
id: mean-payoff-parity-games-quasipolynomial
kind: claim
title: "Mean-payoff parity games are solved by a deterministic algorithm in quasipolynomial time (OpenAI)"
distinct_from:
  mean-payoff-games-in-quasipolynomial-time: "that one is about mean-payoff games without a parity condition; here Max must satisfy a parity condition as well."
---

**ESTABLISHED (literature import)** by `mean-payoff-parity-games-quasipolynomial-citation`. The result is OpenAI's, not ours.

Two players, Max and Min, move a token on a finite directed graph; every vertex has an outgoing edge, belongs to one of them, and has an integer reward and an integer priority `>= 0`. Max wins an infinite play if the smallest priority that occurs infinitely often is even and the lower limit of the mean rewards of the first `T` steps is at least 0.

**Theorem.** A deterministic algorithm finds all vertices from which Max can win against every strategy of Min, with at most `2^(C (log(L+2))^2)` bit operations. Here `L` is the length of the input in binary and `C` is an absolute constant. The rewards and the number of priorities are not restricted.

**With chance.** For games with random moves of rational probability and no parity condition the vertices of nonnegative value (the mean of the lower limit) are found within a bound of the same form: [*Turn-Based Stochastic Mean-Payoff Games in Deterministic Quasipolynomial Time*](https://github.com/openai/math/tree/main/preprints/Turn-Based-Stochastic-Mean-Payoff-Games-in-Deterministic-Quasipolynomial-Time-October-5-2026), 5 October 2026.

**What it does not say.** A polynomial bound is not claimed. The proof uses OpenAI's theorem on ordinary mean-payoff games.

Source: OpenAI, *Mean-payoff parity games in quasipolynomial time*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Mean-payoff-parity-games-in-quasipolynomial-time-October-5-2026
