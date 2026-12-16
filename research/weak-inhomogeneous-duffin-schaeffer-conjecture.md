---
rg: 2
id: weak-inhomogeneous-duffin-schaeffer-conjecture
kind: claim
title: "If the sum of phi(q) psi(q)/q diverges, then for every fixed shift c almost every x has infinitely many q with ||qx - c|| < psi(q) (OpenAI)"
---
**ESTABLISHED (literature import)** by `weak-inhomogeneous-duffin-schaeffer-via-openai`. The theorem is due to
OpenAI, [*The Weak Inhomogeneous Duffin–Schaeffer Conjecture*](https://github.com/openai/math/tree/main/preprints/The-weak-inhomogeneous-Duffin-Schaeffer-conjecture-September-25-2026), 25 September 2026.

**In plain words.** Turn a wheel again and again by the same angle `x`. How often does a mark come very close to a chosen place, if the allowed distance `psi(q)` depends on the number `q` of turns in an arbitrary way? There is a simple sum that gives a sufficient condition: if it is infinite, then for almost every angle the mark comes close enough infinitely often.

**Statement.** Write `||t||` for the distance of `t` to the nearest integer, and `phi` for Euler's function. Let `c` be a real number and `psi` a function from the positive integers to the real numbers `>= 0`. If the sum of `phi(q) psi(q)/q` over all `q` is infinite, then for almost every real `x` there are infinitely many `q` with `||q x - c|| < psi(q)`.

**History, as told in the paper.** For decreasing `psi` this is due to Khintchine (`c = 0`) and Szuesz. For `c = 0` and with reduced fractions it is the conjecture of Duffin and Schaeffer, proved by Koukoulopoulos and Maynard. For general `c` the question is in papers of Yu, of Chow and Technau, and of Beresnevich, Hauke and Velani. The last three proved it for rational `c`, and for irrational `c` under further hypotheses. Yu had a result of this kind for `psi(q)` at most a constant times `1/(q (log log q)^2)` and a class of `c` that contains all irrational numbers except some Liouville numbers, and Chow and Technau for certain functions `psi` from multiplicative approximation. Ramirez had shown that it is not enough that the sum of `psi(q)` is infinite. The proof adapts methods from the work of
Koukoulopoulos and Maynard and later simplifications.

**What it gives us.** No page here depends on it yet.

**Not said.** The stronger statement in which the nearest integer to `q x - c` has to be coprime to `q` is false for some `c` (Hauke-Treuer, Maynard and Pollington; He and Liao). If the sum is finite, nothing is claimed.
