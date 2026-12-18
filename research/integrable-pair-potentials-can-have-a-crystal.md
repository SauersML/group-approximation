---
rg: 2
id: integrable-pair-potentials-can-have-a-crystal
kind: claim
title: "In every dimension, classical particles with a suitable bounded, continuous, integrable pair potential form a crystal at temperature 1; on the line the potential depends only on the distance"
---

**In plain words.** Particles that attract and repel each other in pairs can form a perfectly periodic pattern at positive temperature, although nothing outside tells them where to sit. The potential here is built for this purpose: it prefers the three directions of a cubic lattice. For a potential that depends only on the distance, the question stays open in dimension two and higher: `a-radial-pair-potential-has-a-crystal`.

## Claim

**Theorem.** Let `d ≥ 1`. There are a bounded, continuous, even function `φ` on `R^d`, superstable as a pair potential and with `|φ(x)| ≤ ψ(|x|)` for a decreasing `ψ` with `∫ ψ(|x|) dx < ∞`, and an activity, such that at temperature 1 there is an infinite-volume Gibbs state `P` for which

* `P` is invariant under the translations in `Z^d`, and
* its density `ρ` is `Z^d`-periodic with `∫_{[0,1)^d} ρ(x) e^{2πi x_j} dx ≠ 0` for `j = 1, ..., d`.

So the translations that leave `P` invariant are exactly those in `Z^d`.

The potential has the form

    φ(x) = A τ_{l_0}(x) - Σ_{k≥1} w_k τ_{l_k}(x) Σ_j cos(2π x_j),      τ_l(x) = Π_i l^{-2} max(l - |x_i|, 0),

with summable weights `w_k`. The lengths `l_k` are only shown to exist: each has to be large enough, and no number is given.

**On the line** `φ` depends only on `|x|`. So in dimension one there is a radial, integrable pair potential with a crystal at positive temperature.

## Why the known theorems do not forbid it

* *The line.* The classical theorems against phase transitions ask for a finite first moment `∫ |x| |φ(x)| dx` (from memory). Here it is infinite if `l_k ≥ 1/w_k`: beyond `l_0` all terms carry the same factor `cos 2πx`, so nothing cancels.
* *The plane.* T. Richthammer (arXiv:0706.3637) proves that all Gibbs states with bounded correlations (for superstable potentials, the tempered ones) are translation invariant if, far out, the second derivatives of the potential are bounded above by a bounded function with a finite second moment. It is also enough that the potential itself is bounded by a function that has a finite second moment and satisfies this condition on its own second derivatives. Here the second moments are infinite if `l_k ≥ 1/w_k`.

## What was known, and what is added here

* *Earlier public claims.* In December 2026, a few days before this page, Qidong He posted manuscripts on Hexagon that propose proofs of crystals at positive temperature for particles with nothing but a hard core: parallel rhombic dodecahedra in `ℝ³` (hexagonmath.org/2612.01459v1, 12 December), hard spheres in `ℝ⁸` (hexagonmath.org/2612.01897v1, 14 December) and hard spheres in `ℝ²⁴` (hexagonmath.org/2612.01891v1, 14 December). In each case the claim is that at every sufficiently large activity there is a Gibbs state whose translations are exactly a lattice. These are the earlier public claims for the question of Ruelle below, in dimension three and higher. Whether a pure phase is periodic is not shown there either. The site marks the manuscripts as "Primarily AI-generated text" and "Human understanding: no parts". We have read the abstracts and the main theorems, and have not checked the proofs.
  * *What they have and this page does not:* a force of finite range, and in `ℝ⁸` and `ℝ²⁴` one that depends only on the distance.
  * *What this page adds:* every dimension, and a potential that is bounded, continuous and integrable. Its range is infinite.
* *The question.* D. Ruelle (J. Stat. Phys. 180, 2020, arXiv:2003.08254) expects crystals in dimension three and higher for interactions that need not be rotation invariant, "although no example is known where this has been rigorously proved". The crystals there are a little more than ours: the extremal Gibbs states have to be periodic. We show periodicity for `P`, not for its extremal parts. Later the paper restricts itself to interactions with hard cores and exponential decay; ours has neither.
* *Broken translations from summable pair forces are due to R. B. Israel.* Theorem 8(b) in section 6 of Comm. Math. Phys. 43, 1975, 59-68, for particles with a hard core in every dimension: to any interaction one can add a summable pair interaction such that the translation invariance is broken, because some ergodic equilibrium state has long-range order in the two-point function. On the line every pair force depends only on the distance, so that case is included. The proof is only indicated there. Israel does not say that a state is periodic, and does not write the potential out. **The existence of some potential as in the theorem here follows from the same method,** convexity of the pressure, see below. We have not been able to see the appendix on continuous systems with hard cores in the book *Convexity in the Theory of Lattice Gases* (1979); it may contain more.
* *The mean-field model.* The energy `-(J/N) Σ cos k·(x_i - x_j)`, which is the attractive part of our potential with `l = ∞`, was solved by H. Komatsu (arXiv:1506.02357, 2015), also for the simple cubic lattice. Periodic states in the limit of weak long-range forces were studied by N. Grewe and W. Klein (J. Math. Phys. 18, 1977).
* *What is added to Israel's theorem:* a state that is exactly periodic, a potential of explicit form with known signs and without a hard core, and a proof that uses no abstract theorem on tangents.

**Existence by Israel's method (a sketch).** Let `P(s,t,w)` be the pressure for the energy `(1/2) ∫ [ (A+s) ρ_1^2 - Σ_l w_l |m_l|^2 ]` with all lengths `l = 1, 2, 3, ...`, `w ∈ ℓ^1` and activity `D e^{AD+t}`. It is finite, convex and continuous near 0. Take a Poisson process with a periodic density of mean `D`, so concentrated near the points of `Z^d` that the squares of its `d` first Fourier coefficients are larger than `(1-1/d) D^2`. It shows that `P(s,t,w) ≥ P(0) - δ + α(s,t,w)`, with `α_l = (1/2) E|m_l|^2` of order `D^2` for all `l`, and `δ` of order `AD`. By the theorem of Bishop and Phelps there is a point with `|s| + |t|/D + Σ|w_l| ≤ A/(8d)` and a tangent there whose components for `s` and for all `w_l` at once differ from those of `α` by at most a constant times `D`, and the one for `t` by at most a constant. Up to errors of order `D`, such a tangent gives the means of `ρ_1`, `ρ_1^2` and `|m_l|^2` in a translation-invariant Gibbs state. So for large `D` this state is ordered on all lengths and in all `d` directions at once, and it splits into crystals as in our proof. The weights `w_l` are not explicit, and their signs are not known. For potentials that depend only on the distance this gives order only up to some length, in dimension two and higher: there the gain per unit of `L^1` norm at length `l` is at best of order `l^{-(d-1)/2}`, but the error is the same for all `l`.

One AI agent wrote the proof of the theorem. Another one read it line by line and found it correct. It has not been checked by computer.
