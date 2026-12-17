---
rg: 2
id: a-memory-on-a-line-has-a-slow-phase
kind: claim
title: "OPEN: an automaton with positive rates that keeps a bit on a line has processes inside its phases that are slow on arbitrarily large scales"
---

**Status: open. No proof and no counterexample is known to us.** Below are the statement, what a counterexample must contain, an argument for idealised fronts, the gap, and roads that failed. "Open" means that we found no answer in a few searches; L. Gray's *Reader's guide* (2001) and Bennett and Grinstein (1985) could not be opened.

**Conjecture.** Let a probabilistic cellular automaton on `Z` have a finite alphabet, finite range and positive rates. If all its extremal stationary measures are fast with common constants (see `fast-phases-on-a-line-are-far-apart-in-entropy`), there is only one.

**Where the question comes from.** P. Gács asks whether a one-dimensional solution has to be "hierarchical", expects it, and says that first a mathematically formulated conjecture is needed (*Reliable cellular automata with self-organization*, version of 2024, Section 22.2). K. Park wrote in 1996 (thesis, Boston University): "Some form of hierarchical behavior seems necessary", and "It is not even clear, however, how 'hierarchical behavior' should be defined in general." The conjecture is one attempt at such a formulation.

**The test.** In the plane Toom's rule keeps a bit in small noise and has no hierarchy; its phases are believed to be fast. So a proof must use that an interval has only two ends.

## What a counterexample must contain
By `a-fast-decoupled-state-on-a-line-is-alone`, Corollary 1: let a translation invariant phase `mu` be fast and not the only translation invariant one. Then for infinitely many `n` there are a word `A` of length `n` and an event `B` in its surroundings, on both sides and at distance more than `delta n`, with `mu(A and B) > exp(c n) mu(A) mu(B)`; `delta, c > 0` depend only on the rate of forgetting, the range and the smallest transition probability. So inside ONE fast phase far surroundings must make some wrong word exponentially cheaper. The surroundings may be much longer than `n`; the proof does not bound them.

By `fast-one-sided-decoupled-phases-on-a-line-are-alone`: if all phases are fast with common constants and there are at least two, then in one of them words and surroundings on ONE side attract or repel each other by a factor exponential in `n` across a gap proportional to `n`, and this happens on either side. If it is not attraction, wrong islands must repel each other at distances comparable to their size.

**The question in this form.** Can a phase that forgets exponentially fast in time have such an attraction in space? If not, the conjecture holds for translation invariant phases, and more: one fast phase would exclude every other one. An example of such a phase would not yet be a counterexample, since it need not have a rival.

What fast forgetting gives directly are bounds for absolute errors, of order `exp(-g x distance/(2r))`. Needed are relative errors for words whose probability is itself exponentially small in `n`. If the constant `C` in the definition of fast grows at most exponentially with the length of `J`, the first kind of bound is enough at distances of a large multiple of `n`, for surroundings of length comparable to `n`. For smaller distances or much longer surroundings it is not.

## Idealised fronts
Phases, finitely or infinitely many; `F` is the set of all fronts `k|j` (`k` left, `j` right) with their speeds, all at most `r` in size. Assume
- (a) whatever enters a phase from the left does so with a front in `F`;
- (b) an island of length `L` in any phase, with ends from `F`, is gone after time `KL`, one `K` for all.

**Lemma.** Then `F` is empty, so there is only one phase.
*Proof.* Let `V` be the supremum of the speeds in `F`, and `k|j` a front with speed `u > V - 1/K`. Take an island of `k` in `j` of length `L` with this front as its right end. It lives until something from its left end has crossed it and caught the right end. By (a) this takes at least `L/(V - u) > KL`. This contradicts (b). []

For two phases this is the old remark that on a line one of two phases wins. Phases in between do not help, however many. In the plane the step fails: the strip between two parallel fronts is infinite, and (b) speaks of finite islands. The rule of Gács, Kurdyumov and Levin without noise escapes because islands grow in its alternating phase.

For a real automaton (b) follows from the hypothesis: with rates at least `d` every pattern of `L` letters has probability at least `d^L`, so given the pattern its effect at time `t` is at most `d^(-L) C L^C exp(-gt)`, which is small for `t >= KL` with `K > log(1/d)/g`. The assumption that is not justified is (a).

## The gap
Start with an arbitrary left half and phase `j` on the right, and let the influence of the left half run with nearly the largest speed `V` that is possible for any phase. Cut the left half at distance `eta t` and put phase `j` to the left of the cut. By (b) all is forgotten after time `K eta t`. So an influence from the cut has overtaken the front, through what lies behind it. If this were a phase, its speed there would be at least `V + 1/K`, a contradiction. Needed: *behind such a front no influence travels faster than `V + 1/(2K)` over times of order `eta t`.* A bound on the distance behind the front at which a given scale looks like a phase would help, together with a proof that boundaries between phases are rare there. Rarity of boundaries behind one front does not bound the speed there: there is an automaton without noise, built on Pascal's triangle mod 2, in which one particle leaves a fan with a front of speed 1, boundaries become rare inside the fan, and a signal still runs through it with speed 3 on every scale. It is no counterexample: a single particle never dies, so (b) fails, and from many particles the boundaries do not become rare, since the automaton has another phase full of particles.

## Attempts that failed
1. *"Infinitely many phases" in place of "slow".* Probably false: the many phases of a hierarchical automaton are the positions of its blocks; if the blocks wander at random, the positions are forgotten and the bit may be kept.
2. *"If every change of `L` letters, in all surroundings, is forgotten in time `KL`, the automaton is ergodic."* True, but nearly a tautology and true in every dimension: go from one start to another in at most `(2rK + 3)^d` such changes. It says nothing about lines. Compare the finite-box criterion of C. Maes and S. Shlosman, Comm. Math. Phys. 135 (1991), 233-251.
3. *Wait until places that carry an influence are exponentially rare.* This assumes what is to be shown: with two phases a boundary is somewhere among about `2rt` places, so it is seen with probability at least about `1/(2rt)`.
4. *Relative entropy of one phase with respect to the other.* It is proportional to the length (`fast-phases-on-a-line-are-far-apart-in-entropy`). Alone this decides the case of Gibbs measures only; together with the entropy lost in one step it gives `a-fast-decoupled-state-on-a-line-is-alone`.
5. *Relative entropy with respect to two neighbouring phases.* Seen from phase `i`, whose nearest phase in entropy is `j`, the territory of `i` cannot shrink; seen from `j` it cannot grow; but a hole in `i` closes, and then it has grown. This is correct if both phases are decoupled from surroundings on one side (`fast-one-sided-decoupled-phases-on-a-line-are-alone`), and it stops there. What would have to be true: in a fast phase two wrong islands at a distance comparable to their size cost at most the sum, and the entropy of a mixed state is at least the sum over its parts.
