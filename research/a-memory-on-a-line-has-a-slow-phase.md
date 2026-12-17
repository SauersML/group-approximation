---
rg: 2
id: a-memory-on-a-line-has-a-slow-phase
kind: claim
title: "OPEN in general, proved for fast forgetting with a bound for long windows: an automaton with positive rates that keeps a bit on a line has a slow phase"
---

**Status: the main case is proved in `a-line-has-at-most-one-fast-phase` (17 December 2026). What is left open is listed below.** "Open" means that we found no answer in a few searches; L. Gray's *Reader's guide* (2001) and Bennett and Grinstein (1985) could not be opened.

**Conjecture.** Let a probabilistic cellular automaton on `Z` have a finite alphabet, finite range and positive rates. If all its extremal stationary measures are fast with common constants (see `fast-phases-on-a-line-are-far-apart-in-entropy`), there is only one.

**Where the question comes from.** P. Gács asks whether a one-dimensional solution has to be "hierarchical", expects it, and says that first a mathematically formulated conjecture is needed (*Reliable cellular automata with self-organization*, version of 2024, Section 22.2). K. Park wrote in 1996 (thesis, Boston University): "Some form of hierarchical behavior seems necessary", and "It is not even clear, however, how 'hierarchical behavior' should be defined in general." The conjecture is one attempt at such a formulation.

**The test.** In the plane Toom's rule keeps a bit in small noise and has no hierarchy, and both its phases are fast (A. de Maere and L. Ponselet, 2012; see `a-line-has-at-most-one-fast-phase`). So the conjecture is false in the plane, and a proof must use the line.

## What is proved

"Fast" means here: an event on a window `J` at time `t` and an event on an interval of length `L` at time 0 are independent up to an error `C(J) L^C exp(-gt)`.

If for ONE stationary measure `C(J)` grows at most exponentially with the length of `J`, then no other stationary measure is fast, whatever its constants are. This is `a-line-has-at-most-one-fast-phase`. The reason in one sentence: a fast phase closes small holes by itself, so letters of it on a Cantor set are enough for a long island; so such islands are cheap in the other phase, and it cannot forget them fast enough. In particular, if a symmetry of the rule exchanges the two states of a memory, both are slow.

**More than "not exponential".** By `two-phases-on-a-line-are-not-both-almost-fast` no two stationary measures both forget like `exp(-g t/(log t)^beta)` with some `beta < 1` (again with a constant that grows at most exponentially with the window for one of them). If one does, every other one forgets no faster than `exp(-K t loglog t/log t)`.

**Continuous time.** The first theorem holds in the same form for particle systems in which one place changes at a time: `a-line-has-at-most-one-fast-phase-in-continuous-time`.

## What is open

1. **Long windows.** Suppose that every fixed window is forgotten exponentially fast, but `C(J)` grows faster than exponentially, for all phases. The holes still close, as far as fixed windows can see. What is missing: that afterwards the state differs from the phase in few places only, on long intervals. For local rules in general this is false (`every-window-is-forgotten-but-not-the-interval`): a rule that is the same at all times can forget every window and keep a fixed amount of information per letter forever; and a rule that changes with time can do so although every window is forgotten completely after a time that is only a little more than linear in its length. Both rules have transitions of probability 0. So for a rule that is the same at all times a proof has to use positive probabilities or the exponential speed. A phase of this kind would not be fast in every sense of the word: if `C(J)` grows at most exponentially, a window of length `l` has forgotten after a time proportional to `l`; if it grows faster, there may be windows of length `l` that remember for much longer than any multiple of `l`. So one can say that such a phase is slow on large scales. But the conjecture as stated above does not say so, and it stays open in this case. For monotone rules this case is closed: if one phase forgets single places exponentially fast, no other phase forgets every window exponentially fast, whatever the constants are (`monotone-rules-on-a-line-have-at-most-one-fast-phase`).
2. **A slow rival.** Can a fast phase have a rival at all? By the theorem the rival is slow, and islands of the fast phase have in it a probability of `exp(-o(n))`. It forgets no faster than `exp(-K t^a)` with an explicit `a < 1` (`a-rate-for-rivals-of-a-fast-phase`). By `a-fast-decoupled-state-on-a-line-is-alone` the fast phase then has an attraction in space: far surroundings make some wrong words of length `n` cheaper by a factor `exp(cn)`.
3. **What "slow" means.** The theorems show only that the forgetting is not exponential, nor nearly so in the sense above. Wrong islands of all sizes `n`, each of which dies in a time proportional to `n`, are enough for that, if their probability is not exponentially small in `n`. In Gács' automaton much more happens. A statement that deserves the word "hierarchical" is still missing.

## Attempts that failed

1. *Fronts between phases.* Assume that whatever enters a phase does so with one of a fixed set of fronts with constant speeds, and that islands of length `L` are gone after time `KL`. Then the front with nearly the largest speed is the right end of an island that lives too long, so there is no front. For two phases this is the old remark that on a line one of two phases wins. The first assumption could not be justified: behind a front there may be blocks of both phases, and rarity of boundaries behind a front does not bound the speed of signals there (`a-signal-can-outrun-a-front-amid-rare-boundaries`).
2. *"Infinitely many phases" in place of "slow".* Probably false: the many phases of a hierarchical automaton are the positions of its blocks; if the blocks wander at random, the positions are forgotten and the bit may be kept.
3. *"If every change of `L` letters, in all surroundings, is forgotten in time `KL`, the automaton is ergodic."* True, but nearly a tautology and true in every dimension: go from one start to another in at most `(2rK + 3)^d` such changes. Compare the finite-box criterion of C. Maes and S. Shlosman, Comm. Math. Phys. 135 (1991), 233-251.
4. *Wait until places that carry an influence are exponentially rare.* This assumes what is to be shown: with two phases a boundary is somewhere among about `2rt` places, so it is seen with probability at least about `1/(2rt)`.
5. *Decoupling in space as a separate step.* Together with fast forgetting it excludes every rival (`a-fast-decoupled-state-on-a-line-is-alone`, `fast-one-sided-decoupled-phases-on-a-line-are-alone`). But for a fast phase whose constant grows at most exponentially with the window, being decoupled is the same as having no rival (`a-fast-phase-without-rivals-forgets-every-start`). So it is not an easier step on the way.
6. *Relative entropy of one phase with respect to the other, without holes.* If both are fast it is at least of order `n` (`fast-phases-on-a-line-are-far-apart-in-entropy`). Only with holes on many scales one sees that it is also `o(n)`.
