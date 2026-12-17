---
rg: 2
id: fast-one-sided-decoupled-phases-on-a-line-are-alone
kind: claim
title: "Several fast phases on a line force long-range attraction or repulsion inside one of them, already from one side"
---

**Setting.** A probabilistic cellular automaton on `Z` with finite alphabet, range `r`, a translation invariant rule and all transition probabilities at least `p > 0`; given the time before, the new letters are independent. A *phase* is an extremal point of the set of translation invariant stationary measures. *Fast* is defined as in `a-fast-decoupled-state-on-a-line-is-alone`.

For a measure `mu`, an event `A` on an interval of length `n`, and an event `B` on finitely many places on ONE side of it, at distance `> w(n)`:
- **(S+)** on this side: `mu(A and B) <= exp(c(n)) mu(A) mu(B)`,
- **(S-)** on this side: `mu(A and B) >= exp(-c(n)) mu(A) mu(B)`,

with some `c(n) = o(n)` and `w(n) = o(n)` that may depend on the phase.

**Theorem.** Let all phases be fast with common constants (`C` may depend on the length of `J`). Let each phase satisfy (S+) on at least one side and (S-) on at least one side, not necessarily the same. Then there is only one phase.

The proof uses (S+) and (S-) for two phases only: any phase `i`, and a phase `j` whose relative entropy density with respect to `i` is nearly the smallest.

**What it says about a memory.** Let all phases be fast with common constants, and let there be more than one. Then for one phase `mu` out of such a pair `i, j` there is `s > 0` such that one of the following holds, on the left and also on the right:
- *attraction:* for infinitely many `n` there are `A` on an interval of length `n` and `B` on this side at distance `> s n` with `mu(A and B) > exp(s n) mu(A) mu(B)`;
- *repulsion:* the same with `mu(A and B) < exp(-s n) mu(A) mu(B)`.

The proof uses the lower half only for surroundings whose length is of the order of `n`. So if attraction from one side is excluded in both phases, wrong islands of one of the phases must repel each other at distances comparable to their size.

**In words.** Relative entropy never increases. Seen from phase `i`, whose nearest phase is `j`, the territory of `i` cannot shrink. Seen from `j`, the territory of `i` cannot grow. But a hole in `i` closes, and then it has grown.

**Comparison with `a-fast-decoupled-state-on-a-line-is-alone`.** That theorem needs only ONE fast phase, but surroundings on both sides of the word at once, and possibly very long ones (exponential in `n`). If `c` and `w` are `o(log n)`, (S+) and (S-) on the same side give what it needs, and it is the stronger statement. For larger `c` or `w` we see no way to derive one from the other. So the only new range is between `log n` and `o(n)`; the point of this page is the picture, and that the failure happens at distances proportional to the length.

**Line and plane.** The line enters in one place: two fast phases have relative entropy proportional to the length of an interval (`fast-phases-on-a-line-are-far-apart-in-entropy`). In the plane it is only known to be at least proportional to the side of a square.

**Not known to us:** a fast phase on a line that satisfies (S+) and (S-) and is not a Gibbs measure.

**Credit.** That relative entropy with respect to a stationary measure does not increase, and its use for stationary measures of interacting systems, goes back to R. Holley (1971) and R. Holley and D. Stroock (1977); see the other page for the works on this method. In a few searches we found no earlier source for the argument with two phases. That is weak evidence, and we do not call it new.
