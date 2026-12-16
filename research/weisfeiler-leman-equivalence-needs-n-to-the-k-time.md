---
rg: 2
id: weisfeiler-leman-equivalence-needs-n-to-the-k-time
kind: claim
title: "For large k, deciding k-dimensional Weisfeiler-Leman equivalence takes at least n to the power ck steps with any deterministic algorithm (OpenAI)"
distinct_from:
  weisfeiler-leman-equivalence-is-exptime-complete: "there the dimension k is part of the input; here it is fixed and the exponent is bounded below."
---
**ESTABLISHED (literature import)** by `weisfeiler-leman-needs-n-to-the-k-time-via-openai`. The theorem is due to
OpenAI, [*Unconditional time lower bounds for Weisfeiler–Leman equivalence*](https://github.com/openai/math/tree/main/preprints/Unconditional-time-lower-bounds-for-Weisfeiler-Leman-equivalence-September-25-2026), 25 September 2026.

A weaker form, under a hypothesis but with an explicit construction for every `k >= 4`, is in OpenAI, [*Parity lifts and bounded-treewidth witnesses for Weisfeiler–Leman equivalence*](https://github.com/openai/math/tree/main/preprints/Parity-lifts-and-bounded-treewidth-witnesses-for-Weisfeiler-Leman-equivalence-September-25-2026), 25 September 2026.

**In plain words.** The Weisfeiler--Leman method of dimension `k` compares networks by colouring all `k`-tuples of points, of which there are `n^k`; the known programs take `n^(O(k))` steps. One could hope
that a cleverer program finds the same answer faster. It cannot, up to a constant factor in the exponent, and this is proved without any
unproved assumption.

**Statement.** There are absolute constants `c > 0` and `k_0` such that for every fixed `k >= k_0` and every correct deterministic
algorithm that decides whether two graphs with `n` vertices are `k`-dimensional Weisfeiler--Leman equivalent, the worst-case running time is at least
`n^(c k)` for all sufficiently large `n`. This holds for Turing machines with several tapes and for random access machines with words of
logarithmic length, for both usual conventions of refinement, and even if only connected graphs of diameter at most two are allowed.

In the second paper: for every `k >= 4`, a system of `k + 1` finite sets with conditions on pairs (one element is to be chosen from each set) is turned into two graphs that are
equivalent exactly if no choice satisfies all conditions. If there is one, the graphs already differ after two rounds. (If the refinement treats the `k` coordinates separately, it
is `k` sets and one round.) This gives the same kind of bound under the
exponential time hypothesis, also for deciding what the first two rounds see.

**History, as told in the papers.** Grohe, Lichter, Neuen and Schweitzer had pairs of graphs for which the method itself needs of the order of `n^(k/2)` rounds; this says
nothing about other algorithms. Lichter, Rassmann and Schweitzer expected that no algorithm with exponent `o(k)` exists. For another game with pebbles
(existential pebble games) Berkholz had an unconditional bound of this kind. The graphs in the second paper are adapted from the parity graphs of Roberson.

**What it gives us.** No page here depends on it yet. If `k` is part of the input, see `weisfeiler-leman-equivalence-is-exptime-complete`.

**Not said.** The bound does not cover randomized algorithms or advice that depends on `n`. The constant `c` is not given in the theorem.
