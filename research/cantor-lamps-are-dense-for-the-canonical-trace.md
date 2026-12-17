---
rg: 2
id: cantor-lamps-are-dense-for-the-canonical-trace
kind: claim
title: "Lamps on a Cantor set, seen through the canonical trace of the group, are switched on densely everywhere, whatever group acts; so no argument about invariant random clouds excludes models"
---

**ESTABLISHED.** Proof: `cantor-lamps-are-dense-for-the-canonical-trace-proof`.

**Setting.** `X` is a Cantor set, `S` a finite group other than 1, and `L` a countable group that acts on `X` by homeomorphisms. `H` is the group of locally constant functions from `X` to `S`, and `G = H x| L`. For a clopen set `c` let `H_c` be the functions that are 1 outside `c`. In a unitary representation of `G` let `q(c)` be the projection onto the orthogonal complement of the vectors fixed by `H_c`: "some lamp in `c` is on". The projections `q(c)` commute. So a trace `t` on `G` gives a random closed subset `K` of `X` with a law that `L` preserves, by `P(K meets c) = t(q(c))`.

**Theorem.** For the canonical trace of `G`, `K = X` with probability 1, for every `L`, every action and every `S`.

**What it closes.** The idea was: in a matrix model the lamps look like a random cloud that `L` leaves invariant, so if `L` allows no invariant cloud, the lamps must be off. But the dense cloud `K = X` is always there, and it is the one that belongs to the regular representation, where `G` does live. No argument from invariance, traces and laws of clouds can exclude it.

**What it leaves open.** A proof that `K = X` is impossible for matrices of finite size at small error. Nobody here has an idea for that.

**Status.** Proof by an AI agent, read line by line by a second one, who found no error. No human expert has read it. No web search was made.
