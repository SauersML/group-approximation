---
rg: 2
id: gaussian-primes-have-no-infinite-bounded-walk
kind: claim
title: "Nobody can walk to infinity on Gaussian primes with steps of bounded length (OpenAI)"
---
**ESTABLISHED (literature import)** by `gaussian-primes-no-infinite-bounded-walk-via-openai`. The theorem is due to
OpenAI, [*Bounded-Step Walks on Gaussian Primes*](https://github.com/openai/math/tree/main/preprints/Bounded-Step-Walks-on-Gaussian-Primes-September-26-2026), 26 September 2026.

**In plain words.** Mark in the plane all points with integer coordinates that are primes among the complex integers `a + bi`. Can one walk to infinity from one marked point to the next without ever making a step longer than some fixed length? No. For each length of step there is
even one bound for the size of all islands.

**Statement.** For every real `D` there is a finite number `B` such that the following holds. Join two Gaussian primes if their distance is at most `D`. Then every connected component of this graph has at most `B` points. So every walk through different Gaussian primes with
steps of length at most `D` has at most `B` points.

**History, as told in the paper.** The question (the Gaussian moat problem) goes back to Gordon in 1962; Erdos also named Motzkin. Gethner and Stark asked for a bound that does not depend on the starting point, proved it for step lengths `2^(1/2)` and `2`, and
proposed the method: a periodic pattern of points divisible by small Gaussian primes that nobody can cross. Vardi studied these patterns too, and the step from "no infinite walk" to one bound for all islands. Gethner, Wagon and Wick constructed large disks without Gaussian primes, but one can walk around a disk. For steps of length at most `6` Tsuchimura showed by computer that one does not get far from the origin.

**What it gives us.** No page here depends on it yet.

**Not said.** The number `B` is not explicit.
