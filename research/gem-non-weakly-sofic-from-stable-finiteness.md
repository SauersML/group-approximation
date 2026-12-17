---
rg: 2
id: gem-non-weakly-sofic-from-stable-finiteness
kind: route
title: If "one-sided inverse implies inverse" held in group algebras of weakly sofic groups, the known group with ab = 1 and ba not 1 would not be weakly sofic
target: non-weakly-sofic-group-exists
requires: [weakly-sofic-group-algebras-are-stably-finite, direct-finiteness-fails-in-every-positive-char]
---
By `direct-finiteness-fails-in-every-positive-char` (from a preprint) there are a finitely presented group `G` and elements `a, b` of `F_2[G]` with `ab = 1` and `ba != 1`. If `G` were weakly sofic, then `weakly-sofic-group-algebras-are-stably-finite`, for matrices of size one over the field with two elements, would give `ba = 1`. So `G` is not weakly sofic.

**What is open.** Only the first input. It asks for a proof of "one-sided inverse implies inverse" that uses finite groups with a distance and no ranks. For shuffles and for ranks over finite fields such a proof is known. It also follows from `weakly-sofic-groups-are-surjunctive`, by `weak-sofic-stable-finiteness-from-surjunctivity`.

**Two remarks.** For `a` and `b` of a fixed size such pairs exist for finitely many primes only, in all groups together (`bounded-char-p-certificates-transfer-to-characteristic-zero`), so the size must grow with the prime. What the first input means for one given pattern of coincidences is described in `gem-one-sided-inverses-mod-p-and-bounded-width`.
