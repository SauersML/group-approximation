---
rg: 2
id: gem-uniform-simplicity-does-not-stop-imitation
kind: claim
title: An infinite group in which every nontrivial element gives everything by eight conjugates can still be sofic
---

**OPEN here only because it is unread: a written proof exists; nobody but its author has read it.**
Draft: `research/artifacts/drafts-1217/gem-uniform-simplicity-does-not-stop-imitation-draft.md`.

Call a group `C`-uniformly simple if for all `g != 1` and all `h` the element `h` is a product of at most `C` conjugates of `g` and `g^-1`.

**Statement.** Let `K` be the algebraic closure of a finite field. Then `PSL_2(K)` is infinite, 8-uniformly simple and a union of finite groups.
So it is sofic, and every finite part of its multiplication table is imitated by a finite group without any error.

**What it is for.** It is a wall for the search for a group that is not weakly sofic. "In a uniformly simple group an imitation must keep all elements far
from 1 at once" is true, but it is no extra burden. In the definition of weakly sofic one may replace a length `L` by `min(1, L/a)`, with `a` the
least length on the finite set in question. So every imitation, of every weakly sofic group, can keep all elements of a finite set at distance exactly 1.

**What it does not say.** The example is not finitely generated. A finitely generated group that is uniformly simple needs its own argument, and this page gives none.

## Attempts

- **Uniform simplicity as the reason for a contradiction.** Tried: take a uniformly simple `G` and compare lengths in a finite group. Each equation
  `x = product of C conjugates of g` that holds in `G` gives `|x| <= C|g| + (small error)` in an imitation. This bounds the lengths of all elements of a finite set
  below by one number, and nothing more. *Where it breaks:* that lower bound is free, as said above. *What would revive it:* a finite list of relations
  whose cost is bounded in all finite groups and which uses more about `G` than the number `C`.
