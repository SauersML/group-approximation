---
rg: 2
id: brin-2v-determinant-bound-forces-finiteness
kind: claim
title: If Brin's 2V satisfies the determinant conjecture, then its group algebras in positive characteristic are stably finite and its order-three averaging idempotent is not full
distinct_from:
  brin-thompson-2v-order-three-averaging-idempotent-is-full: that is the open fullness statement; this shows that it would give an explicit violation of the determinant conjecture on 2V.
  brin-thompson-2v-nonsurjunctive: that asks for a strict automaton over 2V; the linear automata of that kind are what the determinant conjecture for 2V would exclude.
  thompson-v-modular-group-algebras-are-stably-finite: that is the conclusion for V, derived from a preprint on the soficity of V; this is about 2V and conditional on the determinant conjecture there.
---
Let `G = nV` be a Brin--Thompson group, `n >= 1`, and suppose that `G` satisfies the determinant conjecture.

1. `K[G]` is stably finite for every field `K` of positive characteristic. So `G` has no injective, non-surjective cellular
   automaton that is linear over a finite field.
2. For every prime `p` there is a state on `K_0(F_p[G])` that takes the value `1/|F|` on the averaging idempotent of every finite
   subgroup `F` of order prime to `p`.
3. Let `n = 2`, and let `e = 1 + g + g^2 ∈ F_2[2V]` be the idempotent of
   `brin-thompson-2v-order-three-averaging-idempotent-is-full`. There are no `b, c ∈ F_2[2V]` with `c e b = 1`.

**In the other direction, explicitly.** From `b, c ∈ F_2[2V]` with `c e b = 1` one can write down a `3 x 3` matrix over `Z[2V]`,
invertible over `Q[2V]`, with determinant `4^(-2/3) < 1`.

**What it means.** The determinant conjecture is open for `2V`. The known theorem is for sofic groups. It does not apply to `2V` if
this repository's proof that `2V` is not sofic is right (`brin-2v-nonsofic-research-proof`, `brin-2v-tracial-collapse`; not
confirmed outside this project). We know of no other theorem that applies. Nothing here says that the hypothesis is likely. The two natural open questions on `2V` are now linked. A failure of stable finiteness in
any positive characteristic would refute the determinant conjecture on `2V` itself, not only on a wreath product over `2V`. A
proof of the determinant conjecture for `2V` would close the fullness gate negatively. For `V` the hypothesis holds if
`V` is sofic, which an unrefereed preprint proves (`thompson-v-is-sofic`).

**Remark.** Item 3 also follows from item 1, since `c e b = 1` gives `X = c e`, `Y = e b` with `XY = 1 != YX`. What the
comparison of traces adds is the size and the determinant of the explicit matrix.

Route: `brin-2v-determinant-bound-forces-finiteness-proof`.
