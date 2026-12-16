---
rg: 2
id: l1-bass-conjecture-holds-for-every-group
kind: claim
title: For every discrete group the trace of an idempotent matrix over l^1(G) lives on finitely many classes of finite-order elements (OpenAI)
distinct_from:
  classical-bass-fixed-two-generator-testers: that reduces the integral conjecture for all groups to one group; this is the theorem for the Banach algebra l^1(G).
---

**ESTABLISHED (literature import)** by `l1-bass-conjecture-holds-for-every-group-citation`. The result is OpenAI's, not ours.

Let `G` be a discrete group and `e` an idempotent matrix over the convolution algebra `l^1(G)`. For a conjugacy class `C` put
`tau_C(e) = sum over g in C of sum_i e_ii(g)` (the Hattori--Stallings trace). Then there is a **finite** set `F` of conjugacy
classes of elements of finite order such that `tau_C(e) = 0` for every class `C` outside `F`.

**What it gives us.**

For a torsion-free group `G` only the class of `1` is left. The next three lines are direct consequences, with their proofs.

1. *Traces are integers.* The sum of all `tau_C(e)` is the trace of the complex idempotent matrix that `e` becomes under
   `l^1(G) -> C`, `g -> 1`. So `tau_1(e)` is an integer between `0` and the size of the matrix.
2. *`l^1(G)` has no idempotents except 0 and 1.* For a 1x1 matrix, `tau_1(e)` is `0` or `1`. In the group von Neumann algebra
   `e` is similar to a projection with the same trace, and the trace is faithful there, so `e = 0` or `e = 1`.
3. *The counterexample to Kadison--Kaplansky cannot be moved to `l^1`.* The projection `p` in `C*_r(G)` of
   `kadison-kaplansky-counterexample-exists` has trace strictly between `0` and `1`. So its class is not in the image of
   `K_0(l^1(G)) -> K_0(C*_r(G))`, and this map is not onto for that torsion-free group.

**What it does not say.** Nothing about `C*_r(G)` itself, where point 2 fails for some torsion-free group. The theorem for the complex group ring `C[G]`, and with it the
integral Bass conjecture, is a separate paper of OpenAI: *The Bass trace conjecture and the characteristic-zero Kaplansky idempotent
conjecture*, 24 September 2026; see `bass-trace-conjecture-holds-for-all-groups`.

Source: OpenAI, *The l1-Bass Conjecture for Discrete Groups*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/The-l1-Bass-Conjecture-for-Discrete-Groups-October-5-2026
