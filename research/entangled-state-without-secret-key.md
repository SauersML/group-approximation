---
rg: 2
id: entangled-state-without-secret-key
kind: claim
title: "Some entangled state on C^10 x C^10 gives no secret key, and the square of a PPT channel on M_21 need not be entanglement breaking (OpenAI)"
---

**ESTABLISHED (literature import)** by `entangled-state-without-secret-key-citation`. The result is OpenAI's, not ours.

A completely positive map `F : M_a -> M_b` is PPT if `F` followed by the transpose is completely positive too. It is entanglement breaking if its Choi matrix is separable, that is, a finite sum of tensor products of positive matrices.

1. There are explicit PPT maps `F_1, F_2 : M_10 -> M_10` such that the Choi matrix `Z` of `F_2 F_1` is not zero and has no nonzero product vector `v x w` in its range. So `F_2 F_1` is not entanglement breaking.
2. There is an explicit trace-preserving PPT channel on `M_21` whose square is not entanglement breaking.
3. The state `Z / trace(Z)` on `C^10 x C^10` is entangled, and its distillable secret key is zero. Two parties who share `n` copies, for any `n`, and talk in public cannot get even one bit that is nearly secret: the result stays at trace-norm
   distance at least `1/5` from an ideal secret bit. This holds for the protocols that the paper admits: local measurements and operations, public messages both ways, no bound on the number of rounds, finished almost surely.

**What it gives us.**

- An example for tests: `Z` is a positive element of `M_10 tensor M_10` whose partial transpose is positive too, and no nonzero product vector lies in its range. (`F_2 F_1` followed by the transpose is `F_1` followed by a completely positive map, since `F_2` is PPT.)

**What it does not say.** The sizes 10 and 21 are not claimed to be the smallest. It is not claimed that all entangled states with positive partial transpose have zero key; some have a positive one (Horodecki and others).

Source: OpenAI, *Entanglement with zero distillable secret key in local dimension ten*, 27 September 2026, https://github.com/openai/math/tree/main/preprints/Entanglement-with-zero-distillable-secret-key-in-local-dimension-ten-September-27-2026
