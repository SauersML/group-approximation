---
rg: 2
id: nested-centralizers-lift-through-finite-kernels
kind: claim
title: The Kun--Thom normality theorem for centralizers of infranormal Kazhdan subgroups holds for groups that are sofic modulo a finite normal subgroup
distinct_from:
  burton-juschenko-criterion-survives-finite-kernels: that treats the criterion based on element orders; this treats the criterion based on centralizers of nested subgroups.
---

For a subgroup `A` of `P` call `t` in `P` a *compressor* if `t A t^(-1)` is contained in `A`. `A` is *infranormal* in `P` if the compressors generate `P` (Kun and Thom, https://arxiv.org/abs/2608.06222).

**Statement.** Let `G` be a countable group with a finite normal subgroup `N` such that `G/N` is sofic. Let `A <= P <= G`, where `A` and `P` have property (T) and `A` is infranormal in `P`. Then `P` normalizes the centralizer `C_G(A)`.

**The purely algebraic part.** Let `G` be any group, `N` a finite normal subgroup, `A` a finitely generated subgroup, `t` in `G` with `t A t^(-1)` contained in `A`, and `z` in `C_G(A)`. If the image of `z` in `G/N` commutes with the image of `t^(-n) A t^n` for every `n >= 0`, then `z` commutes with `t^(-n) A t^n` for every `n >= 0`.

**What it means.** For `N = 1` and `P = G` this is Theorem B of Kun and Thom. For `N = 1` and general `P` it follows from their Theorem 4.1, and violating it is how their nonsofic wreath products are detected. Their doubles `P *_A P` violate it too: if `t A t^(-1)` is a proper subgroup of `A` and `t_1, t_2` are the two copies of `t`, then `t_1^(-1) t_2` centralizes `A`, but its conjugate `t_2 t_1^(-1)` by `t_1` does not.
The statement says that a group detected in this way cannot become sofic after dividing by a finite normal subgroup. The same holds for the method of Burton and Juschenko (`burton-juschenko-criterion-survives-finite-kernels`).

**What does not follow.** Finite-by-sofic groups are not all sofic: Thom, https://arxiv.org/abs/2612.24298 (15 December 2026, not refereed), gives nonsofic central extensions of `Sp(2g,Z)` by `Z/m`, `g >= 5`, `m >= 3`, by proving flexible stability. By the statement, the present obstruction does not detect them.

**Trust.** The algebraic part is self-contained. The main statement rests on Theorem 4.1 of a preprint that is not refereed.
