---
rg: 2
id: hilbert-smith-conjecture-holds
kind: claim
title: "A locally compact group that acts faithfully and continuously on a connected manifold of finite dimension is a Lie group (OpenAI; also Dabrowski)"

---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*The Hilbert–Smith conjecture in every finite dimension*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Hilbert-Smith-conjecture-in-every-finite-dimension-September-23-2026/paper.pdf), 23 September 2026, Theorems 1.1 and 1.2.

**A second source.** Alexander Dabrowski, *Integral tail signatures and the Hilbert–Smith conjecture*, <https://hexagonmath.org/abs/2610.00287v1>, 16 October 2026, Corollary 1.2, with a Lean proof of part 1 below that was registered on the same day as [PALOMAR-2026-10-16-000006](https://palomar-registry.org/entry?id=PALOMAR-2026-10-16-000006&version=1); route `hilbert-smith-conjecture-holds-via-dabrowski`. The title page gives the author as "A. Dabrowski's AI agents". Neither text is refereed. We have not compared the two proofs.

**Statement.**

1.  Let `n >= 1`. A locally compact second-countable Hausdorff group that acts faithfully and jointly continuously on a connected second-countable Hausdorff topological `n`-manifold without boundary is a Lie group.
2. For every prime `p`, every jointly continuous action of the additive group `Z_p` on such a manifold factors through a finite quotient of `Z_p`.

**The question it answers.** The Hilbert--Smith conjecture. Dimensions one and two are classical, and Pardon proved dimension three (J. Amer. Math. Soc. 26 (2013)). By the second source it was known in every dimension for Lipschitz actions (D. Repovš and E. Ščepin 1997) and for quasiconformal actions (G. Martin 1999), and it was known that it is enough to exclude faithful actions of `Z_p`.

**What it gives us.**

-  Let a finitely generated group `G` act faithfully on a connected manifold, such that its image has compact closure `K` in the group of homeomorphisms. Then `K` is a compact Lie group, so it has a faithful
  finite-dimensional representation (Peter and Weyl). So `G` is linear over `C` and residually finite (Malcev), hence sofic. No smoothness is needed.
- Every continuous action of a profinite group on a connected manifold factors through a finite quotient: the group that acts faithfully is compact, totally disconnected and
  second countable (it embeds in the group of homeomorphisms), and by part 1 a Lie group, so it is finite.
- Part 1 holds also if the group `G` is locally compact and Hausdorff but not second countable; then the Lie group `G` may have uncountably many components. Proof: `G` has an open σ-compact subgroup `H`. A compact subset of `H` embeds in the space of continuous maps `M → M`, which is metrizable. So `H` has a metrizable neighbourhood of 1 and is metrizable, and as it is σ-compact it is second countable. By part 1 `H` is a Lie group, and then so is `G`, because `H` is open. The argument is in the statement file of the Lean proof.

**With boundary.** Part 1 holds also if the manifold may have a boundary; the second source states this too, and the registered Lean statement does not cover it. Proof: the interior is connected, dense and mapped to itself by every homeomorphism, so the group acts faithfully and continuously on it, and part 1 applies.
