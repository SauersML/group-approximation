---
rg: 2
id: hilbert-smith-conjecture-holds
kind: claim
title: "A locally compact group that acts faithfully and continuously on a connected manifold of finite dimension is a Lie group (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*The Hilbert–Smith conjecture in every finite dimension*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Hilbert-Smith-conjecture-in-every-finite-dimension-September-23-2026/paper.pdf), 23 September 2026, Theorems 1.1 and 1.2.

**Statement.**

1.  Let `n >= 1`. A locally compact second-countable Hausdorff group that acts faithfully and jointly continuously on a connected second-countable Hausdorff topological `n`-manifold without boundary is a Lie group.
2. For every prime `p`, every jointly continuous action of the additive group `Z_p` on such a manifold factors through a finite quotient of `Z_p`.

**The question it answers.** The Hilbert--Smith conjecture. Dimensions one and two are classical, and Pardon proved dimension three.

**What it gives us.**

-  Let a finitely generated group `G` act faithfully on a connected manifold, such that its image has compact closure `K` in the group of homeomorphisms. Then `K` is a compact Lie group, so it has a faithful
  finite-dimensional representation (Peter and Weyl). So `G` is linear over `C` and residually finite (Malcev), hence sofic. No smoothness is needed.
- Every continuous action of a profinite group on a connected manifold factors through a finite quotient: the group that acts faithfully is compact, totally disconnected and
  second countable (it embeds in the group of homeomorphisms), and by part 1 a Lie group, so it is finite.
