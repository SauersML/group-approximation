---
rg: 2
id: non-hyperlinear-from-brin-2v-tracial-collapse
kind: route
title: "Brin's group 2V has only trivial homomorphisms to tracial matrix ultraproducts"
target: non-hyperlinear-group
requires:
  - brin-2v-tracial-collapse
artifacts:
  - research/artifacts/two-tapes-choi-game.md
---

Fix a finite presentation of Brin's group 2V with generators `S_0` and relators `R_0`. The required claim gives a constant `C` such that for every `d` and all
unitaries `U_s` in `M_d`, `s in S_0`,

`max_s ||U_s - 1||_2 <= C max_(w in R_0) ||w(U) - 1||_2`, with `||M||_2^2 = Tr(M*M)/d`.

Let `f` be a homomorphism from 2V to the unitary group of a tracial ultraproduct of matrix algebras. Lift each `f(s)` to unitary matrices. Each of the finitely many
relators then tends to `1` in `||.||_2` along the ultrafilter. By the inequality so does each generator, so `f` is trivial. Since 2V is not trivial, `f` is not injective. So 2V has no
asymptotic embedding into unitary matrices with the normalized Hilbert--Schmidt metric, whether separation is asked for in the metric or by traces that tend to `0`. QED

2V is explicit: the homeomorphisms of the square of the Cantor set that are locally products of prefix replacements. It is not sofic either, since sofic groups are hyperlinear.

**What it rests on.** This route does not use `kazhdan-commutants-are-internal`, property (T) or any preprint of 2026. The required claim has a complete written proof,
sections 1 to 8 of the artifact. From outside, that proof and this route use: 2V is simple (Brin, Geom. Dedicata 108 (2004); Publ. Mat. 54 (2010), https://arxiv.org/abs/0904.2624); 2V is
finitely generated and finitely presented (Brin, J. Algebra 284 (2005), https://arxiv.org/abs/math/0501082); Sion's minimax theorem; and standard facts on channels, Choi operators and
matrices.

**How far it was checked.** One AI agent refereed the proof on 2026-12-15 without being told anyone's opinion, and found it correct; it also checked the step above separately. See
`research-reviews/brin-2v-tracial-collapse-proof.md`. In the referee's words: one file "contains an internal audit with its own verdict. I saw it after my first full pass through the note and
did not use it for the verdict." No outside expert has checked the proof, and there is no finished formal proof. The other two routes to the required claim were not refereed.

**Others.** Non-hyperlinear groups were announced earlier this autumn: J. Liu, *Nonhyperlinear groups exist*; V. Alekseev, J. Liu and A. Thom, https://arxiv.org/abs/2609.37761; and, for the Brin groups
nV with n large, R. Sauer and E. Schesler with an appendix by F. Fournier-Facio, https://arxiv.org/abs/2610.09524. The other routes to the target use the work of Liu and Thom. No priority is claimed.
