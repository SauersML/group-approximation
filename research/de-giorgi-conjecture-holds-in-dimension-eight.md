---
rg: 2
id: de-giorgi-conjecture-holds-in-dimension-eight
kind: claim
title: "In dimension eight every solution of the Allen-Cahn equation that increases in one direction depends on one coordinate only (OpenAI)"
---
**ESTABLISHED (literature import)** by `de-giorgi-conjecture-in-dimension-eight-via-openai`. The theorem is due to
OpenAI, [*A positive resolution of De Giorgi's conjecture in dimension eight*](https://github.com/openai/math/tree/main/preprints/De-Giorgis-conjecture-in-dimension-eight-September-26-2026), 26 September 2026.

**In plain words.** An equation describes how two phases, such as ice and water, share the space with a thin layer between them. If the mixture changes only in one sense when one goes up, must the layers be flat? De Giorgi expected this up to dimension eight, and it is true there.
From dimension nine on it is false.

**Statement.**
1. Let `u: R^8 -> (-1, 1)` be a twice continuously differentiable solution of `Delta u = u^3 - u` on the whole space whose derivative in the last coordinate is positive everywhere. Then there are a unit vector `e` and a number `c` such that `u(x) = tanh((e.x - c)/2^(1/2))`.
2. Let `v: R^7 -> [-1, 1]` be a twice continuously differentiable solution of the same equation on the whole space that is stable, which means that the second variation of the energy is never negative. Then `v` is constant `1` or `-1`, or it is of the form in part 1.

**History, as told in the paper.** The conjecture was known in dimension two (Ghoussoub and Gui) and three (Ambrosio and Cabre), and in dimension four by recent work of Liu, Luo, Wang, Wei, Wei and Wu and, independently, of Chan, Fernandez-Real, Figalli, Florit-Simon and Serra; both groups also have part 2 in dimension three. Florit-Simon and Serra had part 2 in dimension four if the density of the energy is bounded. Up to dimension eight Savin had the conjecture
under the assumption that `u` tends to `-1` and `1` along the last coordinate. Del Pino, Kowalczyk and Wei found counterexamples from dimension nine on, and Pacard and Wei stable solutions of another kind in dimension eight, so both parts are sharp.

**What it gives us.** No page here depends on it yet. Our remark: the cases of dimension five to seven follow from part 1, since a solution in fewer variables is also one in eight variables.

**Not said.** Only this equation is treated, not other potentials with two wells.
