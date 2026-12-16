---
rg: 2
id: higher-brin-groups-via-branching-pairs-proof
kind: route
title: "nV is a simple Kazhdan full group whose space is two copies of itself"
target: higher-brin-groups-via-branching-pairs
requires:
  - self-similar-kazhdan-full-groups-not-hyperlinear
  - brin-all-finite-tapes-kazhdan
---

`nV` is the topological full group of the groupoid of germs of the maps `(u_1 w_1, …, u_n w_n) ↦ (v_1 w_1, …, v_n w_n)`, with finite binary
words `u_i, v_i`, on `Z = C^n`, `C = {0,1}^N`. This groupoid is ample and effective. Let `U` and `W` be the sets where the first
coordinate starts with 0 and with 1. The maps `(w_1, …, w_n) ↦ (0w_1, w_2, …, w_n)` and `(1w_1, w_2, …, w_n)` are bisections
from `Z` onto `U` and onto `W`. `nV` is Kazhdan by the second required claim. So the first one applies.

`nV` is simple (Brin, *On the baker's map and the simplicity of the higher dimensional Thompson groups nV*, Publ. Mat. 54 (2010), 433--439,
arXiv:0904.2624). It is not abelian, so `[nV,nV] = nV`, and the last sentence of the first paragraph of part 2 of the first required claim gives the statement. ∎
