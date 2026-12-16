---
rg: 2
id: large-brin-groups-only-trivial-matrix-models-proof
kind: route
title: "For large n, nV is a simple Kazhdan full group whose space is two copies of itself"
target: large-brin-groups-have-only-trivial-matrix-models
requires:
  - self-similar-kazhdan-full-groups-not-hyperlinear
  - brin-groups-nv-are-kazhdan-for-large-n
---

Let `n_0 ≥ 2` be such that `nV` has property (T) for all `n ≥ n_0`, by the second required claim, and let `n ≥ n_0`.

`nV` is the topological full group of the groupoid of germs of the maps `(u_1 w_1, …, u_n w_n) ↦ (v_1 w_1, …, v_n w_n)`, with finite binary words `u_i, v_i`, on `Z = C^n`, `C = {0,1}^N`. This groupoid is ample and effective. Let `U` and `W` be the sets where the first coordinate starts with 0 and with 1. Then `Z = U ⊔ W`, and the maps
`(w_1, …, w_n) ↦ (0w_1, w_2, …, w_n)` and `(w_1, …, w_n) ↦ (1w_1, w_2, …, w_n)` are compact open bisections from `Z` onto `U` and onto `W`. So part 2 of the first required claim applies: `nV` is neither hyperlinear, nor sofic, nor MF.

`nV` is simple (Brin, *On the baker's map and the simplicity of the higher dimensional Thompson groups nV*, Publ. Mat. 54 (2010), 433--439, arXiv:0904.2624) and not abelian. So `[nV,nV] = nV` is simple, and by the last sentence of the first paragraph of part 2 of the first required claim every homomorphism of the two kinds kills `nV`. ∎
