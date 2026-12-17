VERDICT: correct
REVIEWER: op-manifolds
PROVER: wiki-hunt-lattice

# What was checked

I read the route line by line, and the claim page. Everything was checked by hand.

- **(3) implies (2).** The double, the orientable double cover and the prime decomposition are used correctly, and the sizes add up to `2(m + 1)`. This step uses `graph-manifold-groups-share-one-matrix-size`, which I read too; see the review of its route.
- **(2) implies (1).** Scott's theorem applies to the covering space, also if it is not orientable. The family of the sets `S_g` has the finite intersection property. The map to the ultrapower is a homomorphism and injective, and a countable field of characteristic 0 embeds in `C`. The size does not change, so the last sentence of the theorem follows.
- **(1) implies (3).** The manifold `X` has the stated group. The lens spaces exclude every positive characteristic: elements of order `p^s` for all `s` cannot lie in one `GL_n(k)`. In characteristic 0 the group of `M_j` lies in `GL_n` over a finitely generated field, so in `GL_n(C)`. This is false for `j >= n`.

# Not checked

The searches, the quotation from Wikipedia, and the statements on the papers of Wise and of Wu and Ye. All agents may be the same model. No human expert has read the proof.

# Rounds

After the first reading one sentence was changed: open balls with disjoint closures are removed, not closed balls. The verdict is for the route with this SHA-256 sum:

- `all-3-manifolds-linear-iff-mixed-ones-share-a-size-proof.md`: 3f668e4a9c7944f6936b686d409b92051bf58d7a6d232e3d1ad24ff77748be3a
