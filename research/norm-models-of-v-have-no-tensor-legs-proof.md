---
rg: 2
id: norm-models-of-v-have-no-tensor-legs-proof
kind: route
title: "Count antisymmetric vectors: one swap of two factors and one swap of two pairs have different ranks for every l >= 2"
target: norm-models-of-v-have-no-tensor-legs
requires: []
---

**1. Dimensions.** Let `f = dim F_4 >= 1` and `l = dim L`. As `W` is unitary, `l^2 dim F_2 = l^4 f`, so `dim F_2 = l^2 f`.

**2. Ranks of the -1 eigenspaces.**
- For `s` on `L ⊗ L ⊗ F_2`: `l(l-1)/2 * l^2 f = l^3 (l-1) f / 2`.
- For `s'` on `(L ⊗ L) ⊗ (L ⊗ L) ⊗ F_4`: `l^2 (l^2 - 1)/2 * f = l^2 (l-1)(l+1) f / 2`.

The second minus the first is `l^2 (l-1) f / 2`. This is positive for `l >= 2`.

**3. Distance.** Let `p` and `q` be the `-1` eigenprojections of the involutions `W s W^*` and `s'`. They are projections of different finite rank on the same space, so `||p - q|| = 1`: the range of the larger one contains a unit vector orthogonal to the range of the smaller one. Hence `||W s W^* - s'|| = 2 ||p - q|| = 2`. QED

**4. A map that is only nearly unitary.** If `||W^* W - 1||` and `||W W^* - 1||` are below 1, then `W` is an invertible map between spaces of equal dimension, and its polar part is unitary and close to `W`. So steps 1 to 3 apply to the polar part.

**5. The average.** Divided by the dimension `l^4 f`, the difference of the ranks is `(l-1)/(2 l^2)`, about `1/(2l)`. So in the normalized norms the obstacle gets small when `l` grows.
