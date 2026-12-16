---
rg: 2
id: powers-amplify-the-error-of-matrix-imitation
kind: claim
title: If all direct powers of a countable group G can be imitated by matrices up to the fixed error 1/13, then G is hyperlinear; so for a group that contains a copy of its own square, one fixed quality is enough
distinct_from:
  fixed-quality-suffices-for-lamplighter-groups: that asks for the fixed quality on the lamplighter group over G; here the direct powers of G are enough, and no lamplighter group appears in the statement.
  brin-2v-has-an-absolute-error-floor: that needs a copy of the lamplighter group over the group inside the group; here a copy of the square is enough.
  small-central-extensions-have-a-fixed-quality: that shows where the amplification by powers is missing.
---
**Setting.** For a countable group `G` let `q(G)` be the smallest number `c >= 0` with the following property. For every finite subset `S` of `G` that contains 1, and every `eps > 0`, there are unitary matrices `u_x`, `x` in `S`, of some size, with `u_1 = 1`,

`||u_y u_z - u_(yz)||_2 <= c + eps` whenever `y, z, yz` are in `S`, and `|tr(u_y* u_z)| <= c + eps` for different `y, z` in `S`.

Here `tr` is the normalized trace and `||X||_2 = (tr X*X)^(1/2)`. So `q(G) = 0` means that `G` is hyperlinear, and `q(H) <= q(G)` for subgroups `H` of `G`. For every group `q(G) <= 3^(1/2) - 1 < 0.74`. `G^n` is the direct power, and `G wr Z` the lamplighter group over `G`. Fits, their error, and weight 1 are defined in `matrix-scores-fit-a-group-iff-hyperlinear`.

**Statement.** Let `G` be a nontrivial countable group.

1. *(The lamps are only powers.)* `q(G wr Z) = sup_n q(G^n)`.
2. *(Powers amplify.)* If `q(G^n) <= 1/13` for all `n`, then `G` is hyperlinear. So `sup_n q(G^n)` is either 0 or above `1/13`.
3. *(Groups that contain their square.)* If `G` has a subgroup isomorphic to `G x G`, then `q(G) = 0` or `q(G) > 1/13`.
4. *(An absolute floor.)* If `G` is not hyperlinear, then for some `n` there is a finite subset `S = S^(-1)` of `G^n` that contains 1, such that every fit of `S` with matrices of weight 1, of every size, has an error above `10^(-9)`. If `G` contains a copy of `G x G`, there is such a set in `G` itself.

**What it says.** How well can matrices imitate a group? If they cannot do it perfectly, then many independent copies of the group, side by side, make the failure visible at a fixed size, the same for all groups. The groups that contain their own square carry these copies inside them: Thompson's groups `F` and `V`, Brin's groups `nV`, Hall's universal locally finite group, and Higman's finitely presented group that contains all finitely presented groups. For them there is nothing between "perfectly" and "worse than 1/13". Both occur. `V`, and so its subgroup `F`, is sofic by a recent preprint (`thompson-v-is-sofic`), so `q(V) = 0`; `2V` is not hyperlinear (`brin-2v-trivial-maps-to-matrix-ideal-quotients`), so `q(2V) > 1/13`.

**The idea.** Look at the rooms `1, 2, 3, ...` of the direct sum of copies of `G` and let the room numbers go to infinity one after the other. In the limit only the order of the rooms matters, not their numbers. So the shift of the rooms is a symmetry of the imitation, and it can be added to it without any new error. This is an imitation of the lamplighter group, and for lamplighter groups a fixed quality is enough.

**What it does not say.** The numbers `1/13` and `10^(-9)` are not the best ones: `1/13` can be replaced by every number below `3^(1/2) - 1 = 0.732...`, but not by this number itself (`imitation-by-matrices-is-perfect-or-guessing`, with a longer proof). `n` in part 4 is not bounded. We do not know whether `q(G) <= 1/13` alone is enough for every `G`; `small-central-extensions-have-a-fixed-quality` shows what this would imply.

**Known before.** Checked 16 December 2026 (web searches, this repository). Limits in which only the order of the indices matters are standard (spreading models of Brunel and Sucheston). The rest is `fixed-quality-suffices-for-lamplighter-groups` and the literature named there. We found no version of parts 1 to 4.
