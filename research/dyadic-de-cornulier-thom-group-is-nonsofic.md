---
rg: 2
id: dyadic-de-cornulier-thom-group-is-nonsofic
kind: claim
title: The dyadic de Cornulier--Thom group is not sofic (Burton--Juschenko)
distinct_from:
  hyperlinear-nonsofic-group: that is the existence statement answering Pestov's Question 3.4; this names the group, so that other claims can use its structure.
---

Let `R = Z[1/2]`. `K_0(R)` is the group of block upper triangular `8 x 8` matrices over `R` with diagonal blocks `1, B', B, 1`, where
`B', B` lie in `SL_3(R)`. Put `z(t) = I + t E_18` and `K = K_0(R)/z(Z)`. Then `K` is not sofic.

**Trust.** An unrefereed preprint of December 2026. The same authors state in Remark 2.3 that the analogous group over `Z[1/l]` is nonsofic for every prime `l`;
that remark is not part of this claim. The Lean proof mentioned in the paper covers only the existence of some hyperlinear nonsofic group, not this group.
