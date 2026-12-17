---
rg: 2
id: open-properties-need-only-one-host-proof
kind: route
title: "Proof: there are only countably many finitely presented groups"
target: open-properties-need-only-one-host
requires: []
---

**2 implies 1.** Let `K` be finitely presented with `Q` and SQ-universal. A countable group embeds in a quotient of `K`. This quotient is finitely generated and has `Q`.

**Every finitely generated group `N` with `Q` is a quotient of a finitely presented group with `Q`.** Let `x_1, ..., x_m` generate `N`, and let `l` be the number from the definition of "open". Let `K` be the group with generators `x_1, ..., x_m` whose relations are all the relations of length at most `l` that hold in `N`. There are finitely many. `N` is a quotient of `K`, so a word of length at most `l` that is 1 in `K` is 1 in `N`; and conversely by the choice of the relations. So `K` and `N` satisfy the same relations of length at most `l`, and `K` has `Q`.

**1 implies 2.** Up to isomorphism there are only countably many finitely presented groups. Let `K_1, K_2, ...` be those with `Q`. Suppose that none of them is SQ-universal. For each `i` choose a countable group `H_i` that embeds in no quotient of `K_i`. Let `H` be the direct sum of all `H_i`. It is countable. If `H` embeds in a finitely generated group `N` with `Q`, then `N` is a quotient of some `K_i`, so `H_i <= H` embeds in a quotient of `K_i`, a contradiction. (If there is no finitely presented group with `Q`, there is no finitely generated one either, by the second paragraph, and `H = 1` will do.) So `H` embeds in no finitely generated group with `Q`, and 1 is false. QED
