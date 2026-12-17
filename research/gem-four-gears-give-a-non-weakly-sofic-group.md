---
rg: 2
id: gem-four-gears-give-a-non-weakly-sofic-group
kind: route
title: If Higman's four relations force large matrices to collapse in rank, then Higman's group is not linear sofic over finite fields, and some group is not weakly sofic
target: non-weakly-sofic-group-exists
requires: [gem-four-gears-in-large-matrices-collapse, non-weakly-sofic-iff-non-finite-field-linear-sofic-group]
---
Let `H4` be Higman's group with generators `a, b, c, d`. It is not trivial, and `a` is not `1` in it (Higman).

Suppose `H4` embeds in a rank ultraproduct of groups `GL_n(F)`, `F` finite. Choose matrices that represent the images of the four generators.
Along the ultrafilter the four matrices of `gem-four-gears-in-large-matrices-collapse` have rank `o(n)`. By that claim, for every `delta > 0` the
rank of `a - 1` is at most `delta n` along the ultrafilter. So the embedding sends `a` to `1`, a contradiction.

Hence `H4` is a countable group that is not linear sofic over finite fields. By `non-weakly-sofic-iff-non-finite-field-linear-sofic-group` some
countable group is not weakly sofic. QED

**What this does not say.** It does not say that `H4` itself is not weakly sofic. The group that is not weakly sofic is a two-generator simple group
that contains `H4`.
