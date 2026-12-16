---
rg: 2
id: tester-host-bernoulli-shifts-lack-right-inverses-proof
kind: route
title: Every nontrivial Bernoulli shift over the host is isomorphic to one of entropy above log 4, where the spectral gap excludes approximate right inverses
target: tester-host-bernoulli-shifts-lack-right-inverses
requires:
  - spectral-gap-refutes-exactification-on-nonamenable-groups
  - burton-group-has-all-bernoulli-shifts-isomorphic
  - tester-host-has-zero-rokhlin-entropy
  - bernoulli-isomorphism-from-approximate-right-inverses
  - iid-density-iff-collapse-and-endomorphism-density
---

**The group.** `U` is countably infinite and has Rokhlin supremum `0`. So it is not amenable (item 7 of
`spectral-gap-refutes-exactification-on-nonamenable-groups`).

**Item 1.**
- Let `(M, ν)` be uniform on five points, so `H(ν) = log 5 > log 4`. By item 3 of the spectral-gap claim `X_ν` does not have ARI.
- `X_λ ≅ X_ν` over `U`, by item 2 of `burton-group-has-all-bernoulli-shifts-isomorphic`.
- ARI is an isomorphism invariant (definition in `bernoulli-isomorphism-from-approximate-right-inverses`). So `X_λ` does not have it.
- DENSE implies ARI (item 4 there). So `X_λ` does not have DENSE.

**Item 2.** `Fac_U(X_κ, X_λ)` is not empty, because the two shifts are isomorphic. If the generating partitions were dense in
`Ind_λ(X_κ)`, then `X_λ` would have DENSE, by item 4, (a) ⇒ (d), of `iid-density-iff-collapse-and-endomorphism-density`. This
contradicts item 1.

**The three claims.** Each of them asserts, for every countably infinite group with zero supremum and all finite bases of positive
entropy, what items 1 and 2 deny over `U`. For this it is enough to take bases of entropy above `log 4`; then Burton's theorem is not
needed, and items 3 and 5 of the spectral-gap claim apply directly.

**The other groups.** Let `G` be a countable group that contains `N x (Z/2 wr Z)`. All nontrivial Bernoulli shifts over `G` are
isomorphic (Burton). Over an infinite amenable group the base entropy is an invariant, so `G` is not amenable. The rest is as above.
