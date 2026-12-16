---
rg: 2
id: nonce-twisted-factor-from-trivial-cocycle
kind: route
title: The trivial cocycle on a nonhyperlinear group with infinite conjugacy classes
target: non-ce-twisted-group-factor-exists
requires: [binary-leavitt-is-fp-simple-kazhdan-nonhyperlinear]
---

Let `Gamma = L_(F_2)(1,2)^x` and `omega = 1`. Then `L_omega(Gamma) = L(Gamma)`. If it were Connes embeddable, `Gamma` would embed in the unitary group of a tracial matrix ultraproduct and
would be hyperlinear, contrary to the required claim. So `L_omega(Gamma)` is not Connes embeddable.

It is a factor: `Gamma` is infinite, simple and nonabelian. An element with a finite conjugacy class has a centralizer of finite index, hence a normal subgroup of finite index that
centralizes it. By simplicity and infinity this subgroup is `Gamma`, so the element is central, and the center of `Gamma` is trivial. So all nontrivial conjugacy classes are infinite. QED
