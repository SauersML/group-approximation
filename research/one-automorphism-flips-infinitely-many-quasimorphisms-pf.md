---
rg: 2
id: one-automorphism-flips-infinitely-many-quasimorphisms-pf
kind: route
title: "Every quasimorphism on the tape group of T~ is an average of rotation numbers, and turning the line around changes the sign of the rotation number"
target: one-automorphism-flips-infinitely-many-quasimorphisms
requires: [tape-groups-multiply-bounded-classes]
---

Let `T~` be the group of all lifts to the real line of elements of Thompson's group `T`. We use the following facts; they are stated together in Example 6.12 of Fournier-Facio and Wade ([arXiv:2211.00800v2](https://arxiv.org/abs/2211.00800v2)), with reference to Section 5.1.3 of Calegari's book *scl*.

- `T~` is perfect. It is finitely generated, since it is an extension of the finitely generated group `T` by the integers.
- The space `Q(T~)` of homogeneous quasimorphisms is spanned by the rotation number `rot(g) = lim g^n(0)/n`, and `rot` is not 0: a translation by 1 has the rotation number 1.
- `phi(g)(x) = -g(-x)` is an automorphism of `T~`, of order two, and `rot(phi(g)) = -rot(g)`.

Let `G = W(T~) = C(X, T~) x| D` be the tape group. By parts 1 and 5 of `tape-groups-multiply-bounded-classes`, `G` is finitely generated and `Q(G)` has infinite dimension.

Put `a(f,d) = (phi o f, d)`. The action of `D` moves only the tapes, so it commutes with `f -> phi o f`. So `a` is an automorphism of `G`, and it has order two.

Let `q` be in `Q(G)`. By part 5 there is an invariant finite signed measure `m` on `X` with

    q(f)  =  integral of rot(f(x)) dm(x)      for all f in C(X, T~) .

Hence `q(a(f)) = -q(f)` for these `f`. The function `q + q o a` is a homogeneous quasimorphism on `G`, and it is 0 on `C(X, T~)`. By part 5 it is 0. So `q o a = -q`.

Now let `u` be an Aut-invariant quasimorphism on `G`, not necessarily homogeneous. Its homogenization `q(g) = lim u(g^n)/n` differs from `u` by a bounded function, and it is Aut-invariant as well. So `q = q o a = -q`, hence `q = 0`, and `u` is bounded. QED
