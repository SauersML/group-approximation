---
rg: 2
id: csp-for-mcgs-is-conjugacy-in-finite-quotients-proof
kind: route
title: An element of the congruence kernel lifts to one that commutes with all loops; approximate it by a mapping class
target: csp-for-mcgs-is-conjugacy-in-finite-quotients
requires: []
---

A hat denotes profinite completion. For subgroups `D <= H` the group `Gamma_D` is the preimage of `D` in `Aut(pi)`; `pi` is identified with the inner automorphisms, so `f a f^-1 = f(a)` for `f in Gamma_H`, `a in pi`. An element of `Aut(pi)` that commutes with all of `pi` is trivial, because `pi` has trivial centre.

## 1. Preparation

**(1.1)** *`1 -> pi^ -> Gamma_H^ -> H^ -> 1` is exact.* This is standard for a finitely generated normal subgroup `pi` whose profinite completion has trivial centre (Anderson).

For `n >= 1` let `K_n` be the intersection of all subgroups of index at most `n` in `pi`. It is characteristic of finite index, and each characteristic subgroup of finite index contains some `K_n`. The closure `K_n^` is the intersection of all open subgroups of index at most `n` in `pi^`, so it is characteristic in `pi^`, and `Out(pi^)` acts on `pi^/K_n^ = pi/K_n`. An automorphism of `pi` that is inner modulo `K_n` is inner modulo every characteristic `K` that contains `K_n`. So in all definitions it is enough to use the groups `K_n`.

**(1.2)** *`H` embeds in `H^` and in `Out(pi^)`.* By Grossman, for every `h != 1` in `Out(pi)` there is an `n` such that `h` is not trivial in `Out(pi/K_n)`. In particular `H` is residually finite.

**(1.3)** Let `C` be the kernel of `H^ -> Out(pi^)`. *`H` has the congruence subgroup property if and only if `C = 1`.* The groups `Out(pi/K_n)` separate the elements of `Out(pi^)`: an automorphism of `pi^` that is inner modulo each `K_n^` is inner, by compactness. So `C` is the intersection of the closures in `H^` of all congruence subgroups. If `H` has the property, this is the intersection of all open subgroups, so `C = 1`. If `C = 1` and `U` is an open subgroup of `H^`, then by compactness finitely many of these closures intersect inside `U`, and a finite intersection of congruence subgroups contains the kernel of `H -> Out(pi/K_n)` for one `n`.

**(1.4)** *Each `c in C` has a lift `c_1 in Gamma_H^` that commutes with every element of `pi^`.* A lift acts on `pi^` by an inner automorphism; multiply it by an element of `pi^`.

**(1.5)** Let `D` be a subgroup of finite index in `H`. The closure of `Gamma_D` in `Gamma_H^` is `Gamma_D^`, and it is the preimage of the closure `D^` of `D` in `H^`. Two finite tuples in `Gamma_D` are conjugate in all finite quotients of `Gamma_D` if and only if they are conjugate in `Gamma_D^`, by compactness. And `Gamma_D` meets `pi^` in `pi`, since `Gamma_D/pi = D` embeds in `D^`.

## 2. The main step

**(2.1)** *Let `c in C`, let `D` be a subgroup of finite index in `H`, and let `f in Gamma_H` have an image `h in H` with `c h^-1 in D^`. Then for every tuple `a` in `pi` the tuples `a` and `f(a)` are conjugate in `Gamma_D^`.*

Let `c_1` be as in (1.4). Then `d = c_1 f^-1` maps to `c h^-1 in D^`, so `d in Gamma_D^`. And `a = c_1 a c_1^-1 = d (f a f^-1) d^-1 = d f(a) d^-1`. The entries of `f(a)` lie in `pi`, so in `Gamma_D`.

As `H` is dense in `H^`, for each `c` and `D` there is such an `f`.

## 3. Proof of 1, first direction

Let the generating tuple `a` be distinguished in all `Gamma_D`.

*The congruence subgroup property.* Suppose `c != 1` in `C`. Choose `D` normal of finite index in `H` with `c` not in `D^`, and `f`, `h` as in (2.1). Then `h` is not in `D`. By (2.1) and since `a` is distinguished, `f(a) = g a g^-1` with `g in Gamma_D`. So `g^-1 f` commutes with `a`, hence with `pi`, and `f = g in Gamma_D`. So `h in D`, a contradiction. So `C = 1`.

*Congruence closed.* Let `h in Out(pi)` be an element that cannot be separated from `H` in any `Out(pi/K_n)`. Then, by compactness, the image of `h` in `Out(pi^)` lies in the closure of `H`, which is the image of `H^`. So there are `f in Aut(pi)` over `h` and `d in Gamma_H^` that induce the same automorphism of `pi^`. (Take any `d` over a suitable element of `H^` and change it by an element of `pi^`.) So `f(a) = d a d^-1`, and `f(a)` is a tuple in `pi`. As `a` is distinguished in `Gamma_H`, `f(a) = g a g^-1` with `g in Gamma_H`. So `f` and `g` agree on `pi`, `f = g`, and `h in H`.

## 4. Proof of 1, second direction

Let `H` have the congruence subgroup property and be congruence closed. Let `D` be of finite index in `H`, and let `b` be a tuple in `Gamma_D` with `b = d a d^-1`, `d in Gamma_D^`. The entries of `b` lie in `pi^` and in `Gamma_D`, so in `pi`, by (1.5). They generate a subgroup `B` of `pi` whose closure in `pi^` is `d pi^ d^-1 = pi^`. By Scott's theorem `B` is closed in the profinite topology of `pi`, so `B = pi`. So conjugation by `d` maps `pi` onto `pi`, and it gives an element `f in Aut(pi)` with `f(a) = b`.

The image `h` of `f` in `Out(pi)` has the same image in `Out(pi^)` as the image `d' in D^` of `d`. So `h` cannot be separated from `H`, and `h in H`. As `H^ -> Out(pi^)` is injective, `h = d'` in `H^`, so `h in D^` and `h in H`; as `D` has finite index in `H`, `D^` meets `H` in `D`. So `f in Gamma_D`, and `b = f a f^-1` is conjugate to `a` in `Gamma_D`.

## 5. Proof of 2

Let `F` be the finite group of all elements of `H` that preserve the conjugacy class of `a` in `pi`. By (1.2) `F` meets `C` trivially. Suppose `c != 1` in `C`. Then `c` is not in `F`, and as `F` is finite, there is a normal subgroup `D` of finite index in `H` such that `c` is not in `D^ F`. Choose `f`, `h` as in (2.1). As `a` is distinguished in `Gamma_D`, `f(a) = g a g^-1` with `g in Gamma_D`. So `g^-1 f` commutes with `a`, and its image in `H` lies in `F`. So `h in D F`, and `c in D^ h` lies in `D^ F`, a contradiction. So `C = 1`.

## 6. The consequences

*The whole group.* `Mod(S)` has index 2 in `Out(pi)`, and it is a congruence subgroup of `Out(pi)`, since the orientation can be read off from the action on `H_1(S;Z/3)`, which multiplies the intersection form by 1 or -1. So it is congruence closed. A loop `a` fills `S` if its geodesic cuts `S` into discs. The stabilizer of the free homotopy class of such a loop in `Mod(S)` is finite: the length of a filling loop is a proper function on Teichmueller space, so the stabilizer preserves a nonempty compact set, and `Mod(S)` acts properly discontinuously.

*If the property fails.* Take `c != 1` in `C`, a normal `D` with `c` not in `D^`, and `f` as in (2.1). Then `f` is not in `Gamma_D`, since otherwise `h in D` and `c in D^`. By (2.1), applied to the one-element tuples and to a generating tuple, all statements about finite quotients hold. For a generating tuple `a` the tuples `a` and `f(a)` are not conjugate in `Gamma_D`, as in Section 3. If `D` is chosen inside a torsion-free congruence subgroup `D_0` of `Mod(S)`, for example the kernel of the action on `H_1(S;Z/3)`, then `h in D_0`, because `c` lies in the closure of `D_0`. If `f(a) = g a g^-1` with a filling loop `a` and `g in Gamma_D`, then the image of `g^-1 f` in `D_0` has finite order, so it is trivial, and `h in D`, a contradiction. QED
