---
rg: 2
id: limits-of-computable-actions-need-not-be-covered-proof
kind: route
title: Add to one computable subshift an invariant bit for every machine that never stops; a computable cover would list these machines
target: limits-of-computable-actions-need-not-be-covered
requires: []
---

`G` acts on functions on `G` by `(g x)(k) = x(g^-1 k)`. A *clopen* set in `{0,1}^(G x N)` is a finite union of cylinders. If `U` is an EDS in `{0,1}^(G x N)` and `C` is clopen, then a program can confirm that `C` does not meet `U`, if this is so: `C` is compact, so finitely many of the listed cylinders cover it, and this is a finite check. We call this **(\*)**.

## 1. Finite groups

Let `G` be finite and let `X` be a wEDS of `G`. There is a continuous map `f` from the Cantor set `K` onto `X`. Let `G` act on `G x K` by `g (h, z) = (g h, z)`. This is an EDS, and `(h, z) -> h f(z)` is continuous, onto, and respects the action. ∎

From now on `G` is infinite. Let `g_1, g_2, ...` be a computable list of all elements different from 1, without repetition. Let `M_1, M_2, ...` be the list of all Turing machines, started on the empty tape.

## 2. The subshift X

The colours are `0, c, d, h`. Let `X` be the set of all `x: G -> {0, c, d, h}` with this feature: *if `x(g) = c`, `x(g g_e) = d` and `x(g g_j) = h`, then `M_e` stops after at most `j` steps.* So for each pair `(e, j)` with `j != e` for which `M_e` does not stop after at most `j` steps, one finite pattern is forbidden, and a program can list these patterns. So `X` is an effective subshift. It is not empty, since it contains the constant function 0.

We say that `x` *carries `e`* if `x(g) = c` and `x(g g_e) = d` for some `g`, and that `x` *has a flag* if it takes the value `h`.

**(1)** *If `M_e` never stops, then no `x` in `X` carries `e` and has a flag.* For let `x(g) = c`, `x(g g_e) = d` and `x(k) = h`. Then `k` is not `g`, so `k = g g_j` for some `j`, and `M_e` stops after at most `j` steps.

**(2)** *If `M_e` stops, then some `x` in `X` carries `e` and has a flag.* Let `M_e` stop after `t` steps. Since `G` is infinite, there is a `j >= t` with `j != e`. Put `x(1) = c`, `x(g_e) = d`, `x(g_j) = h`, and 0 elsewhere. The only triple that has to be tested is this one, and it is allowed.

## 3. The bits

For every `e` let `Y_e` be the set of all pairs `(x, s)` with `x` in `X` and `s` in `{0, 1}` such that `s = 1` if `x` carries `e`, and `s = 0` if `x` has a flag. `G` acts on `x` and leaves `s` alone. If we write `s` as a constant function on `G`, then `Y_e` is given by the rules for `X` and finitely many more: `s(g) = s(g a)` for the generators `a`; `s(g) = 1` if `x(g) = c` and `x(g g_e) = d`; `s(g) = 0` if `x(g) = h`.

Let `e_1, e_2, ...` be the numbers of all machines that never stop. For `n >= 0` let `Y^n` be the set of all `(x, s_1, ..., s_n)` such that `(x, s_i)` is in `Y_(e_i)` for `i = 1, ..., n`. This is an effective subshift. By (1), for every `x` in `X` and every `i` there is a value for `s_i`. So the map `Y^(n+1) -> Y^n` that forgets the last bit is onto. Let `Y` be the inverse limit, that is, the set of all `(x, s_1, s_2, ...)` with `(x, s_i)` in `Y_(e_i)` for all `i`. It is a wEDS, and `Y -> X` is onto.

## 4. No EDS covers Y

Suppose that `Y` is a factor of an EDS. Every EDS of `G` is a factor of one of dimension zero (Barbieri, Carrasco-Vargas and Rojas, https://arxiv.org/abs/2401.07973, Theorem A; `G` has a decidable word problem). So there is an EDS `U` in `{0,1}^(G x N)` and a continuous map `f` from `U` onto `Y` that respects the action. Let `p: U -> X` be the first coordinate of `f`. It is onto. The four sets `{u : p(u)(1) = a}`, for the colours `a`, are open and closed in `U`. So there are clopen sets `V_0, V_c, V_d, V_h` in `{0,1}^(G x N)` such that `p(u)(1) = a` if and only if `u` is in `V_a`, for all `u` in `U`. These four sets are a finite piece of information. Note that `p(u)(g) = p(g^-1 u)(1)`.

Consider the following program. It gets a number `e` and looks for a clopen set `C` such that none of the following clopen sets meets `U`:

- (a) for each generator `a` of `G`: the set of all `u` for which exactly one of `u` and `a u` is in `C`;
- (b) the set of all `u` that are in `V_c` and not in `C`, and for which `g_e^-1 u` is in `V_d`;
- (c) the common part of `V_h` and `C`.

By (\*) it can try all `C` at the same time, and it stops if there is one.

*If it stops, then `M_e` never stops.* Suppose that `M_e` stops. By (2) some `x` in `X` carries `e` and has a flag. Let `x = p(u)`. There are `g` and `k` with `x(g) = c`, `x(g g_e) = d`, `x(k) = h`. Then `g^-1 u` is in `V_c` and `g_e^-1 g^-1 u` is in `V_d`, so `g^-1 u` is in `C` by (b). And `k^-1 u` is in `V_h`, so it is not in `C` by (c). But by (a) the common part of `C` and `U` is invariant under `G`. This is a contradiction.

*If `M_e` never stops, then the program stops.* Now `e = e_i` for some `i`. The bit `s_i` of `f(u)` is a continuous function of `u` in `U`, and `G` does not change it. Choose a clopen `C` such that for `u` in `U`: `u` is in `C` if and only if this bit is 1. Then (a) holds. If `p(u)(1) = c` and `p(u)(g_e) = d`, then `p(u)` carries `e`, and the bit is 1; this is (b). If `p(u)(1) = h`, then the bit is 0; this is (c).

So this program stops exactly on the numbers of the machines that never stop. Such a program does not exist, because then one could decide which machines stop. ∎

## Remarks

- *Oracles.* Let `A` be a set of numbers, and suppose that `Y` is a factor of a closed invariant set `U` in `{0,1}^(G x N)` such that a program with the oracle `A` lists the cylinders in the complement of `U`. Then Section 4 gives a program with the oracle `A` that stops exactly on the numbers of the machines that never stop. The machines that stop can be listed without an oracle. So `A` decides the halting problem.
- *Where the maps onto are used.* The map `p` has to be onto `X`, for the first half of the argument in Section 4. Without this nothing can be said: every EDS has a map to the point `(0, 0, 0, ...)` of `Y`, which `G` does not move.
