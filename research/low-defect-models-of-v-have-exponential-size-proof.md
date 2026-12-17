---
rg: 2
id: low-defect-models-of-v-have-exponential-size-proof
kind: route
title: "k disjoint swaps generate (Z/2)^k, all its nontrivial elements have the same rank, so 2^(k-1) divides that rank, and k may grow like a power of 1/D"
target: low-defect-models-of-v-have-exponential-size
requires: []
---

**What I am least sure of.** The exact wording of the three quoted theorems. They are quoted from memory or from later papers.
- (Guba 2000, *Polynomial isoperimetric inequalities for Richard Thompson's groups F, T, and V*) The Dehn function of `V` is at most `A m^11 + A`. The exponent 11 is as reported by later papers. Only "polynomial" matters.
- (Birget 2004, *The groups of Richard Thompson and complexity*) An element of `V` given by a table with `m` rows has word length at most `A m log(m+1)`.
- (Kazhdan 1982, *On epsilon-representations*) There is an absolute `c_0 >= 1` such that every map `f` from a finite group to `U(n)` with `||f(g)f(h) - f(gh)|| <= e <= 1/c_0` for all `g, h` is within `c_0 e` of a homomorphism. The constant doesn't depend on `n` or on the group.

**0. Words.** Let `D = D(U)`. For `g` in `V` let `pi(g)` be the value in `U` of a shortest word for `g`. If `g, h` have length at most `L`, then `||pi(g) pi(h) - pi(gh)|| <= Delta(4L) D`, where `Delta` is the Dehn function: the word `w_g w_h w_(gh)^-1` is a product of at most `Delta(4L)` conjugates of relators.

**1. The elements.** Let `k >= 1`. Cut the Cantor set into `2k + 1` cylinders `A_1, A_1', ..., A_k, A_k', B`. Let `a_i` exchange `A_i` and `A_i'` by prefix replacement. For a nonempty set `S` of indices let `a_S` be the product of the `a_i`, `i` in `S`. The `a_S` and 1 form a group `E_k = (Z/2)^k`.

*All `a_S` are conjugate to `a_1`, by an element `g_S` with a table of at most `4k` rows.* Cut `A_1` into `|S|` cylinders and send them to the `A_i`, `i` in `S`. Continue on `A_1'` so that `g_S a_1 = a_S g_S`. The complement of the support of `a_1` consists of `2k - 1` of our cylinders, that of `a_S` of at most as many, and at least one, `B`. Splitting cylinders on the second side gives equal numbers, so the complements can be matched too.

So all `a_S` and `g_S` have length at most `L = A' k log(k+1)`. Put `e = Delta(16 L) D`. All errors of products of at most four of these elements are at most `4e`.

**2. Equal ranks.** Suppose `e` is smaller than a constant `c_1`, chosen below. By Kazhdan's theorem there is a representation `rho` of `E_k` on `C^n` with `||rho(a_S) - pi(a_S)|| <= c_0 e` for all `S`. The two exact involutions `rho(a_S)` and `pi(g_S) rho(a_1) pi(g_S)^*` are at distance at most `2 c_0 e + 4e < 2`. So their `-1` eigenprojections are at distance below 1 and have the same rank. Hence there is one number `M` with

    rank of the -1 eigenspace of rho(a_S) = M,   for all nonempty S.

**3. Divisibility.** Let `lambda` be a nontrivial character of `E_k`. Its multiplicity in `rho` is

    2^(-k) ( n + sum over S nonempty of lambda(a_S) (n - 2M) ) = 2^(-k) ( n - (n - 2M) ) = M / 2^(k-1).

This is an integer.

**4. M isn't 0.** Suppose `M = 0`. Then `rho(a_1) = 1`, so `||pi(a_1) - 1|| <= c_0 e`. The group `V` is simple, and all `a_1` (for all `k`) are conjugate to one fixed involution `a`. So take instead of `a_1` the element `a`: the conjugator has a table of at most `4k` rows, so `||pi(a) - 1|| <= c_0 e + 4e`. Each generator `x` is a fixed product of conjugates of `a`, so `||U_x - 1|| <= C e` with `C` depending only on the presentation. If `C c_1 < 1`, this contradicts `max ||U_x - 1|| >= 1`.

So `M >= 1` and `n >= M >= 2^(k-1)`, whenever `e < c_1`.

**5. Choice of k.** We have `e <= A'' (k log(k+1))^11 D <= A''' k^12 D`. So `k` may be the integer part of `(c_1 / (2 A'''))^(1/12) D^(-1/12)`, if this is at least 1. This gives the theorem with a suitable `c`. If the number is below 1, take `c` so small that the exponent in the theorem is at most 0. QED

**Where finite size enters.** In step 2 (equal ranks at a distance below 2) and in step 3 (a multiplicity is a whole number).

**Earlier work on our main.** Steps 1 to 3 for a fixed `k` along a sequence of models are in `thompson-v-mf-models-overlap-disjoint-involutions-proof`, with the group acting by XOR on `2^k` cylinders. Its elements have words of length about `k 2^k`, which would only give a polynomial bound here. The disjoint swaps above have words of length about `k log k`.
