---
rg: 2
id: low-defect-models-of-v-have-exponential-size-proof
kind: route
title: "k disjoint swaps generate (Z/2)^k, all its nontrivial elements have the same rank, so 2^(k-1) divides that rank, and k may grow like a power of 1/D"
target: low-defect-models-of-v-have-exponential-size
requires: []
---

**Quoted theorems.**
- (Guba 2000, *Polynomial isoperimetric inequalities for Richard Thompson's groups F, T, and V*) The Dehn function of `V` is at most `A m^11 + A`. Guba's paper wasn't opened; the bound `n^11` is quoted with credit to Guba in Migliorini, arXiv:2410.23088, Section 1. Only "polynomial" matters.
- (Birget 2004, *The groups of Richard Thompson and complexity*, arXiv:math/0204292, Theorem 3.8(1)) An element of `V` given by a table with `m` rows has word length at most `A m log(m+1)`.

**Lemma (Kazhdan 1982; see also Burger, Ozawa, Thom, arXiv:1010.0565, Theorem 1.1).** Let `H` be a finite group and `f : H -> U(n)` with `||f(g)f(k) - f(gk)|| <= e <= 1/16` for all `g, k`. Then there is a homomorphism `rho : H -> U(n)` with `||rho(g) - f(g)|| <= 3e` for all `g`.

*Proof* (given by the second reader). Let `F(g)` be the average of `f(gh) f(h)^*` over `h` in `H`.
- Each term is within `e` of `f(g)`, so `||F(g) - f(g)|| <= e`.
- Put `a_h = f(gkh) f(kh)^*` and `b_h = f(kh) f(h)^*`. The averages of `a_h`, `b_h` and `a_h b_h` are `F(g)`, `F(k)` and `F(gk)`. So `F(gk) - F(g)F(k)` is the average of `(a_h - f(g))(b_h - f(k))` minus `(F(g) - f(g))(F(k) - f(k))`. Its norm is at most `2e^2`.
- `F(1) = 1` and `F(g)^* = F(g^-1)`. So `F(g)^* F(g)` is within `2e^2` of 1, and the unitary part `f'(g)` of `F(g)` is within `2e^2` of `F(g)`.
- So `f'` has defect at most `8e^2 <= e/2`, and it is within `e + 2e^2` of `f`.

Repeat this. The defects at least halve each time, the distances add up to less than `3e`, and the limit is a homomorphism. QED

**0. Words.** Let `D = D(U)`. For `g` in `V` let `pi(g)` be the value in `U` of a shortest word for `g`. If `g, h` have length at most `L`, then `||pi(g) pi(h) - pi(gh)|| <= Delta(4L) D`, where `Delta` is the Dehn function: the word `w_g w_h w_(gh)^-1` is a product of at most `Delta(4L)` conjugates of relators.

**1. The elements.** Let `k >= 1`. Cut the Cantor set into `2k + 1` cylinders `A_1, A_1', ..., A_k, A_k', B`. Let `a_i` exchange `A_i` and `A_i'` by prefix replacement. For a nonempty set `S` of indices let `a_S` be the product of the `a_i`, `i` in `S`. The `a_S` and 1 form a group `E_k = (Z/2)^k`.

*All `a_S` are conjugate to `a_1`, by an element `g_S` with a table of at most `4k` rows.* Cut `A_1` into `|S|` cylinders and send them to the `A_i`, `i` in `S`. Continue on `A_1'` so that `g_S a_1 = a_S g_S`. The complement of the support of `a_1` consists of `2k - 1` of our cylinders, that of `a_S` of at most as many, and at least one, `B`. Splitting cylinders on the second side gives equal numbers, so the complements can be matched too.

So all `a_S` and `g_S` have length at most `L = A' k log(k+1)`. Put `e = Delta(16 L) D`. All errors of products of at most four of these elements are at most `4e`.

**2. Equal ranks.** Suppose `e` is smaller than a constant `c_1 <= 1/16`, chosen below. By the lemma there is a representation `rho` of `E_k` on `C^n` with `||rho(a_S) - pi(a_S)|| <= 3e` for all `S`. The two exact involutions `rho(a_S)` and `pi(g_S) rho(a_1) pi(g_S)^*` are at distance at most `6e + 4e < 2`. So their `-1` eigenprojections are at distance below 1 and have the same rank. Hence there is one number `M` with

    rank of the -1 eigenspace of rho(a_S) = M,   for all nonempty S.

**3. Divisibility.** Let `lambda` be a nontrivial character of `E_k`. Its multiplicity in `rho` is

    2^(-k) ( n + sum over S nonempty of lambda(a_S) (n - 2M) ) = 2^(-k) ( n - (n - 2M) ) = M / 2^(k-1).

This is an integer.

**4. M isn't 0.** Suppose `M = 0`. Then `rho(a_1) = 1`, so `||pi(a_1) - 1|| <= 3e`. Let `a` be the exchange of the cylinders `[00]` and `[01]`. It is conjugate to `a_1` for every `k`, by an element with a table of at most `2k + 1` rows: two rows for the supports, and the complement of the support of `a` is one cylinder, which can be cut into `2k - 1`. So `a` and this element have length at most `L` too, for a suitable `A'`, and `||pi(a) - 1|| <= 3e + 4e`. As `V` is simple, each generator `x` is a product of conjugates of `a`; fix one such product for each `x`. As `D <= e`, we get `||U_x - 1|| <= C e` with `C` depending only on the presentation. If `C c_1 < eta`, this contradicts `max ||U_x - 1|| >= eta`.

So `M >= 1` and `n >= M >= 2^(k-1)`, whenever `e < c_1`.

**5. Choice of k.** If `D = 0`, then `e = 0`, and `n >= 2^(k-1)` for every `k`, which is impossible. So `D > 0`. We have `e <= A'' (k log(k+1))^11 D <= A''' k^12 D`. Put `x = (c_1 / (2 A'''))^(1/12) D^(-1/12)`. If `x >= 1`, let `k` be the integer part of `x`. Then `k >= x/2`, so `n >= 2^(x/2 - 1)`. If `x < 1`, then `x/2 - 1 < 0`, and the bound `n >= 2^(x/2 - 1)` holds anyway. This is the theorem with `c = (c_1 / (2 A'''))^(1/12) / 2`. QED

**Where finite size enters.** In step 2 (equal ranks at a distance below 2) and in step 3 (a multiplicity is a whole number).

**Earlier work on our main.** Steps 1 to 3 for a fixed `k` along a sequence of models are in `thompson-v-mf-models-overlap-disjoint-involutions-proof`, with the group acting by XOR on `2^k` cylinders. Its elements have words of length about `k 2^k`, which would only give a polynomial bound here. The disjoint swaps above have words of length about `k log k`.
