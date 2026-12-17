---
rg: 2
id: monster-manifold-dims-24-48-72-proof
kind: route
title: "The subgroup 7^{1+4} forces the Witten genus to vanish at the supersingular point in characteristic 7"
target: monster-manifold-dims-24-48-72
requires: [extraspecial-top-class-fixed-points]
---

**Notation.** `p` is a prime, `P = p^{1+2k}` extraspecial with centre `<z>`, and `M` is closed, connected and oriented, of dimension `2m`.

## Step 1. The top class does not extend

This is Theorem A of `extraspecial-top-class-fixed-points`: if `p` is odd, `z` acts non-trivially and `m < p^k`, then `H_P^{2m}(M; F_p) -> H^{2m}(M; F_p) = F_p` is zero.

## Step 2. From characteristic numbers to the Witten genus

**Theorem 3.** Let `p >= 5`, let `M` be string with a smooth action of `P` and `z` acting non-trivially, `m < p^k` and `m < p^2 - 1`. Assume

(S) the equivariant class `p_1(TM)` in `H_P^4(M; Z_(p))` is zero.

Then `W(M)` lies in the ideal `(p, E_{p-1})` of `Z_(p)[E_4, E_6]`.

*Proof.* By (S) the bundle `TM` over the Borel construction `M_hP` lifts to the fibre `B` of `p_1: BSO_(p) -> K(Z_(p), 4)`. At `p`, `B` is `BString`. Since `p_1` is additive over `Z_(p)`, the lift of `TM` also gives one of the stable normal bundle, which is what `MString` uses. So every `u` in `H^{2m}(BString; F_p)` gives a class in `H_P^{2m}(M; F_p)`, and `u[M] = 0` by Step 1. Hence the bordism class of `M` in `π_{2m} MString_(p)`, for the `p`-local string structure so chosen, has zero mod `p` Hurewicz image. `W(M)` does not depend on that choice: it is given by Pontryagin numbers, and `π_* tmf_(p) = Z_(p)[E_4, E_6]` has no torsion. By naturality `W(M)` in `π_{2m} tmf_(p)` has Adams filtration at least 1.

*Claim:* for `2m < 2(p^2 - 1)` the elements of filtration at least 1 in `π_{2m} tmf_(p)` are exactly those of `(p, E_{p-1})`. The ideal is contained in them, since `v_1` maps to the Hasse invariant `E_{p-1}` mod `p`, and `p` and `v_1` have filtration 1. For equality count: `tmf_(p)` is a wedge of shifted `BP<2>` ([arXiv:2405.00889](https://arxiv.org/abs/2405.00889), Theorem 1.9, `p >= 5`), where only the bottom class has filtration 0. In weights below `p^2 - 1` the generating function of the bottom classes is `(1 - x^{p-1}) / ((1 - x^4)(1 - x^6))`, which is also that of `F_p[E_4, E_6]/(E_{p-1})`. ∎

## Step 3. The monster at p = 7

The monster contains `N(7B) = 7^{1+4}:(3 x 2S_7)`, with `C(7B) = 7^{1+4}:2A_7` (ATLAS; R. A. Wilson, *The odd-local subgroups of the Monster*, J. Austral. Math. Soc. 44 (1988); [arXiv:2412.12182](https://arxiv.org/abs/2412.12182)). Let `P = 7^{1+4}`, so `k = 2`, and suppose the monster acts non-trivially on `M` as in Theorem 1. The action is faithful, so `z` acts non-trivially, and `m = 12n <= 36 < 48 < 49`.

**(S) holds.** Since `H^i(M; Z_(7)) = 0` for `i = 1, 2, 3` and `p_1(TM) = 0`, the equivariant `p_1` comes from a class `x` in `H^4(BG; Z_(7))`, where `G` is the monster. Its restriction to `P` is invariant under `N_G(P)`. We show that `N_G(P)` contains an element acting on `U = P/<z>` as a scalar of order 6.

The group `2A_7` centralizes `z` and acts faithfully on `U = 7^4`, preserving the commutator form. Its central involution `c` is `-1` on `U`: the `-1` eigenspace is non-zero and nondegenerate, so of dimension 2 or 4, and if it were 2, then `2A_7`, of order 5040, would act on it through `SL_2(7)`, of order 336; the kernel would be a normal subgroup without `c`, so trivial, which is impossible. `2A_7` is absolutely irreducible on `U`: over the algebraic closure every composition factor has `c = -1`, so it is faithful and, `2A_7` being perfect, not of dimension 1; dimension 2 is excluded by Dickson's list of subgroups of `SL_2`. The element of order 3 commutes with `2A_7`, so it is a scalar on `U`, and it acts non-trivially on `<z>`, because `N(7B)/C(7B)` has order 6. Together with `c` this gives a scalar `a` of order 6 on `U`, acting by `a^2` on `<z>`.

In the spectral sequence of `<z> -> P -> U` the terms for `H^4(BP; Z)` are `H^4(U; Z)`, `H^2(U; <z>^*)` and `H^0(U; Sym^2 <z>^*)`, where `a` acts by `a^{-w}` with `w` in `{2, 3, 4}`, `{3, 4}` and `{4}`. None of these is 0 mod 6. So the invariants of `a` in `H^4(BP; Z)` are zero, and `x` restricts to zero on `P`.

**Contradiction.** By Theorem 3, `W(M) = Δ^n j_n` is in `(7, E_6)`. Modulo `(7, E_6)` we have `Δ = E_4^3/1728` and `j = 1728`, so `Δ^n j_n = (E_4^3/1728)^n j_n(1728)`.

* `n = 1`: `j_1(1728) = 984 ≡ 4` mod 7.
* `n = 2`: `j_2 = j^2 - 1488j + 159768`, `j_2(1728) = 574488 ≡ 5` mod 7.
* `n = 3`: `j_3 = j^3 - 2232j^2 + 1069956j - 36866976`, `j_3(1728) = 307081056 ≡ 2` mod 7.

A second way: 1728 is the only supersingular `j` in characteristic 7, so `j_n(1728) ≡ σ_1(n) · 984 ≡ 4, 12, 16` mod 7, since `n` is prime to 7. These are the same values. None is zero. ∎
