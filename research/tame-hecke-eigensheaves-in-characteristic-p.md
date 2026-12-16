---
rg: 2
id: tame-hecke-eigensheaves-in-characteristic-p
kind: claim
title: "On a curve in characteristic p, a Zariski dense local system with regular unipotent tame monodromy at one point has a perverse Hecke eigensheaf with Borel level at this point, under conditions on p (OpenAI)"
distinct_from:
  restricted-geometric-langlands-in-characteristic-p: "That page is about an equivalence of categories for local systems without ramification. This one gives single eigensheaves for local systems with ramification at marked points."
---

**ESTABLISHED (literature import)** by `tame-hecke-eigensheaves-in-characteristic-p-citation`. The result is OpenAI's, not ours.

**Setting.** Let `k` be the algebraic closure of a finite field `F_q` of characteristic `p`, let `l` be a prime different from `p`, and let `E` be the algebraic closure of `Q_l`. Let `X_0` be a smooth projective geometrically connected curve over `F_q` of genus at least 2 with a rational point `x_0`; write `X` and `x` for both over `k`, and `U` for `X` without `x`. Let `G` be a simple simply connected group of positive rank with a Borel subgroup `B`, both over `k` and coming from split groups over `F_q`. Let `G'` be the dual group over `E`.

**Conditions on `p`.** (1) The Lie algebra of `G` has a nondegenerate `G`-invariant symmetric form that stays nondegenerate on the centre of the Lie algebra of every Levi subgroup. (2) For every Levi subgroup `M` with maximal torus `T` and Weyl group `W`, restriction from the invariant polynomials on `Lie(M)` to the `W`-invariant polynomials on `Lie(T)` is an isomorphism. (3) The scheme-theoretic centralizer in `G` of every semisimple element of `Lie(G)` is a Levi subgroup. (4) Over every extension field of `k`, every nilpotent element lies in the Lie algebra of the unipotent radical of a parabolic subgroup over this field.

**Theorem.** Let `s` be a continuous homomorphism from the etale fundamental group of `U` to `G'(L)`, with `L` finite over `Q_l` and with Zariski dense image. Suppose that it kills wild inertia at `x` and sends an element `c` of the inertia group to `exp(t(c) N)`, where `t` is a tame quotient map to `Z_l` and `N` is a regular nilpotent element. Then on the stack of `G`-bundles on `X` with a reduction to `B` at `x` there is a nonzero `E`-adic sheaf `M`, perverse and constructible on every smooth chart of finite type, with singular support in the global nilpotent cone with level at `x`, and with isomorphisms

    Hecke_(I, (V_i))(M)  =  M x (product over i in I of (V_i)_s)        on the product with U^I

(external products) for every finite set `I` and all representations `V_i` of `G'`. They are natural and compatible with the unit, convolution, permutations and fusion along all diagonals.

**Two more papers**, both for `G = SL_n` with `n >= 2` and `p > n`:

- [*Tame Hecke Eigensheaves with Several Marked Points*](https://github.com/openai/math/tree/main/preprints/Tame-Hecke-Eigensheaves-with-Several-Marked-Points-October-5-2026), 5 October 2026: the same for two or more rational points, with Borel level at each of them, and with any nilpotent `N_i`, also 0, at the `i`-th point.
- [*Frobenius Structures on Tame Hecke Eigensheaves*](https://github.com/openai/math/tree/main/preprints/Frobenius-Structures-on-Tame-Hecke-Eigensheaves-October-5-2026), 5 October 2026: if in the case of one point `s` comes from a continuous homomorphism of the fundamental group of `X_0` without `x_0`, whose restriction to `U` has Zariski dense image, then for some `m >= 1` there is such an `M` with a Frobenius structure over the field with `q^m` elements, and the isomorphisms respect it.

**What it does not say.** The first theorem claims no Frobenius structure. Uniqueness of `M` is not part of the statements.

Source: OpenAI, *Constructible tame Hecke eigensheaves in positive characteristic*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Constructible-tame-Hecke-eigensheaves-in-positive-characteristic-October-5-2026
