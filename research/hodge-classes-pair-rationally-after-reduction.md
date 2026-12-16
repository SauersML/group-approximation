---
rg: 2
id: hodge-classes-pair-rationally-after-reduction
kind: claim
title: "A rational Hodge class on an abelian variety over the algebraic numbers with good reduction at a place above p pairs with each product of divisors of complementary degree on the reduction to a rational number, the same in l-adic cohomology for all l other than p and in crystalline cohomology (OpenAI)"
distinct_from:
  hodge-conjecture-for-cm-abelian-varieties: "That page says that Hodge classes on abelian varieties with complex multiplication are algebraic. This one is about all abelian varieties with good reduction, and about the reduction of their Hodge classes."
---

**ESTABLISHED (literature import)** by `hodge-classes-pair-rationally-after-reduction-citation`. The result is OpenAI's, not ours.

**Setting.** Let `Q^a` be the algebraic closure of `Q` in the complex numbers, `p` a prime, `w` a place of `Q^a` above `p`, `C_w` the completion at `w`, and `F` the algebraic closure of the field with `p` elements. Let `A` be an abelian variety over `Q^a` of dimension `d` with good reduction `A_0` over `F` at `w`. Let `0 <= r <= d`, and let `g` be a rational Hodge class in `H^(2r)(A(C), Q(r))`. It has specializations on `A_0`: `g_l` in the `l`-adic cohomology for every prime `l` other than `p`, and `g_p` in the crystalline cohomology with coefficients extended to `C_w`.

**Theorem.** For all Cartier divisors `D_1, ..., D_(d-r)` on `A_0` there is a rational number `q` such that the trace of `g_l c_1(D_1) ... c_1(D_(d-r))` is `q` for every `l` other than `p`, and the trace of `g_p c_1(D_1) ... c_1(D_(d-r))`, with crystalline Chern classes, is `q` in `C_w`. The trace sends the class of a zero-cycle to its degree.

**Corollary.** There is one algebraic cycle `z` on `A_0` of codimension `r`, with rational coefficients, whose class is `g_l` for every `l` other than `p` and `g_p` in crystalline cohomology. So for every cycle `y` on `A_0` of codimension `d - r` the traces of the products with the classes of `y` are all equal to the degree of `z.y`.

All primes `p` are allowed, also 2.

**What it does not say.** It does not say that the class `g` on `A` itself is algebraic. The cycle `z` lives on the reduction and is not claimed to be unique modulo rational equivalence. Different places of reduction are not compared.

Source: OpenAI, *Milne's rationality conjecture for abelian varieties*, 7 October 2026, https://github.com/openai/math/tree/main/preprints/Milnes-rationality-conjecture-for-abelian-varieties-October-7-2026
