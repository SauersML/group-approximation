---
rg: 2
id: global-arthur-enhancements-exist
kind: claim
title: "If the Ramanujan-Arthur decomposition at full finite level holds, then for a split connected semisimple group over a function field the parameter of every excursion character that occurs on cuspidal functions comes from a homomorphism from SL_2 and a commuting one of the Weil group of weight zero (OpenAI)"
distinct_from:
  generic-ramanujan-for-exceptional-groups: "That page is about generic cuspidal functions, for exceptional groups. This one is about all excursion parameters that occur, and it has an assumption."
---

**ESTABLISHED (literature import)** by `global-arthur-enhancements-exist-citation`. The result is OpenAI's, not ours.

**Setting.** Let `X` be a smooth projective geometrically connected curve over `F_q` with function field `F`, let `G` be a split connected semisimple group over `F_q`, `D` an effective divisor on `X`, and `U` the complement of its support. Let `l` be a prime not dividing `q`, `E` the algebraic closure of `Q_l`, and `L` the dual group of `G` over `E`. Fix an embedding `j` of the algebraic numbers into `E` and put `a = j(sqrt(q))`. Let `C_D` be the finite-dimensional space of compactly supported cuspidal functions with values in `E` on `G(F)\G(A)/K_D`, where `A` is the ring of adeles of `F` and `K_D` is the full congruence subgroup of level `D`.

V. Lafforgue's excursion operators act on `C_D` through a commutative algebra. To every character `v` of this algebra that occurs in `C_D` belongs a continuous homomorphism `s` from `pi_1(U)` to `L(E)`, unique up to conjugation, whose image has reductive Zariski closure. Let `W` be the Weil group of `U`, that is, the elements of `pi_1(U)` of integral degree; the Frobenius at a closed point `x` has degree `d_x`, the degree of `x`.

**Assumption (Ramanujan-Arthur decomposition at finite level).** For every such `v` there is a unique nilpotent orbit `N` of `L` in its Lie algebra such that for every closed point `x` of `U` the semisimple class of `s(Frob_x)` is the class of `f_N(diag(a^(d_x), a^(-d_x))) c_x`. Here `f_N` from `SL_2` to `L` belongs to `N` by the Jacobson-Morozov theorem, and `c_x` is semisimple, commutes with the image of `f_N`, and is algebraic and conjugate into a compact subgroup at every complex embedding.

**Theorem.** Under this assumption there are, for every such `v`, an algebraic homomorphism `f` from `SL_2` to `L` and a continuous homomorphism `t` from `W` to the centralizer of `f(SL_2)` in `L(E)`, both defined over a finite extension of `Q_l`, such that after one conjugation of `s`

    s(w) = t(w) f(diag(a^(deg w), a^(-deg w)))      for all w in W.

The differential of `f` sends the upper triangular nilpotent matrix into `N`. The image of `t` has reductive Zariski closure. For every algebraic representation `r` of the split rational form of `L` of finite dimension and every closed point `x` of `U`, the eigenvalues of `r(t(Frob_x))` are images under `j` of algebraic numbers all of whose complex absolute values are 1.

**What it does not say.** The paper does not claim that the pair is elliptic, and it gives no classification of packets and no multiplicity formula.

Source: OpenAI, *Global Arthur Enhancements of Cuspidal Excursion Parameters*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Global-Arthur-Enhancements-of-Cuspidal-Excursion-Parameters-October-5-2026
