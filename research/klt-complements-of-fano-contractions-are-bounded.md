---
rg: 2
id: klt-complements-of-fano-contractions-are-bounded
kind: claim
title: Over algebraically closed fields of characteristic zero, Fano contractions with epsilon-log canonical total space of dimension d have, near every closed point of the base, a klt complement of index bounded in terms of d and epsilon; over C the same holds for epsilon-lc pairs of Fano type with nef anti-log canonical divisor and coefficients in a finite rational set, with a bound that also depends on this set (OpenAI)
---

**ESTABLISHED (literature import)** by `klt-complements-of-fano-contractions-are-bounded-citation`. The result is OpenAI's, not ours.

A *contraction* is a projective surjective morphism `f: X -> Z` of normal integral varieties with `f_* O_X = O_Z`. `X` is *of Fano type* over `Z` if there is an effective rational divisor `C` such that `(X, C)` is klt and `-(K_X + C)` is ample over `Z`. A pair is *epsilon-lc* if all its log discrepancies are at least `epsilon`.

**Theorem.** For every integer `d > 0` and rational `epsilon > 0` there is an integer `N > 0` such that the following holds over every algebraically closed field of characteristic zero. Let `f: X -> Z` be a contraction with `dim X = d`, `K_X` Q-Cartier, `X` epsilon-lc and `-K_X` ample over `Z`. Then for every closed point `z` of `Z` there are an effective rational divisor `B` on `X` and an open neighbourhood `U` of `z` such that
`(X, B)` is klt over `U` and `N (K_X + B)` is Cartier and linearly equivalent to 0 on `f^(-1)(U)`.

**Theorem** (with boundary, over the complex numbers). For every `d > 0`, real `epsilon > 0` and finite set `I` of rational numbers in `[0, 1]` there is an integer `M > 0` with the following property. Let `(X, D)` be an epsilon-lc pair of dimension `d` with coefficients in `I`, and `f: X -> Z` a contraction of quasi-projective varieties such that `X` is of Fano type over `Z` and `-(K_X + D)` is nef over `Z`. Then for every closed point `z` of `Z` there is an effective rational divisor `D' >= D`
such that, after shrinking `Z` around `z`, the pair `(X, D')` is klt and `M (K_X + D')` is Cartier and linearly equivalent to 0.

**Theorem** (second paper). For every `d > 0` and real `epsilon > 0` there is a real `t > 0` such that the following holds over every algebraically closed field of characteristic zero. Let `(X, B)` be an epsilon-lc pair of dimension `d` with effective rational boundary, `f: X -> Z` a contraction of quasi-projective varieties with `X` of Fano type over `Z`, `dim Z > 0` and `-(K_X + B)` nef over `Z`. Then for every closed point `z` of `Z` there is a nonzero effective Cartier divisor `D` on an open
neighbourhood `U` of `z`, with `z` in its support, such that `(X, B + t f^* D)` is log canonical over `U`.

**What it does not say.** The numbers `N`, `M` and `t` are not explicit. The complement is klt, and then even `1/N`-lc, since `N (K_X + B)` is Cartier (in the second theorem `1/M`-lc); it is not claimed that it is epsilon-lc with the given `epsilon`.

Source: OpenAI, *Bounded klt complements for Fano contractions*, 25 September 2026, https://github.com/openai/math/tree/main/preprints/Bounded-klt-complements-for-Fano-contractions-September-25-2026

Source: OpenAI, *Uniform Cartier sections for Fano type contractions*, 25 September 2026, https://github.com/openai/math/tree/main/preprints/Uniform-Cartier-sections-for-Fano-type-contractions-September-25-2026
