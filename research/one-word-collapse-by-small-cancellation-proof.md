---
rg: 2
id: one-word-collapse-by-small-cancellation-proof
kind: route
title: "Make every generator a product of conjugates of one word, with relators in general position over a free product"
target: killing-one-word-collapses-a-rel-hyperbolic-overgroup
requires: []
---

## The construction

Let `Γ = ⟨y_1, …, y_r | S⟩` be a finite presentation and `c` a word in the `y_i`. Take a new letter `t`, put `y_0 = t` and
`m = 20`. For `0 ≤ i ≤ r` put

    a_{i,j} = 4^(im + j)  for 1 ≤ j ≤ m-1,    A_i = a_{i,1} + … + a_{i,m-1},    a_{i,m} = -A_i,
    U_i = c t^{a_{i,1}} c t^{a_{i,2}} … c t^{a_{i,m}}.

Let `D = D(Γ, c)` be the group with generators `y_1, …, y_r, t` and relations `S` and `y_i = U_i` for `0 ≤ i ≤ r`. This
presentation is computed from the given one and `c`.

## If `c = 1` in `Γ`

The exponents `a_{i,1}, …, a_{i,m}` have sum `0`. So `U_i = 1` in `D`, and all generators `y_i` and `t` are trivial. Hence
`D = 1`.

## If `c ≠ 1` in `Γ`

Let `F = Γ * ⟨t⟩`, and write elements of `F` in normal form. Its factors in `Γ` and in `⟨t⟩` are called syllables. The
relators `y_i^{-1} U_i` have the following cyclic normal forms.

- `i = 0`: the last syllable absorbs `t^{-1}`. The syllables in `⟨t⟩` have exponents `a_{0,1}, …, a_{0,m-1}, -(A_0 + 1)`, and
  all others are `c`. There are `2m` syllables.
- `i ≥ 1` and `y_i ≠ c` in `Γ`: one syllable is `y_i^{-1} c`, all others in `Γ` are `c`, and the exponents are
  `a_{i,1}, …, a_{i,m-1}, -A_i`. There are `2m` syllables.
- `i ≥ 1` and `y_i = c` in `Γ`: the first `c` cancels, and the exponents are `a_{i,1} - A_i, a_{i,2}, …, a_{i,m-1}`. There
  are `2m - 2` syllables.

**All exponents that occur, over all relators and all places, have different absolute values.** Look at the digits in base 4.
The digits of `|exponent|` are `0` or `1`. For `a_{i,j}` there is exactly one digit `1`, in place `im + j`. For `A_0 + 1`,
`A_i` and `A_i - a_{i,1}` there are at least `m - 2 = 18` digits `1`, and all of them, except the last digit of `A_0 + 1`,
lie in the places `im + 1, …, im + m - 1`. These sets of places are disjoint for different `i`, and for one `i` only one of
these long exponents occurs.

**Small cancellation.** Let `R` be the set of all weakly cyclically reduced conjugates of the relators and their inverses, as
in Lyndon and Schupp, *Combinatorial Group Theory*, Section V.9. Let `r ≠ r'` be in `R`, with `r = b x` and `r' = b x'` in
semi-reduced form. Suppose that an inner syllable of `b`, neither the first nor the last, is a power of `t`. It is then a
full syllable of the cyclic normal forms of both `r` and `r'`. Its exponent determines the relator, the sign and the place.
So `r` and `r'` come from the same cyclic word, and start in the same syllable of it. They start with the same part of this
syllable, because `b` has at least three syllables and so its first one is the first syllable of both. Hence `r = r'`, a
contradiction. So no inner syllable of `b` is a power of `t`. Since syllables alternate, `b` has at most `3` syllables. Every
element of `R` has at least `2m - 2 = 38` syllables, and `3 < 38/10`. So `R` satisfies `C'(1/10)`.

By Lyndon and Schupp, Theorem V.9.3, a nontrivial element `w` of `F` that is trivial in `D` contains, in its normal form,
more than `1 - 3/10 = 7/10` of some element `r` of `R`. An element of `Γ` or of `⟨t⟩` has only one syllable. So both factors
embed in `D`. Now replace this part of `w` by the inverse of the rest of `r`. The number of syllables drops, since the part
has more than `26` syllables and the rest at most `13` (a syllable cut in two costs at most two more). So `w` is a product of
at most `|w|` conjugates of relators in `F`, where `|w|` is the number of its syllables. This says that `D` has a finite
presentation relative to `Γ` with linear relative Dehn function. By Definition 2.35 of Osin, *Relatively hyperbolic groups*
([arXiv:math/0404040](https://arxiv.org/abs/math/0404040), Memoirs AMS 843), `D` is hyperbolic relative to `Γ`.

His Corollary 2.41 says: if `G` is hyperbolic relative to finitely many finitely presented subgroups, and `f` is an
isoperimetric function of all of them, then the function `f̄(n) = max (f(a_1) + … + f(a_i))`, over all `a_1 + … + a_i = n`,
is an isoperimetric function of `G`. If `f(a) + f(b) ≤ f(a + b)`, then `f̄ = f`. This proves Part 1.

## Part 2

(a) implies (b): a group is trivial if and only if its generators are.

(b) implies (c): being trivial is a Markov property of `𝒞`. Take `A_+ = 1`, and for `A_-` any nontrivial group in `𝒞`.

(c) implies (a): let `P` be a Markov property with groups `A_+` and `A_-`, solvable on `𝒞`. Let a finite presentation of a
group `Γ` in `𝒞` and a word `c` be given. Consider

    E = D(Γ * A_-, c) * A_+ .

If `c = 1` in `Γ`, then `E` is isomorphic to `A_+` and has `P`. If `c ≠ 1` in `Γ`, then `c ≠ 1` in `Γ * A_-`, which lies in
`𝒞`. By Part 1 the group `D(Γ * A_-, c)` is hyperbolic relative to it, so it lies in `𝒞`, and so does `E`. Moreover `E`
contains `A_-`, so it does not have `P`. In both cases `E` is in `𝒞`, and the algorithm for `P` tells us whether `c = 1`.

**The two examples.** *Dehn function at most `K n^d`, for some `K`.* The function `K n^d` with `d ≥ 1` satisfies
`f(a) + f(b) ≤ f(a + b)`. A free product of two groups is hyperbolic relative to its two factors, so Corollary 2.41 covers
free products and Part 1 together. The equivalence of isoperimetric functions replaces `f(n)` by `K' f(K' n) + K' n + K'`,
which is at most `K'' n^d` for `n ≥ 1`. *Solvable word problem.* A finitely presented group has solvable word problem if and
only if it has a computable isoperimetric function `f`. Then `f̄` is computable too.
