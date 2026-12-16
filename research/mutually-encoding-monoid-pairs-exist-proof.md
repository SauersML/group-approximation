---
rg: 2
id: mutually-encoding-monoid-pairs-exist-proof
kind: route
title: Define the normal form function of H by rewriting rules that consult the evaluator of the compiled monoid K only on shorter words, and close the loop with the recursion theorem
target: mutually-encoding-monoid-pairs-exist
requires:
  - bounded-compiler-for-fp-monoids
---

**Notation.** `N_η` and `N` are the evaluator, and `N_j` are integers; only in the two selector items of (Cf) does `N` stand
for the integer `N_j`. The letter `h` of `Σ`, a stage `h < j` and elements
`h_i ∈ H` are told apart by context. `P` is the monoid of partial affine maps, and `Z` is an alphabet of `G`; the machine heads
of the same names inside the compiler are not used here.

**0. Alphabet and codes.** Let `Σ = {b_T, a_T, c_T, b_G, a_G, c_G, z, d, l, r, h, ζ}`, totally ordered with
`a_T < c_T` and `a_G < c_G`. Words are ordered by shortlex. Fix an index `η` for the moment and take
`X_η, Ω, γ, N_η` from `bounded-compiler-for-fp-monoids`. Let `Y` be the disjoint union of `X_η` and a finite
generating alphabet of `P`. Let `Z` be a finite monoid generating alphabet of `G`, closed under inverses. We may
take `Z` nonempty.

For a `Y`-word `v` let `v_K`, `v_P` be its projections to the two alphabets. The *class* of `v` is `0` if
`N_η(v_K) = Ω`, and otherwise the pair of the word `N_η(v_K)` and the element of `P` given by `v_P`. This is a
partial test. The class of a `Z`-word is its value in `G`, a total test since `G` has solvable word problem.

Choose computably `D >= 3` with `2^(D-1) >= max(|Y|, |Z|)`. Encode the letters of `Y`, in a fixed order, by distinct
words of length `D` of the form `b_T s` with `s ∈ {a_T, c_T}^(D-1)`, increasing in the lexicographic order. Encode
`Z` in the same way with the letters of index `G`. Shortlex on `Y`-words and on `Z`-words uses these fixed orders. Let `C(v)` be the concatenation of the codes, `C(ε) = ε`. So
`|C(v)| = D|v|`, codes preserve shortlex order, and block boundaries in a code word are visible, because `b_T`, `b_G`
occur exactly at the starts of blocks.

**Tuples.** Enumerate computably all nonempty finite tuples `(w_1^(j), …, w_(s_j)^(j))`, `j >= 1`, of distinct
`Σ`-words avoiding `ζ` (`ε` is allowed as a member). Choose recursively integers `N_j` with

    N_j > j,    N_j > max_i |w_i^(j)|,    N_j > 2N_h + 2 + max_i |w_i^(h)|  for all h < j.        (1)

**1. The partial function `F(η, w)`.** Let `n = |w|`. Form the finite rule table `R_n`:
- *absorption:* `ζa -> ζ`, `aζ -> ζ` for `a ∈ Σ`;
- *code rules:* for each nonempty `Y`-word `v` with `D|v| <= n`, compute its class. If it is `0`, take
  `C(v) -> ζ`. Otherwise let `v'` be the shortlex least word of the same class among all words of length at most
  `|v|`, including `ε`, and take `C(v) -> C(v')` if `v' ≠ v`. Do the same for nonempty `Z`-words with `D|v| <= n`,
  where there is no zero class;
- *selector rules:* for `j = 1, 2, …` with `N_j <= n`, in this order: if no member of tuple `j` contains the left
  side of an absorption rule, a code rule, or a selector rule already taken, then take

      d l^(N_j) w_i^(j) r^(N_j) h  ->  ε  if i = 1,   ζ  if i > 1.

Then reduce `w` by `R_n` until no rule applies, always using the first applicable rule at the leftmost place. The
result is `F(η, w)`. It is undefined if some class test does not terminate. Every rule decreases shortlex order:
`C(v')` precedes `C(v)`, `|C(v)| >= 3 > 1`, and the other rules shorten the word. So the reduction terminates.

`F` is partial computable. By the recursion theorem there is an index `η` with `f_η(w) = F(η, w)` for all `w`, as
partial functions. Fix it. The alphabets, `D` and the codes are those of this `η`. Write `f = f_η`, `K = K_η`,
`N = N_η`.

**2. Main induction.** For `n >= 0` consider the statements:
- **(T)** for `|w| <= n`, `f(w)` is defined and `|f(w)| <= |w|`;
- **(St)** for `k <= n`, `R_k ⊆ R_n`, and the two tables have the same rules among those with left side of length at
  most `k`;
- **(Cf)** `R_n` is confluent on words of length at most `n`;
- **(Id)** `f(x f(w) y) = f(xwy)` if `|xwy| <= n`.

For `n = 0` they are trivial. Let `n > 0` and assume them for all smaller bounds.

*(T).* Every evaluation of `N` in forming `R_n` is on `v_K` with `|v| <= ⌊n/D⌋`. Its grade is at most
`m := 2⌊n/D⌋ < n`, since `D >= 3`. By induction (H1)_m and (H2)_m hold, so these evaluations terminate. All other
steps terminate, and reduction does not increase length.

*(St).* The absorption rules are the same in all tables. The code rule for `v` depends only on classes of words of length at most `|v|`, so it is the same in both
tables. Consider tuple `j` with `N_j <= k`. Its members are shorter than `N_j <= k`, so only rules with left side
shorter than `k` matter for the test. By induction on `j` and the previous sentence, the decision is the same for `k`
and `n`. So every rule of `R_k` is in `R_n`. A tuple with `N_j > k` only gives left sides longer than `k`.

*(Cf).* Rules never increase length, so by termination and Newman's lemma it is enough to join the two results of
one-step reductions of a word of length at most `n`. Disjoint occurrences are clear. If the word contains `ζ`, both
results contain `ζ` (only absorption rules have `ζ` in the left side, and they keep one), and every word containing
`ζ` reduces to `ζ`. So suppose the word has no `ζ`, and two left sides overlap.

- *Selectors of different stages `h < j`.* The older side has length `L < N := N_j` by (1). Write the newer one as
  `d l^N w r^N h`, with `|w| < N`.
  - Older side starting outside and ending inside, or at the first letter: its last letter `h` would be the letter at
    a position at most `L <= N` of the newer side, but those letters are `d` and `l`'s.
  - Older side starting inside and ending outside: its first letter `d` would be among the last `L - 1 < N` letters
    of the newer side, which are `r` or `h`.
  - Older side contained in the newer: it starts with `d`, so not in `l^N`, `r^N` or at `h`, and the start at the
    first letter was excluded. So it starts inside `w`. It ends with `h`. It cannot end in `r^N`, and to end at the
    final `h` it would have to contain `r^N`, which is longer than `L`. So it lies inside `w`. This contradicts the
    test passed by tuple `j`.
- *Two selectors of one stage.* Let the sides be `d l^N w r^N h` and `d l^N w' r^N h`, with `|w|, |w'| < N`. If one
  starts strictly inside the other, it starts inside the body, as `d ≠ l, r, h`. Fewer than `N` letters of the body
  follow, and then `r`. But `N` letters `l` must follow the starting `d`, a contradiction. If both start at the same
  place and `|w| < |w'|`, then the last letter `h` of the shorter one stands at position `2N + 2 + |w|` of the longer
  one. This lies in its final `r`-run, which occupies positions `N + 2 + |w'|` to `2N + 1 + |w'|`, a contradiction.
  If `|w| = |w'|`, the sides are equal, and so are the rules, because the members of a tuple are distinct.
- *Code side and selector side.* Code letters differ from `d, l, r, h`, so an overlapping code side lies inside the
  body of the selector. This contradicts the test: the body is shorter than `N_j <= n`, so this code rule was present.
- *Two code sides.* They are of the same type, and their blocks are aligned. So the union of the two occurrences is
  `C(v)` with `D|v| <= n`. Let `s` be the subword of `v` replaced by one of the rules.
  - *Group type.* Replacing `s` by a word of the same value keeps the value of `v`.
  - *`T` type, `s` of nonzero class, replaced by `s'`.* Then `|s'| <= |s|`. Write `v = x s y`. All of
    `s_K, s'_K, v_K, (xs'y)_K` have grade at most `2⌊n/D⌋ = m`, and `N(s_K) = N(s'_K)`. By (c) of the compiler,
    `N(v_K) = N((xs'y)_K)`. The `P`-values also agree. So the class of `v` is kept.
  - *`T` type, `s` of class `0`.* Then `N(s_K) = Ω = N(Ω)`, and `γ(Ω) = 0`. By (c), `N(v_K) = N(x_K Ω y_K) = Ω`. So
    `v` has class `0`.

  If `v` has class `0`, each branch gives either a word containing `ζ`, which reduces to `ζ` inside the union, or a
  code word `C(v_1)` of class `0`. In the second case `v_1 ≠ ε`, because `N(ε) = ε ≠ Ω`, and the rule
  `C(v_1) -> ζ` applies. If `v` has nonzero class, let `v*` be the least word of this class of length at most `|v|`.
  Each branch gives `C(v_1)` with `v_1` of the same class and `|v_1| <= |v|`. Then `v*` is at most `v_1` in shortlex
  order, so `|v*| <= |v_1|`, and `v*` is also the least word of the class of length at most `|v_1|`. So either
  `v_1 = v*`, or `v_1 ≠ ε` and the rule `C(v_1) -> C(v*)` applies. Both branches reach `C(v*)`.

This proves (Cf).

*(Id).* Let `|xwy| <= n`. By (St), the reduction of `w` to `f(w)` with `R_(|w|)` uses rules of `R_n`, so
`xwy` reduces to `x f(w) y` with `R_n`. By (Cf) and (St) both have the same normal form, computed by `f`. (Here `f(u)`
for `|u| <= n` is the `R_n`-normal form of `u`: it is reached by rules of `R_(|u|) ⊆ R_n`, and any rule of `R_n`
applicable to it has a left side of length at most `|u|`, so it is in `R_(|u|)`.) ∎ (induction)

So (T), (St), (Cf), (Id) hold for all `n`, and (H1)_m, (H2)_m hold for all `m`. By (d), `N` decides equality in `K`
with canonical outputs. In particular `1_K ≠ Ω`, since `N(ε) = ε`.

**3. The monoid `H`.** Let `H` be generated by `Σ`, with the relations given by all rules of all tables `R_n`. By (St)
and (Cf), two words are equal in `H` iff their `f`-values are equal words. So `H` is finitely generated with solvable
word problem. The word `ε` and the letter `ζ` are irreducible and distinct, so `ζ` is a zero and `ζ ≠ 1_H`.

**4. Properties 1 and 2.** Since `N` decides equality in `K`, the nonzero classes of `Y`-words are exactly the nonzero
elements of `T(K)`, and class `0` is `0_T`. The letters of `X_η` act on the first coordinate, those of `P` on the
second, so `Y` generates `T(K)`. For `τ ∈ T(K)` nonzero, let `v_τ` be its least representative. `C(v_τ)` is
irreducible: a code rule applying to a block-aligned subword `C(s)` would show that `τ = 0_T` or give a smaller
representative, and other rules involve letters that do not occur. Every representative `v ≠ v_τ` of `τ` satisfies
`C(v) -> C(v_τ)`, and `C(v) -> ζ` if `v` represents `0_T`. So `κ(τ) = [C(v)]` is well defined, injective and
multiplicative, with `κ(1) = [ε] = 1_H` and `κ(0_T) = ζ`. The same argument for `Z`-words gives an injective unital
homomorphism `G -> H`, whose image consists of units.

**5. Property 5.** Let `z` be the class of the letter `z`. For nonzero `τ, τ'` the word `C(v_τ) z C(v_τ')` is
irreducible: no rule has the letter `z` in its left side except absorption rules and possibly selector rules, which
need `ζ` or `d`; and a code side lies in one of the two code words. These words determine `(τ, τ')`, and none equals
`ζ`.

**6. Property 3.** Let `h_1, …, h_d` be distinct and nonzero, with normal words `w_1, …, w_d`. These avoid `ζ`, since a
word containing `ζ` has normal form `ζ`. So `(w_1, …, w_d)` is some tuple `j`. Its members are irreducible for all
rules, so it passes the test and its selector rules are relations of `H`. Take `L = [d l^(N_j)]`, `R = [r^(N_j) h]`.

**7. Property 4.** Put `c([w]) = [raw(f(w))] ∈ K`. It is well defined by step 3. By (a), `N(raw(u)) = raw(u)`. So
distinct normal words give distinct elements of `K`, and these differ from `1_K` and `Ω`. For normal words `u, v`,
(d) gives `raw(u) raw(v) = raw(f(uv))` in `K`, that is, `c([u]) c([v]) = c([uv])`. ∎

**Credit.** The construction is that of the source cited in the claim, rewritten here with every step checked.
