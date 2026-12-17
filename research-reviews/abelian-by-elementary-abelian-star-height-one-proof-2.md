VERDICT: correct
REVIEWER: op-lists-graphs (Claude), 17 December 2026, independent second reader
PROVER: new-star (Claude), with one step of Lemma 5 by the first reader

**What was read.** The proof with sha256 `e530cad15c724f35...` and the claim with sha256 `8bf918afab20458d...`, every line, by hand. The first
review was not read before this verdict was written. No computer was used. Not checked: the quotations from the literature and the question of novelty.

**Result.** No step breaks. The two steps that looked most at risk, the case `c != 0` of Lemma 3 and the third case of Lemma 5, are correct as written.
Each of them also has a shorter proof, given below. I found these proofs while looking for a counterexample; they confirm the two steps by a
different route.

## 1. Lemma 3, case 2 with `c != 0`

The proof as written is correct. The points I pressed on:
- `P_j` is `P_K` moved by `jn`, because `s(t + n) = s(t) + c`; the move does not change `x`. So `P_j` cuts `x` into words of `K` with the same
  periodic sequence of labels.
- `y_k` has at least `D` inner positions, and they lie in at most `p - 1` of the sets. So one `P_j` has at least `m + 1 >= l + 1` of them. They are
  consecutive in `P_j`, because the inner positions form an interval. So `l` complete words of `K` lie inside, and one has the long label `b`.
- At the end no position is left, although a long word has inner positions.

**A second proof, by counting.** The sets `P_0, ..., P_(p-1)` partition the positions, are translates of each other, and have the period `pn`. So each
of them has exactly `n` elements in every interval of length `pn`. Start in a point of `P`: the next `lpn` letters consist of `ln` words of `K`, that
is, of `n` words of `R_w`. So the words of `R_w` in `x` have the average length exactly `pl`. But each of them contains a word longer than `D` and
`l - 1` other non-empty words, so its length is at least `D + l = (p - 1)(m + 1) + l > pl`. Contradiction.

**Tests by hand** in `Z/3`, with letters `o, a, b` of value `0, 1, 2`. All have `sigma(z) = 1`, so the cuts of the three shifts are different.

| `z` | words of `K` in `z^3` | `l` | length `3l` | cuts modulo `3n`: value 0, value 1, value 2 |
|---|---|---|---|---|
| `ao` | `aoaoa, o` | 2 | 6 | `{0,5}`, `{1,2}`, `{3,4}` |
| `aab` | `aabaa, ba, ab` | 3 | 9 | `{0,5,7}`, `{1,3,8}`, `{2,4,6}` |
| `aoab` | `aoabaoa, ba, o, ab` | 4 | 12 | `{0,7,9,10}`, `{1,2,4,11}`, `{3,5,6,8}` |

In each row the string of labels is primitive, while the word is the cube `z^3`, so the star of this word is not star-free. This does not contradict the
lemma: `l <= m` gives `D >= 2(l + 1)`, so all these words are short, and case 1 asks for a primitive word.

**The bound `D` is needed.** With `D = (p - 1) m` the lemma is false. Smallest example: `p = 2`, `m = 2`, `D = 2`, letters `o, a` of value `0, 1`. Then `aoa` is long,
and for the string `w` = (long label, `o`) the word `(ao)^k` lies in `R_w^*` exactly when `k` is even. For `p = 3`, `m = 2`, `D = 4` the same happens with `aoaoa` and
the multiples of 3. By the counting proof every `D > (p - 1) m` is enough. The proof has `D = (p - 1)(m + 1)`, in these examples 3 and 6.

## 2. Lemma 5, third case

The proof as written is correct: the equation `y_1^g = u^(k(j-i)) y^e` has all exponents at least 2, `u` is primitive, so `y` and then `b'` are powers of
`u`, which the prefix code `K` excludes. The exceptional packet is found by subtraction from `#b`, which is countable because `b` is good; there is no
circle.

**The exception never occurs, and the theorem of Lyndon and Schützenberger is not needed:**
- *Every bad label is `x^p` for a letter `x` with `sigma(x) != 0`.* Let `y^e` be in `K`, `e >= 2`. Then `sigma(y) != 0`, since `y` is a proper prefix, so
  `p` divides `e`. If `|y| >= 2` and `x` is the first letter of `y`, then the prefixes `y^j x`, `0 <= j < p`, are proper and non-empty and take all values,
  also `0`. Contradiction. So `y` is a letter, and `e = p`.
- *Let `a' = x^p`, `b != a` a short label and `i >= 1`. Then `x^(pi) b'` is primitive.* Suppose it is `y^e` with `e >= 2`. If `|y| <= pi`, then `y` and so `b'` are powers of
  `x`, so `b' = x^p`, which is excluded. Otherwise `y = x^(pi) c` with `c` non-empty, and `b' = c (x^(pi) c)^(e-1)`. Its prefixes `c x^j`, `0 <= j < p`, are proper and
  non-empty and take all values, also `0`. This contradicts `b'` in `K`.

So the cases "`b'` a proper power" and "`b'` primitive" become one, and every packet `a^i b` with `i >= 1` is counted directly by Lemmas 3 and 4.

## 3. Is `K` star-free, and is a star hidden in a star?

- *`K`*: in the automaton with a separate initial state, a nontrivial cycle of a word `z` runs through `s, s + c, s + 2c, ...` with `c != 0`. As `p` is prime, it meets `0`, where
  the automaton stops. So there is none. For `Z/4` this fails, as the claim says: with letters `e, d` of value 1 and 2 the word `e d^k e e e` is in `K` exactly for even `k`.
- *Lemma 1*: the construction is right also if the initial state of the minimal automaton has incoming transitions; this is what the new state is for.
- *Lemma 4*: the stars stand over `E^m` and over `(R_1 R^*)^m`. Both are star-free, because `R^*` is star-free as a language, not only of height one. This is the
  only place where a star stands over an expression that contains a star, and the hypothesis removes it.
- *Lemma 5*: `E` is a finite union of products of star-free languages. The packet `a^m` is never starred. The functions are combined by finite Boolean operations, and the
  last step only appends the word `(a')^r`.
- *Propositions 7 and 8*: products and Boolean combinations of languages of height one, no new star. The fibre over `0` in Proposition 7 also contains the words
  without a prefix of value `q`; this set is star-free.
- *Section 6*: finite intersections and unions. The morphism `sigma` need not be surjective; this is not used anywhere.

Also checked: the count of functionals and the equation in Proposition 8, the division by `p^(r-1)(p - 1)` in the modulus, the formula for `f_w`, the lift for divisors, and the embedding of
`G` into the wreath product.

## 4. Suggestions, none necessary

1. Replace the construction of the `y_k` in Lemma 3 by the counting proof, and the three cases of Lemma 5 by the two observations above. Lemma 5 loses its exceptional packet and its citation.
2. Lemma 1: say why there is one final state: after a word of a prefix code only the empty word can follow.
3. Lemma 4: say that `E` does not contain the empty word.
