---
rg: 2
id: monotone-rules-on-a-line-have-at-most-one-fast-phase-proof
kind: route
title: "Fill the holes once with the smallest letter and compare from above and below"
target: monotone-rules-on-a-line-have-at-most-one-fast-phase
requires:
  - a-line-has-at-most-one-fast-phase
---

Setting as in `monotone-rules-on-a-line-have-at-most-one-fast-phase`. `q = log(1/p)`. Lemmas 1, 2 and 4 and Sections 5 and 6 are those of `a-line-has-at-most-one-fast-phase-proof`. There the constant in (Fb) is used in two places only: in Lemma 2 for one fixed length `l`, and in Lemma 3. We need Lemma 2 only for single places, and we replace Lemma 3.

**Lemma 2 for single places.** Let `H >= 6rq/g` be an integer, and `V`, `V^-`, `w`, `N` and `s = ceil(3qw/g)` as in Section 2 there. There is a function `d(w) -> 0`, depending only on `C, g, r, p`, such that for every start with a law that agrees with `nu` on `V^-`, every letter `a` and every place `j` for which all places within distance `rs` of `j` lie in one of the `N` intervals of `V`, the probability of `{x_j >= a}` at time `s` differs from `nu(x_j >= a)` by at most `d(w)`. This is the proof there with `l = 1`, `T* = 0` and `A = {x_j >= a}`, and with (F1) in place of (Fb).

**The common noise.** Take independent uniform numbers in `[0,1]`, one for each place and each time `>= 1`. If the state before is `x` and the number at `i` is `u`, let the new letter at `i` be the largest `a` such that the probability of a letter `>= a` at `i` from `x` is at least `u`. This gives the right law from every start. And since the rule is monotone, `x <= x'` at one time implies the same at all later times, if both use the same numbers.

**Lemma M (one round).** Let `X_0` be a state whose law agrees with `nu` on `V^-`; elsewhere anything is allowed. Then one can construct a state `U_s` with the law `nu`, using the path of `X` up to time `s` and extra randomness, such that for every place `j` as above

`Prob( X_s(j) ≠ U_s(j) ) <= 3k d(w)`.

*Proof.* Let `U_0 = X_0` on `V^-`, and choose the other letters of `U_0` with the conditional law of `nu` given these. So `U_0` has the law `nu`. Let `Y_0 = X_0` on `V^-` and `Y_0 = 0` elsewhere. Then `Y_0 <= X_0` and `Y_0 <= U_0`. Let all three run with the same numbers. So `Y_s <= X_s` and `Y_s <= U_s`, and `U_s` has the law `nu`, since `nu` is stationary.

The laws of `X_0` and of `Y_0` both agree with `nu` on `V^-`. So by Lemma 2 the probabilities of `{X_s(j) >= a}` and of `{Y_s(j) >= a}` both differ from `nu(x_j >= a)` by at most `d(w)`. Two letters `y <= z` that are different satisfy `z - y >= 1`, and the mean of a letter is the sum over `a = 1, ..., k` of the probabilities that it is `>= a`. Hence

`Prob(X_s(j) ≠ Y_s(j)) <= E(X_s(j) - Y_s(j)) <= 2k d(w)`, and `Prob(U_s(j) ≠ Y_s(j)) <= E(U_s(j) - Y_s(j)) <= k d(w)`.

Finally, given the path of `X`, the rest (`U_0` and the numbers, and with them `U_s`) can be drawn afterwards with extra randomness from its conditional law. []

**Lemma 4 for monotone rules.** For every `e > 0` there are `w_0` and `M_0`, depending only on `e, k, C, g, r, p`, such that for all `w >= w_0`, `M >= M_0` and all patterns `V` the state `U_s` of Lemma M differs from `X_s` on average in at most `e|V|` places of `V`.

*Proof.* All places of `V` except at most `2rsN` satisfy the condition of Lemma M. So the mean number of different places is at most `3k d(w)|V| + 2rsN`. Here `s <= 3qw/g + 1` and `N <= |V|/(Mw)`. So it is at most `(3k d(w) + 2r(3q/g + 1)/M)|V|`. []

**The end.** Sections 5 and 6 there use only Lemma 1, Lemma 4 and that `nu` and `mu` are stationary. Lemma 1 holds for every rule with positive rates. So they give parts 1 and 2 word for word.

If `mu` forgot the window of an event `A` with `mu(A) ≠ nu(A)` exponentially fast, with any constant times a power of `L`, then `m_t = 2( mu(B and A_t) - mu(B)mu(A) )` with `B = {x : P_t(x,A) > mu(A)}`, an event on an interval whose length is linear in `t`, would be exponentially small. This contradicts part 2. The same holds for `A = {x_j >= a}` and (F1). Since `mu ≠ nu`, there is such an `A` on some finite interval, and if the letter at `j` has different laws, there is one of the form `{x_j >= a}`.

**The largest and the smallest phase.** `nu^+` exists, since the laws from the start "`k` everywhere" decrease in time; it is stationary, and every stationary measure lies below it. In the same way `nu^-` lies below every stationary measure. So there is a coupling of the two with `x^- <= x^+`. If every single letter had the same law under both, then `E(x^+_j - x^-_j) = 0` for all `j`, and the two would be equal. So if they are different, there is an event `{x_j >= a}` as needed. The exchange of `a` and `k-a` turns the order around. If the rule is symmetric under it, it exchanges `nu^+` and `nu^-`, and with one of them the other one would satisfy (F1), too, with the same constants: the exchange turns `{x_j >= a}` into the complement of `{x_j >= k-a+1}`, and an event and its complement give the same left side in (F1). ∎
