---
rg: 2
id: kms-group-with-stop-relations-simulates-all-words-proof
kind: route
title: The KMS model satisfies the stop relations, Minsky chains carry zero words to the stop letter, and rational functions with poles at 0, 1 and infinity give the basis
target: kms-group-with-stop-relations-simulates-all-words
requires:
  - kms-minsky-machine-groups-simulate-their-machines
artifacts:
  - research/artifacts/ex-review-logic-quantum-2026-09-12-part1.md
---

Page numbers refer to KMS arXiv:1204.6506v5, read from the PDF.

**Clause 1.**
- `G_0` is a quotient of `G`, and varieties are closed under quotients.
- The map of Lemma 4.10 sends `x_(q_0 w)` to `z_(1, q_0 w)`.  In `S(M)` we have `q_0 w = 0`, and
  `z_(1,0) = 1` (Lemma 4.9, p. 24).  So the map factors through `G_0`, and it is still onto
  (Lemma 4.11).

**Clause 2, "if".**
- *Nonzero elements.*  KMS prove Lemma 3.1 for `G(M)` (p. 22) by turning each commutativity or
  Minsky step between configuration-type words into a group equality.  This uses G1, G2, G8 and
  the permutation equalities (12).  All of those equalities survive in the quotient `G_0`.
- *Zero elements.*  Let `V = q_i a^m A^al` be `0` in `S(M)`.
  - Minsky relations map subwords of configuration words to such subwords, since they create or
    remove letters next to `q` and never put `a_n` after `A_n`.  So along a chain from `V`, no
    two-letter 0-subword appears, and the chain reaches `0` only by creating `q_0` through a
    Minsky relation into command `0`.
  - By the nonzero case, the group word of `V` equals `x_(q_0 A_0) * (letters)`.
  - That element is `1` in `G_0`: `1 * a_i = 1^(-1) 1^(a_i) (1^(a_i^(-1)))^(-1) 1^((a_i')^(-1)) = 1`
    and `1 * A_i = [1, A_i] = 1`.
  - So every word for a zero element is `1`, and any two of them are equal.

**Clause 2, "only if".**
- By clause 1, equal in `G_0` implies equal in `Ḡ`.
- In `Ḡ` the word of a nonzero element `u` of `S(M)` is the basis vector `z_(1,u)` (Lemma 4.9),
  and the word of `0` is `1`.
- Distinct nonzero elements give distinct basis vectors, and a basis vector is not `1`.  So
  `Ḡ`-equality forces `S(M)`-equality.  This is the argument of pp. 24--25, now with the zero
  element included.

**Clause 3** (corrected 16 December 2026; the earlier proof used Lemma 4.14 of KMS in a reading that does not hold; see the claim page).

*Notation.* `H = <L_1 cup L_2>`. Each of the relations G5--G8 and each stop relation contains a letter `x`, so `G_0(M)` is the semidirect product of `T_0` and `H`, and `H` has the presentation given by G1--G4 without `x`. `T_0` is abelian of exponent `p` (KMS, Lemma 4.5; proved again in Step 0). From Step 1 on we write it additively, as a right module over `F_p[H]`; so `x_u h` is the conjugate `h^(-1) x_u h`. For `j = 1, ..., K` put

    s_j = -1 + a_j - a_j^(-1) + (a_j')^(-1),     p_1 = 1,   p_2 = -(a_j')^(-1),   p_3 = a_j^(-1).

For `i in {1,2,3}^K` and a q-word `w = q a_1^(m_1) ... a_K^(m_K) A^al` let

    x_(i,w) = x_q  prod_j [ p_(i_j) s_j^(m_j) (A_j - 1)^(al_j) ],      x_(i,wA_0) = x_(i,w) (A_0 - 1),

where the factors `p` and `s` with number `j` are taken in the letters `a_j, a_j'`. Factors with different `j` commute with each other, and `A_0` commutes with all of them (G2). The operation `f * a_j` of KMS is multiplication by `s_j`, and `f * A_j` is multiplication by `A_j - 1`. By G5 a, `x_u = x_(1,u)` for `u` in `U`, with `1 = (1,...,1)`.

*Step 0: `T_0` is abelian of exponent `p`.* This is KMS, Lemma 4.5. Here is a direct proof from G1, G2, G5, G6 and G7; it is due to the second reader of this page. For this step we write groups multiplicatively, with `u^h = h^(-1) u h`. Let `Q = <a_j, a_j'>`, `Q~ = <ã_j, ã_j'>`, `E = <A_1, ..., A_K>` and `L = <Q, E>`, where `j` runs through `1, ..., K`. By G1 and G2, `Q~` commutes with `L`, and so does `A_0`.

1. *All `x_u^h`, `u` in `U`, `h` in `Q`, commute.* By conjugation it is enough that `x_u^h` commutes with `x_v`. For `h = prod a_j^(e_j)` with `|e_j| <= 1` this is G7. We extend the range of one exponent `e_j` from `|e_j| <= n` to `n + 1`. If `A_j` is in `u` or in `v`, then `a_j` fixes that element (G5 c), and there is nothing to do. Otherwise take `z` with exponent `n`, and conjugate `[x_u^z, x_v] = 1` by `a_j'`: by G5 b, `x_u^(z a_j) (x_u^z)^(-1)` commutes with `x_v^(a_j) x_v^(-1)`. All pairs of these factors, except `x_u^(z a_j)` and `x_v`, are known to commute. So these two commute too. Negative exponents follow by exchanging `u` and `v`. Positive powers of `a_j'` are expanded with G5 b, and negative ones are moved to the other element by conjugation.
2. *`T_1' = <x_q^(h e) : h in Q, e in E>` is abelian.* By G6, `x_q^h = x_q^(h~)`, where `h~` in `Q~` is the copy of `h`. As `Q~` and `E` commute, `x_q^(h~ e)` and `x_(q')^(k~ f)` are together conjugate to `x_q^(h k^(-1))` and `x_(q')^(f e^(-1))`. The second one is a product of elements `x_u` (G5 a, c). So they commute by 1. Also, `T_1'` is invariant under `L` and `Q~`; for `a_j` use `x_q^(A_j^m a_j) = x_q^(a_j) x_(qA_j)^m`.
3. *`x_(qA_0)` commutes with `T_1'`.* `Q~` fixes `x_(qA_0)` (G5 c). So `x_(qA_0)` and `x_(q')^(h~ e)` are together conjugate to `x_(qA_0)` and `x_(q')^e`, which commute by 1. Hence `V = <x_(qA_0)^g : g in L>` commutes with `T_1'`.
4. *`V` is abelian.* The conjugate of `T_1'` by `A_0` is abelian and contains `x_q^(g A_0) = x_q^g x_(qA_0)^g` for `g` in `L`. As `T_1'` is abelian and commutes with `V`, the elements `x_(qA_0)^g` commute with each other.
5. `T_1' V` is invariant under all letters, since `A_0` and `Q~` fix `V`, and it contains all `x_u`. So it is `T_0`. It is abelian and generated by elements of order `p`.

*Step 1: how letters act.* Let `j >= 1`.

(i) *`A_j` is not in `w`; `w` with or without `A_0`.* By G5 b, `x_q (a_j' - a_j + 1) = 0` and `x_(qA_0) (a_j' - a_j + 1) = 0`, and the letters `a_j, a_j'` commute with all factors in `x_(i,w)`. So on `x_(i,w)` one can calculate with `a_j = z`, `a_j' = z - 1` in the ring `R = F_p[z, z^(-1), (z-1)^(-1)]`. There `p_1, p_2, p_3` are `1, -1/(z-1), 1/z`, and `s_j` is `P = -1 + z - 1/z + 1/(z-1)`. From `z = p_1 + p_2 + p_3 + P`, `z p_2 = p_2 - p_1` and `z p_3 = p_1` one gets the formulas of KMS for `a_j`: `x_(i,w) a_j` is

    x_(i,w) + x_(i+e_j,w) + x_(i+2e_j,w) + x_(i,w a_j),    x_(i,w) - x_(i-e_j,w),    x_(i-2e_j,w)

for `i_j = 1, 2, 3`. In the same way one gets the other three letters:

| `i_j` | `x_(i,w) a_j'` | `x_(i,w) a_j^(-1)` | `x_(i,w) (a_j')^(-1)` |
|---|---|---|---|
| 1 | `x_(i+e_j,w) + x_(i+2e_j,w) + x_(i,w a_j)` | `x_(i+2e_j,w)` | `-x_(i+e_j,w)` |
| 2 | `-x_(i-e_j,w)` | `x_(i,w) + x_(i+e_j,w)` | `x_(i-e_j,w) + x_(i,w) + x_(i+e_j,w) + x_(i,w a_j)` |
| 3 | `x_(i-2e_j,w) - x_(i,w)` | `x_(i-2e_j,w) - x_(i-e_j,w) - 2 x_(i,w) - x_(i,w a_j)` | `-x_(i-e_j,w) - x_(i,w)` |

In all cases one gets a combination of the elements `x_(i',w)`, where `i'` differs from `i` at most at `j`, and of `x_(i',w a_j)`. Further `x_(i,w) A_j = x_(i,w) + x_(i,wA_j)`.

(ii) *`A_j` is in `w`.* Then `a_j, a_j'` and `A_j` fix `x_(i,w)`. Indeed, bring the factors `p_(i_j) s_j^(m_j)` directly behind `x_q`. By G6, `x_q a_j = x_q ã_j` and `x_q a_j' = x_q ã_j'`, and all these letters commute, so in these factors one can replace `a_j, a_j'` by `ã_j, ã_j'`. The latter commute with `A_j` (G2). So `x_(i,w)` is `x_q (A_j - 1) = x_(qA_j)` times a product of letters that commute with `a_j, a_j', A_j`. These three letters fix `x_(qA_j)` (G5 c).

(iii) *The word is `wA_0`.* Then `ã_j, ã_j'` and `A_0` fix `x_(i,wA_0)`: this element is `x_(qA_0)` times letters from the sets `M_k`, `k >= 1`, which commute with `ã_j, ã_j', A_0`, and these fix `x_(qA_0)` (G5 c).

(iv) *The word is `w`, without `A_0`.* If `A_j` is not in `w`, then `ã_j, ã_j'` act on `x_(i,w)` like `a_j, a_j'` (G6). If `w = v A_j`, they act by the formulas of (i) with the factor `A_j - 1` behind: the new word is `v a_j A_j`, with the coin in front of the marker. Further `x_(i,w) A_0 = x_(i,w) + x_(i,wA_0)`.

So the span of all `x_(i,w)` and `x_(i,wA_0)` is mapped to itself by all letters and their inverses. It contains all `x_u`. Hence it is `T_0`.

*Step 2: relations that hold.* If `w` contains `q_0`, then `x_(i,w) = x_(i,wA_0) = 0`, because `x_(q_0) = 0`. Take a command and its relation G8. All words here contain `A_0`.

- *Add* and *Sub.* The relation is `x_(q_k A_0) = x_(q_l A_0) s_(n_1) ... s_(n_m)`, or the mirror. Multiply it by any product of factors `p, s, A_j - 1` as above. This gives the corresponding relation between `x_(i,vA_0)` and `x_(i,v'A_0)` for all `i`, whenever `v'` comes from `v` by this command.
- *Zero test* of the glasses `n_1, ..., n_m`. The relation is `x_(q_k A_0) prod_r (A_(n_r) - 1) = x_(q_l A_0) prod_r (A_(n_r) - 1)`. Multiply it by factors `p, s, A_j - 1` with `j` different from all `n_r`. This gives `x_(i,vA_0) = x_(i,v'A_0)` for all words `v, v'` related by this test, that is, `v` has the markers `A_(n_r)` and no coins `a_(n_r)`, **provided `i_(n_r) = 1` for all `r`**.

These are exactly the steps that are allowed for the words `v^i`: a zero test applies to a q-word if and only if the markers of the tested glasses are present and their coins are absent. As in clause 2, two nonzero q-words are equal in `S(M)` iff they are joined by a chain of steps, and a q-word is zero iff a chain leads to a word with `q_0`. The steps do not change the set of markers. So `x_(i,wA_0) = 0` if `w^i = 0` in `S(M)`, and `x_(i,wA_0) = x_(i,w'A_0)` if `w, w'` have the same markers and `w^i = w'^i` in `S(M)`.

*Step 3: a model.* No other relations hold. First, **the elements `p_r P^m`, `r = 1, 2, 3`, `m >= 0`, are a basis of `R`.** By partial fractions the functions in `R` with poles of order at most `m` at each of the points `0, 1, infinity` form a space of dimension `3m + 1`. It contains `P^m` and `p_r P^k` for `k < m`, which are `3m + 1` elements. They are independent: take a relation and the largest `k` that occurs. Among all its terms only `p_2 P^k` has a pole of order `k + 1` at 1, and only `p_3 P^k` has one of order `k + 1` at 0. So these two have coefficient 0. Then only `P^k` has a pole of order `k` at infinity (for `k = 0`: a nonzero value at infinity), so its coefficient is 0 too.

Let `D = R + R̄` be the direct sum of two copies of `R`, `r` in the first and `r̄` in the second. Let

| letter | on `r` | on `r̄` |
|---|---|---|
| `a`, `a'` | `zr`, `(z-1)r` | `r̄`, `r̄` |
| `ã`, `ã'` | `zr`, `(z-1)r` | `(zr)¯`, `((z-1)r)¯` |
| `A` | `r + r̄` | `r̄` |

Let `B` be the direct sum, over all letters `q`, of copies of `D_1 ⊗ ... ⊗ D_K`, and `F = B + B̄`. The letters `a_j, a_j', A_j` act on the `j`-th factor, in `B` and in `B̄`. The letters `ã_j, ã_j'` act on the `j`-th factor in `B`, and trivially on `B̄`. `A_0` sends `b` to `b + b̄` and fixes `b̄`. Let `x_q` be `1 ⊗ ... ⊗ 1` in the summand of `q` in `B`.

*G1--G7 hold in `F x| H`.* The operators satisfy the relations of `H`:
- `A_j - 1` has square 0, so `A_j^p = 1`; the `A_j` commute; all other letters commute with each other (G1).
- G2 for `j, k >= 1` is clear. For `M_0`: `ã_j` commutes with `A_j`, since it multiplies in both copies of `R` by the same function, and with `a_j`; and `A_0` commutes with `a_j, a_j', A_j`, since these act in the same way on `B` and `B̄`.
- G3: the conjugate `h^(-1) A_j h` with `h` in `<a_j, a_j'>` is 1 plus the map `r -> (r h^(-1))¯`. For `h = a_j^(-1)` this is `r -> (zr)¯`, and for `h = (a_j')^(-1)` it is `r -> ((z-1)r)¯`, which is the first one minus `r -> r̄`. All these conjugates commute, since products of two maps `r -> (...)¯` are 0. The same for G4, with `B, B̄` instead of `R, R̄`.

The relations with `x`: put `x_u = x_q prod (A_j - 1)` for `u = q prod A_j`. Then G5 a holds by definition; G5 b, c and G6 can be read off the table; G7 holds since `F` is abelian. Here `x_(i,w)` is the tensor product of the elements `p_(i_j) P^(m_j)`, in `R_j` or `R̄_j` according to whether `A_j` is in `w`, in the summand of `q` in `B`, and `x_(i,wA_0)` is the same in `B̄`. By the basis of `R`, **all these elements, for all `i` and all q-words, form a basis of `F`.** The letters act on them by the formulas of Step 1.

*Step 4: independence.* Let `N` be the subspace of `F` spanned by the elements that Step 2 makes 0: all `x_(i,w)`, `x_(i,wA_0)` for words with `q_0`, and the differences `x_(i,vA_0) - x_(i,v'A_0)`, where `v'` comes from `v` by a command, with `i_(n_r) = 1` for all tested glasses if it is a zero test. All letters map `N` into itself. For the words with `q_0` this is clear. For a difference with an Add or a Sub, both words have the same markers, so each letter acts on both by the same formula, and gives differences of the same kind, with other `i'` or with a letter added to both words. For a zero test of the glasses `n_r`: the letters `a_(n_r), a_(n_r)', A_(n_r)` and all `ã_j, ã_j', A_0` act trivially by (ii) and (iii). The remaining letters change `i` only at places different from all `n_r`, or add a letter with such a number to both words; the test still applies and `i_(n_r)` is still 1. The same holds for the inverses, by the same formulas.

So `(F/N) x| H` is a group in which G1--G7, G8 and the stop relations hold. It is a quotient of `G_0(M)`, by a map that sends each `x_(i,w)` to its class. In `F/N` the classes of elements `x_(i,w)`, `x_(i,wA_0)` are 0, or equal, only if a chain of the generators of `N` leads from one to `q_0`, or to the other, and different nonzero classes form a basis. By the last paragraph of Step 2 this is the condition in clause 3. ∎

**Clause 4.** The model `Ḡ` satisfies the new relations, since `z_(i,u)` depends only on `i` and on the element `u` of `S(M)`. So clause 1 holds for `Ĝ(M)`, and "only if" in clause 2 as well; "if" passes to quotients. Each new relation is fixed by the letters with the numbers `n_r` and by all `ã_j, ã_j', A_0`, by (ii) and (iii). Multiplying it by the factors `p, s, A_j - 1` with other numbers `j`, one gets `x_(i,vA_0) = x_(i,v'A_0)` for all `i` and all `v, v'` related by a zero test. So in the subgroup `T` of `Ĝ(M)` the element `x_(i,wA_0)` depends only on `i` and the element `w` of `S(M)`, and it is 0 if `w = 0`. These elements and the `x_(i,w)` generate it, and their images in `T_1` are a basis. ∎

**The example.** For a command `k; e_j = 0 -> l` take `i_j = 3`, all other `i_r = 1`, and the words `q_k A_j`, `q_l A_j`. Then `w^i` is `q_k` and `q_l`. If `q_k != q_l` in `S(M)`, clause 3 says that `x_(i, q_k A_j A_0) != x_(i, q_l A_j A_0)`, although `q_k A_j = q_l A_j` in `S(M)`. This is the counterexample found by the referee of `no-decidable-group-hosts-all-polytime-groups`, who also proposed the corrected statement, with a program that confirms it for two machines.
