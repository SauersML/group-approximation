---
rg: 2
id: unitriangular-class-numbers-one-bad-size-proof
kind: route
title: Interpolate in the matrix size, and compare two towers of fields that approach -1 in the 5-adic numbers
target: unitriangular-class-numbers-one-bad-size
requires: []
---
The proof follows Sections 6, 8 and 9 of Nilradical's draft (Proposition 10, Lemma 11, Theorems 2 and 12), with the trivial bound in place of their growth estimate.

**Notation.** `D_n = n(n-1)/2`, so `|U_n(q)| = q^{D_n}`. A *pair* of size `n` over `F_q` is a pair `(X,Y)` of strictly upper triangular `n × n` matrices over `F_q` with `XY = YX`. Let `M_n(q)` be the number of pairs. Since `1+X` and `1+Y` commute exactly when `X` and `Y` do, and since in a finite group the number of commuting pairs is the order times the number of classes, `M_n(q) = q^{D_n} k_n(q)`.

## Step 1. Sorting by the coordinates that are used

For a pair `(X,Y)` draw an arrow `i → j` if `(X_ij, Y_ij) ≠ (0,0)`. Then `i < j`. A coordinate is *active* if it meets an arrow. Let `F_j(q)` be the number of pairs of size `j` in which all coordinates are active. Rows and columns of coordinates that are not active are zero and contribute nothing to `XY` and `YX`, so we may delete them, and put them back if we know which set of coordinates was active. Hence for all `m`

(1) `M_m(q) = Σ_j C(m,j) F_j(q)`.

**Lemma.** If `h ≥ 1` and `j ≥ 2h-1`, then `(q-1)^h` divides `F_j(q)`.

*Proof.* Sort the pairs counted by `F_j(q)` by the set `S` of coordinates from which an arrow starts. Conjugation of `X` and `Y` by one and the same diagonal matrix `t` changes neither the arrows nor the relation `XY = YX`. If it fixes the pair, then `t_i = t_{i'}` for every arrow `i → i'`.
- Let `t` have ones outside `S`. From any `i ∈ S` follow arrows as long as possible. The coordinates increase, so the path ends, and its end is not in `S`. Hence `t_i = 1`. So the group of these `t`, of order `(q-1)^{|S|}`, acts freely.
- Let `t` have ones on `S`. Each `i ∉ S` is active, and no arrow starts at it, so an arrow `i' → i` ends there, and `i' ∈ S`. Hence `t_i = 1`. So the group of these `t`, of order `(q-1)^{j-|S|}`, acts freely.

One of `|S|` and `j - |S|` is at least `h`. So `(q-1)^h` divides the number of pairs for each `S`. ∎

## Step 2. Many polynomial sizes give the size n for large q

Fix `n`, put `D = D_n` and `h = D+1`, and let `m_1, …, m_{2h-1}` be different polynomial sizes. We show that `n` is a polynomial size. Since `2h-1 = n(n-1)+1`, this is point 1.

By Lagrange interpolation there are rational `w_i` with `f(n) = Σ_i w_i f(m_i)` for every polynomial `f` of degree at most `2h-2`. Use this for `f(x) = C(x,j)`, `j ≤ 2h-2`, multiply (1) for `m = m_i` by `w_i` and add. Let `b` be a common denominator of the `w_i`. On both sides the terms with `j ≥ 2h-1` have integer coefficients and are divisible by `(q-1)^h` by the Lemma; the terms with `j ≤ 2h-2` agree. So

`b M_n(q) ≡ Σ_i b w_i M_{m_i}(q)  (mod (q-1)^h)`.

On the right, `M_{m_i}(q) = q^{D_{m_i}} k_{m_i}(q)` is a polynomial in `q` with rational coefficients. Multiply by a further integer to clear their denominators: there are an integer `c > 0` and `Q ∈ Z[T]` with `c q^D k_n(q) ≡ Q(q) (mod (q-1)^h)` for all prime powers `q`.

Put `J(T) = Σ_{i<h} (1-T)^i`. Then `T J(T) = 1 - (1-T)^h`, so `J(q)` is an inverse of `q` modulo `(q-1)^h`, and `c k_n(q) ≡ J(q)^D Q(q)`. Let `R ∈ Z[T]` be the remainder of `J^D Q` on division by the monic polynomial `(T-1)^h`; its degree is less than `h`. Then

`c k_n(q) ≡ R(q)  (mod (q-1)^h)` for all prime powers `q`.

Now `0 ≤ c k_n(q) ≤ c q^D = c q^{h-1}` and `|R(q)| = O(q^{h-1})`. So for all `q ≥ q_0` the difference of the two sides is smaller than `(q-1)^h`, hence 0: `k_n(q) = R(q)/c` for `q ≥ q_0`.

## Step 3. From large q to all q

Put `W = T^D R ∈ Z[T]`, so `c M_n(q) = W(q)` for `q ≥ q_0`. Let `q` be any prime power and `ℓ` a prime with `q^ℓ ≥ q_0`. The map `x ↦ x^q`, applied to all entries, permutes the pairs of size `n` over the field with `q^ℓ` elements. Its orbits have 1 or `ℓ` elements, and the fixed pairs are the pairs over `F_q`. Hence, with `q^ℓ ≡ q (mod ℓ)`,

`c M_n(q) ≡ c M_n(q^ℓ) = W(q^ℓ) ≡ W(q)  (mod ℓ)`.

The integer `c M_n(q) - W(q)` does not depend on `ℓ` and is divisible by infinitely many primes `ℓ`, so it is 0. That is `k_n(q) = R(q)/c`. So `n` is a polynomial size. This proves point 1.

## Step 4. The test with two fields

For `n ≤ 1` we have `k_n = 1`, `D_n = 0` and `L_n = 0`. Let `n ≥ 2`. A pair other than `(0,0)` has a first position `(i,j)`, in a fixed order of the positions, with `(X_ij, Y_ij) ≠ (0,0)`. The group `GL_2(F_q)` acts on pairs by linear substitutions of `X` and `Y`; this keeps the relation `XY = YX`, because the commutator is multiplied by the determinant, and it keeps the first position. It acts transitively on the nonzero vectors, so each of the `q^2-1` vectors occurs equally often at the first position. Hence `L_n(q) = (M_n(q)-1)/(q^2-1)` is the number of pairs with the vector `(1,0)` at the first position, an integer.

This condition is kept by `x ↦ x^q`. As in Step 3, now with a field extension of degree 5, `L_n(q^5) ≡ L_n(q) (mod 5)`. Hence `L_n(a_j) ≡ L_n(a) (mod 5)` for `a_j = a^{5^j}` and `a = 4, 9`.

Let `n` be a polynomial size, `k_n(q) = P(q)`. Divide with remainder in `Q[T]`: `T^{D_n} P - 1 = (T^2-1) Λ + r` with `deg r ≤ 1`. If `b` is a common denominator of the coefficients of `Λ`, then `b r(q)/(q^2-1) = b L_n(q) - b Λ(q)` is an integer for all prime powers `q` and tends to 0. So `r(q) = 0` for all large `q`, and `r = 0`. Hence `L_n(q) = Λ(q)` for all `q`.

For `a = 4` and `a = 9` we have `a ≡ -1 (mod 5)`, so `a_j → -1` in the 5-adic numbers. (If `x ≡ -1 (mod 5^s)`, `s ≥ 1`, then `x^5 ≡ -1 (mod 5^{s+1})`.) The polynomial `Λ` is continuous there, so the integers `L_n(a_j) = Λ(a_j)` converge to `Λ(-1)`. They are all congruent to `L_n(a)` modulo 5, so `Λ(-1)` is a 5-adic integer congruent to `L_n(a)` modulo 5. This holds for `a = 4` and for `a = 9`. Hence `L_n(4) ≡ L_n(9) (mod 5)`. ∎
