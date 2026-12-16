---
rg: 2
id: char-two-elementary-rank-models-give-unitary-proof
kind: route
title: Balance the rank models so that the involutions become nearly unitary on average, then use spectral gap of a triple walk
target: char-two-elementary-rank-models-give-unitary-models
requires: []
---

The argument is that of *A group which is not linearly sofic* (GPT-6.3 Astra, with minor help of Gabor Elek),
https://github.com/GaborElek/non-linearly-sofic, 14 December 2026: Lemma 2, Lemma 3 (there credited to
Elek--Ryan), Proposition 4, Lemmas 5 and 6, Proposition 7. It is written out here in full.

**Notation.** `Tr` is the trace, `|T|_HS^2 = Tr(T*T)`, `|T|_2 = n^(-1/2) |T|_HS` on `M_n(C)`. For a subspace `W` of `C^n`,
`P_W` is the orthogonal projection. If `A^2 = 1`, put `U_A = ker(A - 1)`, `V_A = ker(A + 1)` and

```text
D(A) = P_(U_A) + P_(V_A) - 1.
```

Then `C^n = U_A + V_A` is a direct sum. `D(A)` is Hermitian with norm at most `1`, and
`|D(A)|_HS^2 = 2 Tr(P_(U_A) P_(V_A))`.

## 0. Reduction to complex matrices

Let `Lambda` be countable and linear sofic over `K`, `char K = 0`. In one coordinate, the chosen representatives of all
elements of `Lambda` have countably many entries. They lie in a countable field of characteristic zero, and that field
embeds in `C`. A field embedding preserves ranks. So `Lambda` is linear sofic over `C`, and we take `K = C`.

## 1. Three commuting involutions

**Lemma 1.** Let `A^2 = B^2 = 1`, `AB = BA`, `C = AB`, and let `D_1, D_2, D_3` be `D(A), D(B), D(C)`. Then

```text
|D_1|_HS^2 + |D_2|_HS^2 + |D_3|_HS^2 <= 72 ( Tr(D_1 D_2) + Tr(D_1 D_3) + Tr(D_2 D_3) ).
```

*Proof.* Let `W_1, W_2, W_3, W_4` be the joint eigenspaces of `(A, B)` for the signs `++, +-, -+, --`. Their sum is direct
and is `C^n`. Write `P_i = P_(W_i)`, `P_ij = P_(W_i + W_j)`, `w_i = dim W_i`. Then

```text
D_1 = P_12 + P_34 - 1,   D_2 = P_13 + P_24 - 1,   D_3 = P_14 + P_23 - 1.
```

For distinct `i, j, k` put `b(i;jk) = Tr((P_ij - P_i)(P_ik - P_i)) = Tr(P_ij P_ik) - w_i`. It is `>= 0`, being the trace of
a product of two projections. For a three-element set `T = {i,j,k}` let `b_T = b(i;jk) + b(j;ik) + b(k;ij)`.

- *The right side.* `Tr(P_12 + P_34) = n`, and likewise for the other two pairs. So `Tr(D_1 D_2)` is the sum of the four
  traces `Tr(P_12 P_13)`, `Tr(P_12 P_24)`, `Tr(P_34 P_13)`, `Tr(P_34 P_24)` minus `n`, and `n = w_1 + w_2 + w_3 + w_4`. Hence it
  is the sum of the four numbers `b` for these pairs. Over the three pairs `r < s`, each `b(i;jk)` occurs once. So
  `kappa := sum_(r<s) Tr(D_r D_s) = sum_T b_T`.
- *One triple.* Fix `T = {i,j,k}` and work in `L = W_i + W_j + W_k`. Let `Q_i = 1_L - P_jk`, and similarly `Q_j, Q_k`; these
  are projections of ranks `w_i, w_j, w_k`. One computes `Tr(Q_j Q_k) = Tr(P_ik P_ij) - w_i = b(i;jk)`. So `Z = Q_i + Q_j + Q_k - 1_L`
  satisfies `|Z|_HS^2 = 2 b_T`. Since `W_i` lies in `W_i + W_k` and in `W_i + W_j`, we have `Q_j P_i = Q_k P_i = 0`, so
  `Z P_i = -(1_L - Q_i) P_i = -P_jk P_i`. Therefore
  `Tr(P_i P_j) <= Tr(P_i P_jk) = |Z P_i|_HS^2 <= 2 b_T`.
- *Summation.* Each pair `{i,j}` lies in two triples. Adding the last bound over the three pairs of each triple gives
  `2 sum_(i<j) Tr(P_i P_j) <= 6 kappa`.
- *Conclusion.* Let `D = P_1 + P_2 + P_3 + P_4 - 1` and `S_ij = P_i + P_j - P_ij`. Expanding, `|D|_HS^2 = 2 sum_(i<j) Tr(P_i P_j)`
  and `|S_ij|_HS^2 = 2 Tr(P_i P_j)`. Moreover `D_1 = D - S_12 - S_34`, and similarly for `D_2, D_3`. So
  `sum_r |D_r|_HS^2 <= 9 |D|_HS^2 + 3 sum_(i<j) |S_ij|_HS^2 = 12 |D|_HS^2 <= 72 kappa`. QED

## 2. Balancing

**Lemma 2.** Let `(A_s)` be a finite family of complex `n x n` matrices with `A_s^2 = 1`, with a probability law on the
index set. For every `eta > 0` there is `g in GL_n(C)` with `| E_s D(g A_s g^(-1)) |_HS < eta`.

*Proof.* For a subspace `W` let the columns of `B_W` be an orthonormal basis of `W`, and put
`l_g(W) = log det(B_W* g* g B_W)`, with `l_g(0) = 0`. Define

```text
Phi(g) = E_s [ l_g(U_s) + l_g(V_s) ] - log det(g* g),      U_s = U_(A_s), V_s = V_(A_s).
```

- *Bounded below.* By Fischer's inequality `det([gB_U, gB_V]* [gB_U, gB_V]) <= det(B_U* g* g B_U) det(B_V* g* g B_V)`. So each
  summand after the subtraction is at least `log |det [B_U, B_V]|^2`, which is finite and does not depend on `g`.
- *Descent.* Let `Q = E_s (P_(gU_s) + P_(gV_s))`. Then `0 < Q <= 2` and `Tr Q = n`. For a subspace `W` let the columns of `J` be an
  orthonormal basis of `gW`. Then `l_(Q^(-1/2) g)(W) - l_g(W) = log det(J* Q^(-1) J) <= Tr((Q^(-1) - 1) P_(gW))`. Average over
  `s` and sum over `W = U_s, V_s`: the right side becomes `Tr((Q^(-1) - 1) Q) = n - Tr Q = 0`. The last term of `Phi` changes by
  `log det Q`. So `Phi(Q^(-1/2) g) - Phi(g) <= log det Q <= -|Q - 1|_HS^2 / 8`, because `Tr(Q - 1) = 0` and
  `log x <= x - 1 - (x-1)^2/8` on `(0, 2]`.
- *Choice.* Take `g` with `Phi(g) < inf Phi + eta^2/8`. Then `|Q - 1|_HS < eta`, and `Q - 1 = E_s D(g A_s g^(-1))`, since the
  eigenspaces of `g A g^(-1)` are `gU_A` and `gV_A`. QED

## 3. From rank models to unitary models

**Proposition 3.** Let `Lambda` be generated by a finite set `S` of involutions. Let `(s, t, u)` be a random element of `S^3`
whose law is invariant under permutations of the three entries, with `st = u` always, and whose marginal has full
support on `S`. Assume that for every real function `f` on `S` with `E f(s) = 0`,

```text
E f(s) f(t) <= (1/100) E f(s)^2.                                                    (1)
```

If `Lambda` is linear sofic over `C`, then there is a homomorphism `pi` from `Lambda` to the unitary group of a tracial
matrix ultraproduct whose kernel contains no element of order two.

*Proof.* Fix an embedding in a rank ultraproduct along the nonprincipal ultrafilter `omega` on the positive integers. All limits are along `omega`; `n` is the matrix size at the
current coordinate.

*Exact involutions.* For `s in S` let `L` be a representative; `rank(L^2 - 1) = o(n)`. The space `ker(L^2 - 1)` is
`L`-invariant. Keep `L` on it and act by the identity on some complement. This changes `L` in rank `o(n)`, and the new
representative `A_s` satisfies `A_s^2 = 1`.

*Balancing.* At each coordinate apply Lemma 2 to the marginal law, with `eta -> 0`, and conjugate all representatives of that
coordinate by the same `g`. Ranks of differences do not change. Write `D_s = D(A_s)` for the new representatives. Then
`|E D_s|_2 = o(1)`.

*Commuting triples.* Fix `(s, t, u)` in the support. Then `ts = (st)^(-1) = u^(-1) = u`, so `A_s A_t - A_t A_s` and `A_s A_t - A_u`
have rank `o(n)`. The matrix `A_s A_t - A_t A_s` anticommutes with `A_s` and with `A_t`, so its kernel is invariant under both. Keep
`A_s, A_t` on this kernel and extend both by the identity on one common complement. The new involutions `A'_s, A'_t` commute,
and `A'_u := A'_s A'_t` differs from `A_u` in rank `o(n)`.

If two involutions differ in rank `r`, their `+1`-eigenspaces agree on the kernel of the difference. So the intersection of
the two eigenspaces has codimension at most `r` in each, and the two orthogonal projections differ in rank at most `2r`. The same holds for
`-1`. All these projections have norm at most `1`, so the replacement changes each of `D_s, D_t, D_u` by `o(1)` in `|.|_2`.
Apply Lemma 1 to the corrected triple, divide by `n`, and average over the finitely many triples. By symmetry of the law,

```text
E |D_s|_2^2 <= 72 E tr(D_s D_t) + o(1),      tr = Tr/n.                               (2)
```

*Spectral gap.* Apply (1) to the real coordinates of `D_s - E D_s` in an orthonormal basis of the Hermitian matrices for the
inner product `tr(XY)`. Then

```text
E tr(D_s D_t) <= |E D_s|_2^2 + (1/100) E |D_s - E D_s|_2^2 <= (1/100) E |D_s|_2^2 + o(1).
```

With (2) this gives `(1 - 72/100) E |D_s|_2^2 <= o(1)`. Every `s in S` has a fixed positive probability, so `|D_s|_2 = o(1)`
for every `s in S`.

*The unitary involutions.* For matrix sequences write `X ~ Y` if `X - Y = L + E` with `rank L = o(n)` and `|E|_op = o(1)`.

- (i) If `|X - Y|_2 = o(1)` then `X ~ Y`: with `alpha = |X - Y|_2`, at most `alpha n` singular values of `X - Y` exceed
  `alpha^(1/2)`; put those in `L`.
- (ii) If `X ~ Y` and `X - Y` is bounded in operator norm, then `|X - Y|_2 = o(1)`, since then `L` is bounded too.
- (iii) If `X ~ U`, `Y ~ V` with `U, V` unitary, then `XY ~ UV`: in the expansion each term with a low-rank factor has low rank,
  and the other error terms tend to `0` in operator norm.

For `s in S` put `P = P_(U_s)`, `Q = P_(V_s)`, where `U_s, V_s` are the eigenspaces of `A_s`, and `J_s = 2P - 1`, a unitary
involution. Since `A_s P = P` and `A_s Q = -Q`, we get `(A_s - J_s)(P + Q) = -2PQ`, and `2 |PQ|_2^2 = |D_s|_2^2 = o(1)`. The
positive matrix `P + Q = 1 + D_s` is invertible because `C^n = U_s + V_s`. At most `4 |D_s|_2^2 n = o(n)` of its eigenvalues are below `1/2`. So its
inverse is the sum of a matrix of norm at most `2` and a matrix of rank `o(n)`. By (i), `-2PQ ~ 0`; multiplying on the right by
this inverse gives `A_s ~ J_s`.

*The homomorphism.* For a word `w` in the letters `S`, (iii) gives `w(A) ~ w(J)`. If `w = 1` in `Lambda`, then
`rank(w(A) - 1) = o(n)`, so `w(J) ~ 1`, and by (ii) `|w(J) - 1|_2 = o(1)`. Hence `s -> [J_s]` extends to a homomorphism `pi` from
`Lambda` to the unitary group of the tracial ultraproduct.

*Involutions survive.* Let the word `w` represent an element of order two and suppose `pi(w) = 1`, so `|w(J) - 1|_2 = o(1)` and
`w(A) ~ 1`. As above, change `w(A)` in rank `o(n)` to an exact involution `B`. Then `B - 1 = L + E` with `rank L = o(n)`,
`|E|_op = o(1)`. The original embedding is injective, so `rank(B - 1)/n` has a positive limit, and this is the relative dimension of
the `-1`-eigenspace of `B`. So this eigenspace contains a unit vector `x` in `ker L`. Then `E x = (B - 1)x = -2x` has norm `2`, a
contradiction. QED

## 4. A finite random walk

Fix `q = 2^20` and `d >= 1`. Let `V` be a vector space of dimension `m` over `F_q`. Let `F(V)` be the set of pairs
`a = ((u_1..u_d), (phi_1..phi_d))` with `u_i in V` linearly independent, `phi_i in V*` linearly independent and `phi_i(u_j) = 0` for all
`i, j`. A list of elements of `F(V)` is **compatible** if the concatenated lists of vectors and of functionals satisfy the same
three conditions. Sums and scalar multiples are taken entry by entry. An invertible linear change among the members of
a compatible list keeps it compatible.

`GL(V)` acts transitively on the compatible lists of each fixed length: extend the vectors to a basis of the common kernel of the
functionals, then add vectors dual to the functionals. So for a uniform compatible list of length `k`, every sublist is
uniform among compatible lists of its length.

**Lemma 4.** Let `m >= 6d` and let `(a, b)` be a uniform compatible pair. If `h` is real on `F(V)` with mean zero, then
`|E h(a) h(b)| <= (1/500) E h(a)^2`.

*Proof.* Join compatible pairs by edges. The graph is regular by transitivity. Let `M` be the number of vertices, `k` the
degree, `c(a, b)` the number of common neighbours of `a, b` (also for `a = b`), and `delta = 2/(q-1)`.

*A count.* In an `r`-dimensional space let `E_0` be a subspace of dimension at most `e`, and let `r >= e + d`. Then `d` uniform
independent samples are linearly independent modulo `E_0` with probability at least
`1 - sum_(j=0)^(d-1) q^(e+j-r) >= 1 - 1/(q-1)`.

- `M >= (1 - delta) q^(2md - d^2)`: choose the vectors in `V`, then the functionals in their annihilator, of dimension `m - d`.
- `k <= q^(2md - 3d^2)`: a neighbour of `a` has its vectors in the common kernel of the functionals of `a`, of dimension `m - d`,
  and its functionals annihilate the `2d` independent vectors, so they lie in a space of dimension `m - 2d`.
- `c(a, b) >= (1 - delta) q^(2md - 5d^2)`: choose the vectors in the common kernel of all functionals of `a` and `b`, of
  dimension at least `m - 2d`, independent modulo the span of the vectors of `a` and `b` (dimension at most `2d`); then the
  functionals in the annihilator of all vectors so far, of dimension at least `m - 3d`, independent modulo the span of the
  functionals of `a` and `b` (dimension at most `2d`). Before counting, intersect each of these spans with the sampling
  space; the bound `2d` stays true. The count applies because `m - 3d >= 3d`. If a sampling space has larger dimension the count only improves.

Let `P` be the transition matrix of the simple random walk and `J` the matrix with all entries `1/M`. Then
`P^2(a, b) = c(a, b)/k^2 >= (1 - delta) q^(d^2 - 2md) >= (1 - delta)^2 / M`. So `P^2 = (1-delta)^2 J + (1 - (1-delta)^2) T` with a symmetric
stochastic matrix `T`. On functions of mean zero `|P^2| <= 2 delta`, so `|P| <= (2 delta)^(1/2) = 2 (q-1)^(-1/2) < 1/500`. QED

**Lemma 5.** Let `m >= 8d` and let `(a, b, c)` be a uniform compatible triple. Let `F` be a real function on compatible pairs
with `E F(a, b) = 0` and `F(a + tb, b) = F(a, b)` for all `t in F_q`. Then `E F(a, b) F(a, c) <= (1/100) E F(a, b)^2`.

*Proof.* Put `h(a) = E(F(a, b) | a)` and `eps = 1/500`.

*Step 1.* Fix `a`. Let `U` be the span of its vectors and `K` the common kernel of its functionals; `U <= K`, `dim(K/U) = m - 2d >= 6d`.
For `b` compatible with `a`, project its vectors to `K/U` and restrict its functionals to `K`; they vanish on `U`. This gives
`b' in F(K/U)`. Conversely each vector of `b'` has `q^d` lifts to `K`, each functional has `q^d` extensions to `V`, and all
choices give elements compatible with `a`. The same holds for pairs. So `(b', c')` is a uniform compatible pair in `F(K/U)`, and
given `(b', c')` the lifts `b` and `c` are independent and uniform. Let `g(b')` be the average of `F(a, b) - h(a)` over the lifts `b` of
`b'`. It has mean zero, and `E g(b')^2 <= E((F(a,b) - h(a))^2 | a)`. Lemma 4 in `K/U` gives
`E((F(a,b) - h(a))(F(a,c) - h(a)) | a) = E g(b') g(c') <= eps E((F(a,b) - h(a))^2 | a)`. Averaging over `a`,
`E F(a, b) F(a, c) <= E h(a)^2 + eps E F(a, b)^2`.

*Step 2.* For each `t` the pair `(a + tb, b)` is again a uniform compatible pair. By invariance of `F`,
`E h(a)^2 = E F(a, b) h(a) = E F(a, b) h(a + tb)`. Average over `t`:
`E h(a)^2 = E [ F(a, b) q^(-1) sum_t h(a + tb) ]`. For `t != t'` the pair `(a + tb, a + t'b)` is a uniform compatible pair, and
`E h = 0`, so Lemma 4 gives `E ( q^(-1) sum_t h(a + tb) )^2 <= (q^(-1) + eps) E h(a)^2`. By Cauchy--Schwarz
`E h(a)^2 <= (q^(-1) + eps) E F(a, b)^2`.

*Step 3.* Together, `E F(a,b) F(a,c) <= (q^(-1) + 2 eps) E F(a,b)^2`, and `q^(-1) + 2 eps < 1/100`. QED

## 5. Elementary groups

**Proposition 6.** Let `R` be as in the claim, generated by `r_1 = 1, r_2, ..., r_d`, and let `m >= 8d`. Then `EL_m(R)` has a finite
generating set of involutions and a law of triples as in Proposition 3.

*Proof.* Let `V = F_q^m`. For compatible `a = ((u_i), (phi_i))` and `b = ((v_i), (psi_i))` put

```text
X(a, b) = sum_i (u_i psi_i + v_i phi_i) r_i,        s(a, b) = 1 + X(a, b)   in M_m(R).
```

Here `u psi` is the rank-one matrix `z -> psi(z) u`. `F_q` is central in `R`, so the products of these matrices behave as over `F_q`.

- *Zero products.* In a compatible list every functional kills every vector. So the product of any two of the rank-one
  matrices built from the list is zero. In particular `X(a, b)^2 = 0` and `s(a, b)^2 = 1`, as `2 = 0` in `R`. Also `X(a, b) != 0`: apply
  it to a vector on which `psi_1` is one and all other listed functionals vanish; the result is `u_1 r_1 = u_1`.
- *Elementary.* `s(a, b)` is the product of the factors `1 + u psi r_i` with `psi(u) = 0`. Each is conjugate to `e_12(r_i)` by an
  element of `SL_m(F_q) = EL_m(F_q)`: `GL_m(F_q)` is transitive on pairs of nonzero `u, psi` with `psi(u) = 0`, and as `m >= 3` the stabilizer of a pair
  contains elements of every determinant. So `s(a, b) in EL_m(R)`.
- *Generation.* Let `S` be the finite set of all `s(a, b)`. Fix `j != k` and `i`. Choose compatible `a, b` with `u_i` the `j`-th coordinate
  vector, `psi_i` the `k`-th coordinate functional, and all other entries coordinate vectors and functionals with distinct
  indices; this needs `4d <= m` indices. Let `a_x` be `a` with `u_i` replaced by `x u_i`. For `x, y` nonzero in `F_q`,
  `s(a_x, b) s(a_y, b) = 1 + X(a_x, b) + X(a_y, b) = e_jk((x + y) r_i)`, because all other terms occur twice. Every element of `F_q` is
  a sum of two nonzero elements, as `q > 2`. So `<S>` contains every `e_jk(z r_i)`, `z in F_q`. By
  `e_jk(x) e_jk(y) = e_jk(x + y)` and `[e_jl(x), e_lk(y)] = e_jk(xy)` for distinct `j, k, l` (with `[x, y] = x y x^(-1) y^(-1)`), and because the `r_i` generate `R` as an `F_q`-algebra,
  `<S> = EL_m(R)`.
- *The law.* Take a uniform compatible triple `(a, b, c)` and `(s, t, u) = (s(a, b), s(a, c), s(a, b + c))`. Bilinearity and the zero
  products give `st = u`. Exchanging `b, c` exchanges `s, t`. Replacing `c` by `b + c` exchanges `t, u`, since `b + (b + c) = c`. Both
  operations preserve the uniform law, so the law of `(s, t, u)` is symmetric. Its marginal has full support on `S`.
- *Condition (1).* `X(a + tb, b) = X(a, b) + 2t sum_i v_i psi_i r_i = X(a, b)`. So for `f` on `S` with `E f(s) = 0`, the function
  `F(a, b) = f(s(a, b))` satisfies the hypotheses of Lemma 5, and Lemma 5 is (1). QED

## 6. End of the proof

By Section 0, `EL_m(R)` is linear sofic over `C`. Propositions 6 and 3 give the homomorphism `pi`, and it kills no element of
order two. QED
