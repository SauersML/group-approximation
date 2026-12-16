---
rg: 2
id: polycyclic-frobenius-stable-iff-virtually-cyclic-proof
kind: route
title: Test the uniform degree-two gap on finite orbits of characters that stay near the trivial character for a long time
target: polycyclic-frobenius-stable-iff-virtually-cyclic
requires: [frobenius-stability-forces-degree-two-gap, frobenius-stability-is-a-commensurability-invariant]
---
Virtually polycyclic groups are finitely presented, and so are their subgroups. For a character `c` of a group let `C_c` be the
one-dimensional representation. A cocycle `b` satisfies `b(gh) = b(g) + g b(h)`.

**If.** A virtually cyclic group has a subgroup of finite index that is trivial or `Z`. Both are Frobenius stable, since
every unitary matrix defines a representation of `Z`. Use `frobenius-stability-is-a-commensurability-invariant`.

**Only if.** Let `Gamma` be Frobenius stable and not virtually cyclic. We derive a contradiction.

**Step 0. Reduction.** `Gamma` is infinite. It has a polycyclic subgroup `Gamma_1` of finite index with a surjection to `Z`. Its kernel `N_1` is
infinite, since otherwise `Gamma` is virtually cyclic. The infinite polycyclic group `N_1` has a subgroup `M` of finite index
with a surjection to `Z`. Let `N` be the intersection of all subgroups of `N_1` of index `[N_1 : M]`. It is
characteristic in `N_1`, has finite index, and lies in `M`, so `N^ab` is infinite. Let `t in Gamma_1` map to `1 in Z`.
Then `G = <N, t>` is the semidirect product of `N` with `<t> = Z` and has finite index in `Gamma`. So `G` is Frobenius stable. The same holds for
`<N, t^q>` for each `q >= 1`.

Let `A = N^ab/torsion = Z^n`, `n >= 1`. For `x in R^n` let `c_x` be the character `g -> exp(2 pi i <x, g>)` of `N`, where `g` is read in
`A`. Let `theta in GL_n(Z)` be the matrix with `c_x(t^(-1) g t) = c_(theta x)(g)`.

**Step 1. Cocycles of `N`.** *There is `r_0 > 0` such that for `0 < |x| <= r_0` the character `c_x` is not trivial and
every `beta in Z^1(N; C_(c_x))` has the form `beta(g) = (c_x(g) - 1) eta` with `eta in C`.*
Let `K` be the kernel of `N -> A`. It is finitely generated, so `Hom(K, C)` is finite-dimensional. `N` acts on it by
conjugation, through the abelian group `A`. So only finitely many characters of `A` occur as joint eigencharacters. Let `c = c_x` be nontrivial. The restriction of `beta` to `K` is a
homomorphism with `beta(g k g^(-1)) = c(g) beta(k)`. So it is zero, unless `c` is in a finite set that does not depend on `beta`. If it is
zero, `beta` is a cocycle of the abelian group `A`, and `(1 - c(a')) beta(a) = (1 - c(a)) beta(a')`. Fix `a'` with `c(a') != 1` to
get the form. For `r_0` small the ball without its center avoids the finite set, and `x -> c_x` is injective on the ball.

Fix a finite generating set `S` of `N`. After making `r_0` smaller there is `k > 0` with
`max_(s in S) |c_x(s) - 1| >= k |x|` for `|x| <= r_0`. For each `g in N` we have `|c_x(g) - 1| <= 2 pi |g| |x|`, where `|g|` is the norm of the image in `Z^n`.

**Step 2. All eigenvalues of `theta` have absolute value 1.** By Kronecker they are roots of unity. Replace `t` by a power,
so that `theta` is unipotent. Then there is a nonzero `x in Z^n` with `theta x = x`. The homomorphism `g -> <x, g>` from `N` to `Z` is
invariant under `t` and extends to `G` with value 0 at `t`. Together with `G -> G/N = Z` this gives `dim Z^1(G; C) >= 2`.
For real `s > 0` with `|s x| <= r_0` let `chi_s` be the character of `G` with `chi_s = c_(sx)` on `N` and `chi_s(t) = 1`. Let `b in Z^1(G; C_(chi_s))`. By Step 1
we may subtract a coboundary such that `b = 0` on `N`. For `g in N` and `g' = t g t^(-1)` we get `b(t) = b(t g) = b(g' t) = chi_s(g') b(t)`. So
`b(t) = 0`. So `dim Z^1(G; C_(chi_s)) = 1`. The matrices of the coboundary map `d` for `chi_s` converge to the matrix for the trivial
character as `s -> 0`. The rank of `d` for `chi_s` is larger than for the trivial character. So the smallest nonzero singular value
of `d` for `chi_s` tends to 0. This contradicts item 1 of `frobenius-stability-forces-degree-two-gap`. (All norms on the cochain spaces are comparable with
fixed constants here, since the representations have dimension one.)

**Step 3. Some eigenvalue of `theta` has absolute value different from 1.** As `|det theta| = 1`, there are eigenvalues of
absolute value greater than 1 and less than 1. Let `E^u` and `E^s` be the sums of the real generalized eigenspaces of those
eigenvalues. There are `M >= 1` and `0 < rho < 1` with
`|theta^i y| <= M rho^i |y|` on `E^s` and `|theta^(-i) y| <= M rho^i |y|` on `E^u`, for `i >= 0`. Take unit vectors `e_s in E^s`, `e_u in E^u` and put
`y_j = theta^j (e_s + e_u)`. Then `|y_j|` tends to infinity as `j -> +infinity` and as `j -> -infinity`. Let
`Lambda = max(||theta||, ||theta^(-1)||)` and `r = r_0/(4 Lambda)`.

*The orbit.* For small `eps > 0` let `j_+` be the least `j >= 0` and `j_-` the largest `j <= 0` with `eps |y_j| >= r`. Let `I = {j_- + 1, ..., j_+}` and `L = |I|`.
At `j_-` and `j_+` we have `eps |y_j| <= Lambda r`, and between them `eps |y_j| < r`. As `eps -> 0`, `L` tends to infinity. Also `L = O(log(1/eps))`, because `|theta^j e_u| >= rho^(-j)/M` and `|theta^(-j) e_s| >= rho^(-j)/M` for
`j >= 0`. So `eps^2 L` is bounded.
For `0 <= j <= j_+` we have

    eps |y_j| <= eps |theta^j e_s| + eps |theta^(j - j_+) theta^(j_+) e_u| <= eps M + M rho^(j_+ - j) (Lambda r + eps M),

and similarly for `j_- <= j <= 0`. So `sum_(j in I) eps^2 |y_j|^2 <= C_1` with `C_1` independent of `eps`. Now choose
`x in Q^n` so close to `eps y_0` that `x_j = theta^j x` satisfies

    r/2 <= |x_j| for j = j_-, j_+;   0 < |x_j| <= r_0 for j_- <= j <= j_+;   sum_(j in I) |x_j|^2 <= 2 C_1.

*The representation.* The character `c_x` has finite order, so `c_(x_j)` is periodic in `j in Z`. Let `m > L + 1` be a
period. Let `V` have the orthonormal basis `e_j`, `j in Z/m`, and put `g e_j = c_(x_j)(g) e_j` for `g in N` and `t e_j = e_(j+1)`. As
`c_(x_(j+1))(t g t^(-1)) = c_(x_j)(g)`, this is a unitary representation of `G`. The residues of `j_-, ..., j_+` modulo `m` are distinct.

*The cochain.* `G` has generators `S` and `t`, and as relators those of `N` and `t s t^(-1) w_s^(-1)` for `s in S`, with a word `w_s` in `S`. Let
`b(s) = 0` for `s in S` and `b(t) = v = L^(-1/2) sum_(j in I) e_j`. The derivative of `b` is 0 at the relators of `N`, and it is `(1 - w_s) v` at the others. So

    ||d b|| <= C_2 (L^(-1) sum_(j in I) |x_j|^2)^(1/2) <= C_2 (2 C_1/L)^(1/2) =: delta,

with `C_2` independent of `eps`, and `delta -> 0` as `eps -> 0`. By item 1 of `frobenius-stability-forces-degree-two-gap` there are `C`, independent of `eps`, and a
cocycle `b'` of `G` in `V` with `|b'(s)| <= C delta` for `s in S` and `|b'(t) - v| <= C delta`. (For the formal inverse letters put
`b(s^(-1)) = 0` and `b(t^(-1)) = - t^(-1) v`. Then the derivative of `b` is 0 at the relators `s s^(-1)` and `t t^(-1)`, and nothing else changes.)

*The contradiction.* Write `b'(t) = sum v'_j e_j`, and let `beta_j` be the component of `b'|_N` at `e_j`. For `j_- <= j <= j_+` Step 1 gives
`beta_j(g) = (c_(x_j)(g) - 1) eta_j`. At `j = j_-` and `j = j_+` we have `|eta_j| <= C delta/(k r/2)`. Let `j in I`, `g in N` and `g' = t g t^(-1)`. The component at `e_j` of
`b'(t g) = b'(g' t)` is

    v'_j + beta_(j-1)(g) = beta_j(g') + c_(x_j)(g') v'_j.

As `c_(x_(j-1))(g) = c_(x_j)(g')`, this says `(1 - c_(x_j)(g')) v'_j = (c_(x_j)(g') - 1)(eta_j - eta_(j-1))`. Choose `g'` with `c_(x_j)(g') != 1`. Then
`v'_j = eta_(j-1) - eta_j`. The sum over `I` is `eta_(j_-) - eta_(j_+)`, so `|sum_(j in I) v'_j| <= 4 C delta/(k r)`. But
`sum_(j in I) v_j = L^(1/2)`, and by Cauchy--Schwarz `|sum_(j in I) (v_j - v'_j)| <= L^(1/2) C delta`. So

    L^(1/2) (1 - C delta) <= 4 C delta/(k r).

As `eps -> 0` we have `L -> infinity` and `delta -> 0`, a contradiction. QED
