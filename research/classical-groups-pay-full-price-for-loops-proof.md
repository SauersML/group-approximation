---
rg: 2
id: classical-groups-pay-full-price-for-loops-proof
kind: route
title: Pull models back, induce them, and cut two explicit finite quotients open along half of a flat
target: classical-groups-pay-full-price-for-loops
requires: [forcing-constant-is-area-in-dimension-two]
---

Words act from the left: in `l_n ... l_1` the letter `l_1` acts first. For permutations `p, q` of the same finite set let `d(p,q)` be the fraction of points at which they differ. It does not change under multiplication from the left or right, and `d(p) = d(p,1)`. If permutations are given for the letters of a finite presentation and `e` is the largest error of a relator, then a word `u` that is trivial in the group satisfies `d(u) <= Area(u) e`.

**1. Homomorphisms.** Let permutations be given for the letters of `X'`, with largest error `e'` at `R'`. Let `x in X` act by the word `f(x)`. For `r in R` the word `f(r)` is trivial in `G'`, so `d(r) <= K e'`, with `K >= 1` at least the largest area of the words `f(r)`. So `d(f(w)) <= A_R(w) K e'`.

Two presentations of one group: let `f` translate `X` into `X'` and `f'` translate `X'` into `X`. Let `v` be a word in `X'` of length `n`, trivial in the group. The words `f(f'(v))` and `v` differ letter by letter by words from a finite list that are trivial in the group, so `d(v, f(f'(v))) <= K' n e'`. As `f'(v)` has length at most `K' n`, `d(v) <= (K A_R(K' n) + K' n) e'`.

**2. Finite index.** Let `g_1 = 1, g_2, ..., g_m` represent the cosets `gH`. For `x in X` and `i` write `x g_i = g_j k` with `k in H`, and choose a word `k(x,i)` in `Y` for `k`. Let permutations of a finite set `Z` be given for the letters in `Y`, with largest error `e` at `Q`. Let `x` act on `Z x {1,...,m}` by `x(z,i) = (k(x,i) z, j)`. This is a permutation.
- *Relators.* A relator `r in R` maps each `Z x {i}` to itself, since `r` is trivial in `G`, and acts there by a product of words `k(x,j)^(+-1)`. This word is trivial in `H`. There are finitely many `r` and `i`. So the error at `R` is at most `K_1 e`.
- *Words of `H`.* For `y in Y` let `y^` be its translation. It maps `Z x {1}` to itself, because `y^ g_1` lies in `g_1 H`, and acts there by a word that equals `y` in `H`. So on `Z x {1}` it differs from `y` at a fraction of at most `K_2 e` of `Z`. So `w^` acts on `Z x {1}` like `w`, except on a fraction of at most `K_2 |w| e`.

So `d(w) - K_2 |w| e <= m d(w^) <= m A_R(w^) K_1 e`. This is the statement.

**3. The criterion.** `H` is finitely presented. Let `g, h` be the two commuting elements, given by words in `Y`. Choose two linear maps from `H_1(H;Q)` to `Q` that take the values `(1,0)` and `(0,1)` on the images of `g` and `h`. As `H` is finitely generated, suitable multiples of them give a homomorphism `f : H -> Z^2 = <a,b | [a,b]>` with `f(g) = a^p`, `f(h) = b^q`, `p, q >= 1`. The word `v = [g^n, h^n]` is trivial in `H`. In `Z^2` the word `f(v)` arises from `[a^(pn), b^(qn)]` by replacing `4n` subwords by other words for the same elements, from a finite list. So for permutations with error `e'` at `[a,b]` the two words differ at a fraction of at most `K n e'`. By example 1 of `forcing-constant-is-area-in-dimension-two`, `A([a^(pn), b^(qn)]) = p q n^2`. So `A(f(v)) >= n^2 - K n`. By 1 and 2 `A_R(v^) >= c n^2 - K' n`, and `v^` has length at most `K'' n`. By monotony this gives the bound for all large `n`.

*The groups in the table.* In each case the two elements commute and are independent in the first homology.
- `Z^d`: two basis elements.
- A right-angled Artin group that is not free: two generators joined by an edge.
- `B_k`, `k >= 3`: let `H` be the pure braid group. Its abelianization is free abelian with basis `A_ij`, `i < j`. The generator `A_12` commutes with the full twist on the first three strands, whose class is `A_12 + A_13 + A_23`.
- `F`: the abelianization is given by the logarithms to base 2 of the slopes at `0` and at `1`. Take an element that is the identity on `[1/2, 1]` and has slope 2 at `0`, and one that is the identity on `[0, 1/2]` and has slope 2 at `1`.

The upper bounds are the Dehn functions.

**4. The Heisenberg group.** Each element is `x^a y^k z^l` with unique integers `a, k, l`. Since `x^-a y x^a = y z^-a`,

`x . (a,k,l) = (a+1, k, l)`, `y . (a,k,l) = (a, k+1, l-a)`, `z . (a,k,l) = (a, k, l+1)`.

Let `N >= 4 n^2 + 4`, and `X = (Z/N)^3 x {0,1}`, where `a, k, l` are taken modulo `N`. Let `P` be the set of `(0,k,l)` with `0 <= l < h`, with `h` the integer part of `N/2`. The letters `y` and `z` act as above and do not change the last coordinate. The letter `x` acts as above and changes the last coordinate exactly at the points of `P`. We say that such a step *crosses* `P`; a step `x^-1` that ends in `P` crosses it too.

*Errors.* `[y,z] = 1` holds exactly. The relation `xy = zyx` holds exactly: both sides cross `P` at `(a,k,l)` if and only if `a = 0` and `0 <= l < h`, because `y` does not change `l` if `a = 0`. The two sides of `xz = zx` differ at `(a,k,l)` only if `a = 0` and exactly one of `l`, `l+1` is in `[0,h)`. These are two values of `l`. So `e = 2N/N^3 = 2/N^2`.

*The word.* It is trivial in the group, so it changes at most the last coordinate, and it does so if the number of crossings is odd. Let `u = [x^n,y^n] = x^n y^n x^-n y^-n`, so `w_n = x^n u x^-n u^-1`. We follow `w_n` from `(a,k,l)`, where `a` is represented by an integer with `1 <= a <= N`, and note the values of `l` at which the plane `a = 0` is crossed. The exponents of `x` in the course of the path lie between `a - 2n` and `a`.
- *`1 <= a <= n`.* The path crosses four times: in `u^-1 = y^n x^n y^-n x^-n` at `l` and at `l + (a-n)n`, in `x^-n` at `l - n^2`, and in the last `x^n` at `l`. (In `u`, applied at `a-n <= 0`, there is no crossing.) So the last coordinate changes if and only if exactly one of `l - (n-a)n` and `l - n^2` is in `[0,h)`. The two numbers differ by `an <= n^2`. As `h` and `N - h` are at least `n^2`, this holds for `2an` values of `l`.
- *`n < a <= 2n`.* In `u^-1` and in the outer powers of `x` there is no crossing. In `u`, applied at `a-n`, there are two crossings, at `l - n^2 + (a-n)n` and at `l`. These differ by `(2n-a)n`. This gives `2(2n-a)n` values of `l`.
- For all other `a` there is no crossing.

The sum over `a` is `2n (1 + ... + n) + 2n (0 + ... + (n-1)) = 2n^3`. For each such `(a,l)` all `N` values of `k` and both values of the last coordinate count. So `d(w_n) = 2n^3 N / N^3 = n^3 e`.

The Dehn function of the group is cubic.

**5. The matrix with rows (2,1), (1,1).** Let `D` be the matrix with rows `(2,1)`, `(1,1)`, and `P = Z^2` with basis `a_1, a_2`; then `b p b^-1 = Dp` for `p in P`. Each element is `b^j p` with unique `j in Z`, `p in P`, and

`b . (j,p) = (j+1, p)`, `s . (j,p) = (j, p + D^-j s)` for `s in P`.

Let `F_1 = F_2 = 1, F_3 = 2, ...` be the Fibonacci numbers. The first coordinate of `D^i a_1` is `F_(2i+1)` for `i >= 0`, and that of `D^-i a_1` is `F_(2i-1)` for `i >= 1`. Let `N` be even and at least `4 F_(2n+1)`, let `M > n` be a multiple of the order of `D` modulo `N`, and `X = Z/M x (Z/N)^2 x {0,1}`. Let `U` be the set of all `(0,p)` for which the first coordinate of `p` is one of `0, ..., N/2 - 1`. The letters `a_1`, `a_2` act as above and do not change the last coordinate. The letter `b` acts as above and changes the last coordinate exactly at the points of `U`.

*Errors.* `[a_1,a_2] = 1` holds exactly. In `b a_i = (D a_i) b` both sides give the same `(j,p)`, and they differ in the last coordinate only if `j = 0` and exactly one of `p` and `p + a_i` is in `U`. For `a_2` this never happens, for `a_1` it happens for two values of the first coordinate. So `e = 2N/(M N^2) = 2/(MN)`.

*The word.* We follow `w_n = [b^n a_1 b^-n, a_1]` from `(j,p)`. For `1 <= j <= n` the path crosses from level 1 to level 0 or back four times. With `s = D^-j a_1` and `v = D^(n-j) a_1` the crossings are at `p - s`, `p - s - v`, `p - v` and `p`. The first coordinates of `s` and `v` are `s_1 = F_(2j-1)` and `v_1 = F_(2(n-j)+1)`, and `s_1 + v_1 <= N/2`. Let `I = {0, ..., N/2 - 1}` in `Z/N`. The set of `q in Z/N` for which exactly one of `q`, `q - s_1` is in `I` consists of two intervals of length `s_1` that start at `0` and at `N/2`. The set of `q` for which an odd number of `q`, `q - s_1`, `q - v_1`, `q - s_1 - v_1` is in `I` is the symmetric difference of this set and its translate by `v_1`. It has `4 min(s_1, v_1)` elements. So the last coordinate changes for `4 min(s_1,v_1) N` values of `p`, and

`d(w_n) >= sum over j = 1..n of 4 min(F_(2j-1), F_(2(n-j)+1)) / (MN) = 2 e sum over j = 1..n of min(F_(2j-1), F_(2(n-j)+1))`.

If `n = 2m`, the terms `j = m` and `j = m+1` are both `F_(2m-1) >= 2^(m-1)`. So `A(w_n) >= 4 * 2^(m-1) = 2^(n/2 + 1)`.

The Dehn function of this group is exponential, which gives the upper bound. QED
