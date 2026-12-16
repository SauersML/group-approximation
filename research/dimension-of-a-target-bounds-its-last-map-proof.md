---
rg: 2
id: dimension-of-a-target-bounds-its-last-map-proof
kind: route
title: The epsilon-net theorem for kernels, and a count of zero patterns
target: dimension-of-a-target-bounds-its-last-map
requires: []
---

**Lemma 1.** If `N ≠ F` is normal, a uniform `r ∈ S_l` lies in `N` with probability at most `1 - 1/q`.

*Proof.* Let `φ : F → F/N`. Fix the first `l-1` letters of `r`, a reduced word `u` with last letter `a`. The last letter `b` is uniform among the `q` letters different from `a^-1`, and `φ(ub) = 1` means `φ(b) = φ(u)^-1`. Suppose this holds for all `q` choices of `b`. Then `φ` is constant on all letters except `a^-1`. Since `M >= 2`, these contain another generator and its inverse, and `a`. So every
letter has the same image `h`, with `h^2 = 1`, and `φ(r) = h^l = h ≠ 1`, a contradiction. So for each `u` at least one of the `q` choices fails. ∎

*Even `l`.* The same argument shows: if all `q` choices succeed for some `u`, then every letter has the same image `h` with `h^2 = 1`. So `N = F`, or `N = E`, the kernel of the map that sends every generator to the element of order 2. For all other `N` the bound `1 - 1/q` holds. The proof of Theorem 1 below uses the lemma only for the members of `Φ'`. So it holds for even `l` when `Φ'` is cofinal in `Φ \ {E}`. The count of traces in
Theorem 2 does not use that `l` is odd, and it bounds the traces of a smaller family too. A representation with image of order greater than 2 has a kernel different from `F` and `E`. For Theorem 3 let `Φ` consist of the kernels other than `E` of the surjections onto `Z/p`, for all `p`, and of the kernels of the maps onto `Z/4` that send every generator to `1` or `-1`. If the abelianization of `Q` is not `Z/2`, then a member of `Φ` survives: otherwise `E` is the only kernel of a surjection
from `Q` onto some `Z/p`, so the abelianization is a cyclic 2-group, and if its order is at least 4 it maps onto `Z/4` in this way. The new maps add at most `2^M` traces.

**Theorem 1.** Let `Φ'` be cofinal, and let `Π(m)` be the largest number of sets `{j : z_j ∈ N}`, `N ∈ Φ'`, for a list `z_1, ..., z_m` in `S_l`. We show, for `K >= 8q`,

```text
P( some N ∈ Φ contains r_1, ..., r_K )  <=  2 Π(2K) 2^(-K/(2q)) .          (1)
```

It is enough to treat `N ∈ Φ'`. Take a second independent sample `r'_1, ..., r'_K`. Let `A` be the event that some `N ∈ Φ'` contains all `r_j`, and `B` the event that some `N ∈ Φ'` contains all `r_j` while at least `K/(2q)` of the `r'_j` are not in it. Given the `r_j`, and an `N` that contains them, the number of `j` with `r'_j ∉ N` is binomial with mean `μ >= K/q` by Lemma 1. By Chebyshev it is below `μ/2` with
probability at most `4/μ <= 4q/K <= 1/2`. So `P(B) >= P(A)/2`.

Now fix the `K` pairs `{r_j, r'_j}` and exchange the two members of each pair independently with probability `1/2`. This does not change the distribution. There are at most `Π(2K)` different traces on the `2K` words. For one trace, `B` requires that no pair has both members outside `N`, that at least `K/(2q)` pairs have exactly one member outside, and that in each of these the outside member is on the second place.
This has probability at most `2^(-K/(2q))`. So `P(B) <= Π(2K) 2^(-K/(2q))`, which gives (1).

Let `v` be the VC dimension of the traces of `Φ'`. If `v = 0` there is only one trace and `Π = 1`. If `v >= 1`, then `Π(2K) <= (2eK/v)^v` by the lemma of Sauer and Shelah. Put `y = K/v` and `y_0 = 16 q log_2(16q)`, so `y >= y_0`. The function `y/(4q) - log_2(2ey)` increases for `y >= 4q/ln 2`, and at `y_0` it is not negative, because `2e · 16q · log_2(16q) <= (16q)^4`. So `Π(2K) <= 2^(K/(4q))`. Also `t+1 <= K/(4q)`, and
`K >= 8q`. So the right side of (1) is at most `2^(1 - K/(4q)) <= 2^-t`. ∎

**Theorem 2.** Let `Ω` be an algebraically closed field of the given characteristic, of infinite transcendence degree. The image of a representation of `F` of degree at most `s` lies in `GL_s` of a finitely generated field, after adding a trivial summand, and this field embeds in `Ω`. So it is enough to count traces of maps `F → GL_s(Ω)`. Let `X_1, ..., X_M` be the images of the generators. For a word `w` of length `l` replace each
`X_i^-1` by the adjugate `det(X_i) X_i^-1`. Then `φ(w) = 1` holds exactly when a matrix equation holds between the product and the product of the determinants of the inverted letters. These are `s^2` equations between polynomials of degree at most `l s` in the `M s^2` entries. So the trace of `φ` on `m` words is determined by which of `m s^2` polynomials vanish at the point `(X_i)`. The sum of their degrees is at most
`D = m l s^3`.

*Zero patterns* (Rónyai, Babai and Ganapathy, *On the number of zero-patterns of a sequence of polynomials*, J. Amer. Math. Soc. 14 (2001) 717–735). For each pattern that occurs choose a point `u`, let `T_u` be the set of polynomials that do not vanish at `u`, and let `g_u` be their product. Then `g_u(u') ≠ 0` exactly when `T_u ⊆ T_{u'}`. In a linear relation between the `g_u` take a set `T_{u'}` that is minimal among those with nonzero
coefficient, and evaluate at `u'`: only the term of `u'` remains, a contradiction. So the `g_u` are linearly independent polynomials of degree at most `D` in `n = M s^2` variables, and their number is at most `C(D+n, n) <= (D+1)^n`.

So `Π(2K) <= (2 K l s^3 + 1)^(M s^2)`, and (1) gives the bound. For `K = C s^2 log(ls)` with `C` large, depending on `M`, the bound tends to `0`. For `K = ⌊q^(dl)⌋` and `s <= q^((d/2-ε)l)` the logarithm of the first factor is `O(l q^((d-2ε)l))`, which is small compared with `K`. ∎

**Theorem 3.** A finitely generated group that is not perfect has a quotient `Z/p` for a prime `p`. So let `Φ` be the set of kernels of the surjections `F → Z/p`, for all `p`. Let `a_1, ..., a_m ∈ Z^M` be the images of `m` words; the sums of the absolute values of their coordinates are at most `l`. For fixed `p`, a trace is a set `{j : λ·a_j = 0}` with `λ` in `F_p^M`. It is a flat of the matroid of the vectors `a_j` modulo `p`, so it is
determined by at most `M` of its members, and there are at most `(m+1)^M` flats. If `p` divides no nonzero minor of the matrix `(a_1, ..., a_m)`, this matroid is the one over the rationals, so all these primes together give at most `(m+1)^M` traces. There are at most `C(m+M, M) <= (m+1)^M` minors. By Hadamard's inequality each is at most `l^M`, so a nonzero one has at most `M log_2 l` prime divisors. So

```text
Π(m)  <=  (m+1)^M + (m+1)^(2M) · M log_2 l .
```

By (1) the probability that `Q` is not perfect is at most `2 Π(2K) 2^(-K/(2q))`. This tends to `0` when `K/log log l → ∞`. ∎

**Finite 3-groups.** Let `M >= 3`, let `F_1` be the free group on all generators except the first one, `a`, and let `n >= 1`. Choose a finite 3-group `B`, a quotient of `F_1`, in which the ball of radius `2n` of `F_1` embeds; this is possible because free groups are residually 3-finite. Let `V` be the `F_3`-vector space with basis `B`, and `W` the space of `B`-coinvariants of the exterior square of `V`. So `W` is spanned by the
classes `z_b` of `1 ∧ b`, with `z_1 = 0` and `z_{b^-1} = -z_b`, and these are the only relations. On `V × W` the product `(v,x)(v',x') = (v+v', x+x'+2[v∧v'])` defines a group of exponent 3 on which `B` acts, trivially on `W`. Let `Γ` be its semidirect product with `B`. It is a finite 3-group, generated by `a = (1,0)` and `B`, and `W` is central. The commutator of `a` and `b a b^-1` is `z_b` (since `2·2 = 1` in `F_3`), and
`a^3 = 1`. So the reduced words

```text
a b a b^-1 a^-1 b a^-1 b^-1 a^3   (length 4n+7),      a b a^2 b^-1 a^-1 b a^-2 b^-1 a^3   (length 4n+9),
```

for `b ∈ F_1` of length `n`, represent `z_b` and `2 z_b`. Take one `b` from each pair `{b, b^-1}`; there are at least `(2M-3)^n / 2` such `b`. The corresponding `z_b` are linearly independent. For a set `D` of these `b`, the span of the `z_b`, `b ∈ D`, is central, hence normal, and contains no other of the `z_b`. So the kernels of the maps from `F` to the quotients of `Γ` by these spans shatter the set of words. Every odd `l >= 11` is of the form
`4n+7` or `4n+9` with `n >= 1`. ∎
