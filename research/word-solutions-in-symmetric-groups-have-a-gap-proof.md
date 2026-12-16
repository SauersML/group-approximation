---
rg: 2
id: word-solutions-in-symmetric-groups-have-a-gap-proof
kind: route
title: Count permutation actions of the kernel of a map onto Z that are fixed by the shift, and find at least c x loops of length at most x from the determinant of a square matrix over Z[s, 1/s]
target: word-solutions-in-symmetric-groups-have-a-gap
requires: []
---
Notation: `log` is the natural logarithm. `F_p` is the field with `p` elements.

`Γ` has `d` generators and `d - 1` relators. Its abelianization has rank at least 1, so there is a surjection `π: Γ -> Z`. Let `K` be its kernel, `t` in `Γ` with `π(t) = 1`, and `α(k) = t k t^(-1)` for `k` in `K`. Then `Γ = K ⋊ <t>`. Sections 1 and 2 use only that `Γ` is finitely generated and maps onto `Z`.

## 1. The formula

**Lemma 1.** Let `G` be a finite group. Then `|Hom(Γ, G)|` is `|G|` times the number of `G`-conjugacy classes of homomorphisms `φ: K -> G` that contain `φ o α`.

*Proof.* A homomorphism `f: Γ -> G` is the same as a pair `(φ, b)`, `φ = f|K`, `b = f(t)`, with `φ(α(k)) = b φ(k) b^(-1)` for all `k`. For given `φ` such a `b` exists exactly if `φ o α` is conjugate to `φ`, and then the possible `b` form a coset of the centralizer `C` of `φ(K)`. The class of `φ` has `|G| / |C|` members, and with `φ` each member of the class has this property. So each such class contributes `|G|`. ∎

For `G = Sym(n)` the classes are the isomorphism classes of `K`-sets with `n` points. Such a `K`-set is a finite multiset of finite transitive `K`-sets, and `α` permutes the isomorphism classes of these. The multiset is fixed by `α` exactly if it is a sum of whole orbits of `α`; these orbits are then finite. With loops and lengths as in the claim:

- (1) `h_n` is the number of multisets of loops with total length `n`.

The trivial `K`-set with one point is a loop of length 1. Adding it to a multiset gives `h_(n+1) >= h_n`, and `h_n >= h_0 = 1`. All `h_n` are finite, so there are finitely many loops of each length `ℓ`; let `c_ℓ` be their number. By (1), `sum h_n x^n = prod_ℓ (1 - x^ℓ)^(-c_ℓ)`. The well-known formula `sum h_n x^n = exp(sum s_n x^n / n)` gives

- (2) `s_n = sum of ℓ c_ℓ over all ℓ that divide n`.

The transitive `K`-set `K/R`, for a subgroup `R` of finite index, belongs to a loop exactly if `t^o R t^(-o)` is conjugate to `R` in `K` for some `o >= 1`. If `o` is the smallest such number, the length is `o [K : R]`.

## 2. A second loop is the same as a finite quotient that is not cyclic

**Lemma 2.** `Γ` has a loop other than the trivial one if and only if it has a finite quotient that is not cyclic. If all finite quotients of `Γ` are cyclic, then `|Hom(Γ, G)| = |G|` for every finite group `G`.

*Proof.* First, *if `J` is a normal subgroup of finite index in `Γ` and does not contain `K`, then `Γ` has a finite quotient that is not cyclic.* Suppose that `Γ/J` is cyclic, of order `m`. The image `Q` of `Γ` in `Γ/J x Z/m`, by the quotient map and by `π` mod `m`, has exponent dividing `m`. It maps onto `Z/m`, and the kernel of this map contains the image of `K`, which is not trivial. So `|Q| > m`, and `Q` is not cyclic.

Let `K/R` be in a loop, `R != K`. Then `t^o R t^(-o) = k R k^(-1)` for some `o >= 1` and `k` in `K`, and `s = k^(-1) t^o` normalizes `R`. The subgroup `L = R <s>` satisfies `L ∩ K = R` and `π(L) = oZ`. So it has finite index in `Γ`, and it does not contain `K`. The largest normal subgroup `J` of `Γ` inside `L` has finite index and does not contain `K`.

Conversely let `Γ/J` be finite and not cyclic. Then `J` does not contain `K`, since `Γ/K` is cyclic. So `K/(K ∩ J)` is a transitive `K`-set with more than one point, and `t` normalizes `K ∩ J`. This is a second loop.

Now let all finite quotients be cyclic and `f: Γ -> G` a homomorphism to a finite group. The kernel of `f` contains `K`, by the first paragraph. So `f` factors through `Z`, and there are `|G|` such maps. ∎

By (1), if the trivial loop is the only one, then `h_n = 1` for all `n`. This proves case 1.

## 3. A square matrix

Let `Γ` have a finite quotient that is not cyclic.

*A subgroup with two maps onto `Z/p`.* As in Lemma 2 there is a normal subgroup `J` of finite index that does not contain `K`. Let `M = K ∩ J`; it is normal in `Γ`, and `Q = K/M` is finite and not trivial. Choose `e >= 1` such that `t^e` acts trivially on `Q`, a prime `p` that divides `|Q|`, and a subgroup `A` of order `p` in `Q`. In `Γ/M` the elements of `A` commute with `t^e`, and together they generate `A x Z`. Let `Δ` be the preimage of this group in `Γ`, and `R = Δ ∩ K`. Then `Δ` has finite index in `Γ`, `π(Δ) = eZ`, `m = [K : R]` is finite, and

- (3) `Hom(Δ, F_p)` has dimension at least 2.

*The matrix.* A subgroup of index `j` in a group with `d` generators and `d - 1` relators has a presentation with `g = j(d - 1) + 1` generators and `g - 1` relators (Reidemeister and Schreier). Take such a presentation of `Δ`, and let `F` be the free group on its generators. By Euclid's algorithm on the values of `π` we find a basis `s, x_1, ..., x_(g-1)` of `F` with `π(s) = e` and `π(x_i) = 0`. The kernel of `F -> eZ` is free on the elements `s^j x_i s^(-j)`. So its abelianization is `Λ^(g-1)` with `Λ = Z[s, s^(-1)]`, where `s` acts by conjugation. The `g - 1` relators lie in this kernel, and `R` is the quotient by their normal closure in `F`. So

- (4) `R^ab = Λ^(g-1) / B Λ^(g-1)` for a *square* matrix `B` over `Λ`.

This is where one relator less than generators is used (as in Button, arXiv:0710.1586, proof of Theorem 3.1). Let `δ = det B`, an element of `Λ`. Since `Δ` is the semidirect product of `R` and `<s>`, its abelianization is `Z` plus `R^ab / (s - 1) R^ab`, and the second summand is `Z^(g-1) / B(1) Z^(g-1)`. By (3) the matrix `B(1)` is singular modulo `p`. So

- (5) `δ(1) = 0` modulo `p`.

**Lemma 3.** There are `c_1 > 0` and `x_1` such that for `x >= x_1` the module `R^ab` has at least `c_1 x` submodules over `Λ` of index at most `x`.

*Proof. First case: all coefficients of `δ` are divisible by `p`.* Then `B` modulo `p` is a square matrix with determinant 0 over the principal ideal domain `Λ_p = F_p[s, s^(-1)]`. So its cokernel `R^ab / p R^ab` has a free summand, and `R^ab` maps onto `Λ_p`. For each monic polynomial `f` over `F_p` of degree `r` with `f(0) != 0` the ideal `f Λ_p` has index `p^r`, and different `f` give different ideals. There are `(p - 1) p^(r-1)` of them for each `r >= 1`. With `p^r <= x < p^(r+1)` this is at least `(p - 1) x / p^2`.

*Second case: `δ` is not 0 modulo `p`.* By (5), `δ` modulo `p` has the root 1, so it is not of the form `u s^k` with `u` in `F_p`. Hence `δ` has at least two terms, and it has a complex root `θ != 0`. Let `E = Q(θ)`, and let `s` act on `E` as multiplication by `θ`. The matrix `B(θ)` is singular, so there is a nonzero homomorphism of `Λ`-modules `R^ab -> E`. Its image `I` is a nonzero finitely generated module over `Z[θ, 1/θ]`. Let `O` be the ring of integers of `E`, and choose an integer `N >= 1` such that `Z[θ, 1/θ, 1/N] = O[1/N]`. (There is one: `θ` and `1/θ` lie in `O[1/N]` for suitable `N`, and finitely many generators of the ring `O` are polynomials in `θ` with rational coefficients.) Then `I[1/N]` is a nonzero fractional ideal of the Dedekind domain `O[1/N]`. Let `V` be a submodule over `O[1/N]` of finite index in `I[1/N]`. On the finite group `I[1/N]/V` division by `N` is the same as multiplication by some power of `N`. So `I -> I[1/N]/V` is onto, and `I ∩ V` has the same index in `I` as `V` in `I[1/N]`. Different `V` have different `I ∩ V`, since `V = (I ∩ V)[1/N]`. The submodules `V` of index at most `x` correspond to the ideals of `O[1/N]` of norm at most `x`, that is, to the ideals of `O` of norm at most `x` that are prime to `N`. Their number is asymptotically a positive constant times `x` (Dedekind and Weber: this holds for all ideals of `O`, and leaving out the multiples of finitely many primes changes only the constant). ∎

## 4. Many loops

*From submodules to loops.* A submodule as in Lemma 3, of index `j`, has a preimage `S` in `R`. It has index `j` in `R`, it is normal in `R`, and `s` normalizes it. Write `s = k t^e` with `k` in `K`. Then `t^e S t^(-e)` is conjugate to `S` in `K`. So `K/S` belongs to a loop, and its length is at most `e [K : S] = e m j`.

*How many `S` give the same loop?* The loop consists of at most `e` classes of `K`-sets. A class contains `K/S` for the conjugates of one `S`, and there are at most `[K : R] = m` conjugates, since `S` is normal in `R`. So at most `e m` of our subgroups belong to one loop.

With `c_2 = c_1 / (e m)^2` there are, for all large `x`, at least `c_2 x` loops of length at most `x`. We have `c_2 <= 1` or replace it by 1.

*Counting.* Let `n` be large and `x = floor(sqrt(n))`. Choose `r = floor(c_2 x) - 1` different nontrivial loops of length at most `x`. For every subset of them the total length is at most `r x <= n`. Fill up with the trivial loop to total length `n`. By (1) this gives `h_n >= 2^r`. So `h_n >= exp(c sqrt(n))` for all large `n`, with any `c < c_2 log 2`. This proves case 2 and the theorem. ∎

*The form of the bound is best possible.* For `ab = ba` one has `h_n = p(n)`, the number of partitions, and `log p(n)` is asymptotically `π sqrt(2n/3)`, with the number `π`.

*An earlier version.* The first proof of this page stayed with `p`-groups. It showed that condition (3) passes from `Δ` to all normal subgroups of index `p`, because one relator less than generators leaves a quotient of order at least `p^4` with two generators. This gives a chain of loops with lengths at most `C p^i` and only `h_n >= n^(c log n)`.

## 5. The remarks on words

*Subgroup numbers.* In case 2 there are infinitely many loops, and finitely many of each length. By (2), `s_n >= n` whenever `n` is the length of a loop. So `s_n >= n` for infinitely many `n`, and `s_n` has no finite limit. In case 1, `s_n = 1` for all `n`.

*Baumslag's word.* In a finite quotient of `<a, b | c^(-1) a c = a^2>`, `c = b^(-1) a b`, the elements `a` and `c` have the same order `m`. From `c^m = 1` we get `a = a^(2^m)`, so `m` divides `2^m - 1`. If `m > 1`, let `q` be the smallest prime factor of `m`. The order of 2 modulo `q` divides `m` and `q - 1`, so it is 1, and `q` divides 1. This is false. So `a = 1`, and the quotient is cyclic. That the group is not cyclic, so that `w` is not primitive, is Baumslag's theorem.

*The test.* Let the exponents of `b` in `w` add up to 0, and let `D` be as in the claim, not of the form `t^k` or `-t^k`. Then `D` is not a unit of `Z[t, t^(-1)]`, so `Z[t, t^(-1)]/(D)` is a nonzero finitely generated commutative ring, and it has a finite field `E` as a quotient. Let `λ != 0` be the image of `t`. In the group of maps `x -> λ^i x + u` of `E`, let `a` be `x -> x + 1` and `b` be `x -> λ x`. Then `b^i a b^(-i)` is `x -> x + λ^i`, so `w(a, b)` is `x -> x + D(λ) = x`. If `λ != 1`, then `a` and `b` do not commute, and `Γ` has a finite quotient that is not abelian. If `λ = 1`, then `E` is generated by 1, so it is `F_p` for a prime `p`, and `D(1) = 0` in it. So `a -> (1, 0)`, `b -> (0, 1)` defines a map of `Γ` onto `F_p x F_p`. If `w` lies in the commutator subgroup, then `D(1) = 0`, and `D` is not `t^k` or `-t^k`.

*The converse of the test is false.* Let `a, b` be generators of `Alt(5)`, `a != 1`. Let `N` be the normal closure of the letter `a` in the free group `F_2`. Its image is `Alt(5)`, because this group is simple, and the image of `[N, N]` is `Alt(5)`, because this group is perfect. So some `v` in `[N, N]` has the image `a^(-1)`. The word `w = a v` has `D = 1`, and `<a, b | w>` maps onto `Alt(5)`.

*The table.* For `ab = ba` the kernel `K` of the exponent sum in `b` is `Z` with trivial action of `t`. For `a^2 b^2 = 1` put `x = ab`; the relation becomes `x b^(-1) x b = 1`, so `b^(-1) x b = x^(-1)`, and `K = Z` is generated by `x`, with `t` acting by `-1`. In both cases there is one transitive `K`-set of each size, and it is fixed. For `b^(-1) a b = a^m`, `K` is the additive group `Z[1/m]`. It has one subgroup of each index prime to `m` and no other subgroups of finite index, and all are fixed. For the two equations `a^2 = 1` and `ab = ba`, `K = Z/2` has two transitive sets, of sizes 1 and 2, both fixed; the number of ways to write `n` with parts 1 and 2 is `floor(n/2) + 1`. For `a^2 = 1` alone, `h_n` is the number of solutions `a`, since `b` is free.
