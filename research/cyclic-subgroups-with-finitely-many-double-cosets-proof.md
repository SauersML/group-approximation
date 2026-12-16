---
rg: 2
id: cyclic-subgroups-with-finitely-many-double-cosets-proof
kind: route
title: "A Ramsey bound for repeated differences of exponents, broken by two paths through an arithmetic progression"
target: cyclic-subgroups-with-finitely-many-double-cosets
requires: []
---
This is the proof of K. Muliarchyk (<https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/17_68.pdf>), in our words and with more details. One step is different. The paper cites a theorem of E. Jabara on groups with an automorphism group with few orbits. It is needed for abelian groups only, and Lemma 1 proves this case. The theorems of Ramsey and van der Waerden are used.

## Set-up

Let `C = ⟨a⟩` and let `G` be the union of `r` double cosets of `C`. If `C` is finite, so is `G`. From now on `C` is infinite. Write `α(x) = a x a^-1` and `x_i = α^i(x)` for integers `i`. The elements `x_i` are the *`C`-conjugates* of `x`.

Let `J` be the set of all `g` in `G` with `C ∩ g C g^-1 ≠ 1`. A nontrivial subgroup of an infinite cyclic group has finite index. So `g` is in `J` exactly when `C ∩ g C g^-1` has finite index in both groups, and `J` is a subgroup. It contains `C`, so it is a union of double cosets. For `g` in `J` the double coset `CgC` consists of `[C : C ∩ g C g^-1]` left cosets of `C`, a finite number. Hence `[J : C]` is finite.

**(1)** *If `f ∉ J`, then `C ∩ f J f^-1 = 1`.* A nontrivial element of the intersection has infinite order. Since `[J : C]` is finite, a positive power of it lies in `f C f^-1`, so `C ∩ f C f^-1 ≠ 1` and `f ∈ J`.

**(2)** *If `f ∉ J`, then `a^p f a^q` determines `p` and `q`, and no `a^k` with `k ≠ 0` commutes with `f`.* If `a^p f a^q = a^s f a^t`, then `a^(p-s) = f a^(t-q) f^-1` lies in `C ∩ f C f^-1 = 1`. If `a^k` commutes with `f`, then `a^k = f a^k f^-1` lies there too.

## Two lemmas on abelian groups

**Lemma 1.** *An abelian group `N` with an automorphism `β` that has only finitely many orbits on `N` is finite.*

*Proof.* Write `N` additively. Suppose `x` in `N` has infinite order. There are infinitely many primes, so for three different primes `p_0, p_1, p_2` the elements `p_i x` lie in one orbit, say `p_i x = β^(m_i)(p_0 x)` for `i = 1, 2`. In `Q ⊗ N` the image of `x` is not zero, and `β^(m_i) x = c_i x` with `c_i = p_i / p_0`. So `c_1^(m_2) x = β^(m_1 m_2) x = c_2^(m_1) x` and `c_1^(m_2) = c_2^(m_1)`. The prime `p_1` occurs only on the left, so `m_2 = 0`. Then `c_2 = 1`, which is false.

So `N` is a torsion group. Finitely many orbits give finitely many orders of elements, so `eN = 0` for some `e = l_1 l_2 ... l_k` with primes `l_i`. Suppose `N` is infinite. In the chain `N ⊇ l_1 N ⊇ l_1 l_2 N ⊇ ... ⊇ 0` some quotient `Q = M / lM` with `l` prime is infinite. The subgroup `M` is a union of orbits, so `β` has finitely many orbits on `Q`, and one of them is infinite, say that of `x`. If the vectors `β^i(x)`, `i` in `Z`, were linearly dependent over the field with `l` elements, they would span a finite space and the orbit would be finite. So they are independent. For `k ≥ 1` the elements `x + β^k(x)` then lie in different orbits: `β^m(x + β^k(x)) = x + β^j(x)` with `k, j ≥ 1` means `{m, m + k} = {0, j}`, so `m = 0` and `k = j`. This contradicts the finite number of orbits. ∎

**Lemma 2.** *Let `N` be an abelian subgroup of `G` with `N ∩ C = 1`, and let `a^b` normalize `N` for some `b ≠ 0`. Then `N` is finite.*

*Proof.* Let `D = ⟨a^b⟩`. Then `C` is the union of `|b|` cosets of `D`, so `G` is the union of at most `b^2 r` double cosets of `D`. The map `x ↦ xD` from `N` to `G/D` is injective, and `a^b x a^-b D = a^b x D`. If `x, y` in `N` lie in one double coset of `D`, then `yD = a^(bk) x D = α^(bk)(x) D` for some `k`, so `y = α^(bk)(x)`. Hence `α^b` has at most `b^2 r` orbits on `N`. Apply Lemma 1. ∎

## No commuting relation outside `J`

**Lemma 3.** *Let `h ∉ J`. There are no integers `u, v, w` with `h_u h_v = h_w` and `h_u h_v = h_v h_u`.*

*Proof.* Suppose there are. Put `n = v - u` and `m = w - u`. Applying powers of `α` we get for every integer `i`

`h_i h_(i+n) = h_(i+m)`, and `h_i` commutes with `h_(i+n)`.

*Case `n ≠ 0`.* We show by induction on `k ≥ 0` that `h_i` commutes with `h_(i+kn)` for all `i`. This is clear for `k = 0, 1`. Let it be true up to some `k ≥ 1`. The elements `h_(i+m)` and `h_(i+m+kn)` commute, that is, `h_i h_(i+n)` commutes with `h_(i+kn) h_(i+(k+1)n)`. By induction `h_(i+n)` commutes with the other three factors, and `h_i` commutes with `h_(i+kn)`. Cancelling, `h_i` commutes with `h_(i+(k+1)n)`. So `N = ⟨h_(jn) : j in Z⟩` is abelian, and `a^n` normalizes it.

*Case `n = 0`.* Then `h_i^2 = h_(i+m)`. Here `m ≠ 0`, since otherwise `h = 1` would lie in `J`. The groups `⟨h_(jm)⟩`, `j` in `Z`, form a chain, so their union `N` is abelian, and `a^m` normalizes it.

In both cases `N` contains `h`. An element of `N ∩ C` commutes with `h`, so `N ∩ C = 1` by (2). By Lemma 2 `N` is finite. So some power of `a` other than 1 commutes with `h`, against (2). ∎

## Repeated differences

For `g ∉ J` and an integer `δ` let `E_δ(g)` be the set of all integers `t` with

`g a^t g = a^P g a^Q` for some integers `P, Q` with `P + Q - t = δ`.

**Lemma 4.** *Let `h = g a^-δ`. The elements `h_t` with `t` in `E_δ(g)` commute with each other.*

*Proof.* For `t` in `E_δ(g)` we compute

`h h_(t+δ) = g a^-δ a^(t+δ) g a^-δ a^(-t-δ) = g a^t g a^(-t-2δ) = a^P g a^(Q-t-2δ) = a^P g a^-δ a^-P = h_P`,

because `Q - t - 2δ = -δ - P`. So `h_i = h_(i+A) h_(i+B)` for all `i`, with `A = -P` and `B = A + t + δ`. For `s` in `E_δ(g)` we get in the same way `h_i = h_(i+D) h_(i+E)` with `E = D + s + δ`. Use one rule and then the other for both factors, in the two possible orders:

`h_(A+D) h_(A+E) h_(B+D) h_(B+E) = h_0 = h_(D+A) h_(D+B) h_(E+A) h_(E+B)`.

Cancel the first and the last factor: `h_(A+E)` commutes with `h_(B+D)`. Apply `α^(-A-D-δ)`: the indices become `E - D - δ = s` and `B - A - δ = t`. ∎

**Lemma 5.** *Let `d ≠ 0` and let `L_d` be the set of all `x` in `G` that commute with `x_d`. In every double coset outside `J` the elements of `L_d` are all `C`-conjugate.*

*Proof.* `L_d` is invariant under `α`. Let `f ∉ J`. Every `a^p f a^q` is `C`-conjugate to `f a^s` with `s = p + q`. The element `f a^s` commutes with `(f a^s)_d = f_d a^s` exactly when `f f_(d+s) = f_d f_s`, that is, when

`f^-1 f_d = α^s(f_d f^-1)`.

This holds for at most one `s`, if no `a^k` with `k ≠ 0` commutes with `f_d f^-1`. By (2) it is enough that `f_d f^-1 = a^d f a^-d f^-1` is not in `J`. Otherwise `f a^-d f^-1` is in `J`, so `C ∩ f^-1 J f ≠ 1`, against (1) for `f^-1`. ∎

By Ramsey's theorem there is for every `k` a number `R(k)` such that in every colouring of the edges of the complete graph on `R(k)` vertices with `r` colours some `k` vertices have all edges between them of one colour.

**Proposition 6.** *Let `g ∉ J`, `δ` an integer and `d ≠ 0`. Fewer than `R(3)` integers `t` have both `t` and `t + d` in `E_δ(g)`.*

*Proof.* Suppose `t_1, ..., t_R` are different integers of this kind, `R = R(3)`. Let `h = g a^-δ`, which is not in `J`, and `u_ij = h_(t_i)^-1 h_(t_j)` for `i < j`. By Lemma 4 all the elements `h_(t_i)` and `h_(t_i+d)` commute. So all `u_ij` commute with each other and lie in `L_d`. They are not in `J`: with `m = t_j - t_i ≠ 0` we have `u_ij = a^(t_i) (h^-1 a^m h) a^(-t_j)`, and `h^-1 a^m h` in `J` would contradict (1) for `h`. Colour the edge `ij` by the double coset of `u_ij`. There are `i < j < k` for which `u_ij, u_jk, u_ik` lie in one double coset. By Lemma 5 they are `C`-conjugates of one element outside `J`. But `u_ij u_jk = u_ik`, and the two factors commute. This contradicts Lemma 3. ∎

## Two paths

Suppose `[G : C]` is infinite. Since `[J : C]` is finite, there is `u ∉ J`. Let `b = u a u^-1`. By (1) for `u^-1` no `b^k` with `k ≠ 0` lies in `J`. In particular `b` has infinite order and `⟨b⟩ ∩ C = 1`.

Let `S = R(4)` and choose `M ≥ S + R(3)`. By van der Waerden's theorem, applied to the colouring of `n ≥ 1` by the double coset of `b^n`, there are `A, D ≥ 1` such that all elements of

`X = {b^(A+jD) : 0 ≤ j ≤ M}`

lie in one double coset `C f C`.

Next colour the edge between `i < j` in `{0, ..., S}` by the double coset of `b^((j-i)D)`. There are four numbers with all edges of one colour. If the first two gaps between them differ, take the first three numbers; otherwise take the first, the second and the fourth. This gives `k ≠ l`, both positive and `k + l ≤ S`, such that

`v = b^(kD)`, `w = b^(lD)` and `z = vw = wv`

lie in one double coset `C g C`. The elements `f` and `g` are not in `J`. By (2) we can write uniquely

`y = a^(P_y) g a^(Q_y)` for `y = v, w, z`, and `x = a^(p(x)) f a^(q(x))` for `x` in `X`.

The functions `p` and `q` are injective on `X`: if `p(x) = p(y)`, then `x^-1 y` is in `C`, and if `q(x) = q(y)`, then `y x^-1` is in `C`; but `⟨b⟩ ∩ C = 1`.

Let `x = b^(A+jD)` with `0 ≤ j ≤ M - S`. Then `vx`, `wx` and `zx` are in `X`. Put `T(x) = p(x) - p(zx)`.

*The first path is `x, vx, zx`.* From `v = (vx) x^-1` and `w = (zx)(vx)^-1` we get

`a^(-p(vx)) v a^(p(x)) = f a^(q(vx)-q(x)) f^-1` and `a^(-p(zx)) w a^(p(vx)) = f a^(q(zx)-q(vx)) f^-1`.

The right sides commute. Multiply the left sides in both orders and compare:

`v a^(T(x)) w = a^(p(vx)-p(zx)) z a^(p(x)-p(vx))`.

Insert the expressions for `v, w, z`:

`g a^(Q_v+P_w+T(x)) g = a^(p(vx)-p(zx)+P_z-P_v) g a^(Q_z+p(x)-p(vx)-Q_w)`.

The two exponents on the right have the sum `T(x) + P_z + Q_z - P_v - Q_w`. Put `c = Q_v + P_w` and `δ = (P_z + Q_z) - (P_v + Q_v) - (P_w + Q_w)`. The sum minus `c + T(x)` is `δ`. So `c + T(x)` is in `E_δ(g)`.

*The second path is `x, wx, zx`.* It exchanges `v` and `w` and changes neither `T(x)` nor `δ`. With `c' = Q_w + P_v` we get that `c' + T(x)` is in `E_δ(g)`.

*`c ≠ c'`.* We have `g a^c g = a^(-P_v) v w a^(-Q_w) = a^(-P_v) z a^(-Q_w)` and `g a^(c') g = a^(-P_w) w v a^(-Q_v) = a^(-P_w) z a^(-Q_v)`. If `c = c'`, these are equal, and (2) for `z ∉ J` gives `P_v = P_w` and `Q_v = Q_w`. Then `v = w`, which is false because `k ≠ l`.

*Different `x` give different `T(x)`.* From `z = (zx) x^-1` we get

`e_x := a^(-p(zx)) z a^(p(x)) = f a^(q(zx)-q(x)) f^-1`.

It is not 1 because `q` is injective, and it is the `C`-conjugate of `z a^(T(x))` by `a^(-p(zx))`. Let `T(x) = T(y)`. Then `e_y` is the conjugate of `e_x` by `a^m` with `m = p(zx) - p(zy)`. So `f C f^-1` and its conjugate by `a^m` have a nontrivial common element. This says `f^-1 a^m f ∈ J`, so `a^m` is in `C ∩ f J f^-1 = 1` and `m = 0`. As `p` is injective, `zx = zy` and `x = y`.

So the `M - S + 1 > R(3)` starting points `x` give as many different integers `t = c + T(x)`, and both `t` and `t + (c' - c)` are in `E_δ(g)`. This contradicts Proposition 6. ∎
