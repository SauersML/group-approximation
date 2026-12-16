---
rg: 2
id: finitary-matrix-group-with-centre-z-one-over-p-pf
kind: route
title: "Remove the special row and column by vectors in general position, then let the rest act on a complex of cubes of marked partitions; a cycle is pushed into the star of one vertex"
target: finitary-matrix-group-with-centre-z-one-over-p
requires: []
---

Notation. `p` is a prime, `R = Z[1/p]`, `P = {p^i : i in Z}`. Maps act from the left. "Finitely generated" and `FP_n` are over the integral group ring. If `K` is a set and `m` an element of it, `K-m` means `K - {m}`.

## 0. Algebra

For a ring `S` and an `S`-module `M`, say that `M` is `FP_0` if it is finitely generated, and `FP_{n+1}` if there is a surjection from a free module of finite rank to `M` whose kernel is `FP_n`. A group `G` is `FP_n` if the trivial `Z[G]`-module `Z` is. Every group is `FP_0`. A module that is `FP_{n+1}` is `FP_n` (induction).

**(A1)** *If `0→A→B→C→0` is exact and `A`, `C` are `FP_n`, then `B` is `FP_n`.* Take surjections `Q_A→A`, `Q_C→C` as in the definition and lift `Q_C→C` to `B`. Then `Q_A ⊕ Q_C → B` is onto, and its kernel is an extension of the kernel for `C` by the kernel for `A`. Induction.

**(A2)** *If `0→K→B→M→0` is exact, `B` is `FP_n` and `K` is `FP_{n-1}` (no condition on `K` if `n = 0`), then `M` is `FP_n`.* For `n >= 1` take `Q→B` onto with kernel `K_1` of type `FP_{n-1}`. The kernel of `Q→B→M` is an extension of `K` by `K_1`, so it is `FP_{n-1}` by (A1).

**(A3)** *If `C_n→…→C_0→M→0` is exact at `C_{n-1}, …, C_0, M`, and `C_i` is `FP_{n-i}`, then `M` is `FP_n`.* Let `K` be the kernel of `C_0→M`. By induction `K` is `FP_{n-1}`. Use (A2).

**(A4)** *If `M` is `FP_n` for all `n`, then it has a resolution by free modules of finite rank.* Let `Q→M` be onto with `Q` free of finite rank and kernel `K`. It is enough that `K` is `FP_n` for all `n`. Given `n`, take `Q'→M` onto, `Q'` free of finite rank, with kernel `K'` of type `FP_n`. The fibre product `E = Q ×_M Q'` is an extension of `Q` by `K'`, so it is `FP_n`. It is also an extension of `Q'` by `K`, so `E ≅ K ⊕ Q'`, and `K ≅ E/Q'` is `FP_n` by (A2).

**(A5)** *If `H <= G` and `H` is `FP_n`, then `Z[G/H]` is `FP_n` over `Z[G]`.* `Z[G]` is free as a right `Z[H]`-module. So `Z[G] ⊗_{Z[H]} –` is exact; it maps `Z[H]` to `Z[G]` and `Z` to `Z[G/H]`.

**(A6) Criterion.** *Let `X_0, …, X_n` be `G`-sets with finitely many orbits each, such that the stabilizers of the points of `X_i` are `FP_{n-i}`. Let `Z[X_n]→…→Z[X_0]→Z→0` be `G`-linear and exact at `Z[X_{n-1}], …, Z[X_0], Z`. Then `G` is `FP_n`.* Each `Z[X_i]` is a finite direct sum of modules `Z[G/H]`. Use (A5), (A1) and (A3).

**(A7)** *If `A` is normal in `G`, and `A` and `G/A` are `FP_n` for all `n`, then so is `G`.* By (A4) there is a resolution of `Z` by modules `Z[G/A]^k`. Over `Z[G]` these are `FP_n` for all `n` by (A5). Use (A3).

**(A8)** *Let `A <= G`, let `τ` in `G` satisfy `τAτ^{-1} ⊆ A`, and let `χ: G→Z` be a homomorphism with `χ(A) = 0`, `χ(τ) = 1`. Suppose that every element of `G` is of the form `τ^{-i} a τ^j` with `a` in `A` and `i, j >= 0`. If `A` is `FP_n` for all `n`, then so is `G`.* Put `φ(gA) = gτ^{-1}A`. This is well defined on `G/A`, since `gaτ^{-1}A = gτ^{-1}(τaτ^{-1})A = gτ^{-1}A`. The sequence

`0 → Z[G/A] --(φ-1)--> Z[G/A] → Z → 0`

is exact. *Injective:* `χ` is defined on `G/A`, and `φ` lowers it by 1. If `φ(x) = x ≠ 0`, compare the largest value of `χ` on the supports of both sides. *Exact in the middle:* for `g = τ^{-i}aτ^j` we have `φ^j(gA) = τ^{-i}A = φ^i(A)`. So all cosets are equal in the cokernel of `φ-1`. Now use (A5) and (A3).

## 1. Thompson's group and marked partitions

We work in the group of order automorphisms of the ordered set of rational numbers. For an integer `i >= 1` let

`μ_i(x) = x` for `x <= i-1`, `(x+i-1)/2` for `i-1 <= x <= i+1`, `x-1` for `x >= i+1`.

So `μ_i` pushes the two unit intervals `[i-1,i]`, `[i,i+1]` together into `[i-1,i]`. It fixes the integers below `i`, it maps `i` to `i-1/2`, and `j` to `j-1` for `j > i`.

**(F0)** `μ_i μ_{j+1} = μ_j μ_i` for `i < j`. (Both sides push the unit intervals number `i`, `i+1` together, and those with the numbers `j+1`, `j+2`.)

For `1 <= m <= n` let `T(m,m) = {1}` and `T(m,n+1) = {e μ_i : e in T(m,n), 1 <= i <= n}`. (These are the forests with `m` roots and `n` leaves.) Then `T(m,n) T(n,k) ⊆ T(m,k)`. By induction, every `e` in `T(m,n)` maps `[0,n]` onto `[0,m]`, is affine on every interval `[i-1,i]` with `1 <= i <= n`, is the identity for `x <= 0`, and is `x - (n-m)` for `x >= n`.

**(F1)** *For `e` in `T(m,N)` and `e'` in `T(m,N')` there are `M`, `a` in `T(N,M)` and `a'` in `T(N',M)` with `ea = e'a'`.* For `e = μ_i`, `e' = μ_j` this is (F0), with `a`, `a'` of length at most one (`a = a' = 1` if `i = j`). The general case follows by filling a rectangle with such squares.

Let `H_n` be the set of all `h` for which there are `N` and `e` in `T(n,N)` with `he` in `T(1,N)`. Let `F = H_1`. (This is Thompson's group `F`, see (F12); the name is not used in the proof.)

**(F2)** *`F` is a group. It acts on `H_n` by multiplication from the left, and this action is simply transitive.* Let `h = te^{-1}` and `h' = t'e'^{-1}` be in `H_n`, with `t`, `t'` in `T(1,·)` and `e`, `e'` in `T(n,·)`. By (F1) `ea = e'a'`, so `h'h^{-1} = (t'a')(ta)^{-1}` is in `F`. If `b = t_1t_2^{-1}` is in `F`, take `t_2a = ta'`. Then `bh = (t_1a)(ea')^{-1}` is in `H_n`. For `n = 1` this says that `F` is closed under products; it is closed under inverses. The action is free, as it is a multiplication in a group. `H_n` is not empty, as it contains `T(1,n)`.

For `h` in `H_n` we have `h(x) = x-(n-1)` for large `x`. So `n` is determined by `h`, and we can define the *breakpoints* `B(h) = h{1, …, n-1}` and the *midpoints* `M(h) = {h(i-1/2) : 1 <= i <= n}`. We call `h[i-1,i]` the *pieces* of `h`. So `h` is a marked partition of `[0,1]` into `n = |B(h)|+1` pieces. `B(h)` and `M(h)` are disjoint, and between two midpoints there is a breakpoint.

*Splitting.* For a midpoint `m = h(i-1/2)` let `s_m h = hμ_i`. It is in `H_{n+1}`: if `h = te^{-1}`, take `ea = μ_ia'`; then `hμ_ia' = ta`.

**(F3)** *`B(s_mh) = B(h) ∪ {m}`. The midpoints of `h` other than `m` are midpoints of `s_mh`, and all other midpoints of `s_mh` belong to the two pieces that meet in `m`; the other pieces of `s_mh` are pieces of `h`. For two midpoints `m ≠ m'` of `h` we have `s_m s_{m'} h = s_{m'} s_m h`. For `b` in `F` we have `b(s_mh) = s_{bm}(bh)`.* The statements on `s_mh` follow from the values of `μ_i`. For the one on `m` and `m'` let `m = h(i-1/2)`, `m' = h(j-1/2)`, `i < j`. Then `s_{m'}s_mh = hμ_iμ_{j+1}` and `s_ms_{m'}h = hμ_jμ_i`; use (F0).

For a set `K ⊆ M(h)` let `s_Kh` be the result of all splittings at points of `K`, in any order.

**(F4) Merging.** *For `h'` in `H_{n+1}` and `k` in `B(h')` there is exactly one `h` with `k` in `M(h)` and `s_kh = h'`.* Let `k = h'(i)`. If `s_kh = h'` and `k = h(i'-1/2)`, then `h' = hμ_{i'}`, so `h'(i') = k` and `i' = i`. So `h = h'μ_i^{-1}`, and this has the required properties: if `h' = te^{-1}`, then `h = t(μ_ie)^{-1}`.

**(F5)** *Let `h'` be given. The pairs `(h,K)` with `K ⊆ M(h)` and `s_Kh = h'` correspond by `(h,K) ↦ K` exactly to the subsets `K` of `B(h')` that contain no two neighbours in `B(h')`.* ("Neighbours" are two elements with no element of `B(h')` between them.) Given a pair, `K ⊆ B(h')` by (F3), and between two elements of `K` there is an element of `B(h) ⊆ B(h')`. By (F4), applied to the elements of `K` one after the other, `K` and `h'` determine `h`. Now let `K ⊆ B(h')` have no two neighbours, let `k` be in `K`, and let `h''` be the result of merging `h'` at `k`. Then `B(h'') = B(h')-k`. The set `K-k` has no two neighbours in `B(h'')`, because the neighbours of `k` in `B(h')` are not in `K`. By induction there is `h` with `K-k ⊆ M(h)` and `s_{K-k}h = h''`. The piece of `h''` with midpoint `k` has no element of `K-k` as an end point, so it is also a piece of `h`, by (F3). So `k` is in `M(h)`, and `s_Kh = s_kh'' = h'`.

*Order.* Let `h <= h_0` if `h_0 = he` with `e` in some `T(n,N)`; that is, if `h_0` arises from `h` by splittings. This is a partial order. If `h <= h_0`, then `B(h) ⊆ B(h_0)`, with equality only for `h = h_0`.

**(F6)** *Let `h <= h_0`. If `m` is in `M(h) ∩ B(h_0)`, then `s_mh <= h_0`. If `M(h) ∩ B(h_0)` is empty, then `h = h_0`.* Let `h_0` arise from `h` by `r` splittings, the first one at `m_1`. If `r >= 1`, then `m_1` is in `M(h) ∩ B(h_0)`. This gives the second statement. The first one is by induction on `r`; for `r = 0` there is no such `m`. If `m = m_1`, it is clear. If not, then `m` is a midpoint of `s_{m_1}h <= h_0`, so by induction `h_0 >= s_ms_{m_1}h = s_{m_1}s_mh >= s_mh`.

**(F7)** *Any two elements `h`, `h'` of the union of the `H_n` have a common upper bound.* If `h = te^{-1}`, then `h <= t`, and `h' <= t'` in the same way. By (F1) `t` and `t'` have a common upper bound.

Let `Ω` be the union of all `B(h)`. (It is the set of dyadic numbers in `(0,1)`, see (F12); this is not used in the proof.) `F` maps `Ω` to itself. By (F7) every finite subset of `Ω` is contained in some `B(h)`, and then in `B(h')` for all `h' >= h`.

**(F8)** *For `c` in `Ω` and a finite set `E ⊂ Ω` there is `λ < c` in `Ω` that is larger than all elements of `E` below `c`.* Take `h` with `E ∪ {c} ⊆ B(h)` and let `λ` be the midpoint of the piece on the left of `c`. It is in `B(s_λh)`.

**(F9)** *For finite sets `S`, `S'` in `Ω` with `|S| = |S'|` there is `b` in `F` with `bS = S'`.* Take `h`, `h'` with `S ⊆ B(h)`, `S' ⊆ B(h')`. The set `S` divides `[0,1]` into `|S|+1` gaps. Split pieces of `h` and `h'` until every gap of `S` has as many pieces of `h` as the corresponding gap of `S'` has of `h'`. Then `h`, `h'` are in the same `H_n`, and `h^{-1}S = h'^{-1}S'`. Take `b = h'h^{-1}`. (As `b` preserves the order, it maps the `i`-th element of `S` to the `i`-th element of `S'`.)

**(F10)** *An element `b` of `F` that fixes `Ω` pointwise is 1.* Let `be = t` with `e`, `t` in `T(1,N)`. Since `e` is in `H_N`, `e(i)` is in `Ω` for `1 <= i <= N-1`, so `t(i) = e(i)`. This is true for `i = 0` and `i = N` too. Both maps are affine between these points, and they agree outside `[0,N]`.

**(F11)** *Let `ρ(x) = 1-x`. Then `ρFρ = F` and `ρΩ = Ω`.* With `ρ_n(x) = n-x` we have `ρ_n μ_i ρ_{n+1} = μ_{n+1-i}`. So `ρ_m T(m,n) ρ_n = T(m,n)` and `ρ_1 H_n ρ_n = H_n`.

**(F12)** *`Ω` is the set of dyadic numbers in `(0,1)`, and `F` is Thompson's group: the group of piecewise affine order automorphisms of `[0,1]` whose slopes are powers of 2 and whose finitely many breaks are dyadic, extended by the identity.* This is needed only to see that the group below is the one described on the claim page. Every `μ_i` maps dyadic numbers to dyadic numbers. If `e` is in `T(n,N)`, every integer in `[0,n]` is the image under `e` of an integer. So for `h = te^{-1}` in `H_n` all `h(i)` with `0 < i < n` are dyadic. Conversely the map `x ↦ x/2^s` on `[0,2^s]` is given by an element of `T(1,2^s)`, so every dyadic number in `(0,1)` occurs. The elements `te^{-1}` of `F` are piecewise affine with dyadic breaks, and their slopes are powers of 2. Conversely let `f` be such an automorphism of `[0,1]`. If `s` is large (on each piece `f(x) = 2^a x + b` with `b` dyadic), `f` is affine on every `[k/2^s,(k+1)/2^s]`, and it maps this interval onto one of the form `[l/2^i,(l+1)/2^i]`. A division of `[0,1]` into `N` intervals of this form is given by an element of `T(1,N)`: it is `[0,1]` alone, or `1/2` is one of its end points, and then one uses induction for the two halves. So `f = t't^{-1}` with `t`, `t'` in `T(1,2^s)`.

## 2. The linear groups

Let `V` be the free `R`-module with basis `e_x`, `x` in `Ω`, with the pairing `⟨f,v⟩ = Σ f_x v_x`. We consider automorphisms `g` of `V` for which there is an automorphism `g*` with `⟨g*f, gv⟩ = ⟨f,v⟩` for all `f`, `v`. (So `g*` is the inverse transpose.) Then `(gh)* = g*h*` and `g** = g`. `F` acts on `V` by `be_x = e_{bx}`, and `b* = b`. The condition `g*e_x = e_x` means that `g` does not change the coordinate at `x`.

For a finite set `T ⊂ Ω` let `N_T` be the group of all `g` with `ge_x = e_x` for `x` not in `T` and

`ge_t` in `Pe_t + span(e_s : s in T, s < t)` for `t` in `T`.

These are the upper triangular matrices with index set `T`, entries in `R` and diagonal entries in `P`. For `g` in `N_T` we have `g*e_x = e_x` for `x` not in `T`, and `g*e_t` is in `Pe_t + span(e_s : s in T, s > t)`. If `T ⊆ T'`, then `N_T ⊆ N_{T'}`. For a subset `Ω'` of `Ω` let `N_{Ω'}` be the union of the `N_T` with `T ⊂ Ω'` finite, and let `N = N_Ω`. For `b` in `F` we have `bN_Tb^{-1} = N_{bT}`. So `𝔾 = NF` is a group.

Let `g = Ab` with `A` in `N`, `b` in `F`. Then `bx` is the largest index in the support of `ge_x`, and the smallest one in the support of `g*e_x`; the coefficients there are in `P`. By (F10) `b` and `A` are determined by `g`.

For finite sets `P_0, Q_0 ⊂ Ω` let

`Γ(P_0,Q_0) = {g in 𝔾 : ge_q = e_q for q in Q_0, and g*e_x = e_x for x in P_0}`.

**(L1)** *If `g = Ab` is in `Γ(P_0,Q_0)`, then `b` fixes every point of `P_0 ∪ Q_0`. For a finite set `S`, `Γ(S,S) = N_{Ω-S} F_S`, where `F_S` is the pointwise stabilizer of `S` in `F`.* The first statement follows from the remark on supports. If `g = Ab` is in `Γ(S,S)`, then `b` is in `F_S ⊆ Γ(S,S)`, so `A` is in `Γ(S,S)` too. So the columns and the rows of `A` with index in `S` are those of the identity, and `A` is in `N_{Ω-S}`.

**(L2)** *`N_T` is `FP_n` for all `n`.* Induction on `|T|`; the trivial group is `FP_n` for all `n`. Let `t = min T` and `T' = T-t`. `N_T` acts on `V/Re_t`. This gives a homomorphism onto `N_{T'}`. Its kernel `K` consists of the matrices that differ from 1 in the row `t` only: `ge_t = p^ie_t`, and `ge_s = e_s + r_se_t` for `s` in `T'`. By (A7) it is enough to consider `K`. Let `A ⊂ K` be the subgroup with `i = 0` and all `r_s` in `Z`, let `τ` be the diagonal matrix with `p` at `t`, and let `χ(g) = i`. Then `τAτ^{-1} = {a^p : a in A} ⊆ A`. Every element of `K` is a product `uτ^k` with `u` in the subgroup `i = 0`, and `τ^iuτ^{-i}` is in `A` for large `i`. So `uτ^k = τ^{-i}(τ^iuτ^{-i})τ^{i+k}`, and (A8) applies. `A` is isomorphic to `Z^{T'}`, and this group is `FP_n` for all `n` by (A8), with the trivial group as `A`, and (A7).

**The group of the theorem** is `G = Γ({c},{a})` with `a < c` in `Ω`.

**The centre.** For `r` in `R` let `z(r)v = v + r⟨e_c,v⟩e_a`. This is an element of `G`. For `g` in `G`

`g z(r) g^{-1} v = v + r⟨e_c, g^{-1}v⟩ ge_a = v + r⟨g*e_c, v⟩ ge_a = z(r)v`.

So all `z(r)` are central. Conversely let `g = Ab` be central in `G`. For `x` in `Ω-{a,c}` the diagonal matrix `t_x` with `p` at `x` is in `G`. From `t_xge_x = gt_xe_x = p·ge_x` we get that `ge_x` is in `Re_x`. So `bx = x`. By (L1) `b` fixes `a` and `c` too, and `b = 1` by (F10). So `ge_x = d_xe_x` for `x` in `Ω-{a,c}`, with `d_x` in `P`, and `d_x = 1` for almost all `x`. For `x < y` in `Ω-{a,c}` the map `v ↦ v + ⟨e_y,v⟩e_x` is in `G`; that it commutes with `g` gives `d_x = d_y`. So all `d_x` are 1. We have `ge_a = e_a`. As `g` preserves the coordinate at `c`, `ge_c = e_c + Σ_{x<c} y_xe_x`. For `x ≠ a, c` the matrix `t_x` fixes `e_c`, so it fixes `ge_c`, and `y_x = 0`. So `g = z(y_a)`.

Hence the centre of `G` is isomorphic to `(R,+) = Z[1/p]`. It is not finitely generated: finitely many elements of `R` lie in some `p^{-k}Z`. ∎

It remains to show that `G` is `FP_n` for all `n`.

## 3. General position: from Γ(P_0,Q_0) to Γ(S,S)

**Proposition 1.** *If all groups `Γ(S,S)`, `S ⊂ Ω` finite, are `FP_n` for all `n`, then so are all groups `Γ(P_0,Q_0)`.*

*Proof.* Induction on `n`; for `n = 0` there is nothing to show. For a given `n >= 1` we use induction on the number of elements of the symmetric difference of `P_0` and `Q_0`. If this is 0, the statement is the assumption.

We may assume that there is a `c` in `P_0 - Q_0`. Indeed let `θ(g) = ρg*ρ`, where `ρe_x = e_{ρ(x)}`. By (F11) this is an automorphism of `𝔾`: it maps `N_T` to `N_{ρT}` and `F` to `F`. And `θ(g)* = ρgρ`. So `θ` maps `Γ(P_0,Q_0)` onto `Γ(ρQ_0,ρP_0)`, and this exchanges the two cases.

Write `Γ = Γ(P_0,Q_0)`. The orbit of `e_c` is

`O = Γe_c = {e_c + y : y in span(e_x : x in Ω-P_0, x < c)}`.

"⊆": let `g = Ab` be in `Γ`. Then `bc = c`, so `ge_c = Ae_c` has only indices `<= c`. As `g` preserves the coordinates in `P_0`, the coefficient at `c` is 1, and those at the other points of `P_0` are 0. "⊇": the map `v ↦ v + ⟨e_c,v⟩y` is in `Γ`, since `c` is not in `Q_0` and `y` has no coefficients in `P_0`.

Let `m` be the largest element of `P_0 ∪ Q_0` below `c`, or `-∞` if there is none. A *simplex* of dimension `q` is a list `(y_0, …, y_q)` of elements of `O` with the following property. There are `λ_0 > λ_1 > … > λ_{q-1}` in `Ω` with `m < λ_i < c`, such that for all `i < j` the vector `y_i - y_j` has `λ_i` as the largest index in its support, with a coefficient in `P`.

If one leaves out an entry of a simplex, one gets a simplex. `Γ` maps simplices to simplices: for `g = Ab` the largest index of `g(y_i-y_j)` is `bλ_i`, with a coefficient in `P`, and `b` preserves the order and fixes `m` and `c`. Let `X_q` be the set of simplices of dimension `q`, and let `∂: Z[X_q]→Z[X_{q-1}]` be the alternating sum over the entries that are left out.

*(P1) The complex `… → Z[X_1] → Z[X_0] → Z → 0` is exact.* Given finitely many simplices, let `λ` be an element of `Ω` with `m < λ < c` that is larger than all indices `≠ c` in the supports of their entries; it exists by (F8). Let `y = e_c + e_λ`. For every one of these simplices `σ` the list `(y,σ)` is a simplex: `y - y_j` has the largest index `λ` with coefficient 1, and `λ > λ_0`, since `λ_0` is an index of `y_0` or `y_1`. For a cycle `z` that is a combination of these simplices `∂(y,z) = z`. (In dimension 0, "cycle" means that the sum of the coefficients is 0.) `Z[X_0]→Z` is onto, as `e_c` is in `X_0`.

*(P2) `Γ` has one orbit on `X_q`, and the stabilizer of a simplex is conjugate to `Γ(P_0, Q_0 ∪ {c, λ_0, …, λ_{q-1}})` for some `λ_0 > … > λ_{q-1}` in `Ω` between `m` and `c`.* Let `(y_0, …, y_q)` be a simplex. After a translation by an element of `Γ` we have `y_q = e_c`. For `i < q` let `z_i = y_i - e_c`. It is in `Pe_{λ_i} + span(e_x : x < λ_i)`, and it has no coefficients in `P_0`. Let `A` be the element of `N` with `Ae_{λ_i} = z_i` for `i < q` and `Ae_x = e_x` for all other `x`. No `λ_i` is in `P_0 ∪ Q_0 ∪ {c}`. So `A` is in `Γ`, it fixes `e_c`, and it maps the simplex

`(e_c + e_{λ_0}, …, e_c + e_{λ_{q-1}}, e_c)`

to the given one. Its stabilizer consists of the elements of `Γ` that fix `e_c` and all `e_{λ_i}`. That is the group named above. If `λ'_0 > … > λ'_{q-1}` is another choice, use (F9) for the sets `P_0 ∪ Q_0 ∪ {λ_i}` and `P_0 ∪ Q_0 ∪ {λ'_i}`. All `λ_i` and `λ'_i` lie between `m` and `c`, where there is no element of `P_0 ∪ Q_0`. As `b` preserves the order, it fixes `P_0 ∪ Q_0` pointwise and maps `λ_i` to `λ'_i`. So `b` is in `Γ` and maps one standard simplex to the other.

*End of the proof.* For `q = 0` the stabilizer is `Γ(P_0, Q_0 ∪ {c})`. Its symmetric difference is smaller by one, so it is `FP_n` by the second induction. For `1 <= q <= n` the stabilizer is `FP_{n-q}` by the induction on `n`. By (A6) `Γ` is `FP_n`. ∎

## 4. The connectivity lemma

Let `T ⊂ Ω` be finite, with a symmetric relation "far" between different elements, such that every `k` in `T` has at most one element above it and at most one element below it that is not far from it. This property passes to subsets of `T`.

A *vertex* of type `k` in `T` is a triple `v = (k,u,f)` with, for some `d` in `P`,

`u` in `de_k + span(e_x : x in T, x < k)`, `f` in `d^{-1}e_k + span(e_x : x in T, x > k)`.

So `⟨f,u⟩ = 1`. The group `N_T` acts on the vertices by `g(k,u,f) = (k,gu,g*f)`. The *standard vertex* of type `k` is `s_k = (k,e_k,e_k)`.

Two vertices `v = (k,u,f)` and `v' = (k',u',f')` are *joined*, `v ~ v'`, if `k` and `k'` are far and `⟨f,u'⟩ = 0 = ⟨f',u⟩`. If `k < k'`, then `⟨f',u⟩ = 0` holds in any case, because `f'` has only indices `>= k'` and `u` only indices `<= k`. `N_T` preserves this relation. A *clique* is a finite set of vertices any two of which are joined. For `Δ ⊆ T` let `Y(T,Δ)` be the graph of the vertices in `T` with type in `Δ`.

**(C1)** *`N_T` acts transitively on the vertices of type `k`.* Let `(k,u,f)` be given, first with `d = 1`. Let `E_1` be the matrix with `E_1e_k = u` and `E_2` the one with `E_2e_j = e_j - f_je_k` for `j > k` in `T`; the other basis vectors are fixed. Let `g = E_1E_2`. Then `ge_k = u`, `ge_i = e_i` for `i < k`, and `ge_j = e_j - f_ju` for `j > k`. So `⟨f,ge_x⟩ = ⟨e_k,e_x⟩` for all `x`, that is, `g*e_k = f`. So `gs_k = (k,u,f)`. For general `d` take `g` for `(k,d^{-1}u,df)`, and let `D` be the diagonal matrix with `d` at `k`. Then `gDs_k = (k,u,f)`.

**(C2)** *The vertices of `Y(T,Δ)` that are joined to `s_k` are exactly the vertices of `Y(T-k,Δ')` with `Δ' = {l in Δ : l far from k}`. We have `|Δ'| >= |Δ|-3`.* A vertex `(l,u,f)` with `l` far from `k` is joined to `s_k` if and only if `u` and `f` have no coefficient at `k`.

**(C3)** *For every clique there is `g` in `N_T` with `v = gs_k` for every vertex `v` of the clique, `k` its type. The common stabilizer in `N_T` of the `s_k`, `k` in `K`, is `N_{T-K}`.* By (C1) we may assume that one of the vertices is `s_k`. By (C2) the others are in `T-k`. By induction some `g` in `N_{T-k}` does what is needed for them, and `g` fixes `s_k`. The second statement is clear, since `gs_k = s_k` means `ge_k = e_k` and `g*e_k = e_k`.

*Chains.* Let `𝒞_q(Y)` be the span of all products `v_1 ∧ … ∧ v_q`, where `v_1, …, v_q` are the elements of a clique of `Y`, in the exterior algebra of the free abelian group on all vertices. So `𝒞_0 = Z`. Let `∂` be the contraction with the linear form that is 1 on every vertex. So `∂(v∧a) = a - v∧∂a`.

**(C4) Lemma.** *Let `|Δ| >= 4q+1`. Then for all `r` with `0 <= r <= q` every `z` in `𝒞_r(Y(T,Δ))` with `∂z = 0` is of the form `∂c` with `c` in `𝒞_{r+1}(Y(T,Δ))`.*

*Proof.* Induction on `q`, for all `T` and `Δ` at the same time. For `r = 0` it is enough that there is a vertex. So let `1 <= r <= q`. Let `j = min Δ` and `w = s_j`. There is at most one element `j⁺` of `Δ-j` that is not far from `j`.

*Preparation.* Let `v` be a vertex that occurs in `z`. Write `z = v∧a + b`, where `v` does not occur in `a` and `b`. Then `a` is in `𝒞_{r-1}`, and all its vertices are joined to `v`. The part of `∂z = a - v∧∂a + ∂b` that contains `v` is `-v∧∂a`. So `∂a = 0`.

*(a) Remove the types `j` and `j⁺`.* Let `v` have type `j` or `j⁺`. By (C1) and (C2) the vertices joined to `v` form a graph that an element of `N_T` maps to some `Y(T-k,Δ')`, with `|Δ'| >= 4q-2 >= 4(q-1)+1`. By induction `a = ∂c`, where all vertices of `c` are joined to `v`. Then `z + ∂(v∧c) = b + c`. No vertex of `c` has type `j` or `j⁺`, because `j` and `j⁺` are not far from each other, and no type is far from itself. So after finitely many steps no vertex of `z` has type `j` or `j⁺`.

*(b) Move the vertices into the star of `w`.* Let `v = (k,u,f)` occur in `z` and let `v` not be joined to `w`. Since `k` is far from `j` and `k > j`, this means that the coefficient `u_j` of `u` is not 0. Let `v' = (k, u-u_je_j, f)`. This is a vertex, and `v' ~ w`. Let `v_2 = (l,u_2,f_2)` be a vertex with `l` in `Δ-j` and `v_2 ~ v`. Then `v_2 ~ v'`, since `f_2` has no coefficient at `j < l`. The vertices with type in `Δ-j` that are joined to `v` form a graph that an element of `N_T` maps to some `Y(T-k,Δ'')`, with `|Δ''| >= (4q+1)-1-3 = 4(q-1)+1`. All vertices of `a` are in it. By induction `a = ∂c` with `c` in this graph, and

`z + ∂((v-v')∧c) = v∧a + b + (c - v∧a) - (c - v'∧a) = v'∧a + b`.

So `v` is replaced by `v'`. The chain `c` cancels (it may contain vertices of type `j⁺`, but they do not stay). The number of vertices that are not joined to `w` has gone down by one, and no vertex of type `j` or `j⁺` has come in.

*(c)* After finitely many steps all vertices of `z` are joined to `w`. Then `w∧z` is in `𝒞_{r+1}(Y(T,Δ))`, and `∂(w∧z) = z - w∧∂z = z`. ∎

## 5. Γ(S,S) is FP_n for all n

Let `S ⊂ Ω` be finite and `Γ = Γ(S,S) = N_{Ω-S}F_S`. Let `H^S` be the set of all `h` in the union of the `H_n` with `S ⊆ B(h)`. For such `h` let `T(h) = B(h)-S` and `|h| = |B(h)|`.

A *cube* is a triple `(h, K, uN_{T(h)})` with `h` in `H^S`, `K ⊆ M(h)` and `u` in `N_{Ω-S}`. Its dimension is `|K|`. *Points* are cubes with `K = ∅`; we write `(h, uN_{T(h)})`. The *bottom* of the cube is the point `(h, uN_{T(h)})`, and its *top* is the point `(s_Kh, uN_{T(h)∪K})`. Note that `K` does not meet `S`, since `S ⊆ B(h)`; so `T(s_Kh) = T(h) ∪ K`.

`Γ` acts on the cubes: for `a` in `N_{Ω-S}` and `b` in `F_S`

`(ab)(h, K, uN_{T(h)}) = (bh, bK, a·bub^{-1}·N_{T(bh)})`.

Let `C_q` be the free abelian group on the cubes of dimension `q`, and let

`∂(h, K, uN_{T(h)}) = Σ_{m in K} ± [ (s_mh, K-m, uN_{T(h)∪{m}}) - (h, K-m, uN_{T(h)}) ]`,

where the sign is `(-1)^e`, `e` the number of elements of `K` below `m`. By (F3) `∂∂ = 0`. As `F` preserves the order, `∂` is `Γ`-linear. Let `C_0→Z` be the sum of the coefficients. We call the first terms in the bracket *back faces* and the second ones *front faces*. A back face has the same top as the cube, and its bottom is higher by one splitting. A front face has the same bottom, and its top is lower by one splitting.

**(K1)** *The stabilizers of cubes are `FP_n` for all `n`. For every `r` there are finitely many orbits of cubes with `|top| <= r`.* Let `ab` fix `(h,K,uN_{T(h)})`. Then `bh = h`, so `b = 1`, and `a` is in `uN_{T(h)}u^{-1}`. This group is `FP_n` for all `n` by (L2). For the second statement, `u` can be moved to 1. Let `h`, `h'` be in `H^S` and in the same `H_n`, with `h^{-1}S = h'^{-1}S`. Then `b = h'h^{-1}` is in `F` by (F2), and `bS = S`. As `b` preserves the order, it is in `F_S`. So up to finitely many choices everything is determined by `n <= r+1`, a subset of `{1, …, n-1}` and a subset of the `n` midpoints.

**(K2)** *The complex `… → C_1 → C_0 → Z → 0` is exact.*

For points let `(h,uN_{T(h)}) <= (h_0,u_0N_{T(h_0)})` if `h <= h_0` and `uN_{T(h_0)} = u_0N_{T(h_0)}`. This is a partial order. Finitely many points have a common upper bound of the form `x_0 = (h_0, N_{T(h_0)})`: by (F7) there is an `h_0` above all their `h`, and we can take `h_0` so large that all their `u` are in `N_{T(h_0)}`.

Let `z` in `C_q` be a cycle (for `q = 0`: with sum of coefficients 0). Choose `x_0` above the tops of all cubes of `z`. We only use cubes with top `<= x_0`. If such a cube has the bottom `y = (h,uN_{T(h)})`, it is `(h,K,uN_{T(h)})` with `K ⊆ L`, where `L = M(h) ∩ B(h_0)`; conversely, all these cubes have a top `<= x_0`, by (F6). So the chains of such cubes with bottom `y` are the elements `y⊗a` with `a` in the exterior algebra of the free abelian group on `L`; here `K` stands for the product of its elements in increasing order. The front faces in `∂(y⊗a)` give together `-y⊗∂a`, where `∂a` is the contraction with the form that is 1 on `L`.

Suppose that `z` has a bottom different from `x_0`. All bottoms are `<= x_0`. A bottom with `h = h_0` is equal to `x_0`, and every other one has fewer breakpoints than `h_0`. Let `y = (h,uN_{T(h)})` be a bottom of `z` with the smallest `|h|`. Then `h ≠ h_0`, and `L` is not empty by (F6). Let `y⊗a` be the part of `z` with bottom `y`. If `q >= 1`, the part of `∂z` with bottom `y` is `-y⊗∂a`: the front faces of other cubes have other bottoms, and the bottoms of back faces have more than `|h|` breakpoints. So `∂a = 0`. Take `m` in `L`. Then `a = ∂(m∧a)`, also for `q = 0`. So in

`z + ∂(y⊗(m∧a))`

no cube has the bottom `y`. The new cubes are back faces, their bottoms have `|h|+1` breakpoints, and their tops are `<= x_0`. We repeat this. For each value of `|h|`, from the smallest one upwards, the bottoms with this value disappear one by one, and `|h| <= |h_0|`. In the end we have a cycle that differs from `z` by a boundary and has no other bottom than `x_0`. As the tops are `<= x_0`, it has only cubes with `K = ∅`. So it is 0 if `q >= 1`. If `q = 0`, it is a multiple of `x_0` with sum of coefficients 0, so it is 0 too. That `C_0→Z` is onto follows from the existence of a point; see the beginning of the proof of (K3); that part does not use (K2).

**(K3)** *Let `n >= 1` and `r >= 4n+1+|S|`. Let `C(r)` be the subcomplex of the cubes with `|top| <= r`. Then `C(r)_n → … → C(r)_0 → Z → 0` is exact at `C(r)_{n-1}, …, C(r)_0` and `Z`.*

*At `Z`:* there is a point `(h,N_∅)` with `B(h) = S`. Indeed take `h_1` in `H_{|S|+1}` and by (F9) `b` in `F` with `bB(h_1) = S`; let `h = bh_1`. Here `|h| = |S| <= r`.

*At `C(r)_q`, `0 <= q <= n-1`:* let `z` in `C(r)_q` be a cycle (for `q = 0`: with sum of coefficients 0). By (K2) `z = ∂c` with `c` in `C_{q+1}`. We change `c` by boundaries until it is in `C(r)`. Suppose it is not. Let `x = (h',u_0N_{T'})`, `T' = T(h')`, be a top of a cube of `c` with the largest `|h'|`; so `|h'| > r`. Let `c_x` be the part of `c` with top `x`.

*Cubes with top `x`.* Such a cube is `(h,K,uN_{T(h)})` with `s_Kh = h'` and `u` in `u_0N_{T'}`. By (F5) `h` is determined by `K`, and `K` can be every subset of `B(h')` that contains no two neighbours in `B(h')` and does not meet `S`; the last condition says that `S ⊆ B(h) = B(h')-K`. We have `T(h) = T'-K`. So the cubes with top `x` correspond to the pairs `(K, gN_{T'-K})` with `K ⊆ T'` without two neighbours in `B(h')` and `g = u_0^{-1}u` in `N_{T'}`. In `T'` let "far" mean: different and not neighbours in `B(h')`. This relation satisfies the condition of Section 4. By (C3) the pairs `(K,gN_{T'-K})` correspond to the cliques of `Y(T',T')`, by `(K,gN_{T'-K}) ↦ {gs_m : m in K}`. If we send a cube to the product of the `gs_m`, `m` in `K`, in increasing order of `m`, we get an isomorphism from the group of chains of cubes of dimension `i` with top `x` onto `𝒞_i(Y(T',T'))`. The back faces of a cube with top `x` have top `x`, and they go to the terms of `∂` of Section 4, with the same signs.

*Removing the top `x`.* The part of `∂c = z` with top `x` is 0, because `z` is in `C(r)`. It comes only from the back faces of the cubes in `c_x`: a front face with top `x` would belong to a cube of `c` with a higher top. So the image of `c_x` in `𝒞_{q+1}(Y(T',T'))` is a cycle. We have `q+1 <= n` and `|T'| = |h'|-|S| >= 4n+1`. By (C4) the image of `c_x` is a boundary. So there is a chain `e` of cubes of dimension `q+2` with top `x` such that `∂e` is `c_x` plus front faces, and these have tops with `|h'|-1` breakpoints. Then `∂(c-∂e) = z`, the top `x` does not occur in `c-∂e`, and all new tops have fewer breakpoints than `h'`. After finitely many steps all tops have at most `r` breakpoints.

**(K4)** *`Γ(S,S)` is `FP_n` for every `n`.* For `n >= 1` let `r = 4n+1+|S|`, and let `X_i` be the set of cubes of dimension `i` with `|top| <= r`. By (K1) and (K3) the criterion (A6) applies.

**End of the proof.** By (K4) and Proposition 1 all groups `Γ(P_0,Q_0)` are `FP_n` for all `n`, and so is `G = Γ({c},{a})`. By (A4) it is of type `FP_∞`. Its centre is isomorphic to `Z[1/p]` by Section 2. ∎
