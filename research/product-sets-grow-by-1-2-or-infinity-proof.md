---
rg: 2
id: product-sets-grow-by-1-2-or-infinity-proof
kind: route
title: Olson's theorem below, intervals and finite subgroups above, approximate groups for torsion groups; then a group whose finite subgroups have prescribed orders
target: product-sets-grow-by-1-2-or-infinity
requires: []
---

Notation as in the claim: `m(k) = m_G(k)` is the smallest size of `AB` for `A, B` in `G` with `|A| = |B| = k`.

## 1. What is used

**(O)** (Olson 1984; stated as Theorem 2.3 in arXiv 0802.3523.) Let `A, B` be finite non-empty subsets of a group `G`. There are a finite subgroup `H` of `G` and a non-empty subset `S` of `AB` with `|S| >= |A| + |B| - |H|` and `HS = S` or `SH = S`. So `|H|` divides `|S|`.

**(BGT)** (Breuillard, Green and Tao, arXiv 1110.5008v2, Corollary 1.7.) If `|AB| <= K |A|^(1/2) |B|^(1/2)`, there is a subgroup `G_0` with a finite normal subgroup `H` such that `A` is covered by `C(K)` right translates of `G_0`, and `G_0/H` is nilpotent and finitely generated.

**(EKP)** (Eliahou, Kervaire and Plagne 2003.) If `K` is a finite abelian group and `k <= |K|`, then `K` contains sets `A, B` of size `k` with `|A+B| <= 2k - 1`.

**(F)** *For each `k` there is a number `F(k)` such that each finite group of order more than `F(k)` has an abelian subgroup of order at least `k`.* Let `E` be a finite group in which all abelian subgroups have order less than `k`. Each prime divisor of `|E|` is less than `k`. Let `P` be a Sylow subgroup and `N` a maximal abelian normal subgroup of `P`. Then `N` is its own centralizer in `P`, so `P/N` embeds in the group of automorphisms of `N`, and `|P| <= k * k!`. So `|E| <= (k * k!)^k`.

## 2. The lower number

Let `G` be infinite, `n >= 2`, and let `m_n(k)` be the smallest size of `A_1 A_2 ... A_n` with `|A_i| = k` for all `i`.

**Case 1: the finite subgroups of `G` have unbounded orders.** For a finite subgroup `H` of order `k` take `A_i = H`. Then `m_n(k) = k`. This happens for infinitely many `k`. As always `m_n(k) >= k`, the lower limit of `m_n(k)/k` is 1.

**Case 2: all finite subgroups have order at most `M`, and `G` has an element `g` of infinite order.** For `A_i = {1, g, ..., g^(k-1)}` the product has `nk - (n-1)` elements. On the other hand (O) gives `|XB| >= |X| + |B| - M` for all finite non-empty `X, B`. By induction

    nk - (n-1)M  <=  m_n(k)  <=  nk - (n-1).

So `m_n(k)/k` tends to `n`.

**Case 3: all finite subgroups have order at most `M`, and all elements have finite order.** Let `|A| = |B| = k` and `|AB| <= Kk`. Take `G_0` and `H` from (BGT). `G_0/H` is a finitely generated nilpotent group in which all elements have finite order, so it is finite. So `G_0` is finite, `|G_0| <= M`, and `k = |A| <= C(K) M`. So `m_2(k)/k` tends to infinity. As `|A_1 ... A_n| >= |A_1 A_2|`, the same holds for `m_n(k)/k`.

One of the three cases holds for each infinite group. The sets used in Cases 1 and 2 are equal to each other, and the lower bounds hold for all sets; so nothing changes if only `A_1 = ... = A_n` is allowed. This proves Theorem 1.

## 3. The upper number is at most 2 or infinite

In Case 2 the limit exists and is 2, in Case 3 it is infinite. In Case 1 let `k >= 1`. `G` has a finite subgroup of order more than `F(k)`, so by (F) a finite abelian subgroup of order at least `k`. By (EKP) `m(k) <= 2k - 1`. So `1 <= U(G) <= 2`.

## 4. If the orders of finite subgroups can be doubled

**Lemma.** Let `G` be a group and `O` the set of the orders of its finite subgroups. Suppose that `h in O` implies `2h in O`. Then for each `k >= 1`

    m(k) = the smallest element of O that is at least k.

*Proof.* `O` contains 1, so all powers of 2. Let `q` be the smallest element of `O` with `q >= k`. If `H` is a subgroup of order `q`, take `A` and `B` in `H`. So `m(k) <= q`. Now let `|A| = |B| = k`, take `S` and `H` from (O), and let `h = |H|`. If `h >= k`, then `h >= q`, and `|AB| >= |S| >= h >= q`. If `h < k`, let `b >= 0` be the largest number with `2^b h < k`. Then `2^(b+1) h` is in `O` and at least `k`, so it is at least `q`. We have

    |S| >= 2k - h > 2^(b+1) h - h = (2^(b+1) - 1) h,

and `|S|` is a multiple of `h`. So `|S| >= 2^(b+1) h >= q`. QED

Let `o_1 < o_2 < ...` be the elements of `O`. By the lemma the largest value of `m(k)/k` for `o_i < k <= o_(i+1)` is `o_(i+1)/(o_i + 1)`. As `o_i` tends to infinity,

    (1)   U(G) = limsup o_(i+1)/o_i.

## 5. Every number from 1 to 2 occurs

Let `1 <= u <= 2`. We look for a countable abelian torsion group `C` such that the set `O` of the orders of its finite subgroups can be doubled and has `limsup o_(i+1)/o_i = u`.

`u = 1`: `C = Q/Z`, where `O` is the set of all positive integers. `u = 2`: `C = Z(2^oo)`, the group of all roots of unity whose order is a power of 2, where `O` is the set of powers of 2.

Let `1 < u < 2` and `g = log u`, where `log` is the logarithm to the base 2; so `0 < g < 1`. We choose odd primes `p_1 < p_2 < ...`. Write `log p_i = a_i + t_i` with an integer `a_i` and `0 < t_i < 1`. We want

    0 < t_i <= g for all i,   and   t_1 + t_2 + ... = 1 - g.

Let `r_0 = 1 - g`. If `r_(i-1) > 0` is given, let `c` be the smaller one of `r_(i-1)` and `g`. By the prime number theorem there is for each large integer `a` a prime between `2^(a + c/3)` and `2^(a + c/2)`. Choose such a prime `p_i > p_(i-1)`; so `c/3 < t_i < c/2`. Let `r_i = r_(i-1) - t_i > 0`. The numbers `r_i` decrease. If their limit `r` were positive, each step would subtract at least one third of the smaller one of `r` and `g`, which is impossible. So `r = 0`, as wanted.

Let `C` be the direct sum of `Z(2^oo)` and all `Z/p_i`. Then `O` consists of the numbers `2^j * prod_(i in F) p_i`, `j >= 0`, `F` a finite set of indices, and it can be doubled. For `F` let `a(F)` and `t(F)` be the sums of the `a_i` and of the `t_i`, `i in F`; so `0 <= t(F) < 1 - g`. The logarithm of the number above is `j + a(F) + t(F)`. So for an integer `J >= 0` the elements of `O` from `2^J` to `2^(J+1)`, the latter excluded, are the numbers `2^(J + t(F))` with `a(F) <= J`.

- The largest of them is followed by `2^(J+1)`. The ratio is 2 to the power `1 - max t(F)`, the maximum over all `F` with `a(F) <= J`. For `J` to infinity this maximum tends to `1 - g`. So the ratio tends to `2^g = u`.
- Let `F` be non-empty with `a(F) <= J`, and `i in F`. The set `F` without `i` is also allowed. So the element of `O` just before `2^(J + t(F))` is at least `2^(J + t(F) - t_i)`, and the ratio is at most `2^(t_i) <= u`.

So `limsup o_(i+1)/o_i = u`, and by (1) `U(C) = u`.

**Groups with two generators.** By the theorem of G. Higman, B. H. Neumann and H. Neumann, `C` embeds in a group `G` with two generators that is an HNN extension of the free product `C * F`, `F` free of rank 2, along free subgroups. Each finite subgroup of an HNN extension is conjugate into the base, and each finite subgroup of `C * F` is conjugate into `C`. So `G` and `C` have the same set `O`, and `U(G) = u` by (1), since the lemma does not need that the group is abelian. `L(G) = 1`, as `O` is infinite. This proves Theorem 2.

## 6. No algorithm

Let `P` be the property of a group that its finite subgroups have bounded orders. The trivial group has `P`. `P` passes to subgroups. Houghton's group `H_3` is finitely presented and contains all permutations of an infinite set that move finitely many points; so it is not contained in any group with `P`. So `P` is a Markov property, and by the theorem of Adian and Rabin there is no algorithm that decides for finite presentations whether the group has `P`. Each finite subgroup of `E * Z` is conjugate into `E`. So `E * Z` has `P` if and only if `E` has. `E * Z` is infinite and has an element of infinite order. So `L(E * Z)` is 2 if `E` has `P`, and 1 otherwise. An algorithm that tells `L = 1` from `L = 2` for infinite groups with a finite presentation would decide `P`. QED
