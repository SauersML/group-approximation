---
rg: 2
id: weights-count-differently-off-amenable-groups-proof
kind: route
title: Average over random walks of very different lengths, and cut out of a finite set the few places that are seen well at two lengths
target: weights-count-differently-off-amenable-groups
requires: []
artifacts: []
---
Part 1 is Theorem 3.1(1) in T. Banakh, arXiv 1211.0717v6, due to Solecki. For part 2 let G be a group that is not amenable. All finite sets below are non-empty.

**Notation.** For a finitely supported probability measure ν on G and a function φ in ℓ²(G) let (T_ν φ)(z) = Σ_s ν(s) φ(sz). Then

    ν(Fy) = Σ_s ν(s) 1_F(s y^(-1)) = (T_ν 1_F)(y^(-1))        for finite F and y in G.      (1)

The first equality holds for every subset of G in place of F.

By the theorem of Kesten and Day there is a symmetric finitely supported probability measure μ_0 on G for which the norm ρ of T_(μ_0) on ℓ²(G) is less than 1. (If G is not finitely generated, take μ_0 on a finitely generated subgroup H that is not amenable. The space ℓ²(G) is the sum of the spaces ℓ²(Hz), and T_(μ_0) acts on each of them as on ℓ²(H).) For the convolution powers ν = μ_0^(*n) the operator T_ν is the n-th power of T_(μ_0), so its norm is at most ρ^n.

## Step 1. One measure, and a small cut in every finite set

**Lemma.** For all ε, η > 0 there is a finitely supported probability measure μ on G such that every finite set F has a subset D with |D| <= η|F| and

    μ((F \ D) y) <= ε        for every y in G.

*Proof.* Let L >= 2/ε be a natural number and δ = ε/2. Choose n_1 < n_2 < ... < n_L one after the other, with ν_l = μ_0^(*n_l) and S_l the support of ν_l, such that

    ρ^(2 n_l) · (|S_1| + ... + |S_(l-1)|) <= η δ² 2^(-l)        for l = 2,...,L.

This is possible, since S_1,...,S_(l-1) are known when n_l is chosen. Let μ = (ν_1 + ... + ν_L)/L.

Let F be a finite set. Let Z_l be the set of all z with (T_(ν_l) 1_F)(z) >= δ. Then δ²|Z_l| <= ||T_(ν_l) 1_F||² <= ρ^(2 n_l) |F|. Let D be the set of all elements of F that lie in S_m z for some z in Z_l and some m < l. Then

    |D| <= Σ_(l=2..L) |Z_l| (|S_1| + ... + |S_(l-1)|) <= Σ_l η 2^(-l) |F| <= η |F|.

Now let y be in G, z = y^(-1) and P = F \ D. If z lies in no Z_l, then ν_l(Py) <= ν_l(Fy) < δ for all l by (1), and μ(Py) < δ. Otherwise let l be the largest index with z in Z_l. For m > l we have ν_m(Py) < δ as before. For m < l the set P contains no element of S_m z, so ν_m(Py) = 0 by (1). And ν_l(Py) <= 1. So μ(Py) <= δ + 1/L <= ε. ∎

## Step 2. Infinitely many measures at once

Let 0 < ε < 1. For i = 1, 2, ... let μ_i be the measure of the Lemma for the numbers 1/i² and ε 2^(-i), in place of ε and η, and let S'_i be its support. For a finite set F let P(F) be F without the sets D that belong to μ_1, μ_2, .... Then

    |P(F)| >= (1 - ε)|F|   and   μ_i(P(F) y) <= 1/i²   for all i and all y.                 (2)

Here we use that a subset of F \ D has at most the measure of F \ D.

## Step 3. Put the pieces far apart

*G countable.* G is infinite, since it is not amenable. Let F_1, F_2, ... be all finite subsets of G. Choose x_1, x_2, ... in G one after the other, so that for k < j and i <= j no translate of S'_i meets both F_j x_j and F_k x_k. If S'_i z meets both, then sz = f x_j and s'z = f' x_k with s, s' in S'_i, f in F_j and f' in F_k. So x_j = f^(-1) s s'^(-1) f' x_k, and x_j only has to avoid a finite set.

Let B be the union of all P(F_j) x_j. Fix i and y. By (1) the number μ_i(By) depends only on the part of B in S'_i y^(-1). If this translate meets a piece P(F_j)x_j with j >= i, it meets no other piece, and μ_i(By) <= 1/i². Otherwise it meets at most the pieces with j < i, and μ_i(By) <= (i-1)/i². So μ_i(By) <= 1/i for every y, and σ_R(B) = 0.

*G uncountable.* Well-order the finite subsets of G so that each of them has fewer than |G| predecessors. Choose x_F by transfinite recursion so that no translate of S' = S'_1 ∪ S'_2 ∪ ... meets both F x_F and F' x_(F') for an earlier F'. This excludes fewer than |G| elements, because S' is countable. Let B be the union of all P(F) x_F. Every translate of S'_i meets at most one piece, so μ_i(By) <= 1/i² for all y, and σ_R(B) = 0.

In both cases every finite set F satisfies |B ∩ F x_F| >= |P(F)| >= (1 - ε)|F|. So σ^R(B) >= 1 - ε. ∎

**Remark (the value 1).** If σ^R(B) = 1, then for every finite F some translate Fx lies in B, because |B ∩ Fx|/|F| takes only finitely many values. Applied to the support of μ this gives σ_R(B) = 1. The cuts in Step 2 cannot be made smaller and smaller for later sets F. Let i >= 2 and let F be the union of n disjoint translates S'_i t. If S'_i t were in P(F), then μ_i(P(F)t^(-1)) would be 1, against (2). So each of the n translates loses a point, and the cut takes at least the part 1/|S'_i| of F.
