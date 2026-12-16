---
rg: 2
id: bounded-classes-outside-integral-span-every-degree-proof
kind: route
title: Mineyev's theorem with cellular chains as coefficients makes every bounded function on top cells a bounded class
target: bounded-classes-outside-integral-span-every-degree
requires: []
---
## Published theorems that are used

- (M) I. Mineyev, *Straightening and bounded cohomology of hyperbolic groups*, GAFA 11 (2001), 807–839, Theorem 11: "Let G be a hyperbolic group and V be a bounded ℚG-module. Then the map Hⁿ_b(G, V) → Hⁿ(G, V) induced by inclusion is surjective for each n ≥ 2." A bounded ℚG-module is a normed vector space over ℚ on which G acts by operators of uniformly bounded norm. It need not be complete.
- (L) Y. Lodha, [arXiv 1403.6716](https://arxiv.org/abs/1403.6716), Section 3: there is a finite connected square complex Y_2 whose universal cover is CAT(−1), so its fundamental group is hyperbolic, and a map Y_2 → S¹ that lifts to a Morse function on the universal cover, with all ascending and descending links homeomorphic to S¹.
- (B) N. Brady, *Branched coverings of cubical complexes and subgroups of hyperbolic groups*, J. London Math. Soc. 60 (1999), Theorem 6.1: there is a finite connected 3-dimensional cube complex Y_3 with CAT(0) universal cover and hyperbolic fundamental group, and a map Y_3 → S¹ that lifts to a Morse function on the universal cover, with all ascending and descending links homeomorphic to S². (Section 4 of Lodha's paper has another such complex.)
- (BB) M. Bestvina and N. Brady, *Morse theory and finiteness properties of groups*, Invent. Math. 129 (1997), in the form of Theorem 4.7 of Brady's paper: let a group act freely and cocompactly by cellular maps on a contractible cube complex with a Morse function that is equivariant for a nonzero homomorphism to ℤ. If all ascending and descending links are (n−2)-connected, then the kernel of the homomorphism is of type F_{n−1}.

## Step 1: the group

Write n = 2a + 3b with integers a, b ≥ 0. Let Y = Y_1' × … × Y_k' be the product of a copies of Y_2 and b copies of Y_3, let X be its universal cover and G = π_1(Y) = G_1 × … × G_k. Every G_j is hyperbolic, X is contractible, and dim X = n.

Add the k maps to S¹. The sum lifts to a function X → ℝ that is the sum of the Morse functions of the factors. It is affine on each cube and not constant on any edge, and its values on the vertices are discrete, because there are finitely many orbits of vertices and so these values are in finitely many cosets of ℤ. So it is a Morse function. Its ascending link at a vertex is the join of the ascending links in the factors, so it is a sphere S^{n−1}. The same holds for descending links. The homomorphism G → ℤ is not zero: otherwise the function would come from a function on the finite complex Y, which has a maximum at some vertex, and the ascending link there would be empty. So the image of G in ℤ is infinite cyclic. Let N be the kernel. By (BB) N is of type F_{n−1}.

## Step 2: H_n(N; ℚ) has infinite dimension

Every cube of Y has exactly one lowest vertex. The cubes of positive dimension with lowest vertex v correspond to the simplices of the ascending link of v, and a cube of dimension i + 1 corresponds to a simplex of dimension i. So

χ(Y) = Σ_v (1 − χ(ascending link of v)) = (number of vertices) · (1 − χ(S^{n−1})).

This is not 0, since χ(S^{n−1}) is 0 or 2.

The space X/N is a classifying space of N of dimension n. So H_i(N; ℚ) = 0 for i > n, and H_i(N; ℚ) has finite dimension for i ≤ n − 1 because N is of type F_{n−1}. If H_n(N; ℚ) had finite dimension too, then the exact Wang sequence of 1 → N → G → ℤ → 1 would give χ(Y) = 0. So H_n(N; ℚ) has infinite dimension. Since X/N has no cells of dimension n + 1, H_n(N; ℚ) is the space of cellular n-cycles of X/N.

## Step 3: bounded functions on n-cells are bounded classes

Let X_j be the universal cover of the j-th factor and d_j ∈ {2, 3} its dimension. Let V_j = C_{d_j}(X_j; ℚ) be the space of cellular chains, with the ℓ¹-norm in the basis of cells. G_j permutes the cells up to sign, so V_j is a bounded ℚG_j-module. Since X_j has no cells of dimension d_j + 1, the identity C_{d_j}(X_j; ℚ) → V_j is an equivariant cocycle, and it gives a class in H^{d_j}(G_j; V_j). By (M) this class has a bounded cocycle u_j. More directly, Proposition 12 of Mineyev's paper gives an equivariant chain map from the bar resolution of G_j to C_*(X_j; ℚ) that is bounded in every degree ≥ 2, and we can take its component of degree d_j as u_j.

Let u = u_1 × … × u_k be the cross product, given by the Alexander–Whitney formula. It is a cocycle on G with values in V_1 ⊗ … ⊗ V_k = C_n(X; ℚ). It is bounded for the ℓ¹-norm, because the ℓ¹-norm of v_1 ⊗ … ⊗ v_k is the product of the norms. The cellular chain complex of X is the tensor product of those of the X_j, and the Alexander–Whitney map followed by the tensor product of the chain maps of the factors is a chain map from the bar resolution of G to C_*(X; ℚ). So u represents the class of the identity C_n(X; ℚ) → C_n(X; ℚ), up to a sign that depends on conventions. If the sign is −1, replace u by −u.

Let f be a bounded real cellular n-cochain on X/N. It is a cocycle, because X/N has dimension n. It gives an N-invariant linear map F : C_n(X; ℚ) → ℝ with |F(c)| ≤ sup|f| · ‖c‖_1. Restrict u to N and apply F. The result is a bounded real n-cocycle on N, and it represents the class [f] in Hⁿ(N; ℝ).

## Step 4: the choice of f

By Step 2 there are integral n-cycles z_1, z_2, … in X/N and n-cells e_1, e_2, … such that e_i occurs in z_i and in no z_j with j < i. For this, choose z_i one after the other: the cycles that live on the finitely many cells of z_1, …, z_{i−1} form a space of finite dimension, so there is an integral cycle z_i that is not among them.

Put f(e_i) = t_i with t_i in (0, 1), and f = 0 on all other cells. Then ⟨f, z_i⟩ = m_i t_i + (a combination of t_1, …, t_{i−1} with integer coefficients), where m_i ≠ 0 is an integer. Choose t_1, t_2, … one after the other so that the numbers ⟨f, z_1⟩, ⟨f, z_2⟩, … are linearly independent over ℚ. Each time only countably many values are forbidden.

## Step 5: the class is not in the span

Suppose [f] = λ_1 ι_1 + … + λ_r ι_r with real λ_j and integral classes ι_j. Then all numbers ⟨f, z_i⟩ are in the ℚ-linear span of λ_1, …, λ_r, which has dimension at most r. But infinitely many of them are linearly independent over ℚ. This is a contradiction. ∎

*Remark.* For n = 2 only (M), (L) and (BB) are used, for n = 3 only (M), (B) and (BB), and in both cases no product is needed.
