# One clock sector, a macroscopic rank detector and a spectral height obstruction

Partial result, **not** nonhyperlinearity. No Kazhdan input, including in the existence premise as described in `torsionfree.md`. I use the scalar binary premise of `atg-1214/39.pdf`, Thm 1.1 (not an independent verification): a finitely generated H and a,b,c in F₂[H] with ab=1, ac=0, c≠0. Right translate c to have identity coefficient one. Compare `atg-1214/pre13.tex` Prop. separation and Lemma lift. Instead of a small excess trace and an integral determinant, we can force arbitrarily high fractional excess in a single marked sector, and test the characteristic polynomial of one **error**, with no spectral distribution hypothesis on the actors. Relevant negative checks: repo HEAD `research/determinant-conjecture-holds-for-hyperlinear-groups.md`, `notes/FALSE_DETERMINANT_INDEX_TO_PHASE_HS_EXTENSION.md`.

## A full clock, not just a positive trace projection

Let Γ be the finite-support Heisenberg 3-group on H semidirect by H translating indices. Its generators X_h,Z_h and central z have order 3, all X commute and all Z commute, X_h Z_t X_h^{-1}=z^{[h=t]}Z_t. The same z serves every site. This is finitely generated; z has order exactly three by the shift and phase action on finite-support ternary configurations. Write ω for a primitive complex cube root. Use the central-character quotient

    R = Z[ω][Γ]/(z−ω),     R₂ = R/2R.

Selecting one lift per Γ/⟨z⟩ gives an integral basis over Z[ω] by replacing z powers by scalars (equivalently the twisted group algebra). The residue field is F₄; H embeds on its basis elements. If Γ is hyperlinear there are unitary microstates for all fixed finite tests with z exactly ωI. Indeed take regular trace models, round z by spectral calculus, and compress to this spectral summand of asymptotic weight 1/3. Centrality makes off-diagonal blocks HS-null; polar completion costs o(1) in normalized HS since (1−s)²≤1−s² for contraction singular values. This only needs survival of this sector with positive weight.

In R₂ take F=supp(c) containing 1. Pick a pattern on F with value 0 at 1 and 1 elsewhere. Let p be the product of the Z_h spectral projections for eigenvalues ω raised to the indicated values, using the three-term Fourier formula over F₄. For s∈F minus 1, p and sps^{-1} select different values at s; hence pcp=p. Conjugation by X words t_j moves p through projections p_j=t_j p t_j^{-1} for every ternary pattern, orthogonal and summing to 1. Put e=1−ba. Then ec=c, ae=eb=0, e²=e. Define

    l_j=t_j p e,      r_j=c p t_j^{-1}.

We have l_j r_j=p_j, l_j e=l_j and e r_j=r_j. For nonnegative integers m,n, e a^m b^n e=δ_{mn}e. For any fixed L≥2 choose distinct nonnegative integers m(i,j) for all 1≤i≤L and patterns j. Then

    y_i=Σ_j l_j a^{m(i,j)},     x_i=Σ_j b^{m(i,j)} r_j,
    y_i x_k=δ_{ik}.

Thus the L-by-one column Y of y terms and one-by-L row X of x terms satisfy YX=I_L in R₂. No assumption that 1−ba is itself a full idempotent of F₂[H] is necessary.

## A fixed integral polynomial detector

Choose integral lifts of X,Y in R. Put D=(I_L−YX)/2 in M_L(R), integral by the basis above. Choose fixed word representatives for X,Y,D separately, using generators and formal inverses. Denote the corresponding free Laurent matrix polynomial by

    E = I_L − Y X − 2 D.                                   (1)

Crucially **do not** evaluate D by dividing I−YX by two on the models. The word representatives of D have integral coefficients. In the sector E vanishes exactly, so for the hypothetical microstates ||E||₂→0 with normalized trace on N=Ln dimensions, n the actor size. Only finitely many equality tests are needed: cancel each term against its chosen coset representative with the appropriate scalar. A fixed constant times the maximum HS defect of these tests bounds ||E||₂ by telescoping.

For any invertible tuple over a characteristic zero field containing ω, choose a nonarchimedean valuation extending the 2-adic one, |2|=1/2, and a common basis. Let t count the nonarchimedean singular values of D at least 2 (diagonalize by left and right integral invertibles, counting absolute values of diagonal entries; pivot on a largest entry each step). Then

    rank E ≥ (L−1)n − t.                                  (2)

Indeed on a subspace of dimension N−t, 2D strictly contracts the coordinate supremum norm. Intersect with ker X, of codimension at most n. On this intersection E preserves the supremum norm. In particular at least (L−1)n−t of its nonarchimedean singular values are ≥1. This holds in every common basis. In rank microstates with rank E=o(n), **D itself has eigenvalue 1/2 with geometric multiplicity ≥(L−1)n−o(n)** by intersecting ker E with ker X. This last conclusion needs no arithmetic assumption.

For k≥1 expand D^k in R first, choosing integral representatives D_k for that expansion. In rank models for all fixed tests, rank(D_k−D^k)=o_k(n); hence D_k has eigenvalue 2^{−k} on a subspace of dimension ≥(L−1)n−o_k(n). Its support is in a ball of radius Ck, C fixed by D, with integral coefficients. At every extending valuation and in every common basis, the column lattice generated by the images of the standard lattice under these ball actors has ≥(1−1/L)n−o_k(n) elementary divisors of absolute size ≥2^k: indeed its L-fold sum contains the image of the N-lattice by D_k. If the ball lattice has b such divisors, after an integral change of coordinates its projection off b axes lies in the open ball of radius 2^k. A larger-than-Lb expanding eigenspace would admit a unit vector with image zero in all Lb exceptional axes, impossible. Thus even though a large denominator might be hidden on a small subspace of an individual word, the joint ball lattice must escape linearly in radius on almost all axes (fix L first). No uniformity as k grows with n is claimed.

## A one-error, basis-independent archimedean test

Suppose the actors are over a number field K containing ω and at one place v above 2 stabilize a common lattice (both directions). Set

    det(I_N + u E) = Σ_{j=0}^N c_j u^j.

Reducing at v gives E=I−YX over the residue field, hence eigenvalue 1 with geometric multiplicity ≥N−n. The polynomial mod v has a factor (1+u)^{N−n} and constant term one. Some j≥N−n therefore has c_j a v-unit. In particular it is nonzero.

At a chosen complex embedding write δ=||E||₂. Schur triangularization bounds the sum of squared eigenvalue moduli by Nδ²; the elementary symmetric mean bound applied to the moduli gives

    |c_j| ≤ binom(N,j) δ^j ≤ 2^N δ^{N−n}       (δ≤1).

Indeed the average product over j distinct indices is at most the j-th power of the average, by pairwise averaging, and the latter average is at most δ. Write w_a for the usual product-formula weights [K_a:Q_a]/[K:Q] and let A be any set of archimedean places where the same δ bound holds, total weight α>0. The product formula implies

    (1/N) Σ_{a not in A} w_a log⁺ max_j |c_j|_a
      ≥ α ((1−1/L) log(1/δ) − log 2).                    (3)

Consequently, if all complex conjugate models have uniformly vanishing defect, even the **common denominator ideal of this single characteristic polynomial** must have unbounded logarithmic norm per dimension and field degree. In K=Q(ω) conjugation is automatic. If the coefficients there have a common positive integer denominator M, then M ≥ (2 δ^{1−1/L})^{−N}. Neither integral complex entries nor monomial models are assumed. The v-lattice hypothesis can also be replaced by integrality at v of the coefficients of det(I+u(I−YX)+wD): evaluate w=−2u and use the degree bound at w=0, since det(I+u(I−YX))=(1+u)^{N−n} det((1+u)I_n−uXY); division by a monic polynomial preserves integrality here.

For example, if all generators and inverses over Q(ω) have a common odd integer denominator B in some basis, with word lengths ≤s in E after expansion, then M=B^{sN} works and (3) forces B^s ≥ δ^{−(1−1/L)}/2. More generally at each finite place a, let h_a(T) be the sum of positive logs of nonarchimedean singular values of a square matrix T in a chosen lattice basis. Each principal minor of E is bounded by exp h_a(E) by diagonalization and Cauchy–Binet. Since finite-place absolute values are ultrametric, (3) forces Σ_a w_a h_a(E)/N→∞ when A is all archimedean places. This rules out bounded average pole volume, not merely bounded entrywise denominators.

## What is missing

Neither conclusion erases the mark in general HS models. A complex error with HS norm tiny may have full rank. Even rational clock-sector tuples can have unbounded denominator volume; the height estimate is a lower bound, not an upper bound. In fact arbitrary unitaries can be approximated to arbitrary precision by unitaries over Q(ω) integral at 2: avoid the eigenvalue −1 by a tiny perturbation, write a Cayley transform of a skew-Hermitian matrix, and approximate that matrix by skew-Hermitian matrices with entries in 2Z[ω] localized at odd integers (dense, with the corresponding purely imaginary diagonal). Then I±that matrix reduce to I and are invertible locally. Thus local integrality alone costs nothing in HS topology; controlling the other places is essential. The rank route instead would need simultaneous small-rank errors and sublinear joint lattice escape. I do not know how to obtain either missing control, or how to use the linear lattice escape to contradict unitarity at the complex place.
