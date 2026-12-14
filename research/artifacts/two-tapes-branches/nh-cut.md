# A cyclic obstruction to correlated unitary rounding

**Status: negative result on the method, not a nonhyperlinear group.** A generic small deletion in a canonical signed model makes every simple polygon test of length k ≥ 3 pay an additional 2(k−1) per deleted dimension in unnormalized squared Hilbert–Schmidt error. This holds for every realization, including optimized, correlated choices across all generators. No rate comparing the original errors and the deleted fraction is needed. The restriction is that rounding preserves the part of each compressed generator which already acts isometrically. This includes every unbiased rounding almost surely. The proof uses only finite matrix calculations.

## Local theorem

Fix k ≥ 3 and unitaries U₁,…,Uₖ on dimension d, W = U₁…Uₖ, sign s = ±1. Take an isometry H from dimension r < d, P = HH*, Q = I−P. Write F for unnormalized Hilbert–Schmidt norm and N for unnormalized trace norm. Along any sequence assume:

* F(H* B H) = o(√r) for each nonempty proper contiguous cyclic subword B of W;
* F((C−sI) H) = o(√r) for each cyclic rotation C of W.

Write Dᵢ = Q Uᵢ Q, viewed on Q. Choose **any** unitary Vᵢ on Q agreeing with Dᵢ on ker(I−Dᵢ*Dᵢ). Then uniformly in all choices,

    F(V₁…Vₖ − sI_Q)² = F(W−sI)² + 2(k−1)r + o(r).       (1)

Exact zero local errors give zero remainder. Repeated variables and inverses are allowed. For a unitary-valued random variable of mean D, on each unit vector x of the stated kernel the mean squared distance from Dx is 1−||Dx||² = 0. Take a finite basis. Thus even choosing the best realization from the support of a correlated unbiased law does not remove this cost.

### Proof

Suppress the index i. Set A = Q U H and B = H* U Q. Then I_Q−DD* = AA* and I_Q−D*D = B*B. Consequently R = V−D has norm at most 2, is supported on the right on ran B*, and on the left on ran A: the isometric subspace of D maps onto the isometric subspace of D*, and V agrees there with D. Both A*A and BB* differ from I_r by a positive deficit of trace F(H* U H)² = o(r). Replace the nonzero singular values of A and B by one, obtaining partial isometries a,b with N(A−a)+N(B−b) = o(r), since 1−t ≤ 1−t². Hence R = a K b with K = a* R b of norm at most 2. In particular

    V = Q U Q + Q U H K H* U Q + error of trace norm o(r).

The trace of the product changes by o(r) upon dropping these errors by telescoping, since k is fixed and the displayed main terms are bounded. Extend by zero on P and expand in cyclic trace. Between consecutive letters U there is either a Q (including between last and first) or a marked H K H* inserted between two copies of the same letter. Expand Q = I−HH*. Each term with at least one insertion is a trace on dimension r of products of bounded factors and compressed gaps H* (string of letters) H. A gap of length 1 through k−1 costs o(r) in trace by the first assumption and Cauchy–Schwarz. All gaps are nonempty.

With no marked insertions the term without any HH* gives Tr W; the k single HH* terms give −ksr + o(r) by the second assumption. Multiple HH* terms have a short gap. With h ≥ 1 marked insertions the gaps follow the original cyclic order (the duplicate letters are separated by their mark), and their lengths sum to k+h. For h ≥ 2 their average is at most 1+k/2 < k. For h = 1 and any extra HH* the average is at most (k+1)/2 < k. In the only remaining case the sole gap has length k+1, a letter followed by a cyclic rotation; its compression is o(√r) in F by both assumptions. Therefore

    Tr_Q(V₁…Vₖ) = Tr W − ksr + o(r).

Using dimension d−r instead of d in the squared error gives (1). This argument also proves the exact case. At k = 2 the strict average inequality fails and inverse completions can preserve the relation perfectly. As an exact check for k ≥ 3, use a cyclic shift of k equal sectors, delete one, and repair each occurrence by an arbitrary permutation between the loose ends. The product advances by k modulo k−1 on the surviving sector labels, hence has zero trace, as predicted.

## Which cuts does this exclude?

Suppose normalized traces of the proper cyclic subwords tend to zero, and F(W−sI)²/d tends to zero. For any r = o(d), including r = 1, a Haar r-frame satisfies the local conditions in probability. Indeed the expected squared second error divided by r is precisely the global normalized squared defect by invariance. For a unitary B the expected squared first error divided by r is at most

    (d + |Tr B|²)/(d(d+1)) + (r−1)/(d−1).

The first term is the mean diagonal square: a uniform complex unit vector has squared coordinates uniform on the probability simplex (normalize independent exponential variables), with second moments (1+δᵢⱼ)/(d(d+1)); diagonalize B. Conditional on one frame vector each other vector is uniform on its orthogonal complement, giving the off-diagonal bound. Markov and a finite union bound suffice. All estimates are uniform over rounding choices after seeing the cut. The local theorem itself does not require Haar randomness.

For a finite signed presentation with all polygon lengths ≥ 3 and no proper cyclic subword equal to 1 or the central mark J, these trace hypotheses hold in canonical negative-corner microstates if the group is hyperlinear. Indeed rounding the approximate central involution and restricting to its negative eigenspace as in descent-zero.md gives limiting traces δ(g,1)−δ(g,J) by multiplying with (1−J)/2 before normalizing. For weights summing to one and normalized mean squared defect E, (1) thus gives

    E_after − E_before = [E_before + 2 Σ_e p_e(k_e−1) + o(1)] r/(d−r)

in probability, uniformly over the specified completions. In particular even if the original total error dwarfs r this is an increase. This is different from the independent two-block expectation in descent-zero.md: only the retained block is evaluated, without stationarity, and arbitrary dependence is allowed.

## Boundary of the result

The elementary signed presentation with central involution J and [x,y]=J is a check: J survives by the two Pauli matrices, and every proper cyclic segment of the commutator is noncentral by projection onto the free abelian group on x,y (more precisely it maps nontrivially, excluding 1,J). Here noncentrality also follows by commuting with x or y. Direct sums of the Pauli pair have the required short traces, so a random deletion pays 6 per deleted dimension, yet deleting a whole two-dimensional summand costs zero. Thus the adaptation of the cut, not just of the loose ends, matters.

The precise gap is to find a presentation with surviving mark, positive minima in each finite dimension, and a way to cut **at low-energy dimension records** while not increasing normalized energy. Records need not have canonical traces. For tuples satisfying the local hypotheses a successful procedure must change the isometric bulk as well (even o(r) trace-norm changes to the completions cannot suffice by telescoping), or pick a cut where short returns or local relation failures are appreciable. Neither existence of such a useful cut nor a bulk repair follows. This does not close the finite-verifier positive-loss hypothesis of the earlier reductions at 04360733, and no spectral gap or property T input is used.
