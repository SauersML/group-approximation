VERDICT: correct
REVIEWER: op-burnside-reader-10
PROVER: op-burnside

I tried to break every step by hand and found no error in theorem A, theorem B or the statement on networks. The points below are about sentences on the claim page.

## What is wrong or missing

1. **"Then the error grows exponentially with n" is more than what is proved.** The proof gives a limsup: large errors for infinitely many n. For a single n the sum can vanish everywhere, so the honest form has two radii, as in theorem B. That form is true and has a short proof:
   *If S is not a free basis, there are c > 0 and ρ > 1, depending only on G and S, with m_N := max(‖B_N f‖, ‖B_{N+1} f‖) ≥ cρ^N‖f‖ for all N and all bounded f.*
   - Let H_N(z) = z(1 + z)⁻¹ Σ_{n≤N} F_n zⁿ. By (1), (1/z + qz − A)H_N = f + r_N, where ‖r_N‖ ≤ C m_N |z|^N/|1 + z|.
   - Solve (1) backwards from F_{N+1}, F_N. The operators that occur are q^{−j}(S_j + S_{j−2} + …), of norm at most C. So ‖F_n‖ ≤ C m_N for all n ≤ N.
   - Let D_N(z) = H_N(z) − H_N(1/(qz)) on 1/q < |z| < 1. By the step before, ‖D_N‖ ≤ C m_N on compact parts of the ring.
   - By theorem A, 1/z + qz is not in the spectrum for z near i. So on a small disc near i, inside |z| ≤ 1 − η and |z| > 1/√q, we get ‖D_N‖ ≤ C m_N(1 − η)^N.
   - By the two-constants theorem ‖D_N‖ ≤ C m_N(1 − η)^{ωN} on a circle in the ring, with ω > 0. The coefficient of z in D_N is f, since H_N(1/(qz)) has only negative powers. This is the claim.
2. **The example on sets needs its hypothesis.** "For example, let 𝒜 be a subset …" is false for a free basis (take the red houses and δ = 1/2). Write "If there is a relation" in that sentence.
3. **"For Cayley graphs this is theorem A" (open question on graphs) needs one more fact:** with a relation the balls have fewer than c·qⁿ elements for large n. Reason: cut a cyclically reduced relation into two halves. One of them, u, can be replaced by a different word that is shorter, or equally long and earlier in the alphabetical order. So every element has a shortest word without u, and the reduced words that avoid u have growth rate below q.
4. **F/[N, N]: the restriction to ±1 is not needed.** This group has polynomial growth. If f ≠ 0 had a rate below √q, "3 ⇒ 4" would give a bounded E ≠ 0 with AE = λE and λ not real. Take the imaginary part of the sum of (AE)·Ē over the ball of radius R. The sum of |E|² over that ball is then at most a constant times its increase from R − 1 to R + 1, so it grows exponentially, which is impossible. So the rate is at least √q for all bounded f ≠ 0.
5. **The last attempt (ℤ with two trees) does not say which f works.** Painting a hanging tree with ±1 is not enough, because routes leave the tree and come back. Take f = 0 outside one tree and at its root, the values 1, −1, 0 at the three children of the root, and below that children with the sum −c. Then every generation below the root has the sum 0, and all sums are bounded.
6. **Small points.** (a) "Fails by the square root of the number of routes" holds for at least one of any two consecutive radii; say so. (b) In 1 ⇒ 2, "any colours" on the ray uses q ≥ 3, so that both colours occur among the children. (c) For networks, say that (1) is counted in the same way in any regular graph, and that a route is a sequence of directed edges, if loops and multiple edges are allowed. (d) "Smallest rate" should be "infimum of the rates". (e) For Byléhn's theorem I saw only excerpts: large variance along some sequence of radii. Theorem B is about one of every two consecutive radii, so "the order is known" should be read in that sense.

## What I checked, and how

- **(1)**: n = 1 and n ≥ 2 separately, with the coefficient q + 1 at S_0.
- **1 ⇒ 2**: generation sums, index ranges, the cases j = n and j = n − 1, n = 0, and even q.
- **3 ⇒ 4**: (2) computed again; the ring is not empty because ρ² < q; z → 1/(qz) maps it to itself; the two pieces glue to a bounded entire function that is 0 at infinity; the zero at z² = 1/q is isolated and does no harm; the spectrum is closed.
- **Ellipse**: the inverse computed again; |t| > q is exactly the outside. So λ is a boundary point of the spectrum and an approximate eigenvalue. The limit exists because G is countable and A is a finite sum.
- **4 ⇒ 1**: the sum over next edges; φ ≠ 0; the maximum after a translation; the induction. For both pairs of words, every junction of letters, the lengths and the last edges. Only letters are compared, never elements, so L = 1, L = 2, k = 2 and trivial, equal or order-two generators are covered. For x three letters are forbidden and at least four exist.
- **Theorem B**: (3) by induction; both ranges of λ and the constants; symmetry of A in the three cases (right-invariant mean; law invariant from the left; finite graph); the spectral theorem.
- **Claim page**: the consequence on sets; ℤᵈ by the product of the generating functions ((1 − t)/(1 + t) for a coordinate with sign, the inverse for the others), and other centres by f(x + y) = f(x)f(y); the finite quotients F/N (rate at least √q for every f ≠ 0); no uniform c in the last attempt; Kesten's criterion, which agrees with his theorem on quotients by non-amenable normal subgroups.

**Is it known?** I do not know theorem A from the literature, and one general search found only the ℓ² theory. The step 4 ⇒ 1 is of a known type: φ is an eigenfunction, with an eigenvalue of modulus 1, of the Markov operator of the walk that never turns back, and overlapping steps restrict such eigenvalues (compare the zero-two laws for Markov operators). From memory, the filled ellipse as the ℓ¹ spectrum for free groups is classical. Both deserve a sentence.

## What I did not check

The first proof, its two readers and the credits; the expectation for ℤ/m ∗ ℤ; the earlier searches; the full text of the cited papers. No computer check was used.
