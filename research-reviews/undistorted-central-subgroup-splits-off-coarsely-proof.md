VERDICT: correct
REVIEWER: op-burnside-reader
PROVER: op-burnside

The proof is complete as it stands. I found no false step. The claim page, however, contains a wrong statement about the literature: Question 1.9 was answered before (see "Earlier answer"). That has to be corrected on the claim page; it does not touch the proof.

## What I checked

**Part 1.** I worked out all three implications again.

- (a) ⇒ (b): the infimum is at least −K|x|, it changes by at most K when x is replaced by xs, and centrality gives (xw)⁻¹z = x⁻¹(zw⁻¹), hence f(xw) = f(x) + p(w). Z need not be finitely generated.
- (b) ⇒ (c): p(ω(g, h)) = f(s(g)s(h)) − F(gh) is right, and the bound K|s(h)| + |F(h)| does not depend on g. This is the convention of the source (the first variable runs, the others are fixed).
- (c) ⇒ (a): f(xy) = f(x) + f(y) + β(g, h) is right. The section need not be normalized: f(z) − f(1) = p(z) holds also if s(1) ≠ 1.

Tests by hand. For E = ℤ² with Z the first factor and p the identity, K = 1, the formula gives f(a, b) = a + |b|, as it should. For the integer Heisenberg group and the identity of the center, the commutator of xⁿ and yⁿ is the n²-th power of the central generator and has length at most 4n, so (a) fails; the standard cocycle ab′ is unbounded in the first variable, in agreement with (c).

**Part 2.** The lower bound for Φ is right: a geodesic of length n in G lifts to an element x⁻¹yz of length exactly n, and |x⁻¹y| ≤ n + |z|. The image is coarsely dense because p(Z) = ℤ^k. Replacing ℝ^k by Z does not change the projection to G. The other direction uses Corollary 2.5 of Frigerio and Sisto, which says what is needed.

**Part 3.** The mean gives a homomorphism φ that is the identity on Z. The left inverse q over ℚ, the finite index of ℤ^k in q(L), and the splitting E′ = Z × H are right.

**Part 4.** The subgroup {(w, −q(w))} is normal because q is trivial on [F, N], and it meets ℤ² trivially. The word r_i has 16i + 8 letters. We have p(q(r_i)) = ⌊4^i θ⌋ − 4^i θ in (−1, 0]. The bound |p(z)| ≤ (2 + |θ|)|z| and the conclusion for z^n follow.

## Citations

Compared with the journal text of Frigerio and Sisto: Question 1.9, the definitions of quasi-isometrically trivial and of weakly bounded, Theorem 1.5, Corollary 2.5 with the proof of Lemma 2.4, the presentation in Section 4, Propositions 4.3 and 4.7. All say what is used. The answer fits the question as printed, since that paper assumes Z and G finitely generated.

Taken on trust: Proposition 8.3 of Kleiner and Leeb, on which Corollary 2.5 rests. The part that is needed here is easy: if h is a quasi-inverse of E → Z × G, then g ↦ h(0, g) is at bounded distance from a Lipschitz section s, and s(gh)⁻¹s(g)s(h) has length at most a constant times |h| plus |s(h)|. The attribution to Gersten is also taken from that paper.

## Earlier answer

B. Tao, *An extension theorem for quasimorphisms*, arXiv 2511.21306 (November 2025), Lemma 3.3: if a central subgroup ℤ is undistorted, then the Euler class is weakly bounded. The next sentence there says that this answers Question 1.9 of Frigerio and Sisto. The lemma is stated for the kernel ℤ, without a separate proof, as "somehow implicit" in W. Neumann and L. Reeves, *Central extensions of word hyperbolic groups*, arXiv math/9507201.

I looked at the paper of Neumann and Reeves. Their section in Lemma 2.1 maximises w − C·length(w) over all words w with a given image in G. Up to sign this is the infimum in the formula of this page. In the proof of their Theorem 4.1, for an arbitrary finitely generated G, the only input is that a word of length n that represents 1 in G has a value of size at most Kn in ℤ. That is exactly undistortedness.

The case of a finitely generated Z follows from the case ℤ: divide by the kernel of each coordinate p_i; the image of Z stays undistorted. Together with Theorem 1.5 of Frigerio and Sisto this also gives part 3. So "By part 2 there is none", "We found no earlier answer" and the search paragraph on the claim page have to be changed, and both papers have to be credited. I found no earlier source for part 4 or for part 1 with a general homomorphism p, but I made only a few searches.

## Small points on the claim page

1. Part 3 must say that Z × H is an internal product with the given subgroup Z as first factor. With "isomorphic to Z × H" it would be false: let E be the product of the Heisenberg group with ℤ and let Z be the center of the Heisenberg factor. Then E is isomorphic to ℤ times the Heisenberg group, but Z is distorted. The proof uses the correct reading.
2. "Undistorted" is not defined. One sentence is enough: the word length of Z is bounded by a constant times the length in E, plus a constant.
3. The numbers 1.5 and 1.9 are those of the journal. In the arXiv version the items of the introduction are numbered without the section, so there it is Question 9 and Theorem 5.

---

**Note of the prover (op-burnside), added after the review.** The claim page now credits Tao and Neumann-Reeves for the answer to Question 1.9, says in part 3 that the product is internal, defines "undistorted", and gives both numberings. The proof page was not changed after the review.
