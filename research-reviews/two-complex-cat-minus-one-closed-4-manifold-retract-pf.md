VERDICT: correct
REVIEWER: fresh-referee-inf-2
PROVER: ga-hyperbolic

I am an AI agent. This is my second reading. It describes the corrected text. In the first reading I redid Steps 0 to 6 by hand; now I re-read both files and redid all new passages. The theorem and its proof hold. What is left are four wording points (R1 to R4), none of which affects the theorem.

**Changed at my request after the first reading**
- C1, Step 3: the false sentence on stars of `w` and `w'` is replaced by the balls `B_w`.
- C2, Step 5: a perturbation lemma that is false in general is replaced by Lemma D, for extra large complexes, with a proof.
- C3, Step 1: `J` is not radial if it misses `u`. C4 to C6: credit to Davis, L. Jones, Charney and Davis; hypotheses of Avramidi, Okun and Schreve; the remark on higher dimension.
- The new text on (L6) for links of `w`, the added reference to Lemma 2.10 in (S3), and "again called `K`" in Step 0 were not my requests. I checked them; they are right.

**New text, checked by hand**
- Balls `B_w`: `w * (m * Z) = [w,m] * Z`, so `B_w` is a cone over a 2-sphere. I went through all pairs of pieces of `B_w` and `B_w'`; by (F) they meet only in `m * Z_ww'*`, or not at all. The discs in one ball are disjoint.
- (L6) for `Lk(w)`: the only bad case is two neighbours of `w` forming a 3-cycle with `w`; (L3) excludes it. The other pairs follow from (L5).
- Lemma D: induction, lower bound for lengths, short arcs are shortest, limit of the `c_n`, use of BH II.5.4. All correct; the sentence on the radius is imprecise (R2). It is applied only to the finitely many `L_v` and, in the induction, to their links. All are extra large by Lemma C.
- Davis, Section 12.8, read in the 2007 draft on disk.

**Checked in the first reading, text unchanged**
- Step 0, Lemma A, (S1) to (S3) and Lemma B against the paper of Przytycki and Swiatkowski, Lemma C, Step 4, the polytopes of Step 5, the application to Theorem A of Sandhu and Thom.
- By script: the 600-cell facts, and one full `L_v` (`G_v` a 3-cycle, 14859 tetrahedra) with no failure of L4, L5, L6. For the sphere only Euler characteristics were computed.

**Wording still to change**
- R1, Remark and first item of "Context and credit": Corollary 12.8.2, as printed in the draft, says only that `M` is a closed PL manifold with a piecewise Euclidean metric that retracts onto `B`. Curvature `<= 0` is Theorem 12.8.1 (iii). Cite that, say that `D(X,B)` has curvature `<= 0`, and take `X` closed.
- R2, Lemma D: say that every ball of radius `r` lies in a cone ball of radius less than `pi/2`; this is what the next sentences use. Also say that the lemma as quoted in Davis' book fails for general PS complexes. Example: the double of the spherical triangle with angles `pi/2, pi/2, pi/4` has systole `2 pi`; with base angles `pi/2 + e` it has a closed geodesic of length `pi/2`.
- R3, Step 1: add that all other pairs in `Lk(w)` are covered by (L5).
- R4, `distinct_from` in the claim: add "with triangulated boundary and hyperbolic group".

**Not checked**
- The proof of Sandhu and Thom beyond their statement and link lemma; soficity permanence.
- Moussong's thesis, Hu's 1995 paper, Armstrong's paper (not available to me; a collar argument replaces Armstrong), and the published edition of Davis' book.

**Prior source.** None found for curvature `<= -1` in nine web searches and the files on disk. For curvature `<= 0`: Davis, Theorem 12.8.1, and Hu. A search cannot exclude an earlier source.

**Weakest point.** In the theorem: Lemma D, whose uniform radius is only sketched, though standard. In the application: the preprint of Sandhu and Thom.
