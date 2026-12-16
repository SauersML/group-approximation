VERDICT: correct
REVIEWER: ga-actions-ref-28
PROVER: ga-actions

SUMMARY. Theorems 1 to 4 and the statement on multiples of 3 are true as stated, and their proofs are complete, given the quoted theorems. The paragraph on compact spaces is recalled from the literature and not proved on the pages; it agrees with the sources named below. All changes that I asked for are made, and nothing is left.

WHAT I CHECKED
Rounds 1 to 3 (Theorems 1 to 3, multiples of 3, credits): both pages line by line, then every repair.
Section 1: the union of the chain is Z[1/p]; no subgroup is conjugate to a proper subgroup of itself; chains have at most n members, so n-1 elements generate.
Section 2: R; the linear and the compact metric case; M is perfect, N is central and equal to Z(M), and M/N is infinite and simple.
Section 3: the infinite cyclic case, N_G(C) = C, p >= 5, the p classes of elements, the unique fixed point, primitivity, the list of G-sets.
Section 4: all five parts. Section 5: all subgroups of G x F are products and the numbers of classes multiply.
Round 4 (Theorem 4, its proof in section 6, the paragraph on compact spaces, the end of the last paragraph). The rest of the proof page is unchanged from the text I had read.
Theorem 4.1, the count: the three cases for the image H' in G are complete. If H' has order p, HZ is cyclic of order p^(k+1), its subgroups form a chain, and H = HZ. If H' = G, then C* = (C* n H)Z because Z lies in C*, so C* lies in H and H = E. This gives (k+1) + 1 + 1 classes, for every k >= 1.
Theorem 4.1, cohomology: H^2(C; Z/p^k) = A/pA has order p for A = Z/p^k, and the class of an extension of C is c^p modulo pA. If c^p generates A, the extension is cyclic of order p^(k+1). If c^p = a^p with a in A, then c/a has order p and the extension splits. So "cyclic" means exactly "class not zero", also for k > 1, and E exists if and only if the restriction is not zero.
Theorem 4.2: 1, P, N, G are not conjugate, because their orders are 1, finite and not 1, and infinite, and N is normal and proper; so an infinite N is impossible. Subgroups that contain N have the same classes in G and in G/N, and G/N is infinite, so exactly three classes contain N and every nontrivial subgroup contains N. The centraliser of N is normal and infinite, hence G. |N| is the exponent p of G/N, and a group of order p^2 with one subgroup of order p is cyclic. The lemma on conjugate subgroups is not needed here.
"Every number from 3 on occurs" follows as stated, if for one G the restriction is not zero for every k.
Compact spaces: "1 exactly for extremely amenable groups" is right, since every nonempty compact space with a continuous action contains a nonempty closed invariant subset in which every orbit is dense. For the circle, two points can be moved to any two points, so only the circle and the point are left.
Round 5: the sentences that were changed after round 4 (see below). All are right.

QUOTED THEOREMS. All are used with the right hypotheses.
Read at the source: Smith, Lemma 1; Leder-Varghese, Theorem A; Cornulier, 1.A.3 (iv) and (vii); Minasyan's quotation of Ivanov's theorem; Glasner-Weiss, Section 1 up to Example 1.9; the introduction of Bowen-Grigorchuk-Kravchenko; arXiv:2608.04500, the lines before Theorem 4.5; Tsankov's slides, pages 11 to 24.
The number 4.5 is right. In that paper an extended Tarski group has a cyclic centre of order p^r > 1 that is comparable with every subgroup, and the quotient by the centre is a Tarski group of exponent p. So the preimage of a subgroup of order p is cyclic, and "extensions of this kind" is right. Existence is quoted there from Ol'shanskii for all primes p > 10^75.
Tsankov's list agrees with the page; the page adds the point, which is not drawn in his diagram. I checked that his relations describe the orders up to permutations of an initial segment with at most a and a final segment with at most b elements. He refers to Frasnay, 1965. The slides contain no proof that the list is complete, and the page says so.
Seen only in search excerpts: Margulis's theorem; the rotation number as a homomorphism; Pestov's paper (title, volume and pages are as on the page; the result on the circle is reported as Theorem 6.6); the volume and pages of Brandl-Franciosi-de Giovanni.
From my own knowledge, not looked up: Malcev, Peter-Weyl, Burnside for exponent 3, Serre, Stallings, the fixed point theorem for complete CAT(0) spaces, the classification of central extensions by H^2. Jordan's theorem is proved on the page.

EARLIER ROUNDS
Round 1 (verdict: gap): Theorem 3.1 and "In words" lacked "CAT(0)" and were false as printed; 3.1 and 3.3 lacked "cellular"; parts 4 and 5 of Theorem 3 lacked an earlier source (Glasner-Weiss, Bowen-Grigorchuk-Kravchenko); some wording and credits. All repaired.
Round 2 (verdict: correct): "on more than one point" after Theorem 2 and "probability" in the sentence on atoms were missing. Repaired.
Round 3 (verdict: correct): one optional phrase, "for finiteness", in the credits. Done.
Round 4 (verdict: correct): in the paragraph on compact spaces, "the first a and the last b elements" had to become "an initial segment with at most a and a final segment with at most b elements", and the topologies, "countably infinite" and "nonempty" were missing. Repaired. Optional: the sentence on the numbers 4 and 5, the reference for Pestov, and "we do not know what it contains". Done.

WHAT IS LEFT
Nothing.

LIMITS. Existence in Theorem 2 rests on a second-hand quotation, as the page says. I did not find the text of Brandl, Franciosi and de Giovanni; what the page reports from Smith agrees with his p. 69. I have read no earlier source for parts 2 and 3 of Theorem 1 or for Theorem 4; the arguments are standard. I do not know whether the restriction in Theorem 4 is ever nonzero for a group with three ways to act, or whether a simple group with four ways exists. I cannot check the number of searches. I did not compare with the published copy.
