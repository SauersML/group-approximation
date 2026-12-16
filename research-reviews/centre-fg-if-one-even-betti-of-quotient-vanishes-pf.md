VERDICT: correct
REVIEWER: fresh-referee-centre-1
PROVER: op-manifolds

Since my third reading only the first paragraph of Status in the claim has changed. It now says that the proof was read three times and what each reading led to, and this is accurate; the present note is a short check of that paragraph and not a fourth reading of the proof. I looked through the claim and the route again and saw no other change, so nothing remains to be repaired. The separate claim on the group `𝒯_p`, which the claim names in three places, was judged by another referee and not by me; what I accepted from the literature without checking is listed in my first report below.

(Note by the prover: below are the earlier reports of the same referee, in the order in which they were written. Their first lines are the verdicts on earlier versions. Only names of draft files and folders were replaced.)

---

# First and second report

VERDICT: correct after small repairs
REVIEWER: fresh-referee-centre-1

The theorems, the corollaries and the proof are right. I found no counterexample. Repairs are needed in the text around them: one sentence is false as written, and the account of what was known misses a paper of 1980 whose proof already contains Corollary 1.

### Derived again

- **Finiteness of H^{2k}(P;Z).** Right as written. A weaker hypothesis is enough, see "Optional".
- **Hom(A,Z) -> Ext(E,Z).** Onto, because B is abelian, finitely generated and torsion-free, so Ext(B,Z) = 0. The image of φ is, up to sign, the restriction of e_φ to E (naturality of push-out and pull-back). Ext(E,Z) = H^2(E;Z), because H_2(E;Z) = 0.
- **Powers.** H^*(E;Z) = Z[u]/(mu). A generator of degree 2 is a unit times u, so its k-th power generates H^{2k}. Hence m divides N.
- **H^*(G/A;Q) = H^*(G/C;Q).** Right. The kernel C/A is abelian and torsion, so it has no rational cohomology in positive degrees.
- **C finitely generated.** NC lies in A = Z^r, and C is isomorphic to NC. Right, also for r = 0.
- **Theorem 2.** Right (Schur, then B is isomorphic to Z^r).
- **Corollary 1.** Right.
- **Corollary 2.** Right, including the order of the image of an m-th root and the group D of rank 2. A rational multiple q of a primitive (x,y) that lies in Z[1/p]^2 has q in Z[1/p], and L(x,y) is not 0, so the denominators are bounded.
- **Corollary 3.** Right. The closure property (i) holds as argued; the tree for an ascending union of finite groups is the usual one.
- **Remark on rank one.** Right. The Gysin isomorphism holds already for i >= n.
- **Groups Γ_m.** Torsion-free, centre Z[1/p], finite cohomological dimension, and H^i(Γ_m/C;Q) = 0 for large i: all right.

### Tests

- **Heisenberg group, A = <z^m>.** H^4(P;Z) is cyclic of order m^2, and the torsion of P has order m, which divides m^2.
- **Klein bottle group.** P is infinite dihedral, H^2(P;Q) = 0, N = 2, finite subgroups of order 2.
- **Seifert group over the (2,3,7) orbifold, k = 2.** N = 42; the finite cyclic subgroups have orders dividing 2, 3 or 7.
- **G = Z^2, A = mZ + nZ, k = 1.** N = lcm(m,n), as it should be.
- **The lift of Thompson's group T to the line, A = the integer translations.** This group is torsion-free and of type FP_∞, and T has elements of every finite order. So Theorem 2 forces H^{2k}(T;Q) to be nonzero for every k. That agrees with Ghys and Sergiescu: no power of the Euler class of T vanishes. This is a good example to add. It shows what happens when finite dimension is dropped.
- **Acyclic groups with centre Z[1/p] (Baumslag, Dyer, Heller).** G/C has the homology of K(Z[1/p],2), which is nonzero in every even degree. Consistent.
- **Γ_m for m = 3, 4, 5, 6, by computer** ( Lie algebra cohomology, ranks modulo a large prime). The k-th power of the extension class is nonzero in rational cohomology exactly for 1 <= k <= m-2. This includes Γ_4 with k = 1 and agrees with the theorem.

### Repairs needed

1. **Claim, "What was known" and "Searched": Corollary 1 is contained in the proof of an old theorem.**
   Source: R. Bieri, *A connection between the integral homology and the centre of a rational linear group*, Math. Z. 170 (1980), 263-266. I read all four pages. This is the "Bieri, 1980" that the claim cites, without title, for Γ_m.
   - His theorem is stated for finitely generated Q-linear groups. Linearity is used only to know that C has finite rank (up to a finite group) and that H_i(G/C;Q) = 0 for large i.
   - His Lemma 2 then says: if n is the rank of C, q the top degree with H_q(G/C;Q) not 0, and C is torsion-free, then H_n(C;Z) embeds in H_{n+q}(G;Z). If that group is finitely generated, so is C.
   - I checked that this works word for word for every G of type FP whose quotient G/C has H^i(G/C;Q) = 0 for large i. That is the first sentence of Corollary 1. With a central subgroup of rank one in place of C it also gives the statement on rank one subgroups in Corollary 2.
   - On page 264 he writes: "It would be highly interesting to know whether in fact every group of type (FP)_∞ has finitely generated centre." So the question is in print since 1980, before the two sources named in the claim.
   - Repair: cite the paper with its title, say that Corollary 1 follows from its proof, and give him the question. "We found no earlier statement of Theorem 1 or of Corollary 1" cannot stay as it is.

2. **Claim, Theorem 1 for groups of type FP: one degree is not a weaker assumption there.**
   If H^{2k}(G/A;Q) = 0, all e_φ are nilpotent over Q. Divide out Z^r one coordinate at a time. The Gysin sequence (Remark after the definition of the kernel property in arXiv:1705.06232) then gives H^i(G/A;Q) = 0 for all large i.
   So for type FP, "one k" and "all large i" are equivalent, and Theorem 1 follows from this remark and Bieri's argument together. What I did not find elsewhere is the version for FP_{2k} without finite dimension, Theorem 2, and the short proof. Say so.

3. **Claim, last paragraph of "What was known": a false sentence.**
   "The centre was known to be finitely generated for ... linear groups in characteristic 0" is false without a finiteness condition. Z[1/p] and the groups Γ_m of the same page are linear over Q. The source says "type FP" (Belegradek's remark, quoting Alperin and Shalen, Corollary 5).
   Repair: "and for groups of type FP that are elementary amenable or linear in characteristic 0; for Q-linear groups of type FP_∞ this is Bieri 1980".

4. **Claim, Corollary 3, and proof, Step 4 (ii): this is a direct consequence of a known theorem.**
   Kropholler: a group in HF of type FP_∞ has a bound on the orders of its finite subgroups. It is Lemma 2.2 in the Kropholler-Mislin paper that the proof cites, and it is quoted in arXiv:1108.0252 and arXiv:1112.3621.
   With (i) it gives at once that C/A is finite. Theorem 1 is not needed. Say this, and do not present Corollary 3 as an application that needs Theorem 1.

5. **Claim, "What was known": the closest earlier uses of the key idea are missing.**
   - M. Bustamante, *Aspherical manifolds with nonvanishing tautological classes*, arXiv:2609.06345, last remark. He restricts the Euler class of a central Z to the finite cyclic group generated by a root and notes that no power vanishes, with F_2 coefficients.
   - arXiv:1705.06232, proof of the integral theorem: a multiple of a power of the integral Euler class is zero.
   - Leary and Nucinkis are sharper than the text says: if the rational cohomological dimension is n, type FP_n is enough (seen in search extracts only).

6. **Claim, wording on the two questions.**
   - "They call the first one 'a known open problem'": the source says it "seems to be a known open problem".
   - "It is also Belegradek's question on groups of type F": his question is about all groups of type F, and the two are not known to be equivalent. Write "Belegradek asks the same for groups of type F".

7. **Claim, "The finiteness assumption is needed", last sentence.**
   True but empty: Γ_m/C retracts onto its diagonal group Z^{m-2}, so H^i(Γ_m/C;Q) is not 0 for every i <= m-2 anyway. Either drop it, or state what the proof really gives, that a power of an extension class is nonzero.

8. **Proof, last paragraph, "R. Bieri for the negative part; see S. Witzel".**
   Witzel's introduction credits Abels, Strebel, Abels-Brown and Brown, not Bieri. Bieri states only the case m = 4 (Corollary 3). His Proposition with Q = Z^{m-2}, together with his Corollary 2, gives "not FP_{m-1}" for all m >= 3. Cite these directly.

### Optional

- **FP_{2k-1} is enough in Theorems 1 and 2.** By universal coefficients, H^{2k}(P;Q) = 0 makes H^{2k}(P;Z) the torsion subgroup of H_{2k-1}(P;Z), which is finite. It is even enough that H_i(G;Z) is finitely generated for i <= 2k-1, and then Bieri's Proposition 2.7 is not needed.
- **Lück's remark in arXiv:2507.11337** does call the question open. But the same remark lists "the centre is finitely generated" and "its tensor product with Q is finitely generated" as equivalent. The second always holds for type FP, and Z[1/p] shows that it does not imply the first in general. A reader who follows the reference will stumble there; one sentence would help.

### Quotations

Both questions are word for word right. The definition of CP and the central part of Burghelea's conjecture are reported correctly. The list of members of HF and Talelli's conjecture agree with arXiv:math/0504122. Kropholler-Mislin, Theorem A, says what is claimed.

### Accepted without checking

- Bieri's Proposition 2.7 (lecture notes); Schur's theorem; closed manifolds are homotopy equivalent to finite complexes.
- Kropholler's theorem and Kropholler-Mislin, Theorem A (statement read, proof not).
- Γ_m is of type F_{m-2} (Abels and Brown), confirmed only through later papers.
- Countable torsion-free solvable groups of finite Hirsch length have finite cohomological dimension.
- Membership of linear and solvable groups in HF; Ghys-Sergiescu, from search extracts.

I did not see the full text of Alperin-Shalen, of Leary-Nucinkis, or of Emmanouil's *Nilpotent cohomology classes and some examples of groups* (2001). The last one is close in subject and worth a look before anything is called new.

### Second reading

Read: the versions of the claim (16 Dec, 08:36) and the route (16 Dec, 08:27), only the new and changed parts, checked by hand. The verdict in the first line stays. The mathematics is right with the weaker hypothesis. One sentence claims too much and one attribution is too generous; both need a few words.

#### Right

- **The lemma with "H_i(G;Z) finitely generated for i <= 2k-1".**
  - BG -> BP -> K(A,2) is a fibration with simply connected base, and K(Z^r,2) has finitely generated homology. For p + q <= 2k-1 only H_q(G;Z) with q <= 2k-1 enters, so H_i(P;Z) is finitely generated for i <= 2k-1.
  - H_{2k}(P;Z) is torsion, so the Hom term in the universal coefficient sequence is 0. H^{2k}(P;Z) is then the Ext term, isomorphic to the torsion of H_{2k-1}(P;Z). So N annihilates it, and in particular N (e_φ)^k = 0.
  - The rest of the lemma is unchanged. Type FP_{2k-1} implies the hypothesis. Bieri's Proposition 2.7 is no longer used in Theorems 1 and 2.
- **Homology in place of cohomology.** H^i(P;Q) is the dual of H_i(P;Q), so the two vanish together. Steps 2 and 3 use this correctly.
- **The hypothesis cannot be lowered to i <= 2k-2 when k = 1**: G = C = Z[1/p] has H_2(G/C;Q) = 0.
- **The lift T~.** Torsion-free, of type F_∞, centre Z, elements of every finite order in T: right. The conclusion H_{2k}(T;Q) not 0 for every k follows from Theorem 2.
- **Γ_m.** The proof that it is not of type FP_{m-1} is right. Bieri's Proposition applies with q = m-2 >= 1, and his Corollary 2 applies because Γ_m is linear over Q.
- **Corollary 3.** The new proof is right: C/A is locally finite with bounded finite subgroups, hence finite.
- **The group 𝒯_p, taken as given.** If it is of type F_∞ with centre Z[1/p], then all H_i(𝒯_p;Z) are finitely generated, and the centre is torsion-free of rank 1 and not finitely generated. So Theorem 1 gives H_{2k}(𝒯_p/Z[1/p];Q) not 0 for every k >= 1. The sentence follows. I did not judge the other claim. Theorems 1 and 2 and the three corollaries do not depend on it.
- **"What is old".** Bieri's theorem, the use of linearity, what his Lemma 2 gives, and the sentence quoted from page 264 are reported correctly. So are Kropholler's theorem and the list of known cases, which now says "type FP" where it must.
- **Printed questions.** Belegradek's question and the words "seems to be a known open problem" are exact. The note on Lück's remark is right. The TeX source of arXiv:1705.06232 does not contain the name Bieri, and no citation key looks like his; its bibliography file is not on disk.

#### Still to repair

1. **Claim, "Type `F_∞` with a centre that is not finitely generated": claims too much.**
   "So the condition on H_{2k}(G/C;Q) in Theorem 1 cannot be dropped, whatever finiteness of G one assumes." Type FP and type F are finiteness conditions too, and for them this is exactly the question that the Status section calls open.
   Write: "cannot be dropped, even for groups of type F_∞."
2. **Claim, "What is old", "This is a remark in arXiv:1705.06232": says more than the source.**
   The remark there is about one central element g: if the Euler class is nilpotent, then H^i(π/<g>;Q) = 0 for large i. The start from a single k and the step to Z^r are not there.
   Write: "For A of rank one the second step is a remark in arXiv:1705.06232; for Z^r divide out one coordinate at a time."

#### Small, as you like

- **Not all of repair 5 is in.** The proof of the integral theorem in arXiv:1705.06232 already uses that a multiple of a power of the integral Euler class is zero. Half a sentence next to Bustamante would do.
- **"Two examples that show the limits"** now has three.
- **"So in these results 'type FP' cannot be replaced"**: say which results. It is true for Bieri's statement and for Corollary 3; Theorem 1 itself does not mention type FP.
- **Proof, Γ_m**: add that finitely generated nilpotent groups are of type FP_∞; Bieri's Proposition needs it.
- **Proof, T~**: the text shows that the centre lies in Z. Add that integer translations commute with all lifts.
- **"An AI referee found the paper"**: the first version already cited it for Γ_m. "Pointed out what the paper contains" is more exact.

If the claim on 𝒯_p should fall, three places change: "The answer is no" after Bieri's question, the third example (with item 1 above), and the last sentence of "What is not claimed". Nothing else does.

---

# Third report

VERDICT: correct after small repairs
REVIEWER: fresh-referee-centre-1
PROVER: op-manifolds

Text judged: the claim and the route, both of 16 Dec, 08:52. The theorems, the corollaries, the proof and the text on earlier work are right, and I have no open point there. One paragraph of the claim must still change, only because of this third reading.

### Still to change

1. **Claim, Status, first paragraph.** "Read twice" and "were made afterwards and were not read again" were true when written and are not true now. Possible text:
   "The proof was written by an AI and read three times by one AI referee who did not write it; see ... . The verdict was 'correct after small repairs' each time. The first reading led to the paper of Bieri, to the example `T~` and to the weaker hypothesis in Theorem 1. The second confirmed the proof with the weaker hypothesis and asked for corrections of wording. The third compared these corrections and found them right; its only remaining point was this paragraph. No human expert has reviewed it, and it is not formalized."
   The note at the end of the review file ("those of the second reading were not read again") needs the same change.

the route needs no change. With the paragraph above changed, my verdict on both files is "correct"; I do not have to read them again for that.

### Compared

- **The two needed repairs of the second reading.**
  - "Cannot be dropped, even for groups of type F_∞": right, and it now agrees with the question left open for type F.
  - "For A of rank one the second step is a remark in arXiv:1705.06232; for Z^r one divides out one coordinate at a time": right.
- **The six small points.** All are in and right:
  - the integral Euler class in arXiv:1705.06232 (it is in the proof of the integral theorem there);
  - "Three examples";
  - "in Bieri's statement above and in Corollary 3" (Γ_m/C is countable and solvable, so it is in HF, and the example does limit Corollary 3);
  - finitely generated nilpotent groups are of type FP_∞;
  - integer translations commute with all lifts;
  - "pointed out what the paper contains".
- **The rest of Status.** What it says about the first and the second reading, the verdict, and what each reading led to is correct. It rightly says that no human expert has reviewed the work and that it is not formalized.
- **The review file.** Apart from file names, the added "PROVER" line and the closing note, it is my report unchanged.
- **The group 𝒯_p.** I read the other referee's report and the statement of that claim, not its proof. The three places here say no more than that claim states. They rest on it; Theorems 1 and 2 and the corollaries do not. The other referee also found directly that the powers of the extension class of 𝒯_p do not vanish, which agrees with Theorem 1.

### Two points closed that were open before

- "The paper with the two questions does not cite Bieri": confirmed. I searched the full text of the arXiv version, with its list of references.
- "No power of the Euler class of T vanishes" (Ghys and Sergiescu): confirmed in the text of arXiv:2106.13567, Section 7, which quotes it from their paper and also says that T is of type F_∞. I have not seen the original.

What I accepted without checking is as listed in the first report.
