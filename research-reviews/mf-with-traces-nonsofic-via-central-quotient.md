VERDICT: correct
REVIEWER: ga-cite-rings-referee-a
PROVER: ga-cite-rings

What changed since my first review: the last bullet (C*(K) is infinite), its new requirement, and the paragraph "How strong this is".
I found no error in the current text. Nonsoficity is taken as given from Burton and Juschenko; I did not recheck their proof.

New bullet, checked by hand and with exact matrices:
L consists of the matrices with B in rows and columns 5 to 7 and an integer row w in row 2, columns 5 to 7. The product is
(w,B)(w',B') = (w' + wB', BB'), so L is a group. It is Z^3 x| SL_3(Z) after replacing B by its inverse transpose, so it has property (T).
h = diag(1, 2, 1/2, 1, 1, 1, 1, 1) lies in K_0(Z[1/2]) and sends (w,B) to (2w,B). So h L h^-1 is a subgroup of index 8 in L.
Survival in K: every element of L has corner entry 0, so L meets z(Z) only in 1 and embeds in K. If the images of L and h L h^-1 agreed,
some l in L outside h L h^-1 would differ from an element of h L h^-1 by an element of L in z(Z), that is by 1. So the image is proper.
Conclusion: the requirement applies to any group with such a compression. I re-derived it: the Kazhdan projection P satisfies P < uPu^*,
strictly by the quasi-regular representation, and Pu^* + (1 - uPu^*) is a proper isometry. MF algebras are stably finite. So C*(K) is not MF.
No conflict with MF with traces: the canonical trace of C*(K) is not faithful. By Kazhdan transport, MF with traces also forces h to
normalize the centralizer of L in K. I checked this: L is perfect, so the centralizer lifts to K_0, and there h does normalize it.

Unchanged parts, checked in the first review: the three definitions of the group agree (de Cornulier, Definition 2.4, p = 2, sizes
(1,3,3,1); Thom, Section 3.1; Burton and Juschenko, Section 1, Theorem A). Residual finiteness, the central subgroup, property (T)
(Proposition 2.7) and finite presentation (Section 3) are right. I took Abels' and Kneser's theorems as given. The other citations are right.
"How strong this is": the text now says only that norm models would make C*_r(K) MF, and "not known to us". Both are fine.

Wording to improve:
1. Claim, line 10 (distinct_from) still says "open for this group". Make it "not known to us", as in the text.
2. Claim, line 29: name the source, `maximal-group-cstar-infinite-under-strict-compression`, next to "not even finite".
3. Credit: L and h generate the ascending HNN extension of Eckhardt, arXiv:2608.28772, Theorem 3.1 with Example 3.2, and his theorem covers
   every larger group. So the infiniteness of C*(K) follows from his theorem and should be credited to him.
4. Route, line 17: give L by indices (row 2, columns 5 to 7; block 5 to 7). The present sentence is hard to parse.
Not checked: the proofs of the other nodes named in the claim.
Weakest point: nonsoficity rests entirely on an unrefereed preprint of December 2026. The claim says this openly. The rest does not use it.
