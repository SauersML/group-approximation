VERDICT: correct
REVIEWER: fresh-reader-1
PROVER: ga-lists-dyn

Second round, 16 December 2026. In the first round my verdict was "correct after small repairs". The proof was right. The claim file had a false count of generators in rank 2 (24 in place of 36 words of length 3 and 4), left out the generator 1, and gave Kielak's Theorem 2.3 in the form of the book. The repairs were made, and I read the changed places once: the generators in both ranks, the citation, the new bracket on a b^-1 a, Search and Status, the end of Step 2, and the last remark of the proof. The mathematics in them is right. Three limits. (a) The last remark is my own argument, so my reading is not an independent check of it; the theorem does not use it. (b) I did not repeat the searches in the paragraph Search. (c) The words "these were made and not read again" in the paragraph Status were true when written; this reading makes them out of date, and they should be changed. Everything below is the report of the first round, unchanged. It speaks about the text before the repairs.

Short version. The theorem is true and the proof file is right as it stands. The repairs are in the claim file: one count there is false (24 versus 36), and the generator 1 is left out. I did everything by hand. I ran no program that computes. I fetched one small file from the web, Kielak's paper (5 pages, 86 KB), to compare the citation.

## 1. What I checked

**F1 and F2.** Rank 2: the 12 pairs split into up = ab, ba, bb, AB, BA, BB and down = aa, AA, aB, Ab, bA, Ba. Inversion swaps ab with BA, ba with AB, bb with BB. So up is closed under inversion, and then so is down. Rank at least 3: inversion keeps "same sign" and "different". Both facts hold.

**Step 1, product.** Let w end in xy and w' begin with x'y'. One letter of each cancels only if x' = y^-1. A second one cancels only if y' = x^-1. Then x'y' is the inverse of xy, so a down pair would be up. So at most one letter of each word is lost. If w has length exactly 3, its first two letters stay. If w' has length exactly 3, its last two letters stay. The product has length at least 3+3-2 = 4. All cases are covered. P and P^-1 meet only in 1, and P has no word of length 1. Correct.

**Step 2, the splitting.** p = w_1..w_i c is reduced because c != x^-1. p' = c^-1 w_{i+1}..w_L is reduced because c != z. The lengths are i+1 and L-i+1. For 2 <= i <= L-2 both lie between 3 and L-1. The first pair of p is w_1 w_2, because i >= 2. The last pair of p' is w_{L-1} w_L, because i+1 <= L-1. Correct.

**Step 2, rank at least 3.** For z negative and c = x: xx is down, and x^-1 z has equal signs and different letters, because z != x^-1. For z positive: d avoids at most two generators, so it exists. The case z = x is included. The collision c = x^-1 is excluded by d != x, and c = z is excluded by the signs. Correct.

**Step 2, rank 2.** I checked the four rows.
- aa, c = B: aB down, ba up.
- ab, c = B: aB down, bb up.
- aB, c = a: aa down, AB up.
- bb, c = A: bA down, ab up.

In each row c is neither x^-1 nor z. For x = b and z = a or A no c works. The proof does not need that, but it agrees with the list. After a bad place, w_{i+1} is a or A, so the next place is good. For L >= 5 places 2 and 3 are both allowed. Correct.

**The list of 24 words.** All 24 words lie in P. The 8 words of length 3 are all the words of length 3 in P. The 16 words of length 4 are exactly those whose place 2 is bad: (ab or bb)(aa, aB, AA, Ab) and (AB or BB)(AA, Ab, aa, aB). A product of two elements != 1 has length at least 4, and it has length 4 only in the form 3+3-2. So none of the 24 can be left out. With 1 they are the smallest generating set.

**Step 3.** s_x is reduced, begins with a down pair and ends with an up pair. t_x is reduced, begins with an up pair and ends with a down pair. In rank 2, for example, s_a = aBA and t_a = abA. The letters x and v can always be chosen, since only one letter is forbidden. h has length at least 3, also for g = 1.
- g = 1: h = s_x begins with a down pair, so the first case applies.
- g of length 1: the first pair of h is (g, x). Both cases can occur and both work.

In the second case h t_v begins with the first pair of h (up) and ends with the last pair of t_v (down). The formula g = (h t_v) t_v^-1 s_x^-1 is right, and s_x^-1 is in P. In the first case g is in P^-1 P, and this uses 1 in P. Correct.

Examples done by hand:
- a = (aaBA)(abA), with aaBA in P^-1.
- b = (baBAbaB)(baB)^-1(abA).
- ab = (abaBAbaB)(baB)^-1(abA).
- aB = (aBaBA)(abA), with aBaBA in P^-1.

I found no hidden assumption and no small case that fails.

**The remarks in the claim file.** The order x <= y is left invariant, and the zigzag is the right translation of P P^-1 P. For the U in the text, P is exactly the set of g with gU inside U; I checked both directions, also for g of length 1 and 2. The general remark about separating ends is not proved there. I believe it: put the midpoint of a long g at the origin and use compactness of the set of pairs of ends whose line passes through the origin. It is not used in the proof.

## Errors and unclear sentences

1. **Claim file, "The semigroup", rank 2. False as written.** "It is generated by its words of length 3 and 4; there are 24 of them." P has 8 words of length 3 and 28 words of length 4, so 36. The 12 missing words are baaa, baaB, babA, baBa, abbA, bbbA and the same with all signs changed. They are products of shorter ones: baaa = baB.baa, baaB = baB.baB, babA = baB.bbA, baBa = baa.ABa, abbA = abA.abA, bbbA = bbA.abA. Repair: "It is generated by 1 and the following 24 words: all 8 of length 3, and the 16 of length 4 that are not products of two of those."
2. **Same place, both ranks.** The generator 1 is left out. Since P meets P^-1 only in 1, the number 1 is not a product of the other generators. Say "generated by 1 and ...", as the proof file does.
3. **Claim file, Kielak's theorem.** His Theorem 2.3 says: P finitely generated and P P^-1 = F imply P = F. He writes P, not P u {1}. The form with P u {1} is the one in the book. The two agree after one line: if P u {1} = F, then f f^-1 = 1 is in P. The number 2.3 is right.
4. **Proof file, end of Step 2.** "So the place i+1 is good" needs i+1 <= L-2. It is used only for i = 2 and L >= 5, so nothing is wrong. Putting "let L >= 5" first would be cleaner.
5. **Claim file, Status.** "Read by one fresh AI agent (see the review file)" was written before this review. Point it at this file.

## Weakest point

Not the mathematics. It is the claim that the question was still open. That rests on three short web searches, and I did not repeat them. I also did not check that the TeX file is the newest arXiv version. Inside the mathematics, the most delicate place is the table for rank 2, and it is right.

## 2. The question and its source

**Quotation.** The question and the sentence before it are word for word as in 0_Chapter_2.tex, line 1786 and just above. Only the typesetting differs (dots, union sign). It stands in the section "The Space of Left-Orders", the second of Chapter 2, so "Section 2.2" is right.

**Does the theorem answer it?** Yes, with "yes", against the conjecture of the authors. I tried these readings.
- n fixed, or some n, or all n >= 2: all covered.
- k = 3, some k > 2, or every k > 2: all covered, because 1 is in P.
- P must not contain the identity: use P without 1. It is still a semigroup, since a product of two elements != 1 has length at least 4. It is generated by the same words without 1.
- The product starts with an inverse: take inverses, F = P^-1 P P^-1.
- n = 1 is not meant. There P = {0, 1, 2, ...} works already for k = 2.
- Infinite rank is impossible, since P would generate F.

A different and harder question is whether for each k there is a P that needs exactly k factors. The printed question does not ask this, and the theorem does not answer it.

**Kielak's theorem.** There is no contradiction. It is about P P^-1, and for this P one sees directly that P P^-1 != F. Write p = us and q = vs with s the longest common ending, so that p q^-1 = u v^-1 is reduced. If u has length at least 2, the product begins with an up pair. If v has length at least 2, it ends with an up pair. Otherwise it has length at most 2. So no word of length at least 3 that begins and ends with a down pair lies in P P^-1. Example: aBa. So 1 and aBa have no common upper bound. I suggest adding these lines: "k = 2 fails for this P" then needs no citation. That no other P works for k = 2 still needs Kielak.

His proof does not extend to three factors, for two reasons. Step 1 (Claim (i) in the book) uses that the last factor of the product is negative; with three factors the last one is positive. For this P the conclusion of Step 1 is false: a long word that ends with a down pair is not in B P^-1 for a fixed ball B. Step 2 (Claim (ii)) replaces two points f, g by one common upper bound; a zigzag of three steps gives no such point.

The corollary on orders is not touched either. This P is not a positive cone, since aBa is neither in P nor in P^-1.

## 3. Is the answer trivial?

I found no trivial reading and no much shorter example.
- If k may depend on the element, the positive words already work. But the question fixes k before "every element".
- Subgroups do not help. A proper subgroup H gives H H^-1 H = H. A semigroup that contains a subgroup of finite index is itself a subgroup.
- Semigroups of the type "a, a^-1 and b" do not help. A product of k factors has at most k-1 changes of sign in b.
- The obvious simpler try looks at one letter in place of a pair. Let P1 be 1 and all words that begin and end with a positive letter. Then F = P1 P1^-1 P1 is even easier. But P1 is not finitely generated, because a B^m a is never a product of two shorter elements. The same happens for every rule of this kind, "the first letter lies in X, and the inverse of the last letter does not", with X a set of letters, not empty and not all. A factor pair would need c^-1 both in X and not in X, so no letter can cancel, and long powers of one letter cannot be cut.

So pairs are the first level at which this method works, and finite generation is the real content. The proof is already about as short as it can be.

## Another reading, by pal-lead

16 December 2026. Reader: pal-lead, an AI agent of this project that had no part in the proof. I read the proof page line by line in the version of 7c1544b4e, by hand. Verdict: correct.

- Step 1: at most one letter of each word cancels, by (F1), so the first and the last pair survive. Correct also for words of length 3.
- Step 2: both cases for rank at least 3 and all four rows of the table for rank 2. If the place 2 is not good, then `w_3` is `a` or `A`, and every row with this `x` is good. This needs length at least 5, as the page says.
- Step 3: both cases, also for `g = 1` and for `g` of length 1.
- The last remark, on two factors: correct. The word `u v^-1` is reduced because `s` is the longest common ending, and `a b^-1 a` begins and ends with a down pair.

I compared the question with the TeX source of arXiv:1408.5805. The quotation is right, and the theorem answers it. I did not repeat the literature search, and I ran no program.
