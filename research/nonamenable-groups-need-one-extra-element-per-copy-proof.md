---
rg: 2
id: nonamenable-groups-need-one-extra-element-per-copy-proof
kind: route
title: Hall's marriage theorem gives every uncovered element its own copy, and a set with many differences and few elements shows that this fails in amenable groups
target: nonamenable-groups-need-one-extra-element-per-copy
requires: []
---
For subsets X, Y of G let XY = {xy : x ∈ X, y ∈ Y} and X^{−1} = {x^{−1} : x ∈ X}.

(0) *For c, c′ in G, the sets cX and c′X meet exactly if c^{−1}c′ ∈ XX^{−1}.* Indeed cx = c′x′ means c^{−1}c′ = xx′^{−1}.

## 1. Nonamenable groups

Let G be nonamenable and F ⊂ G finite and not empty. By Følner's criterion there are a finite set S ⊂ G with 1 ∈ S and ε > 0 such that |AS| ≥ (1 + ε)|A| for all finite nonempty A ⊂ G. (Otherwise for all finite S, where we may add 1 to S, and all ε > 0 there is a finite nonempty A with |AS ∖ A| < ε|A|, and G is amenable. This is Følner's condition for right multiplication; it is equivalent to the one for left multiplication by A ↦ A^{−1}, and it holds for groups of any cardinality.) By induction |AS^r| ≥ (1 + ε)^r|A| for all r ≥ 1.

Let E = FF^{−1}. It is finite, 1 ∈ E and E = E^{−1}. By Zorn's lemma there is a maximal set C ⊂ G such that the sets cF, c ∈ C, are pairwise disjoint. For every y in G there is a c in C such that yF meets cF: for y ∈ C take c = y, and for y ∉ C use that C is maximal. So by (0)

(1) for every y in G there is a c in C with c ∈ yE, and so y ∈ cE.

Let U = G ∖ CF be the set of uncovered elements. Choose r with (1 + ε)^r ≥ |E|, and let S′ = S^rE. We connect u ∈ U and c ∈ C if c ∈ uS′. Every u is connected with at most |S′| elements c.

*Hall's condition.* Let A ⊂ U be finite and not empty. For every y in AS^r there is by (1) a c in C ∩ yE ⊂ C ∩ AS′. One element c serves at most |E| elements y in this way, since y ∈ cE. So

|C ∩ AS′| ≥ |AS^r| / |E| ≥ |A|.

And C ∩ AS′ is the set of all elements of C that are connected with an element of A. By Hall's marriage theorem, which holds for families of finite sets with any index set, there is an injective map ι : U → C such that ι(u) ∈ uS′ for all u.

Let Z = S′^{−1}. It is finite. If c = ι(u) for some u in U, this u is unique, and we put F_c = F ∪ {c^{−1}u}. Here c^{−1}u ∈ S′^{−1} = Z, and c^{−1}u ∉ F since u ∉ cF. For all other c in C we put F_c = F. The sets cF, c ∈ C, are disjoint and their union is CF. Every element of U = G ∖ CF is the extra element of exactly one copy. So G is the disjoint union of the sets cF_c. This proves part 1. ∎

## 2. Sets with few elements and many differences

**Lemma 1.** *Let G be amenable, let P, F ⊂ G be finite and not empty with PP^{−1} ⊂ FF^{−1}, and let k ≥ 0. If F fills G with k extra elements, then |P| ≤ |F| + k.*

*Proof.* Let m be a finitely additive probability measure on all subsets of G with m(Xg) = m(X) for all X ⊂ G and g ∈ G. (If m′ is left invariant, take m(X) = m′(X^{−1}).) Let Z, C and F_c be as in the definition. The sets cF, c ∈ C, are disjoint. So by (0) c^{−1}c′ ∉ FF^{−1} for different c, c′ in C. So c^{−1}c′ ∉ PP^{−1}, and the sets cP, c ∈ C, are disjoint. Hence the sets Cp, p ∈ P, are pairwise disjoint: cp = c′p′ implies first c = c′ and then p = p′. So |P| m(C) ≤ 1.

For z in Z ∖ F let C_z be the set of all c in C with z ∈ F_c. Every c lies in at most k of the sets C_z. So Σ_z m(C_z) ≤ k m(C). (The function Σ_z 1_{C_z} is at most k · 1_C; integrate.) Now G is the union of the finitely many sets Cf, f ∈ F, and (C_z)z, z ∈ Z ∖ F. So

1 ≤ |F| m(C) + Σ_z m(C_z) ≤ (|F| + k) m(C) ≤ (|F| + k)/|P|. ∎

**Lemma 2.** *Every group G with at least five elements has an element of infinite order or a finite subgroup with at least five elements.*

*Proof.* If G is finite, take G itself. Let G be infinite, and suppose that every element has finite order and every finite subgroup has at most four elements. So every element has order at most 4. If H is an infinite subgroup in which every finitely generated subgroup is finite, then five elements of H generate a finite subgroup with at least five elements, a contradiction. So

(2) every infinite subgroup of G has a finitely generated infinite subgroup.

Let x ≠ y be two elements of order 2. They generate a dihedral group with 2 · ord(xy) elements. This is finite, so it has at most four elements. So xy has order 2, and x and y commute. Hence the elements of order 2 together with 1 form an abelian subgroup V, which is normal in G. Every finite subset of V generates a finite group, so |V| ≤ 4.

*Case V = 1.* Then G has no elements of order 2 or 4. So all elements except 1 have order 3. Groups of exponent 3 are locally finite (Burnside), against (2).

*Case V ≠ 1.* Let v ≠ 1 be in V. The centralizer H of V in G is the kernel of the action of G on the finite group V by conjugation, so it has finite index and is infinite. It has no element h of order 3, since h and v would generate a group with six elements. So every element of H has order 1, 2 or 4, and its square is in V. So H/(H ∩ V) has exponent 2 and is abelian. Hence for a finitely generated subgroup H_0 of H the group H_0/(H_0 ∩ V) is finite, and H_0 is finite. This contradicts (2). ∎

## 3. Amenable groups

**Part 2.** Let G be amenable with at least five elements. We look for P and F as in Lemma 1 with |P| ≥ |F| + 2. Then F does not fill G with one extra element.

- *G has an element a of infinite order.* Let P = {1, a, …, a⁶} and F = {1, a, a⁴, a⁶}. The differences of 0, 1, 4, 6 are 1 = 1 − 0, 2 = 6 − 4, 3 = 4 − 1, 4 = 4 − 0, 5 = 6 − 1, 6 = 6 − 0 and their negatives, and 0. So FF^{−1} = {a^i : |i| ≤ 6} = PP^{−1}. And 7 ≥ 4 + 2.
- *G has a finite subgroup P with p ≥ 5 elements.* Let F ⊂ P be any subset with ⌊p/2⌋ + 1 elements. For g in P we have |F| + |gF| > p, so F and gF meet, and g ∈ FF^{−1}. So FF^{−1} = P = PP^{−1}. And ⌊p/2⌋ + 3 ≤ p for p ≥ 5.

By Lemma 2 one of the two cases occurs.

**Part 3.** Let k be given.

- *G has an element a of infinite order.* For r ≥ 1 let F be the set of all a^i with i in {0, 1, …, r − 1} ∪ {r, 2r, …, r²}, and P = {1, a, …, a^{r²}}. Every number e with 1 ≤ e ≤ r² can be written as jr − i with 1 ≤ j ≤ r and 0 ≤ i ≤ r − 1. So PP^{−1} ⊂ FF^{−1}. We have |F| = 2r and |P| = r² + 1, which is larger than 2r + k for large r.
- *G has finite subgroups P of arbitrarily large order p.* Take F ⊂ P as in part 2. Then |P| − |F| = p − ⌊p/2⌋ − 1 > k for large p.

By Lemma 1, F does not fill G with k extra elements. ∎

## 4. The remarks

*At most four elements.* Let |G| ≤ 4 and let F ⊂ G be not empty. If |F| ≥ |G| − 1, one copy of F, with one extra element if necessary, is all of G. If |F| = 1, F fills G without extra elements. The only other case is |G| = 4 and |F| = 2. We may replace F by f^{−1}F with f in F, so F = {1, g}. If g has order 2, F is a subgroup. If g has order 4, then G = F ∪ g²F. So F fills G without extra elements.

*Without a finite set Z.* Let G be infinite, F ⊂ G finite and not empty, and C and U as in Section 1. By (1), G = CE. So C has the same cardinality as G, and there is an injective map from U to C. As in Section 1 we get sets F_c with at most one extra element such that G is the disjoint union of the sets cF_c. But the extra elements need not lie in a finite set.

*The remark on invariant random choices.* If G is amenable, use the fixed point property. If not, take P and F as in Section 3 and the sets F_c of part 1; the count in the proof of Lemma 1, with the probability that a given element is in C in place of m(C), gives a contradiction. ∎
