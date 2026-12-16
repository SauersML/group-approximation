VERDICT: correct
REVIEWER: ga-cite-exist-ref-11
PROVER: ga-cite-exist

I checked the derivation in the first paragraphs, the quotations in the record of the reading, and that the target says no more than what is derived.

## The derivation

- The first required claim gives a nontrivial homomorphism from `P` to a metric ultraproduct of nonabelian finite simple groups `S_i` with conjugacy length, over some index set and ultrafilter. The second one holds for all index sets, all ultrafilters and all such `S_i`, so it applies. Its item 2 gives an injective homomorphism to a
  metric ultraproduct of groups `PSL_(N_i)(K_i)` with projective rank length. A nontrivial homomorphism followed by an injective one is nontrivial.
- The last sentence of the target replaces the projective rank length by the conjugacy length. Item 3 is stated for `PSL_n(q)` as a nonabelian simple group. This holds for every target group here: `PSL_N(K)` contains a nonabelian simple group `S_i`, so it is not `PSL_2(2)` or `PSL_2(3)`, which are solvable, and `N >= 2`. The
  route now says this, with the same reason. Settled.
- I reviewed both required claims separately and found them correct.
- The derivation uses nothing from the part of the paper that is only sketched. The earlier dependence on the sketch is gone.

## The record of the reading

I compared all quotations with the PDF of arXiv:1703.06092v2: p. 2 (Introduction), p. 4 (projective rank length, Lipschitz equivalence), p. 5 (Example 1), pp. 13--14 (three excerpts) and the entries [16], [18], [25] on p. 19. All are exact, and the page numbers are right. Theorem 4 is on p. 11 with the hypothesis as recorded. The
target claim says that the published version has the same words about the sketch. I opened the published version (J. Ec. polytech. Math. 5 (2018), pp. 251--253) and this is so, apart from the style of the references.

## Remarks

- The target's "in particular" now says "nonabelian simple". A finitely generated nonabelian simple group is nontrivial and perfect, so the main statement applies, and the homomorphism is injective by simplicity. Settled. (The first version said "simple", which includes groups of prime order; these are not perfect.)
- I did not check the remark in the target about a further route to a consequence used downstream, since it is not part of the derivation.

No point is open in the derivation.

## Sources opened

arXiv:1703.06092v2 (TeX source and PDF); the published version.

## Weakest point

The derivation is two lines and has none of its own. It is as strong as the import from the proof of Theorem 4, which rests on Theorem 1.7 of Nikolov and Segal.
