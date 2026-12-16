VERDICT: correct
REVIEWER: ga-higman-ref-cycles
PROVER: ga-higman

Reviewed: `heisenberg-higman-cycles-of-length-five-are-sofic.md` and its `-proof.md`, on 2026-12-15. The theorem `long-cyclic-amalgams-are-sofic` was taken as given;
I checked only that its hypotheses hold here. No mathematical error found. One quotation had to be corrected (item 1 below); this was done, see the last section.

## What I checked

**The group is the one in the source.** I read page 19 and page 2 of arXiv:1712.07191v1 as images, because the text file loses overlines. Remark 6.9 takes `G = H = < b, c | [b,[b,c]] = [c,[b,c]] = 1 >`,
`phi : b -> a := [b,c]`. With the definition on page 2, `phi_i : B_i -> A_(i+1)`, the relations are `b_i = [b_(i+1), c_(i+1)]`, as printed in the Remark and as in our statement.
The page number is right.

**The commutator convention.** If `[b,c]` commutes with `b` and `c`, then `b^(-1) c^(-1) b c = [b^(-1), c^(-1)] = [b,c]`. The same holds starting from the other convention. So both conventions give the same relations
on `b_i, c_i` and the same element `z_i`. The parenthesis in the statement is right, in the strong sense that the group is literally the same.

**The reversal.** `G'_j = G_(-j)`, `A'_j = <b_(-j)>`, `B'_j = <z_(-j)>`. The theorem needs `phi'_j : B'_j -> A'_(j+1)`, and `A'_(j+1) = <b_(-(j+1))> = <b_(-j-1)>`, as written. The relation is `z_(-j) = b_(-j-1)`; with
`i = -j-1` we have `-j = i+1`, so `b_i = z_(i+1)`. Written out for `k = 5`: `j = 0,1,2,3,4` gives `z_0 = b_4`, `z_4 = b_3`, `z_3 = b_2`, `z_2 = b_1`, `z_1 = b_0`. These are the five relations of the statement. Without the
reversal the theorem would need a retraction of the Heisenberg group onto its centre, which does not exist, so the reversal is really needed and is used in the right direction.

**The hypotheses.** `A'_j`, `B'_j` infinite cyclic, so abelian, and `phi'_j` is an isomorphism because both elements have infinite order. `L_j = G'_j` amenable. (H1) the kernel of the identity is trivial. (H2) the identity is injective.
(H3) `rho(b) = b`. (H4) `rho(z) = 1`. One relation for each `j` suffices because the glued groups are cyclic. The conclusion of the theorem includes that each `G_i` embeds.

**The Heisenberg case.** The presentation is that of the integral unitriangular `3 x 3` matrices; `b`, `z` have infinite order; `b -> b`, `c -> 1` respects both relators and kills `z`. Nilpotent groups are amenable.

**The general statement for amenable `G`.** Nothing beyond the listed hypotheses is used. Test cases: `G = Z^2` gives the right-angled Artin group of a `k`-cycle; `G = BS(1,2)` with `b` the stable letter and `z` the base gives Higman's group `H_k`;
`G = Z wr Z` with `b` the shift is a case of Theorem 1.1 of the source. All are consistent. If `z` had finite order the gluing would not be an isomorphism; this is excluded by hypothesis.

**The extension.** On page 2 of the source, `Hig_k(G,phi) = < G, t | t^k = 1, b^t = phi(b) >` is the semidirect product of the overlined group with a cyclic group of order `k`. I re-derived it: with `G_i = t^i G t^(-i)` the relation reads
`b_i = phi(b)_(i+1)`. So `Gamma_k` is normal of index `k`. Elek and Szabó, *On sofic groups*, Theorem 1, item 3: "certain extensions: if N is normal in G, N is sofic and G/N is amenable then G is also sofic". I checked the
wording and the number in the arXiv version (math/0305352), through a page reader. There is no countability hypothesis.

**The remark on residual nilpotence.** If all `b_i` lie in the term `gamma_m` of the lower central series, then `b_i = [b_(i+1), c_(i+1)]` lies in `gamma_(m+1)`, for all `i` at once. So all `b_i` lie in every term. `b_i` is nontrivial because `G_i` embeds. Correct for `k >= 5`.

**An independent test of the presentation.** Remark 6.9 gives a homomorphism to `SL_(k+1)(Z)`. I multiplied the matrices for `2 <= k <= 8`. With `b_i -> id + e_(i,k+1)` and `c_i -> id - e_(i-1,i)` all relations `b_i = [b_(i+1), c_(i+1)]` hold, and each
Heisenberg group embeds, which confirms without the theorem that `G_i` embeds. (The source prints `c_i -> id - e_(i+1,i)`. With that formula the relation fails for `3 <= k <= 8`: the commutator is `b_(i+2)`. This is an index slip in the source. Our files do not use it.)

## Attempts to break it

* A cycle of length five needs the chain `G'_3, G'_4, G'_5` of three groups in the theorem; the statement asks `k >= 5` and claims nothing below. Correct.
* I traced the chain of two groups of the theorem for the Heisenberg group: `b` acts on the cosets of `<z>` in `G'_1` without repetition, since `<b>` meets `<z>` trivially, so the image of `<b, z'>` is `Z wr Z` as claimed there. No conflict with the nilpotent groups.
* The theorem does not say that `Gamma_k` is residually finite or residually amenable, and it should not be read that way.

## Weakest point

Everything rests on `long-cyclic-amalgams-are-sofic`. This result is a direct application of it, so an error there would remove this result too. The step done here is short and complete.

## Corrections of wording

1. **Quotation (should be fixed).** The source writes the group in the quoted sentence with an overline: it is the cyclic amalgam, not the extension. Our statement uses `Hig_k(G,phi)` without a bar for the extension, two paragraphs above, so the quotation as it stands names the wrong group.
   Proposed: "... define this group, which they write as `Hig_k(G,phi)` with an overline (here `Hbar_k(G,phi)`), and write: "We do not know whether the group `Hbar_k(G,phi)` is sofic, since Theorem 1.1 does not apply."" The mathematics is not affected: by page 2 of the source one group is
   sofic if and only if the other is, and both are treated.
2. In the first display it would help to say `Gamma_k = Hbar_k(G,phi)` in the notation of the source.
3. Proof, last paragraph: "Theorem 1" could read "Theorem 1, item 3".
4. Optional: "(the statement is the same for the other convention)" could say "(the group is the same for the other convention, because the commutator is central)".

## Literature

The answer was not found in print. Papers citing arXiv:1712.07191 according to OpenAlex (count 2) and Semantic Scholar (Helfgott and Juschenko; Horbez and Huang; Chapman and Lubotzky, *Stability of homomorphisms, coverings and cocycles II*): I searched
the text of the third, and it names the paper only in a list of candidates for nonsofic groups. The text of Horbez and Huang on disk speaks of the Higman groups as candidates and does not treat this group. Sandhu and Thom, arXiv:2610.24836 (October 2026), who report that nonsofic groups exist,
do not mention Higman groups.

Queries used (shared with the other review): (1) Monod "Variations on a theme by Higman" sofic; (2) "Soficity and variations on Higman's group" Kassabov Kuperberg Riley cited by; (3) Elek Szabó "On sofic groups" theorem amenable quotient sofic normal subgroup extension; "Sofic representations of
amenable groups" amalgamated product; (4) Higman group sofic cyclic amalgam 2026 arXiv; (5) Higman-like construction Heisenberg group center generator sofic Remark Kassabov Kuperberg Riley; (6) sofic groups Higman group Monod Kazhdan SQ-universal arXiv 2025 2026. Query (5) names the open question printed in Remark 6.9 of the
source; it does not contain the answer or the method. Further queries are listed in `r-monod.md`.

## Second look at the corrected text

On 2026-12-15 I read both files again after the corrections. **Result: correct. Items 1 to 4 are all carried out, and I found no new error.**

* The quotation now reads "We do not know whether the group `Hbar_k(G,phi)` is sofic, since Theorem 1.1 does not apply", with a note that the source has an overline in place of `bar`. I compared it with the page image of page 19 of arXiv:1712.07191v1. The words and the group are right.
* The new sentence "In the notation of Kassabov, Kuperberg and Riley this is `Hbar_k(G,phi)`, where `G = < b, c >` is the integral Heisenberg group and `phi(b) = [b,c]`" is right (page 2 and Remark 6.9), and it now comes before the Theorem uses `Hig_k(G,phi)` for the extension.
* The remark on the two commutator conventions and "Theorem 1, item 3" are right. The item number was checked in the arXiv version, not in the journal.
* The mathematical part of the proof was not changed.
