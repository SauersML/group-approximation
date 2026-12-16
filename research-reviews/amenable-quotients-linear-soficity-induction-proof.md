VERDICT: correct
REVIEWER: ga-inclusions-ref-5
PROVER: ga-inclusions

This is the second version of the review. It covers the files with the checksums below; the new claim file replaces `c1a3e047...`. The verdict is about B-claim.md and B-proof.md. My opinion on the two pages about the published theorem is in its own section.

## Files read (shasum, SHA-1)

- B-claim.md `8bc45dc1c53723886e8107918812c9905cc3d481`
- B-proof.md `41a31d9e50fc66f336722fca8a244ac57af3851f` (unchanged)
- A-claim.md `02ad60f3bb02d51cf45b961211847ec626f9620f` (its part 2 is used here; I checked it in a separate review and found it correct)
- claim-n2.md `69ea6366e887a7c79d07771a891a69dadd9103f9`
- route-n2.md `913393c5ab3a643802b9e8ad3f5d7218379b75b5`
- Text of arXiv:2004.05735v4 `a9b8a619f8f51fb5dfa24dd75a792ba07be80f62`
- Text of arXiv:1212.6780v1 `498eb2eb363f419519cc7a3944cc5b5f42d56992`
- Text of arXiv:1309.7830 `1b1689f9ac8982bbbd07de6bf99db7a43c5b147c`
- Text of arXiv:2608.06222v3 `bf34ae5640d22910dca273ec364337c8419dc90f` (my own extraction; introduction and Theorems A and E only)

In B-claim.md only the credit paragraph changed: I undid the change and got the old checksum back. No step of the proof needs a change.

## What was checked, and how

By hand, line by line.

- **Cocycle.** `p(c(g, b)) = (p(g) b)^(-1) p(g) b = 1`, so `c(g, b)` is in `N`. In `c(g, p(h) b) c(h, b)` the factors `s(p(h) b)` and `s(p(h) b)^(-1)` cancel, which gives (1). No normalization of `s` is needed.
- **The set B.** This is the Folner condition for left translation by the finite set `p(E)` together with `p(E) p(E)`. It holds for every discrete amenable group, countable or not. If `A` is finite, `B = A` works, with no bad elements. If `A` is trivial, `B` is one point and the construction gives back `phi`, conjugated by `s(1)`.
- **The permutation `sigma_a`.** `b -> ab` is injective where it is defined, and an injective partial map of a finite set extends to a permutation. `sigma_1` is the identity because `1 b = b` is always in `B`.
- **The set F.** It is finite. It contains `x = c(g, p(h) b)` when `p(h) b` is in `B`, and `y = c(h, b)`. Only these two must be in `F`; the product `xy` need not be, since `phi` is defined on all of `N`.
- **Order of choices.** First `E` and `eps`, then `B`, then `F`, then `n` and `phi`. So `phi` may depend on `B`, and this is what the proof does.
- **Bad elements.** `b` is bad if `p(h) b` or `p(gh) b` is outside `B`. Both `p(h)` and `p(gh) = p(g) p(h)` are among the translations controlled, so there are at most `2 eps |B|` bad elements. For good `b` the formula for `Phi(g) Phi(h) - Phi(gh)` on `V_b` is right; it uses `sigma_(p(g))(p(h) b) = p(gh) b`. The total `eps |B| n + 2 eps |B| n = 3 eps |B| n` is right, because the rank of a map is at most the sum of the ranks of its restrictions to the summands of the source.
- **Separation when `p(g) = 1`.** `Phi(g)` is block diagonal. The entries `s(b)^(-1) g s(b)` are nontrivial and lie in `F`, so each block contributes at least `(1/2 - eps) n >= n/4`.
- **Separation when `p(g) != 1`.** If `ab` is in `B` then `ab != b`, so at least `(1 - eps) |B|` points are moved. In a cycle of length `r >= 2`, every second element gives `floor(r/2)` points whose images are not chosen, also for odd `r`; and `floor(r/2) >= r/3`, with equality at `r = 3`. The component of `(Phi(g) - 1) v` in the blocks over `sigma_a(T)` is `Phi(g) v`, because `v` lives over `T`, which is disjoint from `sigma_a(T)`. So the map is injective there. With `eps < 1/4` one gets `(1 - eps)/3 > 1/4`.
- **Does the constant depend on B?** No. `delta_g = 1/4` depends on neither `B`, `E`, `eps` nor `n`. This is where part 2 of the required claim is needed: with the bare definition the bound would be the smallest `delta_x` over the conjugates `x = s(b)^(-1) g s(b)`, which could tend to 0 as `B` grows.
- **Conclusion.** Given a target error `eps'`, use `eps` below `eps'/3` and below `1/4`. This is the definition of K-linear sofic for `G`.
- **The field.** It enters only through part 2 of the required claim, so nothing changes in characteristic 2, over finite fields, or over fields that are not algebraically closed.
- **Edge cases.** `N` trivial: `phi = 1`, and the second separation case does all the work. `E = {1}`: nothing to separate. `gh = 1`: covered by the general count, no special case is needed.

A small computer test with exact arithmetic over the field of 2 elements: `G` the integer Heisenberg group, `N` its normal subgroup `Z^2`, `A = Z`, `B = {0, ..., 7}`, `phi` the shifts on `(Z/5)^2`. The conjugation action is not trivial, and `B` is not invariant.
- Identity (1) held in 2000 random cases.
- For the identity and four further elements the worst multiplicativity defect was `0.1`; the bound `3 eps` is `0.75`, with `eps = 0.25` at the edge of the allowed range.
- The four separations lay between `0.8` and `0.975`, above `1/4`.

## Credit against the sources

- "For countable groups over `C` it is Arzhantseva--Paunescu, Theorem 9.3": correct.
- "Stolz, Theorem 5.3, states it over every field; for the proof he refers to theirs": correct. He writes that the proof of Theorem 9.3 "can be easily generalized" and gives no proof of his own.
- "The proof here follows the same plan": correct.
- Optional: Brude and Sasyk, arXiv:2004.05735, Corollary 1.2, also state the result, with linear soficity defined over "a field K". The node on their theorem is named in `distinct_from`, but the credit does not mention them.
- A recent preprint by Alekseev and Bradford, arXiv:2601.18742, credits the same two papers for this result. It also reports, citing Needham, a gap in Stolz's Theorem 5.6 on free products. That theorem is not used here, and I saw nothing that touches Theorem 5.3 or Theorem 3.13.
- The proof is the usual induction, as the text says. The uniform constant `1/8` of Stolz's Theorem 3.13 would be enough for the same argument with a smaller `delta_g`, so the constant `1/2` is convenient but not essential.

## The pages claim-n2.md and route-n2.md

**The question about the constant.** The answer is yes on every count.
- Brude and Sasyk define linear sofic with invertible matrices over "a field K" (Examples 2.3(3)). Right after that they replace the weight function by the uniform bound `1/4 - eps`, and the only source they give is Arzhantseva--Paunescu, Proposition 5.13. They use it in the proof of Theorem 1.1(3).
- Proposition 5.13 is about maps into `GL_n(C)`, and Section 5 of that paper, which proves it, works over `C` throughout. So "stated and proved over `C` only" is right for this proposition. (Section 6 of the same paper then moves approximations to algebraic numbers and to the rationals. So the restriction concerns the proposition and not every field of characteristic zero in that paper. The text says only the former.)
- The constant is needed. Their Remark 3.2(2) says that with a mere weight function the argument would not be enough. The rest of their linear part (Lemma 4.3) works over every field. So over a general field the source of the constant is the only point where their proof depends on `C`.

**Does the replacement do what the route says?** Yes.
- The new required node is the linear clause itself: any field `K`, any extension with amenable quotient, no countability or finiteness assumption.
- The two definitions agree. Brude and Sasyk ask for `phi(1) = 1`, a strict bound `< eps`, and a weight function. The definition used here has none of the first two, but part 2 of the separation claim supplies `phi(1) = 1` and a constant weight, and `eps/2` gives the strict bound.
- There is no circle: the new node needs only the separation claim, and that one needs nothing.
- The new node covers `C` as well. So the linear clause could rest on it for every field, without a case distinction. This is optional.

**Sentences checked.**
- Title, authors, journal, volume, pages, DOI and version v4 of Brude and Sasyk: they agree with the arXiv record.
- Theorem 1.1, Corollary 1.2 and the use of Kaloujnine--Krasner: described correctly. All four classes pass to subgroups. "No finite generation, splitting, residual finiteness, or hypothesis on the extension action is imposed": correct.
- "The other three clauses rest on Brude and Sasyk as before": correct; the constant for linear soficity is not used in them.

**One sentence I would change** (claim-n2.md, "The direction of the hypothesis is essential"). It says that an amenable normal subgroup with merely sofic quotient "does not suffice", right after a list of four properties taken independently. The source is Kun and Thom, *Nonsofic wreath products of residually finite groups*, arXiv:2608.06222, Theorems A and E. It gives extensions with abelian kernel, a direct sum of copies of `Z/2`, and residually finite quotient that are not **sofic**. I found nothing in that paper about whether these groups are hyperlinear, linear sofic or weakly sofic. So the example settles the direction for soficity only. Suggested: "does not suffice for soficity". This sentence was there before the correction and has nothing to do with the linear clause.

**Loose wording, optional** (route-n2.md). "Its proof is equivalent to Theorem 1.1 plus the Kaloujnine--Krasner embedding": the authors say that the two statements are equivalent, not the proofs. Suggested: "It follows from Theorem 1.1 by the Kaloujnine--Krasner embedding".

**Not checked.** The nodes named in `distinct_from` of claim-n2.md, the dates of earlier checks, and the full proof of Brude and Sasyk for the three other classes.

## The distinct_from line of B-claim.md

In my first review I could not check it. It is right as a sentence about the published theorem: its linear part rests on a constant proved over `C` only. Since the correction, the node named there rests on the present claim for other fields, so "whose published proof takes the linear part from a constant proved over the complex numbers only" would be more exact. Optional.

## Searches

The queries for the separation constant are listed in the review of the required claim. For this version I added two:
1. Brude Sasyk "Metric approximations of unrestricted wreath products when the acting group is amenable" Communications in Algebra 50 2022
2. Kun Thom non-sofic groups wreath products residually finite property (T)

## Weakest point

The step that carries the proof is the uniform bound for all conjugates `s(b)^(-1) g s(b)`. It rests entirely on part 2 of the required claim, so this result stands or falls with it. The same now holds for the linear clause of the published theorem over fields other than `C`.
