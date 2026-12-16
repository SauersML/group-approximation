VERDICT: correct
REVIEWER: ga-cite-exist-ref-4
PROVER: ga-cite-exist

This describes the texts as edited on 2026-12-15. The route itself has not changed; the target has. The deduction is correct, given its two required claims. Condition (b) now has a
route, which I also checked. It is correct, given a theorem from a preprint that is not refereed.

## What I checked

**Logic.** Item 4 of `root-splits-into-large-and-fixed-characteristic-witnesses` says: root iff (a) and (b). If (b) is true, root iff (a). Nothing else is used. The direction "item 1 implies
item 2" does not need (b). Only "item 2 implies item 1" rests on the preprint.

**Definitions, compared across the files.**
- *Large characteristic.* The base file, the page `non-large-characteristic-linear-sofic-group-exists` (read on main) and item 2 of the target use the same formula
  `prod_omega GL_(n_i)(F_(q_i)) / N_omega` and the same condition `char F_(q_i) -> infinity` along `omega`. The base file now says what the condition means.
- *Condition (a).* "Some countable `H` is not in `L_inf`" there, "some countable group embeds in no ..." here. Same.
- *Condition (b).* "Some countable `G` is not `F_p`-linear sofic for any prime `p`", with definitions in the base file. Same as "in no `L_p`".
- *Item 1.* "Some countable group is not weakly sofic", word for word the content of `non-weakly-sofic-group-exists` and of item 1 of the required equivalence.

**The route for condition (b), `not-linear-sofic-in-any-char-p-via-direct-finiteness`.** Correct, given its two inputs.
- The groups `G_p` are finitely presented, hence countable, and so is their free product.
- If `G` is linear sofic over a field `K` of characteristic `p`, so is the subgroup `G_p`, and then `K[G_p]` is stably finite by `linear-sofic-group-algebra-is-stably-finite`, which is stated
  for every field. `F_p[G_p]` is a unital subring of `K[G_p]`, so `ab = 1 != ba` is a contradiction.
- The passage from varying finite fields to one field is right: all finite fields of characteristic `p` embed in an algebraic closure `K` of `F_p`, and rank does not change. So an embedding in the sense
  of `L_p` gives an embedding over `K`.
- The quotation of Corollary 7.13(c) agrees with the text of arXiv:2611.04599. I read that corollary with its proof, which is the same argument for one prime.
- The page of condition (b) also records that such pairs `a, b` cannot have supports of bounded size for infinitely many `p`. This is no conflict: the preprint says after its Proposition 8.3
  that its Theorem C does not provide supports bounded independently of `p`.
- I did not check the proof of the main theorem of the preprint. `direct-finiteness-fails-in-every-positive-char-citation` has its own review, which I read and did not repeat.

**The new paragraphs.**
- Target, "What it rests on": true. The page of `non-weakly-sofic-iff-non-finite-field-linear-sofic-group` says "unreviewed".
- `group-not-linear-sofic-in-any-positive-characteristic-exists`, first paragraph: true, and it states the condition on the preprint.
- `non-weakly-sofic-group-exists`, "What is left": true under the same conditions, but it does not name them (see below).

## Issues from the first round

1. Condition (b) marked OPEN: **fixed.** It has a route, and its page says what the route rests on.
2. "Some group" in item 1: **fixed.**
3. Notation in item 2: **fixed**, by a pointer.
4. Title of condition (b) broader than its body: **no longer an issue.** The route proves the title too.
5. Pages that I did not have: **done.** I have now read both, and their wording agrees with items 1 and 2.

## Still open

1. **`non-weakly-sofic-group-exists`, "What is left". Minor to moderate, since this is the root page.** It says "now holds iff" and "are settled" without a condition. Add: "This rests on a preprint
   (Mghirbi--Douglas) and on an equivalence that has not been reviewed independently; see that page."
2. **Same page, "Characteristic split", *Assembly*. Moderate.** "The witness is the free product" is not proved for this claim: the free product is only shown to be not linear sofic over finite
   fields. The route `non-weakly-sofic-via-large-and-fixed-characteristic-witnesses` on main has the same wrong step. Details and replacement texts are in my review of the base claim. The present
   route does not use either sentence.
3. **Target, `distinct_from`. Trivial.** "Since the second is now a theorem" could say "by a preprint".

## Weakest point

The main theorem of the preprint, for "item 2 implies item 1"; for odd `p` its review names the random-graph estimates as the weakest part. For both directions, the equivalence
`non-weakly-sofic-iff-non-finite-field-linear-sofic-group`, which is marked as unreviewed.
