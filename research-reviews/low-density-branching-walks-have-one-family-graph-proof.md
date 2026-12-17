VERDICT: correct
REVIEWER: ref-chains
PROVER: ald-coalesce

The verdict is for the versions named first below. The claim on main differs from them in one added status line, in the wording of one credit and in one line that points to the proof. Two changes that concern only the tone (S2 and S3) are left out here.

# Referee report of ref-chains on ald-coalesce (Aldous 1.7, Problem A), 16 December 2026

## FINAL VERDICT on the corrected version, 17 December 2026: correct

    496d07e32f8ad9afd377d1064a07376169470acbac4f5d45a8b145273f4d120e  low-density-branching-walks-have-one-family-graph.md
    a2b5e30174e09677dd76235d8deef927a1335902b1771ce9946e68cc4279aae2  low-density-branching-walks-have-one-family-graph-proof.md

Both files read again completely. S1 to S6 are made and right. S1: with the coins every ordered pair carries half the weight, the sum over both orders is the entry of the table, the
events for different embeddings are disjoint, and the picture law has the same coins. S4: restricted to Z^d by the author, with a reason that holds: false links have
probability of order eps in a slice, the limit tree needs a split and a merger for the same picture, order eps^2. S2: neutral, and the added last sentence is true (1 against 2).
Not checked by me: the new credit to Shmalo for the closed form of kappa and what that paper says about Problem A (read by the author of the proof, not by me).
What follows is the report on the first version, unchanged.

---


**low-density-branching-walks-have-one-family-graph: VERDICT: correct after small changes.**
I found no gap in the argument. Needed: one sentence on labels in section 4 (S1), two passages about Aldous's page in a neutral tone
(S2, S3), a reason for one unproved remark (S4), and a more careful last section (S5). None of these touches the theorem.

    e021397b800eddcdf05767e31ccf4b2b9f06ec47178f9b8ff9ec1895505f1408  low-density-branching-walks-have-one-family-graph.md
    1ee01699f921faba26273f31f4fd7b843d04bade6d454d58816ba823a070c69f  low-density-branching-walks-have-one-family-graph-proof.md

Checked by hand, both files completely. No computer calculation.

## 1. Is the statement a fair reading of his page? Yes.

Read before the claims: cbrw.html and pages 13 to 20 of persi-ising.pdf.

| his page | the theorem |
|---|---|
| Model 1: walk, split at rate β with the daughter on an adjacent site, coalesce on meeting | the same |
| Model 2: for each edge (v,w), v occupied: w is switched off at rate 1-p, on at rate p (talk, page 16) | the same |
| Z^3, "what's important is random walk is transient" | every transient Cayley graph |
| intensity to 0, time rescaled, lineages without positions | the same, with explicit time units |
| convergence of finite dimensional distributions in time, to overlook "jitter" | balls of the family graph at finitely many times |
| "a reasonably clean proof technique that can be adapted to both models" | one proof; the models enter through four properties |
| limit: reference lineage, splits and merges both Poisson(1), side lineages recursively | the same kind of tree, but with rates 1 and 2 |

Two things are choices of the author, and the page says so: what a line is in Model 2, and the time units. The definition of a line is natural: for
isolated particles it gives what everybody would say. The one real difference from his text is the pair of rates. Problem B is not treated; said.

## 2. The rates 1 and 2, from the density alone

Per unit volume let the density be p. Forward, let a typical particle split (for good) at rate 1 and merge at rate r. Splits add p per unit time.
Each coalescence removes one particle but is a merger for two, so there are pr/2 coalescences. Stationarity: p = pr/2, so r = 2. Backward every split
is seen by its two products, every merger by its one product: rates 2 and 1. Second check, Model 1: another particle moves relative to
the given one like a walk of rate 2, which finds new sites at rate 2/G = 2γ, so mergers have rate 2γp ~ 2γβ, against γβ for lasting splits. Agrees.
Third check: the table in section 2 of the proof (K_Y, 2K_Y | 2K_Y, K_Y), by transport and reversal. Agrees.
The remark on two-sided lines is right: a forward split is met with double weight (1 -> 2), a forward merger with weight one (2). So the chosen line has
2 and 2, and in half the time unit 1 and 1, as on his page; but then its side lines have 1/2 and 1, not 1 and 1.

The constants: γ = 1/G on Z^d; κ = D(D-1)s, s = uD/(2(D-1)), (G-1)Du = 1, so κ = d/(G-1). For d = 3, G = 1.516386: κ = 5.8096, which is the quoted number.

## 3. The places I was asked to press on

**Lemma 5(b): holds.** U quiet on the whole slice is relaxed to "quiet until the first touch ς"; that only enlarges the probability, and from ς on the union is one
process. The list of what can happen is complete: (1) U has an event: Cε^2. (2) ς in the last θ/a, or the excursion ends before θ/a: Cρθ = o(1); the
second is needed so that the backward excursion starts early enough. (3) excursion too long or wide: Cε/M. (4) two particles, wrong descent: o(1).
(5) two particles that touch again: Cεδ(M). (6) an event after the excursion: Cε^2. (7) a pair at time h: o(1). (8) starting distance below M: o(1). What is left ends with two
particles (in X) or one. In the second case the backward path has its event exactly at σ: just before σ there are three particles (Model 2; two
non-neighbours can only gain a particle) or two (Model 1). Its excursion ends at s_1 ≤ ς, and no walker state lies in between: not in (ς,σ),
or the forward excursion would have ended there, and not in (s_1,ς), where there are two separate groups. So it is a reversed Y or a bad excursion
of weight ≤ 2Cε/M. The branching of a particle onto a site of the other group is an event of the mother, so it is not counted on the left side.

**Section 5: holds.** In the tree every particle below layer n that is not stopped is the bottom of exactly one piece and every particle above layer 0 the top of
exactly one, so the path between two pieces of one slice must enter a neighbouring slice. It crosses it (ℓ ≥ h) or turns at some t_e there (ℓ ≥ s + s'). At
most two walker parts per piece, one of them is long, and for fixed other parts its displacement w satisfies g w g' ∈ B(o,C), at most |B| values of w, also in a
non-commutative group. The four integrals are right; the last is ρ ∫_0^(2ah) r ψ_k(r) dr = ρ o(ah) = o(1) since ρah ≤ Cε. A birth at time s cuts a quiet walker into two by the Markov
property, so the factor Ca ds is legitimate.

**Lemma 7: holds.** Lemma 6: the density is Σ_(x ∈ ζ) ν(x)/p, variance Σν^2 (1-p)/p; correct. At most one particle is stopped per slice, since stopped particles arise only
at pieces that are not I (the sibling in Y, y in X). Its branch is conditionally a quiet walker of length ≥ ηh, restricted by g; error ≤ (gψ(aηh)/p)^(1/2), and
1/p ≤ C ah/ε, so (1.1) finishes it. Nothing above layer j hangs on this branch; what it does later is environment. The error is added over finitely many layers.

**Lemma 8(b): holds.** The first touch is made by a clean particle, and then a walker from some x ∈ ζ does it before its event (the walkers can be coupled with the environment,
because groups that have not touched are independent), or by one that is not clean. For the second the backward look is legitimate: ζ has law μ, so
the environment is stationary and reversible in the slice; given z the other sites are independent. Failure needs an event (≤ Cε), a pair at the bottom (≤ Cp), or a
touch (Lemma 4: ≤ Cp(1+ah) ≤ Cε+o(1)). The exception in Model 1 (birth on an occupied site) is real and is treated correctly: Cβph = o(1). A birth that is itself an event: p^3 h = o(1) in Model 2.

**Order of limits: holds.** For fixed r, t: limsup_(p -> 0) TV ≤ C(r,t)(1/L + ε + δ_1(M)) + C(L)(ε + δ_1(M)). C(r,t) and C(L) do not depend on ε or M: K_X ≤ Cε + o(1) with C from
Lemma 4, not from Lemma 3, and the M-dependent moments of the excursion enter only multiplied by p or ρ. The ball does not depend on L, M, ε. So p, then ε -> 0 and M -> ∞, then L.

**The rest.** Lemma 1 (both parts, Model 2 through the lazy walk that is independent of the clock), (1.1), Lemma 2, Lemma 3 (s > 0; each old line stays connected and
keeps at most one of two non-adjacent particles), (1.2), Lemma 4, Lemma 5(a),(c), the count (3.1), (4.1), K_I e^(-λ) ≥ 1-3K_Y-K_X-err, Lemma 8(a),(c), the telescoping sum, Jensen, Σ f_1 ≤ C(L)ε: all checked, correct.
The idea that lower bounds which add up to one are sharp is used correctly: Σ(Π-q)_+ controls the distance because Σq ≤ 1.

## 4. Changes

**S1 (proof, section 4; small gap).** "For different embeddings these events are disjoint" and "w(P) is the product of the factors" need labels. The two tops of a Y (seen from
below) and the two bottoms of a Λ (seen from above) are unordered. If the subtrees on them differ, an unlabelled picture has 2K_Y·..., a labelled one K_Y·.... *Repair:* "When the exploration
reaches such a pair, a fair coin decides which is the first and which the second. A picture contains these labels." Then every ordered pair has half the weight, the sum
is K_Y, the events for different embeddings are disjoint, and Π is the law of the labelled tree. An invariant rule without coins does not exist in general.

**S4 (claim, "A word on the definition").** "With this definition the theorem is false" has no proof on the proof page. It is true. Add: "Two lines touch with weight at least of order ε per slice (Lemma 5(b): already the true mergers do), and from a
touch there is a probability bounded below that the second line removes a daughter of the first and that both then go apart for ever."

**S5 (proof, section 7).** "Any other model with these four properties has the same limit" is more than is proved. The proof also uses: finite range; the activity a with ah -> ∞ and ρah of order ε; every line has a descendant and an ancestor
(used to know what descends from what in Y and Λ); two non-adjacent particles cannot become a walker state in one step. Say "We expect the same for ...", or list these.

**S6 (small).** Lines: say that nothing changes when x "makes" a site that is already occupied. "Event" is defined for one walker from its start; say that after an excursion each remaining walker starts anew. In Lemma 1 a walker may
also start from a pair (used after excursions); same proof.

## 5. Not checked
The papers cited, except his page and the talk. Shmalo's paper was not read by the author either, and the page says so; it must be read before anything goes outside. Novelty: one more web search, nothing found.

## Names and versions on main

- `low-density-branching-walks-have-one-family-graph`: sha256 `88e8d9c863489c0ebe8be9f4375cfd29e14a921845ae5ecb9fee584df4302b69`
- `low-density-branching-walks-have-one-family-graph-proof`: sha256 `a2b5e30174e09677dd76235d8deef927a1335902b1771ce9946e68cc4279aae2`
