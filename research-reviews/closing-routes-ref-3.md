VERDICT: correct
REVIEWER: ga-cite-exist-ref-3
PROVER: ga-cite-exist

**Result.** All nine routes prove their targets, all eleven refutations are real contradictions, and the eight reworded targets say the same as before. This review describes the present texts (second reading, 2026-12-15). One cosmetic point is left, in two files.

**How I checked.** I read each target and each required claim in full, compared group, field, parameters and definitions, and redid each deduction. I used the required claims as stated and did not re-prove them. For the second reading I compared each file in `edit/` with its file in `base/` line by line, and the eight `base/` targets with the index. The only changes are the `refuted_by` entries, the first paragraphs, and the reworded opening sentences named below.

**What everything rests on.** Every item rests on `kazhdan-commutants-are-internal` through claims already marked established in the graph. For B1.1 this holds with the present text of `infranormal-doubles-not-hyperlinear-citation`, which derives Corollary C of arXiv:2609.37761v2 from the normalization claim; the earlier text cited the corollary directly. If internality failed, all twenty items would lose their support together.

## B1. Routes and their closed targets

**B1.1 kt-q2-double-not-hyperlinear-via-published-thm: correct.** The target is all r, d >= 3 with q = 2. Theorem E gives property (T), infranormality and non-normality for exactly these pairs, and the required claim then applies. Only Theorem E is used from `kun-thom-nonsofic-wreath`, not the wreath. Fixed: the text now says "from the preprint", and says that the two routes are not independent because both rest on internality. That is true.

**B1.2 leavitt-bad-character-from-nonhyperlinearity: correct.** Same group `L_(F_2)(1,2)^x`. In `L(H)` distinct group elements have 2-norm distance sqrt(2), so a trace-preserving embedding would make H hyperlinear. Target: "Construct a character" became "there is a character". Nothing is lost, since the witness, the regular character, is named in the first paragraph.

**B1.3 leavitt-no-factorial-model-from-nonhyperlinearity: correct.** The target excludes models with regular trace whose commutant is a factor. The route excludes all models with regular trace, and the first paragraph of the target says so. Statement unchanged.

**B1.4 leavitt-factorial-model-implication-is-vacuous: correct.** The target is "if H is hyperlinear, then ...", and the hypothesis is false. The target now says "True vacuously" and "not a positive result on factorial commutants". Statement unchanged.

**B1.5 leavitt-24k-gap-from-nonhyperlinearity: correct, existence only.** By (LK4), not hyperlinear means `Delta_m > 0` for some m, and `Delta_m` is the infimum over all k and U of the quantity in the target. Target: "exhibit m and eta" became "there are m and eta", and the first paragraph says that no explicit m or eta is known from this. The inequality and its quantifiers are unchanged. The title was always an existence statement.

**B1.6 nonce-twisted-factor-from-trivial-cocycle: correct.** `omega = 1` is allowed by the target. The factor part is also right. A finite conjugacy class gives a centralizer of finite index. Its normal core has finite index and is not trivial because the group is infinite, so by simplicity it is the whole group, and the element is central. The center of an infinite simple group is trivial. The first paragraph of the target is true. Statement unchanged.

**B1.7 group-standard-form-witness-from-fp-leavitt: correct, existence only.** (E2) of `standard-form-qa-witness-iff-nonhyperlinear-group` is (GSQ1) for some finitely presented group. Target: "Find a finitely presented group" became "there are a finitely presented group", with the same data and the same (GSQ1). The first paragraph says in bold that no explicit witness is given and that the question for a prescribed host stays open. Both are true. This is the reading of the target that the title and the equivalence claim already had. Extra trust: finite presentation of the Leavitt unit group is imported from arXiv:2609.08428, and the graph says that its proof was not reviewed.

**B1.8 actor-liftable-masa-from-internality: correct.** Checked line by line. A maximal abelian *-subalgebra `C_n` of `A_n` contains the unit and is spanned by a finite partition of unity. Averaging over `U(C_n)` stays in `A_n` and lands in the commutant of `C_n` in `A_n`, which is `C_n`. The estimate by the largest commutator is right, and the choice of `u_n` shows that it tends to 0. So C is maximal abelian in Q and has the form that the target asks for. (H1) and the trace condition are not used, and the target now says that (H1) is not needed. G is finitely generated because it is Kazhdan. Statement unchanged.

**B1.9 kt-actor-exactification-is-vacuous: correct.** The target fixes a Theorem E pair without fixing q, r, d. `kun-thom-wreath-family-is-not-hyperlinear` covers every prime power q and all r, d >= 3, so no parameter is left out. Canonical microstates would give an injective homomorphism into the unitary group of a tracial matrix ultraproduct. The target now says "True vacuously" and that nothing follows on flexible stability of G. Statement unchanged.

**Evidence count.** Each closed target except `actor-commutant-has-liftable-masa-in-every-model` is used by an older route towards nonhyperlinearity or HS stability (for example `nonhyperlinear-from-binary-leavitt-bad-character`). Those routes may now count as established. They add no evidence, because the targets were closed by nonhyperlinearity.

## B2. Refutation edits

The first four items now say why the refuting claim applies: G is Kazhdan, hence finitely generated, hence generated by Gamma and finitely many compressors. This is right.

**B2.1 kt-subgroup-is-a-ce-commutation-stabilizer: contradiction is real.** q = 2, all r, d >= 3, any trace, sigma not necessarily injective. The refuting claim has no trace or injectivity condition, so it applies. It gives that each `x_i` commutes with every `sigma(g Gamma g^(-1))`, and (KCS1) then makes Gamma normal.

**B2.2 bare-relative-wall-exists: contradiction is real.** `v` commutes with `pi(t^(-1) Gamma t)`, which contains `pi(h)`. This is the negation of the requirement on v.

**B2.3 kun-thom-clifford-relative-wall: contradiction is real.** `C_h = C`, so the anticommutator is 2, not 0. Fixed: the paragraph now says that the statement does not define h and gives its meaning, `h = t^(-1) gamma t`. This agrees with `bare-relative-wall-exists` and `kun-thom-clifford-radical-phase`. The argument needs this h; it does not work for an arbitrary element of G.

**B2.4 kun-thom-clifford-crossed-product-ce: contradiction is real.** The generator at the coset Gamma commutes with Gamma, so all its translates do. Distinct cosets have distinct generators, so Gamma fixes every coset and is normal.

**B2.5 wreath-amenable-near-representation: contradiction is real.** The criterion is an equivalence, and W is the wreath candidate pinned in `wreath-not-sofic`, which is the family of the refuting claim.

**B2.6 fiber-masa-free-cocycle: contradiction is real.** The claim asks for a hyperlinear model of the same W with one more property. No hyperlinear model exists.

**B2.7 leavitt-24k-feasibility-vanishes: contradiction is real.** Same `Delta_m`, same group, by the equivalence (LK4).

**B2.8 leavitt-steinberg-hs-unstable: contradiction is real.** Same group `St_5(L_(F_2)(1,2))`, same normalized metric. The refuting claim is stability in the strict same-dimension sense, and it is established from nonhyperlinearity of the unit group through `leavitt-hs-stable-from-heat-rounding`, as the edit says.

**B2.9 fournier-facio-group-hyperlinear: contradiction is real.** Same group G, by the equivalence `fournier-facio-hyperlinear-iff-singular-near`. All three inputs of the route named in the edit are marked established.

**B2.10 fournier-facio-purely-singular-free-near-representation: contradiction is real.** The refuting claim is the exact negation.

**B2.11 reduced-amalgam-canonical-trace-is-mf: contradiction is real.** Same D: q = 2, all r, d >= 3. Fixed: the step for maps that are not unital is now written. The image of 1 in the ultraproduct is a projection of trace 1, so it is 1, and the images of group elements are unitaries. Their traces are 0 for g != 1, so the homomorphism is injective.

## What is left (cosmetic)

The new closing sentence, "The text below and the comparison lines above were written while ...", covers the stale `distinct_from` lines, as I had asked. Two files have no `distinct_from` lines, so "the comparison lines above" refers to nothing there: `kun-thom-clifford-crossed-product-ce` and `non-ce-twisted-group-factor-exists`. Drop those words in these two.

**Weakest point.** The shared dependence on internality of Kazhdan commutants, which rests on unrefereed manuscripts. Alekseev and Thom rewrote Liu's proof and take responsibility for it, but I know of no journal referee's report.
