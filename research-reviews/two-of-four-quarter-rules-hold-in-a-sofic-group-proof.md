VERDICT: correct after small repairs
REVIEWER: a fresh AI agent (ac9e5bccc11517610), started by ga-questions for this review only
PROVER: ga-questions

**About this file.** The report below was handed in on 2026-12-16 at 10:09 UTC, before the page was landed (5d03951fa). It was put on main later the same day, when ga-editor noticed that it was missing. It is word for word, except that the path of a local folder and one sentence about shell commands are left out. In it, `claim.md` and `proof.md` are the claim and the proof, `crit.md` is `swaps-of-halves-that-determine-brin-2v`, and `note.md` is `notes/new-branches/the-smallest-table.md`. The reviewer's three scripts are not on main.

**After the review** (written by the prover). The four repairs were made, and also the wording changes under "Precision and taste", except the optional one. The reviewer did not read the repaired text again. Added after the review and read by nobody else: the paragraph "Three quarters: what we know" of the claim page, which says so, and the program `three_quarter_rules_with_a_twist.py`.

## The report

**Verdict: correct after small repairs.** I found no error in the proof. The repairs concern three sentences on the claim page and the program's docstring.

## Answers to the six questions

**1. Lemma 1 holds.**
- Both maps are bijections of `A` and preserve the measure exactly. (1.1) is right at `k = K`, since `1^K 0*` goes to `1^K 0 0*`.
- `B` remembers the stop, because `k(mu B) = k(mu)`. Nothing is asked of the stop of the `T` half; after a new pairing the `B` partner alone decides.
- I also checked the measure in exact fractions: 30,720 pairs of patterns on finitely many points, stop at most 3, no deviation.

**2. Lemma 2 holds.**
- (R2) is complete. Both exclusions "it would have depth 2" are right, and so are halves of different directions in different cells and bricks in one cell.
- (R4) is right at every step for `LB` and `LT`. The words are palindromes, so the reading order does not matter.

**3. Section 3 holds.** `v(g, M)` is well defined, because a marking is determined by its two halves, and it lies in `V_1`. Lemma 3 is true for pairs.

**4. Section 4 holds.**
- The page is quoted correctly: depth, `D >= 10R`, direction of composition, and the range `D - 2R`.
- `R = k_0 + 7` is safe: prefixes of length `k_0 + 6` suffice, and I saw marks used only up to length `k_0 + 5`.
- `78R - 4Rt` is right and not sharp (`80R - 2Rt` also holds). `60R <= 80R` covers products of six.
- `Phi(g)` is a permutation, and the counts `6 eps`, `2 eps` and `8 eps` are right.

**5. The conclusion follows, and I found no contradiction.**
- All `[a b]` have distance 1 from the identity in the ultraproduct.
- There is no conflict with the four-rule theorem: in my pointer-state runs `RB` and `RT` failed in every state whose first point is not marked.
- The cheap-copy criterion does not apply as it stands. Infinitely many copies of `V` are cheap here, but the criterion needs copies of a group that contains both directions.
- For three rules I found neither a proof nor a contradiction.

**6. The claim page needs the repairs below.** The changed paragraphs in `crit.md` and `note.md` are true.

## Errors to repair

1. **`claim.md`, "The idea".** "The map `B` leaves the points of this line where they are" is false beyond the stop: `B_2(111000...) = 1101000...`.
   - Repair: "The map `B` leaves the points of this line, up to and including the first marked one, where they are, so ..."

2. **`claim.md`, "What it means for the search for small tables".** "This cannot be done" claims too much. A table can also keep other words apart, and the theorem says only that the swaps are not 1.
   - Repair: "(R1) to (R3) and only two quarter rules are not enough for this: in the sofic group of the theorem they hold and no swap is trivial. We do not exclude a table that also forces other words to be different."

3. **`claim.md`, "Check by program", and line 9 of the program ("every rule").** Not all rules are tested. (R2) has 94,617 instances. Part 1 draws 30 percent in each of three rounds, about two thirds in total; part 2 draws about 1 percent (905 in my run).
   - Repair: "The program tests (R1), (R3) and (R4) for all cells, and (R2) on a random sample of its instances (about two thirds for markings, one percent for pointer states)".
   - Repair in the docstring: "Checked: all kinds of rules, (R2) on a random sample".

4. **Program, line 10.** The docstring says `python3 two_quarters.py`; it should say `python3 two_neighbouring_quarters.py`.

## Precision and taste

- **`proof.md`, last paragraph.** "which fails" is true only if `0*` is not marked; if it is marked, `B` and `R` agree on `mu R`. Add "if `0*` is not marked". The part from "More generally" on is a heuristic and should be called one.
- **`proof.md`, Remark.** "Part 1 uses only" should be "Part 1 of Lemma 2 uses only".
- **`claim.md`, "The idea".**
  - "Without error" is true for markings only. Add that the permutations have a small set of bad states.
  - "Bijection from markings" holds for almost all markings, namely on `A`.
- **`claim.md`, "What was known".** The last sentence takes back its own exception. Simpler: "The proof does not need the preprint; that `V` is sofic is also proved in `subexponential-activity-rn-groups-are-sofic`."
- **`claim.md`, plain words.** "as exactly as we like" should be "as closely as we like".
- **Optional.** The swaps also seem to be pairwise different in the limit. Coincidences in my test fell roughly like `1/q`. This is numerical, not proved.

## My own tests

They share no code with the given program, which also ran without a failure of the claimed rules.

- **Lemma 3:** all 94,617 instances of (R2) and all of (R1), (R3) and (R4), at mark rates 1/2 and 1/5. There was no failure of (R1) to (R3), and none of `LB` or `LT` when the first point is not marked.
- **Section 4:** definition (2.1) of the quoted page applied to all nodes shorter than `R = 9`, in 400 good runs. The rules held, (4.4) never failed, and every step moved the state.

The scripts are `a.py`, `b.py` and `c.py` in [a local folder]. I changed none of the given files.
