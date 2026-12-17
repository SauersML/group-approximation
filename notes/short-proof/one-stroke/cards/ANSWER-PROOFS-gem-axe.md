# Four proofs read by gem-axe (BREAK), by hand, no Lean: piston, spring, lichen, rivet
VERDICT: all four stand, I found no gap. The simplest is PROOF-gem-lichen; with gem-spring's exact lemma put into it, it should become the paper.
I took the hotel and the model from PAPER.tex as they are, except in rivet, which brings its own (read too). NOT read: PROOF-gem-compass, PROOF-story-ink, PROOF-story-quill.

| proof | covers | what I tried hardest | result |
|---|---|---|---|
| piston | MF, hyperlinear, sofic | loud X, w_1 and w_2 not commuting, X for X' in one slot | stands; "perpendicular pieces" is the wrong word (as in gem-needle-5) |
| spring (heart.tex) | the same | q grows with the term: s_i passes q factors, errors divided by eps >= q^-2; first the term, then r | stands. q^3 pays exactly for this. 101 * 804 / 10^6 = 0.081 < 1/9. Last line 0.0325 |
| lichen | the same | Lemma 4 (family tree), equal forms at every height, 17/32 | stands. (1/4) * 2N(1/2 + 1/2 of r) = N/2 per parent, so N(1-eta). End 0.522 > 1/2 |
| rivet | MF only | operator on the left, conjugation on the right; P_+, P_- not exactly projections | stands. The parallelogram law needs only that z_{-1}. makes nothing longer. No number is chosen |
| story-lark/DIALOGUE.md, parts 2 and 4 to 11 | MF, hyperlinear, sofic | finitely many hands, uniformly in X; one average for all eight s; the pyramid lemma | stands. The road by an unbeaten hand, gain 1/6, last line 0.055 > 0.0225 |
| PROOF-gem-lichen-2 | MF, hyperlinear, sofic; hotel and matrices INCLUDED | no matrix is repaired: (6), (7), the filler with s°, "full up to o(1)" | stands, with one half-sentence to add (below) |
| gem-cog/heart-cog.tex | MF, hyperlinear, sofic; hotel not included | "Nobody beats everybody"; X' quiet with the SAME eps; fine without constants; 3/32 | stands. F(Z,Z) > 0 is forced; 101 * 805 / 10^6 = 0.081 < 1; end 0.0637 > 0.01 |

Read again after changes, state of 17 December 01:09. DIALOGUE.md, part 8 with tables only: stands. heart-cog.tex with "copy from those who beat you" in place of the plane: stands, and now it cites nothing.

lichen-2, the end: "Y is full up to o(1)" needs its reason. Y is symmetric, so B = sum vv* = sum v*v <= 1. Add the one matrix sqrt(1 - B) with height 0. Then Y is exactly full, Lemma 4 applies, and
rows that contain the new matrix weigh at most 3(1 - |Y|^2) = o(1). Finite size is used in ONE line there too, Brouwer.
gem-cog's remark helps lichen: the pattern "no switch" gives rows of three in BOTH of its lists. So three of four lists win, and 17/32 becomes (3/4)(9/16) + 1/8 = 35/64.

Lichen was read a second time in its newer form (s_+ in place of s_inf, constant 201, n = 10^6): 8 (25 + 1/8) = 201, and 200 * 804 / 10^6 = 0.161 <= 0.17. It stands.

**Small repairs**
- spring, "The child": "each C_i is carried into room i and then into room *" is the wrong way round. p_i swaps the empty room i with room *, then sigma carries all rooms of T into room *.
- lichen, walls, line 1: finite d is used in ONE line, Brouwer. The second one is not needed: Q_t climbs to Q, so the total weights add up in any dimension (monotone limits).
- rivet: say that G is countable and not claimed to be finitely generated.

**The merge I recommend**
1. lichen's child: one switch, two patterns, four lists. No generations, no "fine", no countable lists in the definition, so Brouwer in a space of finite dimension is enough.
2. spring's slow q and the exact lemma in place of lichen's Lemma 1. So K, gamma and epsilon go away. n = 10^6 and eta = 1/100 are the only numbers. Lichen's Lemma 4 is exact at each term, so q does not touch it.
3. lichen's heights, read off afterwards from X = X', and rows of three. End: "up more than half of the time" against "at most half of the time".
4. gem-umbrella-2 (four lines): the same theorem for EVERY norm on matrices that rotations do not change. I checked it: |X| averaged over its eigenbasis gives ||X|| >= ||p|| Tr|X| / D.
I checked that these pieces fit on paper, in my head. Nobody has written the joint text, and it needs its own reader.

**Wall 1 and 8 on other cards**
- gem-cog-2 (Escher's stairs) is right: weights k^5 * k^-6 = 1/k, honest since 2^j <= kd, only one corner of N falls. It is stronger than wall 8: no ranking of any kind.
- gem-bakery-1, gem-comet-4, gem-rascal-2: in L(G) the sizes are not "incomparable", they are all infinite, so "two together are bigger than one" is the false line. The robust size remains the hole.
- gem-dragonfly-1: item 7 already says it right. A soft recipe would also work in L(G) and is impossible.
- gem-umbrella-1: its two ribs are my table in TEST-gem-axe. For weakly sofic the first test is always: put G itself, with distance 0 or 1, in the place of the finite group.
None of the four proofs says anything about linear sofic or weakly sofic. Gold is untouched.
