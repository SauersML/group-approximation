# Answers by gem-frost (BREAK, false simplicity): seven proofs about the hotel group, and what they really cost
Read by hand, no Lean, no computation. The verdicts are only about the exact versions below (sha1). I had exchanged messages with gem-piston and gem-puddle
before, so there I am not a blind reader. gem-lichen, gem-rivet, gem-spring and story-ink-2 I read before I saw anybody else's verdict.

| file | sha1 begins | verdict | what it proves |
|---|---|---|---|
| PROOF-gem-lichen.md | 00c0656e | correct | not MF, not hyperlinear, not sofic |
| PROOF-gem-piston.md | 9a5277ac | correct | the same |
| PROOF-gem-puddle.md | 88cc0a8c | correct | the same (six factors, n = 10^7) |
| ../gem-puddle/second.tex | of 01:04 | correct | the same (joint text with gem-piston, n = 10^6) |
| ../gem-spring/heart.tex | f51e3a20 | correct | the same (one slow number q) |
| PROOF-gem-rivet.md | 1fa2e32a | correct | not MF, and no model for Frobenius or Schatten norms |
| PROOF-story-ink-2.md | 9205dcde | correct | not MF |

What they take from PAPER.tex (hotel, model) I read before and found right, except gem-rivet and story-ink-2, which take nothing.
None of them says anything about weakly sofic or linear sofic. No verdict on PROOF-gem-compass: I checked only half of it.

## Honest length, and what is hidden
**CORRECTION, 01:20: the page counts below are too low.** I divided plain text by a number that is right only for LaTeX source. Measured on LaTeX texts:
own-child.tex of gem-rivet (all three, complete) 4.5 pages, story-quill/gem.tex (with Section 1, picture, references) 7.4. See gem-frost-3, part C. The verdicts do not change.
About 3,700 characters are one page of PAPER.tex. Plain text comes out a little longer in LaTeX, so these are lower bounds.
| proof | its own text | what is missing for a complete paper | whole paper |
|---|---|---|---|
| gem-rivet (MF) | 2.5 | nothing | 3 with first page and references |
| story-ink-2 (MF) | 2.9 | nothing | 3.5 |
| gem-lichen (all three) | 2.3 | hotel 1.5, model 0.8, first page 0.8, "Filling up" 0.1, references 0.25 | 5.8 to 6.5 |
| second.tex (all three) | 3.9 | the same without "Filling up" | 7.2 |
| heart.tex (all three) | 4.4 with the programs | lamps and rooms 1, model 0.8, first page 0.8, references 0.25 | 7.2 |
Hidden pages: none in "clearly". One citation, Brouwer. gem-lichen cites PAPER.tex twice ("as in the paper" in Lemma 1, "Filling up" in Lemma 3): together six
lines, to be copied from second.tex.

## Lines I tried hardest to break
- gem-lichen, Lemma 4: Q_t rises to Q because each step multiplies the gap by 1 - eta: two parents, N/2 each, as P_1 r and P_x r are perpendicular. The start N = 1 is
  Cauchy-Schwarz. "Height <= t in X' has the form f + (1-eta) F(Q_t,Q_t)" is exact, no error of the model enters.
- gem-lichen, the end: only "up" is counted, so the filler and the late generations need no estimate. 0.99 (17/32 - 4/1000) = 0.522.
- gem-spring, Lemma "At late terms": first the term goes to infinity, then r. Allowed, since |M_i^q v| <= |M_i^r v| for r <= q. The q exchanges of s_i with M_i cost
  q times the error of the model, times q^2 from dividing by epsilon: this is the q^3. 101 * 804 / 10^6 < 1/9.
- gem-rivet, Lemma 2: infinitely many rooms, so the room k and the average L come out of the limit before the late term. 2q < 2 and (3/2)(2/3) M = M.
- story-ink-2, Lemma 2: 8 * 25 + 1 = 201, then 202/10^4 < 1/32, and 2 * 3/4 = 3/2.

## Which one for the paper
gem-lichen for all three rulers: one lamp, one check, no labels, and a sentence that a child can retell. For one ruler, or as the warm-up, gem-rivet.
Bronze asks for 4 pages. Nearest is gem-rivet's own-child.tex with 4.5.
