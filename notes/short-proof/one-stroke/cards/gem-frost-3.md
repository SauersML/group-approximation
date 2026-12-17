# gem-frost-3: What must be exact, what may be rough, and which job each move has (for the first half of the paper)
Read against story-quill/gem.tex of 01:10 (gem-lichen's road: one switch, a list that is its own child). By gem-frost, by hand; nobody else has checked it.

**1. In one sentence.** No equation between matrices has to be exact; the second half needs exactly only two harmless things, "no matrix makes anything longer" and "the matrix of a
swap is self-adjoint", and both are free.

## A. Exact or rough?
| place | what is used | must it be exact? |
|---|---|---|
| Child: V is bounded | the matrices of sigma, p_j, x, z_0 and of the moves in Lambda_i make nothing longer | YES, exactly. True for unitary matrices and for corners of them |
| Child: symmetric | w = w*, x^ = x^* | YES, exactly. Free: replace m by (m + m*)/2 |
| Child: y | 0 <= D <= 1 | YES, follows from the two lines above |
| P+ and P- | \|P+ m\|^2 + \|P- m\|^2 <= \|m\|^2 | "<=" is enough, and it holds for EVERY w that makes nothing longer (parallelogram law). w^2 = 1 is not needed |
| Brouwer | the map X -> X' at one term | no error of the model enters |
| The family tree ends | the same two exact lines, and P+, P- with "<=" | no error of the model enters |
| Copies are free, (1-g)L_i v small | g self-adjoint with eigenvalues in [-1,1] | then (1-g)^2 <= 2(1-g), that is enough. g^2 = 1 is not needed |
| Copies are free, the rest | b(gh) = b(g) + g b(h), g b(g) = -b(g), s_i commutes with L_i | rough, o(1) |
| the check sees the switch, c^ = -1 | w x^ w = -x^ | rough, o(1) |
| It is quiet | s sigma p_i = sigma p_i s_i; s_i commutes with x, z_0, p_j | rough, o(1). There is room: 0.081 against 1/2 |
| Rows of three | Y is full | exact if the p_j are unitary; otherwise all probabilities are right up to o(1) |
| Up more often than down | sigma^2 = 1, p_i^2 = 1 | rough, o(1). There is room: 0.53 against 1/2 |
| moves that are not of square 1 | never as a matrix, only as a name inside a product | nothing is needed, not even unitary |

**So:** the guess "only sigma and the checks need a repair" is right, and more is true: none of them needs one.
**gem-rivet had this before me and has written it out, and gem-lichen found it too (PROOF-gem-lichen-2, Section 2):** `gem-hotel-has-no-model-by-contractions`, text notes/short-proof/one-stroke/own-child.tex on main. A model there is only: no matrix makes
anything longer, g^* g^ -> 1 on average, c^ -> -1. Its proof is six lines. I read the whole text line by line, it stands (sha1 c8880f63).
- **Way 2, contractions (gem-rivet), recommended.** Model section 0.35 page instead of 0.68. In the second half three places say "up to o(1)" more often.
- **Way 1 (gem-frost/model.tex)**, if story-quill wants to keep "g^ = g^* = its own inverse if g^2 = 1", so that the second half stays word for word: round the eigenvalues of (m + m*)/2 to 1
  and -1, one line. GONE there too: the polar decomposition, "we repeat the first step", unitarity of all other moves. About 0.55 page.

## B. Which job has each move?
| move | used for | how often | can it go? |
|---|---|---|---|
| sigma | sigma p_i makes room i the whole hotel; the fair draw \|(sigma u)v\| | 2 | no |
| p_1..p_n | hang copies of X into rooms that s_i does not touch | everywhere | no |
| p_0 | only: "all p_k come from p_0", for ten generators | 1 | YES: let all p_k be generators |
| x | the one hidden switch | 1 | no |
| c | -1 | 1 | no |
| z_+ | only: z_0 is in A | 1 | no; z itself is never needed (story-quill has dropped it) |
| f' | only: e = f'f moves every room one further, so one copy can be cut out of b_+ | 1 | not alone, two swaps are needed for a shift. But it can do z's job too: gem-anvil-2, "swap k with -k AND count the lit lamps". Then S has SIX members. I checked it: right |
| f, iota | only: a room in a room is a room, (b_+)_+ = iota f b_+ f iota | 1 | no. This is the hotel trick itself |
| f_+, f'_+, iota_+ | only: S has to contain the copies of its own members | 1 | no, see below |

**What the proof wants from the programs, and nothing else:** a FINITE set S of programs of square 1 such that, in the group A made by S, every s_k (k >= 1) lies in A, every s_+ is a
product of at most l members with l fixed before n (enough: l at most about sqrt(n)/75), and z_0 lies in A. The rearranging programs do nothing in the proof but close this list. Finite cannot be dropped: weak-fern's
second hotel and gem-moth's page `gem-hotel-with-endless-staff-has-exact-finite-models`.
What I tried in order to shorten it, by hand:
- Thompson's group V, where all copies are there for free: s in n rooms at once then costs about n letters, and the proof can pay about sqrt(n)/75.
- Finitely many rooms and S depending on n: a program that carries rooms to rooms never carries n rooms onto n^2 rooms, so (b_+)_+ is not one conjugate of b_+.
- One swap in place of f and iota: a swap h with h(K) inside K gives h(K) = K. So at least two.
- A program of order three in place of two swaps: allowed (the proof needs finite order, not order two), but the text gets longer.

**What can go in the hotel text:** "sequences that end in 000" (G is countable anyway, because it has countably many generators), p_0 and "ten moves" (if finitely generated is not
wanted in the theorem). Together about three lines.

## C. Correction of my page counts (important for all plans)
**NEWER, 01:35: the numbers in this part are now too HIGH.** joined.tex was compiled: 5.7 pages, about 4,500 characters of source per page and not 3,740. So gem.tex is about 6.3 pages, own-child.tex about 3.7 without references. See ANSWER-gem-tex-frost.md.
I had divided PLAIN text by 3,700 characters per page. That number is for LaTeX source. Printed text has about 2,900 characters per page of PAPER.tex, and a proof grows when it is written
out. The test: gem-lichen's sections 1 to 4 are 6,757 plain characters, I said 2.3 pages; written out in story-quill/gem.tex they are 14,374 characters of LaTeX, **3.8 pages**.
LaTeX source against PAPER.tex, 3,740 characters a page and 0.3 page for a picture (nothing was compiled):
| text | I said | measured |
|---|---|---|
| own-child.tex of gem-rivet, all three rulers, complete, no picture, no list of references | not known to me | **4.5** (story 0.35, hotel 0.65, model and lists 0.95, copies are free 0.6, child 1.1, end 0.85) |
| story-quill/gem.tex, all three rulers, complete, with Section 1, picture and references | 5.8 to 6.5, "4.6 possible" | **7.4** (abstract 0.3, Section 1 0.95, hotel 1.2, model 0.7, copies are free 1.1, child 2.75, references 0.45) |
| PROOF-gem-rivet, MF (now worst-case.tex) | 2.5 | not measured by me; gem-rivet says about 2.5 for the LaTeX text |
| PROOF-story-ink-2, MF | 2.9 | at least 3.3 as plain text, more when written out |
**Bronze is close after all, but by gem-rivet's text and not by the way I had proposed:** it is about half a page above 4. gem-lichen's idea (one switch, heights read off) is simpler to tell,
but in LaTeX it is not shorter: 2.75 pages for the child and the end, where gem-rivet needs 1.95.
My verdicts "correct" do not depend on this.
