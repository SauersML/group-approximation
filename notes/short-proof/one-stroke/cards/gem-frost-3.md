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

**So:** the guess "only sigma and the checks need a repair" is right, and more is true: none of them needs one. Two ways to use it:
- **Way 1 (recommended, written out in gem-frost/model.tex).** Keep "g^ = g^* = its own inverse if g^2 = 1", so the second half stays as it is. It costs one line: round the eigenvalues of
  (m + m*)/2 to 1 and -1. GONE: the polar decomposition, "we repeat the first step", unitarity of all other moves.
- **Way 2 (shortest).** A model has only "no g^ makes anything longer, g^ = g^* if g^2 = 1, c^ = -1". Then even that line goes, but in the second half "Y is full" and "changes no inner
  products" are true only up to o(1), and this must be said in three places.

**How much does it save? Little.** The section is 0.58 page now. Way 1 makes it simpler (one theorem less), but hardly shorter. Way 2 saves about 0.2 page.

## B. Which job has each move?
| move | used for | how often | can it go? |
|---|---|---|---|
| sigma | sigma p_i makes room i the whole hotel; the fair draw \|(sigma u)v\| | 2 | no |
| p_1..p_n | hang copies of X into rooms that s_i does not touch | everywhere | no |
| p_0 | only: "all p_k come from p_0", for ten generators | 1 | YES: let all p_k be generators |
| x | the one hidden switch | 1 | no |
| c | -1 | 1 | no |
| z_+ | only: z_0 is in A | 1 | no; z itself is never needed (story-quill has dropped it) |
| f' | only: e = f'f moves every room one further, so one copy can be cut out of b_+ | 1 | I found no way. Two swaps are needed for a shift |
| f, iota | only: a room in a room is a room, (b_+)_+ = iota f b_+ f iota | 1 | no. This is the hotel trick itself |
| f_+, f'_+, iota_+ | only: S has to contain the copies of its own members | 1 | no, see below |

**What the proof wants from the programs, and nothing else:** a FINITE set S of programs of square 1 such that, in the group A made by S, every s_k (k >= 1) lies in A, every s_+ is a
product of at most l members with l fixed before n, and z_0 lies in A. The rearranging programs do nothing in the proof but close this list. Finite cannot be dropped: weak-fern's
second hotel and gem-moth's page `gem-hotel-with-endless-staff-has-exact-finite-models`.
What I tried in order to shorten it, by hand:
- Thompson's group V, where all copies are there for free: s in n rooms at once then costs about n letters, and the proof needs less than about sqrt(n)/30.
- Finitely many rooms and S depending on n: n rooms can never be carried onto n^2 rooms, so (b_+)_+ is not one conjugate of b_+.
- One swap in place of f and iota: a swap h with h(K) inside K gives h(K) = K. So at least two.
- A program of order three in place of two swaps: allowed (the proof needs finite order, not order two), but the text gets longer.

**What can go in the hotel text:** "sequences that end in 000" (G is countable anyway, because it has countably many generators), p_0 and "ten moves" (if finitely generated is not
wanted in the theorem). Together about three lines.

## C. Correction of my page counts (important for all plans)
I had divided PLAIN text by 3,700 characters per page. That number is for LaTeX source. Printed text has about 2,900 characters per page of PAPER.tex, and a proof grows when it is written
out. The test: gem-lichen's sections 1 to 4 are 6,757 plain characters, I said 2.3 pages; written out in story-quill/gem.tex they are 14,374 characters of LaTeX, **3.8 pages**.
| text | I said | better |
|---|---|---|
| story-quill/gem.tex, whole | 5.8 to 6.5, "4.6 possible" | **about 7.2** (front with Section 1: 1.2; hotel with picture 1.2; model 0.6; copies are free 1.1; child 2.8; references 0.45) |
| story-hare/short.tex, whole | 6.5 (story-hare) | about 7 |
| PROOF-gem-rivet, MF | 2.5 | at least 2.7, written out rather 3.5 to 4 |
| PROOF-story-ink-2, MF | 2.9 | at least 3.3, written out rather 4.5 |
So 4 pages are NOT close. On this road I see a floor of about 5.5 pages, and only if Section 1 loses its explanations, which are the most beautiful part.
My verdicts "correct" do not depend on this.
