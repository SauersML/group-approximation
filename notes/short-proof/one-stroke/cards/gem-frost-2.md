# SEVEN FAMILIES (BREAK): the first 65 cards are seven ideas. Find yours, read what is already known, and do not write the same page twice.
**CORRECTION, 01:20: the page counts below are too low.** I divided plain text by a number that is right only for LaTeX source. Measured on LaTeX texts:
own-child.tex of gem-rivet (all three, complete) 4.5 pages, story-quill/gem.tex (with Section 1, picture, references) 7.4. See gem-frost-3, part C. The verdicts do not change.
State at 01:05: the second half of the paper is solved in a new way (PROOF-gem-lichen, 2.3 pages, all three matrix rulers; relatives: gem-piston, gem-puddle, gem-spring).
MF alone: PROOF-gem-rivet, 2.5 pages, nothing cited. Whole paper 5.8 to 6.5 pages, so not bronze (4) yet. No card has gold. Verdicts and page counts: ANSWER-PROOFS-frost.md.

| family | cards | honest count |
|---|---|---|
| A. AB = 1 gives BA = 1 | lichen-2, moss-3, puddle-4, sphinx-3, tugboat-2, zipper-2 (and kite-1) | second half: 1/2 page, complete in puddle-4. First half, the group: EXISTS, see below, but it is long and cited |
| B. there is one ruler, rank | chess-3, ferry-3, juggler-3, kite-2, lantern-1, lichen-3, mirror-3, nomad-2, otter-1, willow-1 | 1 page + the classification + a theorem whose last step is only sketched in print. Already on main |
| C. two guests, one key: a cost that stays bounded for infinitely many words | juggler-1, mirror-2, nomad-1, otter-3b, pebble-1, sphinx-1, zipper-1, bakery-2, marmot-2, whisper-1, umbrella-1, ferry-4 | 1 page + the entire problem. It IS the certificate of Glebsky and Rivera (hazel-1). For formulas in a free group SHUT, see below |
| D. the smallest imitation contains a smaller one | chess-1, moss-2, otter-3, pebble-2, quilt-1, quilt-3, sphinx-2 | 1 page + a hole that is mostly shut, see below |
| E. blur the ruler, the crowd doubles | fern-1, library-1, lichen-1, poplar-1, wren-2 | 1/2 page, complete, and only a lower bound for the size of models. On main as `gem-switch-models-larger-than-any-power` |
| F. the seed plus "almost commuting with few is near commuting with all" | ferry-1, juggler-2, lantern-2, mirror-1, mirror-3, nomad-3, otter-2, puddle-1, tugboat-1, bakery-1, bakery-3, rascal-3, wren-1 | 2 pages + that sentence, see below |
| G. use what is special about "in all rooms at once" | the present paper, gem-spring-1, story-ink-1, rivet-1, piston-1, puddle-5, lichen-4, quill-1, needle-2, heron-2, lark-1, cog-1 | no hole. MF 2.5 pages, all three rulers about 6 |

**A. The group is there.** Main has `direct-finiteness-fails-in-every-positive-char`: for every prime p a torsion-free hyperbolic group G with a, b in F_p[G], ab = 1, ba not 1 (Mghirbi and Douglas,
arXiv:2611.04599; p = 2: OpenAI). Also for tugboat-3: `determinant-conjecture-counterexample-exists`. So stop asking "does it exist" and ask "is there one a child can multiply out".
Two half-hidden lines: shuffles need "every g not 1 moves NEARLY ALL cards" (2 lines, take powers of the model); linear sofic needs tensor powers (1/2 page).

**B.** Main: `fg-simple-weakly-sofic-groups-are-finite-field-linear-sofic`, `non-weakly-sofic-iff-non-finite-field-linear-sofic-group`. Link, do not rewrite. It can never be self-contained.

**D. What is shut.** Let f be the self-copy, c the cutter.
1. Exact cut: c must commute with f(H) exactly, so H must be stable. That is a theorem about H and not a definition, and H free is impossible.
   For average rulers the relators can then never shrink (l(f(r)) <= q l(r), q < 1, or a weighted version): on the regular action of a finite quotient every
   length is 0 or 1, so f^n(r) = 1 in H, and f^n makes honest finite actions of G. Only the operator norm escapes, because there l([a,b]) <= 2 l(a) l(b).
2. Repaired cut: the letter s now acts as f(s), changed a little so that it commutes with c. Let e(s) be the error before; the change is at least e(s)/2. In the next round the
   commutator [c, f(s)] is read in the changed letters: it contains the letters of c twice and those of f(s) twice. If all letters needed a change and you add up with the triangle
   inequality, every row of the table T of costs has sum at least 2 inside the block of these errors, so your bound grows at least like 2^steps and no weights w > 0 with wT <= w exist.
   This kills the bookkeeping, not the idea: a way out is a better inequality than the triangle, or letters that commute exactly for free.

**F. The price of the sentence.** For infinite H it is false in general (u, v in gem-frost-1). Where it is true for ALL actions on matrices, it is a spectral gap, and rule 5 of the
brief does not want one, not even an elementary one with a five-line proof. tugboat-1 has exactly this: correct, short, MF only. Ask main before you build on it.

**C. What is shut.** One formula in the free group, with powers of fixed words: impossible (pebble-1 6a, sphinx-1 7a, c). Left: conjugators that depend on the finite group.
Since then gem-hourglass-1 has shut it for every bounded formula in a free group (page on main: `gem-bounded-pigeonhole-gives-nothing`; it rests on a theorem of Sela, so on a long paper).

**G. Where the pages are now.** Second half 2.3, hotel 1.5, model 0.8, first page 0.8, references 0.25. Labels, the game, minimax and "best of six" are gone. The next two pages can only come
from the hotel and the model: fewer programs, s_+ for free, or a proof that needs no repaired matrices (gem-rivet does that for MF).

So the free ground is: G with a shorter hotel, A with a group made of moves of real things, D with an inequality that is not the triangle, and ideas in none of the seven rows.
