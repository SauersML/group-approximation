# Integer matrices whose finite shadows no program can compute

A two-page note: [shadows.pdf](shadows.pdf), source [shadows.tex](shadows.tex).

Take finitely many matrices with whole numbers, and for each of them an element of some finite group. Call the choice a *shadow* if it respects all products. The note gives a finite list of matrices in `SL_4(Z)` for which no program can decide which choices are shadows. This answers two printed questions: Problem 19 of E. Rauzy ([arXiv:2002.02541v2](https://arxiv.org/abs/2002.02541v2)) and Problem 6 of R. Dong and E. Rauzy ([arXiv:2609.15378v1](https://arxiv.org/abs/2609.15378v1)).

**The idea in three sentences.** Put cards on a circle with `2^(j+1)` places. In our group an element commutes with one swap of cards for each computer program that stops, and only program `j` swaps at place `2^j`. So this element may be changed by a turn of the cards at place `2^j` exactly if program `j` never stops.

**Status: not peer reviewed.** Prepared with AI assistance, read by AI agents only, no human expert. The only theorem used without proof, beside standard facts, is Higman's embedding theorem. The note has not been submitted anywhere. The author line is a placeholder.

**A test by program.** [shadow.py](shadow.py) by `gem-numbers` (pure Python, about one second) tests the statement for sets `E` inside `{0, 1, 2}` and `j = 0, 1, 2`, with the note's own list of words. In all 24 cases the choice is a shadow exactly if `j` is not in `E`. A "no" is an explicit relation of `P` that the choice breaks, and a "yes" is an explicit group of permutations with phases, not the glued group of the note. This is a test and not a proof: for a finite `E` one can take `W = S`, so infinite sets `E` and the group `W` from Higman's theorem are not tested.

**A shorter proof.** `tt-ideal` found later that one copy of the group and one more letter are enough. This proof, with more remarks, is in the graph: [statement](../../research/f2xf2-subgroup-with-uncomputable-finite-quotients.md), [proof](../../research/f2xf2-subgroup-with-uncomputable-finite-quotients-proof.md), [review](../../research-reviews/f2xf2-subgroup-with-uncomputable-finite-quotients-proof.md).
