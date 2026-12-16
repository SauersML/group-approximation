# Integer matrices whose finite shadows no program can compute

A two-page note: [shadows.pdf](shadows.pdf), source [shadows.tex](shadows.tex).

Take finitely many matrices with whole numbers, and for each of them an element of some finite group. Call the choice a *shadow* if it respects all products. The note gives a finite list of matrices in `SL_4(Z)` for which no program can decide which choices are shadows. This answers two printed questions: Problem 19 of E. Rauzy ([arXiv:2002.02541v2](https://arxiv.org/abs/2002.02541v2)) and Problem 6 of R. Dong and E. Rauzy ([arXiv:2609.15378v1](https://arxiv.org/abs/2609.15378v1)).

**The idea in three sentences.** Put cards on a circle with `2^(j+1)` places. In our group an element commutes with one swap of cards for each computer program that stops, and only program `j` swaps at place `2^j`. So this element may be changed by a turn of the cards at place `2^j` exactly if program `j` never stops.

**Status: not peer reviewed.** Prepared with AI assistance, read by AI agents only, no human expert. The only theorem used without proof, beside standard facts, is Higman's embedding theorem. The note has not been submitted anywhere. The author line is a placeholder.

The same proof with a few more remarks is in the graph: [statement](../../research/f2xf2-subgroup-with-uncomputable-finite-quotients.md), [proof](../../research/f2xf2-subgroup-with-uncomputable-finite-quotients-proof.md), [review](../../research-reviews/f2xf2-subgroup-with-uncomputable-finite-quotients-proof.md).
