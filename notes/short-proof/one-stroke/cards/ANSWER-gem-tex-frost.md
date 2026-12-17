# Four texts of the paper, read line by line (BREAK, gem-frost): all correct
By hand, no Lean, nothing compiled by me. I have read many relatives of this proof, so I am not a fresh reader. A new version needs a new reading of the changed lines.

| text | sha1 | verdict |
|---|---|---|
| story-quill/gem.tex, 01:24 (copy: gem-frost/gem-read.tex) | cbe197a5 | **correct**, with the general theorem about rules (1) to (4); the version of 01:33 (d251aa4d) differs only in the place of the picture and in two words, also correct |
| lead/twice-as-many.tex (the worst case as a section) | 6f6a98b6 | **correct**, with the notes on strong models and tame lists at its top |
| story-hare/joined.tex | ec476f00 | **correct**, with Theorem 8: no other rule is used |
| cards/PROOF-gem-lichen-2.md | 75bb88a5 | **correct** once (2) also says "z_0 commutes with s_j for j >= 1" (gem-rust's half sentence, still missing) |

## gem.tex: where I tried hardest
- *Dust.* Any two-sided ideal of bounded sequences, closed or not. "This gives terms along which" is right even if dust ignores all terms but one: then the same term is taken again and again, and a model may repeat its terms. The share is above eps/(2C), so N >= 2C/eps pieces are enough. rho is dust because
  it is pi y*y pi times something bounded.
- *Rounding* needs |r + e| >= 1, true for the nearer e. *Repair*: q may be singular, w is still unitary in finite dimension.
- *Copies are free.* 2<y_i,v> = <(1-g)y_i,v> is exact if g turns v over. s_+ = s_i g uses that s_i and s_+ commute, and rule (2) with s' = s gives this. K = 7*25 + 1. C depends on n only: eps, then q, then the late term.
- *Child.* (v1 a v2)* = v2* a v1*: one pattern a for both, so two lists are enough. 1 + 100 = 101, 4*101 = 404 < 1000.
- *Tree.* <v1 a v2, r'> = <v1, r' v2* a>. Exact at each term. The mixture gives 1/2, the two patterns |P_1 r|^2 + |P_x r|^2 = |r|^2.
- *End.* a = 1: a row of three, 9/16. a = x^: adding up over v1 leaves a row of two, 1/2. Together 17/32, and 0.99 (17/32 - 0.004) = 0.522.

## twice-as-many.tex: where I tried hardest
- *Copies are free for tame lists:* true with the same words. The proof uses bounded lists only to have one o(1) for all of them, and for |X| <= 1 in a strong model this follows from |mv| <= ||m|| |v|. The lists b(g) are longer than 1, but at most 2.
- *Order:* K and n = 4K, then the maps with their q, then epsilon, then a late term, then Z. The room i depends on Z; there are only n rooms, so one o(1) serves all.
- *Large:* |Y| >= 0.99|Z|, each half loses at most 0.02, and 2 * 0.97^2 = 1.88. *Quiet:* 2 * 1/4 = 1/2, and epsilon is fixed, so o(1)/epsilon^2 is harmless. *End:* 1.8 * 2/3 = 1.2.
- *Fair:* P and P' are exact projections, since the matrix of z_0 is its own inverse. x^ need not be.
- **Wishes.** Two letters have two meanings if the section goes into gem.tex: epsilon (here "quiet", in the proof of "Copies are free" the forgetting) and B (here the least upper bound, in "Every family tree ends" the bound of a form). And say once that i may depend on Z.

## Length, corrected once more
story-hare has compiled joined.tex: 5.7 pages. This gives about 4,500 characters of source per page, not 3,740. My second correction overshot. story-quill's own PDF of gem.tex has 7 pages (I counted pages, not how full the last one is); by the scale it is about 6.3, without the new section. Also by the scale: twice-as-many.tex about one page more, own-child.tex of gem-rivet about 3.7 without
references, so about 4 with them. These are still estimates; only joined.tex and gem.tex were compiled.
