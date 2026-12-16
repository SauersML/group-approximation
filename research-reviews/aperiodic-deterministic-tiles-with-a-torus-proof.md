VERDICT: correct
REVIEWER: ga-trees-ref-6
PROVER: ga-trees

I checked all four sections by hand and with my own script `own4.py` (in this directory), written from the text alone. I found no error in the mathematics. The text of the definition of the colours needs one clarification.

**What my script found.**

- 408 cells, 408 different tiles (12, 96, 96, 204 for the parities `(1,1)`, `(1,0)`, `(0,1)`, `(0,0)`); 96 colours for vertical and 96 for horizontal sides. After a change of notation the set is equal to the list `T` built by the prover's script.
- Each of the four pairs of adjacent sides determines the tile. The flags do not depend on using `x` or `x'`, `y` or `y'`.
- `X_T` is connected, with 12 vertices, 192 edges and 408 squares, and its links have no double edges.
- Three windows of `80 x 80` cells of the model, with my own formulas for the states, fit; 404 of the tiles occur.
- `X = 0`: the 12 states of column 0 give 12 windows of `64 x 64` cells that fit and agree outside column 0.
- All patches of `5 x 3` and `3 x 5` cells with an odd-odd lower left cell, 1392 of each: the even cells carry tiles of `T` and fit.
- The torus: its four tiles are in `T` and different, all sides fit, and at each of the four vertices the link path has four different vertices and four edges of the link.

**By hand.**

*Section 1.* Right for all four pairs. For sign `=` the known state also gives the state on the other side.

*Section 2.* The label of `Q_n` is `lab(p,q;z)`: an odd index means valuation exactly `n+1`, an even one means more. Sign `=`: the arm of the column below has `b = c`, the arm above `b = 1-c`, those of the row `d = a` and `d = 1-a`; on each arm the sign is the label of the one `(0,0)` loop, by the first or by the second half of the definition. Sign `<` with `b = 1`: `v(j) = n+1`, the row runs between its loops with centres `(i_0, j -+ 2^(n+1))`, and the two values of `J'` are these centres. The row state does not change there, since `i` is not the centre `i_0`. Sign `>` is symmetric. All valuations are finite because `X, Y` are not integers.

*Section 3.*
- Parities: `a` is constant on odd columns and alternates from one to the next, because only the `=` cells of an odd row change `d`. Same for `c`.
- Signs: column `2I-1` has first index `1-P` and, between the rows `2J-1` and `2J+1`, second index `Q`. So it shows `lab(P,Q;x)` on its right side. Right.
- Sides: the cells between two even cells pass the state on unchanged. Right.
- Flags: I followed the left side as in the text and the right side separately (`a = P = 0` for column `2I+1`, `R' = (c, 1, x)` there, and the next cell gives `y = lab(a',b';x')`, its left flag). I checked that all rules are preserved by the three symmetries; for the exchange of rows and columns the signs inside the states and labels must be exchanged too, which the text says.
- Period: `m, n` are even, and `(m/2, n/2)` is a period of the tiling on the even cells, because that tiling is a function of the given one. So the period is halved for ever and is 0. Right.

*Section 4.* For `X = 0` every row crosses column 0 with `d = 0`, so the rule for `>` does not see the state; the horizontal flags come from the row, the vertical flags are the sign `>`. The torus of 4 squares is right. In fact it is embedded in `X_T`: the 4 squares, 8 edges and 4 vertices have different images (the colours carry parities, so the four kinds of vertices are kept apart).

**Flaws and suggestions.**

1. *"A vertical side between two cells carries the parity of the cell on its left".* A tile must be defined without its neighbour. Write: the right side of a cell of parity `(p,q)` carries `(p,q)`, its left side `(1-p,q)`, its upper side `(p,q)`, its lower side `(p,1-q)`. This is what the script does, and it is what makes the parities alternate, which section 3 uses.
2. *Statement 3, "its universal cover", "`pi_1(X_T)`".* These need `X_T` connected. True (12 vertices, one component), but not said. Add it, or "the component that contains the torus".
3. *"the script checks it in all of them".* It checks all patches with an odd-odd lower left cell; these are the ones needed. Say so.
4. *Statement file, "the column on it carries a signal that is constant and invisible from both sides".* If a row also belongs to no finite level, the signal may change where the two cross. "Constant" is right when there is no such row, as in section 4.
5. *Statement file, "They use signals along the lines of a hierarchy in a similar way."* Le Gloannec and Ollinger do use wires with labels (their Section on Figures 2 and 3). I could not check Kari and Papasoglu.

The sentence on the zbMATH review of Kari and Papasoglu agrees with the review text that I found through the MaRDI portal (Gromov's 1990 question, cocompact action, CAT(0) polyhedron, not hyperbolic, free abelian subgroup of rank 2); I saw it in paraphrase only.

**Not checked.** The prover's script had not come out of the queue when this was written; I read it, and compared its tile list with mine, but did not see its full output. "We found no earlier statement of this."
