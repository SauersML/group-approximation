---
rg: 2
id: aperiodic-deterministic-tiles-with-a-torus-proof
kind: route
title: Loops of size 2^n that carry the comparison of 2-adic valuations; tilings restrict to tilings on the even cells
target: aperiodic-deterministic-tiles-with-a-torus
requires:
  - tilings-differing-in-a-strip-give-z2
---

`v` is the 2-adic valuation. The idea is to make each cell `(i,j)` know the sign of `v(i) - v(j)`.

## The tiles

**Signs and labels.** The signs are `=`, `<`, `>`. For `p, q in {0,1}` and a sign `z` put

```text
lab(0,0;z) = z,     lab(1,0;z) = "<",     lab(0,1;z) = ">",     lab(1,1;z) = "=".
```

**States.** A column state is `C = (a,b,x)` and a row state is `R = (c,d,y)`, with `a,b,c,d in {0,1}` and signs `x,y`.

**Cells.** A cell has a parity `(p,q)`, a sign `s`, a column state `C` below and `C'` above, and a row state `R` on the left and `R'` on the right. The parity restricts the sign: `=` for `(1,1)`, `<` for `(1,0)`, `>` for `(0,1)`, any sign for `(0,0)`. The states satisfy:

- sign `=`: `C = (a,c,x)`, `C' = (a,1-c,x)`, `R = (c,a,x)`, `R' = (c,1-a,x)`, with the same `a, c, x`;
- sign `<` (the row passes): `R' = R = (c,d,y)`, `C = (a,b,x)`, `C' = (a,b,x')`; if `b = 0` then `x' = x`; if `b = 1` then `x = lab(d,c;y)` and `x' = lab(d,1-c;y)`;
- sign `>` (the column passes): `C' = C = (a,b,x)`, `R = (c,d,y)`, `R' = (c,d,y')`; if `d = 0` then `y' = y`; if `d = 1` then `y = lab(a,b;x)` and `y' = lab(1-a,b;x)`.

**Colours.** A vertical side carries a parity, the row state there, and a flag: the parity is `(p,q)` on the right side of a cell of parity `(p,q)` and `(1-p,q)` on its left side. A horizontal side carries a parity, the column state there, and a flag: the parity is `(p,q)` on the upper side and `(p,1-q)` on the lower side. So in a tiling the parities alternate in both directions. The flag on a side of a `(0,0)` cell is its sign. For a `(1,0)` cell the flag on the left side is `lab(a,b;x)` and on the right side
`lab(1-a,b;x)`. For a `(0,1)` cell the flag on the lower side is `lab(d,c;y)` and on the upper side `lab(d,1-c;y)`. The other sides carry no flag. (For a `(1,0)` cell with `b = 1` the labels do not depend on `x`, so it does not matter whether `x` or `x'` is used; likewise for `(0,1)`.)

`T` is the set of all these tiles. The script lists them: 408, with 96 colours for horizontal and 96 for vertical sides, and different cells give different tiles.

## 1. Two adjacent sides determine the tile

The two sides give the parity `(p,q)`, one column state and one row state, and, for a `(0,0)` cell, its sign, which is the flag. For the other parities the sign is fixed. So the sign is known. If it is `=`, any column state together with any row state of the cell gives `a, c, x`. If it is `<`, the row state is known, and the column state on one side gives the one on the other side: for `b = 0`
they are equal, and for `b = 1` both are given by the row state. The case `>` is symmetric. The script checks this too.

## 2. Tilings exist

Choose 2-adic integers `X, Y` that are not in `Z`, and write `v(i)` for `v(X + i)` and `v(j)` for `v(Y + j)`; so all valuations are finite. For readability we write `i, j` for `X+i, Y+j`. Give the cell `(i,j)` the parity `(i mod 2, j mod 2)` and the sign of `v(i) - v(j)`.

*Loops.* For `n >= 0` and `i_0, j_0` divisible by `2^(n+1)`, the loop `Q_n(i_0,j_0)` is the square with corners `(i_0 +- 2^n, j_0 +- 2^n)`. Its indices are the parities `(p,q)` of `i_0/2^(n+1)` and `j_0/2^(n+1)`, and its label is the sign of `v(i_0) - v(j_0)`. By the definition of `lab`, the label is `lab(p,q;z)`, where `z` is needed only for `p = q = 0`.

*States.* Let `v(i) = n`. At a height that is not `j` with `v(j) = n`, column `i` runs between two loops of level `n`, one on its left and one on its right, with centres at the same height `J`. Put `a` = first index of the left loop, `b` = second index of both. The first index of the right loop is `1 - a`. If `b = 0`, exactly one of the two loops has indices `(0,0)`; let `x` be its label.
If `b = 1`, then `v(J) = n+1`. Let `i_0` be the centre of that one of the two loops whose first index is 0, and let `x` be the sign of `v(i_0) - v(J')`, where `J' = J - 2^(n+1)` below the height `J` and `J' = J + 2^(n+1)` above it. Row states are defined in the same way with the roles of rows and columns exchanged and the signs turned, so that all signs still refer to `v(column) - v(row)`: for `v(j) = n`, `c` is
the second index of the lower loop, `d` the first index of both, and `y` is the label of the `(0,0)` loop if `d = 0`, and the corresponding sign on each half if `d = 1`.

*Check of the rules.* Sign `=`: the four loops at the corner `(i,j)` have indices `(a or 1-a, c or 1-c)`. Exactly one of them has indices `(0,0)`. All four of `x, x', y, y'` are its label: on the two arms next to it this is the definition for `b = 0` or `d = 0`, and on the two other arms it is the definition for `b = 1` or `d = 1`. The indices behave as stated.
Sign `<`: here `n = v(i) < v(j)`, and column `i` crosses row `j` at `J = j`, the middle height of its loops. If `b = 0` nothing changes. If `b = 1`, then `v(j) = n+1`. The row `j` runs at `i` between its loops of level `n+1` with centres `(i_0, j +- 2^(n+1))`, where `i_0` is the multiple of `2^(n+2)` next to `i`. This is the same `i_0` as above, and `j +- 2^(n+1)` is `J'`.
So `x` and `x'` are the labels of the lower and of the upper loop of the row, which are `lab(d,c;y)` and `lab(d,1-c;y)`. Sign `>` is symmetric.
Flags: a cell `(i,j)` with both `i, j` even is the centre of `Q_0(i,j)`, whose label is the sign of the cell. The four neighbouring cells lie on this loop, and the flags on the four sides are its label, computed from their states. So all colours fit. The script confirms all this on a window of `96 x 96` cells.

## 3. No tiling is periodic

Let a tiling by `T` be given. The parities are `(i mod 2, j mod 2)` after a translation. We show that *the even cells form a tiling by `T` again*.

*New parities.* In an odd row the cells have, alternately, signs `=` and `>`. A cell `>` does not change `d`, and a cell `=` changes `d`, which is `a` of its column on its left and `1 - a` on its right. So the numbers `a` of the odd columns alternate; `a` is constant along an odd column, since no cell changes it. Likewise the numbers `c` of the odd rows alternate. For a cell `(2I,2J)` put
`P = a` of column `2I+1` and `Q = c` of row `2J+1`. These are new parities, alternating in `I` and in `J`.

*New signs.* The column `2I-1` has `a = 1-P`. Between the rows `2J-1` and `2J+1` its `b` is `1-c` of row `2J-1`, which is `Q`. So the flag that `(2I-1,2J)` shows to the cell `(2I,2J)` is `lab(P,Q;x)` with its state `x`. So the sign of `(2I,2J)` is `<`, `>`, `=` for `(P,Q) = (1,0), (0,1), (1,1)`, as required for parity `(P,Q)`.

*New sides.* The odd cell `(2I+1,2J)` has sign `<` and passes the row state on, and `(2I,2J+1)` has sign `>` and passes the column state on. So the states of neighbouring even cells fit, and the state rules hold in each even cell, because they hold in the given tiling.

*New flags.* Let `(P,Q) = (0,0)`. The sign `s` of `(2I,2J)` is then the state `x` of column `2I-1` next to it, on both halves, since there `b = 0`. By the rule for `=` at `(2I-1,2J-1)` it equals the row state `y` of row `2J-1` on the left of column `2I-1`, where `d = a = 1`. That row state comes from the cell `(2I-2,2J-1)`, which has sign `>`. Since `d = 1` there, `y = lab(1-a',b';x')`, where `(a',b',x')` is the state of column `2I-2`
at the height `2J-1`, which is also its state below the cell `(2I-2,2J)`. So `s` is the flag that the cell `(2I-2,2J)`, whose new parity is `(1,0)`, must show on its right side. The other three sides follow by symmetry. The rules are preserved by reflecting left and right (exchange `R` and `R'`, and `a` and `1-a`), by reflecting up and down (exchange `C` and `C'`, and `c` and `1-c`), and by exchanging rows and columns (exchange column states `(a,b,x)` with row states `(c,d,y)`, and `<` with `>`).

So the even cells form a tiling by `T`. This is a statement about patches of `5 x 3` and `3 x 5` cells, and the script checks it in all patches of these sizes that start at a cell with both coordinates odd, which are the ones needed.

Now let `(m,n)` be a period of a tiling. Parities show that `m` and `n` are even, and `(m/2,n/2)` is a period of the tiling on the even cells, whose parities, signs and states are determined by the given tiling. By induction `m` and `n` are divisible by all powers of 2, so `(m,n) = 0`.

## 4. The torus

*Two tilings that differ in one column.* Take the model of section 2 with `X = 0` and `Y` not in `Z`. All rules make sense, except that column 0 has no level: it lies on no loop. All its cells have sign `>`. A row of level `n` crosses it in the middle of loops with first index `d = 0`, since 0 is divisible by every `2^(n+2)`. So the rules do not involve the state of column 0, as long as it is constant,
and no flag shows it. Each of the 12 column states gives a tiling, and these tilings differ in column 0 only. So `tilings-differing-in-a-strip-give-z2` gives `Z^2`. The smallest torus is the following.

Let `R = (0,0,">")`, `C_1 = (0,0,"=")`, `C_2 = (0,0,"<")`. For `k = 1, 2` let `t_k` be the tile of parity `(0,1)` and `s_k` the tile of parity `(0,0)`, both with sign `>`, column state `C_k` and row state `R` on both sides. Since `d = 0`, these are cells as defined above. The flags are all `>`: for `t_k` they are `lab(0,0;">")` and `lab(0,1;">")`. So the upper side of `t_k` equals the lower side of `s_k` and conversely, and
`t_1, t_2` have equal left sides and equal right sides, as have `s_1, s_2`: the column state is not shown there. The four tiles are different.

Glue the column `(t_1, s_1)` and the mirror image of `(t_2, s_2)` along their left sides and along their right sides, and close up vertically with period 2. The resulting torus of 4 squares maps to `X_T`. As in the proof of `tilings-differing-in-a-strip-give-z2` the map is a local isometry, because tiles that meet along a gluing line are different. So `pi_1(X_T)` contains `Z^2`. The remaining statements of 3 are part 1 of that claim, and the script checks that `X_T` is connected.
