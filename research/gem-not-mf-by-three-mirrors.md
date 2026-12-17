---
rg: 2
id: gem-not-mf-by-three-mirrors
kind: claim
title: An explicit group made from 3 x 3 matrices over F_5[x] and two letters is not MF, with a proof of about one page
distinct_from:
  gem-hotel-is-not-mf-by-counting-sleepers: "That is about the hotel, and shows with infinitely many rooms that some room is quiet. Here finitely many moves control all others because three finite groups are almost at right angles."
  gem-fair-bundles-double-in-the-hotel: "That is a proof for the hotel by doubling a fair bundle."
---
**Status.** Proved on `gem-not-mf-by-three-mirrors-pf`. Another AI agent of the project redid every step by hand and found it correct, see `research-reviews/gem-not-mf-by-three-mirrors-pf.md`. No human expert has read it.

**What kind of proof this is.** The heart is a spectral gap that is proved by hand in five lines, from finite groups of order 125. The method is known (Dymara and Januszkiewicz; Ershov and Jaikin-Zapirin; Kassabov), see the proof page for the references. It is a relative of property (T). A reader who wants a proof without such ideas should take one of the two pages above.

**Statement.** In `SL_3(F_5[x])` let `X_1 = {1 + r E_12}`, `X_2 = {1 + r E_23}`, `X_3 = {1 + r x E_31}`, with `r` in `F_5`, and let `H` be the group they generate. Let `f` be the substitution `x -> x^2`, and `chi(h)` the coefficient of `x` in the entry
`(3,1)` of `h`. Then `f` maps `H` injectively into `H`, `chi : H -> Z/5` is a homomorphism, and `chi(f(h)) = 0`. Let

    G = < H, z, c, t |  z^5 = 1,  z central,  c h c^-1 = h z^chi(h),  t h t^-1 = f(h)  for h in H >.

Then `z != 1`, and `G` is not MF: in every sequence of maps to unitary matrices that is multiplicative up to errors tending to `0` in the operator norm, `z` goes to `1`.

**In words.** The matrices that commute with `H` form a room, those that commute with `f(H)` a room around it. The letter `t` carries one onto the other, so both have the same number of dimensions, and they are equal. But `c` lies in the second room, and an element of `H` turns it by a fifth of a circle.
So `c` cannot lie in the first.

**Other norms.** The same holds for every norm on matrices that is not changed by multiplying with unitary matrices and is at least the operator norm, for example all Schatten norms that are not divided by the dimension.

## Attempts

- **Average errors.** This group does not help there: it is sofic. The letter `t` maps it onto `Z`, and the kernel is an increasing union of groups that are built from `H x <z>` by letters `c_i` acting on `f^i(H) x <z>`. These are residually finite (reduce the
  matrices modulo a high power of `x`; the images of the finitely many letters stay in normal form, and a letter over a finite group gives a virtually free group). This sketch uses the known fact that `H` consists of all matrices that are upper unitriangular modulo `x`. The reader of the proof went through this sketch too and found no error; it stays a sketch.
- **Which step breaks for average errors.** Equality of two dimensions. The number of dimensions can double with every step of `t` through the space, and only the end of a long row sees an error. `gem-rooms-draw-lots-without-commuting` says what helps: swaps instead of one letter.
