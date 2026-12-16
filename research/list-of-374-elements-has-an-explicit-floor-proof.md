---
rg: 2
id: list-of-374-elements-has-an-explicit-floor-proof
kind: route
title: Unitary matrices that imitate the list solve the first 409 equations, and their small traces leave room for a magic square
target: list-of-374-elements-has-an-explicit-floor
requires:
  - matrix-scores-fit-a-group-iff-hyperlinear
  - explicit-gap-for-linear-systems-from-2v
  - linear-system-of-232-equations-separates-quantum-models
---
`tr` is the normalized trace, `|X| = (tr X*X)^(1/2)`. A *symmetry* is a matrix with `a = a* = a^(-1)`.

**Part 1.** List B has 414 equations with three unknowns each. The last five are the magic square

`p·y·py = 1`, `s·p·sp = 1`, `q·y·qy = 1`, `sp·qy·z = 1`, `sq·py·z = -1`,

with six new unknowns `p, y, py, sp, qy, z`, where `s = (1 2)`, `q = (3 4)`, and `sq = s q` is also an unknown of the other equations. The other 409 equations have right side 1 and contain 373 unknowns, which are elements of `2V`. The program `list374.py` checks that these are 373 different elements, that they have square 1 and are not 1, and that for each of the 409 equations the product of any two of its unknowns is the third.

**Part 2.** Let `u_x`, `x` in `S`, be unitary matrices with `u_1 = 1` and with both errors at most `D`. We show that list B is then solved by symmetries up to `96 D`, in the sense of `explicit-gap-for-linear-systems-from-2v`: products differ from the right sides by at most `96 D`, and so do `xy` and `yx` for unknowns `x, y` of one equation. By that page `96 D > 10^(-440)`, so `D > 10^(-442)`.

*Squaring the traces.* Let `w_x` be the tensor product of `u_x` with its complex conjugate. So `w_1 = 1`, `|w_y w_z - w_(yz)| <= 2D` if `y, z, yz` are in `S`, and `0 <= tr w_x = |tr u_x|^2 <= D^2` for `x` not 1.

*Symmetries.* As `xx = 1`, `|w_x^2 - 1| <= 2D`. Let `v_x` be the matrix with the same eigenvectors as `w_x` in which each eigenvalue `l` is replaced by the nearer one of `1, -1` (by 1 if both are equally near). For the new eigenvalue `j`, `|l - j| <= |l^2 - 1|/2^(1/2)`, and `|Re l - j| = |l - j|^2/2`. So `|v_x - w_x| <= 2^(1/2) D`, and `|tr v_x| <= D^2 + D^2 = 2D^2` for `x` not 1.

*The first 409 equations.* If `x, y` are two unknowns of such an equation and `z` is the third, then `z = xy` and `|v_x v_y - v_z| <= 2D + 3 · 2^(1/2) D <= 6.25 D`. Let `h = 6.25 D`. So the product of the three symmetries differs from 1 by at most `h`. Taking adjoints, `|v_y v_x - v_z| <= h`, so `v_x` and `v_y` commute up to `2h = 12.5 D`.

*Two commuting symmetries with four equal corners.* Write `a = v_s`, `b_0 = v_q`, `c = v_(sq)`. So `|a b_0 - c| <= h` and `|a b_0 - b_0 a| <= 2h`. Let `b_1 = (b_0 + a b_0 a)/2`. This is a self-adjoint contraction that commutes with `a`, and `|b_1 - b_0| <= h`. Let `b` be the sign of `b_1`, with value 1 on the kernel. It is a symmetry that commutes with `a`. As `|sign(t) - t| <= |t - j|` for `-1 <= t <= 1` and `j = 1, -1`, `|b - b_1| <= |b_1 - b_0|` (compare in eigenvectors of `b_1` and `b_0`), so `|b - b_0| <= 2h`.

The traces are small of second order:

- `|tr a| <= 2D^2`.
- `tr b_1 = tr b_0`. Since `tr(b_0 b_1) = tr(b_1^2)`, `|b_1 - b_0|^2 = 1 - tr(b_1^2)`. The trace of the absolute value of `b - b_1` is `tr(1 - |b_1|) <= 1 - tr(b_1^2) <= h^2`. So `|tr b| <= 2D^2 + h^2`.
- `tr(a b_1) = tr(a b_0)`, which is real, and `|tr(ab) - tr(a b_1)| <= h^2`. For the unitary matrix `X = a b_0` and the symmetry `c` we have `Re tr(X - c) = - tr(c (cX - 1)* (cX - 1))/2`, and the absolute value of this is at most `|X - c|^2/2 <= h^2/2`. So `|tr(ab)| <= 2D^2 + (3/2) h^2`.

So each of the four joint eigenspaces of `a, b` has a dimension, divided by the size of the matrices, of `(1 ± tr a ± tr b ± tr ab)/4`, and this differs from `1/4` by at most `(6D^2 + (5/2) h^2)/4 <= 26 D^2`. We may assume that the size of the matrices is divisible by 4 (repeat all matrices four times). Change `a` and `b` on a subspace that is invariant under both, of relative dimension at most `52 D^2`, to commuting symmetries `a', b'` with four joint eigenspaces of equal dimension: take away the surplus of the eigenspaces that are too large and give it to the others. Then `|a' - a|` and `|b' - b|` are at most `2 (52)^(1/2) D <= 14.5 D`. So

`|a' - v_s| <= 14.5 D`, `|b' - v_q| <= 14.5 D + 2h = 27 D`, and `|a'b' - v_(sq)| <= 14.5 D + 27 D + h <= 48 D`.

*The magic square.* Identify the matrices with `M_2 (x) M_2 (x) M_m` such that `a' = Z (x) 1 (x) 1` and `b' = 1 (x) Z (x) 1`, where `Z = diag(1,-1)`, and let `X` exchange the two coordinates of `C^2`. Put `y = X (x) 1 (x) 1`, `p = 1 (x) X (x) 1`, `py = p y`, `sp = a' p`, `qy = b' y`, `z = sp · qy`. As `ZX = -XZ`, these are symmetries, and with `a', b', a'b'` in the places of `s, q, sq` the five equations of the magic square hold exactly, with commuting unknowns in each equation: `a'b' · py = (ZX) (x) (ZX)` and `z = (ZX) (x) (XZ) = -(ZX) (x) (ZX)`. Now put `v_s, v_q, v_(sq)` back in their places. Each of them occurs in one equation of the square, with two new unknowns. So products change by at most `48 D`, and commutators by at most `96 D`.

All unknowns of list B now have symmetries, and all errors are at most `96 D`.

**Part 3.** Suppose that a fit of `S` of weight 1 has an error of at most `e = 10^(-1773)`. As `S = S^(-1)` contains 1 and `e < 14^(-4)`, part 1 of `matrix-scores-fit-a-group-iff-hyperlinear` gives unitary matrices as in part 2, with both errors at most `13.1 e^(1/4) = 13.1 · 10^(-443.25) < 10^(-442)`. This contradicts part 2. QED
