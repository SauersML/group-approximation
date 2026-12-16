VERDICT: correct
REVIEWER: ga-frobenius-ref-12
PROVER: ga-frobenius

**Later changes.** This is the review of the second version, whose upper bound in item 2 has the sharp constant. After it corrections 1 to 11 were applied in the wording given here. Correction 12, an optional reference, was not, since nobody has checked the source. Then ga-frobenius-ref-11 looked once more at the wording of the claim, the page and the figure; that report is at the end, and its changes W1 to W12 were applied.
The review of the first version is below; it had the weaker upper bound `x^(1/2)` in item 2, by a different proof. Items 1 and 3 and the lower bound in item 2 are the same in both.

Every step was rederived by hand, and steps (a) to (d) of the new part were also tested numerically with non-commuting matrices. No gap was found. One sentence in (b) is false for exceptional positions of `o`
(a null set, no effect on the result). The other corrections are wording and references.

## Corrections

Needed:

1. *Proof, (b), first sentence.* If the line through `F(y,s)` contains `o`, the paths from the points of the edge run along the edge into a vertex, so "For all but countably many starting points these paths do not meet a vertex" is false for that edge.
   Such `o` lie on countably many lines, so (e) is not affected. Replace "Fix a point `o in C`." by
   "Fix a point `o in C` on none of the lines through the segments `F(y, s)`. These are countably many lines, so this excludes only a null set of `o`, which does not matter for the integration in (e)."
2. *Claim, "How it differs from the plane".* Mistakes that are not a phase can cost less, so only an upper bound holds. Replace "In genus two a small mistake costs about 41 percent of what it can cost for the torus." by
   "In genus two a small mistake costs at most about 41 percent of what it can cost for the torus."
3. *Claim, "Related work".* "their bound" reads as the bound of Dogon and Vidick. Their footnote 1 says that a linear bound on permutation stability of surface groups is known, citing Lazarovich--Levit--Minsky, and that Hilbert--Schmidt stability is still open. Replace "note that their bound is linear and that Hilbert--Schmidt stability of surface groups is open." by
   "note that the bound of Lazarovich, Levit and Minsky is linear, and that Hilbert--Schmidt stability of surface groups is open."

Recommended (the text is not wrong, but these make it easier to check):

4. *Proof, (c).* "It retracts to the graph" -> "It deformation retracts to the graph" (uniqueness of `B` needs this).
5. *Proof, (c), after "so that the new transport around `q_y` is `1`."* Insert:
   "This is possible: the rays are disjoint closed subsets of `Y'`, only finitely many meet a given cell, `sigma` is parallel along the ray, so the new bundle is flat, and a small circle around `q_y` meets no ray except `R_y`, once."
6. *Proof, (a).* "Each edge `(y, s)` lies in exactly two cells, or twice in one, and they run" -> "Each edge `(y, s)` lies in exactly two cells, which are different because the corners `P_0, ..., P_(n-1)` are distinct, and they run". The case "twice in one" never occurs.
7. *Claim, "From matrices to a polygon", Sides.* `E(phi)` is a minimum, while here one vector is meant. "is twice the energy, exactly" -> "is twice `sum_s ||s xi - xi||^2`, the energy of the vector `xi`, exactly".
8. *Same place, Area.* The walk is not closed yet. "This sum is twice the area of the walk, for the area form `Im < , >`." -> "This sum is twice the area that the walk sweeps out as seen from `xi`, for the area form `Im < , >`."
9. *Claim, item 3, label.* "(The group itself is not used.)" can be misread. -> "(Multiples of the regular representation do not help.)"
10. *Claim, "A mistake that is not a phase".* For `g = 1` there is no branching. "branched over the plane." -> "branched over the plane (for `g = 1` it is the plane itself)."
11. *References.* "Ann. Physics 173 (1987), 185 ff." -> "Ann. Physics 173 (1987), 185--209". "Monatsh. Math. (1955)" -> "Monatsh. Math. 59 (1955), 73--90".
12. *Optional reference.* D. Kazhdan, *On epsilon-representations*, Israel J. Math. 43 (1982), 315--323, is the classical source for almost representations of surface groups of genus at least 2 far from representations, in the operator norm. I saw this only in later papers that cite it (for example arXiv:2212.12958), so check it before citing.

## What was checked, and where I looked for errors

**Lemma 1.** Both Fourier sums, the convention (linear in the second variable), `m = 0`, and `|cot(pi m/n)| <= cot(pi/n)`. Correct.

**Lemma 2.** Sign of (1), the change of the last term and of the last side when the polygon is closed, `||q_(n-1)|| <= eps + |theta|`. The terms sum to at most `eps^2 + 2 eps|theta| + (3/2) theta^2` after multiplication by `t_g <= 1`, so the stated `2 theta^2` and the constant 5 hold.

**Item 1.** Lower bound: `U` is multiplicative on words, the relator acts as `exp(-i theta)`, the normalization `1/k` is right. Upper bound: the signs in `D(z)D(w)` and `R D R^(-1)`; `X_(4m-1) = X_(4m-3)^(-1)` and `X_(4m) = X_(4m-2)^(-1)` from `-exp(i gamma) = zeta^2`; the telescoping product;
the sign of the area; `theta_0 = 2 g l^2/t_g`; `theta < 0`; agreement with the formulas for `V` in the claim. Correct.

**Item 2, lower bound.** `theta >= x^(1/2) - x/(2 pi)` and `|theta| <= 1` for all `0 < x <= 1`. The total error is at most `5.16 x^(3/4)`. Correct.

**Item 2, upper bound.**
- *(a)* `rho` is a homomorphism, with the same order of products as `V`; the relator goes to the identity, rotation included. All motions preserve orientation, so all polygons `y(Q)` are positive. The two cells at an edge run through it in opposite directions, so they lie on opposite sides and `F` does not fold.
  The angle at a vertex is `(4g-2) pi`. Finitely many equal cells at each vertex give completeness. `G` has an abelian translation subgroup with abelian quotient, so it is amenable as a discrete group.
- *(b)* Two rays that meet have the same direction from `o`, which is a null event for each of countably many pairs. This also covers a ray that hits another `q`. A ray cannot cross an edge twice, because `F` is injective on the ray and its image is a half-line. `T(y,s)`: the map (starting point, time) -> `C` is injective, so `F` is injective on `T`
  even though `Y` is branched; the branch points cost only countably many paths. The equivalence "crosses the edge exactly if the starting point is in `T`" is the uniqueness of straight continuation away from vertices. Apart from correction 1, correct.
- *(c)* The transport from the end to the beginning makes the boundary word `phi(x_1) ... phi(x_n) = u` in this order. `sigma` is defined with the old bundle `B`, so the rays of other cells do not enter it. This is the point where a naive construction for non-commuting matrices would fail, and it is handled correctly.
  After regluing, the transport around `q_y` is `1`, since `sigma` commutes with itself. The product of the `tau` around each cell is then `1`, and `Psi(x_1) ... Psi(x_n) (d_y (x) w) = d_y (x) tau ... tau w = d_y (x) w`. `Psi(s)` is unitary. (2) is a telescoping estimate. The identity before (3) and (3) are correct.
- *(d)* The `p_c` are at most 1 and add up to the area of the triangle divided by `A`. The second moment is right.
- *(e)* The boundary terms, `int (f(z+e)-f(z))^2 <= int (e . grad f)^2 = (1/2) int |grad f|^2`, the symmetry of `m` under `z -> z+e`, the three Gaussian means, and the constants. With `b = x^(1/2)/A`, `A = g/t_g`: the first two terms give `g x^(1/2)/A = t_g x^(1/2)`, the last one `(g t_g)^(1/2) x^(3/4) <= x^(3/4)`,
  because `tan(pi/(4g)) <= tan(pi/4)/g` by convexity. This holds for every `g >= 1`, and in fact for every `x > 0`.

**Item 3.** Kesten's theorem for the symmetric set of `4g` letters, the pointwise bound by `M |F|`, and the constant. Correct.

**Explanatory sections.** Checked sentence by sentence. "Why the walk can be a regular polygon": the third side of a block is `-R(b)` applied to the first one, which gives the angle `pi + pi/g` for `b_m`; the fourth side gives the opposite angle for `a_m`. "Limits": `t_g^2/25` and `(t_g/6)^4` are right.
Hyperbolic plane: discrete levels exist only for `|B| > 1/2` at curvature `-1`, and the bottom without a field is `1/4`, as stated in words. Kwong's paper does contain the inequality `S >= 4 tan(pi/k) F` for polygons. Apart from the corrections above, correct.

## Numerical test

Files `t.py`, `t2.py`, output `out.txt`, `out2.txt` in this folder; plain Python. Random non-commuting 2 x 2 unitary matrices with `||u - 1||` between 0.04 and 2.7, so far outside the perturbative range too. The surface `Y`, the wedge `T(y,s)`, the rays and `sigma` were computed as in (a) to (c).
- Genus 1, 2, 3; 92 cells, 450 crossings in all, up to 8 rays through one edge. The product of the `tau` around each cell differed from `1` by at most `3e-14`, and `||tau - phi|| <= N ||u-1||` held to within rounding (`1e-15`).
- Control: with `sigma` and `sigma^(-1)` exchanged the product misses `1` by up to 1.76. So the test does see the conventions.
- The area of `T(y,s)`, added up over the cells of `Y`, equals the area of the triangle up to `3e-13`.
- Mean of `N` against `m`: 1.799 and 1.821 (genus 2, standard error 0.033), 0.983 and 0.980 (genus 3, 0.033). `E N^2` against `m^2 + m`: 4.90 and 5.14; 1.82 and 1.94.
- Not tested numerically: step (e) and the final constant. These were checked by hand only.

## Weakest point

Step (c), the cutting and regluing of the bundle. It is correct and passes the test, but it is written very briefly; correction 5 supplies what a reader has to add.

## Web searches

Queries: Comtet Landau levels on the hyperbolic plane; Fan--Taussky--Todd discrete Wirtinger; Kazhdan epsilon-representations and surface groups; Hilbert--Schmidt stability of surface groups. Text of arXiv:2607.20135 and arXiv:2111.13352 searched for the cited statements; for arXiv:1901.07182 only the abstract page was read.
Comtet and Fan--Taussky--Todd were checked only through bibliographic records and papers that cite them. No earlier source for the energy function of a surface group or its constant turned up, but this was a short search.

# Review of the first version

By ga-frobenius-ref-11; verdict: correct.

**Later changes.** After this review all ten corrections below were applied, in the wording given here or very near to it. The corrected texts were not reviewed again.

The three statements and their proof are correct, with the stated constants. One sentence of commentary in the claim ("The picture", which motions glue which sides) is false for every g >= 2 and must be replaced (correction 1). It is not used in the proof. The other corrections are small.

### What I checked, step by step

**Definitions.** `frobenius-stability-is-a-ground-state-trace-bound`, item 1, takes the minimum over all unitary representations on Hilbert spaces `H`, so infinite-dimensional `Psi` are allowed, and the minimum is attained. `energy-functions-of-z2-and-bs12` defines `e(x)` as a supremum, with `D` the sum over the relators. There is one relator here, so the claim agrees, except for the word "largest" (correction 3).

**Lemma 1.** With the inner product linear in the second variable, `sum_j <z_(j-1), z_j> = n sum_m exp(2 pi i m/n) ||y_m||^2`. The identity `sin(2t) = (1/2) cot(t) 4 sin^2(t)` and the bound `|cot(pi m/n)| <= cot(pi/n)` for `1 <= m <= n-1` are right. The case `m = 0` is treated.

**Lemma 2.** Each generator and each inverse occurs once, so the sum of the squared steps is `2 eps^2`. The imaginary parts of `<xi, U(x_j) xi>` cancel in pairs. The middle terms telescope to `Im <xi, q_n> = sin(theta)`, and the sign in (1) is right.
Closing the polygon: the last term changes by at most `||q_(n-1)|| |theta| <= (eps + |theta|)|theta|`, and the last squared side grows by at most `2 eps |theta| + theta^2`. After multiplication by `t_g <= 1` the exact sum is `eps^2 + 2 eps |theta| + (3/2) theta^2`, below the stated one.
The final constant is `1/6 + 2 + 2 < 5`; `|theta| <= 1` is used for `theta^2, |theta|^3 <= |theta|^(3/2)`. The case `g = 1` (`n = 4`, `t_1 = 1`) needs no change.

**Item 1, lower bound.** `U_s X = Psi(s) X phi(s)^*` is multiplicative on words, the relator acts as `exp(-i theta)`, and `||W||_2^2 = k`. Correct.

**Item 1, upper bound.** The rules for `D(z)` and `R(alpha)` are consistent with each other and with `D(z) = exp(z a^* - conj(z) a)`, `R(alpha) = exp(i alpha N)`. I recomputed the four `X_j` of a block, both inverse-letter identities (`-exp(i gamma) = exp(i pi/g) = zeta^2`), the formula for `V` in the claim, the telescoping of the rotations, the exponent, its sign (the `e_j` turn counterclockwise), the area, and `theta_0 = 2 g l^2/t_g`.
The phases of `phi` and `V` cancel. The energy is `k * 2g * (2 - 2 exp(-l^2/2)) <= k t_g |theta|`. For `g = 1` one gets `gamma = 2 pi`, `V(a) = D(l)`, `V(b) = D(i l)`, `theta_0 = 2 l^2`, as it should be. Complex conjugation for `theta < 0` fixes `Omega` and the lengths.

**Item 2, lower bound.** `x <= 1` forces `k >= 7`, so `theta <= 1` and item 1 applies. `theta >= x^(1/2) - x/(2 pi)` is right. The loss is at most `x/(2 pi) + 5 x^(3/4) <= 6 x^(3/4)`.

**Item 2, upper bound.** `T(b) = v u v^(-1) b` is right, and `||T^j(b) - b|| <= |j| ||u - 1||` also for negative `j`. The commutator on `d_j (x) C^k` is `a T^(j-1)(b) a^(-1) T^j(b)^(-1) = v^(-1)`, and the other commutators give `v` after it, in the right order. For `g = 1`, `v = 1`.
Poisson summation is right for both sums. `(1-2q)/(1+3q) >= 1-5q` holds because `(1-5q)(1+3q) = 1 - 2q - 15q^2`. `q <= exp(-pi^2) < 10^(-4)`. `-Z'/Z <= 1/(2 beta)` has the right direction. The sum is `x^(1/2) + 10 q`.

**Item 3.** Kesten's theorem for the `4g` letters gives `||M|| < 4g` for `g >= 2`. The identification of the Hilbert--Schmidt operators, the pointwise bound by `M|F|`, and the count `sum_s 2||F||^2 = 4g ||F||^2` are right. All `k`, `phi`, `W` and all multiples are covered.

**Numerical test** (`t1.py` in this folder, plain Python, in the quick lane). For `g = 1..6` and `theta = 0.3`: the relator of `V` is a scalar with phase `-0.3`, its translation and rotation parts vanish, all sides have length `l`, and energy/(t_g theta) is 0.963, 0.992, 0.997, 0.998, 0.999, 0.999. The two sums in item 2 obey their bounds for `x = 1, 0.5, 0.1, 0.01, 0.001`. Random polygons obey Lemma 1.

**Sentences and sources.**
- Values of `t_g`, "41 percent", "about `4g/pi`", the angle sum `(4g-2) pi`: right.
- Comtet: volume, year and first page confirmed. I did not get the full paper. Its abstract (INSPIRE) says that closed classical orbits need a sufficiently strong field. Ludewig--Thiang, arXiv:2009.07688, state the spectrum: isolated levels only for field strength above 1/2, and continuous part `[1/4 + B^2, infinity)`. So both sentences on the hyperbolic plane are true. They cite A. Comtet and P. Houston, J. Math. Phys. 26 (1985), 185, for it; adding this reference would be safe, but it is not necessary.
- Kwong, arXiv:2111.13352, Theorem 3: `S(P) - 4 tan(pi/k) F(P) >= 0` with signed area, equality only for the regular polygon; he describes the first-order inequalities as earlier work. Supports the sentence.
- Lazarovich--Levit--Minsky: confirmed. Non-stability in the Frobenius norm: stated in the cited claim.
- My own searches found no energy function of a surface group and no constant `tan(pi/(4g))` in this setting.

### Corrections

All are in the claim, except 6.

1. **(False sentence, must be changed.)** "The picture", last paragraph. The motions of `V(a_m)`, `V(b_m)` do not glue the sides of a regular `4g`-gon in the order `a_1, b_1, a_1^(-1), b_1^(-1), ...` when `g >= 2`.
   Each of them does glue two sides of the regular polygon centred at 0 with inradius `l/2`, but the labels of the `b` sides are shifted: for `g = 2` the order is `a_1, b_2, a_1, b_2, a_2, b_1, a_2, b_1`, and for `g = 3` it is `a_1, b_2, a_1, b_3, a_2, b_3, a_2, b_1, a_3, b_1, a_3, b_2`. No other regular polygon works: its centre must have the same distance from the fixed points of all these motions, and for `g >= 2` only the point 0 has.
   In the polygon with corners `P_j`, whose sides do come in the stated order, the motion that glues side 1 to side 3 is `a_1 b_1 a_1^(-1)`, not `a_1`. Replace the two sentences from "The operators `V` above follow" to "is the identity." by:

   > The operators `V` above follow motions of the Euclidean plane: `a_m` acts as `z -> exp(-i gamma) z + l zeta^(4m-4)`, and `b_m` as `z -> exp(i gamma) (z + l zeta^(4m-3))`. The beginnings of the relator move the point `0` once around the corners of a regular `4g`-gon, and its sides belong in turn to the letters `a_1, b_1, a_1^(-1), b_1^(-1), ...`. If the two sides of each generator are glued, all corners become one point. The angles of the polygon add up to `(4g-2) pi`, a multiple of `2 pi`, so going around this point is the identity.

2. "Matrices": "The best `Psi` is explicit too." It is best only to first order. `Omega` is not an eigenvector of `sum_s (V(s) + V(s)^*)`, because its image is a positive combination of other coherent states, so a better `W` exists. For `g = 1`, `k = 7` the complex conjugate clock and shift matrices of size 7 in place of `V`, with the best vector in place of `Omega`, give energy 0.7967 per dimension, and `V` with the ground state gives 0.8040. Replace by:
   > To first order the best `Psi` is explicit too.

   In the same section replace "and `Psi = phi (x) V`, for suitable `l`." by:
   > and `Psi = phi (x) V` with `l^2 = t_g theta/(2g)`, for `theta > 0`. For `theta < 0` take the complex conjugates of the operators `V`.

3. "Setting": replace "The energy function `e(x)` is the largest `E(phi)/k` for maps" by:
   > The energy function `e(x)` is the supremum of `E(phi)/k` over all `k` and all maps

4. "The picture": "For the same steps it encloses more area than a square." The number of steps differs, so this has no clear meaning. Replace this and the next sentence by:
   > For the same sum of the squares of the steps it encloses more area than a square. So a small phase of the same size costs less energy: in genus two about 41 percent of the cost for the torus.

5. "The picture": sign, and the condition for the smaller error (it is of order `eps |theta|`). Replace "If the relator is a phase `theta`, then `theta` is twice the area that the walk encloses, up to a smaller error, and the energy is half the sum of the squares of the steps. For the torus the walk is a square." by:
   > If the relator is a phase `theta` and the energy is small, then `theta` is, up to its sign and a smaller error, twice the area that the walk encloses, and the energy per dimension is half the sum of the squares of the steps. For the torus the best walk is a square.

6. Proof, item 1, upper bound: `theta = 0` is not mentioned. Replace "For given `theta > 0` choose `l` with `theta_0 = theta`." by:
   > If `theta = 0`, then `phi` is a representation and `E(phi) = 0`. For given `theta > 0` choose `l` with `theta_0 = theta`.

7. "Matrices": the example satisfies `|theta| <= 1` only for `k >= 7`. Replace "Then `theta = 2 pi/k`." by:
   > Then `theta = 2 pi/k`, and `|theta| <= 1` for `k >= 7`.

8. "The picture": replace "The cheapest representations come from a flat plane." by:
   > The representations that are cheapest to first order come from a flat plane.

9. Title: the cost is a first-order statement, "is a square root" holds up to constants, and `pi/4g` is ambiguous. Suggested title:
   > The energy function of a surface group has the order of a square root, and a small phase t as mistake costs about tan(pi/(4g)) |t| per dimension in genus g

   In "Related work" write `tan(pi/(4g))` for `tan(pi/4g)`.

10. Optional, "Related work". A. Dogon and T. Vidick, arXiv:2607.20135, footnote 1, say that a linear bound is known for surface groups in permutations (from the paper of Lazarovich, Levit and Minsky) and that Hilbert--Schmidt stability of surface groups is open. This is a useful contrast with the square root. Possible sentence after the one on permutations:
    > Their bound is linear, and Hilbert--Schmidt stability of surface groups is open (see A. Dogon and T. Vidick, arXiv:2607.20135).

### Weakest point

In the proof: the closing of the polygon in Lemma 2, where all error terms arise. I redid it and it holds with room to spare (`1/6 + 3/2 + 2` instead of 5). The lower bounds say something only for small mistakes: `|theta| < t_g^2/25` in item 1 and `x < (t_g/6)^4` in item 2. This is consistent with the statement, which claims nothing more.
In the text: the paragraph on gluing (correction 1). The sentence "We expect `t_g` to be right for all mistakes" is marked as unproved; I neither found support for it beyond direct sums of scalar mistakes nor a counterexample.

### Search queries

- Comtet "On the Landau levels on the hyperbolic plane" Annals of Physics 173 1987 185 abstract discrete spectrum strong magnetic field
- isoperimetric inequality polygon area sum of squares of side lengths 4 tan(pi/n) regular polygon equality
- surface groups Hilbert-Schmidt stability projective representations dilation quantitative stability rate
- surface group projective unitary representations bottom of spectrum magnetic Laplacian weak field hyperbolic lattice Euclidean isometries regular 4g-gon cone point
- hyperbolic Hofstadter butterfly spectral edge weak magnetic field infinite-dimensional representations surface group Harper operator
- flat cone metric on surface one cone point holonomy representation surface group Euclidean isometries regular 4g-gon angle multiple of 2 pi

Two of these (the fourth and the sixth) name the regular `4g`-gon and Euclidean isometries, which is close to the construction in the claim. They contain no constant and no statement of ours. The second query contains the constant of the published polygon inequality. Pages read: arXiv 2111.13352, 2607.20135, 2009.07688 (text), 1901.07182 (abstract), INSPIRE record 229923.

# Second look at the wording

2026-12-16, asked for by ga-frobenius. Read: the landed claim (four sections, below), item 6 and open problem 3 of `notes/new-branches/twisted-laplacians.md`, and `surface-polygons.svg` with its rendering. I read the new proof of the upper bound in item 2 only to compare the text with it; I did not referee it.

The gluing error is gone. Sentences not listed here are true. In particular I recomputed the turning angles in "Why the walk can be a regular polygon" for `g = 1..5` (`t2.py`): in each block side 3 is side 1 turned by `pi/g`, side 4 is side 2 turned by `pi/g`, `b_m` turns by `pi + pi/g`, `a_m` by the opposite angle, and each block has total turn zero.

## False or misleading, please change

W1. "From matrices to a polygon", *Area*: "since everything else cancels between a letter and its inverse" is not what happens. Only `Im <p_(j-1), p_j>` cancels in that way; the terms with `xi` telescope and give `sin(theta)`. Replace "since everything else cancels between a letter and its inverse." by:
   > because the terms `Im <p_(j-1), p_j>` cancel between a letter and its inverse, and the terms with `xi` telescope to `sin(theta)`.

W2. *The inequality*: "The discrete Fourier transform proves this in two lines, as in the inequalities of Fan, Taussky and Todd." Secondary sources say that Fan, Taussky and Todd argued with eigenvalues of matrices, and that the finite Fourier series is Schoenberg's method. (I saw the sources in search excerpts, not the 1955 paper.) Replace by:
   > The discrete Fourier transform proves this in two lines. The inequality is closely related to those of Fan, Taussky and Todd.

   Optional, in "Related work": I. J. Schoenberg, *The finite Fourier series and elementary geometry*, Amer. Math. Monthly 57 (1950), for the method. Kwong cites it.

W3. "How it differs from the plane": "`4g` steps enclose more area than four" is false for a general walk. Replace by:
   > for the same sum of the squares of the steps, `4g` steps can enclose more area than four.

W4. "A mistake that is not a phase": "branched over the plane" suggests a branched covering in the usual sense. For `g = 2`, for example, the images of the corners are dense in the plane. (`a_1 a_2^(-1)` is a translation by 2 and `[a_1,b_1]` one by `1 + i + i sqrt(2)`, for side 1, and the motions contain the quarter turn as linear part.) Replace "Cover the surface of genus `g` by a flat surface made of regular `4g`-gons, branched over the plane (for `g = 1` it is the plane itself)." by:
   > Cover the surface of genus `g` by a flat surface made of regular `4g`-gons that has a map to the plane which preserves lengths and angles except at the corners (for `g = 1` it is the plane itself).

W5. Same section, last two sentences. The average alone does not give the energy, since the bound contains the square of the number; and the reason why the order of the matrices does not matter is missing. Replace "This is the same number as for a constant magnetic field in the plane, and the order of the matrices does not matter." by:
   > This is the flux of a constant magnetic field through the triangle, measured in fluxes of one cell, as for a phase. The bound uses only how many factors are inserted along an edge, so the order of the matrices does not matter. The number is random, and its variance is at most its mean; this gives the error `x^(3/4)`.

   Also replace "straight away from a center" by "straight away from a chosen center in the plane".

W6. Page, open problem 3. "Which closed walk encloses the most area?" has no answer without fixing the steps, and the answer to "which" is not a constant. "The constant for other groups with one relation" assumes a square root law, but `BS(1,2)` has one relation, `a` occurs three times in it, and its order is `1/log(1/x)^2` (item 2 of the same page). Replace the item by:
   > 3. **Other relations, other polygons.** For a surface group the constant is the answer to a question about polygons: how much area can a closed walk of `4g` steps enclose, if the sum of the squares of the steps is given? Is there such a question for other groups with one relation, for example when the relation is a product of commutators in which letters occur several times? A square root is not the rule: `BS(1,2)` has one relation, and its energy function has another order.

W7. Figure, bottom line. "Twice the area is the phase" does not fit the numbers printed in the figure (area 1 would be the phase 2): the formula is for small polygons, and the areas are relative. Replace by:
   > The sum of the squares of the sides is the same in all three. To first order, the phase in the relation is proportional to the area.

## Small, for precision

W8. "From matrices to a polygon", opening. "No matrices" is unclear, since `phi` is given and `Psi`, `W` are chosen, and the text never says how `xi` comes from them. Replace the first sentence by:
   > This is why, to first order, no `Psi` and no `W` do better than the regular polygon. Given `phi`, `Psi` and `W`, let `s` act on Hilbert--Schmidt operators by `X -> Psi(s) X phi(s)^*`, and take `xi = k^(-1/2) W`. Then `sum_s ||s xi - xi||^2` is the squared error of `Psi` and `W` per dimension, and the relator acts as `exp(-i theta)`.

W9. *Sides*. The apposition can be read as "twice the sum is the energy". Replace the last sentence by:
   > So the sum of the squares of all steps is exactly twice the energy `sum_s ||s xi - xi||^2` of the vector `xi`.

W10. *Closing the walk*: the steps need not have this size. Replace "while the steps have size about `|theta|^(1/2)`" by:
   > while we may assume that the steps have size at most `|theta|^(1/2)`, since otherwise the energy is already large enough

W11. "How it differs from the plane", last sentence. My own wording in correction 8 says too much: that all cheapest representations are of this kind is not proved. Replace by:
   > The representations used here, which are cheapest to first order, come from a flat plane.

W12. Page, item 6, second paragraph. "It" is unclear, "per dimension", "up to sign", the comparison with the square and "`g >= 2`" are missing. Replace the paragraph by:
   > Suppose that the relation holds up to a small phase. Then the relation is a closed walk of `4g` steps. Up to sign, the phase is twice the area that the walk encloses, and the energy per dimension is half the sum of the squares of the steps, both up to smaller errors. No walk does better than the regular `4g`-gon, and for the same sum of squares it encloses more than a square. Other mistakes of the same size cost no more, to first order. For `g >= 2` one might expect the hyperbolic plane here, but in a weak field it has no Landau levels, and its energies stay above a positive bound. The representations used here, which are cheapest to first order, come from motions of a flat plane.

## Figure, checked and right

The labels run clockwise in the order of the relator in all three polygons, and all arrows follow the walk. The polygons are drawn to scale: the sides are 100, 70.7 and 57.7 units, so the sums of squares agree and the areas are 1, 2.41 and 3.73. The title "Same energy, different area" is right. The walk in the claim turns counterclockwise for `theta > 0`; the orientation only changes the sign of the phase.

Search query of this round: Fan Taussky Todd "Discrete analogs of inequalities of Wirtinger" 1955 proof method eigenvalues finite Fourier series Schoenberg.
