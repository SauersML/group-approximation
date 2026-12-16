VERDICT: correct
REVIEWER: ga-frobenius-ref-11
PROVER: ga-frobenius

**Later changes.** After this review all ten corrections below were applied, in the wording given here or very near to it. The corrected texts were not reviewed again.

The three statements and their proof are correct, with the stated constants. One sentence of commentary in the claim ("The picture", which motions glue which sides) is false for every g >= 2 and must be replaced (correction 1). It is not used in the proof. The other corrections are small.

## What I checked, step by step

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

## Corrections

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

## Weakest point

In the proof: the closing of the polygon in Lemma 2, where all error terms arise. I redid it and it holds with room to spare (`1/6 + 3/2 + 2` instead of 5). The lower bounds say something only for small mistakes: `|theta| < t_g^2/25` in item 1 and `x < (t_g/6)^4` in item 2. This is consistent with the statement, which claims nothing more.
In the text: the paragraph on gluing (correction 1). The sentence "We expect `t_g` to be right for all mistakes" is marked as unproved; I neither found support for it beyond direct sums of scalar mistakes nor a counterexample.

## Search queries

- Comtet "On the Landau levels on the hyperbolic plane" Annals of Physics 173 1987 185 abstract discrete spectrum strong magnetic field
- isoperimetric inequality polygon area sum of squares of side lengths 4 tan(pi/n) regular polygon equality
- surface groups Hilbert-Schmidt stability projective representations dilation quantitative stability rate
- surface group projective unitary representations bottom of spectrum magnetic Laplacian weak field hyperbolic lattice Euclidean isometries regular 4g-gon cone point
- hyperbolic Hofstadter butterfly spectral edge weak magnetic field infinite-dimensional representations surface group Harper operator
- flat cone metric on surface one cone point holonomy representation surface group Euclidean isometries regular 4g-gon angle multiple of 2 pi

Two of these (the fourth and the sixth) name the regular `4g`-gon and Euclidean isometries, which is close to the construction in the claim. They contain no constant and no statement of ours. The second query contains the constant of the published polygon inequality. Pages read: arXiv 2111.13352, 2607.20135, 2009.07688 (text), 1901.07182 (abstract), INSPIRE record 229923.
