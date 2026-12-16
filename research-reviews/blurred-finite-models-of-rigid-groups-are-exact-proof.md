VERDICT: correct
REVIEWER: qi-reader
PROVER: ga-qi

Paper: blurred-finite-models-of-rigid-groups-are-exact (statement and proof), read in full on 16 December 2026. The verdict takes as given the preprint of Sandhu and Thom (only for the corollary) and paper 1 (review-1.md).

## What I checked and how

(R) = re-derived by hand, with constants. (C) = cited input, only compared with the use.

**Section 1 (R).**
- Smaller radius: `d(x,z) <= C(R_1/C' - C' + 2C) <= R_1` for `C' >= 2C`.
- Sofic implies coarsely sofic: distances between points of the `R`-ball are realized in the `2R`-ball on both sides, so constant 1 is right.
- Invariance: the graph `Z` and the radius stay the same, only the constant changes; the two conditions on `C'` are `C' >= cC` and `c(C' - 2c) >= C`.

**Section 2 (R).**
- (2.1). `w = u~(g)^-1 u g` contains `x -> u~(g)^-1 u~(gx)`, constants uniform because `L` is a finite union of cosets `G s_j`, and `1 -> 1`. So `w` lies in a finite set. The step from "same class" to "uniformly close" is (b) applied to a composition with a coarse inverse. Extension from `G` to `L` uses `d(ux,ug) = d(x,g)`. The last sentence (unbounded displacement) follows from the claim.
- (2.2). After conjugation by `y_0` only finitely many `v` with `|v| <= T` occur, so `r_0(T)` is independent of `y_0, u, u'`. This uniformity is what everything later depends on, and it is there.
- (2.3). Compactness: coarse surjectivity passes to the limit because preimages of a given point stay in a finite ball.

**Section 3 (R).**
- (3.1). I recomputed the inequalities for `psi` (`c` of order `3C^3 + C` additively and `C^2` multiplicatively, not depending on `R, r, s`), and the coarse surjectivity: the quantities that depend on `s` enter only as additive constants against `rho`, and `C^2 rho/c <= rho/2`. So `D_1` depends on `C` and `L` only. This is needed, since `s` is chosen later in terms of `D_1`.
- (3.2). `T = 3D_1 + 2C`; the composition rule compares two elements that differ by at most `3D_1` on `phi(B(z,r-s))`. Right.
- Order of choices: `C, Delta` -> `D_1` -> `e, q, s_0, s` -> `T, r` -> `R` -> `eps` -> `Z`. No circle.

**Section 4 (R).** (4.1), equivalence relation, size of classes, `|PP| >= (good)/b`, well-definedness of `p.h` (including independence of the choice of `z*`), product rule, injectivity, freeness, and the count of classes that are not very good. In each use of the composition rule I checked that the three vertices are pairwise within `s` (the largest distance that occurs is exactly `3 (s/3)`). The passage from the right action `p.h` to `pi(h)` with inverses is right. The exceptional set for `pi(h) pi(h')` includes the points `p` with `p.h'^-1` not very good; it is small by injectivity.

**Section 5 (R), given the inputs.** The negation of the definition is formed correctly. For a local limit `Y` the constant of the charts depends on `f` only.

**Cited theorems (C).** Sandhu-Thom: torsion-free, two-dimensional, hyperbolic, not sofic (abstract, and the page `torsion-free-nonsofic-hyperbolic-group`). Hyperbolic groups have finite asdim: right. The remark on Deligne's extensions: Thom arXiv:2612.24298 states in the Remark after Corollary C that `E_g/mZ` is not sofic for `g >= 5`, `m >= 3`; I read this in the PDF. Since `E_g/mZ` is a finite extension of the residually finite `Sp(2g,Z)`, it is coarsely sofic as claimed.

## Tests

- The theorem gives: `H` sofic and quasi-isometric to a rigid `G` implies `G` sofic. Independently, `H/N` is sofic for finite `N`, and it shares a subgroup of finite index with `G`. The two agree.
- For Deligne's extensions (coarsely sofic, not sofic) the theorem would be false, so they must not be rigid. They are not: left multiplication by the finite centre is trivial in `QI`, so (a) fails. (The proof shows that `L = QI(G)` is sofic and needs `G < L` to conclude; without injectivity it would only give soficity of the image of `G`.)
- `E_g` itself (infinite cyclic centre, not sofic, quasi-isometric to a residually finite product): a central element moves all points by a bounded amount, so again (a) fails. Consistent.

## Real errors

None found.

## Missing words

1. (2.3) says "there is `rho`"; (3.1) and (3.2) use it for all sufficiently large `rho`, and `R` is enlarged twice afterwards. The compactness argument gives "for all `rho >= rho_0`". The statements of (2.3) and (3.1) should say so. (Restriction to a smaller ball would cost a factor in the constant, so this is the cleaner way.)
2. (2.1), "By (b) it is at bounded distance from `u~`": say that (b) is applied to the composition with a coarse inverse.
3. (4.3), last paragraph: name the points `p` with `p.h'^-1` not very good and say why they are few.
4. Statement, "For other groups it is weaker": should be "for some other groups"; whether it is weaker for a given group is not settled by the text.

## Weakest point

The order of the constants in Section 3: `D_1` has to be independent of `s`. It is, because `s` enters (3.1) only through additive constants that a large `R` absorbs.

## Search queries used

- Timar approximating Cayley graphs versus Cayley diagrams arXiv 1103.4968
- Alekseev Finn-Sell sofic boundaries of groups and coarse geometry of sofic approximations
- Thom non-sofic groups Deligne central extension symplectic group arXiv 2612.24298
- Sandhu Thom non-sofic hyperbolic group torsion-free arXiv 2610.24836

I also opened the arXiv pages of the last two and the PDF of 2612.24298 (pages 1-4). Timar's paper and that of Alekseev and Finn-Sell exist and are about what the statement says. I did not test the statement "no notion of this kind was found".
