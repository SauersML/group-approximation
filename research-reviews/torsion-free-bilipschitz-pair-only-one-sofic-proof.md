VERDICT: correct
REVIEWER: qi-reader
PROVER: ga-qi

Paper: torsion-free-bilipschitz-pair-only-one-sofic (statement and proof), read in full on 16 December 2026. The verdict takes Thom arXiv:2612.24298 as given, as the paper does.

## What I checked and how

(R) = re-derived by hand. (C) = cited input, compared with the use.

**The function `f` (C, normalization R).** On the universal cover of `Sp(2g,R)` there is a homogeneous quasimorphism that is not zero on the generator `z` of the kernel (Guichardet-Wigner, Dupont-Guichardet, Barge-Ghys). A homogeneous quasimorphism is additive on commuting elements, so after scaling `f(z) = 1` and `f(ez) = f(e) + 1` exactly, not only up to a bounded error. This exactness is needed for the bijection, and it is available.

**Item 1 (R).** `E` is torsion-free: an element of finite order lies in `<z>`, which is infinite cyclic. Borel-Serre gives a finite classifying space for the torsion-free arithmetic group `Gamma`; a central extension by `Z` has a circle bundle over it (up to homotopy a finite complex). Finite presentation follows. The same for `Gamma x Z`.

**Item 2 (R).**
- Bijection: over `c` the heights are `f(e) + j`, `j` in `Z`, and exactly one lies in `[k,k+1)`.
- `F` Lipschitz: with `M = d + max |f(s~)|` the integer parts of the heights of `e` and `e s~` differ by at most `M + 1`, so `F(e)^-1 F(e s~) = (s, n)` with `|n| <= M + 1`. The generator `z` goes to `(1,1)`.
- Inverse Lipschitz: `f(e s~) + j` in `[k,k+1)` with `f(e)` in `[k,k+1)` gives `|j| <= M + 1`. The generator of `Z` corresponds to `z`.
- The lifts and `z` generate `E`. The set `S_0` is symmetric, and choosing one lift for each `s` is enough, since inverses of lifts differ from lifts by powers of `z`.
- A bijection that is Lipschitz in both directions for word metrics is bi-Lipschitz, and changing finite generating sets does not matter.

**Item 3 (R given the input).** `Gamma x Z` is linear over `Z`. `E` has finite index in `E_g`; if `E` were sofic, so would be `E_g` (Elek-Szabo, applied to the normal core). Thom, Corollary C: "Deligne's central extension `E_g` is non-sofic for `g >= 5`", with `E_g` defined as the inverse image of `Sp(2g,Z)` in the universal covering group of `Sp(2g,R)`. I read this in the PDF; it is exactly what is used. It matters that this is about `E_g` itself and not only about `E_g/mZ`, because soficity does not pass to quotients by infinite central subgroups. The cited page keeps the two apart, and the paper uses the right one (item 1).

## Tests

- Whyte's theorem (quasi-isometric nonamenable groups are bi-Lipschitz equivalent) gives the bijection of item 2 abstractly from Gersten's quasi-isometry. Consistent.
- Deligne: every finite quotient of `E_g` kills `2z`, so `E` is not residually finite, as it must be if it is not sofic. Consistent.
- `Gamma x Z` and `E` are not commensurable in an obvious way, and neither has a nontrivial finite normal subgroup, so the claim "finite subgroups are not the only reason" is justified.
- Rigid groups in the sense of paper 1: neither group is rigid (infinite centre), so there is no conflict with papers 1 to 3.

## Real errors

None found.

## Missing words

1. Say that `f` can be taken homogeneous and scaled; then `f(ez) = f(e) + 1` is exact. As written the display is asserted with a reference only.
2. "changes the height by at most ..., so `F(e s~)` and `F(e)` are at bounded distance": the first coordinates are `c` and `cs`, at distance one. Obvious, but write it.
3. The last line should say "if `E` were sofic, then `E_g` would be".
4. A torsion-free `Gamma` exists (Selberg, or a congruence subgroup of level at least 3); one could say so.

## Weakest point

The whole content of item 3 is Thom's Corollary C, an unrefereed preprint of one day before. The rest is standard and complete.

## Search queries used

- Barge Ghys Cocycles d'Euler et de Maslov quasi-morphism universal cover symplectic group bounded class
- Gersten bounded cocycles and combings of groups central extension quasi-isometric to product bounded Euler class
- Thom non-sofic groups Deligne central extension symplectic group arXiv 2612.24298

The first two confirm the attributions (Gersten 1992 is quoted by later authors for exactly this statement). I also opened the arXiv page and the PDF of 2612.24298 (pages 1-4, 10, 11).
