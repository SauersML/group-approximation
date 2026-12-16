---
rg: 2
id: op-kalai-mirror-axis
kind: claim
title: A centrally symmetric polytope with a reflection group acting irreducibly on a hyperplane has at least 3^d faces
---
**Statement.** Faces are nonempty and `P` is a face of itself. Let `P ⊂ R^d`, `d >= 2`, be a convex polytope with interior points and `P = -P`. Let `W` be a finite reflection group that maps `P` to itself and whose fixed space is a line `L` (so its mirrors have exactly this line in common). Let `H` be the hyperplane orthogonal to `L`.

(a) Let `W_1, …, W_q` be the irreducible components of `W`, and `r_i` the number of rays (one-dimensional cones) into which the mirrors of `W_i` cut the space of `W_i`. Then `P` has at least `3(1 + r_1)(1 + r_2)…(1 + r_q)` faces.

(b) If `W` acts irreducibly on `H`, then `P` has at least `3^d` faces.

**The picture.** The mirrors stand around the axis `L` like the pages of an open book, and cut `H` into cones. Over each ray of `H` the polytope has at least three faces: one that looks up, one at the side, one that looks down. The reason: a single face, or two faces of which one contains the other, cannot reach from the top to the bottom, because by central symmetry the polytope is as wide at height `-s` as at height `s`. If there are at least `3^{d-1} - 1` rays in `H`, this is enough. The types `A_n` and `D_n` with odd `n` have fewer rays, and there further cones have to help.

**What is proved, cited, open.** Proved here, in [[op-kalai-mirror-axis-proof]]: (a), and (b) for the types `D_n` with `n` odd, `E_6`, `I_2(p)` with `p` odd. For the type `A_n`, (b) is [[op-kalai-permutation-polytopes]]. For the groups that contain `-1` on `H`, there is a further mirror `H`, and (b) follows from [[op-kalai-mirror-polytopes]]. For reducible `W` the bound `3^d` is proved in [[op-kalai-common-line]], with one exception. Open: this exception, and polytopes whose mirrors have a plane or more in common.

**Earlier results.** For `d <= 4` the bound is known for all centrally symmetric polytopes (Sanyal–Werner–Ziegler, https://arxiv.org/abs/0708.3661), and for `d` perpendicular mirrors in all dimensions (Chambers–Portnoy, https://arxiv.org/abs/2211.09215; Sanyal–Winter, https://arxiv.org/abs/2308.02909). For `d = 5` and all centrally symmetric polytopes there is a manuscript of October 2026 by K. Kitamura with a Lean proof (https://github.com/KitaKen1/kalai-three-pow-five); this is a claim that we have not checked, and nothing here uses it.

**Searched (2026-12-16):** as for [[op-kalai-mirror-polytopes]]. We found no earlier answer for groups without `-1`.

## Attempts

1. **The remaining reducible groups.** (Done since, with one exception, in [[op-kalai-common-line]]: by sliding the middle block instead of comparing profiles.) For `W = S_{m_1} × … × S_{m_q}` the methods here and in [[op-kalai-mirror-polytopes-proof]] together give at least `Π w(m_i) + 2 Π (2^{m_i} - 1)` faces, with `w(m)` as in [[op-kalai-mirror-polytopes]] (c). This is a sketch, not written out: one face for each cone used there, and two more for each cone with at most one ray from each component. It would be enough for `(m_1,m_2) = (3,3), (3,5), (5,5)`, but not for `(3,4)`, `(4,4)` or `(4,5)`. *What would revive it:* the comparison of profiles as in [[op-kalai-permutation-polytopes-proof]] with a second component present.
