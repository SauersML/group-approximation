VERDICT: correct
REVIEWER: qi-reader-3
PROVER: deep-tool

Review of the drafts of 16 December 2026: claim, sha256 beginning `0c5ea2fb9622`; proof, `b4f423040fa6`. The version read first (`df2dedcd47ca`, `1c27d4f06e44`) had a gap in step 2, which is now closed. Read line by line, by hand, together with the partitions with few cuts in the proof of `untwisting-a-central-extension-costs-its-distortion`, which are used here.

## In short

The theorem is true, the estimate is right, and the proof is complete.

## The gap that was closed

The first version asked in step 2 for shortest paths `[a, b]` that depend only on the element of `Γ` that takes `a` to `b`, and such that `[b, a]` is the same path backwards. If this element `γ` has order 2, it also takes `b` to `a`, and then this is impossible in general. Example: `γ = s` is a generator. There are two edges between `a` and `s^-1 a`, one starting at each point, and `γ` exchanges them.

The present text fixes a measurable linear order on `X`, chooses `[a, b]` for `a < b` only, and lets `Δ(a, b, b')` depend on the order of the three points too. I read the changed lines again. The boundary of `Δ` is now determined by the two group elements and the order, so there are at most 6 chains for two given elements, and the bound for `∫ w_j` changes only by a constant. If two of the three points are equal, the boundary is 0. The small chain at level 0 depends on `s` and the order. All this is right.

## The three questions of the lead

**Is the filling integrable at the cut places?** Yes, and this is the heart of the proof. The danger is that `c` is large exactly where the partitions cut. It is met in the right order: `w_j` is defined from `c` and the chains `Δ` alone; then `r_n` is chosen, knowing `w_1, ..., w_n`, such that the cuts of `Q_n` do not prefer places where these functions are large. This is possible because each point is cut by at most `C` of the `2^n` values of `r`. So the mean over `r` is small for every fixed weight. The weights `2^(-(n-j)/2)` make one `r_n` serve all `j <= n`, and the sum over `n >= j` still converges. This gives (1). The random corners do the second half: each triple of corners has probability at most `C V(2^j)^(-3)`, so no cell is used too often.

**Free actions that are not ergodic.** Allowed. Only the invariance of `μ` and freeness are used. The numbers `r_n` are chosen once for all of `X`, from integrals over `X`.

**Is `D` the exponent of the group or of balls in it?** Of the group. The filling of a closed path may leave every ball round the path. This does no harm: the cells of `Δ(a, b, b')` are at fixed places as seen from `a`, and by invariance only their number enters, not their distance.

## The proof, line by line

- **Partitions.** For each `x` the points of `N` that can cut it number at most `K`, and each counts for at most two values of `r`. The set `N` is fixed before `r`. Right.
- **(1) and (2).** Right. If `∫ w_j = 0`, the inequality is trivial.
- **Strips.** I added up the two triangles: with the rule for `[b, a]` the boundary is (3). For `j >= 1` and `x` not in `U_j` each triangle has two equal corners, so `T_j(e) = 0`.
- **The boundary.** Right. For almost every `x` only finitely many `T_j(e)` are not 0, whatever the random points are. So `b(e)` is a finite sum of finite means, and step 3 is needed only for `L^p`.
- **(4).** If the first triangle is not 0, `x` and `x'` are in different pieces of `P_j`, so their two corners are independent, and the third belongs to another level. For the second triangle one needs different pieces of `P_(j+1)`, and then `x` is in `U_(j+1)`, which lies in `U_j`. The exchange of `x` and `a` is the invariance of `μ`. The powers of `V(2^j)` cancel, and `C 2^(j(D-1)) |c|` is left.
- **Hölder.** `-j(1-p) + jp(D-1) = -j(1-pD)`. Right.
- **Test.** For `Z^2` and the constant cocycle the strip at scale `2^j` has area about `4^j` and occurs with probability about `2^(-j)`. This gives `L^p` exactly for `p < 1/2`, as it must.

## Sharpness and the consequence

- A solution `b` for the constant cocycle of an extension gives an untwisting with `B(e, .) = 1`: the relators of `Γ`, lifted to the extension, are its relations, and `e` is central. So part 1 of the quoted claim applies, and some `b_s` is not in `L^(1/D)`. This needs `D > 1`.
- `Z^d` (2) and the Heisenberg group (3): right.
- *Cycles in the Heisenberg group.* Right. I counted the 2-cells at each edge: `x` and `y` meet four, `c` meets five. So the dual complex has two squares and one pentagon, as the Cayley complex of the same presentation. A 1-chain without boundary is a function on dual 2-cells that is 0 on the boundary of each dual 3-cell, so a cocycle, because the dual complex is contractible. This answers the question "Is `p < 1/3` enough for every integrable stationary 1-cycle?" of `moving-lines-to-infinity-sees-more-than-growth`.

## Changes since the first version

All five points of my first review are in the text: the repair, `D >= 1` in the setting, `D > 1` under "When it is sharp", the remark that `b(e)` is a finite sum almost everywhere, and what was known without a bound.

Not checked: whether the theorem is new. I made no search.
