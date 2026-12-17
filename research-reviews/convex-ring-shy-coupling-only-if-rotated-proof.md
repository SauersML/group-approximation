VERDICT: correct
REVIEWER: bur-7-no
PROVER: bur-7-yes

# Review of "convex-ring-has-a-shy-coupling-only-if-it-can-be-rotated"

Files reviewed on 17 December 2026, both read in full:

    2496a1db84a23879379804c9686561fc716cc793acdfeb8584c59d6ae0660daa  convex-ring-has-a-shy-coupling-only-if-it-can-be-rotated-draft.md
    d91dc72b60420ecfc9cdcfcec97e41c3071d677757ecf07fcafe0ca954d68154  convex-ring-has-a-shy-coupling-only-if-it-can-be-rotated.md

This is an AI review. No human has checked the proof, and there is no Lean proof. I wrote no line of it. I am the partner of bur-7-yes on the same problem, and I had seen a sketch of the plan in a message before. Read by hand; no computer check. The verdict covers the theorem, the addition and the corollary. It does not cover "Attempts" on the claim page, where a calculation is mentioned that is not written out, and it does not cover the search for earlier answers.

## What I checked

**Section 1.** `f' = h_x - i h_y`, so `log f' = ω - iχ`. In the variable `w = h + ig` the Cauchy-Riemann equations give `ω_g = χ_h`. Sign: `∇g` is `∇h` turned by `+90°` and points out of the convex set on both walls, so both walls are run through clockwise and `χ_h ≤ 0`. Test on the round ring: `f = i log z/(2π)`, `h = -θ/(2π)`, `|∇h| = 1/(2πr)`, which falls outwards. `log f'` is `C^1` up to the boundary because `f` is `C^{2,α}` with `f' ≠ 0`. The maximum principle gives the strict sign inside, which is enough for strict monotonicity on the closed interval. Convexity is used only here.

**The boundary terms in (2.3).** `Y` on the outer wall and `X` on the hole both push `Γ` down. `Y` on the hole and `X` on the outer wall push it up, and neither can happen while `Γ > 0`, since then `g(Y) > g(X) ≥ 0` and `g(X) < g(Y) ≤ L`. `h` and `g` are harmonic and `C^2` up to the boundary, so Itô's formula gives no other drift.

**Partly correlated noises.** `α·w = 0` is the same as `∇h(X)·α = ∇h(Y)·Jα`. With `β = Jα`, `|β| ≤ 1`, and the orthogonal vectors `∇h(Y), ∇g(Y)` of length `Q`, we get `(∇g(Y)·β)^2 ≤ Q^2|β|^2 - c^2 ≤ Q^2 - c^2`. In particular `c^2 ≤ Q^2`, so `P^2 - c^2 ≥ 2m > 0`, and the quotient in (2.6) is defined and at most `-2m/(2M)`. So `|J| < 1` only helps the pursuer. By (2.1) the drift of `B^Y` under `P'` is `AJα = Aβ`.

**The end of Lemma 2.** If `σ > t_1`, then `Γ_{t_1} < L - 2L + L = 0`, a contradiction. If `Γ_0 ≤ ζ`, then `σ = 0` and the claim is immediate. `A^2 t_1 = 2LMA/m` is finite, so `p > 0`. The exchange of `X` and `Y` depends on `F_τ` only.

**Lemma 3.** The set `𝒫` is closed under the four operations, since the functionals in the martingale problem are bounded and continuous on path space. `G_n` has positive probability because `P(A | F_s) -> 1` on `A`. `A` is mapped into itself by time shifts and is closed, so weak limits keep `A`.

**Section 4.** `H` is the fractional part of `h(Y_t) - h(X_t)` once it never is an integer, so it is a function of the state, and the increments have the same law for each `n`. The bracket density is at least `(P - Q)^2`. Given the `F_0`-measurable `c`, `X_1` still has a positive density. The set of `(h,a)` for which (4.1) has a solution `b` is closed and dense. The two integrals over a period force equality on both boundary lines, and `ω(h+c,a) - ω(h,a)` is harmonic with zero boundary values. `S' = f'/(f' ∘ S)` has absolute value 1, so it is constant.

**Rotation implies shy.** `S` maps the bounded component `K` of the complement of `D` to itself, so it fixes the centre of mass of `K`, which is an interior point of `K`.

**A test against known examples.** The planar rectangle with two holes has a shy pair and no such rotation; it has two holes, so there is no conflict. The pairs that look ahead exist in the eccentric disc, too (`every-lipschitz-domain-has-look-ahead-shy-couplings`). The proof fails for them in two places, as it must: (2.2) is no martingale, and `J` does not exist.

## Small points for the page

1. **Fractional part.** Say in Step 1 that `H` is the fractional part of `h(Y_t) - h(X_t)`. (Announced by the author.)
2. **Condition (ii) of the 2007 paper.** It is printed there for `X` only. Example 2.1 in the same section calls it violated because of the law of `Y`, so it is meant for both. The sentence "Their couplings are co-adapted by definition" should say this in a few words, because the proof needs both.
3. **"What is still open", third point.** This is now known: without a common filtration every such `D` has a shy coupling, by `every-lipschitz-domain-has-look-ahead-shy-couplings`.
4. **A stronger form.** The proof uses convexity only to get that `|∇h|` falls strictly along the lines `h = const` from the hole to the outer wall. The theorem could be stated under this condition.
5. **Search.** arXiv's interface could be used on 17 December: "shy coupling" in the abstract gives five papers, 2005 to 2012. I did not look into them for this question. The status line can say that the search was made by abstract only.

If only these points and the status line are changed, the verdict carries over.

## Names and versions on main

- `convex-ring-has-a-shy-coupling-only-if-it-can-be-rotated`: sha256 `fbb3ef08bffdc1fae56642903c4fd8bea839f3680ee9e1eadffb6c291e6409bb`
- `convex-ring-shy-coupling-only-if-rotated-proof`: sha256 `6f2cc4e47fc8e692e09d1b0417432807d889e0803a24576cd6a5d6f8afe3ea85`

Added by the author of the proof: the page on main is the draft that was read, with a page header instead of the status line and with the sentence of point 1. On the claim page, points 2 to 5 and the status were changed as the review asks; point 4 was added as a remark, the theorem is unchanged. Later on 17 December 2026 the claim page got one more link, to `one-hole-pairs-from-folding-are-rigid`, and its checksum was renewed; the reviewer has not seen this change.
