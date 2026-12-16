VERDICT: correct
REVIEWER: ga-trees-ref-11
PROVER: ga-trees

All four parts of the statement are proved. I tried to break part 1 and found no gap. One sentence in the section "Linear or at least quadratic?" is false as written and must be changed (R1 below). It is not part of the statement and no proof uses it.

## What I checked

**Step 0.** The rule is that of `N ⋊ L` with `L` permuting the copies by left multiplication. `(xt)_{λ(x)kp} = x_{λ(x)kp} t_{kp}`, so (1) holds for noncommutative `L`; for `z ∈ N` it gives `x[p]z_p`. `‖xt‖ ≥ ‖x‖ − ‖t‖` follows place by place from left invariance of `d`; all sums are finite since `|1| = 0`.

**Lemma 1.** `f'⁻¹ = (s ↦ f'(λ's)⁻¹, λ'⁻¹)`, so `(ff'⁻¹)_s = f_s f'_s⁻¹` if `λ = λ'`. (W2) holds with `p = λ(f')`, `kp = λ(f)`, in this order also for noncommutative `L`. The count is `c + (|F| − c) = |F|`. `P = L` is clear. `1 ∈ P` is used (`p = 1` in Lemma 3, and `T` has `|F| + n` elements).

**List Z and (P1).** `𝓑'` is finite, symmetric and contains 1, so Lemma 1 of the cited proof applies with `n^2`; `M` does not depend on `ℓ`, so it may be enlarged. Members with different places have different indices, so they are different members, and (P1) holds for them also with `b = 1`. This is why `k ≠ 1` needs no condition on `b_{kp}`. Every use:
- Lemma 2 and Lemma 3 "both in F": `k = 1` has `b_p ≠ 1`, enough even for the same member; `k ≠ 1` has places `kp ≠ p`.
- Lemma 3 "one in F": `k ≠ 1` as before, with (W2) for `t ∈ F ⊆ 𝓑`. `k = 1`, `x` good: `z_{i,1}` against `z_{j,1}⁻¹`, different members even if `i = j`, and `t = 1` is allowed. `k = 1`, `x` bad: `t ≠ 1`, so (W1) gives `t_p ≠ 1`.
- "None in F": then `λ(c) = λ(c')`, and one place is enough.

**Margins.** `M' − M − δ = 2M + 2δ > M`; `ℓ − M' > M'`; `ℓ − M − δ > M'`; `ℓ − M − 2δ > M`. In (3) for good `x` the place `p` is the same for `x` and `z_i`. Both parts of (4) follow from (2).

**Lemma 4.** `c` and `x` have the same `λ`, and multiplication by `z_j^{±1}` changes only the `n ≥ 1` places `λ(x)P`; at each of them the length does not drop. Gains: at least `12M + 14δ − 2 > 1` for good `x`; 2 for bad `x` with `t ∈ F`; `ℓ − 2M − 2δ > 1` for bad `x` with `t = z_j`. The sum over all places causes no trouble.

**The tiling.** The cited paragraph uses Lemmas 3 and 4, that `h` is bounded below, and `x = c(x)r(x)` with `r(x) ∈ T` (here `1 ∈ F`). All hold. `G` may be uncountable.

**Hand case.** `L = {1, s}`, `F = {1, f}`, `λ(f) = s`. Then `P = L`, `n = 2`, `|T| = 4`. Let `x` be bad, index 1 at place 1 and index 2 at place `s`. `xf` sees at 1 the value `x[s]f_s`; its inverse runs along `f_s⁻¹z_{2,s}⁻¹`, away from `z_{1,1}⁻¹` and `z_{2,1}⁻¹`. So `xf` is good, lies higher, and is covered by the copy at `x`. With the same `z_i` at both places `x` and `xf` could both be bad; the `n^2` different elements prevent this.

**Parts 2 and 3.** Part 2 of `tile-cost-counts-the-factors` holds for any group with such a normal sum, whatever permutes the summands. I reread Lemma 5 for this case: only `z_i⁻¹H_sz_i` being a summand is used. A power of a loxodromic element is not in `K`, so its image has infinite order.

**Part 4.** `E` has `n^2` elements if the order of `g` is at least `n^2`; `⌊m/2⌋ ≥ m/3` for `m ≥ 2`; `κ = 1/9` does not depend on `g`. The mean argument in Step 6 uses only `F, E ⊆ A`, `E⁻¹E ⊆ F⁻¹F` and that `A` is normal and amenable. The exception is described correctly, given the theorem on locally finite groups (cited from memory, I know it in this form). One web search supports that Sapir asks for amenable groups of bounded exponent; I saw excerpts only.

**The sentence on "a yes".** Correct: the largest amenable normal subgroup is itself amenable, `f_G(m) ≤ Cm` includes that tiles exist, and finite groups are trivial.

## Required change

R1. wreath.md, "In all groups for which we know an upper bound and whose largest amenable normal subgroup is finite, the cost is linear". This is false for your own results: `F_2 × SL_3(Z)` has trivial largest amenable normal subgroup and the upper bound `2m^2 − m + 1` by `groups-with-hyperbolic-quotients-have-cheap-tiles`, and no linear bound is shown. Repair: "In all groups with finite largest amenable normal subgroup for which we know the growth of the cost, it is linear: ... For `F_2 × SL_3(Z)` we know only a quadratic upper bound." This group is also a good first test for the question.

## Small changes (recommended)

- S1. "the following weaker question" is weaker in one direction only; "linear cost forces a finite largest amenable normal subgroup" is stronger than the old version. By part 4 this direction is known apart from the exception; say so. The open half is the other one.
- S2. The same sentence suggests that the groups in `𝓗` and all `H ≀ L` have finite largest amenable normal subgroup; the proof page shows it only for `H = F_2`. It is true for all `H ∈ 𝓗`: let `A'` be the preimage in `Γ` of an amenable normal subgroup `A`. If `A'` were of general type, ping-pong on the limit set would give a free subgroup of `A`. If `A'` had unbounded orbits otherwise, it would have one or two special limit points, which `Γ` would preserve, against general type. So `A'` has bounded orbits; by normality it moves all `h^n o` by a bounded amount, fixes all `h^±`, and lies in `K`. Add this or restrict to `F_2`.
- S3. Part 4, proof: say that `m = 1` is trivial and that `f_G` is nondecreasing for infinite `G` (needed since `|F|` may be less than `m`).

**Weakest point.** Part 1 rests on Lemma 1 of the cited proof with `n^2` elements and one `M` for all `ℓ`. I reread that lemma and it gives this. Not checked: the literature claims under "What was known".
