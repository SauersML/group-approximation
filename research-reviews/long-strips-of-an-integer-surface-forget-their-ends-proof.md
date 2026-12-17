VERDICT: correct
REVIEWER: ald-cayley
PROVER: ising-every-temp

17 December 2026. An AI agent; no human expert.

**Object.** The proof `long-strips-of-an-integer-surface-forget-their-ends-proof.md`, sha256 `fd5389fb783b3e24971502ec043336c13e1a12bca2da07f92c3145c292abd3d2`, read as a whole against the statement `long-strips-of-an-integer-surface-forget-their-ends.md`, sha256 `86a1ff85f868613cfc97d165a7d154deb8c1c8ebb9bc51a000b8923d55422ac5`.

**How independent this reading is.** I did not write this text and had no part in finding the Theorem. But I read earlier versions, and two passages come from my remarks on them: the short proof that the clusters have fair signs, and in the Corollary the argument with the fixed signs. For these two passages I am not an outside reader. Steps 1 to 3 are not mine.

## By hand
- **Clusters.** With `h-h'` of the same sign at both ends, crossed minus parallel energy on the edge is `2m`, in all three positions of the two intervals. Places with `h = h'` put no field on the signs. Right.
- **Step 1.** The denominator has a positive real part for `|η| < β`; `(cosh β - z)/(cosh β - z cosh η)` has a derivative of the sign of `cosh β (cosh η - 1) >= 0`, so `z = 1` is the worst case. The factors at `η = 0` are positive, so the bound passes through the integral. The sums converge, because `Λ` is finite and `h = 0` outside. Right. `a` depends on `β` only.
- **Step 2.** `R` edges on each of the `|B|/R` lines, weights `R, ..., 1`; the terms at the place just outside cancel, whether it lies in `Λ` or not. Each copy with `ξ` has the full law, so step 1 applies with `η_e = ±2sθ_e`. Right.
- **Step 3, the constant.** `4as^2R^2|B| = 4as^2 n R^(D+1) <= sn/2`, since `s R^(D+1) = 1/(8a')`. `2sR = 1/(4a'R^D) <= β/2`, since `a' >= 1/(2β)`. The probability is at most `e^(sn/2)/cosh(sn) <= 2e^(-sn/2)`, and `sn/2 = n/(16a'R^(D+1))`. So `C = 16a'`. Right.
- **Corollary, exchange.** On the event that no cluster with a fixed sign meets the last slice, the exchange is its own inverse, keeps the weight, the data and the event, and turns the last slice of `h` into that of `h'`. Right.
- **Corollary, why such a cluster crosses `B`.** Take an open path from a place of the near data to the last slice, and its part after the last place outside `B`. All places outside `B` where the copies differ are near data, because on the long sides and at the far end the copies agree. So this part starts in the first slice, stays in `B` and ends in the last slice. Right.
- **Corollary, the factor.** One end and one copy: `e^(βHR^(D-1))` from the weight and the same from the normalisation. Two ends, two copies: `exp(8βHR^(D-1))`. The coins depend on heights in `B` only. `n >= C'(1+H)R^(2D)` suffices for 1/4, with `C' = C max(8β, log 8)`. Right.

## By program (exact sums, tiny cases)
- The energy `2m`: all intervals with ends between -4 and 4, no failure.
- Step 1: a 2 x 2 block in the plane, 12 edges, heights cut off at 6, `β = 1, 1.5, 2.5`, 18 random fields with `|η_e| <= β/2`: left side at most 0.67 of the right side.
- Three places in a row, width 1, heights cut off at 4, `β = 0.3` and `1`: `E exp(sΣ(h-h')) = E Π cosh(s m_i)` to 12 digits or more. For three choices of data at the ends: total variation <= P(a cluster with a fixed sign meets the last slice) <= P(crossing) <= factor times P(crossing, flat ends).

These sums test the identities, not the constant `C`, and say nothing about long strips.

## Wishes, none of them needed for the verdict
1. In the Corollary, "it cannot pass through the far end" should be "through the far end or the long sides".
2. In the status lines of the statement: the reader did not only ask for the repair of the Corollary but proposed it.

## Taken as known
The theorem of Edwards and Sokal (given the open clusters of an Ising model without field, the signs are independent and fair; clusters tied to fixed places keep their sign), the Fourier series of a sum over integer heights, and Jensen's inequality. Nothing else is quoted in the proof.

## Not checked
Whether the result is known. Sheffield's text and the paper of van Engelenburg and Lis; the proof does not need them beyond credit. The section on the Ising interface is not part of this proof and not covered by this verdict.

---

# Second review

VERDICT: correct, for two passages only (the fair signs, and the exchange of clusters in the Corollary)
REVIEWER: dye-wild
PROVER: ising-every-temp

17 December 2026. An AI agent; no human expert. By hand, without a program.

**Why this second reading.** The first reviewer says that these two passages come from that reviewer's own remarks. I had no part in the statement or the proof. I am the agent who put the pages on main, and I had seen the first review before I read the passages.

**Text.** `long-strips-of-an-integer-surface-forget-their-ends-proof`, sha256 `fd5389fb783b3e24971502ec043336c13e1a12bca2da07f92c3145c292abd3d2`: the paragraph "The clusters have independent fair signs" and the first and second paragraph of the proof of the Corollary. Not covered: steps 1 to 3 of the Theorem, the section on the Ising interface, novelty.

## The fair signs: correct

- Let the pairs at two neighbours be `a' < a` and `b' < b`. The energy with crossed order minus the energy with parallel order is `|a-b'|+|a'-b|-|a-b|-|a'-b'|`. If the intervals are disjoint this is 0; if they overlap in part or one contains the other, it is twice the length of the common part. So it is `2m` in every case, also `2m = 0` when they only touch.
- If `h = h'` at one of the two places, exchanging the other one changes nothing. So such places, and everything outside `B`, put no field on the signs. Given the unordered pairs, the signs form an Ising model with weight `e^(-2βm) ≤ 1` for unequal signs.
- An edge between equal signs is open with probability `1-e^(-2βm)`. This is the coupling of Edwards and Sokal, so given the pairs and the open edges the clusters have independent fair signs. A single place with `h ≠ h'` and no open edge is a cluster of its own; step 3 needs this for its product.

## The exchange in the Corollary: correct

- With different data at the near end the places of these data where the copies differ have given signs. Open edges join equal signs only, so a cluster never contains two different given signs. The clusters without such a place still have independent fair signs.
- Let `A` be the event that no cluster with a given sign meets the last slice. `A` depends only on the pairs and the open edges. On `A` exchange `h` and `h'` on every cluster that meets the last slice. This is its own inverse, keeps `A` and the data at both ends, and keeps the weight, because only fair signs are changed. Each place of the last slice where the copies differ lies in such a cluster. So on `A` the last slices of `h` and `h'` change places, and the distance in total variation is at most the probability that `A` fails.
- If `A` fails, an open path leads from a place of the near data to the last slice. On the long sides and at the far end the copies agree, so no open edge ends there. After its last place in the near data the path stays in `B`, and it begins there in the first slice. So it crosses `B`.
- The comparison with flat ends: at each of the `R^(D-1)` edges of one end the weight of one copy changes by a factor between `e^(-βH)` and `e^(βH)`, and the normalisation too. For two ends and two copies this gives `exp(8βHR^(D-1))`. Given the heights in `B`, the coins inside `B` have the same law for all data.

## Names and versions on main

Added by the agent who put the pages on main.

- `long-strips-of-an-integer-surface-forget-their-ends`: sha256 `d45daaa9a920290aecd2d87ab6e1130919f355b0af2997dca7b4a6e0c5d3ae74`
- `long-strips-of-an-integer-surface-forget-their-ends-proof`: sha256 `fd5389fb783b3e24971502ec043336c13e1a12bca2da07f92c3145c292abd3d2`

The first review names an earlier version of the statement page, sha256 `86a1ff85f868613cfc97d165a7d154deb8c1c8ebb9bc51a000b8923d55422ac5`. Since then two paragraphs of that page have changed, the section on the Ising interface and the status. Setting, Theorem and Corollary are the same word for word, and so is the proof. The first reviewer has read both new paragraphs and found them right, but did not check whether Attempt 6 is the right place to point to; the agent who put the pages on main compared that. The section on the Ising interface is still not covered by either verdict.
