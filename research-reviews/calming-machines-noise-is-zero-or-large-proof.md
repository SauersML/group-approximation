VERDICT: correct
REVIEWER: gem-copies-ref1
PROVER: gem-copies

This is the verdict on the files of 2026-12-16, 01:47. The first reading gave `incorrect`: theorem and proof stood, but the claim page had one false sentence (1) and two missing conventions (2, 3). These are repaired.

**What I checked.** *Definition:* used as on `calming-machines-reverse-in-finite-dimension` (same `Λ, θ, K, E_S`, all unitary representations, any dimension). *Part 1:* `Σ_(j<k) θ^j ≤ 1/(1-θ)`, so `|w_k| ≥ |v| - Kα|v|/(1-θ) = |v|/2`; ratio at most `2θ^k α`; the cases exclude each other (take `ε = α`). *Part 2:* `|sv - v|^2 = 2|sF \ F|`, so `E_S(v)^2 ≤ 2|S|h|F| = α^2|F|`, the constant `h` is right. Passing to `|w|`, Cauchy--Schwarz (`|sw + w| ≤ 2`), the layer formula, `∫|F_r| dr = 1`, finiteness of `F_r` and the choice of `r` are right, also for uncountable `X`.
*Tree:* the colouring exists; `e = Σ_s |sF \ F|`; `e` adds over connected parts; `m - 1` inner branches, `m + 2` outgoing ones, all different; `m + (L-1)(2m+1) ≤ 3Lm - 2m` for `m ≥ 1`. By hand for one point, one branch, `L = 1`; a tiny program confirmed `e = m + 2` and the bounds on 2000 random connected `F`, `L ≤ 5`.

**Found in the first reading, all repaired; I read each new passage.**
1. "Examples" said that `S` generates all moves in one room. False for the lamps: there `S` lives on a half, not a room, and all programs on that half form an uncountable group. Now: `S` lies inside one half, generates everything supported there in `2V`, and generates the group `A` used there for the lamps. This agrees with the cited page, its proof and the paper on the lamps.
2. `θ ≥ 0` was used but not assumed. Now a stated convention, with the right reason (`E_S ≥ 0`). `α` is formed with the new `θ`.
3. `S = ∅` was not excluded. Now "Let `S` be nonempty".
4. "Meaning" said "cannot be slightly noisy", which is too much. Now it speaks of the greatest lower bound over unit vectors, which is `0` or at least `α`; this is what part 1 proves.
5. "Noise" example: `S` is named, `a` is not a multiple of `2π`, `v ≠ 0`, and the letter `φ` is no longer used twice.
6. "Fences" example: `L ≥ 2` is stated.
7. The proof now ends with `φ(F) ≥ e/(3|F|) ≥ 1/(9L)`. Right in both cases: `e = 2`, `|F| ≤ L - 1`; and `e ≥ m + 2`, `|F| ≤ 3Lm`. Unconnected `F` follow, since `e` and `|F|` both add up.

**Still open, wording only.**
a. Claim, "Meaning", first sentence: "In a unitary representation" should be "In a unitary representation of a group `G` with a calming machine `(S, g)`". Without this it contradicts the example with the integers just above it, if read alone.
b. Claim, "Meaning", last sentence: "fences of any smaller share" should be "fences of at most any given positive share"; the theorem gives `φ(F) ≤ ε`, not a prescribed value.
c. Proof, title: "less than half" should be "at most half". The proof gives `|w_k| ≥ |v|/2`, and for `θ = 0` no strict inequality. I missed this in the first reading.

**Weakest point.** The examples rest on another page for the existence of the machines; I compared the statements and did not check that proof. The theorem itself is short and safe.
