---
rg: 2
id: thompson-f-ramsey-amplification-needs-unbounded-tower-overhead
kind: claim
title: In Thompson's F, amplifying 1/2-Ramsey balls to (1/u)-Ramsey balls costs more than any bounded number of exponentials over the Ramsey function
refuted_by:
  - thompson-f-coarse-reiter-radius-is-one-ramsey-call-away
distinct_from:
  thompson-f-ramsey-function-iterates-reach-towers: that proves the transfer and the fork (Proposition D); this is the open branch of the fork on which an elementary Ramsey function can live, the negation of AMP.
  moore-ramsey-criterion-for-amenability: that imports the composition bound R̃(m, ε) ≤ R^p(m); this asks whether, in F, no fixed-height tower can replace that composition.
  thompson-f-is-amenable: that is the root; this claim implies it (see the route thompson-f-amenable-via-costly-ramsey-amplification) and is strictly stronger unless AMP fails in F.
---

**REFUTED** by `thompson-f-coarse-reiter-radius-is-one-ramsey-call-away`, as the header of this page already records; see there for how far that proof has been checked. (Status line added 2026-12-16; what follows was written while this was open.)

**OPEN.** Notation is as in `moore-ramsey-criterion-for-amenability`, with `S = {x_0, x_1}`, `R = R_{F,S}`, `R̃ = R̃_{F,S}`
and `exp_D` the `D`-fold tower. Values may be `∞`, with `exp_D(∞) = ∞`.

**Statement (¬AMP).** For every integer `D ≥ 0` there are integers `m, u ≥ 1` with

`R̃(m, 1/u) > exp_D(R(exp_D(m+u)) + u)`.

For a fixed `D`, *AMP(D)* denotes the reverse inequality for all `m, u ≥ 1`, as in Proposition D of
`thompson-f-ramsey-function-iterates-reach-towers`. The claim is that AMP(D) fails for every `D`.

**It implies amenability of F.** A strict inequality forces the right side to be finite, so `R(exp_D(m_D+u_D)) < ∞`
for every `D`. Since `exp_D(m_D+u_D) ≥ exp_D(1)` is unbounded in `D`, and `R` is nondecreasing (monotonicity in `A`),
`R(M) < ∞` for every `M`. By Theorem 1.3 (2)⇒(4) of the imported criterion, `F` is amenable. If `F` is not amenable,
both sides are `∞`, AMP(D) holds trivially for every `D`, and this claim is false.

**Why it matters.** This is the independent prerequisite of Moore's "moderate rate" program.
- *Necessary for elementary Ramsey radii.* By Proposition D, if `R_F` is elementary then this claim holds. It is the
  only branch on which the elementary band of Proposition C can be inhabited.
- *If false* (AMP(D) holds for some `D`). Then either `F` is non-amenable or `R_F` is not elementary. The Ramsey
  reformulation is then pinned to the Følner tower like every other reformulation in the graph, and Moore's hope in
  Section 7 of *Amenability and Ramsey theory* dies.
- *If true.* `F` is amenable, and the composition depth in (3⇒4) of Moore's Theorem 2.1 is genuinely needed in `F`.
  An inductive construction of 1/2-Ramsey sets of elementary radius would then be a route that is not quantitatively
  as hard as building Følner sets directly.

**Known facts.**
- AMP(D) holds, with `D` depending on the group, in every amenable group whose function `F_{G,S}(m, ε)` is bounded
  by a fixed tower in `m + 1/ε`. The trivial chain `R̃ ≤ F_{G,S}` quoted in Moore's Section 3 gives it. So ¬AMP can
  only hold in groups with non-elementary Følner functions, and `F` is the finitely presented candidate.
- Naive majority amplification does not visibly give AMP. The idea is to take `u` 1/2-Ramsey witnesses and average
  their measures. But a witness is chosen after the coloring `E`, and the thresholds `E = {f ≥ t}` depend on the
  function being balanced. So the errors are not independent, and no `O(1/√u)` bound follows. This is heuristic,
  not an obstruction. It is why Moore's step (2⇒3) gets only `q = 3/4` per level. See Attempts.

## Attempts

- **2026-09-17 (swarm-0917-w6b-w6b-f-break, logic-computability).** Two attempts to decide AMP, both inconclusive.
  - *Amplification without composition (towards refuting this claim).* Use commuting rigid copies
    `F_{[0,1/2]} × F_{[1/2,1]} ⊆ F` to run independent 1/2-Ramsey trials in disjoint supports, then take product
    measures. It dies at the same point as the majority argument: the coloring `E` of the product ball is arbitrary,
    so it need not be a product coloring, and nothing forces the trials to be independent with respect to `E`.
  - *A model group where AMP fails.* There is no candidate yet. Such a group needs a non-elementary Følner function
    (Known facts). No Ramsey function of such a group has been computed in the literature this lane read.
- **2026-09-18 (swarm-0917-w8-w8-f-break, census computation).** This entry gives the first exact values of the
  Ramsey function of `F`, using a sharper unit-ball precision. It decides nothing about AMP. The node is
  `thompson-f-b1-ramsey-witnesses-are-at-most-one-third`, and its route certifies everything with DRAT-checked
  SAT and exact rational duals.
  - *Exact values.*
    - `R(1) = R(1, 1/2) = 3`, the same as in `F_2`.
    - `R(1, ε) = 7` for `1/3 ≤ ε < 1/2`.
    - `R(1, ε) ≥ 11` for `ε < 1/3`, since the profile `ρ_F(n)` is exactly `1/3` on radii 7 to 10.
    - The sharper precision costs `+4` radii from `1/2` to `1/3`. In `F_2` it never arrives, because
      `ρ_{F_2} ≡ 1/2`. This is the first point where `F` separates from the free group in Ramsey terms.
  - *Why this cannot decide AMP.* AMP compares `R̃(m, 1/u)` with the tower `exp_D(R(exp_D(m+u)) + u)`.
    - For `D ≥ 1` and every `m, u ≥ 1`, the bound `R(M) ≥ M` (criterion node) makes the right side at least
      `exp_D(exp_D(2) + 1)`. That is at least `2^5 = 32` when `exp_1(x) ≥ 2^x`.
      So the census values, which are small lower bounds on the left side, are consistent with AMP(D) and with ¬AMP.
    - `R` at the arguments AMP needs, such as `R(exp_D(2))`, is far out of computational reach. The census bears
    only on the qualitative question behind AMP: whether amplification in `F` is free-group-like.
  - *Function side (exact, item 5 of the node).* Take the extremal direction
    `w = (1/3)(x_0^{-1} − x_0) + (2/3)(x_1 − x_1^{-1})`.
    - An exactly checked `f : B_11 → [0,1]` has `Σ_a w_a f(ag) ≥ 0.3404` on `I_11`, so `R̃(1, 1/3) ≥ 12`.
    - The `{0,1}` version of the same direction dies at radius 11, and a DRAT-checked configuration of 71 elements
      is the obstruction. So along this direction, sets and functions (`R` versus `R̃`) separate in `F` by radius 11.
    - The floating LP optima of the relaxation in `F` agree with the exact `F_2` values
      `11/12, 15/16, 23/24, 31/32` for `n = 7..10`, and are about `47/48` at `n = 11`. So fractionally, `F` stays
      free-like in this direction.
  - *Belief update.* Neither branch gains support from the data. `F` looks free through radius 6. It then loses the
    ping-pong witness, and set witnesses are capped at `1/3`, while the fractional relaxation stays free-like
    through radius 11. The one structural lesson for AMP is that in `F` the obstruction to set witnesses appears
    well before the obstruction to function witnesses.
- **2026-09-18 (swarm-0917-w8-w8-f-follow, operator-algebras).** The hole is reduced to a set-versus-measure gap.
  It stays OPEN. The established parts are `coarse-ball-invariance-gives-fine-reiter-measures` and
  `thompson-f-ramsey-amplification-is-the-ramsey-reiter-gap`.
  - *Precision amplification is free for measures.* Suppose one measure is moved by at most 1 in ℓ¹ by all of
    `B_{2K}`. Then `K−1` lazy-walk steps applied to its square root give a Reiter measure with error `O(K^{−1/2})`.
    The proof uses log-convexity of the even return moments. So `R̃(m, 1/u) ≤ F(m, 1/u) ≤ CR(exp_3(m+u)) + exp_3(m+u)`,
    where `CR` is the coarse Reiter radius. Consequently, if `CR(N) ≤ exp_E(R(exp_E N))` for all `N`, then AMP(E+3)
    holds and this claim is false. Every proof of ¬AMP must therefore show that `R_F` is non-elementarily below `CR_F`
    (RGAP₁). Majority, product-trial and nested-Ramsey amplification are all attacks on the wrong step.
  - *The converse direction is almost tight.* Towsner's Proposition 3.1 gives `CR(M) ≤ R̃(R̃(1, 1/4M), 1/4M)`.
    Hence AMP(D) bounds `CR` by a bounded tower around two compositions of `R`. So RGAP₂ implies this claim. That is
    the new route `thompson-f-costly-amplification-via-double-ramsey-reiter-gap`.
  - *Translation coding dies.* The idea was to code many colorings into one set `E` by far-apart translates
    `w_i ∈ B_M`, so that one Ramsey call balances all of them. It dies because the witness `ν` has support radius
    about `n ≥ M`. The regions `w_i·B_m·supp ν` then overlap, and the codes interfere.
  - *Where it dies.* The step from `∀E ∃ν` to `∃ν ∀E` at precision 1/2. A minimax over coarse `B_M`-invariance
    needs about `|B_M|` test functions, which means Towsner compositions of height about `5^M`. Nothing
    F-specific was found that either separates `R` from `CR` or collapses them.
- **2026-09-18 (swarm-0917-w9-w9-f-break, quantifier-shift).** Calibration of RGAP₁ at small windows, plus one
  class kill. It stays OPEN. Established (unreviewed): `small-window-ramsey-and-coarse-reiter-radii-of-f-and-f2`.
  - *Exact duals.* Minimax turns both radii into finite linear certificates.
    - `R(m) > n` iff there are one set `E ⊆ B_n` and a probability `λ` on `B_m²` with
      `Σλ(a,b)(1_E(ax) − 1_E(bx)) > 1/2` on `I_n`.
    - `CR(M) > r` iff there is a probability on pairs `(g, D)` with `Σμ(1_D(gx) − 1_D(x)) > 1/2` on `B_r`.
    - The push-forward `(a,b) ↦ (b^{-1}a, b^{-1}E)` is the sandwich inequality `R(m) ≤ CR(2m) + m`. A Ramsey
      certificate is exactly a coarse certificate supported on one translate family of one set.
  - *Free calibration.* In `F_2`:
    - `R(1) = 3`, imported from the census.
    - `CR(M) = ∞` for all `M`, by a forest count and coarea.
    - `R(2) = ∞`, from the explicit witness "first letter `b^{±1}`" with a six-pair `λ` of exact value 5/6.
  - *Thompson data.* In `F`:
    - `R(1) = 3`.
    - `CR(1) = 5`. The exact coarse Reiter values at the unit ball are
      `54/53, 162/161, 56/65, 102/125, 92/119, 334/449` for `r = 3..8`. They equal the free value `1 + 1/|B_r|`
      exactly while `B_r(F)` has the free size, and fall below 1 at `r = 5`, where `|B_5| = 475 < 485`.
    - `CR(2) ≥ 7`, with exact `v_2(4) = 3134/2387`, `v_2(5) = 5441/4299` and `v_2(6) = 2207/1795`.
    - `R(2) ≥ 9`, from MILP-found sets of exact value `3/5` at `n = 7` and `7/12` at `n = 8`, rechecked
      independently. The transplanted free cones die at `n = 7`, and the search stalls at `29/60` at `n = 9`.
  - *Class kill (window-preserving decoupling).*
    - Class: arguments that bound a coarse certificate's radius by a Ramsey radius at the same window, of the
      form `CR(M) ≤ f(M, R(g(M)))` with `g(1) ≤ 1`, and valid in every finitely generated group. This includes
      every argument that assembles the sets `D` of a paradoxical or coarse certificate at window `M` into a
      single Ramsey witness at window `M`.
    - `F_2` is a counterexample: `R_{F_2}(1) = 3`, but `CR_{F_2}(1) = ∞`, and ping-pong paradoxicality holds at
      window 1.
    - Invariant: the Ramsey test sees `E` only through the convex hull of its picture vectors
      `{X_E(x) : x ∈ I_n}`, a marginal of one set.
    - Dying step: merging the several sets `D` of a coarse certificate into one `E` without enlarging the window.
      In `F_2` this costs exactly one window step (`R(2) = ∞`), so the window shift in the sandwich is necessary,
      not an artefact.
    - Consequence: any proof of AMP must be `F`-specific, or must shift windows as the sandwich does.
  - *Where it dies.* The step from `∀E ∃ν` to `∃ν ∀E` at comparable windows, which is again the quantifier
    exchange. At windows 1 and 2, `F` sits between free-like and amenable-like: `R(1) = 3 < CR(1) = 5 ≤ R(2) − 4`.
    Radii this small cannot decide RGAP₁, and no belief moves in either direction.
- **2026-09-18 (swarm-0917-w12-w12-f-last1, reframing).** The hole is reduced to a statement about sets alone. It
  stays OPEN. Established (unreviewed): `thompson-f-ramsey-functions-cost-no-more-than-ramsey-sets`.
  - *Threshold dithering.* Code `f : B_n(G) → [0,1]` as the set `E = {(x,z) : f(x) > (z mod T + 1/2)/T}` in `G × Z`.
    Average a set witness over the window `{(g,s) : s < T}`. The `G`-marginal then balances `f` to `ε + 1/T`. So
    `R̃_G(m, ε + 2/T) ≤ R_{G×Z}(m+T−1, ε)` in every group.
  - *Back into F.* `H = F_{[0,1/2]}·⟨x_1⟩ ≅ F × Z` is undistorted in `F`, with linear constants. The inputs are the
    log-slope at `1` and "restriction to `[0,1/2]` does not add carets", together with the imported caret
    comparison. A coset push-forward gives `R_H(m, ε) ≤ L(2R_F(cm, ε))`. Together:
    `R̃(m, ε + 2/T) ≤ 2A·R(c(m+T), ε) + A`.
  - *Consequence.* AMP(D) ⇒ AMP_set(D) ⇒ AMP(D + 2k). So this claim is equivalent to `¬AMP_set`: for every `D`
    there are `m, u` with `R(m, 1/u) > exp_D(R(exp_D(m+u)) + u)`, with sets on both sides.
  - *Class kill.* No approach through a gap between set and function witnesses can reach `¬AMP`. That gap is at
    most linear in `R` after a window shift `T` and a precision loss `2/T`. This covers the radius-11 separation of
    the w8 census.
  - *Where it dies.* The reduction carries no information from precision 1/2 to precision 1/u. Everything left is
    the amplification of 1/2-Ramsey sets to 1/u-Ramsey sets. That is still the ∀E∃ν versus ∃ν∀E swap of the gap
    node, which is untouched.
- **2026-09-18 (swarm-0917-w12-w12-f-break, quantifier-shift).** Claimed **REFUTED** by
  `thompson-f-coarse-reiter-radius-is-one-ramsey-call-away` (not yet independently reviewed). That node proves
  `CR(M) ≤ A·R(A·6^{556M²}) + A·M²`, so CRE(E) holds for some `E`, and AMP(E+3) follows by Corollary 1 of the sandwich.
  - *Route.* First apply minimax: a certificate against `CR_{3/2}(M) ≤ n'` is one function `f_g` per `g ∈ B_M`,
    so `K ≤ 5^M` functions whatever `n'` is. Then code: one set in `(F ≀ Z) × Z ≤ F`, where the wreath coordinates
    sit on `x_0^k([1/8,1/4])`, the shift is `x_0` rescaled to `[0,1/2]`, and the threshold coordinate is `x_1`. Test
    measures shift the certificate across a window of `16K` coordinates. One Ramsey call at `m = O(5^M M)` then
    balances `Σ p_i(g_iν̄(f_i) − ν̄(f_i))` for the single averaged marginal `ν̄`, up to `1/2 + 1/8 + 1/8`. Finally,
    smoothing at threshold 3/2 recovers `CR`.
  - *Invariant that fails.* The belief behind ¬AMP was that a coded coloring controls only per-coloring conditional
    marginals (the w9 selector kill). The shift reads every `f_i` on every coordinate, which forces one common
    marginal. Minimax means a reply is needed only per certificate, not per coloring.
  - *Relation to the class kills.* The w9 `F_2` kill is respected: the proof is `F`-specific, since it uses the
    self-wreath embedding with linear coordinate distortion (the restriction lemma for tree pairs), and it moves the
    window from `M` to about `5^M M`.
  - *Consequences.* RGAP₁ and RGAP₂ are false. The routes `thompson-f-amenable-via-costly-ramsey-amplification` and
    `thompson-f-costly-amplification-via-double-ramsey-reiter-gap` are dead. Via Proposition D, `R_F` is
    non-elementary with no hypothesis.
- **2026-09-19 (swarm-0917-w16-w16-f-pull, calibration, independent referee).** The refutation is **confirmed** and
  wired: `refuted_by: thompson-f-coarse-reiter-radius-is-one-ramsey-call-away`. This disables the route
  `thompson-f-amenable-via-costly-ramsey-amplification`, which the frontier had listed as having this claim as its
  last missing prerequisite. The need posted by swarm-0917-w15-w15-f-last1 asked for this wiring.
  - *What was re-derived.* Each step of `thompson-f-coarse-reiter-radius-is-one-ramsey-call-away-proof` was checked
    against Moore's verbatim definition of "ε-Ramsey with respect to" (Section 1) and Towsner's `R`, `F`, `R̃` (Section
    3), both quoted in `moore-ramsey-criterion-for-amenability`.
    - Step 1 (threshold 3/2): `⟨λ_gξ, ξ⟩ ≥ 1/4`, `ρ ≥ 1 − ln 4/K'`, and `10√(2 ln 4/278) ≈ 0.9987 < 1`.
    - Step 3 (undistortion): slope exponents at `0⁺` and `1/2⁺` bound `|s|, |t| ≤ |v|`. The restriction lemma holds
      because a standard dyadic `J` with `z(J) = J` is either a vertex of `T_−`, and then a union of leaves of `T_+`
      and so a vertex of `T_+`, or lies strictly inside a leaf, where `z` is the identity.
    - Step 5 (coding): `v(hx) = h v(x)` holds because right cosets share their representative. `B_m·supp ν ⊆ B_n`
      makes `hν(E) = hν_V(Ẽ_V)` exact. The threshold average is within `1/16` of `F̃`, which gives error `1/8` on a
      difference. The shift identity `y_i(σ^j a_j v) = g_i y_{i−j}(v)` follows from `σφ_kσ⁻¹ = φ_{k+1}`, and the
      window error is `Σ_i p_i·2i/J ≤ 1/8`.
    - Step 6 (minimax): the payoff against `ν` of a mixed strategy is `Σ_g p_g(gν(f_g) − ν(f_g))` with
      `f_g : F → [0,1]`, which is exactly the input to Step 5. The value `≤ 3/4` gives `‖gν − ν‖₁ ≤ 3/2`.
    - Corollary 1 of the sandwich (CRE(E) ⇒ AMP(E+3)) was re-derived too, including the monotonicity of `R` in `m`,
      since `P(B_m) ⊆ P(B_{m'})`.
  - *No gap found.* The only imported inputs are Moore/Towsner (verbatim), the folklore spectral lemma (re-read) and
    Burillo's comparability of word length and caret count.
  - *What this changes.* No quantitative Ramsey-amplification route to `thompson-f-is-amenable` survives. The
    frontier of that root no longer carries a "last missing" hole from the Ramsey branch.
