---
rg: 2
id: fg-soluble-minimax-groups-satisfy-boone-higman
kind: claim
title: Every finitely generated soluble minimax group (equivalently, of finite Prüfer rank) with solvable word problem embeds in a finitely presented simple group
distinct_from:
  rf-soluble-minimax-groups-satisfy-permutational-bh: that is the residually finite part, which is ESTABLISHED through linearity; this includes the groups with infinite radicable torsion radical, which are not residually finite and not linear.
  abels-prufer-quotient-is-fp-sofic-with-fd-invisible-center: that is a soficity calibration for a quotient of Abels' group by a finite central subgroup; this is Boone--Higman for the whole finite-rank soluble class, whose hard cases are quotients by infinite central subgroups.
artifacts:
  - research/artifacts/gq-bh-bh-solvable-status.md
---

**ESTABLISHED (2026-12-16)** by `fg-soluble-minimax-groups-satisfy-boone-higman-via-bh`, from OpenAI's proof of the
Boone--Higman conjecture
([paper](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Finite-algebraic-envelopes-and-the-Boone-Higman-conjecture-September-23-2026),
`boone-higman-conjecture`). The text below was written while this was open. Explicit or smaller hosts are still of
interest.

Let `G` be a finitely generated soluble group of finite Prüfer rank
(equivalently minimax, by the facts recalled in Pyber--Segal, arXiv:0711.0687, §3).
If `G` has solvable word problem, then `G` embeds in a finitely presented simple group.

*Corrected 2026-09-19.* The earlier text omitted the word-problem hypothesis. Without it the
statement is false: some finitely generated soluble minimax groups have unsolvable word problem
(`fg-soluble-minimax-groups-can-have-unsolvable-word-problem`).

## What is known

- **Residually finite case: ESTABLISHED.**
  `rf-soluble-minimax-groups-satisfy-permutational-bh`
  puts every such `G` with `τ(G)` finite in `B_A`. Here `τ(G)` is the maximal
  periodic normal subgroup.
- **Word problem.** By Kropholler–Lorensen (arXiv:1510.07583v3, p. 3, citing Cannonito–Robinson,
  Bull. London Math. Soc. 16 (1984)), the word problem is solvable for every finitely generated
  virtually torsion-free soluble minimax group, and there are uncountably many finitely generated
  ones with unsolvable word problem. `fg-soluble-minimax-groups-can-have-unsolvable-word-problem`
  gives an explicit family `G_u`, `u ∈ Z_p`, with solvable word problem iff `u` is computable.
- **Twist of the radical.** The eigenvalues of every element on the Prüfer radical are algebraic
  `S`-units (`soluble-minimax-radicals-are-twisted-by-s-units`).

- **Isolated embedding (CGP Question 4) for the calibration example: ESTABLISHED**
  (2026-09-18). Hall's `A_3/Z` and every finitely generated subgroup of `A_{n,p}/C`
  embed in isolated groups, since `A_3/Z ≤ A_4/Z`, which is isolated by
  Cornulier–Guyot–Pitsch Prop. 5.7. See
  `hall-type-prufer-quotients-embed-in-isolated-abels-groups`.
  - So Boone–Higman for Hall's group follows from Boone–Higman for the one finitely
    presented 3-solvable group `A_{4,p}/Z`.

## The remaining case

Suppose `τ(G)` is infinite. For minimax `G` this is the non-residually-finite case
(Pyber--Segal §3 list). Such `G` contains a quasi-cyclic group `C_(p^∞)`, since an infinite periodic soluble minimax group is Chernikov (standard; not re-read here).

**Calibration example (lane computation, elementary).** Let `A_p` be Abels' group of
upper triangular `4×4` matrices over `Z[1/p]` with diagonal `(1, p^a, p^b, 1)`, and
let `C = {e_14(n) : n ∈ Z}`, a cyclic subgroup of the center `e_14(Z[1/p])`. Then
`A_p/C` is finitely generated soluble minimax, not residually finite, and its word
problem is solvable: reduce a word to its matrix in `A_p` and test whether it equals
`e_14(n)` with `n ∈ Z`.
- `A_p/C` is the unit group, restricted to diagonal `(1, p^a, p^b, 1)`, of the
  generalized triangular ring `T` with diagonal corners `Z, Z[1/p], Z[1/p], Z`,
  off-diagonal entries `Z[1/p]` except the `(1,4)` corner, which is the
  `(Z,Z)`-bimodule `Z[1/p]/Z`. Products into the corner are
  `Z[1/p] ⊗_(Z[1/p]) Z[1/p] → Z[1/p] → Z[1/p]/Z`; they are balanced over the middle
  corners. The `(1,4)` entry of a product in `A_p` is `h_14 + g_12h_24 + g_13h_34 + g_14`,
  so reduction mod `Z` is a homomorphism with kernel `C`.
- So these groups are "linear over a ring" with a divisible torsion corner. Every
  `B_A` producer on main is residually finite (self-similar affine groups over
  polynomial rings, `S`-integer hosts), so none applies.

## What a proof needs

Either:
- (a) a host that is not residually finite and admits finitely presented simple
  envelopes, and contains `A_p/C`-type central quotients; or
- (b) a permanence theorem that `B_A`, or embeddability in finitely presented simple
  groups, passes from `H` to `H/Z` for a central subgroup `Z` with `H/Z` of solvable
  word problem. That is a quotient statement, and quotients are not known to preserve
  either class.

## Attempts

1. Lane `bh-solvable`, 2026-09-18. Central-product tricks `H ×_Z U` recover `H/C` only
   when `U` is `H/C`'s own center, so they give nothing. No non-residually-finite host
   was built. Stopped under the stall rule.
2. Lane `bh-solvable`, 2026-09-18 (free mode). Circle-bundle hosts; the scaling element is
   the gap.
   - **Minimal test case.** Hall's group `B = <e_12(1), e_23(1), diag(1,p,1)> <= GL_3(Z[1/p])`
     has center `e_13(Z[1/p])`. Its quotient `B/C`, with `C = <e_13(1)>`, is fg soluble minimax,
     not residually finite, and has solvable word problem. It embeds in Abels' `A_p/<e_14(1)>`
     via the entries `(1,2), (2,4), (1,4)` and `diag(1,p,1,1)`. So `B/C` is the first case to settle.
   - **Hosts tried.** The center `A = Z[1/p]/Z` acts by rotation of an MSB-digit circle
     coordinate `S`. The rest acts by bundle maps `(y, θ) ↦ (g·y, θ + Ψ(g,y))` with `Ψ(g,·)`
     locally constant and `A`-valued. Such a realization exists iff the extension class `ω`
     dies in `H^2(Q, C(Y,A))`, where `Q = B/Z(B) = Z[1/p]^2 ⋊ <t>` acts on the base `Y`.
     A profinite `Y` is impossible, since `ω` restricts nontrivially to every finite-index
     subgroup of `Q`. A global fixed point is impossible too: it would split the center off,
     but the center lies in `[B/C, B/C]`.
   - **Positive: the Heisenberg part works (lane proof).** Let `Γ = Z[1/p]_a × Z[1/p]_b` act on
     `Y = X_a × X_b` by translations. Here `X = F × I` is the solenoid Cantor model: `F` is
     MSB fraction digits `f_1 f_2 …`, `I ∈ Z_p`, and translation by `α` adds `{α}` to `F`
     with carry-out into `I`.
     - Let `P_k(x) = F^(k) + I ∈ Q_p` be the truncated position, with `F^(k)` the first `k`
       fraction digits. Then `Ψ_k((α,β), y) = β·P_k(x_a) mod Z_p` is an exact cocycle for
       `ω((α,β),(α',β')) = βα'` on `Γ_k = (p^-k Z)^2`.
     - `Ψ_(k+1) − Ψ_k = Δη_k` on `Γ_k`, where `η_k = f_(k+1)(x_a)·p^-(k+1)·P_k(x_b)`.
     - So `Ψ = Ψ_k − Δ(η_0 + … + η_(k−1))` on `Γ_k` is a well-defined, locally constant,
       `A`-valued cocycle on all of `Γ`.
     - Hence `H(Z[1/p])/<e_13(1)>` acts faithfully by finite-piece maps on the five Cantor
       colours `F_a, I_a, F_b, I_b, S`, with odometers on `I_a` and `I_b`.
   - **The gap is now a theorem** (`compact-skew-products-cannot-carry-divisible-fiber-subgroups`,
     lane proof). Once `t` is added the group is finitely generated. Then every fiber cocycle
     takes values in the finitely generated subgroup of `A` spanned by the generators' values,
     which is finite, while the center `A` is infinite. So no compact base and no gauge works;
     the "one digit pair per weight" defect was a symptom of this. Earlier text of this bullet:
     a heuristic weight-line count and a Hochschild–Serre location of the obstruction.
   - **What does work.** `B/C` acts faithfully by locally constant but unbounded skew products
     on `Q_p × F_S`, and by continuous affine maps on the compact group `S_p × R/Z` (solenoid
     times circle). Both are in the node above. Neither is known to sit in a type (A) actor.

3. Lane `bh-solvable`, 2026-09-18 (after restart). The centre is placed at infinity, and the
   Abels quotient becomes a germ group.
   - **Positive (`abels-quotient-product-form-model-with-one-singular-point`, lane proof).**
     - `Γ_p = A_p/C` acts faithfully on the one-point compactification of
       `Q_p^2 × Q_p/Z_p`. The action is the coset model `Â/K`, with
       `K = {k_12 = k_34 = 0, k_14 ∈ Z_p}`.
     - Off the fixed point `∞`, every element is a product of two independent `p`-adic
       affine maps and a constant move in the discrete fiber.
     - The germ map at `∞` is injective. So the finitely presented group `Γ_p` is its own
       germ group there.
     - Hall's `B/C` acts through the first coordinate alone.
     - The linear model's shear `g_23` becomes the bilinear cocycle `x_1x_2` in the fiber.
       So the first option of the Lesson below (a host with ends) is realized in product form,
       and the sheared-circle option is not needed.
   - **Obstruction (same node).** Groups whose nontrivial normal subgroups all contain torsion
     embed in the spiral group `C(C_2, Z) ⋊ V` only through `V`. So `B/C` and `Γ_p` lie in no
     rational germ group of a finite germ extension of `V` in the Corollary 2.10 regime.
   - **What is left: two explicit gates.**
     - (a) A base built from two `p`-adic odometer Thompson groups, with a dense orbit of
       points modelled on that neighbourhood of `∞`, whose `SingFix` groups are finitely
       presented.
     - (b) Finite presentation of `Alt_fin(Ω) ⋊ Γ_p` on the dense orbit
       `Ω = Z[1/p]^2 × Q_p/Z_p`. The point stabilizer is `Z[1/p]^3 ⋊ Z^2`, which is finitely
       generated. The lampshuffler obstruction needs a free action, so it does not apply.
       Its generalization `levelled-actions-make-finitary-extensions-not-fp2` (every virtual character
       must be nonzero on point stabilizers) is passed too, because the stabilizer contains the
       torus. The better candidate is `Ω' = Γ_p/T`, whose point and two-point stabilizers are
       finitely generated. What remains is deriving the pair-of-transposition relations from
       finitely many of them.
       By `fp-split-finitary-extensions-force-local-presentations-of-fsym`, this is the question whether
       `FSym(Ω')` is the colimit of the `Sym(B)` over subsets of translates of one finite set. Two
       points of a fibre of the central `C_(p^∞)` with a large-order difference never share a
       translate, and `P` acts isometrically, so no Houghton-type induction on distance is
       available. Open.
     - Gate (b) gives Boone–Higman for `B/C` and `Γ_p` directly, by
       `fp-finitary-permutation-overgroups-are-type-a-actors`. Gate (a) gives a finitely presented
       host, whose simplicity or type (A) is then checked as usual (Belk–Hyde–Matucci Theorem 1.3,
       or `fp-cantor-groups-containing-v-type-a-iff-clopen-stabilizer-fg`).

4. Lane `bh-solvable`, 2026-09-18 (fallbacks after the split-finitary analysis). These are design
   findings, not theorems.
   - **Near actions.** The fallback is the genuine-action shell route: the near shift group
     `R_ρ = ⟨ρ(Γ_p), s⟩` on an enumeration of `Ω' = Γ_p/T`. A normalizing shift needs an index-one
     near-bijection that commutes with `ρ(Γ_p)` up to an automorphism. For regular one-ended
     enumerations this is excluded by `one-ended-shell-inputs-admit-no-shift-normalizing-enumeration`.
     For `Ω'` it is open (asked of lane `bh-near-actions`).
   - **Gate (a) over product bases.**
     1. Compactifying each `p`-adic coordinate separately makes the cocycle `x_1x_2` of `e_23`
        discontinuous along `{∞} × Q_p` and `Q_p × {∞}`. That gives infinitely many singular points,
        so it is not a finite germ extension.
     2. The one-point compactification has one singular point `∞`, but it is not a product point.
        The diagonal dilation `diag(1, p, p^{-1}, 1)` attracts everything to `∞`, while fixing the
        fibre `{(0,0)} × Q_p/Z_p`, which accumulates at `∞`. Dilation germs of a product base fix a
        point, a line or a box, so implanted torus germs are never base germs. So the germ group at
        an implanted point strictly contains `Γ_p`.
     3. With the compact fibre, a dense orbit of collapsed fibres is not Hausdorff.
   - So a gate (a) host needs a base whose unit space carries a dense orbit of such cusp points. That
     is not a Brin–Thompson product, and its finiteness is a new problem.

## Lesson for general BH

In a soluble minimax group, failure of residual finiteness comes from an infinite Chernikov
torsion radical. Its divisible part is a finite product of quasi-cyclic groups (standard;
not re-read here), and in the test cases it is central. A finitely generated group cannot carry such a center in the
fiber of any compact bundle with locally constant cocycles, because its cocycles see only a
finitely generated coefficient group. So Boone–Higman for these groups needs one of three
things:
- a host with ends, where the center lives at infinity;
- a host with a connected circle coordinate sheared against the base;
- an embedding in which the center moves on the base.

This is the same design question as for Deligne-type central extensions, with "finite
generation" replacing "stabilizers" as the obstruction.
