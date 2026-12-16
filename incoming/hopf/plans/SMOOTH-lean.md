# Part S in Lean: a design for ga-open, with the Mathlib 4.32 names

*Plan, 16 December 2026; put here by main-keeper as the author left it. Nothing in it is a claim. *

fm-hopf, 16 December 2026. Goes with SMOOTH.md in this folder. By hand; nothing compiled. I write no Lean for part S; it is yours. Change what you like.

**End statement I had in mind.** For D : Domain ι and n = card ι: `∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) D.double, IsManifold (𝓡 n) ∞ D.double`.
The smooth structure is put on D.double ITSELF. So part Z keeps the same space, map and homology and transports nothing.

**Abstract form.** E a finite-dimensional real normed space, finrank E = n + 1, Φ : C(E, ℝ), v : E → E Lipschitz, 0 < c, {Φ ≤ c} compact, and `shift` as in Domain.
Then {Φ = 0} has such a structure. Apply it to E = (ι → ℝ) × ℝ, Φ p = max (D.H p.1) (|p.2| - 1), v p = (D.dir p.1, max (-1) (min 1 (2 p.2))).
Put `borel E` and `addHaar` inside the proof, not in the statement.

## 1. One δ
K = {|Φ| ≤ c/2} is compact. `IsCompact.eventually_forall_of_forall_eventually` with x₀ = (0, 0, 0) in E × E × ℝ gives at once: for all small (u, u', t) and ALL y in K
    Φ (y + u + t • v (y + u')) = Φ (y + u) + t,   and |Φ (y + u)| < 3c/4.
The u' is needed in step 3 (onto).

## 2. Smoothing
Ψ = max (-c) (min c Φ). c - Ψ is continuous with compact support, so Ψ is uniformly continuous (`HasCompactSupport.uniformContinuous_of_continuous`, the additive
form of `HasCompactMulSupport...`). G = φ.normed μ ⋆[lsmul ℝ ℝ, μ] Ψ with a small φ : ContDiffBump (0 : E).
- smooth: `HasCompactSupport.contDiff_convolution_left` with `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.contDiff_normed` (n : ℕ∞).
- |G - Ψ| ≤ ε everywhere: `ContDiffBump.dist_normed_convolution_le`.
- G (y + u + t • v y) = G (y + u) + t for y in K, u and t small: `MeasureTheory.convolution_def`, `ContDiffBump.integral_normed`, `ContDiffBump.support_normed_eq`.
Take ε < δ, ε < c/2 and ε · Lip(v) < 1/2, and ε · 2 sup_K |v| < δ.

## 3. The embedding j : {Φ = 0} → E, j x = x - G x • v x
- G (j x) = 0, and Φ (j x) = - G x.
- Injective: j x = j x' gives G x = G x', then |x - x'| ≤ ε Lip(v) |x - x'|.
- Range is {G = 0}: let G y = 0, s = Φ y, so |s| ≤ ε. The map x ↦ y - s • v x is a contraction; let x be its fixed point (`ContractingWith.fixedPoint_isFixedPt`).
  Then x + s • v x = y. |v x| ≤ 2 |v y|, so x is near y, and step 1 at y with u = u' = x - y gives Φ y = Φ x + s, so Φ x = 0.
- `Continuous.isClosedEmbedding` ({Φ = 0} is compact).

## 4. Charts without the implicit function theorem
Lemma. j : X → E an embedding with range {G = 0}, G smooth, and for each y with G y = 0 a vector w with G (y + u + t • w) = G (y + u) + t for small u, t. Then X is a
smooth n-manifold. For the chart at y₀ = j x₀:
- w ≠ 0. Take T : E ≃L V × ℝ, V = EuclideanSpace ℝ (Fin n), with T w = (0, 1): `ContinuousLinearEquiv.ofFinrankEq`, then
  `SeparatingDual.exists_continuousLinearEquiv_apply_eq`. Put τ = (T y₀).2.
- a y = (T y).1 and B p = q - G q • w with q = T.symm (p, τ). Both are smooth on the WHOLE space, and a (B p) = p always.
- G (B p) = 0 for p near a y₀; B (a y) = y for y near y₀ with G y = 0. Choose open U ∋ y₀ and W ∋ a y₀ for these two.
- Chart: source {x | j x ∈ U ∧ a (j x) ∈ W}, target {p ∈ W | B p ∈ U}, map a ∘ j, inverse (Function.invFun j) ∘ B. The inverse is continuous on the target by
  `Topology.IsInducing.continuousOn_iff`, because j ∘ (inverse) = B there.
- A change of charts is a' ∘ B on its source, so `isManifold_of_contDiffOn` needs only `ContDiff.comp` and `ContDiffOn.congr`.

The projection to V instead of to a hyperplane through 0 matters: with y - ℓ(y) w one would evaluate G far away from y₀.
