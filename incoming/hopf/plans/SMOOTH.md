# The manifolds of Part I are smooth: one more file instead of the charts of part M

*Plan, 16 December 2026; put here by main-keeper as the author left it. Nothing in it is a claim. *

fm-hopf, 16 December 2026, 13:45. By hand; nobody else has read it, nothing is compiled. A proposal to nil-lead, who decides.

**What it gives.** `D.double` gets a smooth structure (`IsManifold (𝓡 m) ∞`), so the main theorem speaks of closed SMOOTH manifolds. Nothing else in the plan
changes. The charts of part M are then not needed: they come with the smooth structure. Cost: about 600 lines, minus the 200-300 for the charts.

## What `Domain` must say in addition

For the domain of a complex `dir x i = ψ (x i)`, and ψ is constant (+1 or -1) near each of the four critical values. So more is true than the field `shift` says:

    shift : ∀ x₀, |H x₀| < c → ∀ᶠ q : (ι → ℝ) × (ι → ℝ) × ℝ in 𝓝 (x₀, x₀, 0),
      H (q.2.1 + q.2.2 • dir q.1) = H q.2.1 + q.2.2
    dir_lipschitz : ∃ K, LipschitzWith K dir

In words: near `x₀` the direction `dir x` of ANY near point x serves for ALL near points z. It implies the present `shift` with `w = dir x₀`.
Reason: a coordinate of z near a critical value moves by the same ±t as under the monotone map; a coordinate away from the critical values does not matter,
as long as it stays away. The same for the cube with `ψ₂ t = max (-1) (min 1 (2 t))`, and for the double.

## Proof

E = (ι → ℝ) × ℝ, Φ(x, y) = max(H x, |y| - 1), v(x, y) = (dir x, ψ₂ y), M = {Φ = 0} = D.double. Φ and v again have the two properties above.

1. *One δ.* {|Φ| ≤ c/2} is compact. So there is δ > 0 with Φ(z + t v(x)) = Φ(z) + t for all x in it, |z - x| ≤ δ, |t| ≤ δ.
2. *Smoothing.* Let Φ' be the convolution of Φ with a smooth bump of mass 1 and radius ρ ≤ δ. It is C^∞, and |Φ' - Φ| ≤ δ' on {|Φ| ≤ c/2} for ρ small.
   For x in {|Φ| ≤ c/2} and |t| ≤ δ, by 1 under the integral: **Φ'(x + t v(x)) = Φ'(x) + t.** Exactly.
3. *Regular.* So dΦ'(x) v(x) = 1. Hence M' = {Φ' = 0} is a closed smooth hypersurface (part near M; far away Φ' is not 0, because Φ is not small there).
4. *The homeomorphism.* G : M → M', **G(x) = x - Φ'(x) v(x).** By 2, Φ'(G x) = 0.
   - Injective: Φ(G x) = -Φ'(x) =: s by 1. If G x = G x', then s = s' and x + s v(x) = x' + s v(x'). As K |s| < 1, x = x'.
   - Onto: let Φ'(y) = 0, s = Φ(y). The map x ↦ x + s v(x) is onto E (identity plus a small Lipschitz map; `ApproximatesLinearOn`). Take x with
     x + s v(x) = y. Then Φ(x) + s = Φ(y) = s, so x is in M, and 0 = Φ'(y) = Φ'(x) + s, so G x = y.
   - A continuous bijection from a compact space to a Hausdorff space is a homeomorphism.
5. *Level sets.* E of dimension m + 1, F : E → ℝ of class C^∞, dF ≠ 0 on {F = 0}. Then {F = 0} is a smooth m-manifold: implicit function theorem.
   The transition maps are smooth because the inverse charts are smooth as maps into E. Mathlib 4.32 has no such theorem that I could find.
6. Carry the smooth structure of M' back to M along G.

## Where to attack

- Step 3, "far away": |Φ'| > 0 outside {|Φ| ≤ c/2} needs |Φ' - Φ| < c/2 everywhere, not only on a compact set. Φ is Lipschitz (made of max, min and
  coordinates), so |Φ' - Φ| ≤ Lip · ρ everywhere. Either `Domain` says that H is Lipschitz, or Φ is replaced by its clamp to [-c, c] first
  (then it is constant c outside a compact set and uniformly continuous; no new field is needed). I take the clamp.
- Step 1 for the double at the edge |y| = 1, H x = 0: both terms of the max grow by t. Right, because ψ₂ = ±1 for |y| ≥ 1/2.
- Dimension: m = card ι in the double of a domain in ι → ℝ.
