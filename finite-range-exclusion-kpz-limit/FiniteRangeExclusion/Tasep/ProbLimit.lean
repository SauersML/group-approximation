/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Process
public import FiniteRangeExclusion.Tasep.DetLimit

/-!
# The limit of the multi-particle distribution of TASEP
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace FiniteRangeExclusion.Tasep

open Donsker Airy Fredholm

/-- **TASEP with finitely many particles converges to the Fredholm determinant** of the limit
kernel, for initial data converging to `h` on `[0, ∞)`. -/
theorem tendsto_tasep_prob {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {k : ℕ}
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) {δ t : α → ℝ} (ht : ∀ i, 0 ≤ t i) {c : α → ℤ}
    {n : α → ℕ} {y : (i : α) → Fin (n i + 1) → ℤ} (hya : ∀ i, StrictAnti (y i))
    {m : (i : α) → Fin k → Fin (n i + 1)} (hm : ∀ i, StrictMono (m i)) {a : α → Fin k → ℕ}
    {X s : Fin k → ℝ} (hXa : ∀ p q, p < q → X q < X p)
    (hδ : ∀ i, 0 < δ i) (h0 : Tendsto δ l (𝓝 0))
    (htime : Tendsto (fun i => δ i ^ 3 * t i) l (𝓝 (2 * T)))
    (hX : ∀ p, Tendsto (fun i => δ i ^ 2 * (t i / 4 - (m i p : ℕ))) l (𝓝 (X p)))
    (hbs : ∀ p, Tendsto (fun i => δ i * (t i / 2 - 2 * (m i p : ℕ)
      - (y i (Fin.last (n i)) - c i)) - δ i * a i p) l (𝓝 (s p)))
    (hbt : ∀ p, Tendsto (fun i => δ i * (t i / 2 - 2 * (m i p : ℕ)
      - (y i (Fin.last (n i)) - c i))) l atTop)
    {h : ℝ → ℝ} (hh : Continuous h)
    (hy : ∀ b : ℝ, ∀ e > 0, ∀ᶠ i in l, ∀ j : ℕ, δ i ^ 2 * j ≤ b →
      |δ i * (yNat (y i) j + 2 * j - c i) - h (δ i ^ 2 * j)| < e)
    (hyb : ∀ᶠ i in l, ∀ j ≤ n i, |δ i * (yNat (y i) j + 2 * j - c i)| ≤ C * (1 + δ i ^ 2 * j))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : StandardBM P W) :
    Tendsto (fun i => (tasepRings (n i + 1)).semi (t i)
        (fun x => if ∀ j : Fin (n i + 1),
          y i (Fin.last (n i)) + levelFun (m i) (a i) j ≤ x j then 1 else 0) (y i)) l
      (𝓝 (fredholmDet ((Measure.count : Measure (Fin k)).prod volume)
        (Fredholm.cut {x : Fin k × ℝ | s x.1 < x.2} (limitKernel P W T h X)))) := by
  refine (tendsto_det_Kent hT hC hm hXa hδ h0 htime hX hbs hbt hh hy hyb hW).congr fun i => ?_
  rw [tasep_prob_eq_det (hya i) (levelFun (m i) (a i)) (ht i), det_one_sub_Kfin _ _ _ (hya i),
    det_Kt_levels (m i) (a i) (hm i).injective]

end FiniteRangeExclusion.Tasep
