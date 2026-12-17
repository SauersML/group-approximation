import GroupApproximation.Growth.Exact.BoxWindow
import GroupApproximation.Growth.Exact.RingBoxStatement
import GroupApproximation.Growth.Exact.RingWindow

/-!
# From the ring to large boxes

A long ring and a large box are both compared with the same window (`RingWindow.lean`,
`BoxWindow.lean`), whose size does not depend on them (`exists_window`).
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth.Exact

open Rings Variance

/-- See `RingBox`. -/
theorem ringBox : RingBox := by
  intro f hf c T hc hT x ε hε
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨M, hM⟩ := exists_window hf hc hT x |(x : ℝ)| h3
  obtain ⟨L₀, hL⟩ := ring_limit hc hM h3
  refine ⟨max L₀ (M + 1), fun L _ N m h1 h2 h4 ↦ ?_⟩
  have h5 : M + 1 ≤ N := (le_max_right _ _).trans h4
  have k1 := abs_le.1 (hL L ((le_max_left _ _).trans h1) h2)
  have k2 := abs_le.1 (box_near hc hM (by omega : 0 < N) (by omega) m)
  exact abs_le.2 ⟨by linarith [k1.1, k2.2], by linarith [k1.2, k2.1]⟩

theorem sqrt_le_of_close {a b δ : ℝ} (hδ : 0 ≤ δ) (h : a - b ≤ δ ^ 2) : √a ≤ √b + δ := by
  have h1 := Real.sqrt_nonneg b
  have h2 : b ≤ √b ^ 2 := by
    rcases le_total 0 b with h3 | h3
    · exact (Real.sq_sqrt h3).ge
    · exact h3.trans (sq_nonneg _)
  refine Real.sqrt_le_iff.2 ⟨add_nonneg h1 hδ, ?_⟩
  have h4 := mul_nonneg h1 hδ
  linarith [add_sq (√b) δ]

/-- See `BoxPoint`. -/
theorem boxPoint : BoxPoint := by
  intro c T hc hT k x R hR ε hε
  have h1 : 0 < (ε / 2) ^ 2 := by positivity
  have h2 : 0 ≤ ε / 2 := by positivity
  obtain ⟨N₁, k1⟩ := ringBox (mild_sq k) hc hT x h1
  obtain ⟨N₂, k2⟩ := ringBox (mild_sq k) le_rfl hT x h1
  refine ⟨max N₁ N₂, fun N m hN ↦ ?_⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * (N₁ + N₂ + R + 4) := ⟨_, rfl⟩
  have hne : NeZero L := ⟨by omega⟩
  have hd : 2 ∣ L := ⟨_, hL⟩
  obtain ⟨p1, p2⟩ := ringPoint L (by omega) hc hT k (x : ZMod L) R hR (by omega)
  have q1 : |spread L c k T (x : ZMod L) - boxSpread N m c k T x| ≤ (ε / 2) ^ 2 :=
    k1 L N m (by omega) hd ((le_max_left _ _).trans hN)
  have q2 : |spread L 0 k T (x : ZMod L) - boxSpread N m 0 k T x| ≤ (ε / 2) ^ 2 :=
    k2 L N m (by omega) hd ((le_max_right _ _).trans hN)
  have r1 := abs_le.1 q1
  have r2 := abs_le.1 q2
  have s1 := sqrt_le_of_close h2 (by linarith [r1.2] :
    spread L c k T (x : ZMod L) - boxSpread N m c k T x ≤ (ε / 2) ^ 2)
  have s2 := sqrt_le_of_close h2 (by linarith [r1.1] :
    boxSpread N m c k T x - spread L c k T (x : ZMod L) ≤ (ε / 2) ^ 2)
  have s3 := sqrt_le_of_close h2 (by linarith [r2.2] :
    spread L 0 k T (x : ZMod L) - boxSpread N m 0 k T x ≤ (ε / 2) ^ 2)
  have s4 := sqrt_le_of_close h2 (by linarith [r2.1] :
    boxSpread N m 0 k T x - spread L 0 k T (x : ZMod L) ≤ (ε / 2) ^ 2)
  exact ⟨by linarith, by linarith⟩

end GroupApproximation.Growth.Exact
