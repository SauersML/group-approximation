import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.Jensen

/-!
# Picking a side, and averaging over rooms

Two steps of the prediction argument that use only three properties of the score `f`:
exchanging the arguments splits a bill of `n`, and `f` is concave and upper semicontinuous in
its second argument. No finite cover, no differentiation and no choice of representatives.
-/

namespace GroupApproximation.TwoTapes

open Filter Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One of the two sides has an element that scores at most half against the whole other side. -/
theorem pick_side_abstract [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {P K K' : Set E} {f : E → E → ℝ} {n : ℝ} (hK : K ⊆ P) (hK' : K' ⊆ P)
    (cK : Convex ℝ K) (kK : IsCompact K) (nK : K.Nonempty)
    (cK' : Convex ℝ K') (kK' : IsCompact K') (nK' : K'.Nonempty)
    (hrec : ∀ C ∈ P, ∀ D ∈ P, f C D + f D C = n)
    (hconc : ∀ C ∈ P, ConcaveOn ℝ P (f C))
    (husc : ∀ C ∈ P, UpperSemicontinuousOn (f C) P) :
    (∃ C ∈ K, ∀ D ∈ K', f C D ≤ n / 2) ∨ (∃ D ∈ K', ∀ C ∈ K, f D C ≤ n / 2) := by
  have hlsc : ∀ D ∈ K', LowerSemicontinuousOn (fun C => f C D) K := by
    intro D hD
    rw [lowerSemicontinuousOn_iff]
    intro C hC
    rw [lowerSemicontinuousWithinAt_iff]
    intro y hy
    have h1 : f D C < n - y := by linarith [hrec C (hK hC) D (hK' hD)]
    have h2 := upperSemicontinuousWithinAt_iff.1
      (upperSemicontinuousOn_iff.1 ((husc D (hK' hD)).mono hK) C hC) (n - y) h1
    filter_upwards [h2, self_mem_nhdsWithin] with C' h3 h4
    linarith [hrec C' (hK h4) D (hK' hD)]
  have hconv : ∀ D ∈ K', ConvexOn ℝ K fun C => f C D := by
    intro D hD
    refine ⟨cK, fun C hC C' hC' s t hs ht hst => ?_⟩
    have h1 := (hconc D (hK' hD)).2 (hK hC) (hK hC') hs ht hst
    have h2 := hrec _ (hK (cK hC hC' hs ht hst)) D (hK' hD)
    have h3 := hrec C (hK hC) D (hK' hD)
    have h4 := hrec C' (hK hC') D (hK' hD)
    simp only [smul_eq_mul] at h1 ⊢
    have h5 : s * f C D + t * f C' D = n - (s * f D C + t * f D C') := by
      have e1 : f C D = n - f D C := by linarith
      have e2 : f C' D = n - f D C' := by linarith
      rw [e1, e2]
      linear_combination n * hst
    linarith
  obtain ⟨C, hC, D, hD, hsad⟩ := Sion.exists_isSaddlePointOn nK cK kK hlsc
    (fun D hD => (hconv D hD).quasiconvexOn) cK' nK' kK'
    (fun C hC => (husc C (hK hC)).mono hK')
    (fun C hC => ((hconc C (hK hC)).subset hK' cK').quasiconcaveOn)
  rcases le_or_gt (f C D) (n / 2) with h | h
  · exact Or.inl ⟨C, hC, fun D' hD' => (hsad C hC D' hD').trans h⟩
  · refine Or.inr ⟨D, hD, fun C' hC' => ?_⟩
    linarith [hsad C' hC' D hD, hrec C' (hK hC') D (hK' hD)]

/-- The score of an average against a fixed test is at most the average score. -/
theorem avg_side_abstract {ι : Type*} [Fintype ι] {P : Set E} {f : E → E → ℝ} {n : ℝ}
    (hrec : ∀ C ∈ P, ∀ D ∈ P, f C D + f D C = n)
    (hconc : ∀ C ∈ P, ConcaveOn ℝ P (f C))
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {C : ι → E} (hC : ∀ i, C i ∈ P)
    {T : E} (hT : T ∈ P) :
    f (∑ i, w i • C i) T ≤ ∑ i, w i * f (C i) T := by
  have h1 := (hconc T hT).le_map_sum (t := Finset.univ) (w := w) (p := C)
    (fun i _ => hw i) hw1 (fun i _ => hC i)
  have hmem : ∑ i, w i • C i ∈ P :=
    (hconc T hT).1.sum_mem (fun i _ => hw i) hw1 (fun i _ => hC i)
  have h2 := hrec _ hmem T hT
  have h3 : ∑ i, w i * f (C i) T = n - ∑ i, w i • f T (C i) := by
    have e : ∀ i, w i * f (C i) T = w i * n - w i • f T (C i) := fun i => by
      rw [smul_eq_mul, ← hrec (C i) (hC i) T hT]; ring
    simp only [e]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  linarith

end GroupApproximation.TwoTapes
