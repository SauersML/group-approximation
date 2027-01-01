/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Compare.Outside

/-!
# The rest

The remainder of the comparison belongs to rings with a long block or with many rings inside the
block.  The square of the increment is at most the size of the block times a sum over the flips in
the block (`sq_gap_le`).  The outside rings are independent of the block, so their effect is bounded
by `outer_le`; then the measure is used on the block (`sum_winSum_le`).  What remains is the mean of
a function of the block alone, over rings that are not good (`SmallTail`).  This proves `RestBound`.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Growth.Compare

open Growth.Quiet

variable {V Ω I ι : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype ι]
  {adj : V → V → Prop} {ht : Ω → V → ℤ} {R : Rings Ω I} {supp : I → Finset V}
  {adm : Finset V → Prop} {ν : Ω → ℝ≥0∞} {N : ℕ → ℝ≥0∞} {C δ : ℝ}

omit [Fintype V] in
/-- A sum over the flips in a window is at most their number times a common bound. -/
theorem winSum_le {φ : Flip ht → ℝ≥0∞} {c : ℝ≥0∞} {W : Finset V} {h : Ω}
    (hφ : ∀ e : Flip ht, e.site ∈ W → AgreeOff ht W h e.lo → φ e ≤ c) :
    winSum ht W h φ ≤ winSum ht W h (fun _ ↦ 1) * c := by
  rw [winSum, winSum, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun e ↦ ?_
  split_ifs with he
  · rw [one_mul]
    exact hφ e he.1 he.2
  · exact zero_le

open Classical in
/-- The square of the remainder. -/
theorem sq_rest_le {G : Ω → ℝ} (hG : UnitMono ht G) (K : ℕ) (W : Finset V) (e : Flip ht) :
    rest adj supp R δ K adm W G e ^ 2 ≤ ringMean (hits R δ) fun l ↦
      if adm (block adj supp W l) ∧ ¬ Good adj supp K W l then gap R G e l ^ 2 else 0 := by
  rw [rest, mean]
  refine (sq_ringMean_le (hits R δ) _ fun l ↦ ?_).trans (ringMean_mono fun l ↦ ?_)
  · split_ifs
    · exact gap_le_one hG e l
    · exact zero_le
  · split_ifs
    · exact le_rfl
    · rw [zero_pow two_ne_zero]

open Classical in
/-- For a given block the inside and the outside separate. -/
theorem ringMean_block_mul (hR : IsLocal adj ht R supp) (ρ : I → ℝ≥0) (W B : Finset V) (K : ℕ)
    (X : List I → ℝ≥0∞) :
    ringMean ρ (fun l ↦ if block adj supp W l = B then
        (if adm B ∧ ¬ (B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K) then
          (B.card : ℝ≥0∞) * X (l.filter fun i ↦ ¬ supp i ⊆ B) else 0) else 0) =
      ringMean (onlyRate (fun i ↦ supp i ⊆ B) ρ) (fun u ↦
          if block adj supp W u = B ∧ (adm B ∧ ¬ (B.card ≤ K ∧ u.length ≤ K)) then
            (B.card : ℝ≥0∞) else 0) *
        ringMean (onlyRate (fun i ↦ ¬ supp i ⊆ B) ρ)
          fun v ↦ if ∀ i ∈ v, Outer adj supp B i then X v else 0 := by
  rw [ringMean_block hR ρ W B
    (fun l ↦ if adm B ∧ ¬ (B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K) then
      (B.card : ℝ≥0∞) * X (l.filter fun i ↦ ¬ supp i ⊆ B) else 0)
    (fun u v ↦ if adm B ∧ ¬ (B.card ≤ K ∧ u.length ≤ K) then (B.card : ℝ≥0∞) * X v else 0)
    fun l _ ↦ rfl, ← ringMean_mul_right]
  refine ringMean_congr fun u ↦ ?_
  rw [← ringMean_mul_left]
  refine ringMean_congr fun v ↦ ?_
  by_cases hu : block adj supp W u = B
  · by_cases hv : ∀ i ∈ v, Outer adj supp B i
    · by_cases hK : adm B ∧ ¬ (B.card ≤ K ∧ u.length ≤ K)
      · have h1 : block adj supp W u = B ∧ ∀ i ∈ v, Outer adj supp B i := ⟨hu, hv⟩
        have h2 : block adj supp W u = B ∧ (adm B ∧ ¬ (B.card ≤ K ∧ u.length ≤ K)) := ⟨hu, hK⟩
        rw [if_pos h1, if_pos h2, if_pos hK, if_pos hv]
      · have h1 : block adj supp W u = B ∧ ∀ i ∈ v, Outer adj supp B i := ⟨hu, hv⟩
        have h2 : ¬ (block adj supp W u = B ∧ (adm B ∧ ¬ (B.card ≤ K ∧ u.length ≤ K))) :=
          fun h ↦ hK h.2
        rw [if_pos h1, if_neg h2, if_neg hK, zero_mul]
    · have h1 : ¬ (block adj supp W u = B ∧ ∀ i ∈ v, Outer adj supp B i) := fun h ↦ hv h.2
      rw [if_neg h1, if_neg hv, mul_zero]
  · have h1 : ¬ (block adj supp W u = B ∧ ∀ i ∈ v, Outer adj supp B i) := fun h ↦ hu h.1
    have h2 : ¬ (block adj supp W u = B ∧ (adm B ∧ ¬ (B.card ≤ K ∧ u.length ≤ K))) :=
      fun h ↦ hu h.1
    rw [if_neg h1, if_neg h2, zero_mul]

open Classical in
/-- The part of the rest that belongs to the block `B`, integrated over the start. -/
theorem block_le (hR : IsLocal adj ht R supp) (hν : BlockMeasure adj ht R supp adm ν N C)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) (W B : Finset V) (K : ℕ) (J : Flip ht → ℝ≥0∞) :
    ∑' h, ν h * ringMean (hits R δ) (fun l ↦ if block adj supp W l = B then
        (if adm B ∧ ¬ (B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K) then
          (B.card : ℝ≥0∞) * winSum ht B (R.run h (l.filter fun i ↦ ¬ supp i ⊆ B)) J
          else 0) else 0) ≤
      ENNReal.ofReal (Real.exp (δ * C)) * (ringMean (hits R δ) (fun l ↦
        if block adj supp W l = B then
          (if adm B ∧ ¬ (B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K) then
            (B.card : ℝ≥0∞) * N B.card else 0) else 0) *
          ∑' e : Flip ht, if e.site ∈ B then ν e.lo * J e else 0) := by
  by_cases hB : adm B
  · obtain ⟨a, ha⟩ : ∃ a, a = ringMean (onlyRate (fun i ↦ supp i ⊆ B) (hits R δ)) (fun u ↦
        if block adj supp W u = B ∧ (adm B ∧ ¬ (B.card ≤ K ∧ u.length ≤ K)) then
          (B.card : ℝ≥0∞) else 0) := ⟨_, rfl⟩
    obtain ⟨o, ho⟩ : ∃ o, o = ringMean (onlyRate (fun i ↦ ¬ supp i ⊆ B) (hits R δ))
        (fun v ↦ if ∀ i ∈ v, Outer adj supp B i then 1 else 0) := ⟨_, rfl⟩
    have h1 : ringMean (hits R δ) (fun l ↦ if block adj supp W l = B then
        (if adm B ∧ ¬ (B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K) then
          (B.card : ℝ≥0∞) * N B.card else 0) else 0) = a * (o * N B.card) := by
      rw [ringMean_block_mul hR (hits R δ) W B K fun _ ↦ N B.card, ← ha, ho,
        ← ringMean_mul_right]
      congr 1
      refine ringMean_congr fun v ↦ ?_
      by_cases hv : ∀ i ∈ v, Outer adj supp B i
      · rw [if_pos hv, if_pos hv, one_mul]
      · rw [if_neg hv, if_neg hv, zero_mul]
    have h2 : ∀ h, ringMean (hits R δ) (fun l ↦ if block adj supp W l = B then
        (if adm B ∧ ¬ (B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K) then
          (B.card : ℝ≥0∞) * winSum ht B (R.run h (l.filter fun i ↦ ¬ supp i ⊆ B)) J
          else 0) else 0) = a * ringMean (onlyRate (fun i ↦ ¬ supp i ⊆ B) (hits R δ))
            fun v ↦ if ∀ i ∈ v, Outer adj supp B i then winSum ht B (R.run h v) J else 0 := by
      intro h
      rw [ha]
      exact ringMean_block_mul hR (hits R δ) W B K fun v ↦ winSum ht B (R.run h v) J
    rw [h1]
    calc ∑' h, ν h * ringMean (hits R δ) (fun l ↦ if block adj supp W l = B then
          (if adm B ∧ ¬ (B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K) then
            (B.card : ℝ≥0∞) * winSum ht B (R.run h (l.filter fun i ↦ ¬ supp i ⊆ B)) J
            else 0) else 0)
        = a * ∑' h, ν h * ringMean (onlyRate (fun i ↦ ¬ supp i ⊆ B) (hits R δ))
            (fun v ↦ if ∀ i ∈ v, Outer adj supp B i then winSum ht B (R.run h v) J else 0) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun h ↦ ?_
          rw [h2 h, mul_left_comm]
      _ ≤ a * (ENNReal.ofReal (Real.exp (δ * C)) * o * ∑' h, ν h * winSum ht B h J) := by
          rw [ho]
          exact mul_le_mul_right (outer_le hR hν hδ hC hB fun g ↦ winSum ht B g J) _
      _ ≤ a * (ENNReal.ofReal (Real.exp (δ * C)) * o *
            (N B.card * ∑' e : Flip ht, if e.site ∈ B then ν e.lo * J e else 0)) :=
          mul_le_mul_right (mul_le_mul_right (sum_winSum_le hν hB J) _) _
      _ = _ := by ring
  · have h1 : ∀ h, ringMean (hits R δ) (fun l ↦ if block adj supp W l = B then
        (if adm B ∧ ¬ (B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K) then
          (B.card : ℝ≥0∞) * winSum ht B (R.run h (l.filter fun i ↦ ¬ supp i ⊆ B)) J
          else 0) else 0) = 0 := by
      intro h
      refine (ringMean_congr (G := fun _ ↦ 0) fun l ↦ ?_).trans (ringMean_const _ 0)
      have h2 : ¬ (adm B ∧ ¬ (B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K)) :=
        fun h3 ↦ hB h3.1
      rw [if_neg h2, ite_self]
    have h2 : ∑' h, ν h * ringMean (hits R δ) (fun l ↦ if block adj supp W l = B then
        (if adm B ∧ ¬ (B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K) then
          (B.card : ℝ≥0∞) * winSum ht B (R.run h (l.filter fun i ↦ ¬ supp i ⊆ B)) J
          else 0) else 0) = 0 :=
      ENNReal.tsum_eq_zero.2 fun h ↦ by rw [h1 h, mul_zero]
    rw [h2]
    exact zero_le

open Classical in
/-- The rest for one window. -/
theorem window_le (hh : IsHeights adj ht) (hR : IsLocal adj ht R supp)
    (hν : BlockMeasure adj ht R supp adm ν N C) (hδ : 0 ≤ δ) (hC : 0 ≤ C) {W : Finset V}
    {M : ℝ≥0∞} (hM : ∀ h, winSum ht W h (fun _ ↦ 1) ≤ M) (K : ℕ) {G : Ω → ℝ}
    (hG : UnitMono ht G) :
    ∑' h, ν h * winSum ht W h (fun e ↦ rest adj supp R δ K adm W G e ^ 2) ≤
      M * ENNReal.ofReal (Real.exp (δ * C)) * ∑' e : Flip ht, ν e.lo * e.jump G ^ 2 *
        mean R δ (fun l ↦ if (adm (block adj supp W l) ∧ ¬ Good adj supp K W l) ∧
            e.site ∈ block adj supp W l then
          (block adj supp W l).card * N (block adj supp W l).card else 0) := by
  obtain ⟨J, hJ⟩ : ∃ J : Flip ht → ℝ≥0∞, J = fun e ↦ e.jump G ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Finset V → Ω → ℝ≥0∞, ∀ B h, Y B h =
      ringMean (hits R δ) fun l ↦ if block adj supp W l = B then
        (if adm B ∧ ¬ (B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K) then
          (B.card : ℝ≥0∞) * winSum ht B (R.run h (l.filter fun i ↦ ¬ supp i ⊆ B)) J
          else 0) else 0 := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset V → ℝ≥0∞, ∀ B, A B =
      ringMean (hits R δ) fun l ↦ if block adj supp W l = B then
        (if adm B ∧ ¬ (B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K) then
          (B.card : ℝ≥0∞) * N B.card else 0) else 0 := ⟨_, fun _ ↦ rfl⟩
  have h1 : ∀ h, winSum ht W h (fun e ↦ rest adj supp R δ K adm W G e ^ 2) ≤
      M * ∑ B, Y B h := by
    intro h
    have h2 : ∑ B, Y B h = ringMean (hits R δ) fun l ↦
        if adm (block adj supp W l) ∧ ¬ Good adj supp K W l then
          ((block adj supp W l).card : ℝ≥0∞) * winSum ht (block adj supp W l)
            (R.run h (l.filter fun i ↦ ¬ supp i ⊆ block adj supp W l)) J else 0 := by
      simp only [hY]
      refine (sum_blocks (hits R δ) W fun B l ↦
        if adm B ∧ ¬ (B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K) then
          (B.card : ℝ≥0∞) * winSum ht B (R.run h (l.filter fun i ↦ ¬ supp i ⊆ B)) J
        else 0).trans ?_
      exact ringMean_congr fun l ↦ if_congr Iff.rfl rfl rfl
    refine (winSum_le (c := ∑ B, Y B h) fun e he heh ↦ ?_).trans (mul_le_mul_left (hM h) _)
    rw [h2]
    refine (sq_rest_le hG K W e).trans (ringMean_mono fun l ↦ ?_)
    split_ifs
    · rw [hJ]
      exact sq_gap_le hh hR hG rfl he heh
    · exact le_rfl
  have h3 : ∀ B, A B * (∑' e : Flip ht, if e.site ∈ B then ν e.lo * J e else 0) =
      ∑' e : Flip ht, ν e.lo * J e * ringMean (hits R δ) fun l ↦ if block adj supp W l = B then
        (if (adm B ∧ ¬ (B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K)) ∧ e.site ∈ B then
          (B.card : ℝ≥0∞) * N B.card else 0) else 0 := by
    intro B
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun e ↦ ?_
    by_cases he : e.site ∈ B
    · rw [if_pos he, hA, mul_comm]
      congr 1
      refine ringMean_congr fun l ↦ ?_
      by_cases h4 : adm B ∧ ¬ (B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K)
      · have h5 : (adm B ∧ ¬ (B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K)) ∧
            e.site ∈ B := ⟨h4, he⟩
        rw [if_pos h4, if_pos h5]
      · have h5 : ¬ ((adm B ∧ ¬ (B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K)) ∧
            e.site ∈ B) := fun h ↦ h4 h.1
        rw [if_neg h4, if_neg h5]
    · rw [if_neg he, mul_zero, (ringMean_congr (G := fun _ ↦ 0) fun l ↦ ?_).trans
        (ringMean_const _ 0), mul_zero]
      have h5 : ¬ ((adm B ∧ ¬ (B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K)) ∧
          e.site ∈ B) := fun h ↦ he h.2
      rw [if_neg h5, ite_self]
  calc ∑' h, ν h * winSum ht W h (fun e ↦ rest adj supp R δ K adm W G e ^ 2)
      ≤ ∑' h, ν h * (M * ∑ B, Y B h) :=
        ENNReal.tsum_le_tsum fun h ↦ mul_le_mul_right (h1 h) _
    _ = M * ∑ B, ∑' h, ν h * Y B h := by
        rw [← tsum_fintype (L := SummationFilter.unconditional _), ENNReal.tsum_comm,
          ← ENNReal.tsum_mul_left]
        refine tsum_congr fun h ↦ ?_
        rw [mul_left_comm, ENNReal.tsum_mul_left, tsum_fintype]
    _ ≤ M * ∑ B, ENNReal.ofReal (Real.exp (δ * C)) *
          (A B * ∑' e : Flip ht, if e.site ∈ B then ν e.lo * J e else 0) := by
        refine mul_le_mul_right (Finset.sum_le_sum fun B _ ↦ ?_) _
        simp only [hY, hA]
        exact block_le hR hν hδ hC W B K J
    _ = M * ENNReal.ofReal (Real.exp (δ * C)) * ∑' e : Flip ht, ν e.lo * J e *
          ∑ B, ringMean (hits R δ) (fun l ↦ if block adj supp W l = B then
            (if (adm B ∧ ¬ (B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K)) ∧
              e.site ∈ B then (B.card : ℝ≥0∞) * N B.card else 0) else 0) := by
        rw [← Finset.mul_sum, mul_assoc]
        congr 2
        simp only [h3]
        rw [← tsum_fintype (L := SummationFilter.unconditional _), ENNReal.tsum_comm]
        refine tsum_congr fun e ↦ ?_
        rw [ENNReal.tsum_mul_left, tsum_fintype]
    _ = _ := by
        congr 1
        refine tsum_congr fun e ↦ ?_
        have h4 : J e = e.jump G ^ 2 := by rw [hJ]
        rw [h4]
        congr 1
        refine (sum_blocks (hits R δ) W fun B l ↦
          if (adm B ∧ ¬ (B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K)) ∧
            e.site ∈ B then (B.card : ℝ≥0∞) * N B.card else 0).trans ?_
        exact ringMean_congr fun l ↦ if_congr Iff.rfl rfl rfl

/-- **The rest is small in the mean square.** -/
theorem restBound (hh : IsHeights adj ht) (hR : IsLocal adj ht R supp) (W : ι → Finset V)
    (S : Finset V) : RestBound adj ht R supp adm W S ν := by
  classical
  intro δ C K M L N η hδ hC hS hW hν hη G hG
  have h0 : ∀ e : Flip ht, ν e.lo * e.jump G ^ 2 *
      ∑ x, mean R δ (fun l ↦ if (adm (block adj supp (W x) l) ∧
        ¬ Good adj supp K (W x) l) ∧ e.site ∈ block adj supp (W x) l then
          (block adj supp (W x) l).card * N (block adj supp (W x) l).card else 0) ≤
      (if e.site ∈ S then ν e.lo * (e.jump G * e.jump G) else 0) * η := by
    intro e
    by_cases he : e.site ∈ S
    · rw [if_pos he, ← sq]
      exact mul_le_mul_right (hη e.site) _
    · rw [Finset.sum_eq_zero, mul_zero]
      · exact zero_le
      · intro x _
        refine (ringMean_congr (G := fun _ ↦ 0) fun l ↦ ?_).trans (ringMean_const _ 0)
        have h1 : ¬ ((adm (block adj supp (W x) l) ∧ ¬ Good adj supp K (W x) l) ∧
            e.site ∈ block adj supp (W x) l) := fun h ↦ he (hS _ h.1.1 h.2)
        exact if_neg h1
  calc ∑ x, ∑' h, ν h * winSum ht (W x) h (fun e ↦ rest adj supp R δ K adm (W x) G e ^ 2)
      ≤ ∑ x, (M : ℝ≥0∞) * ENNReal.ofReal (Real.exp (δ * C)) *
          ∑' e : Flip ht, ν e.lo * e.jump G ^ 2 *
            mean R δ (fun l ↦ if (adm (block adj supp (W x) l) ∧ ¬ Good adj supp K (W x) l) ∧
                e.site ∈ block adj supp (W x) l then
              (block adj supp (W x) l).card * N (block adj supp (W x) l).card else 0) :=
        Finset.sum_le_sum fun x _ ↦ window_le hh hR hν hδ hC (hW.count x) K hG
    _ = (M : ℝ≥0∞) * ENNReal.ofReal (Real.exp (δ * C)) *
          ∑' e : Flip ht, ν e.lo * e.jump G ^ 2 *
            ∑ x, mean R δ (fun l ↦ if (adm (block adj supp (W x) l) ∧
                ¬ Good adj supp K (W x) l) ∧ e.site ∈ block adj supp (W x) l then
              (block adj supp (W x) l).card * N (block adj supp (W x) l).card else 0) := by
        rw [← Finset.mul_sum, ← tsum_fintype (L := SummationFilter.unconditional _),
          ENNReal.tsum_comm]
        congr 1
        refine tsum_congr fun e ↦ ?_
        rw [ENNReal.tsum_mul_left, tsum_fintype]
    _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal (Real.exp (δ * C)) *
          ∑' e : Flip ht, (if e.site ∈ S then ν e.lo * (e.jump G * e.jump G) else 0) * η :=
        mul_le_mul_right (ENNReal.tsum_le_tsum h0) _
    _ = M * ENNReal.ofReal (Real.exp (δ * C)) * η * energy ht ν S G G := by
        rw [ENNReal.tsum_mul_right, energy, mul_assoc _ η, mul_comm η]

end FiniteRangeExclusion.Growth.Compare
