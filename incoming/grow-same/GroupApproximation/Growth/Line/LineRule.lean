import GroupApproximation.Growth.Line.Box
import GroupApproximation.Growth.Line.States

/-!
# The rule on the line

`lineRule` has the clocks of the whole line: for each site one for the move up and one for the move down,
and for each window one for each permutation.

* `lineRule_short`: these clocks are slow and local.
* `sum_part_eq`: on a function of finitely many heights the generator `lineGen` is a finite sum over
  clocks.
* `IsShort.measurable_move`: the moves of a local rule are measurable.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped Nat

namespace GroupApproximation.Growth.Line

/-- The clocks of the line. -/
abbrev LineClock (m : ℕ) : Type :=
  (ℤ ⊕ ℤ) ⊕ ℤ × Equiv.Perm (Fin (m + 1))

/-- The growth rule on the line: minima rise at rate `p`, maxima fall at rate `q`, and each window is
drawn anew at rate `k`. -/
noncomputable def lineRule (m : ℕ) (p q k : ℝ) : Rings Front (LineClock m) where
  rate := Sum.elim (Sum.elim (fun _ ↦ p) fun _ ↦ q) fun _ ↦ k / ((m + 1)! : ℝ)
  move := Sum.elim (Sum.elim (fun y ↦ Front.up y) fun y ↦ Front.down y) fun w ↦ Front.redraw w.1 w.2

/-- **The clocks of the line are slow and local.** -/
theorem lineRule_short (m : ℕ) {p q k : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) :
    IsShort (lineRule m p q k) (2 + (m + 1) * (m + 1)!) (m + 3) (p + q + k) where
  nonneg := by positivity
  rate_nonneg := by
    rintro ((y | y) | w)
    · exact hp
    · exact hq
    · exact div_nonneg hk (Nat.cast_nonneg _)
  rate_le := by
    rintro ((y | y) | w)
    · change p ≤ p + q + k
      linarith
    · change q ≤ p + q + k
      linarith
    · change k / ((m + 1)! : ℝ) ≤ p + q + k
      have h2 : k / ((m + 1)! : ℝ) ≤ k :=
        div_le_self hk (Nat.one_le_cast.2 (Nat.factorial_pos _))
      linarith
  near := by
    have hc : ∀ x : ℤ, #((({x} : Finset ℤ).disjSum {x}).disjSum
        (Icc (x - m) x ×ˢ (univ : Finset (Equiv.Perm (Fin (m + 1)))))) ≤
          2 + (m + 1) * (m + 1)! := fun x ↦ by
      have h1 : #(Icc (x - m) x) = m + 1 := by
        rw [Int.card_Icc]
        omega
      have h2 : #((({x} : Finset ℤ).disjSum {x}).disjSum
          (Icc (x - m) x ×ˢ (univ : Finset (Equiv.Perm (Fin (m + 1)))))) =
          1 + 1 + (m + 1) * (m + 1)! := by
        rw [card_disjSum, card_disjSum, card_product, card_singleton, card_univ, Fintype.card_perm,
          Fintype.card_fin, h1]
      omega
    refine ⟨_, hc, ?_⟩
    rintro ((y | y) | w) h x hi
    · have h1 : ¬ (h.Valley y ∧ x = y) := fun h2 ↦ hi
        (inl_mem_disjSum.2 (inl_mem_disjSum.2 (mem_singleton.2 h2.2.symm)))
      change h.up y x = h x
      rw [Front.up_apply, if_neg h1]
    · have h1 : ¬ (h.Peak y ∧ x = y) := fun h2 ↦ hi
        (inl_mem_disjSum.2 (inr_mem_disjSum.2 (mem_singleton.2 h2.2.symm)))
      change h.down y x = h x
      rw [Front.down_apply, if_neg h1]
    · have h1 : ¬ (x - m ≤ w.1 ∧ w.1 ≤ x) := fun h2 ↦
        hi (inr_mem_disjSum.2 (mem_product.2 ⟨mem_Icc.2 h2, mem_univ _⟩))
      have h2 : ¬ (w.1 < x ∧ x ≤ w.1 + m) := by omega
      exact Front.redraw_outside _ _ _ h2
  look := by
    refine ⟨Sum.elim (Sum.elim (fun y ↦ Icc (y - 1) (y + 1)) fun y ↦ Icc (y - 1) (y + 1))
      fun w ↦ Icc w.1 (w.1 + m + 1), ?_, ?_⟩
    · rintro ((y | y) | w)
      · change #(Icc (y - 1) (y + 1)) ≤ m + 3
        rw [Int.card_Icc]
        omega
      · change #(Icc (y - 1) (y + 1)) ≤ m + 3
        rw [Int.card_Icc]
        omega
      · change #(Icc w.1 (w.1 + m + 1)) ≤ m + 3
        rw [Int.card_Icc]
        omega
    · rintro ((y | y) | w) h g x h0 e
      · exact up_congr h0 e
      · exact down_congr h0 e
      · exact redraw_congr h0 e

/-- **The generator on the line is a finite sum over clocks**, if `G` depends on finitely many
heights. -/
theorem sum_part_eq (m : ℕ) (p q k : ℝ) {S : Finset ℤ} {G : Front → ℝ} (hG : Sees S G) :
    ∃ A₀ : Finset (LineClock m), ∀ A, A₀ ⊆ A → ∀ h,
      ∑ j ∈ A, part (lineRule m p q k) j G h = lineGen m p q k G h := by
  -- the left ends of the windows that meet `S`
  have h1 : ∀ y ∉ S.biUnion fun x ↦ Icc (x - m) x, ∀ x ∈ S, ¬ (x - m ≤ y ∧ y ≤ x) :=
    fun y hy x hx h ↦ hy (mem_biUnion.2 ⟨x, hx, mem_Icc.2 h⟩)
  have h2 : ∀ y ∉ S.biUnion fun x ↦ Icc (x - m) x, y ∉ S := fun y hy hyS ↦
    h1 y hy y hyS ⟨by omega, le_rfl⟩
  have h3 : ∀ y ∉ S.biUnion fun x ↦ Icc (x - m) x, ∀ x ∈ S, ¬ (y < x ∧ x ≤ y + m) :=
    fun y hy x hx h ↦ h1 y hy x hx ⟨by omega, by omega⟩
  generalize S.biUnion (fun x ↦ Icc (x - m) x) = I at h2 h3
  refine ⟨(I.disjSum I).disjSum (I ×ˢ univ), fun A hA h ↦ ?_⟩
  have h4 : ∑ j ∈ A, part (lineRule m p q k) j G h =
      ∑ j ∈ (I.disjSum I).disjSum (I ×ˢ (univ : Finset (Equiv.Perm (Fin (m + 1))))),
        part (lineRule m p q k) j G h := by
    refine (sum_subset hA ?_).symm
    rintro ((y | y) | w) _ hj
    · have h5 : y ∉ S := h2 y fun hy ↦ hj (inl_mem_disjSum.2 (inl_mem_disjSum.2 hy))
      change p * (G (h.up y) - G h) = 0
      rw [up_unseen hG h5, sub_self, mul_zero]
    · have h5 : y ∉ S := h2 y fun hy ↦ hj (inl_mem_disjSum.2 (inr_mem_disjSum.2 hy))
      change q * (G (h.down y) - G h) = 0
      rw [down_unseen hG h5, sub_self, mul_zero]
    · have h5 : w.1 ∉ I := fun hy ↦ hj (inr_mem_disjSum.2 (mem_product.2 ⟨hy, mem_univ _⟩))
      have h6 : G (h.redraw w.1 w.2) = G h :=
        hG _ _ fun x hx ↦ Front.redraw_outside w.1 w.2 h (h3 w.1 h5 x hx)
      change k / ((m + 1)! : ℝ) * (G (h.redraw w.1 w.2) - G h) = 0
      rw [h6, sub_self, mul_zero]
  have h5 : lineGen m p q k G h = ∑ y ∈ I, (p * (G (h.up y) - G h) + q * (G (h.down y) - G h) +
      k * (windowMean m y G h - G h)) := by
    unfold lineGen
    refine tsum_eq_sum fun y hy ↦ ?_
    rw [up_unseen hG (h2 y hy), down_unseen hG (h2 y hy), windowMean_unseen hG (h3 y hy)]
    ring
  have h6 : ∑ w ∈ I ×ˢ (univ : Finset (Equiv.Perm (Fin (m + 1)))),
      part (lineRule m p q k) (Sum.inr w) G h = ∑ y ∈ I, k * (windowMean m y G h - G h) := by
    rw [sum_product]
    exact sum_congr rfl fun y _ ↦ sum_redraw m k y G h
  rw [h4, h5, sum_disjSum, sum_disjSum, h6, sum_add_distrib, sum_add_distrib]
  rfl

/-- The moves of a local rule are measurable. -/
theorem IsShort.measurable_move {J : Type*} {R : Rings Front J} {b c : ℕ} {M : ℝ}
    (hR : IsShort R b c M) (j : J) : Measurable (R.move j) := by
  obtain ⟨look, -, hl⟩ := hR.look
  exact measurable_front fun x ↦ measurable_of_sites (S := insert x (look j)) fun h g e ↦
    hl j h g x (e x (mem_insert_self _ _)) fun y hy ↦ e y (mem_insert_of_mem hy)

end GroupApproximation.Growth.Line
