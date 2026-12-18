import GroupApproximation.KExclusion.Equilibrium.TwoWay.Joined
import GroupApproximation.KExclusion.Equilibrium.TwoWay.Line

/-!
# Far places are nearly independent, with jumps in both directions

The rows at a fixed time, seen in a finite window and in the same window moved far to the right,
are nearly independent, uniformly in the two starts.

* `record_congr`: the list of the rings of finitely many clocks depends on these clocks only;
* `rowAfter_congr`: two readings that agree from one silent bond to another give the same row
  between them;
* `far`: far places are nearly independent.

The argument is the one of `Equilibrium/Far` for jumps in one direction.  Two independent readings
are joined at a bond between the two windows.  With high probability each window is cut off from
that bond by a silent one, that is, one at which neither of the two clocks rings, and then it sees
one of the two readings only.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace GroupApproximation.KExclusion.Equilibrium.TwoWay

open Growth.Line (Rung Simple IsLast IsRecord note)

variable {K : ℕ} {p q : ℝ}

/-! ### Only the clocks that are heard count -/

/-- **The list of the rings depends on the clocks that are heard only.** -/
theorem record_congr {A : Finset (ℤ × Bool)} {N : ℕ} {L : ℝ × Bool → Readings → List A}
    (hL : IsRecord A N L) {ω ω' : Readings} (hω : Simple ω) (hω' : Simple ω')
    (h : ∀ e ∈ A ×ˢ Finset.range N, ω e = ω' e) (c : ℝ × Bool) : L c ω = L c ω' := by
  have hr : ∀ e ∈ A ×ˢ Finset.range N, ∀ v, Rung ω' e v → Rung ω e v := by
    intro e he v hv
    unfold Rung at hv ⊢
    rw [h e he]
    exact hv
  have hr' : ∀ e ∈ A ×ˢ Finset.range N, ∀ v, Rung ω e v → Rung ω' e v := by
    intro e he v hv
    unfold Rung at hv ⊢
    rw [← h e he]
    exact hv
  refine Growth.Line.ring_induction (A ×ˢ Finset.range N) ω
    (motive := fun c ↦ L c ω = L c ω') (fun c ih ↦ ?_) c
  rcases Growth.Line.none_or_last (A ×ˢ Finset.range N) c ω with h₀ | ⟨e, v, h₀⟩
  · exact (hL.none c ω hω h₀).trans
      (hL.none c ω' hω' fun e he v hv ↦ h₀ e he v (hr e he v hv)).symm
  · have h₁ : IsLast (A ×ˢ Finset.range N) c ω' e v :=
      ⟨h₀.mem, hr' e h₀.mem v h₀.rung, h₀.before,
        fun e' he' w hw ↦ h₀.le e' he' w (hr e' he' w hw)⟩
    have h₂ : L (v, false) ω = L (v, false) ω' := ih e h₀.mem v h₀.rung h₀.before
    exact (hL.last c ω hω e v h₀).trans
      ((congrArg (note A e.1) h₂).trans (hL.last c ω' hω' e v h₁).symm)

/-- **Two readings that agree from one silent bond to another give the same row between them.** -/
theorem rowAfter_congr {ω ω' : Readings} (hω : ω ∈ good p q) (hω' : ω' ∈ good p q) {t : ℝ≥0}
    {N : ℕ} (hN : N = ⌈(t : ℝ)⌉₊) {a b l : ℤ} (ha : Silent ω N a) (hb : Silent ω N b)
    (hal : a < l) (hlb : l ≤ b)
    (h : ∀ (i : ℤ) (d : Bool) (n : ℕ), a ≤ i → i ≤ b → ω ((i, d), n) = ω' ((i, d), n))
    (x : ℤ → ℕ) : rowAfter K p q t (x, ω) l = rowAfter K p q t (x, ω') l := by
  subst hN
  have hab : a ≤ b := hal.le.trans hlb
  obtain ⟨C, hC⟩ : ∃ C : Finset (ℤ × Bool), ∀ (i : ℤ) (d : Bool), (i, d) ∈ C ↔ a ≤ i ∧ i ≤ b :=
    ⟨Finset.Icc a b ×ˢ Finset.univ, fun i d ↦ by simp⟩
  have ha' : Silent ω' ⌈(t : ℝ)⌉₊ a := by
    intro d n hn
    rw [← h a d n le_rfl hab]
    exact ha d n hn
  have hb' : Silent ω' ⌈(t : ℝ)⌉₊ b := by
    intro d n hn
    rw [← h b d n hab le_rfl]
    exact hb d n hn
  -- the clocks from `a` to `b` give the row at `l`
  have key : ∀ η : Readings, η ∈ good p q → Silent η ⌈(t : ℝ)⌉₊ a → Silent η ⌈(t : ℝ)⌉₊ b →
      rowAfter K p q t (x, η) l =
        (rowRings K p q C).run x (heard C ⌈(t : ℝ)⌉₊ ((t : ℝ), true) η) l := by
    intro η hη sa sb
    obtain ⟨n₀, h₀⟩ := rowAfter_eq_rowBox K p q t η l
    obtain ⟨n, hn₀, hn⟩ : ∃ n : ℕ, n₀ ≤ n ∧ a.natAbs + b.natAbs ≤ n :=
      ⟨n₀ + (a.natAbs + b.natAbs), Nat.le_add_right _ _, Nat.le_add_left _ _⟩
    rw [h₀ n hn₀ x, rowBox_of_good hη]
    refine run_eq_between (touchesBond_hop K) (R := rowRings K p q (box n))
      (R' := rowRings K p q C) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (isRecord_heard (box n) _)
      (isRecord_heard C _) (isGood_of_mem hη).1 sa sb (fun i d h₁ h₂ ↦ ?_) x _ l hal hlb
    rw [mem_box, hC]
    omega
  have hr : ∀ e ∈ C ×ˢ Finset.range ⌈(t : ℝ)⌉₊, ω e = ω' e := by
    rintro ⟨⟨i, d⟩, n⟩ he
    obtain ⟨h₁, h₂⟩ := (hC i d).1 (Finset.mem_product.1 he).1
    exact h i d n h₁ h₂
  rw [key ω hω ha hb, key ω' hω' ha' hb',
    record_congr (isRecord_heard C ⌈(t : ℝ)⌉₊) (isGood_of_mem hω).1 (isGood_of_mem hω').1 hr
      ((t : ℝ), true)]

/-! ### Far places -/

/-- **Far places are nearly independent,** uniformly in the starts. -/
theorem far (K : ℕ) (p q : ℝ) (t : ℝ≥0) (F : Finset ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ x ∈ atMost K, ∀ y ∈ atMost K, ∀ A B : Set (F → ℕ),
      |(law p q).real {ω | F.restrict (shift^[m] (rowAfter K p q t (x, ω))) ∈ A ∧
          F.restrict (rowAfter K p q t (y, ω)) ∈ B} -
        (law p q).real {ω | F.restrict (shift^[m] (rowAfter K p q t (x, ω))) ∈ A} *
          (law p q).real {ω | F.restrict (rowAfter K p q t (y, ω)) ∈ B}| ≤ ε := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈(t : ℝ)⌉₊ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ j ∈ F, j.natAbs ≤ M :=
    ⟨F.sup Int.natAbs, fun j hj ↦ Finset.le_sup (f := Int.natAbs) hj⟩
  obtain ⟨n₁, h1⟩ := exists_loud_le p q N (g := fun k : ℕ ↦ (M : ℤ) + k)
    (fun k k' h ↦ by
      have h' : (M : ℤ) + k = M + k' := h
      omega) (half_pos hε)
  obtain ⟨n₂, h2⟩ := exists_loud_le p q N (g := fun k : ℕ ↦ -(M : ℤ) - 1 - k)
    (fun k k' h ↦ by
      have h' : -(M : ℤ) - 1 - k = -M - 1 - k' := h
      omega) (half_pos hε)
  refine ⟨2 * M + n₁ + n₂ + 2, fun m hm x _ y _ A B ↦ ?_⟩
  let X : Set Readings := {ω | F.restrict (shift^[m] (rowAfter K p q t (x, ω))) ∈ A}
  let Y : Set Readings := {ω | F.restrict (rowAfter K p q t (y, ω)) ∈ B}
  have hr : Measurable (F.restrict : (ℤ → ℕ) → F → ℕ) := Finset.measurable_restrict F
  have hX : MeasurableSet X :=
    (hr.comp ((measurable_shift.iterate m).comp
      ((measurable_rowAfter K p q t).comp measurable_prodMk_left)))
      A.to_countable.measurableSet
  have hY : MeasurableSet Y :=
    (hr.comp ((measurable_rowAfter K p q t).comp measurable_prodMk_left))
      B.to_countable.measurableSet
  have hJ := measurePreserving_joined p q ((M : ℤ) + n₁)
  have e1 : (law p q).real (X ∩ Y) =
      ((law p q).prod (law p q)).real (joined ((M : ℤ) + n₁) ⁻¹' (X ∩ Y)) := by
    rw [measureReal_def, measureReal_def, hJ.measure_preimage (hX.inter hY).nullMeasurableSet]
  have e2 : (law p q).real X * (law p q).real Y =
      ((law p q).prod (law p q)).real (X ×ˢ Y) :=
    (measureReal_prod_prod X Y).symm
  change |(law p q).real (X ∩ Y) - (law p q).real X * (law p q).real Y| ≤ ε
  rw [e1, e2]
  -- the readings without the silent bonds that are needed
  let D₁ : Set Readings := loud N n₁ fun k : ℕ ↦ (M : ℤ) + k
  let D₂ : Set Readings := loud N n₂ fun k : ℕ ↦ -(M : ℤ) - 1 - k + m
  have hD : ((law p q).prod (law p q)).real (D₂ ×ˢ univ ∪ univ ×ˢ D₁) ≤ ε := by
    have h3 : ((law p q).prod (law p q)).real (D₂ ×ˢ (univ : Set Readings)) ≤ ε / 2 := by
      rw [measureReal_prod_prod, probReal_univ, mul_one]
      exact (real_loud_add p q N n₂ m fun k : ℕ ↦ -(M : ℤ) - 1 - k).trans_le h2
    have h4 : ((law p q).prod (law p q)).real ((univ : Set Readings) ×ˢ D₁) ≤ ε / 2 := by
      rw [measureReal_prod_prod, probReal_univ, one_mul]
      exact h1
    exact (measureReal_union_le _ _).trans ((add_le_add h3 h4).trans_eq (add_halves ε))
  refine (abs_real_sub_le_of_ae ?_).trans hD
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_good p q),
    Measure.quasiMeasurePreserving_snd.ae (ae_good p q),
    hJ.quasiMeasurePreserving.ae (ae_good p q)] with r g1 g2 g3 hr'
  -- the places on the right see the first reading only
  have u1 : F.restrict (shift^[m] (rowAfter K p q t (x, joined ((M : ℤ) + n₁) r))) =
      F.restrict (shift^[m] (rowAfter K p q t (x, r.1))) := by
    funext j
    have hj := hM j j.2
    have s1 : r.1 ∉ D₂ := fun h ↦ hr' (Or.inl ⟨h, mem_univ _⟩)
    obtain ⟨k, hk, hs⟩ : ∃ k : ℕ, k < n₂ ∧ Silent r.1 N (-(M : ℤ) - 1 - k + m) := by
      by_contra h
      exact s1 fun k hk hs ↦ h ⟨k, hk, hs⟩
    obtain ⟨b, hb, sb⟩ := ((isGood_of_mem g1).2 N ((j : ℤ) + m)).2
    change shift^[m] (rowAfter K p q t (x, joined ((M : ℤ) + n₁) r)) j =
      shift^[m] (rowAfter K p q t (x, r.1)) j
    rw [iterate_shift_apply, iterate_shift_apply]
    refine (rowAfter_congr g1 g3 hN hs sb (by omega) hb.le
      (fun i d n hi _ ↦ (joined_of_not_le ?_ r).symm) x).symm
    change ¬ i ≤ (M : ℤ) + n₁
    omega
  -- the places on the left see the second reading only
  have u2 : F.restrict (rowAfter K p q t (y, joined ((M : ℤ) + n₁) r)) =
      F.restrict (rowAfter K p q t (y, r.2)) := by
    funext j
    have hj := hM j j.2
    have s1 : r.2 ∉ D₁ := fun h ↦ hr' (Or.inr ⟨mem_univ _, h⟩)
    obtain ⟨k, hk, hs⟩ : ∃ k : ℕ, k < n₁ ∧ Silent r.2 N ((M : ℤ) + k) := by
      by_contra h
      exact s1 fun k hk hs ↦ h ⟨k, hk, hs⟩
    obtain ⟨a, ha, sa⟩ := ((isGood_of_mem g2).2 N (j : ℤ)).1
    refine (rowAfter_congr g2 g3 hN sa hs ha (by omega)
      (fun i d n _ hi ↦ (joined_of_le ?_ r).symm) y).symm
    change i ≤ (M : ℤ) + n₁
    omega
  change (F.restrict (shift^[m] (rowAfter K p q t (x, joined ((M : ℤ) + n₁) r))) ∈ A ∧
      F.restrict (rowAfter K p q t (y, joined ((M : ℤ) + n₁) r)) ∈ B) ↔
    (F.restrict (shift^[m] (rowAfter K p q t (x, r.1))) ∈ A ∧
      F.restrict (rowAfter K p q t (y, r.2)) ∈ B)
  rw [u1, u2]

end GroupApproximation.KExclusion.Equilibrium.TwoWay
