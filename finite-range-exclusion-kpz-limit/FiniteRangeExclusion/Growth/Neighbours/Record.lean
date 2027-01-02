/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Line.Record
public import FiniteRangeExclusion.Growth.Neighbours.Path

/-!
# Rules with neighbours on the line: finitely many clocks

Only the clocks of the places in a finite set `A` are used.  Then the path is the result of the
rings in the order of time, one after the other (`course_only_eq`).  So the mean of a tame function
of the state at the time `t` is `semi t`, the mean over the lists of rings
(`integral_course_only`).

The clocks are those of `Growth/Line`: the clock `(i, n)` belongs to the place `i` and to the time
from `n` to `n + 1`.
-/

@[expose] public section


set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal

namespace FiniteRangeExclusion.Growth.Neighbours

open Line (Reading Rung Before Simple IsRecord field rates)

variable {V : Type*} {u : ℤ → V → V → V → V} {x₀ : ℤ → V} {A : Finset ℤ} {K : ℕ}

/-- The rule for the clocks of the places in `A`, which ring at the rates `q`. -/
def asRings (u : ℤ → V → V → V → V) (A : Finset ℤ) (q : ℤ → ℝ) : Rings (ℤ → V) A where
  rate i := q i
  move i x := Function.update x i (move u x i)

/-- **The path is the result of the rings, one after the other.** -/
theorem course_only_eq {L : ℝ × Bool → (ℤ × ℕ → Reading) → List A} (hL : IsRecord A K L)
    {ω : ℤ × ℕ → Reading} (hω : Simple ω)
    (hω' : ∀ (e : ℤ × ℕ) (k : Fin (ω e).1), (ω e).2 k ∈ Ioc (e.2 : ℝ) ((e.2 + 1 : ℕ) : ℝ))
    {R : ℤ → ℝ≥0 → Prop} (hR : Sparse R) (hRω : ∀ i (v : ℝ≥0), R i v ↔ ∃ n, Rung ω (i, n) v)
    (q : ℤ → ℝ) {t : ℝ≥0} (ht : t ≤ K) (i : ℤ) :
    course u x₀ (only (A : Set ℤ) R) t i = (asRings u A q).run x₀ (L (t, true) ω) i := by
  have hR' := hR.only (A : Set ℤ)
  have key : ∀ c : ℝ × Bool, c.1 ≤ K → ∀ i, after u x₀ (before u x₀ (only (A : Set ℤ) R))
      {v : ℝ≥0 | Before c v ∧ only (A : Set ℤ) R i v} i =
        (asRings u A q).run x₀ (L c ω) i := by
    intro c
    refine Line.ring_induction (A ×ˢ Finset.range K) ω (motive := fun c ↦ c.1 ≤ K →
      ∀ i, after u x₀ (before u x₀ (only (A : Set ℤ) R))
        {v : ℝ≥0 | Before c v ∧ only (A : Set ℤ) R i v} i =
          (asRings u A q).run x₀ (L c ω) i) (fun c ih hc i ↦ ?_) c
    -- every ring before `c` is one of the finitely many
    have hin : ∀ (j : ℤ) (v : ℝ≥0), Before c v → only (A : Set ℤ) R j v →
        ∃ n, (j, n) ∈ A ×ˢ Finset.range K ∧ Rung ω (j, n) v := by
      rintro j v hv ⟨hj, hv'⟩
      obtain ⟨n, k, hk⟩ := (hRω j v).1 hv'
      have h1 : (n : ℝ) < v := by
        rw [← hk]
        exact (hω' (j, n) k).1
      have h2 : (n : ℝ) < K := h1.trans_le (hv.le.trans hc)
      exact ⟨n, Finset.mem_product.2 ⟨Finset.mem_coe.1 hj, Finset.mem_range.2
        (by exact_mod_cast h2)⟩, k, hk⟩
    rcases Line.none_or_last (A ×ˢ Finset.range K) c ω with h | ⟨⟨j, n⟩, v, h⟩
    · have e : {v : ℝ≥0 | Before c v ∧ only (A : Set ℤ) R i v} = ∅ := by
        refine eq_empty_of_forall_notMem fun v hv ↦ ?_
        obtain ⟨n, h1, h2⟩ := hin i v hv.1 hv.2
        exact h _ h1 _ h2 hv.1
      rw [e, after_empty]
      exact (congrArg (fun l ↦ (asRings u A q).run x₀ l i) (hL.none c ω hω h)).symm
    · have hj : j ∈ A := (Finset.mem_product.1 h.mem).1
      obtain ⟨k, hk⟩ := h.rung
      have hv : 0 < v := by
        rw [← hk]
        exact lt_of_le_of_lt (Nat.cast_nonneg n) (hω' (j, n) k).1
      obtain ⟨w, hw⟩ : ∃ w : ℝ≥0, (w : ℝ) = v := ⟨⟨v, hv.le⟩, rfl⟩
      have hw0 : 0 < w := by
        rw [← NNReal.coe_pos, hw]
        exact hv
      have hRw : R j w := (hRω j w).2 ⟨n, k, hk.trans hw.symm⟩
      have hbw : Before c (w : ℝ) := by
        rw [hw]
        exact h.before
      -- the values just before the last ring
      have hB : ∀ i, before u x₀ (only (A : Set ℤ) R) w i =
          (asRings u A q).run x₀ (L (v, false) ω) i := by
        intro i
        have e : {r : ℝ≥0 | r < w ∧ only (A : Set ℤ) R i r} =
            {r : ℝ≥0 | Before (v, false) r ∧ only (A : Set ℤ) R i r} := by
          ext r
          have h1 : Before (v, false) (r : ℝ) ↔ r < w := by
            rw [Line.before_false, ← hw, NNReal.coe_lt_coe]
          exact ⟨fun h' ↦ ⟨h1.2 h'.1, h'.2⟩, fun h' ↦ ⟨h1.1 h'.1, h'.2⟩⟩
        rw [before_eq hR' w i, e]
        exact ih (j, n) h.mem v h.rung h.before (h.before.le.trans hc) i
      have hLc : L c ω = L (v, false) ω ++ [⟨j, hj⟩] :=
        (hL.last c ω hω (j, n) v h).trans (Line.note_mem ⟨j, hj⟩ _)
      have hm : (asRings u A q).run x₀ (L c ω) =
          Function.update ((asRings u A q).run x₀ (L (v, false) ω)) j
            (move u ((asRings u A q).run x₀ (L (v, false) ω)) j) := by
        rw [hLc]
        exact Rings.run_concat _ _ _ _
      rw [hm]
      by_cases hij : i = j
      · rw [hij, Function.update_self]
        have hlast : IsGreatest {r : ℝ≥0 | Before c r ∧ only (A : Set ℤ) R j r} w := by
          refine ⟨⟨hbw, Finset.mem_coe.2 hj, hRw⟩, fun r hr ↦ ?_⟩
          obtain ⟨m, h1, h2⟩ := hin j r hr.1 hr.2
          have h3 : (r : ℝ) ≤ v := h.le _ h1 _ h2 hr.1
          rw [← hw] at h3
          exact_mod_cast h3
        rw [after_last hlast hw0]
        exact move_congr fun l _ _ ↦ hB l
      · have e : {r : ℝ≥0 | Before c r ∧ only (A : Set ℤ) R i r} =
            {r : ℝ≥0 | r < w ∧ only (A : Set ℤ) R i r} := by
          ext r
          constructor
          · rintro ⟨h1, h2⟩
            obtain ⟨m, h3, h4⟩ := hin i r h1 h2
            have h5 : (r : ℝ) ≤ v := h.le _ h3 _ h4 h1
            have h6 : (r : ℝ) ≠ v := by
              intro h6
              rw [h6] at h4
              exact hij (congrArg Prod.fst (hω.one _ _ _ h4 h.rung))
            refine ⟨?_, h2⟩
            rw [← NNReal.coe_lt_coe, hw]
            exact lt_of_le_of_ne h5 h6
          · rintro ⟨h1, h2⟩
            have h3 : (r : ℝ) ≤ w := by exact_mod_cast h1.le
            exact ⟨hbw.of_le h3, h2⟩
        rw [Function.update_of_ne hij, ← hB i, before_eq hR' w i, e]
  have e : {v : ℝ≥0 | v ≤ t ∧ only (A : Set ℤ) R i v} =
      {v : ℝ≥0 | Before ((t : ℝ), true) v ∧ only (A : Set ℤ) R i v} := by
    ext v
    have h1 : Before ((t : ℝ), true) (v : ℝ) ↔ v ≤ t := by
      rw [Line.before_true, NNReal.coe_le_coe]
    exact ⟨fun h' ↦ ⟨h1.2 h'.1, h'.2⟩, fun h' ↦ ⟨h1.1 h'.1, h'.2⟩⟩
  have ht' : (t : ℝ) ≤ K := by exact_mod_cast ht
  unfold course
  rw [e]
  exact key ((t : ℝ), true) ht' i

/-- **The mean over the clocks of finitely many places is `semi`.** -/
theorem integral_course_only {R : (ℤ × ℕ → Reading) → ℤ → ℝ≥0 → Prop}
    (hR : ∀ ω i (v : ℝ≥0), R ω i v ↔ ∃ n, Rung ω (i, n) v) {q : ℤ → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hS : ∀ᵐ ω ∂field (rates q), Sparse (R ω)) (A : Finset ℤ) (t : ℝ≥0) {f : (ℤ → V) → ℝ}
    (hf : (asRings u A q).Tame f) :
    ∫ ω, f (course u x₀ (only (A : Set ℤ) (R ω)) t) ∂field (rates q) =
      (asRings u A q).semi t f x₀ := by
  obtain ⟨K, hK⟩ := exists_nat_ge t
  obtain ⟨L, hL⟩ := Line.exists_record hq A K
  have hK' : (t : ℝ) ≤ K := by exact_mod_cast hK
  refine Eq.trans (integral_congr_ae ?_)
    (hL.mean hq t.coe_nonneg hK' (R := asRings u A q) (fun _ ↦ rfl) hf x₀)
  filter_upwards [Line.ae_simple_rates q, Line.ae_rates_mem q, hS] with ω h1 h2 h3
  exact congrArg f (funext fun i ↦ course_only_eq hL h1 h2 h3 (hR ω) q hK i)

end FiniteRangeExclusion.Growth.Neighbours
