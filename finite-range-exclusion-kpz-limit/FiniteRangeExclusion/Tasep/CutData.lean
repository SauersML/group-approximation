/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.CutEst
public import FiniteRangeExclusion.Tasep.Couple

/-!
# The front particles far ahead do not matter

For particle data of density `1/2` up to linear growth on the scale `T = t^(1/3)`, removing all
particles more than `L T²` labels ahead of the characteristic of the observed particles changes
the probability by at most a constant times `exp (-L)`, uniformly in `T`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Finset FiniteRangeExclusion.Growth
open scoped Nat

namespace FiniteRangeExclusion.Tasep

theorem lppTail_congr {m n n' : ℕ} (h : n = n') {e : Fin n → ℕ} {e' : Fin n' → ℕ}
    (he : ∀ j, e j = e' (Fin.cast h j)) (t : ℝ) : lppTail m e t = lppTail m e' t := by
  subst h
  have : e = e' := funext fun j => (he j).trans (by simp)
  rw [this]

/-- **Cut-off** in the labels of the data: `a j` is the number of columns of row `j`. -/
theorem lppTail_cut_labels {A B L T N : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL : 100 + B + 10 * A ≤ L) (hT : 100 + 10 * A + 10 * B + 10 * L ≤ T)
    {K p : ℕ} {a : Fin (p + 1) → ℕ} (ha : Antitone a) (haK : ∀ j, a j ≤ K)
    (hap : a (Fin.last p) < K) (hN : |T ^ 3 - 4 * N| ≤ B * T)
    (hdev : ∀ j : Fin (p + 1), a j < K →
      |(a j : ℝ) - ((p - j : ℕ) : ℝ) - ((K : ℝ) - 2 * N + 1)|
        ≤ A * (T + |((p + 1 - j : ℕ) : ℝ) - N| / T))
    {J : ℕ} (hJ : J + ⌈N + L * T ^ 2⌉₊ ≤ p) (J' : ℕ) (hJ' : J' = J) :
    lppTail K a (T ^ 3)
      ≤ lppTail K (fun j : Fin (p + 1 - J') => a ⟨j + J', by omega⟩) (T ^ 3)
        + cutConst * Real.exp (-L) := by
  subst J'
  have hJp : J ≤ p + 1 := by omega
  have hC : 0 ≤ cutConst * Real.exp (-L) := by unfold cutConst; positivity
  set F : Finset (Fin (p + 1)) := univ.filter fun j => a j = K with hF
  set J₀ := F.card with hJ₀
  have hdone : ∀ j : Fin (p + 1), (j : ℕ) < J₀ ↔ a j = K := by
    intro j
    constructor
    · intro hj
      by_contra hne
      have hsub : F ⊆ Finset.Iio j := by
        intro i hi
        rw [hF, mem_filter] at hi
        rw [Finset.mem_Iio]
        by_contra hij
        have h1 := ha (not_lt.1 hij)
        have := haK j
        omega
      have := card_le_card hsub
      rw [Fin.card_Iio] at this
      omega
    · intro hj
      have hsub : Finset.Iic j ⊆ F := by
        intro i hi
        rw [Finset.mem_Iic] at hi
        rw [hF, mem_filter]
        have h1 := ha hi
        have := haK i
        exact ⟨mem_univ _, by omega⟩
      have := card_le_card hsub
      rw [Fin.card_Iic] at this
      omega
  have hJ₀p : J₀ ≤ p := by
    have h := (hdone (Fin.last p)).not.2 hap.ne
    simp only [Fin.val_last, not_lt] at h
    exact h
  rcases le_or_gt J J₀ with h | h
  · have e := lppTail_drop_done (m := K) ha hJp
      (fun j hj => (hdone j).1 (lt_of_lt_of_le hj h)) (T ^ 3)
    exact e.le.trans (le_add_of_nonneg_right hC)
  have hJ₀1 : J₀ ≤ p + 1 := by omega
  set a' : Fin (p + 1 - J₀) → ℕ := fun j => a ⟨j + J₀, by omega⟩ with ha'
  have e0 : lppTail K a (T ^ 3) = lppTail K a' (T ^ 3) :=
    lppTail_drop_done (m := K) ha hJ₀1 (fun j hj => (hdone j).1 hj) (T ^ 3)
  have ha'a : Antitone a' := fun b c hbc =>
    ha (Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 hbc) J₀))
  have core := lppTail_cut_core (A := A) (B := B) (L := L) (T := T) (N := N)
    (D₀ := (K : ℝ) - 2 * N + 1) hA hB hL hT (m := K) (n := p + 1 - J₀) (a := a') ha'a hN
    (by ring) (fun j => by
      have h1 := (hdone ⟨j + J₀, by omega⟩).not.1 (by simp only; omega)
      exact lt_of_le_of_ne (haK _) h1)
    (fun j => by
      have hlt : a ⟨j + J₀, by omega⟩ < K :=
        lt_of_le_of_ne (haK _) ((hdone ⟨j + J₀, by omega⟩).not.1 (by simp only; omega))
      have h1 := hdev ⟨j + J₀, by omega⟩ hlt
      have e1 : p - ((j : ℕ) + J₀) = p + 1 - J₀ - 1 - j := by omega
      have e2 : p + 1 - ((j : ℕ) + J₀) = p + 1 - J₀ - j := by omega
      simp only at h1
      rw [e1, e2] at h1
      exact h1)
    (J := J - J₀) (by omega)
  rw [e0]
  refine core.trans_eq (congrArg (· + _) ?_)
  refine lppTail_congr (by omega) (fun j => ?_) _
  have := j.isLt
  simp only [ha', Fin.val_cast]
  exact congrArg a (Fin.ext (show (j : ℕ) + (J - J₀) + J₀ = j + J by omega))

/-- The indicator that the last particle has reached `c`. -/
noncomputable def lastPassed {M : ℕ} (c : ℤ) (x : Fin (M + 1) → ℤ) : ℝ :=
  if c ≤ x (Fin.last M) then 1 else 0

theorem abs_lastPassed_le {M : ℕ} (c : ℤ) (x : Fin (M + 1) → ℤ) : |lastPassed c x| ≤ 1 := by
  unfold lastPassed
  split_ifs <;> norm_num

theorem semi_lastPassed_of_le {M : ℕ} {y : Fin (M + 1) → ℤ} (hy : StrictAnti y) {c : ℤ}
    (hc : c ≤ y (Fin.last M)) (t : ℝ) : (tasepRings (M + 1)).semi t (lastPassed c) y = 1 := by
  rw [semi_tasep_eq_cut hy]
  have e : (cutRings (M + 1) 0).semi t (lastPassed c) y
      = (cutRings (M + 1) 0).semi t (fun _ => 1) y := by
    unfold Rings.semi
    refine tsum_congr fun l => ?_
    have h := run_cut_le 0 l (x := y) (y := y) (fun _ _ => le_rfl)
    have mono : y (Fin.last M) ≤ (cutRings (M + 1) 0).run y l (Fin.last M) := by
      clear h
      have : ∀ x : Fin (M + 1) → ℤ, x ≤ (cutRings (M + 1) 0).run x l := by
        induction l with
        | nil => exact fun x => le_rfl
        | cons i l ih =>
          intro x
          refine le_trans (fun j => ?_) (ih _)
          simp only [cutRings]
          split_ifs
          · rw [Function.update_apply]
            split_ifs with e
            · rw [e]; omega
            · exact le_rfl
          · exact le_rfl
      exact this y _
    have : lastPassed c ((cutRings (M + 1) 0).run y l) = 1 := if_pos (hc.trans mono)
    rw [this]
  rw [e]
  exact Bridge.semi_const_one _ _ _

theorem semi_lastPassed_eq {M : ℕ} {y : Fin (M + 1) → ℤ} (hy : StrictAnti y) {c : ℤ}
    (hc : y (Fin.last M) ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    (tasepRings (M + 1)).semi t (lastPassed c) y
      = 1 - lppTail (c - y (Fin.last M)).toNat (eOf y (c - y (Fin.last M)).toNat y) t := by
  set K := (c - y (Fin.last M)).toNat with hK
  have hcK : y (Fin.last M) + (K : ℤ) = c := by omega
  rw [← semi_tasep_eq_lppTail hy K ht, hcK, eq_sub_iff_add_eq]
  set g : (Fin (M + 1) → ℤ) → ℝ := fun x => if x (Fin.last M) < c then 1 else 0 with hg
  have hg1 : ∀ x, |g x| ≤ 1 := by
    intro x
    simp only [hg]
    split_ifs <;> norm_num
  have s1 : Summable fun l => (tasepRings (M + 1)).weight t l
      * lastPassed c ((tasepRings (M + 1)).run y l) :=
    (Rings.tame_of_bounded (R := tasepRings (M + 1)) (abs_lastPassed_le c)).summable t y
  have s2 : Summable fun l => (tasepRings (M + 1)).weight t l
      * g ((tasepRings (M + 1)).run y l) :=
    (Rings.tame_of_bounded (R := tasepRings (M + 1)) hg1).summable t y
  have h1 := Bridge.semi_const_one (tasepRings (M + 1)) t y
  unfold Rings.semi at h1 ⊢
  rw [← Summable.tsum_add s1 s2, ← h1]
  refine tsum_congr fun l => ?_
  rw [← mul_add]
  congr 1
  simp only [lastPassed, hg]
  rcases le_or_gt c ((tasepRings (M + 1)).run y l (Fin.last M)) with h | h
  · rw [if_pos h, if_neg (not_lt.2 h), add_zero]
  · rw [if_neg (not_le.2 h), if_pos h, zero_add]

set_option maxHeartbeats 1600000 in
/-- The change of the probability for one particle when the front is removed. -/
theorem single_cut_bound {A B L T N : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL : 100 + B + 10 * A ≤ L) (hT : 100 + 10 * A + 10 * B + 10 * L ≤ T)
    {n J : ℕ} {y : Fin n → ℤ} (hy : StrictAnti y) (p : Fin n) (c : ℤ)
    (hN : |T ^ 3 - 4 * N| ≤ B * T) (hJ : J + ⌈N + L * T ^ 2⌉₊ ≤ (p : ℕ))
    (hdev : ∀ j : Fin n, j ≤ p → y j + (j : ℕ) < c + (p : ℕ) →
      |((y j + 2 * (j : ℕ) : ℤ) : ℝ) - ((y p + 2 * (p : ℕ) : ℤ) : ℝ)
          - (((c - y p : ℤ) : ℝ) - 2 * N + 1)|
        ≤ A * (T + |((p + 1 - j : ℕ) : ℝ) - N| / T)) :
    (cutRings n J).semi (T ^ 3) (passed (fun _ : Fin 1 => p) fun _ => c) y
        - (cutRings n 0).semi (T ^ 3) (passed (fun _ : Fin 1 => p) fun _ => c) y
      ≤ cutConst * Real.exp (-L) := by
  have hT0 : 0 ≤ T := by linarith
  have ht : 0 ≤ T ^ 3 := pow_nonneg hT0 3
  have hC : 0 ≤ cutConst * Real.exp (-L) := by unfold cutConst; positivity
  have hp := p.isLt
  have hJp : J ≤ (p : ℕ) := by omega
  -- restriction to the particles `J', …, p`
  have red : ∀ J' M : ℕ, J' + M = (p : ℕ) →
      (cutRings n J').semi (T ^ 3) (passed (fun _ : Fin 1 => p) fun _ => c) y
        = (tasepRings (M + 1)).semi (T ^ 3) (lastPassed c)
            (window J' (M + 1) (by omega) y) := by
    intro J' M hJM
    have e : (passed (fun _ : Fin 1 => p) fun _ => c)
        = fun x => lastPassed c (window J' (M + 1) (by omega) x) := by
      funext x
      have e1 : window J' (M + 1) (by omega) x (Fin.last M) = x p :=
        congrArg x (Fin.ext (show M + J' = p by omega))
      unfold passed lastPassed
      rw [e1]
      exact if_congr ⟨fun h => h 0, fun h _ => h⟩ rfl rfl
    rw [e, semi_window _ (abs_lastPassed_le c),
      ← semi_tasep_eq_cut (strictAnti_window _ hy)]
  obtain ⟨M, hM⟩ : ∃ M, J + M = (p : ℕ) := ⟨p - J, by omega⟩
  rw [red J M hM, red 0 p (by omega)]
  set yf := window 0 ((p : ℕ) + 1) (by omega) y with hyf
  set yc := window J (M + 1) (by omega) y with hyc
  have hyf' : StrictAnti yf := strictAnti_window _ hy
  have hyc' : StrictAnti yc := strictAnti_window _ hy
  have ef : yf (Fin.last p) = y p := congrArg y (Fin.ext (show (p : ℕ) + 0 = p by omega))
  have ec : yc (Fin.last M) = y p := congrArg y (Fin.ext (show M + J = p by omega))
  rcases le_or_gt c (y p) with h | h
  · rw [semi_lastPassed_of_le hyc' (ec.symm ▸ h), semi_lastPassed_of_le hyf' (ef.symm ▸ h),
      sub_self]
    exact hC
  rw [semi_lastPassed_eq hyc' (ec.symm ▸ h.le) ht, semi_lastPassed_eq hyf' (ef.symm ▸ h.le) ht,
    ec, ef]
  set K := (c - y p).toNat with hK
  have hKc : (K : ℤ) = c - y p := Int.toNat_of_nonneg (by omega)
  have hK0 : 0 < K := by omega
  set a := eOf yf K yf with ha
  have hv := valid_eOf yf K hyf'
  have haj : ∀ j : Fin ((p : ℕ) + 1),
      a j = min K (y ⟨j, by omega⟩ + (j : ℕ) - (y p + (p : ℕ))).toNat := by
    intro j
    have e1 : yf j = y ⟨j, by omega⟩ :=
      congrArg y (Fin.ext (show (j : ℕ) + 0 = j by omega))
    simp only [ha, eOf, e1, ef]
  have hac : ∀ j : Fin (M + 1), eOf yc K yc j = a ⟨(j : ℕ) + J, by omega⟩ := by
    intro j
    have e1 : yc j = y ⟨j + J, by omega⟩ := rfl
    rw [haj]
    simp only [eOf, e1, ec]
    congr 1
    congr 1
    push_cast
    omega
  have key := lppTail_cut_labels (A := A) (B := B) (L := L) (T := T) (N := N) hA hB hL hT
    (K := K) (p := p) (a := a) hv.1 hv.2
    (by
      rw [haj]
      have e1 : (⟨((Fin.last (p : ℕ) : Fin _) : ℕ), by simp only [Fin.val_last]; omega⟩
          : Fin n) = p := Fin.ext rfl
      rw [e1, Fin.val_last, sub_self]
      simpa using hK0)
    hN (fun j hj => by
      have hjp : (j : ℕ) ≤ p := Nat.lt_succ_iff.1 j.isLt
      have hge : y p + ((p : ℕ) : ℤ) ≤ y ⟨j, by omega⟩ + (j : ℕ) := by
        have h1 := gap_of_strictAnti hyf' (Fin.le_last j)
        have e1 : yf j = y ⟨j, by omega⟩ :=
          congrArg y (Fin.ext (show (j : ℕ) + 0 = j by omega))
        rw [e1, ef, Fin.val_last] at h1
        exact h1
      rw [haj] at hj ⊢
      have hlt : (y ⟨j, by omega⟩ + (j : ℕ) - (y p + (p : ℕ))).toNat < K := by omega
      rw [min_eq_right hlt.le]
      have h2 := hdev ⟨j, by omega⟩ (Fin.le_def.2 hjp) (by simp only; omega)
      simp only at h2
      have e2 : (((y ⟨j, by omega⟩ + (j : ℕ) - (y p + (p : ℕ))).toNat : ℕ) : ℝ)
          = (y ⟨j, by omega⟩ : ℝ) + (j : ℕ) - ((y p : ℝ) + (p : ℕ)) := by
        rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
      have e3 : (K : ℝ) = (c : ℝ) - y p := by
        rw [← Int.cast_natCast (R := ℝ), hKc, Int.cast_sub]
      rw [e2, e3, Nat.cast_sub hjp]
      refine le_trans (le_of_eq (congrArg _ ?_)) h2
      push_cast
      ring) hJ (p + 1 - (M + 1)) (by omega)
  have e : lppTail K (eOf yc K yc) (T ^ 3)
      = lppTail K (fun j : Fin ((p : ℕ) + 1 - (p + 1 - (M + 1))) =>
          a ⟨j + (p + 1 - (M + 1)), by omega⟩) (T ^ 3) := by
    refine lppTail_congr (by omega) (fun j => ?_) _
    rw [hac]
    refine congrArg a (Fin.ext ?_)
    simp only [Fin.val_cast]
    omega
  rw [e]
  linarith

/-- **Cut-off for several particles.** -/
theorem data_cut_bounds {A B L T N : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL : 100 + B + 10 * A ≤ L) (hT : 100 + 10 * A + 10 * B + 10 * L ≤ T)
    {n J k : ℕ} {y : Fin n → ℤ} (hy : StrictAnti y) (m : Fin k → Fin n) (c : Fin k → ℤ)
    (hN : |T ^ 3 - 4 * N| ≤ B * T) (hJ : ∀ i, J + ⌈N + L * T ^ 2⌉₊ ≤ (m i : ℕ))
    (hdev : ∀ i, ∀ j : Fin n, j ≤ m i → y j + (j : ℕ) < c i + (m i : ℕ) →
      |((y j + 2 * (j : ℕ) : ℤ) : ℝ) - ((y (m i) + 2 * (m i : ℕ) : ℤ) : ℝ)
          - (((c i - y (m i) : ℤ) : ℝ) - 2 * N + 1)|
        ≤ A * (T + |((m i + 1 - j : ℕ) : ℝ) - N| / T)) :
    (tasepRings n).semi (T ^ 3) (passed m c) y
        ≤ (cutRings n J).semi (T ^ 3) (passed m c) y ∧
      (cutRings n J).semi (T ^ 3) (passed m c) y
        ≤ (tasepRings n).semi (T ^ 3) (passed m c) y + k * (cutConst * Real.exp (-L)) := by
  have hT0 : 0 ≤ T := by linarith
  rw [semi_tasep_eq_cut hy]
  have h := semi_cut_bounds (J := J) m c (fun i => by have := hJ i; omega) (pow_nonneg hT0 3) y
  refine ⟨h.1, h.2.trans (add_le_add le_rfl ?_)⟩
  refine (sum_le_sum fun i _ => single_cut_bound hA hB hL hT hy (m i) (c i) hN (hJ i)
    (hdev i)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end FiniteRangeExclusion.Tasep
