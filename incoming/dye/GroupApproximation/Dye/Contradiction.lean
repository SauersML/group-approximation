import GroupApproximation.Dye.Equidistribution
import GroupApproximation.Dye.Numbers
import GroupApproximation.Dye.Transfer

/-!
# The contradiction

Let `T` have runs of the lengths `2 ^ R t`, with tiles of the sizes `2 ^ U t` between them, so far
apart that `φ` cannot cross a gap (`Speeds`).  Then the bad sets of level `i` have measure at most a
constant times `2 ^ (-i)` (`Link.measureReal_bad_le`), and there is no `φ`-integrable orbit
equivalence between the odometer and `T` (`Link.false_of_speeds`).
-/

open Filter Finset MeasureTheory
open scoped NNReal

namespace NoQuantitativeDye

/-- The factor by which the gaps are too large for `φ`. -/
def gap (t : ℕ) : ℕ := 2 ^ t * 64 ^ (t + 1)

namespace Link

variable {R U s D : ℕ → ℕ} {φ : ℝ≥0 → ℝ≥0} {M : TypeModel R} (E : Link φ M)

/-! ## The measures of the bad sets -/

theorem beta_le (h : Speeds φ gap R U s D) {t : ℕ} (ht : E.C ≤ t + 1) :
    2 ^ U t * haar.real {x | D t ≤ (E.β x).natAbs} ≤ E.A / 64 ^ (t + 1) := by
  have h1 := E.β_tail t (D t) (gap t * 2 ^ U t) ht (h.short t)
  have h2 : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ one_le_two
  have h3 : (0 : ℝ) ≤ 2 ^ U t * haar.real {x | D t ≤ (E.β x).natAbs} * 64 ^ (t + 1) :=
    mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  unfold gap at h1
  push_cast at h1
  calc 2 ^ U t * haar.real {x | D t ≤ (E.β x).natAbs} * 64 ^ (t + 1)
      ≤ 2 ^ t * (2 ^ U t * haar.real {x | D t ≤ (E.β x).natAbs} * 64 ^ (t + 1)) :=
        le_mul_of_one_le_left h3 h2
    _ = 2 ^ t * 64 ^ (t + 1) * 2 ^ U t * haar.real {x | D t ≤ (E.β x).natAbs} := by ring
    _ ≤ E.A := h1

theorem mixed_le (h : Speeds φ gap R U s D) {t : ℕ} (ht : E.C ≤ t + 1) (i : ℕ) :
    haar.real (E.Mixed (U t) i t) ≤ (E.A + 2 ^ (i + 1 + 1)) / 64 ^ (t + 1) := by
  have h1 := E.measureReal_mixed_le h.strictMono_run (U t) i t (D t)
  have h2 := E.beta_le h ht
  have h3 : (2 * (2 ^ U t * D t) / 2 ^ R (t + 1) : ℝ) ≤ 2 / 64 ^ (t + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : ((gap t * 2 ^ U t * D t : ℕ) : ℝ) ≤ ((2 ^ R (t + 1) : ℕ) : ℝ) :=
      Nat.cast_le.2 (h.run_large t)
    unfold gap at h4
    push_cast at h4
    have h5 : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ one_le_two
    have h6 : (0 : ℝ) ≤ 2 ^ U t * D t * 64 ^ (t + 1) := by positivity
    have h7 := le_mul_of_one_le_left h6 h5
    calc (2 * (2 ^ U t * D t) * 64 ^ (t + 1) : ℝ) = 2 * (2 ^ U t * D t * 64 ^ (t + 1)) := by ring
      _ ≤ 2 * (2 ^ t * (2 ^ U t * D t * 64 ^ (t + 1))) := by linarith
      _ = 2 * (2 ^ t * 64 ^ (t + 1) * 2 ^ U t * D t) := by ring
      _ ≤ 2 * 2 ^ R (t + 1) := by linarith
  have h8 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 ^ (i + 1) by positivity)
  have h9 : (E.A + 2 ^ (i + 1 + 1)) / 64 ^ (t + 1) =
      E.A / 64 ^ (t + 1) + 2 ^ (i + 1) * (2 / 64 ^ (t + 1)) := by
    rw [pow_succ 2 (i + 1)]
    ring
  rw [h9]
  linarith

theorem leaves_le (h : Speeds φ gap R U s D) {i k : ℕ} (hk : k < 2 ^ (i + 1))
    (ht : E.C ≤ 2 ^ (i + 1) + k + 1) :
    haar.real (E.Leaves (U (2 ^ (i + 1) + k)) i k) ≤
      (E.A + 3) / 64 ^ (2 ^ (i + 1) + k + 1) := by
  set t := 2 ^ (i + 1) + k with htdef
  have hit : i ≤ t := by
    have h1 : i + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
    omega
  have ht' : t < 2 ^ (i + 1 + 1) := by
    rw [pow_succ 2 (i + 1)]
    omega
  have h1 := E.measureReal_leaves_le (U t) i k (s t)
  rw [← htdef] at h1
  have hT : (0 : ℝ) < 64 ^ (t + 1) := by positivity
  -- a period, compared with the gap
  have hP : (2 : ℝ) ^ (R t + i) ≤ 2 ^ t * 2 ^ R t := by
    rw [← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have h2 : (2 : ℝ) ^ (R t + i) / 2 ^ R (2 ^ (i + 1 + 1)) ≤ 1 / 64 ^ (t + 1) := by
    rw [div_le_div_iff₀ (by positivity) hT, one_mul]
    have h3 : ((gap t * 2 ^ R t : ℕ) : ℝ) ≤ ((2 ^ R (2 ^ (i + 1 + 1)) : ℕ) : ℝ) :=
      Nat.cast_le.2 ((h.mul_run_le t).trans
        (Nat.pow_le_pow_right Nat.zero_lt_two (h.size_lt_run ht').le))
    unfold gap at h3
    push_cast at h3
    calc (2 : ℝ) ^ (R t + i) * 64 ^ (t + 1) ≤ 2 ^ t * 2 ^ R t * 64 ^ (t + 1) :=
          mul_le_mul_of_nonneg_right hP hT.le
      _ = 2 ^ t * 64 ^ (t + 1) * 2 ^ R t := by ring
      _ ≤ _ := h3
  have h4 : (2 : ℝ) ^ (R t + i) * (2 * s t / 2 ^ U t) ≤ 2 / 64 ^ (t + 1) := by
    have h5 : ((gap t * 2 ^ R t * s t : ℕ) : ℝ) ≤ ((2 ^ U t : ℕ) : ℝ) :=
      Nat.cast_le.2 (h.size_large t)
    unfold gap at h5
    push_cast at h5
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hT]
    calc (2 : ℝ) ^ (R t + i) * (2 * s t) * 64 ^ (t + 1)
        ≤ 2 ^ t * 2 ^ R t * (2 * s t) * 64 ^ (t + 1) := by gcongr
      _ = 2 * (2 ^ t * 64 ^ (t + 1) * 2 ^ R t * s t) := by ring
      _ ≤ 2 * 2 ^ U t := by linarith
  have h6 : (2 : ℝ) ^ (R t + i) * haar.real {x | s t ≤ (E.α x).natAbs} ≤
      E.A / 64 ^ (t + 1) := by
    have h7 := E.α_tail t (s t) (gap t * 2 ^ R t) ht (h.thick t)
    unfold gap at h7
    push_cast at h7
    rw [le_div_iff₀ hT]
    calc (2 : ℝ) ^ (R t + i) * haar.real {x | s t ≤ (E.α x).natAbs} * 64 ^ (t + 1)
        ≤ 2 ^ t * 2 ^ R t * haar.real {x | s t ≤ (E.α x).natAbs} * 64 ^ (t + 1) := by gcongr
      _ = 2 ^ t * 64 ^ (t + 1) * 2 ^ R t * haar.real {x | s t ≤ (E.α x).natAbs} := by ring
      _ ≤ E.A := h7
  have h8 : (E.A + 3) / 64 ^ (t + 1) =
      1 / 64 ^ (t + 1) + (2 / 64 ^ (t + 1) + E.A / 64 ^ (t + 1)) := by ring
  rw [mul_add] at h1
  rw [h8]
  linarith

/-- The bad sets of level `i` have measure at most a constant times `2 ^ (-i)`. -/
theorem measureReal_bad_le (h : Speeds φ gap R U s D) {i : ℕ} (hi : E.C ≤ i) :
    haar.real (E.Bad U i) ≤ (E.A + 3) * (1 / 2) ^ i := by
  have hA := E.A_nonneg
  have hi2 : i + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
  have hpow : 2 ^ (i + 1 + 1) = 2 * 2 ^ (i + 1) := by ring
  -- all exponents of `64` are at least `i + 2`
  have hexp : ∀ {a : ℝ} {t : ℕ}, 0 ≤ a → i + 2 ≤ t + 1 →
      a / 64 ^ (t + 1) ≤ a / 64 ^ (i + 2) := fun ha ht ↦
    div_le_div_of_nonneg_left ha (by positivity) (pow_le_pow_right₀ (by norm_num) ht)
  have h1 : haar.real (E.Mixed (U (2 ^ (i + 1 + 1) - 1)) (i + 1) (2 ^ (i + 1 + 1) - 1)) ≤
      (E.A + 2 ^ (i + 1 + 1 + 1)) / 64 ^ (i + 2) :=
    (E.mixed_le h (by omega) (i + 1)).trans (hexp (by positivity) (by omega))
  have h2 : ∀ k ∈ range (2 ^ (i + 1)), haar.real
      (E.Mixed (U (2 ^ (i + 1) + k)) i (2 ^ (i + 1) + k) ∪ E.Crowded (U (2 ^ (i + 1) + k)) i k) ≤
      (E.A + 2 ^ (i + 1 + 1)) / 64 ^ (i + 2) + 2 ^ i * ((E.A + 3) / 64 ^ (i + 2)) := by
    intro k hk
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · exact (E.mixed_le h (by omega) i).trans (hexp (by positivity) (by omega))
    · refine (E.measureReal_crowded_le h.strictMono_run _ i k).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (E.leaves_le h (mem_range.1 hk) (by omega)).trans (hexp (by positivity) (by omega))
  have h3 : haar.real (⋃ k ∈ range (2 ^ (i + 1)),
      (E.Mixed (U (2 ^ (i + 1) + k)) i (2 ^ (i + 1) + k) ∪ E.Crowded (U (2 ^ (i + 1) + k)) i k)) ≤
      2 ^ (i + 1) * ((E.A + 2 ^ (i + 1 + 1)) / 64 ^ (i + 2) +
        2 ^ i * ((E.A + 3) / 64 ^ (i + 2))) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum h2).trans_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h4 := measureReal_union_le (μ := haar)
    (E.Mixed (U (2 ^ (i + 1 + 1) - 1)) (i + 1) (2 ^ (i + 1 + 1) - 1))
    (⋃ k ∈ range (2 ^ (i + 1)),
      (E.Mixed (U (2 ^ (i + 1) + k)) i (2 ^ (i + 1) + k) ∪ E.Crowded (U (2 ^ (i + 1) + k)) i k))
  refine h4.trans ((add_le_add h1 h3).trans ?_)
  -- the rest is arithmetic with `u = 2 ^ i`
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 2 ^ i := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by
    rw [hu]
    exact one_le_pow₀ one_le_two
  have hu0 : 0 < u := by linarith
  have h64 : (64 : ℝ) ^ (i + 2) = 4096 * u ^ 6 := by
    have h : (2 : ℝ) ^ 6 = 64 := by norm_num
    rw [hu, ← pow_mul, mul_comm i 6, pow_mul, h]
    ring
  have hhalf : (1 / 2 : ℝ) ^ i = 1 / u := by rw [hu, div_pow, one_pow]
  have e1 : (2 : ℝ) ^ (i + 1) = 2 * u := by rw [hu]; ring
  have e2 : (2 : ℝ) ^ (i + 1 + 1) = 4 * u := by rw [hu]; ring
  have e3 : (2 : ℝ) ^ (i + 1 + 1 + 1) = 8 * u := by rw [hu]; ring
  rw [h64, hhalf, e1, e2, e3, ← hu]
  have hsum : (E.A + 8 * u) / (4096 * u ^ 6) + 2 * u * ((E.A + 4 * u) / (4096 * u ^ 6) +
      u * ((E.A + 3) / (4096 * u ^ 6))) =
      (E.A + 8 * u + 2 * u * (E.A + 4 * u + u * (E.A + 3))) / (4096 * u ^ 6) := by
    ring
  rw [hsum, mul_one_div, div_le_div_iff₀ (by positivity) hu0]
  have hu2 : u ≤ u ^ 2 := by nlinarith
  have hu3 : 1 ≤ u ^ 2 := by nlinarith
  have hAu : E.A * u ≤ E.A * u ^ 2 := mul_le_mul_of_nonneg_left hu2 hA
  have hAu1 : E.A ≤ E.A * u ^ 2 := le_mul_of_one_le_right hA hu3
  have h5 : E.A + 8 * u + 2 * u * (E.A + 4 * u + u * (E.A + 3)) ≤ (5 * E.A + 22) * u ^ 2 := by
    nlinarith
  have hu6 : u ^ 2 * u ≤ u ^ 6 := by
    calc u ^ 2 * u = u ^ 3 := by ring
      _ ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  calc (E.A + 8 * u + 2 * u * (E.A + 4 * u + u * (E.A + 3))) * u
      ≤ (5 * E.A + 22) * u ^ 2 * u := mul_le_mul_of_nonneg_right h5 hu0.le
    _ = (5 * E.A + 22) * (u ^ 2 * u) := by ring
    _ ≤ (5 * E.A + 22) * u ^ 6 := mul_le_mul_of_nonneg_left hu6 (by positivity)
    _ ≤ (4096 * (E.A + 3)) * u ^ 6 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (E.A + 3) * (4096 * u ^ 6) := by ring

/-! ## The contradiction -/

include E in
/-- A transformation whose runs have the lengths chosen for `φ` has no link with the odometer. -/
theorem false_of_speeds (h : Speeds φ gap R U s D) (hR : ∀ t, R t + t < R (t + 1)) : False := by
  have hU : Monotone U := h.strictMono_size.monotone
  have hA := E.A_nonneg
  set B : ℝ := E.A + 3 with hBdef
  have hB0 : 0 < B := by linarith
  -- the first level
  have hc : 0 < 8 * (B + 1) + (1 + 3 * B) := by linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < 1 / 2 / (8 * (B + 1) + (1 + 3 * B)) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  set i₀ := max m E.C with hi₀
  have hi₀C : E.C ≤ i₀ := le_max_right _ _
  have hsmall : (8 * (B + 1) + (1 + 3 * B)) * (1 / 2) ^ i₀ < 1 / 2 := by
    have h1 : (1 / 2 : ℝ) ^ i₀ ≤ (1 / 2) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
    have h2 := (lt_div_iff₀ hc).1 (h1.trans_lt hm)
    linarith
  -- the last level
  obtain ⟨n₀, hn₀⟩ := exists_forall_measureReal_ne_le (E.measurable_L i₀) (E.L_lt i₀)
    (show (0 : ℝ) < 1 / 4 by norm_num)
  set I := i₀ + n₀ with hI
  set n := U (2 ^ (I + 1 + 1) - 1) with hn
  have hnn : n₀ ≤ n := by
    have h1 : I + 1 + 1 < 2 ^ (I + 1 + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (I + 1 + 1) - 1 ≤ n := h.strictMono_size.le_apply
    omega
  -- some translation separates the types of the last level
  have hη : ∀ l, haar.real {x | E.L (I + 1) x = l} ≤ (1 / 2) ^ (I + 1) := by
    intro l
    by_cases hl : l < 2 ^ (I + 1)
    · have h1 : haar.real {x | E.L (I + 1) x = l} = M.ν.real {y | M.typ (I + 1) y = l} :=
        E.F_mp.measureReal_preimage (s := {y | M.typ (I + 1) y = l})
          (measurableSet_discrete (M.measurable_typ (I + 1)) fun a ↦ a = l).nullMeasurableSet
      rw [h1, M.measureReal_typ_eq hR hl]
    · have h1 : {x | E.L (I + 1) x = l} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ hl (by
          rw [← (show E.L (I + 1) x = l from hx)]
          exact E.L_lt _ x)
      rw [h1, measureReal_empty]
      positivity
  have hκ : haar.real {x | E.L (I + 1) (base n x) ≠ E.L (I + 1) x} ≤ B * (1 / 2) ^ I := by
    refine (measureReal_mono fun x hx ↦ ?_).trans
      (E.measureReal_bad_le h (hi₀C.trans (Nat.le_add_right _ _)))
    refine Or.inl ⟨?_, 0, Nat.two_pow_pos _, ?_⟩
    · have h1 : 0 < 2 ^ (I + 1 + 1) := Nat.two_pow_pos _
      omega
    · rw [Nat.cast_zero, add_zero]
      exact hx
  obtain ⟨w, hw, hsep⟩ := exists_measureReal_eq_le (E.measurable_L (I + 1)) n hη hκ
  -- from the first to the last level
  have h1 := E.measureReal_agree_le_add hU (B := B) (i₀ := i₀)
    (fun i hi ↦ E.measureReal_bad_le h (hi₀C.trans hi)) (n₀ + 1) (n := n) le_rfl hw
  have h2 : haar.real (E.Agree (i₀ + (n₀ + 1)) w) ≤ (1 / 2) ^ (I + 1) + 3 * (B * (1 / 2) ^ I) :=
    hsep
  -- at the first level most types agree
  have h3 := hn₀ n hnn w hw
  have h4 : (1 : ℝ) ≤ haar.real (E.Agree i₀ w) +
      haar.real {x | E.L i₀ x ≠ E.L i₀ (x + w)} := by
    have h5 := measureReal_union_le (μ := haar) (E.Agree i₀ w) {x | E.L i₀ x ≠ E.L i₀ (x + w)}
    have h6 : E.Agree i₀ w ∪ {x | E.L i₀ x ≠ E.L i₀ (x + w)} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ em (E.L i₀ x = E.L i₀ (x + w))
    rwa [h6, probReal_univ] at h5
  have h7 : (1 / 2 : ℝ) ^ (I + 1) ≤ (1 / 2) ^ i₀ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h8 : (1 / 2 : ℝ) ^ I ≤ (1 / 2) ^ i₀ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h9 : B * (1 / 2) ^ I ≤ B * (1 / 2) ^ i₀ := mul_le_mul_of_nonneg_left h8 hB0.le
  have h10 : (0 : ℝ) ≤ (1 / 2) ^ (i₀ + (n₀ + 1)) := by positivity
  have h11 : 8 * (B + 1) * ((1 / 2) ^ i₀ - (1 / 2) ^ (i₀ + (n₀ + 1))) ≤
      8 * (B + 1) * (1 / 2 : ℝ) ^ i₀ :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h12 : (8 * (B + 1) + (1 + 3 * B)) * (1 / 2 : ℝ) ^ i₀ =
      8 * (B + 1) * (1 / 2) ^ i₀ + ((1 / 2) ^ i₀ + 3 * (B * (1 / 2) ^ i₀)) := by ring
  rw [h12] at hsmall
  linarith

end Link

end NoQuantitativeDye
