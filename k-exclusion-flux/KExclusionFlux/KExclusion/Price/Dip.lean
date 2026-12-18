/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Cells
public import KExclusionFlux.KExclusion.Price.Lower

/-!
# All excesses of a slab

The *dip* of a slab of time is the largest amount by which the excess of a way through the slab is
below zero, for all ways that begin in a given cell (`dip`).  The cell is as wide as the slab is
long.

* `Cone.neg_dip_le_excess`: no way from the cell, wherever it ends, has an excess below minus the
  dip.  Ways to far places have no negative excess at all.
* `dip_congr`: the dip depends on near clocks only.
* `Cone.exists_lower`: the dip exceeds `s` units with probability at most a constant times
  `s ^ (-κ)`, for one `κ > 2`, like a single excess.

For the last statement go around: from one point before the slab to all places of the cell, through
the slab, and on to one point after it.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace KExclusionFlux.KExclusion.Price

/-- The largest amount by which the excess of a way from a place `u` at the time `m` to a place `v`
at the time `m + n` is below zero, for `|u - c| ≤ n` and `|v - u| ≤ n`. -/
noncomputable def dip (a b w : ℝ) (m n : ℕ) (c : ℤ) (ω : Blocks) : ℝ :=
  cellMax (fun u ↦ cellMax (fun v ↦ -excess a b w ω m n u v) u n) c n

variable {a b w lo hi β ε : ℝ} {g : ℝ → ℝ} {R : ℕ → ℝ}

theorem dip_nonneg (a b w : ℝ) (m n : ℕ) (c : ℤ) (ω : Blocks) : 0 ≤ dip a b w m n c ω :=
  cellMax_nonneg _ _ _

theorem hasMoments_dip (ha : 0 ≤ a) (hb : 0 ≤ b) (w : ℝ) (m n : ℕ) (c : ℤ) :
    HasMoments (dip a b w m n c) :=
  hasMoments_cellMax (X := fun u ω ↦ cellMax (fun v ↦ -excess a b w ω m n u v) u n)
    (fun u ↦ hasMoments_cellMax (X := fun v ω ↦ -excess a b w ω m n u v)
      (fun v ↦ (hasMoments_excess ha hb w m n u v).neg) u n) c n

theorem dip_shift (a b w : ℝ) (m n k : ℕ) (c u : ℤ) (ω : Blocks) :
    dip a b w m n c (shift u k ω) = dip a b w (m + k) n (c + u) ω := by
  unfold dip
  simp only [excess_shift]
  rw [← cellMax_add (fun u' ↦ cellMax (fun v ↦ -excess a b w ω (m + k) n u' v) u' n) c u n]
  refine congrArg (fun f ↦ cellMax f c n) (funext fun u' ↦ ?_)
  exact cellMax_add (fun v ↦ -excess a b w ω (m + k) n (u' + u) v) u' u n

/-- **The law of the dip depends only on the length of the slab.** -/
theorem identDistrib_dip (ha : 0 ≤ a) (hb : 0 ≤ b) (w : ℝ) (m n : ℕ) (c : ℤ) :
    IdentDistrib (dip a b w m n c) (dip a b w 0 n 0) blockLaw blockLaw := by
  have h := identDistrib_shift (hasMoments_dip ha hb w 0 n 0).1 c m
  have e : (fun ω ↦ dip a b w 0 n 0 (shift c m ω)) = dip a b w m n c := funext fun ω ↦ by
    rw [dip_shift, Nat.zero_add, zero_add]
  rwa [e] at h

theorem real_dip (ha : 0 ≤ a) (hb : 0 ≤ b) (w : ℝ) (m m' n : ℕ) (c c' : ℤ) (t : ℝ) :
    blockLaw.real {ω | t ≤ dip a b w m n c ω} = blockLaw.real {ω | t ≤ dip a b w m' n c' ω} :=
  congrArg ENNReal.toReal (((identDistrib_dip ha hb w m n c).trans
    (identDistrib_dip ha hb w m' n c').symm).measure_mem_eq (measurableSet_Ici (a := t)))

/-- **The dip depends on near clocks only.** -/
theorem dip_congr (ha : 0 ≤ a) (hb : 0 ≤ b) {A : ℕ} (hA : w ≤ min a b * A) {m n : ℕ} {c : ℤ}
    {ω ω' : Blocks} (h : ∀ e ∈ block c ((A + 1) * n) m n, ω e = ω' e) :
    dip a b w m n c ω = dip a b w m n c ω' := by
  refine cellMax_congr fun u hu ↦ congrArg (fun x ↦ max x 0) (cellMax_congr fun v _ ↦ ?_)
  have h₁ : |(u : ℝ) - c| ≤ n := by exact_mod_cast hu
  have h₂ := max_sub_excess_congr (a := a) (b := b) (w := w) ha hb (H := 0) h₁ (by
    have h₃ : (((A + 1) * n : ℕ) : ℝ) - n = A * n := by
      push_cast
      ring
    rw [h₃, zero_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg n)) h v
  rwa [zero_sub, zero_sub] at h₂

/-- In far directions the steps alone cost the whole price. -/
theorem Cone.mul_le_excess_of_far (h : Cone a b w lo hi g) (ω : Blocks) (m : ℕ) {n : ℕ}
    (hn : 1 ≤ n) {u v : ℤ} (huv : (n : ℤ) ≤ |v - u|) :
    n * g (((v - u : ℤ) : ℝ) / n) ≤ excess a b w ω m n u v := by
  have h₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ : 1 ≤ |((v - u : ℤ) : ℝ) / n| := by
    rw [abs_div, abs_of_pos h₀, one_le_div h₀]
    exact_mod_cast huv
  have h₂ := mul_le_mul_of_nonneg_left (h.far _ h₁) h₀.le
  refine le_trans ?_ (toll_sub_le_excess h.a_pos.le h.b_pos.le w ω m n u v)
  have e₁ : (n : ℝ) * (a * (((v - u : ℤ) : ℝ) / n)) = a * ((v : ℝ) - u) := by
    rw [mul_left_comm, mul_div_cancel₀ _ h₀.ne', Int.cast_sub]
  have e₂ : (n : ℝ) * -(b * (((v - u : ℤ) : ℝ) / n)) = b * ((u : ℝ) - v) := by
    rw [mul_neg, mul_left_comm, mul_div_cancel₀ _ h₀.ne', Int.cast_sub]
    ring
  rw [mul_max_of_nonneg _ _ h₀.le, e₁, e₂] at h₂
  unfold toll
  linarith

/-- **No way from the cell has an excess below minus the dip.** -/
theorem Cone.neg_dip_le_excess (h : Cone a b w lo hi g) (ω : Blocks) (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {c u : ℤ} (hu : |u - c| ≤ n) (v : ℤ) : -dip a b w m n c ω ≤ excess a b w ω m n u v := by
  rcases le_total |v - u| (n : ℤ) with h₁ | h₁
  · have h₂ := le_cellMax (fun v ↦ -excess a b w ω m n u v) h₁
    have h₃ := le_cellMax (fun u ↦ cellMax (fun v ↦ -excess a b w ω m n u v) u n) hu
    have h₄ : -excess a b w ω m n u v ≤ dip a b w m n c ω := h₂.trans h₃
    linarith
  · have h₂ := h.mul_le_excess_of_far ω m hn h₁
    have h₃ := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (h.nonneg (((v - u : ℤ) : ℝ) / n))
    have h₄ := dip_nonneg a b w m n c ω
    linarith

/-- **All excesses of a slab.** -/
theorem Cone.exists_lower (h : Cone a b w lo hi g) (hε : 0 ≤ ε) (hβ : 0 < β - ε)
    (hβ' : β + ε < 1) : ∃ κ C : ℝ, 2 < κ ∧ 1 ≤ C ∧ ∀ R : ℕ → ℝ, Gauged a b w lo hi β ε R →
      (∀ (m : ℕ) (y : ℤ), 1 ≤ m → Inner lo hi (y / m) → ∀ s : ℝ, 0 < s →
        blockLaw.real {ω | s * R m ≤ max (-excess a b w ω 0 m 0 y) 0} ≤ C * s ^ (-κ)) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ (m : ℕ) (c : ℤ) (s : ℝ), 0 < s →
        blockLaw.real {ω | s * R n ≤ dip a b w m n c ω} ≤ C * s ^ (-κ) := by
  have ha := h.a_pos.le
  have hb := h.b_pos.le
  have hd : 0 < hi - lo := sub_pos.2 h.lo_lt_hi
  obtain ⟨κ, C₂, hκ, hC₂, hlow⟩ := h.exists_low hε hβ hβ'
  obtain ⟨r, hr⟩ := exists_nat_gt (max (1 / (β - ε)) κ)
  have hr₁ := (le_max_left _ _).trans_lt hr
  have hr₂ := (le_max_right _ _).trans_lt hr
  rw [div_lt_iff₀ hβ] at hr₁
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 2 * r + 2 := ⟨_, rfl⟩
  have hq₁ : (r : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : r < q)
  have hq₂ : 1 < ((2 * r + 2 : ℕ) : ℝ) * (β - ε) := by
    rw [← hq]
    exact hr₁.trans (mul_lt_mul_of_pos_right hq₁ hβ)
  have hqκ : κ ≤ (q : ℝ) := (hr₂.trans hq₁).le
  obtain ⟨L, B, C₁, hL, -, hB, -, hdB, hC₁, hcell⟩ := h.exists_cell hβ hq₂ 0 0
  rw [← hq] at hcell
  -- the constants
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 4 * (B * L) + 1 := ⟨_, rfl⟩
  have hBL : (0 : ℝ) ≤ B * L := mul_nonneg (Nat.cast_nonneg B) (Nat.cast_nonneg L)
  have hx₁ : 1 ≤ x := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = x ^ (β + ε) := ⟨_, rfl⟩
  have hQ₁ : 1 ≤ Q := by
    rw [hQ]
    exact Real.one_le_rpow hx₁ (by linarith)
  have hQ₃ : 0 < 3 * Q := by linarith
  have c₁ : 0 ≤ C₁ * (3 * Q) ^ q := mul_nonneg hC₁ (pow_pos hQ₃ q).le
  have c₂ : 0 ≤ C₂ * (3 * Q) ^ κ := mul_nonneg (by linarith) (Real.rpow_nonneg hQ₃.le κ)
  refine ⟨κ, C₂ + 2 * (C₁ * (3 * Q) ^ q) + C₂ * (3 * Q) ^ κ, hκ, by linarith,
    fun R hR ↦ ⟨fun m y hm hy s hs ↦ ?_, fun n hn m c s hs ↦ ?_⟩⟩
  · exact (hlow R hR m y hm hy s hs).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hs.le _))
  have hsκ : 0 < s ^ (-κ) := Real.rpow_pos_of_pos hs _
  rcases le_or_gt s 1 with hs₁ | hs₁
  · have h₁ : 1 ≤ s ^ (-κ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs₁ (by linarith)
    exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le (by linarith) h₁)
  -- a cell that contains all places in question
  obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near (x := 2 * n) (y := L) (by omega) (by omega)
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = L ^ (k + 1) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = B * L ^ (k + 1) := ⟨_, rfl⟩
  have hP₁ : P ≤ 2 * n * L := by
    rw [hP, pow_succ]
    exact Nat.mul_le_mul_right L hk₁
  rw [← hP] at hk₂
  have hTP : T = B * P := by rw [hT, hP]
  have hT₁ : 1 ≤ T := by
    rw [hTP]
    exact Nat.mul_pos hB (by omega)
  have n₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n₂ : 2 * (n : ℝ) ≤ P := by exact_mod_cast hk₂.le
  have hT₂ : (T : ℝ) ≤ 2 * (B * L) * n := by
    have h₁ : (P : ℝ) ≤ 2 * n * L := by exact_mod_cast hP₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) B)
    rw [hTP, Nat.cast_mul]
    linarith
  have hdT : 32 * (P : ℝ) ≤ (hi - lo) * T := by
    rw [hTP, Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdB (Nat.cast_nonneg P)
  have hBLn : 0 ≤ (B * L : ℝ) * n := mul_nonneg hBL (Nat.cast_nonneg n)
  have hRn : 0 < R n := hR.pos hn
  have hRT : R T ≤ Q * R n := by
    rw [hQ]
    refine hR.le_mul_rpow' hβ.le hε hn hT₁ hx₁ ?_
    rw [hx]
    linarith
  have hRS : R (T + n + T) ≤ Q * R n := by
    rw [hQ]
    refine hR.le_mul_rpow' hβ.le hε hn (by omega) hx₁ ?_
    rw [hx]
    push_cast
    linarith
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (lo + hi) / 2 := ⟨_, rfl⟩
  have v₁ : -1 ≤ v := by linarith [h.neg_one_lt, h.lo_lt_hi]
  have v₂ : v ≤ 1 := by linarith [h.lt_one, h.lo_lt_hi]
  obtain ⟨F, hF⟩ : ∃ F : ℤ, F = ⌊v * T⌋ := ⟨_, rfl⟩
  have f₁ : (F : ℝ) ≤ v * T := by
    rw [hF]
    exact Int.floor_le _
  have f₂ : v * T < F + 1 := by
    rw [hF]
    exact Int.lt_floor_add_one _
  have f₃ : |(F : ℝ) - v * T| ≤ (hi - lo) / 8 * T := by
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the ways before the slab, after it, and the whole way
  have I₁ := (hcell R hR (k + 1) 0 (-F) 0).1 (by
    rw [← hT, ← hv, Int.cast_zero, Int.cast_neg, zero_sub, neg_neg]
    exact f₃)
  have I₂ := (hcell R hR (k + 1) (T + n) F 0).2 (by
    rw [← hT, ← hv, Int.cast_zero, sub_zero]
    exact f₃)
  rw [← hT, ← hP] at I₁ I₂
  obtain ⟨M₁, hM₁⟩ : ∃ M : Blocks → ℝ, M = fun ω ↦
      cellMax (fun z ↦ excess a b w ω 0 T (-F) z) 0 P := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M : Blocks → ℝ, M = fun ω ↦
      cellMax (fun z ↦ excess a b w ω (T + n) T z F) 0 P := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Blocks → ℝ, V = fun ω ↦
      max (-excess a b w ω 0 (T + n + T) (-F) F) 0 := ⟨_, rfl⟩
  have pw : ∀ ω, dip a b w T n 0 ω ≤ M₁ ω + M₂ ω + V ω := by
    intro ω
    have p₁ : 0 ≤ M₁ ω := by
      rw [hM₁]
      exact cellMax_nonneg _ _ _
    have p₂ : 0 ≤ M₂ ω := by
      rw [hM₂]
      exact cellMax_nonneg _ _ _
    have p₃ : 0 ≤ V ω := by
      rw [hV]
      exact le_max_right _ _
    have p₄ : 0 ≤ M₁ ω + M₂ ω + V ω := by linarith
    refine cellMax_le p₄ fun u hu ↦ cellMax_le p₄ fun u' hu' ↦ ?_
    have h₁ := excess_add_le ha hb w ω 0 (T + n) T (-F) u' F
    have h₂ := excess_add_le ha hb w ω 0 T n (-F) u u'
    rw [Nat.zero_add] at h₁ h₂
    have h₃ : excess a b w ω 0 T (-F) u ≤ M₁ ω := by
      rw [hM₁]
      exact le_cellMax (fun z ↦ excess a b w ω 0 T (-F) z) (hu.trans (by omega))
    have h₄ : excess a b w ω (T + n) T u' F ≤ M₂ ω := by
      rw [hM₂]
      refine le_cellMax (fun z ↦ excess a b w ω (T + n) T z F) ?_
      have h₅ := abs_sub_le u' u 0
      omega
    have h₅ : -excess a b w ω 0 (T + n + T) (-F) F ≤ V ω := by
      rw [hV]
      exact le_max_left _ _
    linarith
  -- the three tails
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = s * R n / 3 := ⟨_, rfl⟩
  have ht₀ : 0 < t := by
    rw [ht]
    exact div_pos (mul_pos hs hRn) three_pos
  have hsq : 1 / s ^ q ≤ s ^ (-κ) := by
    rw [Real.rpow_neg hs.le, one_div]
    refine inv_anti₀ (Real.rpow_pos_of_pos hs _) ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hs₁.le hqκ
  have up : ∀ M : Blocks → ℝ, HasMoments M → (∀ ω, 0 ≤ M ω) →
      ∫ ω, M ω ^ q ∂blockLaw ≤ C₁ * R T ^ q →
        blockLaw.real {ω | t ≤ M ω} ≤ C₁ * (3 * Q) ^ q * s ^ (-κ) := by
    intro M h₁ h₂ h₃
    refine (h₁.real_le h₂ ht₀ q (h₃.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hR.pos hT₁).le hRT q) hC₁))).trans ?_
    have h₄ : Q * R n / t = 3 * Q / s := by
      rw [ht, div_eq_div_iff (div_pos (mul_pos hs hRn) three_pos).ne' hs.ne']
      ring
    have h₅ : C₁ * (Q * R n) ^ q / t ^ q = C₁ * (3 * Q) ^ q * (1 / s ^ q) := by
      rw [mul_div_assoc, ← div_pow, h₄, div_pow]
      ring
    rw [h₅]
    exact mul_le_mul_of_nonneg_left hsq c₁
  have b₁ : blockLaw.real {ω | t ≤ M₁ ω} ≤ C₁ * (3 * Q) ^ q * s ^ (-κ) := by
    rw [hM₁]
    exact up _ (hasMoments_cellMax (fun z ↦ hasMoments_excess ha hb w 0 T (-F) z) 0 P)
      (fun ω ↦ cellMax_nonneg _ _ _) I₁
  have b₂ : blockLaw.real {ω | t ≤ M₂ ω} ≤ C₁ * (3 * Q) ^ q * s ^ (-κ) := by
    rw [hM₂]
    exact up _ (hasMoments_cellMax (fun z ↦ hasMoments_excess ha hb w (T + n) T z F) 0 P)
      (fun ω ↦ cellMax_nonneg _ _ _) I₂
  have b₃ : blockLaw.real {ω | t ≤ V ω} ≤ C₂ * (3 * Q) ^ κ * s ^ (-κ) := by
    have h₁ : Inner lo hi ((F - -F : ℤ) / (T + n + T : ℕ)) := by
      refine inner_div (by exact_mod_cast (by omega : 0 < T + n + T)) ?_
      have h₂ : ((F - -F : ℤ) : ℝ) - v * (T + n + T : ℕ) = 2 * (F - v * T) - v * n := by
        push_cast
        ring
      have h₃ := mul_le_mul_of_nonneg_right v₁ (Nat.cast_nonneg (α := ℝ) n)
      have h₄ := mul_le_mul_of_nonneg_right v₂ (Nat.cast_nonneg (α := ℝ) n)
      have h₅ : (hi - lo) / 4 * ((T + n + T : ℕ) : ℝ) = (hi - lo) * T / 2 + (hi - lo) * n / 4 := by
        push_cast
        ring
      have h₆ : 0 ≤ (hi - lo) * n := mul_nonneg hd.le (Nat.cast_nonneg n)
      rw [← hv, h₂, h₅]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h₂ := hlow R hR (T + n + T) (F - -F) (by omega) h₁ (s / (3 * Q)) (div_pos hs hQ₃)
    have h₃ : (s / (3 * Q)) ^ (-κ) = (3 * Q) ^ κ * s ^ (-κ) := by
      rw [Real.div_rpow hs.le hQ₃.le, Real.rpow_neg hQ₃.le κ, div_inv_eq_mul, mul_comm]
    rw [h₃, ← mul_assoc] at h₂
    refine le_trans ?_ h₂
    have h₄ := real_excess_mem a b w 0 (T + n + T) (-F) F (s := {z : ℝ | t ≤ max (-z) 0})
      (measurableSet_le measurable_const (measurable_neg.max measurable_const))
    rw [hV]
    refine h₄.le.trans (measureReal_mono fun ω hω ↦ ?_)
    have h₆ : t ≤ max (-excess a b w ω 0 (T + n + T) 0 (F - -F)) 0 := hω
    refine le_trans ?_ h₆
    have h₅ := mul_le_mul_of_nonneg_left hRS (div_pos hs hQ₃).le
    refine h₅.trans (le_of_eq ?_)
    rw [ht, div_mul_eq_mul_div, div_eq_div_iff hQ₃.ne' three_ne_zero]
    ring
  -- together
  rw [real_dip ha hb w m T n c 0]
  have h₁ : {ω | s * R n ≤ dip a b w T n 0 ω} ⊆
      {ω | t ≤ M₁ ω} ∪ {ω | t ≤ M₂ ω} ∪ {ω | t ≤ V ω} := by
    intro ω hω
    have h₂ : s * R n ≤ M₁ ω + M₂ ω + V ω := le_trans hω (pw ω)
    by_contra h₃
    have h₄ : ¬ t ≤ M₁ ω := fun h ↦ h₃ (Or.inl (Or.inl h))
    have h₅ : ¬ t ≤ M₂ ω := fun h ↦ h₃ (Or.inl (Or.inr h))
    have h₆ : ¬ t ≤ V ω := fun h ↦ h₃ (Or.inr h)
    rw [not_le] at h₄ h₅ h₆
    linarith
  have h₂ := measureReal_union_le (μ := blockLaw) ({ω | t ≤ M₁ ω} ∪ {ω | t ≤ M₂ ω}) {ω | t ≤ V ω}
  have h₃ := measureReal_union_le (μ := blockLaw) {ω | t ≤ M₁ ω} {ω | t ≤ M₂ ω}
  have h₄ : 0 ≤ C₂ * s ^ (-κ) := mul_nonneg (by linarith) hsκ.le
  refine (measureReal_mono h₁).trans (h₂.trans ?_)
  linarith

end KExclusionFlux.KExclusion.Price
