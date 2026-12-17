import GroupApproximation.SmoothCAT.ThickeningCone

/-!
# The cone over a cycle is the plane

The cycle has the vertices `0, …, M + 1`. The vertex `k ≤ M` goes to the point `(k, 1)` of the
plane, and `M + 1` goes to `(-1, -1)`. The rays through these points divide the plane into `M + 2`
sectors, so the linear map is a bijection from the cone over the cycle to the plane (`circle_inj`
and `circle_surj`).
-/

namespace SmoothCAT

namespace Thicken

/-- The vertex `k` is an end of the edge `e` of the cycle with the vertices `0, …, M + 1`. -/
def InEdge {M : ℕ} (e k : Fin (M + 2)) : Prop :=
  k.1 = e.1 ∨ k.1 = e.1 + 1 ∨ e.1 = M + 1 ∧ k.1 = 0

/-- The cone over the cycle. -/
def circleCone (M : ℕ) : Set (Fin (M + 2) → ℝ) :=
  {y | (∀ k, 0 ≤ y k) ∧ ∃ e, ∀ k, y k ≠ 0 → InEdge e k}

/-- The first coordinates of the images of the vertices. -/
noncomputable def wx (M : ℕ) (k : Fin (M + 2)) : ℝ := if k.1 ≤ M then (k.1 : ℝ) else -1

/-- The second coordinates of the images of the vertices. -/
noncomputable def wy (M : ℕ) (k : Fin (M + 2)) : ℝ := if k.1 ≤ M then 1 else -1

/-- The vector with the values `p` at `e`, `q` at `e + 1` and `r` at `M + 1`. -/
noncomputable def pt (M e : ℕ) (p q r : ℝ) (k : Fin (M + 2)) : ℝ :=
  if k.1 = M + 1 then r else if k.1 = e then p else if k.1 = e + 1 then q else 0

theorem form_pt {M e : ℕ} (he : e < M) (p q r : ℝ) (w : Fin (M + 2) → ℝ) :
    form w (pt M e p q r) =
      p * w ⟨e, by omega⟩ + q * w ⟨e + 1, by omega⟩ + r * w (Fin.last (M + 1)) := by
  have h1 : pt M e p q r ⟨e, by omega⟩ = p := by
    show (if e = M + 1 then r else if e = e then p else if e = e + 1 then q else 0) = p
    rw [if_neg (by omega), if_pos rfl]
  have h2 : pt M e p q r ⟨e + 1, by omega⟩ = q := by
    show (if e + 1 = M + 1 then r else if e + 1 = e then p else if e + 1 = e + 1 then q else 0) = q
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have h3 : pt M e p q r (Fin.last (M + 1)) = r := if_pos rfl
  rw [form_apply, Fin.sum_univ_castSucc, h3]
  refine congrArg (· + r * w (Fin.last (M + 1))) ?_
  refine (Fintype.sum_eq_add (⟨e, by omega⟩ : Fin (M + 1)) ⟨e + 1, by omega⟩ ?_ ?_).trans ?_
  · intro h
    have h' : e = e + 1 := congrArg Fin.val h
    omega
  · rintro k ⟨hk1, hk2⟩
    have h4 : k.1 ≠ e := fun h => hk1 (Fin.ext h)
    have h5 : k.1 ≠ e + 1 := fun h => hk2 (Fin.ext h)
    have h6 : k.1 ≠ M + 1 := by
      have := k.2
      omega
    have h7 : pt M e p q r k.castSucc = 0 := by
      show (if k.1 = M + 1 then r else if k.1 = e then p else if k.1 = e + 1 then q else 0) = 0
      rw [if_neg h6, if_neg h4, if_neg h5]
    rw [h7, zero_mul]
  · exact congrArg₂ (fun a b => a * w ⟨e, by omega⟩ + b * w ⟨e + 1, by omega⟩) h1 h2

theorem wx_pt {M e : ℕ} (he : e < M) (p q r : ℝ) :
    form (wx M) (pt M e p q r) = p * e + q * (e + 1) - r := by
  have h1 : wx M ⟨e, by omega⟩ = e := if_pos he.le
  have h2 : wx M ⟨e + 1, by omega⟩ = e + 1 := by
    have h : wx M ⟨e + 1, by omega⟩ = ((e + 1 : ℕ) : ℝ) := if_pos he
    rw [h, Nat.cast_add, Nat.cast_one]
  have h3 : wx M (Fin.last (M + 1)) = -1 := if_neg (by
    show ¬ M + 1 ≤ M
    omega)
  rw [form_pt he, h1, h2, h3]
  ring

theorem wy_pt {M e : ℕ} (he : e < M) (p q r : ℝ) :
    form (wy M) (pt M e p q r) = p + q - r := by
  have h1 : wy M ⟨e, by omega⟩ = 1 := if_pos he.le
  have h2 : wy M ⟨e + 1, by omega⟩ = 1 := if_pos he
  have h3 : wy M (Fin.last (M + 1)) = -1 := if_neg (by
    show ¬ M + 1 ≤ M
    omega)
  rw [form_pt he, h1, h2, h3]
  ring

/-- The normal form of a point of the cone. -/
theorem exists_pt {M : ℕ} (hM : 2 ≤ M) {y : Fin (M + 2) → ℝ} (hy : y ∈ circleCone M) :
    ∃ (e : ℕ) (p q r : ℝ), e < M ∧ 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧
      (r = 0 ∨ (p = 0 ∧ e + 1 = M) ∨ (q = 0 ∧ e = 0)) ∧ y = pt M e p q r := by
  obtain ⟨h0, e, he⟩ := hy
  have hz : ∀ k : Fin (M + 2), ¬(k.1 = e.1 ∨ k.1 = e.1 + 1 ∨ e.1 = M + 1 ∧ k.1 = 0) →
      y k = 0 := by
    intro k hk
    by_contra h
    exact hk (he k h)
  have key : ∀ (d : ℕ) (hd : d < M),
      (∀ k : Fin (M + 2), k.1 ≤ M → k.1 ≠ d → k.1 ≠ d + 1 → y k = 0) →
      y = pt M d (y ⟨d, by omega⟩) (y ⟨d + 1, by omega⟩) (y (Fin.last (M + 1))) := by
    intro d hd h
    funext k
    unfold pt
    split_ifs with h1 h2 h3
    · exact congrArg y (Fin.ext h1)
    · exact congrArg y (Fin.ext h2)
    · exact congrArg y (Fin.ext h3)
    · have := k.2
      exact h k (by omega) h2 h3
  have h2 := e.2
  rcases lt_trichotomy e.1 M with h1 | h1 | h1
  · refine ⟨e.1, _, _, _, h1, h0 _, h0 _, h0 _, Or.inl (hz _ ?_),
      key e.1 h1 fun k h3 h4 h5 => hz k ?_⟩
    · show ¬(M + 1 = e.1 ∨ M + 1 = e.1 + 1 ∨ e.1 = M + 1 ∧ M + 1 = 0)
      omega
    · omega
  · refine ⟨M - 1, _, _, _, by omega, h0 _, h0 _, h0 _, Or.inr (Or.inl ⟨hz _ ?_, by omega⟩),
      key (M - 1) (by omega) fun k h3 h4 h5 => hz k ?_⟩
    · show ¬(M - 1 = e.1 ∨ M - 1 = e.1 + 1 ∨ e.1 = M + 1 ∧ M - 1 = 0)
      omega
    · omega
  · refine ⟨0, _, _, _, by omega, h0 _, h0 _, h0 _, Or.inr (Or.inr ⟨hz _ ?_, rfl⟩),
      key 0 (by omega) fun k h3 h4 h5 => hz k ?_⟩
    · show ¬(0 + 1 = e.1 ∨ 0 + 1 = e.1 + 1 ∨ e.1 = M + 1 ∧ 0 + 1 = 0)
      omega
    · omega

theorem pt_mem {M e : ℕ} (he : e < M) {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : r = 0 ∨ (p = 0 ∧ e + 1 = M) ∨ (q = 0 ∧ e = 0)) : pt M e p q r ∈ circleCone M := by
  refine ⟨fun k => ?_, ?_⟩
  · unfold pt
    split_ifs
    · exact hr
    · exact hp
    · exact hq
    · exact le_rfl
  · have hk : ∀ k, pt M e p q r k ≠ 0 → (k.1 = M + 1 ∧ r ≠ 0) ∨ (k.1 = e ∧ p ≠ 0) ∨
        (k.1 = e + 1 ∧ q ≠ 0) := by
      intro k h1
      unfold pt at h1
      by_cases h2 : k.1 = M + 1
      · rw [if_pos h2] at h1
        exact Or.inl ⟨h2, h1⟩
      rw [if_neg h2] at h1
      by_cases h3 : k.1 = e
      · rw [if_pos h3] at h1
        exact Or.inr (Or.inl ⟨h3, h1⟩)
      rw [if_neg h3] at h1
      by_cases h4 : k.1 = e + 1
      · rw [if_pos h4] at h1
        exact Or.inr (Or.inr ⟨h4, h1⟩)
      · rw [if_neg h4] at h1
        exact (h1 rfl).elim
    rcases h with rfl | ⟨rfl, h⟩ | ⟨rfl, rfl⟩
    · refine ⟨⟨e, by omega⟩, fun k h1 => ?_⟩
      rcases hk k h1 with ⟨-, h2⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
      · exact (h2 rfl).elim
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
    · refine ⟨⟨M, by omega⟩, fun k h1 => ?_⟩
      rcases hk k h1 with ⟨h2, -⟩ | ⟨-, h2⟩ | ⟨h2, -⟩
      · exact Or.inr (Or.inl h2)
      · exact (h2 rfl).elim
      · exact Or.inl (h2.trans h)
    · refine ⟨⟨M + 1, by omega⟩, fun k h1 => ?_⟩
      rcases hk k h1 with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨-, h2⟩
      · exact Or.inl h2
      · exact Or.inr (Or.inr ⟨rfl, h2⟩)
      · exact (h2 rfl).elim

/-- The last weight is a function of the point in the plane, first half. -/
theorem last_le {M : ℕ} (hM : 2 ≤ M) {e e' : ℕ} {p q r p' q' r' : ℝ} (he' : e' < M) (hp' : 0 ≤ p')
    (hq' : 0 ≤ q') (hr' : 0 ≤ r') (h : r = 0 ∨ (p = 0 ∧ e + 1 = M) ∨ (q = 0 ∧ e = 0))
    (hX : p * e + q * (e + 1) - r = p' * e' + q' * (e' + 1) - r')
    (hY : p + q - r = p' + q' - r') : r ≤ r' := by
  have h0 : (0 : ℝ) ≤ e' := Nat.cast_nonneg e'
  have h2 : (e' : ℝ) + 1 ≤ M := by exact_mod_cast he'
  have h3 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  rcases h with rfl | ⟨rfl, h⟩ | ⟨rfl, rfl⟩
  · exact hr'
  · have h1 : (M : ℝ) = e + 1 := by exact_mod_cast h.symm
    have h4 : ((M : ℝ) - 1) * (r' - r) = p' * (M - e') + q' * (M - (e' + 1)) := by
      linear_combination (-1) * hX + (M : ℝ) * hY - q * h1
    have h5 : 0 ≤ ((M : ℝ) - 1) * (r' - r) := by
      rw [h4]
      exact add_nonneg (mul_nonneg hp' (by linarith)) (mul_nonneg hq' (by linarith))
    have h6 : (0 : ℝ) < M - 1 := by linarith
    exact sub_nonneg.1 ((mul_nonneg_iff_of_pos_left h6).1 h5)
  · rw [Nat.cast_zero] at hX
    have h4 := mul_nonneg hp' h0
    have h5 : 0 ≤ q' * ((e' : ℝ) + 1) := mul_nonneg hq' (by linarith)
    linarith

/-- The other weights are functions of the point `(p e + q (e + 1), p + q)`. -/
theorem tent (e k : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (if k = e then p else if k = e + 1 then q else 0) =
      max 0 (p + q - |p * e + q * (e + 1) - k * (p + q)|) := by
  by_cases h1 : k = e
  · have h : p * (e : ℝ) + q * (e + 1) - e * (p + q) = q := by ring
    rw [if_pos h1, h1, h, abs_of_nonneg hq, add_sub_cancel_right, max_eq_right hp]
  · rw [if_neg h1]
    by_cases h2 : k = e + 1
    · have h : p * (e : ℝ) + q * (e + 1) - ((e + 1 : ℕ) : ℝ) * (p + q) = -p := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rw [if_pos h2, h2, h, abs_neg, abs_of_nonneg hp, add_sub_cancel_left, max_eq_right hq]
    · rw [if_neg h2]
      refine (max_eq_left ?_).symm
      rcases Nat.lt_or_ge k e with h3 | h3
      · have h4 : (k : ℝ) + 1 ≤ e := by exact_mod_cast h3
        have h5 := le_abs_self (p * (e : ℝ) + q * (e + 1) - k * (p + q))
        have h6 := mul_nonneg hp (sub_nonneg.2 h4)
        have h7 := mul_nonneg hq (sub_nonneg.2 h4)
        have h8 : p * (e : ℝ) + q * (e + 1) - k * (p + q) =
            p * (e - (k + 1)) + q * (e - (k + 1)) + p + 2 * q := by ring
        linarith
      · have h3' : e + 2 ≤ k := by omega
        have h4 : (e : ℝ) + 2 ≤ k := by exact_mod_cast h3'
        have h5 := neg_abs_le (p * (e : ℝ) + q * (e + 1) - k * (p + q))
        have h6 := mul_nonneg hp (sub_nonneg.2 h4)
        have h7 := mul_nonneg hq (sub_nonneg.2 h4)
        have h8 : p * (e : ℝ) + q * (e + 1) - k * (p + q) =
            -(p * (k - (e + 2)) + q * (k - (e + 2)) + 2 * p + q) := by ring
        linarith

theorem circle_inj {M : ℕ} (hM : 2 ≤ M) {y y' : Fin (M + 2) → ℝ} (hy : y ∈ circleCone M)
    (hy' : y' ∈ circleCone M) (hX : form (wx M) y = form (wx M) y')
    (hY : form (wy M) y = form (wy M) y') : y = y' := by
  obtain ⟨e, p, q, r, he, hp, hq, hr, h, rfl⟩ := exists_pt hM hy
  obtain ⟨e', p', q', r', he', hp', hq', hr', h', rfl⟩ := exists_pt hM hy'
  rw [wx_pt he, wx_pt he'] at hX
  rw [wy_pt he, wy_pt he'] at hY
  have hrr : r = r' := le_antisymm (last_le hM he' hp' hq' hr' h hX hY)
    (last_le hM he hp hq hr h' hX.symm hY.symm)
  have hX' : p * (e : ℝ) + q * (e + 1) = p' * e' + q' * (e' + 1) := by linarith
  have hY' : p + q = p' + q' := by linarith
  funext k
  unfold pt
  rw [tent e k.1 hp hq, tent e' k.1 hp' hq', hX', hY', hrr]

theorem circle_surj {M : ℕ} (hM : 2 ≤ M) (a b : ℝ) :
    ∃ y ∈ circleCone M, form (wx M) y = a ∧ form (wy M) y = b := by
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  by_cases h1 : a ≤ 0 ∧ a ≤ b
  · have he : 0 < M := by omega
    refine ⟨pt M 0 (b - a) 0 (-a), pt_mem he (by linarith [h1.2]) le_rfl (by linarith [h1.1])
      (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_, ?_⟩
    · rw [wx_pt he, Nat.cast_zero]
      ring
    · rw [wy_pt he]
      ring
  by_cases h2 : M * b ≤ a ∧ b ≤ a
  · have he : M - 1 < M := by omega
    have hc : ((M - 1 : ℕ) : ℝ) = M - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h3 : (0 : ℝ) < M - 1 := by linarith
    refine ⟨pt M (M - 1) 0 ((a - b) / (M - 1)) ((a - M * b) / (M - 1)), pt_mem he le_rfl
      (div_nonneg (by linarith [h2.2]) h3.le) (div_nonneg (by linarith [h2.1]) h3.le)
      (Or.inr (Or.inl ⟨rfl, by omega⟩)), ?_, ?_⟩
    · have h4 : 0 * ((M : ℝ) - 1) + (a - b) / (M - 1) * (M - 1 + 1) - (a - M * b) / (M - 1) =
          a * ((M - 1) / (M - 1)) := by ring
      rw [wx_pt he, hc, h4, div_self h3.ne', mul_one]
    · have h4 : 0 + (a - b) / ((M : ℝ) - 1) - (a - M * b) / (M - 1) =
          b * ((M - 1) / (M - 1)) := by ring
      rw [wy_pt he, h4, div_self h3.ne', mul_one]
  · have ha : 0 < a := by
      by_contra h
      have h3 : b < a := by
        by_contra h4
        exact h1 ⟨not_lt.1 h, not_lt.1 h4⟩
      have h4 : a ≤ 0 := not_lt.1 h
      have h5 := mul_nonneg (sub_nonneg.2 hM') (neg_nonneg.2 (h3.le.trans h4))
      exact h2 ⟨by linarith, h3.le⟩
    have hab : a < M * b := by
      by_contra h
      have h3 : a < b := by
        by_contra h4
        exact h2 ⟨not_lt.1 h, not_lt.1 h4⟩
      have h5 := mul_nonneg (sub_nonneg.2 hM') (ha.trans h3).le
      linarith
    have hb : 0 < b := by
      by_contra h
      have h5 := mul_nonneg (sub_nonneg.2 hM') (neg_nonneg.2 (not_lt.1 h))
      linarith
    have h3 : 0 ≤ a / b := div_nonneg ha.le hb.le
    have h4 := (le_div_iff₀ hb).1 (Nat.floor_le h3)
    have h5 := (div_lt_iff₀ hb).1 (Nat.lt_floor_add_one (a / b))
    have he : ⌊a / b⌋₊ < M := (Nat.floor_lt h3).2 ((div_lt_iff₀ hb).2 hab)
    refine ⟨pt M ⌊a / b⌋₊ ((⌊a / b⌋₊ + 1) * b - a) (a - ⌊a / b⌋₊ * b) 0, pt_mem he (by linarith)
      (by linarith) le_rfl (Or.inl rfl), ?_, ?_⟩
    · rw [wx_pt he]
      ring
    · rw [wy_pt he]
      ring

end Thicken

end SmoothCAT
