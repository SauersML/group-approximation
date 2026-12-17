import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Small derivatives of high order at time zero stay small

Let `u 0, u 1, u 2, ...` be functions on `[0, ∞)`, each the derivative of the one before, with
`|u k| ≤ C * a ^ k * k!` at all times.  If sufficiently many of them are sufficiently small at time `0`,
then `u 0` is small on a given interval `[0, T]` (`small_of_small_at_zero`).  How many and how small
depends on `C`, `a`, `T` only, and nothing is asked of the later functions.  For by Taylor's formula
smallness passes from a time `s` to all times up to `s + 1 / (4 (a + 1))`.

This is the only analysis that is needed for the passage from boxes to the line.
-/

set_option autoImplicit false

open Filter Set Topology

namespace GroupApproximation.Growth.Line

/-- The Taylor polynomial of degree less than `n` with the derivatives `c j` at `0`. -/
noncomputable def taylorSum (c : ℕ → ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, c j * (r ^ j / (j.factorial : ℝ))

theorem taylorSum_succ (c : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    taylorSum c (n + 1) r = taylorSum c n r + c n * (r ^ n / (n.factorial : ℝ)) :=
  Finset.sum_range_succ _ _

theorem taylorSum_zero (c : ℕ → ℝ) (n : ℕ) : taylorSum c (n + 1) 0 = c 0 := by
  simp [taylorSum, Finset.sum_range_succ']

theorem hasDerivAt_pow_div_factorial (n : ℕ) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ (n + 1) / ((n + 1).factorial : ℝ)) (r ^ n / (n.factorial : ℝ)) r := by
  have h := (hasDerivAt_pow (n + 1) r).div_const ((n + 1).factorial : ℝ)
  have e : ((n + 1 : ℕ) : ℝ) * r ^ (n + 1 - 1) / ((n + 1).factorial : ℝ) =
      r ^ n / (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.add_sub_cancel, Nat.cast_mul]
    exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  rw [← e]
  exact h

theorem hasDerivAt_taylorSum (c : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    HasDerivAt (taylorSum c (n + 1)) (taylorSum (fun j ↦ c (j + 1)) n r) r := by
  induction n with
  | zero =>
    have e : taylorSum c (0 + 1) = fun _ ↦ c 0 := by
      funext x
      simp [taylorSum]
    have e' : taylorSum (fun j ↦ c (j + 1)) 0 r = 0 := by simp [taylorSum]
    rw [e, e']
    exact hasDerivAt_const r (c 0)
  | succ n ih =>
    have e : taylorSum c (n + 1 + 1) =
        fun x ↦ taylorSum c (n + 1) x + c (n + 1) * (x ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
      funext x
      exact taylorSum_succ c (n + 1) x
    rw [e, taylorSum_succ]
    exact ih.add ((hasDerivAt_pow_div_factorial n r).const_mul (c (n + 1)))

/-- Taylor's formula with a bound for the error, for a sequence of functions on `[0, ∞)` each of which
is the derivative of the one before. -/
theorem taylor_error (n : ℕ) : ∀ (f : ℕ → ℝ → ℝ) (s B : ℝ), 0 ≤ s →
    (∀ k < n, ∀ r, 0 ≤ r → HasDerivWithinAt (f k) (f (k + 1) r) (Ici 0) r) →
    ∀ t, s ≤ t → (∀ r, s ≤ r → r ≤ t → |f n r| ≤ B) →
      |f 0 t - taylorSum (fun j ↦ f j s) n (t - s)| ≤ B * ((t - s) ^ n / (n.factorial : ℝ)) := by
  induction n with
  | zero =>
    intro f s B _ _ t hst hB
    have h := hB t hst le_rfl
    simpa [taylorSum] using h
  | succ n ih =>
    intro f s B hs hd t hst hB
    have hder : ∀ r, 0 ≤ r → HasDerivWithinAt
        (fun x ↦ f 0 x - taylorSum (fun j ↦ f j s) (n + 1) (x - s))
        (f 1 r - taylorSum (fun j ↦ f (j + 1) s) n (r - s)) (Ici 0) r := fun r hr ↦
      (hd 0 n.succ_pos r hr).sub
        ((hasDerivAt_taylorSum (fun j ↦ f j s) n (r - s)).comp_sub_const r s).hasDerivWithinAt
    have key : ∀ ⦃x⦄, x ∈ Icc s t →
        ‖f 0 x - taylorSum (fun j ↦ f j s) (n + 1) (x - s)‖ ≤
          B * ((x - s) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f := fun x ↦ f 0 x - taylorSum (fun j ↦ f j s) (n + 1) (x - s))
        (f' := fun x ↦ f 1 x - taylorSum (fun j ↦ f (j + 1) s) n (x - s))
        (B := fun x ↦ B * ((x - s) ^ (n + 1) / ((n + 1).factorial : ℝ)))
        (B' := fun x ↦ B * ((x - s) ^ n / (n.factorial : ℝ))) ?_ ?_ ?_ ?_ ?_
      · exact fun x hx ↦ (hder x (hs.trans hx.1)).continuousWithinAt.mono
          fun y hy ↦ hs.trans hy.1
      · exact fun x hx ↦ (hder x (hs.trans hx.1)).mono
          fun y hy ↦ (hs.trans hx.1).trans hy
      · simp [taylorSum_zero]
      · exact fun x ↦
          ((hasDerivAt_pow_div_factorial n (x - s)).comp_sub_const x s).const_mul B
      · intro x hx
        exact ih (fun k ↦ f (k + 1)) s B hs (fun k hk r hr ↦ hd (k + 1) (Nat.succ_lt_succ hk) r hr) x hx.1
          fun r h1 h2 ↦ hB r h1 (h2.trans hx.2.le)
    exact key (right_mem_Icc.mpr hst)

/-- The error term of Taylor's formula for a short step. -/
theorem error_le {C a r : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hr : 0 ≤ r) (har : a * r ≤ 1 / 4)
    (k n : ℕ) :
    C * (a ^ (k + n) * ((k + n).factorial : ℝ)) * (r ^ n / (n.factorial : ℝ)) ≤
      C * (a ^ k * ((k.factorial : ℝ) * 2 ^ k)) * (1 / 2) ^ n := by
  have hn : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have h1 : ((k + n).factorial : ℝ) ≤ 2 ^ (k + n) * ((k.factorial : ℝ) * (n.factorial : ℝ)) := by
    have h2 : (k + n).factorial ≤ 2 ^ (k + n) * (k.factorial * n.factorial) := by
      rw [← Nat.add_choose_mul_factorial_mul_factorial k n, Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)
    exact_mod_cast h2
  have h3 : C * (a ^ (k + n) * ((k + n).factorial : ℝ)) * (r ^ n / (n.factorial : ℝ)) ≤
      C * (a ^ (k + n) * (2 ^ (k + n) * ((k.factorial : ℝ) * (n.factorial : ℝ)))) *
        (r ^ n / (n.factorial : ℝ)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (pow_nonneg ha _)) hC)
      (div_nonneg (pow_nonneg hr _) hn.le)
  have h4 : C * (a ^ (k + n) * (2 ^ (k + n) * ((k.factorial : ℝ) * (n.factorial : ℝ)))) *
        (r ^ n / (n.factorial : ℝ)) =
      C * (a ^ k * ((k.factorial : ℝ) * 2 ^ k)) * (2 * (a * r)) ^ n := by
    have hne := hn.ne'
    rw [pow_add, pow_add, mul_pow, mul_pow]
    first
      | (field_simp; done)
      | (field_simp; ring)
  have h5 : (2 * (a * r)) ^ n ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_left₀ (mul_nonneg zero_le_two (mul_nonneg ha hr)) (by linarith) n
  refine h3.trans (h4.le.trans (mul_le_mul_of_nonneg_left h5 ?_))
  exact mul_nonneg hC (mul_nonneg (pow_nonneg ha _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)))

/-- **Continuation in time.**  See the head of this file. -/
theorem small_of_small_at_zero {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ u : ℕ → ℝ → ℝ,
      (∀ k < n, ∀ t, 0 ≤ t → HasDerivWithinAt (u k) (u (k + 1) t) (Ici 0) t) →
      (∀ k ≤ n, ∀ t, 0 ≤ t → |u k t| ≤ C * (a ^ k * (k.factorial : ℝ))) →
      (∀ k < n, |u k 0| ≤ η) → ∀ t, 0 ≤ t → t ≤ T → |u 0 t| ≤ ε := by
  have ha1 : 0 < a + 1 := by linarith
  obtain ⟨δ, hδ0, hδ1, haδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ a * δ ≤ 1 / 4 := by
    refine ⟨1 / (4 * (a + 1)), by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
  have main : ∀ (j K : ℕ) (ε : ℝ), 0 < ε → ∃ n : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ u : ℕ → ℝ → ℝ,
      (∀ k < n, ∀ t, 0 ≤ t → HasDerivWithinAt (u k) (u (k + 1) t) (Ici 0) t) →
      (∀ k ≤ n, ∀ t, 0 ≤ t → |u k t| ≤ C * (a ^ k * (k.factorial : ℝ))) →
      (∀ k < n, |u k 0| ≤ η) → ∀ k ≤ K, ∀ t, 0 ≤ t → t ≤ j * δ → |u k t| ≤ ε := by
    intro j
    induction j with
    | zero =>
      intro K ε hε
      refine ⟨K + 1, ε, hε, fun u _ _ h0 k hk t h1 h2 ↦ ?_⟩
      have h3 : t = 0 := le_antisymm (by simpa using h2) h1
      rw [h3]
      exact h0 k (Nat.lt_succ_of_le hk)
    | succ j ih =>
      intro K ε hε
      -- the number `r` of terms in Taylor's formula
      set D : ℝ := ∑ k ∈ Finset.range (K + 1), C * (a ^ k * ((k.factorial : ℝ) * 2 ^ k)) with hD
      obtain ⟨r, hr⟩ : ∃ r : ℕ, D * (1 / 2) ^ r < ε / 2 := by
        have h1 : Tendsto (fun r : ℕ ↦ D * (1 / 2 : ℝ) ^ r) atTop (𝓝 (D * 0)) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
        rw [mul_zero] at h1
        exact (h1.eventually_lt tendsto_const_nhds (half_pos hε)).exists
      have hr1 : (0 : ℝ) < 2 * (r + 1) := by positivity
      obtain ⟨n, η, hη, hn⟩ := ih (K + r) (ε / (2 * (r + 1))) (by positivity)
      refine ⟨max n (K + r), η, hη, fun u hd hb h0 k hk t h1 h2 ↦ ?_⟩
      have h3 := hn u (fun k hk ↦ hd k (lt_of_lt_of_le hk (le_max_left _ _)))
        (fun k hk ↦ hb k (hk.trans (le_max_left _ _)))
        (fun k hk ↦ h0 k (lt_of_lt_of_le hk (le_max_left _ _)))
      rcases le_total t (j * δ) with h4 | h4
      · refine (h3 k (hk.trans (Nat.le_add_right _ _)) t h1 h4).trans (div_le_self hε.le ?_)
        have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith
      · have hs : 0 ≤ (j : ℝ) * δ := by positivity
        have h5 : t - j * δ ≤ δ := by
          push_cast at h2
          linarith
        have h6 : 0 ≤ t - j * δ := sub_nonneg.mpr h4
        have h7 : |u k t - taylorSum (fun i ↦ u (k + i) (j * δ)) r (t - j * δ)| ≤
            C * (a ^ (k + r) * ((k + r).factorial : ℝ)) *
              ((t - j * δ) ^ r / (r.factorial : ℝ)) :=
          taylor_error r (fun i ↦ u (k + i)) (j * δ) _ hs
            (fun i hi x hx ↦ hd (k + i)
              (lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hk hi) (le_max_right _ _)) x hx) t h4
            fun x hx _ ↦ hb (k + r) ((Nat.add_le_add_right hk r).trans (le_max_right _ _)) x
              (hs.trans hx)
        have h8 : |taylorSum (fun i ↦ u (k + i) (j * δ)) r (t - j * δ)| ≤ ε / 2 := by
          have h9 : ∀ i ∈ Finset.range r,
              |u (k + i) (j * δ) * ((t - j * δ) ^ i / (i.factorial : ℝ))| ≤
                ε / (2 * (r + 1)) := by
            intro i hi
            have h10 := h3 (k + i) (Nat.add_le_add hk (Finset.mem_range.mp hi).le) (j * δ) hs
              le_rfl
            have h11 : 0 ≤ (t - j * δ) ^ i / (i.factorial : ℝ) := by positivity
            have h12 : (t - j * δ) ^ i / (i.factorial : ℝ) ≤ 1 := by
              refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
              exact (pow_le_one₀ h6 (h5.trans hδ1)).trans
                (Nat.one_le_cast.mpr i.factorial_pos)
            rw [abs_mul, abs_of_nonneg h11]
            exact (mul_le_of_le_one_right (abs_nonneg _) h12).trans h10
          have h13 : |taylorSum (fun i ↦ u (k + i) (j * δ)) r (t - j * δ)| ≤
              r • (ε / (2 * (r + 1))) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have h14 := Finset.sum_le_card_nsmul _ _ _ h9
            rwa [Finset.card_range] at h14
          refine h13.trans ?_
          rw [nsmul_eq_mul, mul_div_assoc', div_le_div_iff₀ hr1 two_pos]
          have h15 : 0 ≤ ε * 2 := by linarith
          linarith
        have h16 := h7.trans
          (error_le hC ha h6 ((mul_le_mul_of_nonneg_left h5 ha).trans haδ) k r)
        have h17 : C * (a ^ k * ((k.factorial : ℝ) * 2 ^ k)) * (1 / 2) ^ r ≤ D * (1 / 2) ^ r := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Finset.single_le_sum
            (f := fun k : ℕ ↦ C * (a ^ k * ((k.factorial : ℝ) * 2 ^ k)))
            (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
        have h18 := abs_sub_abs_le_abs_sub (u k t)
          (taylorSum (fun i ↦ u (k + i) (j * δ)) r (t - j * δ))
        linarith
  obtain ⟨j, hj⟩ := exists_nat_ge (T / δ)
  obtain ⟨n, η, hη, h⟩ := main j 0 ε hε
  exact ⟨n, η, hη, fun u hd hb h0 t h1 h2 ↦
    h u hd hb h0 0 le_rfl t h1 (h2.trans ((div_le_iff₀ hδ0).mp hj))⟩

theorem abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| :=
  norm_sub_le a b

theorem abs_add_le_add (a b : ℝ) : |a + b| ≤ |a| + |b| :=
  norm_add_le a b

/-! ### Differences of functions with a bounded second derivative -/

/-- A function with a derivative on `[0, ∞)` that is bounded by `K` changes by at most `K` per time. -/
theorem abs_sub_le_of_deriv {f f' : ℝ → ℝ} {K : ℝ}
    (hf : ∀ r, 0 ≤ r → HasDerivWithinAt f (f' r) (Ici 0) r) (hK : ∀ r, 0 ≤ r → |f' r| ≤ K)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : |f t - f s| ≤ K * |t - s| :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (s := Ici 0)
    (fun x hx ↦ hf x hx) (fun x hx ↦ hK x hx) (convex_Ici 0) hs ht

/-- Taylor's formula of order two, forwards and backwards in time. -/
theorem abs_sub_sub_le {f f' f'' : ℝ → ℝ} {K : ℝ}
    (hf : ∀ r, 0 ≤ r → HasDerivWithinAt f (f' r) (Ici 0) r)
    (hf' : ∀ r, 0 ≤ r → HasDerivWithinAt f' (f'' r) (Ici 0) r) (hK : ∀ r, 0 ≤ r → |f'' r| ≤ K)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : |f t - f s - (t - s) * f' s| ≤ K * |t - s| ^ 2 := by
  have hsub : uIcc s t ⊆ Ici (0 : ℝ) := fun x hx ↦ le_trans (le_inf hs ht) hx.1
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK s hs)
  have h1 : ∀ x ∈ uIcc s t,
      HasDerivWithinAt (fun x ↦ f x - x * f' s) (f' x - 1 * f' s) (uIcc s t) x := fun x hx ↦
    ((hf x (hsub hx)).mono hsub).sub ((hasDerivWithinAt_id _ _).mul_const (f' s))
  have h2 : ∀ x ∈ uIcc s t, ‖f' x - 1 * f' s‖ ≤ K * |t - s| := by
    intro x hx
    rw [one_mul, Real.norm_eq_abs]
    refine (abs_sub_le_of_deriv hf' hK hs (hsub hx)).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    exact abs_sub_left_of_mem_uIcc hx
  have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le h1 h2 (convex_uIcc s t)
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h3
  have h4 : f t - f s - (t - s) * f' s = f t - t * f' s - (f s - s * f' s) := by ring
  rw [h4, pow_two, ← mul_assoc]
  exact h3

/-- A quadratic bound for the error gives the derivative. -/
theorem hasDerivWithinAt_of_quadratic {f : ℝ → ℝ} {d K s : ℝ}
    (h : ∀ t, 0 ≤ t → |f t - f s - (t - s) * d| ≤ K * |t - s| ^ 2) :
    HasDerivWithinAt f d (Ici 0) s := by
  rw [hasDerivWithinAt_iff_isLittleO]
  have h1 : (fun t : ℝ ↦ f t - f s - (t - s) • d) =O[𝓝[Ici 0] s] fun t : ℝ ↦ ‖t - s‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul,
      abs_of_nonneg (pow_nonneg (abs_nonneg _) 2)]
    exact h t ht
  exact h1.trans_isLittleO
    ((Asymptotics.isLittleO_pow_sub_sub s one_lt_two).mono nhdsWithin_le_nhds)

end GroupApproximation.Growth.Line
