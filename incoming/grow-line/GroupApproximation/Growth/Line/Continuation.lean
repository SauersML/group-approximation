import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Small derivatives of all orders at time zero stay small

Let `u i 0, u i 1, u i 2, ...` be functions on `[0, ∞)`, each the derivative of the one before, with
`|u i k| ≤ C * a ^ k * k!` for all `i`, `k` and all times.  If at time `0` each `u i k` tends to `0` along
a filter in `i`, then the same holds at every time (`tendsto_zero_of_bounded`).  For by Taylor's
formula this passes from a time `s` to all times up to `s + 1 / (4 (a + 1))`.

This is the only analysis that is needed for the passage from rings to the line.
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
    (∀ k r, 0 ≤ r → HasDerivWithinAt (f k) (f (k + 1) r) (Ici 0) r) →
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
      (hd 0 r hr).sub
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
        exact ih (fun k ↦ f (k + 1)) s B hs (fun k r hr ↦ hd (k + 1) r hr) x hx.1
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

section Main

variable {ι : Type*} {l : Filter ι} {u : ι → ℕ → ℝ → ℝ} {C a : ℝ}

/-- One short step. -/
theorem tendsto_zero_step (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hd : ∀ᶠ i in l, ∀ k t, 0 ≤ t → HasDerivWithinAt (u i k) (u i (k + 1) t) (Ici 0) t)
    (hb : ∀ᶠ i in l, ∀ k t, 0 ≤ t → |u i k t| ≤ C * (a ^ k * (k.factorial : ℝ)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hat : a * (t - s) ≤ 1 / 4)
    (h : ∀ k, Tendsto (fun i ↦ u i k s) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun i ↦ u i k t) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ : ∃ n : ℕ, C * (a ^ k * ((k.factorial : ℝ) * 2 ^ k)) * (1 / 2) ^ n < ε / 2 := by
    have h1 : Tendsto (fun n : ℕ ↦ C * (a ^ k * ((k.factorial : ℝ) * 2 ^ k)) * (1 / 2 : ℝ) ^ n)
        atTop (𝓝 (C * (a ^ k * ((k.factorial : ℝ) * 2 ^ k)) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at h1
    exact (h1.eventually_lt tendsto_const_nhds (half_pos hε)).exists
  have h2 : Tendsto (fun i ↦ taylorSum (fun j ↦ u i (k + j) s) n (t - s)) l (𝓝 0) := by
    have h3 : Tendsto
        (fun i ↦ ∑ j ∈ Finset.range n, u i (k + j) s * ((t - s) ^ j / (j.factorial : ℝ))) l
        (𝓝 (∑ j ∈ Finset.range n, 0 * ((t - s) ^ j / (j.factorial : ℝ)))) :=
      tendsto_finsetSum _ fun j _ ↦ (h (k + j)).mul_const _
    have h4 : ∑ j ∈ Finset.range n, 0 * ((t - s) ^ j / (j.factorial : ℝ)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ zero_mul _
    rw [h4] at h3
    exact h3
  filter_upwards [hd, hb, (Metric.tendsto_nhds.mp h2) (ε / 2) (half_pos hε)] with i hdi hbi hti
  rw [Real.dist_eq, sub_zero] at hti ⊢
  have h5 : |u i k t - taylorSum (fun j ↦ u i (k + j) s) n (t - s)| ≤
      C * (a ^ (k + n) * ((k + n).factorial : ℝ)) * ((t - s) ^ n / (n.factorial : ℝ)) :=
    taylor_error n (fun j ↦ u i (k + j)) s _ hs (fun j r hr ↦ hdi (k + j) r hr) t hst
      fun r h1 _ ↦ hbi (k + n) r (hs.trans h1)
  have h6 := error_le hC ha (sub_nonneg.mpr hst) hat k n
  have h7 := abs_sub_abs_le_abs_sub (u i k t) (taylorSum (fun j ↦ u i (k + j) s) n (t - s))
  have h8 := h5.trans h6
  linarith

/-- If all derivatives tend to zero at time `0`, they tend to zero at every time, provided that they
are bounded by `C * a ^ k * k!` at all times. -/
theorem tendsto_zero_of_bounded (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hd : ∀ᶠ i in l, ∀ k t, 0 ≤ t → HasDerivWithinAt (u i k) (u i (k + 1) t) (Ici 0) t)
    (hb : ∀ᶠ i in l, ∀ k t, 0 ≤ t → |u i k t| ≤ C * (a ^ k * (k.factorial : ℝ)))
    (h0 : ∀ k, Tendsto (fun i ↦ u i k 0) l (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    Tendsto (fun i ↦ u i k t) l (𝓝 0) := by
  have ha1 : 0 < a + 1 := by linarith
  set δ : ℝ := 1 / (4 * (a + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have haδ : a * δ ≤ 1 / 4 := by
    have h1 : (a + 1) * δ = 1 / 4 := by
      have h0 := ha1.ne'
      rw [hδ]
      first
        | (field_simp; done)
        | (field_simp; ring)
    linarith [h1, hδ0]
  have main : ∀ n : ℕ, ∀ t, 0 ≤ t → t ≤ n * δ → ∀ k, Tendsto (fun i ↦ u i k t) l (𝓝 0) := by
    intro n
    induction n with
    | zero =>
      intro t h1 h2 k
      have h3 : t = 0 := le_antisymm (by simpa using h2) h1
      rw [h3]
      exact h0 k
    | succ n ih =>
      intro t h1 h2 k
      rcases le_total t (n * δ) with h3 | h3
      · exact ih t h1 h3 k
      · have h4 : 0 ≤ (n : ℝ) * δ := by positivity
        have h5 : t - n * δ ≤ δ := by
          push_cast at h2
          linarith
        exact tendsto_zero_step hC ha hd hb h4 h3
          ((mul_le_mul_of_nonneg_left h5 ha).trans haδ) (ih _ h4 le_rfl) k
  obtain ⟨n, hn⟩ := exists_nat_ge (t / δ)
  exact main n t ht ((div_le_iff₀ hδ0).mp hn) k

end Main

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
