/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.Growth.Rings.Moving
public import KExclusionFlux.Growth.Variance.Mix

/-!
# Earlier rings and later rings

Finitely many Poisson clocks ring up to the time `T`.  Cut the time at `s`.  The rings before `s`
move the state from `x` to some `y`; the rings after `s` are kept as a list `l`.  Let `Φ y l` be a
bounded function of both.  When `s` goes from `0` to `T`, the mean of `Φ` goes from the mean of
`Φ x l`, where `l` is the list of all rings, to the mean of `Φ y []`, where `y` is the state after
all rings.  On the way a ring of the clock `i` passes from the later rings to the earlier ones: it
turns `Φ y (i :: l)` into `Φ (move i y) l`.

`semi_le_listMean`: if the sum over the clocks of the rate times this change is at most `e l`, and
the mean of `e` over the rings is at most `c` for all times up to `T`, then the mean at the end is
at most the mean at the start plus `c * T`.

On the way:

* `R.record`: the list of the rings so far, as a state; `R.listMean u Φ`: the mean of a function of
  the list of the rings up to the time `u`.
* `semi_le_of_drift`: if a function of time and state has a drift of at most `c`, its mean grows by
  at most `c` in a unit of time.
-/

@[expose] public section

set_option autoImplicit false

open Filter Finset
open scoped Topology

namespace KExclusionFlux.Growth.Rings

variable {Ω I : Type*} {R : Rings Ω I}

/-! ### The list of the rings as a state -/

/-- The state is the list of the rings so far, the first one first. -/
def record (R : Rings Ω I) : Rings (List I) I where
  rate := R.rate
  move i l := l ++ [i]

theorem run_record (R : Rings Ω I) (l : List I) :
    ∀ l₀ : List I, R.record.run l₀ l = l₀ ++ l := by
  induction l with
  | nil => exact fun l₀ ↦ (List.append_nil l₀).symm
  | cons i l ih =>
    exact fun l₀ ↦ (ih (l₀ ++ [i])).trans (by rw [List.append_assoc, List.singleton_append])

theorem evenlyTame_of_bounded {ι : Type*} {𝓕 : Filter ι} {w : ι → Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᶠ a in 𝓕, ∀ y, |w a y| ≤ M) (x : Ω) : R.EvenlyTame 𝓕 w x :=
  ⟨M, 1, hM, zero_le_one, h.mono fun a ha l ↦ by
    rw [one_pow, mul_one]
    exact ha _⟩

variable [Fintype I]

/-- The mean of a function of the list of the rings up to the time `u`. -/
noncomputable def listMean (R : Rings Ω I) (u : ℝ) (Φ : List I → ℝ) : ℝ :=
  ∑' l : List I, R.weight u l * Φ l

theorem listMean_eq (R : Rings Ω I) (u : ℝ) (Φ : List I → ℝ) :
    R.listMean u Φ = R.record.semi u Φ [] :=
  tsum_congr fun l ↦ congrArg (fun k ↦ R.weight u l * Φ k) (R.run_record l []).symm

/-- If the clock `i` has rung before. -/
theorem semi_record_single (R : Rings Ω I) (u : ℝ) (Φ : List I → ℝ) (i : I) :
    R.record.semi u Φ [i] = R.listMean u fun l ↦ Φ (i :: l) :=
  tsum_congr fun l ↦ congrArg (fun k ↦ R.weight u l * Φ k) (R.run_record l [i])

theorem hasSum_listMean {Φ : List I → ℝ} (hΦ : R.record.Tame Φ) (u : ℝ) :
    HasSum (fun l ↦ R.weight u l * Φ l) (R.listMean u Φ) := by
  have h : Summable fun l : List I ↦ R.weight u l * Φ l :=
    (hΦ.summable u []).congr fun l ↦
      congrArg (fun k ↦ R.weight u l * Φ k) (R.run_record l [])
  exact h.hasSum

theorem listMean_zero {Φ : List I → ℝ} (hΦ : R.record.Tame Φ) : R.listMean 0 Φ = Φ [] :=
  (R.listMean_eq 0 Φ).trans (congrFun (semi_zero hΦ) [])

theorem listMean_mul_left (R : Rings Ω I) (u c : ℝ) (Φ : List I → ℝ) :
    R.listMean u (fun l ↦ c * Φ l) = c * R.listMean u Φ :=
  (tsum_congr fun _ ↦ mul_left_comm _ _ _).trans tsum_mul_left

/-- An inequality between two sums of functions, up to a factor, passes to the means. -/
theorem sum_listMean_le (hR : R.Nonneg) {u : ℝ} (hu : 0 ≤ u) {α : Type*} (s : Finset α)
    {Φ Ψ : α → List I → ℝ} (hΦ : ∀ a, R.record.Tame (Φ a)) (hΨ : ∀ a, R.record.Tame (Ψ a)) {κ : ℝ}
    (h : ∀ l, ∑ a ∈ s, Φ a l ≤ κ * ∑ a ∈ s, Ψ a l) :
    ∑ a ∈ s, R.listMean u (Φ a) ≤ κ * ∑ a ∈ s, R.listMean u (Ψ a) := by
  have h1 : HasSum (fun l ↦ ∑ a ∈ s, R.weight u l * Φ a l) (∑ a ∈ s, R.listMean u (Φ a)) :=
    hasSum_sum fun a _ ↦ hasSum_listMean (hΦ a) u
  have h2 : HasSum (fun l ↦ ∑ a ∈ s, R.weight u l * Ψ a l) (∑ a ∈ s, R.listMean u (Ψ a)) :=
    hasSum_sum fun a _ ↦ hasSum_listMean (hΨ a) u
  refine hasSum_le (fun l ↦ ?_) h1 (h2.mul_left κ)
  have h3 := mul_le_mul_of_nonneg_left (h l) (weight_nonneg hR hu l)
  rw [← mul_sum, ← mul_sum]
  linarith

/-- The derivative in the time: one more ring, before all others. -/
theorem hasDerivAt_listMean {Φ : List I → ℝ} (hΦ : R.record.Tame Φ) (u : ℝ) :
    HasDerivAt (fun r ↦ R.listMean r Φ)
      (∑ i, R.rate i * ((R.listMean u fun l ↦ Φ (i :: l)) - R.listMean u Φ)) u := by
  have h := hasDerivAt_semi hΦ u []
  rw [← gen_semi hΦ u, gen_apply] at h
  have e : (fun r ↦ R.listMean r Φ) = fun r ↦ R.record.semi r Φ [] :=
    funext fun r ↦ R.listMean_eq r Φ
  rw [e]
  refine h.congr_deriv (sum_congr rfl fun i _ ↦ ?_)
  exact congrArg₂ (fun a b ↦ R.rate i * (a - b)) (R.semi_record_single u Φ i)
    (R.listMean_eq u Φ).symm

/-- A bound for the means of bounded functions that holds for all times up to `T`, negative ones
too. -/
theorem exists_abs_listMean_le (R : Rings Ω I) {T : ℝ} (hT : 0 ≤ T) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ u, |u| ≤ T → ∀ (Φ : List I → ℝ) (M : ℝ), (∀ l, |Φ l| ≤ M) →
      |R.listMean u Φ| ≤ S * M := by
  have h1 := R.summable_bound hT zero_le_one zero_le_one
  simp only [one_pow, mul_one] at h1
  have h2 : ∀ (u : ℝ), |u| ≤ T → ∀ l : List I, 0 ≤
      Real.exp (T * |R.total|) * (T ^ l.length / (l.length.factorial : ℝ)) *
        (l.map fun i ↦ |R.rate i|).prod := fun u hu l ↦
    (abs_nonneg _).trans (R.abs_weight_le hu l)
  refine ⟨∑' l : List I, Real.exp (T * |R.total|) * (T ^ l.length / (l.length.factorial : ℝ)) *
    (l.map fun i ↦ |R.rate i|).prod, tsum_nonneg (h2 0 (by rwa [abs_zero])),
      fun u hu Φ M hΦ ↦ ?_⟩
  have h4 : ∀ l : List I, ‖R.weight u l * Φ l‖ ≤
      Real.exp (T * |R.total|) * (T ^ l.length / (l.length.factorial : ℝ)) *
        (l.map fun i ↦ |R.rate i|).prod * M := fun l ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (R.abs_weight_le hu l) (hΦ l) (abs_nonneg _) (h2 u hu l)
  have h3 := tsum_of_norm_bounded (h1.hasSum.mul_right M) h4
  rw [Real.norm_eq_abs] at h3
  exact h3

/-! ### Drift -/

/-- **Drift.**  Let `v` depend on the time and on the state, and let the generator of `v s` plus the
derivative of `v` in the time be at most `c`.  Then the mean of `v` grows at most at the speed
`c`. -/
theorem semi_le_of_drift {v v' : ℝ → Ω → ℝ} {T c : ℝ} (hR : R.Nonneg) (hT : 0 ≤ T)
    (hv : ∀ s, R.Tame (v s)) (hv' : ∀ s x, R.EvenlyTame (𝓝 s) v' x)
    (hd : ∀ s y, HasDerivAt (fun r ↦ v r y) (v' s y) s)
    (hc : ∀ s, 0 ≤ s → s ≤ T → ∀ y, R.gen (v s) y + v' s y ≤ c) (x : Ω) :
    R.semi T (v T) x ≤ v 0 x + c * T := by
  have h1 : ∀ s, HasDerivAt (fun r ↦ R.semi r (v r) x - c * r)
      (R.semi s (R.gen (v s)) x + R.semi s (v' s) x - c) s := fun s ↦
    ((hasDerivAt_semi_moving (v := v) (t := s) (hv s) (hv' s x)
      (Eventually.of_forall fun r y ↦ hd r y)).sub
        ((hasDerivAt_id' s).const_mul c)).congr_deriv (by ring)
  have h2 : AntitoneOn (fun r ↦ R.semi r (v r) x - c * r) (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s _ ↦ (h1 s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (h1 s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(h1 s).deriv, sub_nonpos]
    have t := EvenlyTame.tame (hv' s) (pure_le_nhds s)
    have h3 := semi_le_semi hR hs.1.le (Variance.tame_add (hv s).gen t) (tame_const c)
      (hc s hs.1.le hs.2.le) x
    rwa [Variance.semi_add_fun (hv s).gen t, semi_const] at h3
  have h3 : R.semi T (v T) x - c * T ≤ R.semi 0 (v 0) x - c * 0 :=
    h2 (Set.left_mem_Icc.2 hT) (Set.right_mem_Icc.2 hT) hT
  rw [mul_zero, sub_zero, semi_zero (hv 0)] at h3
  linarith

/-- The case of a function that does not depend on the time. -/
theorem semi_le_of_gen_le {f : Ω → ℝ} {T c : ℝ} (hR : R.Nonneg) (hT : 0 ≤ T) (hf : R.Tame f)
    (hc : ∀ y, R.gen f y ≤ c) (x : Ω) : R.semi T f x ≤ f x + c * T :=
  semi_le_of_drift (v := fun _ ↦ f) (v' := fun _ _ ↦ 0) hR hT (fun _ ↦ hf)
    (fun s x ↦ (tame_const 0).evenly (𝓝 s) x) (fun s y ↦ hasDerivAt_const s (f y))
    (fun _ _ _ y ↦ (add_zero _).trans_le (hc y)) x

/-! ### A ring passes from the later rings to the earlier ones -/

/-- **Earlier and later rings.**  See the head of the file. -/
theorem semi_le_listMean (hR : R.Nonneg) {T : ℝ} (hT : 0 ≤ T) {Φ : Ω → List I → ℝ} {M : ℝ}
    (hΦ : ∀ y l, |Φ y l| ≤ M) {e : List I → ℝ} (he : R.record.Tame e) {c : ℝ}
    (hc : ∀ u, 0 ≤ u → u ≤ T → R.listMean u e ≤ c)
    (h : ∀ y l, ∑ i, R.rate i * (Φ (R.move i y) l - Φ y (i :: l)) ≤ e l) (x : Ω) :
    R.semi T (fun y ↦ Φ y []) x ≤ R.listMean T (Φ x) + c * T := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hΦ x [])
  have tΦ : ∀ y, R.record.Tame (Φ y) := fun y ↦ tame_of_bounded (hΦ y)
  have tΦ' : ∀ y i, R.record.Tame fun l ↦ Φ y (i :: l) := fun y i ↦
    tame_of_bounded fun l ↦ hΦ y (i :: l)
  -- all means are bounded near every time
  have hb : ∀ s : ℝ, ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ r in 𝓝 s, ∀ Ψ : List I → ℝ, (∀ l, |Ψ l| ≤ M) →
      |R.listMean (T - r) Ψ| ≤ S := by
    intro s
    obtain ⟨S, hS, h1⟩ := R.exists_abs_listMean_le (T := |T - s| + 1) (by positivity)
    have h2 : Continuous fun r : ℝ ↦ |T - r| := by fun_prop
    refine ⟨S * M, mul_nonneg hS hM, ?_⟩
    filter_upwards [(h2.tendsto s).eventually_lt_const (lt_add_one _)] with r hr Ψ hΨ
    exact h1 _ hr.le Ψ M hΨ
  have t1 : ∀ s, R.Tame fun y ↦ R.listMean (T - s) (Φ y) := by
    intro s
    obtain ⟨S, -, h1⟩ := hb s
    exact tame_of_bounded fun y ↦ h1.self_of_nhds (Φ y) (hΦ y)
  have t2 : ∀ s x, R.EvenlyTame (𝓝 s) (fun r y ↦ -∑ i, R.rate i *
      ((R.listMean (T - r) fun l ↦ Φ y (i :: l)) - R.listMean (T - r) (Φ y))) x := by
    intro s x
    obtain ⟨S, hS, h1⟩ := hb s
    refine evenlyTame_of_bounded (mul_nonneg R.absTotal_nonneg (add_nonneg hS hS))
      (h1.mono fun r hr y ↦ ?_) x
    rw [abs_neg, absTotal, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub_le_add _ _).trans
      (add_le_add (hr _ fun l ↦ hΦ y (i :: l)) (hr _ (hΦ y)))) (abs_nonneg _)
  have h1 : ∀ s, 0 ≤ s → s ≤ T → ∀ y, R.gen (fun y ↦ R.listMean (T - s) (Φ y)) y +
      -∑ i, R.rate i *
        ((R.listMean (T - s) fun l ↦ Φ y (i :: l)) - R.listMean (T - s) (Φ y)) ≤ c := by
    intro s hs hsT y
    have hu : 0 ≤ T - s := sub_nonneg.2 hsT
    have h2 : HasSum (fun l ↦ ∑ i, R.rate i *
          (R.weight (T - s) l * Φ (R.move i y) l - R.weight (T - s) l * Φ y (i :: l)))
        (∑ i, R.rate i * (R.listMean (T - s) (Φ (R.move i y)) -
          R.listMean (T - s) fun l ↦ Φ y (i :: l))) :=
      hasSum_sum fun i _ ↦
        ((hasSum_listMean (tΦ _) _).sub (hasSum_listMean (tΦ' y i) _)).mul_left _
    have h3 : ∀ l, ∑ i, R.rate i *
        (R.weight (T - s) l * Φ (R.move i y) l - R.weight (T - s) l * Φ y (i :: l)) ≤
          R.weight (T - s) l * e l := by
      intro l
      have h4 := mul_le_mul_of_nonneg_left (h y l) (weight_nonneg hR hu l)
      rw [mul_sum] at h4
      refine le_trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_)) h4
      ring
    have h4 := (hasSum_le h3 h2 (hasSum_listMean he (T - s))).trans (hc _ hu (by linarith))
    refine le_trans (le_of_eq ?_) h4
    rw [gen_apply, ← sub_eq_add_neg, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have h2 : R.semi T (fun y ↦ R.listMean (T - T) (Φ y)) x ≤ R.listMean (T - 0) (Φ x) + c * T :=
    semi_le_of_drift (v := fun s y ↦ R.listMean (T - s) (Φ y)) hR hT t1 t2
      (fun s y ↦ (hasDerivAt_listMean (tΦ y) (T - s)).comp_const_sub T s) h1 x
  have e0 : (fun y ↦ R.listMean (T - T) (Φ y)) = fun y ↦ Φ y [] := funext fun y ↦ by
    rw [sub_self, listMean_zero (tΦ y)]
  rwa [e0, sub_zero] at h2

end KExclusionFlux.Growth.Rings
