import Mathlib

/-!
# Two lemmas about real functions with `f (t + s) + f (t - s) = 2 cos s f t`

They are used for the coordinates of an isometric circle in a complex of spherical simplices.

* `not_forall_pos_of_periodic`: a positive continuous periodic function does not satisfy the equation
  everywhere, not even for small `s`.
* `pi_le_of_pos_between`: if the equation holds for small `s` between two zeros `a < b` of `f`, and `f` is
  positive there, then `b - a` is at least `π`.
* `exists_interval`: a nonnegative continuous periodic function that satisfies the equation where it is
  positive is positive on an interval of length at least `π` between two zeros.
* `add_eq_of_min`: the derivative of the length of a broken line, which gives the equation.
-/

open Set Filter
open scoped Topology

namespace SmoothCAT

/-- The equation `f (t + s) + f (t - s) = 2 cos s f t` for all small `s > 0`. -/
def CosEq (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ᶠ s in 𝓝[>] (0 : ℝ), f (t + s) + f (t - s) = 2 * Real.cos s * f t

/-- The interval `(0, e)` contains all small `s > 0`. -/
theorem Ioo_zero_mem {e : ℝ} (he : 0 < e) : Ioo 0 e ∈ 𝓝[>] (0 : ℝ) :=
  mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨e, he, Subset.rfl⟩

/-- For small `s > 0` the cosine is smaller than `1`. -/
theorem eventually_cos_lt_one : ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.cos s < 1 := by
  filter_upwards [Ioo_zero_mem Real.pi_pos] with s hs
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hs.2.le hs.1
  rwa [Real.cos_zero] at h

/-- A positive continuous periodic function does not satisfy the equation at every point: look at a
minimum. -/
theorem not_forall_pos_of_periodic {f : ℝ → ℝ} {l : ℝ} (hl : 0 < l) (hf : Continuous f)
    (per : ∀ t, f (t + l) = f t) (pos : ∀ t, 0 < f t) : ¬ ∀ t, CosEq f t := by
  intro h
  obtain ⟨t, -, ht⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := l)).exists_isMinOn
    ⟨0, left_mem_Icc.2 hl.le⟩ hf.continuousOn
  have hp : Function.Periodic f l := per
  have low : ∀ x, f t ≤ f x := by
    intro x
    obtain ⟨y, hy, e⟩ := hp.exists_mem_Ico₀ hl x
    rw [e]
    exact isMinOn_iff.1 ht y (Ico_subset_Icc_self hy)
  obtain ⟨s, h1, h2⟩ := ((h t).and eventually_cos_lt_one).exists
  have h3 := low (t + s)
  have h4 := low (t - s)
  have h5 := mul_pos (sub_pos.2 h2) (pos t)
  linarith

/-- If `f` is positive between its zeros `a < b` and satisfies the equation there, then `b - a` is at
least `π`: otherwise compare `f` with `cos (k (t - (a + b) / 2))` for some `k > 1`. -/
theorem pi_le_of_pos_between {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (ha : f a = 0) (hb : f b = 0) (pos : ∀ t ∈ Ioo a b, 0 < f t) (h : ∀ t ∈ Ioo a b, CosEq f t) :
    Real.pi ≤ b - a := by
  by_contra hlt
  have hlt' : b - a < Real.pi := not_le.1 hlt
  have hba : 0 < b - a := sub_pos.2 hab
  obtain ⟨k, k1, k2⟩ : ∃ k : ℝ, 1 < k ∧ k * (b - a) < Real.pi := by
    obtain ⟨k, k1, k2⟩ := exists_between ((one_lt_div hba).2 hlt')
    exact ⟨k, k1, (lt_div_iff₀ hba).1 k2⟩
  have k0 : 0 < k := one_pos.trans k1
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => Real.cos (k * (t - (a + b) / 2)) := ⟨_, rfl⟩
  have gc : Continuous g := by
    rw [hg]
    fun_prop
  have gpos : ∀ t ∈ Icc a b, 0 < g t := by
    intro t ht
    have h1 : k * (t - (a + b) / 2) ≤ k * ((b - a) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) k0.le
    have h2 : k * (-((b - a) / 2)) ≤ k * (t - (a + b) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.1]) k0.le
    rw [hg]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have geq : ∀ t s, g (t + s) + g (t - s) = 2 * Real.cos (k * s) * g t := by
    intro t s
    have e1 : k * (t + s - (a + b) / 2) = k * (t - (a + b) / 2) + k * s := by ring
    have e2 : k * (t - s - (a + b) / 2) = k * (t - (a + b) / 2) - k * s := by ring
    simp only [hg, e1, e2, Real.cos_add, Real.cos_sub]
    ring
  obtain ⟨t, ht, hmax⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMaxOn
    ⟨a, left_mem_Icc.2 hab.le⟩ (hf.div gc.continuousOn fun t ht => (gpos t ht).ne')
  obtain ⟨M, hM⟩ : ∃ M, M = f t / g t := ⟨_, rfl⟩
  have up : ∀ x ∈ Icc a b, f x ≤ M * g x := by
    intro x hx
    have h1 : f x / g x ≤ f t / g t := isMaxOn_iff.1 hmax x hx
    rw [hM]
    exact (div_le_iff₀ (gpos x hx)).1 h1
  have Mpos : 0 < M := by
    have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have h1 := (pos _ hm).trans_le (up _ (Ioo_subset_Icc_self hm))
    by_contra k
    have h2 := mul_nonneg (sub_nonneg.2 (not_lt.1 k)) (gpos _ (Ioo_subset_Icc_self hm)).le
    linarith
  have ft : f t = M * g t := by
    rw [hM, div_mul_cancel₀ _ (gpos t ht).ne']
  have fpos : 0 < f t := by
    rw [ft]
    exact mul_pos Mpos (gpos t ht)
  have ht' : t ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne ht.1 fun e => ?_, lt_of_le_of_ne ht.2 fun e => ?_⟩
    · rw [← e, ha] at fpos
      exact lt_irrefl _ fpos
    · rw [e, hb] at fpos
      exact lt_irrefl _ fpos
  have small : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (min (min (t - a) (b - t)) (Real.pi / k)) :=
    Ioo_zero_mem (lt_min (lt_min (sub_pos.2 ht'.1) (sub_pos.2 ht'.2)) (div_pos Real.pi_pos k0))
  obtain ⟨s, h1, s0, s1⟩ := ((h t ht').and small).exists
  have s2 : s < t - a := s1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have s3 : s < b - t := s1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have s4 : k * s ≤ Real.pi := by
    have := (lt_div_iff₀ k0).1 (s1.trans_le (min_le_right _ _))
    linarith
  have u1 := up (t + s) ⟨by linarith, by linarith⟩
  have u2 := up (t - s) ⟨by linarith, by linarith⟩
  have c1 : Real.cos (k * s) < Real.cos s :=
    Real.cos_lt_cos_of_nonneg_of_le_pi s0.le s4 (by nlinarith)
  have c2 : f (t + s) + f (t - s) ≤ 2 * Real.cos (k * s) * f t := by
    calc f (t + s) + f (t - s) ≤ M * (g (t + s) + g (t - s)) := by linarith
      _ = 2 * Real.cos (k * s) * f t := by rw [geq, ft]; ring
  have c3 := mul_pos (sub_pos.2 c1) fpos
  linarith

/-- A nonnegative continuous periodic function that satisfies the equation where it is positive: around
each point where it is positive there is an interval of length at least `π` between two zeros. -/
theorem exists_interval {f : ℝ → ℝ} {l : ℝ} (hl : 0 < l) (hf : Continuous f)
    (per : ∀ t, f (t + l) = f t) (nonneg : ∀ t, 0 ≤ f t) (h : ∀ t, 0 < f t → CosEq f t) {t₁ : ℝ}
    (ht : 0 < f t₁) : ∃ a b, a < t₁ ∧ t₁ < b ∧ f a = 0 ∧ f b = 0 ∧ (∀ t ∈ Ioo a b, 0 < f t) ∧
      Real.pi ≤ b - a ∧ b - a ≤ l := by
  have hp : Function.Periodic f l := per
  obtain ⟨z, hz⟩ : ∃ z, f z = 0 := by
    by_contra k
    have pos : ∀ t, 0 < f t := fun t => lt_of_le_of_ne (nonneg t) fun e => k ⟨t, e.symm⟩
    exact not_forall_pos_of_periodic hl hf per pos fun t => h t (pos t)
  obtain ⟨y, hy, e⟩ := hp.exists_mem_Ico hl z t₁
  have fy : f y = 0 := by rw [← e, hz]
  have fy' : f (y - l) = 0 := by
    have k := per (y - l)
    rw [sub_add_cancel] at k
    rw [← k, fy]
  have closed : IsClosed {t | f t = 0} := isClosed_eq hf continuous_const
  obtain ⟨b, ⟨b1, b2⟩, b3⟩ := ((isCompact_Icc (a := t₁) (b := y)).inter_right closed).exists_isLeast
    ⟨y, right_mem_Icc.2 hy.1, fy⟩
  obtain ⟨a, ⟨a1, a2⟩, a3⟩ :=
    ((isCompact_Icc (a := y - l) (b := t₁)).inter_right closed).exists_isGreatest
      ⟨y - l, left_mem_Icc.2 (by linarith [hy.2]), fy'⟩
  have fa : f a = 0 := a2
  have fb : f b = 0 := b2
  have lt1 : a < t₁ := lt_of_le_of_ne a1.2 fun k => by
    rw [k] at fa
    exact ht.ne' fa
  have lt2 : t₁ < b := lt_of_le_of_ne b1.1 fun k => by
    rw [← k] at fb
    exact ht.ne' fb
  have pos : ∀ t ∈ Ioo a b, 0 < f t := by
    intro t hab
    refine lt_of_le_of_ne (nonneg t) fun k => ?_
    rcases le_total t t₁ with q | q
    · exact absurd (a3 ⟨⟨a1.1.trans hab.1.le, q⟩, k.symm⟩) (not_le.2 hab.1)
    · exact absurd (b3 ⟨⟨q, hab.2.le.trans b1.2⟩, k.symm⟩) (not_le.2 hab.2)
  exact ⟨a, b, lt1, lt2, fa, fb, pos, pi_le_of_pos_between (lt1.trans lt2) hf.continuousOn fa fb pos
    fun t hab => h t (pos t hab), by linarith [a1.1, b1.2]⟩

theorem hasDerivAt_arccos_div {s : ℝ} (A C D : ℝ) (h0 : 0 < s) (h1 : s < Real.pi) :
    HasDerivAt (fun h : ℝ => Real.arccos ((Real.cos s + h * A) / √(1 + h * (2 * C) + h ^ 2 * D)))
      (-(1 / √(1 - Real.cos s ^ 2)) * (A - Real.cos s * C)) 0 := by
  have hn : HasDerivAt (fun h : ℝ => 1 + h * (2 * C) + h ^ 2 * D) (2 * C) 0 :=
    (((hasDerivAt_mul_const (2 * C)).const_add 1).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const D)).congr_deriv (by simp)
  have hq : HasDerivAt (fun h : ℝ => √(1 + h * (2 * C) + h ^ 2 * D))
      (2 * C / (2 * √(1 + 0 * (2 * C) + 0 ^ 2 * D))) 0 := hn.sqrt (by simp)
  have hm : HasDerivAt (fun h : ℝ => Real.cos s + h * A) A 0 :=
    (hasDerivAt_mul_const A).const_add (Real.cos s)
  have v : √(1 + 0 * (2 * C) + 0 ^ 2 * D) = 1 := by simp
  have hg : HasDerivAt (fun h : ℝ => (Real.cos s + h * A) / √(1 + h * (2 * C) + h ^ 2 * D))
      (A - Real.cos s * C) 0 := by
    refine (hm.div hq (by rw [v]; exact one_ne_zero)).congr_deriv ?_
    rw [v]
    ring
  have c1 : Real.cos s < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h1.le h0
    rwa [Real.cos_zero] at h
  have c2 : -1 < Real.cos s := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl h1
    rwa [Real.cos_pi] at h
  have hc : HasDerivAt Real.arccos (-(1 / √(1 - Real.cos s ^ 2)))
      ((Real.cos s + 0 * A) / √(1 + 0 * (2 * C) + 0 ^ 2 * D)) := by
    rw [v, zero_mul, add_zero, div_one]
    exact Real.hasDerivAt_arccos c2.ne' c1.ne
  exact HasDerivAt.comp (h := fun h : ℝ => (Real.cos s + h * A) / √(1 + h * (2 * C) + h ^ 2 * D))
    (0 : ℝ) hc hg

/-- The derivative of the length of a broken line `x, z h, y`, which is smallest for `h = 0`. -/
theorem add_eq_of_min {s A B C D : ℝ} (h0 : 0 < s) (h1 : s < Real.pi)
    (h : ∀ᶠ h in 𝓝 (0 : ℝ), 2 * s ≤
      Real.arccos ((Real.cos s + h * A) / √(1 + h * (2 * C) + h ^ 2 * D)) +
        Real.arccos ((Real.cos s + h * B) / √(1 + h * (2 * C) + h ^ 2 * D))) :
    A + B = 2 * Real.cos s * C := by
  have hs : HasDerivAt (fun h : ℝ =>
      Real.arccos ((Real.cos s + h * A) / √(1 + h * (2 * C) + h ^ 2 * D)) +
        Real.arccos ((Real.cos s + h * B) / √(1 + h * (2 * C) + h ^ 2 * D))) _ 0 :=
    (hasDerivAt_arccos_div A C D h0 h1).add (hasDerivAt_arccos_div B C D h0 h1)
  have v : √(1 + 0 * (2 * C) + 0 ^ 2 * D) = 1 := by simp
  have z : ∀ E : ℝ, Real.arccos ((Real.cos s + 0 * E) / √(1 + 0 * (2 * C) + 0 ^ 2 * D)) = s := by
    intro E
    rw [v, zero_mul, add_zero, div_one]
    exact Real.arccos_cos h0.le h1.le
  have m : IsLocalMin (fun h : ℝ =>
      Real.arccos ((Real.cos s + h * A) / √(1 + h * (2 * C) + h ^ 2 * D)) +
        Real.arccos ((Real.cos s + h * B) / √(1 + h * (2 * C) + h ^ 2 * D))) 0 := by
    refine h.mono fun t ht => ?_
    dsimp only
    rw [z A, z B, ← two_mul]
    exact ht
  have k := m.hasDerivAt_eq_zero hs
  have p : 0 < 1 / √(1 - Real.cos s ^ 2) := by
    refine one_div_pos.2 (Real.sqrt_pos.2 ?_)
    rw [← Real.sin_sq]
    exact pow_pos (Real.sin_pos_of_pos_of_lt_pi h0 h1) 2
  have k' : 1 / √(1 - Real.cos s ^ 2) * (A + B - 2 * Real.cos s * C) = 0 := by linear_combination -k
  exact sub_eq_zero.1 ((mul_eq_zero.1 k').resolve_left p.ne')

end SmoothCAT
