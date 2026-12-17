import GroupApproximation.Growth.Squeeze.Walk
import GroupApproximation.Growth.Energy.BoxRule

/-!
# In equilibrium the mean height at the site `0` at time `T` is `T / 2`

The law of the front seen from the site `0` does not change in time (`cornerMean_semi`), and at each
moment the height at `0` rises at the mean rate `1/2` (`cornerMean_gen_height`).  So its mean at
time `T` is `T / 2`, for every rule of the family and in every box (`mean_height`).

Before that come a few facts on means over the start and over the clocks: they are linear, they
keep order, and functions that grow at most linearly in the height at `0` are allowed.
-/

set_option autoImplicit false

open Finset
open scoped ENNReal

namespace GroupApproximation.Growth.Squeeze

open Corner

/-! ### Means over the clocks -/

section Clocks

variable {Ω I : Type*} [Fintype I] {R : Rings Ω I}

theorem semi_nonneg (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Ω) :
    0 ≤ R.semi t f x :=
  tsum_nonneg fun l ↦ mul_nonneg (Rings.weight_nonneg hR ht l) (hf (R.run x l))

theorem semi_lin {f g : Ω → ℝ} (hf : R.Tame f) (hg : R.Tame g) (c d e t : ℝ) (x : Ω) :
    R.semi t (fun y ↦ c + (d * f y + e * g y)) x =
      c + (d * R.semi t f x + e * R.semi t g x) := by
  have h1 : HasSum (fun l ↦ R.weight t l * c + (d * (R.weight t l * f (R.run x l)) +
      e * (R.weight t l * g (R.run x l)))) (1 * c + (d * R.semi t f x + e * R.semi t g x)) :=
    ((Rings.hasSum_weight R t).mul_right c).add
      (((hf.summable t x).hasSum.mul_left d).add ((hg.summable t x).hasSum.mul_left e))
  have h2 : ∀ l, R.weight t l * (c + (d * f (R.run x l) + e * g (R.run x l))) =
      R.weight t l * c + (d * (R.weight t l * f (R.run x l)) +
        e * (R.weight t l * g (R.run x l))) := fun l ↦ by ring
  rw [one_mul] at h1
  exact (tsum_congr h2).trans h1.tsum_eq

/-- The mean over the start of the mean over the clocks is the mean over both. -/
theorem startMean_semi (hR : R.Nonneg) {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h : Ω → ℤ) {t : ℝ}
    (ht : 0 ≤ t) {f : Ω → ℝ} (h0 : ∀ x, 0 ≤ f x) (hT : R.Tame f) :
    Energy.startMean μ h (R.semi t f) = Energy.pathMean R μ h t fun _ y ↦ f y := by
  rw [Energy.startMean, Energy.pathMean, ENNReal.tsum_comm]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : h x = 0 ∨ h x = 1
  · simp only [if_pos hx]
    have s1 := (hT.summable t x).hasSum.mul_left (μ x)
    have e : μ x * R.semi t f x = ∑' l : List I, μ x * (R.weight t l * f (R.run x l)) :=
      s1.tsum_eq.symm
    have h1 : ∀ l : List I, 0 ≤ μ x * (R.weight t l * f (R.run x l)) := fun l ↦
      mul_nonneg (hμ x) (mul_nonneg (Rings.weight_nonneg hR ht l) (h0 _))
    rw [e, ENNReal.ofReal_tsum_of_nonneg h1 s1.summable]
    exact tsum_congr fun l ↦ by rw [mul_assoc]
  · simp only [if_neg hx, tsum_zero]

end Clocks

/-! ### Functions of at most linear growth -/

theorem one_add_abs_le (x : ℝ) : 1 + |x| ≤ Real.exp x + Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  have h3 := Real.exp_pos x
  have h4 := Real.exp_pos (-x)
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_nonpos h]
    linarith

variable {N m : ℕ} {a b p q k : ℝ}

theorem tame_linear {f : Front → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ h : Front, |f h| ≤ C * (1 + |(h 0 : ℝ)|)) : (boxRule N m a b p q k).Tame f := by
  intro x
  obtain ⟨C₁, B₁, h1, h2, h3⟩ := tame_expHeight (N := N) (m := m) (a := a) (b := b) (p := p)
    (q := q) (k := k) (s := 1) (Or.inl rfl) x
  obtain ⟨C₂, B₂, h4, h5, h6⟩ := tame_expHeight (N := N) (m := m) (a := a) (b := b) (p := p)
    (q := q) (k := k) (s := -1) (Or.inr rfl) x
  refine ⟨C * (C₁ + C₂), max B₁ B₂, by positivity, le_max_of_le_left h2, fun l ↦ ?_⟩
  have h7 : Real.exp (((boxRule N m a b p q k).run x l 0 : ℤ) : ℝ) ≤
      C₁ * max B₁ B₂ ^ l.length := by
    have e := (le_abs_self _).trans (h3 l)
    rw [expHeight, one_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 (le_max_left _ _) _) h1)
  have h8 : Real.exp (-(((boxRule N m a b p q k).run x l 0 : ℤ) : ℝ)) ≤
      C₂ * max B₁ B₂ ^ l.length := by
    have e := (le_abs_self _).trans (h6 l)
    rw [expHeight, neg_one_mul, Int.cast_neg] at e
    exact e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h5 (le_max_right _ _) _) h4)
  calc |f ((boxRule N m a b p q k).run x l)|
      ≤ C * (1 + |(((boxRule N m a b p q k).run x l 0 : ℤ) : ℝ)|) := hf _
    _ ≤ C * (C₁ * max B₁ B₂ ^ l.length + C₂ * max B₁ B₂ ^ l.length) :=
        mul_le_mul_of_nonneg_left ((one_add_abs_le _).trans (add_le_add h7 h8)) hC
    _ = C * (C₁ + C₂) * max B₁ B₂ ^ l.length := by ring

/-! ### Means over the start -/

theorem cornerMean_lin (hN : 0 < N) (f g : Front → ℝ) (c d e : ℝ) :
    cornerMean N 0 0 (fun h ↦ c + (d * f h + e * g h)) =
      c + (d * cornerMean N 0 0 f + e * cornerMean N 0 0 g) := by
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  have h1 := fair_mul (2 * L + 1 + 1)
  have h2 : ∑ σ : Fin (2 * L + 1 + 1) → Bool,
      (c + (d * f (cornerFront L σ) + e * g (cornerFront L σ))) =
        2 ^ (2 * L + 1 + 1) * c + (d * ∑ σ : Fin (2 * L + 1 + 1) → Bool, f (cornerFront L σ) +
          e * ∑ σ : Fin (2 * L + 1 + 1) → Bool, g (cornerFront L σ)) := by
    rw [sum_add_distrib, sum_add_distrib, sum_const, ← mul_sum, ← mul_sum, card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [cornerMean_fair L fun h ↦ c + (d * f h + e * g h), cornerMean_fair L f, cornerMean_fair L g,
    h2]
  generalize (1 / 2 : ℝ) ^ (2 * L + 1 + 1) = X at h1 ⊢
  generalize (2 : ℝ) ^ (2 * L + 1 + 1) = Y at h1 ⊢
  linear_combination c * h1

theorem cornerMean_mono (hN : 0 < N) {f g : Front → ℝ} (h : ∀ x, f x ≤ g x) :
    cornerMean N 0 0 f ≤ cornerMean N 0 0 g := by
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  rw [cornerMean_fair, cornerMean_fair]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ ↦ h _) (by positivity)

/-- Heights at the site `0` are even. -/
theorem start_iff (h : Front) : h 0 = 0 ∨ h 0 = 1 ↔ h 0 = 0 := by
  have h1 := Int.even_iff.1 h.2.1
  omega

theorem cornerMean_eq_toReal (N : ℕ) {f : Front → ℝ} (hf : ∀ h, 0 ≤ f h) : cornerMean N 0 0 f =
    (Energy.startMean (boxWeight N 0 0) (fun h : Front ↦ h 0) f).toReal := by
  have h1 : ∀ h : Front,
      (if h 0 = 0 ∨ h 0 = 1 then ENNReal.ofReal (boxWeight N 0 0 h * f h) else 0) ≠ ∞ := by
    intro h
    split_ifs
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.zero_ne_top
  rw [cornerMean, Energy.startMean, ENNReal.tsum_toReal_eq h1]
  refine tsum_congr fun h ↦ ?_
  by_cases h0 : h 0 = 0
  · rw [if_pos h0, if_pos (Or.inl h0),
      ENNReal.toReal_ofReal (mul_nonneg (Front.boxWeight_nonneg N 0 0 h) (hf h))]
  · have h2 : ¬ (h 0 = 0 ∨ h 0 = 1) := fun e ↦ h0 ((start_iff h).1 e)
    rw [if_neg h0, if_neg h2, ENNReal.toReal_zero]

/-- In equilibrium the weights do not change when all heights are raised. -/
theorem lifts_flat (N m : ℕ) (p q k : ℝ) :
    Energy.Lifts (boxRule N m 0 0 p q k) (boxWeight N 0 0) (fun (x : ℤ) (h : Front) ↦ h x) raise
      0 := by
  have h := lifts_boxRule N m 0 0 p q k
  rwa [sub_zero] at h

/-- **The law of the front seen from the site `0` does not change in time.** -/
theorem cornerMean_semi (hN : 0 < N) (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) {t : ℝ} (ht : 0 ≤ t)
    {f : Front → ℝ} (h0 : ∀ h, 0 ≤ f h) (hT : (boxRule N m 0 0 p q k).Tame f)
    (hs : ∀ h, f (raise h) = f h) :
    cornerMean N 0 0 ((boxRule N m 0 0 p q k).semi t f) = cornerMean N 0 0 f := by
  have hR : (boxRule N m 0 0 p q k).Nonneg := boxRule_nonneg hp hq hk
  have hf : ∀ h, f (raise h) = Real.exp (2 * 0) * f h := fun h ↦ by
    rw [hs, mul_zero, Real.exp_zero, one_mul]
  have h1 : Energy.pathMean (boxRule N m 0 0 p q k) (boxWeight N 0 0) (fun h : Front ↦ h 0) t
        (fun _ y ↦ f y) = ENNReal.ofReal (Real.exp ((p - q) * cornerRate 0 0 * t)) *
      Energy.startMean (boxWeight N 0 0) (fun h : Front ↦ h 0) f :=
    Energy.exactMoments (h := fun h : Front ↦ h 0) (growsAt_boxRule hN m 0 0 hp hq hk)
      ((lifts_flat N m p q k).height 0) (lifts_flat N m p q k).weight (lifts_flat N m p q k).move
      f h0 hf t ht
  have h2 : Real.exp ((p - q) * cornerRate 0 0 * t) = 1 := by
    rw [cornerRate, sub_self, zero_div, mul_zero, zero_mul, Real.exp_zero]
  rw [h2, ENNReal.ofReal_one, one_mul] at h1
  rw [cornerMean_eq_toReal N (semi_nonneg hR ht h0), cornerMean_eq_toReal N h0,
    startMean_semi hR (Front.boxWeight_nonneg N 0 0) _ ht h0 hT, h1]

/-! ### The mean height -/

theorem gen_height_raise (h : Front) :
    (boxRule N m a b p q k).gen (fun g ↦ (g 0 : ℝ)) (raise h) =
      (boxRule N m a b p q k).gen (fun g ↦ (g 0 : ℝ)) h := by
  have e : ∀ g : Front, ((raise g 0 : ℤ) : ℝ) = (g 0 : ℝ) + 2 := fun g ↦ by
    rw [raise_apply, Int.cast_add, Int.cast_ofNat]
  rw [Rings.gen_apply, Rings.gen_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [(lifts_boxRule N m a b p q k).move i h, e, e, add_sub_add_right_eq_sub]

theorem exists_gen_height_le : ∃ M : ℝ, ∀ h : Front,
    |(boxRule N m a b p q k).gen (fun g ↦ (g 0 : ℝ)) h| ≤ M := by
  refine ⟨∑ i, |(boxRule N m a b p q k).rate i| * (2 * m + 2), fun h ↦ ?_⟩
  rw [Rings.gen_apply]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  obtain ⟨h1, h2⟩ := move_zero_bound (a := a) (b := b) (p := p) (q := q) (k := k) i h
  have h3 : (((boxRule N m a b p q k).move i h 0 : ℤ) : ℝ) - (h 0 : ℝ) ≤ 2 * m + 2 := by
    exact_mod_cast h1
  have h4 : (h 0 : ℝ) - (((boxRule N m a b p q k).move i h 0 : ℤ) : ℝ) ≤ 2 * m + 2 := by
    exact_mod_cast h2
  exact abs_le.2 ⟨by linarith, h3⟩

theorem cornerMean_semi_gen (hN : 0 < N) (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) {t : ℝ}
    (ht : 0 ≤ t) :
    cornerMean N 0 0 ((boxRule N m 0 0 p q k).semi t
      ((boxRule N m 0 0 p q k).gen fun g ↦ (g 0 : ℝ))) =
      cornerMean N 0 0 ((boxRule N m 0 0 p q k).gen fun g ↦ (g 0 : ℝ)) := by
  obtain ⟨M, hM⟩ := exists_gen_height_le (N := N) (m := m) (a := 0) (b := 0) (p := p) (q := q)
    (k := k)
  have hs : ∀ h : Front, (boxRule N m 0 0 p q k).gen (fun g ↦ (g 0 : ℝ)) (raise h) =
    (boxRule N m 0 0 p q k).gen (fun g ↦ (g 0 : ℝ)) h := gen_height_raise
  generalize (boxRule N m 0 0 p q k).gen (fun g ↦ (g 0 : ℝ)) = D at hM hs ⊢
  have hD : (boxRule N m 0 0 p q k).Tame D := Rings.tame_of_bounded hM
  have hD' : (boxRule N m 0 0 p q k).Tame fun h ↦ M + (1 * D h + 0 * D h) := by
    refine Rings.tame_of_bounded (M := 2 * M) fun h ↦ ?_
    have h1 := abs_le.1 (hM h)
    exact abs_le.2 ⟨by linarith [h1.1, h1.2], by linarith [h1.2]⟩
  have h0 : ∀ h, 0 ≤ M + (1 * D h + 0 * D h) := fun h ↦ by linarith [(abs_le.1 (hM h)).1]
  have hs' : ∀ h, M + (1 * D (raise h) + 0 * D (raise h)) = M + (1 * D h + 0 * D h) := fun h ↦ by
    rw [hs]
  have h1 := cornerMean_semi (f := fun h ↦ M + (1 * D h + 0 * D h)) hN hp hq hk ht h0 hD' hs'
  have h2 : (boxRule N m 0 0 p q k).semi t (fun h ↦ M + (1 * D h + 0 * D h)) = fun h ↦
      M + (1 * (boxRule N m 0 0 p q k).semi t D h + 0 * (boxRule N m 0 0 p q k).semi t D h) :=
    funext fun h ↦ semi_lin hD hD M 1 0 t h
  rw [h2, cornerMean_lin hN, cornerMean_lin hN] at h1
  linarith

/-- **The mean height at the site `0` at time `T` is `T / 2`**, in equilibrium at slope `0`, for
every rule of the family. -/
theorem mean_height (hN : 0 < N) (m : ℕ) {c k T : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k) (hT : 0 ≤ T) :
    cornerMean N 0 0 ((grow N m 0 0 c k).semi T fun h ↦ (h 0 : ℝ)) = T / 2 := by
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  have hH : (grow (L + 1) m 0 0 c k).Tame fun h ↦ (h 0 : ℝ) :=
    tame_linear zero_le_one fun h ↦ by linarith
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ∀ s, φ s =
      (1 / 2) ^ (2 * L + 1 + 1) * ∑ σ : Fin (2 * L + 1 + 1) → Bool,
        (grow (L + 1) m 0 0 c k).semi s (fun h ↦ (h 0 : ℝ)) (cornerFront L σ) :=
    ⟨_, fun _ ↦ rfl⟩
  have h1 : ∀ t, 0 ≤ t → HasDerivAt φ (1 / 2) t := by
    intro t ht
    have h2 := (cornerMean_semi_gen (m := m) (k := k) hN (by linarith : 0 ≤ 1 + c) hc hk ht).trans
      (cornerMean_gen_height hN m c k)
    rw [cornerMean_fair] at h2
    have h3 : HasDerivAt (fun s ↦ ∑ σ : Fin (2 * L + 1 + 1) → Bool,
        (grow (L + 1) m 0 0 c k).semi s (fun h ↦ (h 0 : ℝ)) (cornerFront L σ))
        (∑ σ : Fin (2 * L + 1 + 1) → Bool, (grow (L + 1) m 0 0 c k).semi t
          ((grow (L + 1) m 0 0 c k).gen fun h ↦ (h 0 : ℝ)) (cornerFront L σ)) t :=
      HasDerivAt.fun_sum fun σ _ ↦ Rings.hasDerivAt_semi hH t (cornerFront L σ)
    have h4 := h3.const_mul ((1 / 2 : ℝ) ^ (2 * L + 1 + 1))
    rw [h2] at h4
    rw [show φ = _ from funext hφ]
    exact h4
  have h5 : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ φ s - 1 / 2 * s) 0 t := by
    intro t ht
    have h6 := (h1 t ht).sub ((hasDerivAt_id' t).const_mul (1 / 2 : ℝ))
    rw [mul_one, sub_self] at h6
    exact h6
  have h7 : φ T - 1 / 2 * T = φ 0 - 1 / 2 * 0 :=
    constant_of_has_deriv_right_zero (f := fun s ↦ φ s - 1 / 2 * s) (a := 0) (b := T)
      (fun t ht ↦ (h5 t ht.1).continuousAt.continuousWithinAt)
      (fun t ht ↦ (h5 t ht.1).hasDerivWithinAt) T (Set.right_mem_Icc.2 hT)
  have h8 : φ 0 = 0 := by
    have e : ∀ σ : Fin (2 * L + 1 + 1) → Bool,
        (grow (L + 1) m 0 0 c k).semi 0 (fun h ↦ (h 0 : ℝ)) (cornerFront L σ) = 0 := by
      intro σ
      have e1 : ((cornerFront L σ 0 : ℤ) : ℝ) = 0 := by rw [cornerFront_zero, Int.cast_zero]
      exact (congrFun (Rings.semi_zero hH) (cornerFront L σ)).trans e1
    rw [hφ, sum_eq_zero fun σ _ ↦ e σ, mul_zero]
  rw [cornerMean_fair, ← hφ]
  linarith

end GroupApproximation.Growth.Squeeze
