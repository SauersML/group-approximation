/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Law.CornerStatement
public import FiniteRangeExclusion.Growth.Law.Ramp

/-!
# Increasing functions of rescaled heights, summed over corner starts

* `isTest_onFront`, `rising_onFront`: an increasing test function of finitely many rescaled heights
  is one of a front.
* `rising_chain`: so is the mean of a product of such functions at several times.
* `summable_chain`: so the sums over all corner starts converge, after the indicator of the starts
  above height `0` has been subtracted.
-/

@[expose] public section


set_option autoImplicit false

open Set
open scoped NNReal

namespace FiniteRangeExclusion.Growth.Law

/-! ### Test functions of rescaled heights are test functions of fronts -/

section OnFront

variable {S : Type} [Fintype S]

lemma isTest_onFront {Ψ : (S → ℝ) → ℝ} (hΨ : IsTest Ψ) :
    ∃ Q₀ : ℝ, ∀ Q ≥ Q₀, ∀ (site : S → ℤ) (ρ s : ℝ), 0 < ρ →
      Growth.IsTest (Finset.univ.image site) (s * ρ ^ 3 / 2) (Q * ρ) (onFront site ρ s Ψ) := by
  obtain ⟨K, h1, h0⟩ := hΨ.ends
  refine ⟨K, fun Q hQ site ρ s hρ ↦ ?_⟩
  have hm : ∀ x, site x ∈ Finset.univ.image site :=
    fun x ↦ Finset.mem_image_of_mem site (Finset.mem_univ x)
  have hKQ : K * ρ ≤ Q * ρ := mul_le_mul_of_nonneg_right hQ hρ.le
  refine ⟨fun h g hhg ↦ hΨ.mono fun x ↦ ?_, fun h ↦ hΨ.nonneg _, fun h ↦ hΨ.le_one _,
    fun h g e ↦ congrArg Ψ (funext fun x ↦ ?_), fun h e ↦ h1 _ fun x ↦ ?_,
    fun h e ↦ h0 _ fun x ↦ ?_⟩
  · change ((h (site x) : ℝ) - s * ρ ^ 3 / 2) / ρ ≤ ((g (site x) : ℝ) - s * ρ ^ 3 / 2) / ρ
    have h2 : h (site x) ≤ g (site x) := (show h.1 ≤ g.1 from hhg) (site x)
    have h3 : (h (site x) : ℝ) ≤ g (site x) := by exact_mod_cast h2
    exact div_le_div_of_nonneg_right (by linarith) hρ.le
  · change ((h (site x) : ℝ) - s * ρ ^ 3 / 2) / ρ = ((g (site x) : ℝ) - s * ρ ^ 3 / 2) / ρ
    rw [e (site x) (hm x)]
  · change K ≤ ((h (site x) : ℝ) - s * ρ ^ 3 / 2) / ρ
    rw [le_div_iff₀ hρ]
    linarith [e (site x) (hm x)]
  · change ((h (site x) : ℝ) - s * ρ ^ 3 / 2) / ρ ≤ -K
    rw [div_le_iff₀ hρ]
    linarith [e (site x) (hm x)]

variable [Nonempty S]

lemma rising_onFront (hT : TestRises) {Ψ : (S → ℝ) → ℝ} (hΨ : IsTest Ψ) (site : S → ℤ)
    {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) : ∃ D, Rising D (onFront site ρ s Ψ) := by
  obtain ⟨Q₀, h⟩ := isTest_onFront hΨ
  obtain ⟨D, hD⟩ := hT (Finset.univ.image site) (s * ρ ^ 3 / 2) (Q₀ * ρ)
    (Finset.univ_nonempty.image site)
  exact ⟨D, hD _ (h Q₀ le_rfl site ρ s hρ)⟩

lemma rising_onFronts (hT : TestRises) (site : S → ℤ) {ρ : ℝ} (hρ : 0 < ρ)
    {l : List (((S → ℝ) → ℝ) × ℝ)} (hl : ∀ p ∈ l, IsTest p.1 ∧ 0 < p.2) (s : ℝ) :
    ∀ p ∈ onFronts site ρ s l, 0 ≤ p.2 ∧ ∃ D, Rising D p.1 := by
  induction l generalizing s with
  | nil => simp [onFronts]
  | cons q l ih =>
    obtain ⟨Φ, τ⟩ := q
    obtain ⟨⟨h1, h2⟩, h3⟩ := List.forall_mem_cons.1 hl
    rw [onFronts]
    refine List.forall_mem_cons.2 ⟨⟨?_, rising_onFront hT h1 site hρ s⟩, ih h3 (s + τ)⟩
    exact mul_nonneg (le_of_lt h2) (pow_nonneg hρ.le 3)

lemma rising_atEnd (hT : TestRises) (site : S → ℤ) {ρ : ℝ} (hρ : 0 < ρ) {Ψ : (S → ℝ) → ℝ}
    (hΨ : IsTest Ψ) (l : List (((S → ℝ) → ℝ) × ℝ)) (s : ℝ) :
    ∃ D, Rising D (atEnd site ρ s l Ψ) := by
  induction l generalizing s with
  | nil => exact rising_onFront hT hΨ site hρ s
  | cons q l ih =>
    obtain ⟨Φ, τ⟩ := q
    rw [atEnd]
    exact ih (s + τ)

omit [Fintype S] [Nonempty S] in
lemma length_onFronts (site : S → ℤ) (ρ : ℝ) (l : List (((S → ℝ) → ℝ) × ℝ)) (s : ℝ) :
    (onFronts site ρ s l).length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨Φ, τ⟩ := q
    exact congrArg (· + 1) (ih (s + τ))

end OnFront

/-! ### The sums converge -/

lemma weight_nonneg (N : ℕ) (a b : ℝ) (h : Front) : 0 ≤ boxWeight N a b h := by
  unfold boxWeight
  split_ifs
  · have h1 := Real.cosh_pos a
    have h2 := Real.cosh_pos b
    positivity
  · exact le_rfl

lemma rising_of_le {D D' : ℝ} {F : Front → ℝ} (h : Rising D F) (hD : D ≤ D') : Rising D' F :=
  ⟨h.mono, h.nonneg, h.le_one,
    fun g ↦ (h.low g).trans (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le),
    fun g ↦ (h.high g).trans (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le)⟩

section Chain

variable {N m : ℕ} {a b c k : ℝ}

lemma rising_chain (hK : KeepsRising) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : 0 ≤ c) (hk : 0 ≤ k)
    {G : Front → ℝ} (hG : ∃ D, Rising D G) {l : List ((Front → ℝ) × ℝ)}
    (hl : ∀ p ∈ l, 0 ≤ p.2 ∧ ∃ D, Rising D p.1) :
    ∃ D, Rising D (chain (grow N m a b c k) l G) := by
  induction l with
  | nil => exact hG
  | cons q l ih =>
    obtain ⟨F, t⟩ := q
    obtain ⟨⟨ht, D₂, hD₂⟩, h3⟩ := List.forall_mem_cons.1 hl
    obtain ⟨D₁, hD₁⟩ := ih h3
    have move : ∀ (D u : ℝ) (B V : Front → ℝ), 0 ≤ u → Rising D B → Rising D V →
        ∃ D', Rising D' ((grow N m a b c k).semi u V) ∧ Rising D' fun h ↦ B h * V h := by
      intro D u B V hu hB hV
      obtain ⟨D', h⟩ := hK m (1 + c + k) D u
      exact ⟨D', h N a b (1 + c) c k u B V ha hb (by linarith) (by linarith) hc (by linarith) hk
        (by linarith) hu le_rfl hB hV⟩
    obtain ⟨D₃, hD₃, -⟩ := move D₁ t _ _ ht hD₁ hD₁
    obtain ⟨D₄, -, hD₄⟩ := move (max D₂ D₃) 0 _ _ le_rfl (rising_of_le hD₂ (le_max_left _ _))
      (rising_of_le hD₃ (le_max_right _ _))
    exact ⟨D₄, hD₄⟩

lemma summable_chain (hK : KeepsRising) (hC : Converges) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hab : |a - b| ≤ 1 / 2) (hc : 0 ≤ c) (hk : 0 ≤ k) {G : Front → ℝ} (hG : ∃ D, Rising D G)
    {l : List ((Front → ℝ) × ℝ)} (hl : ∀ p ∈ l, 0 ≤ p.2 ∧ ∃ D, Rising D p.1) :
    Summable fun h ↦ boxWeight N a b h * (chain (grow N m a b c k) l G h - isUp h) := by
  obtain ⟨D, hD⟩ := rising_chain (N := N) (m := m) hK ha hb hc hk hG hl
  have e : (fun h ↦ ‖boxWeight N a b h * (chain (grow N m a b c k) l G h - isUp h)‖) =
      fun h ↦ boxWeight N a b h * |chain (grow N m a b c k) l G h - isUp h| :=
    funext fun h ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg N a b h)]
  refine Summable.of_norm ?_
  rw [e]
  exact hC N a b D _ hab hD

end Chain

/-! ### Small slopes, and places -/

lemma abs_diff_le (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa only [Real.norm_eq_abs] using norm_sub_le x y

lemma slopes {a b ρ : ℝ} (h1 : 1 ≤ ρ) (h4 : 4 * (|a| + |b|) ≤ ρ) :
    |a / ρ| ≤ 1 ∧ |b / ρ| ≤ 1 ∧ |a / ρ - b / ρ| ≤ 1 / 2 := by
  have hρ : 0 < ρ := by linarith
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  rw [← sub_div, abs_div, abs_div, abs_div, abs_of_pos hρ, div_le_iff₀ hρ, div_le_iff₀ hρ,
    div_le_iff₀ hρ]
  exact ⟨by linarith, by linarith, by linarith [abs_diff_le a b]⟩

lemma abs_place_le {S : Type} [Fintype S] (y : S → ℝ) {ρ : ℝ} (hρ : 1 ≤ ρ) (x : S) :
    |(place y ρ x : ℝ)| ≤ (∑ x, |y x| + 1) * ρ ^ 2 := by
  have h1 : |y x| ≤ ∑ x, |y x| :=
    Finset.single_le_sum (f := fun x ↦ |y x|) (fun x _ ↦ abs_nonneg (y x)) (Finset.mem_univ x)
  have h2 : |y x * ρ ^ 2| ≤ (∑ x, |y x|) * ρ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ρ)]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg ρ)
  have h3 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ
  have h4 : (place y ρ x : ℝ) ≤ y x * ρ ^ 2 := Int.floor_le _
  have h5 : y x * ρ ^ 2 < place y ρ x + 1 := Int.lt_floor_add_one _
  obtain ⟨h6, h7⟩ := abs_le.1 h2
  rw [add_mul, one_mul]
  exact abs_le.2 ⟨by linarith, by linarith⟩

end FiniteRangeExclusion.Growth.Law
