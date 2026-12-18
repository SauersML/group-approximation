import GroupApproximation.Growth.Law.CornerStatement
import GroupApproximation.Growth.Law.Ramp

/-!
# From the squeeze for corners to weights in the start: proof

A Lipschitz function with compact support is a multiple of a difference of two increasing test
functions.  For each of these two the squeeze applies: with window moves the quantity `J` lies
between its values for two exclusion processes, and these two values are close to each other by
hypothesis.  Both sides of the comparison are linear in the function of the start.
-/

set_option autoImplicit false

open Set
open scoped NNReal

namespace GroupApproximation.Growth.Law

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

lemma onScale_one {Ψ : (S → ℝ) → ℝ} (hΨ : IsTest Ψ) (Q : ℝ) :
    ∃ Q₀ : ℝ, ∀ Q' ≥ Q₀, ∀ (site : S → ℤ) (ρ s : ℝ), 1 ≤ ρ →
      (∀ x, |(site x : ℝ)| ≤ Q * ρ ^ 2) →
        ∃ A : Finset ℤ, A.Nonempty ∧ (A.card : ℝ) ≤ Q' ∧ (∀ x ∈ A, |(x : ℝ)| ≤ Q' * ρ ^ 2) ∧
          Growth.IsTest A (s * ρ ^ 3 / 2) (Q' * ρ) (onFront site ρ s Ψ) := by
  obtain ⟨Q₀, h⟩ := isTest_onFront hΨ
  refine ⟨max Q₀ (max Q (Fintype.card S)), fun Q' hQ' site ρ s hρ hs ↦
    ⟨Finset.univ.image site, Finset.univ_nonempty.image site, ?_, fun x hx ↦ ?_,
      h Q' ((le_max_left _ _).trans hQ') site ρ s (by linarith)⟩⟩
  · have h1 : ((Finset.univ.image site).card : ℝ) ≤ Fintype.card S := by
      exact_mod_cast Finset.card_image_le
    exact h1.trans (((le_max_right _ _).trans (le_max_right _ _)).trans hQ')
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    exact (hs y).trans (mul_le_mul_of_nonneg_right
      (((le_max_left _ _).trans (le_max_right _ _)).trans hQ') (sq_nonneg ρ))

lemma onScale_onFronts {l : List (((S → ℝ) → ℝ) × ℝ)} (hl : ∀ p ∈ l, IsTest p.1 ∧ 0 < p.2)
    {Ψ : (S → ℝ) → ℝ} (hΨ : IsTest Ψ) (Q : ℝ) :
    ∃ Q₀ : ℝ, ∀ Q' ≥ Q₀, ∀ (site : S → ℤ) (ρ s : ℝ), 1 ≤ ρ →
      (∀ x, |(site x : ℝ)| ≤ Q * ρ ^ 2) →
        OnScale Q' ρ (s * ρ ^ 3) (onFronts site ρ s l) (atEnd site ρ s l Ψ) := by
  induction l with
  | nil => exact onScale_one hΨ Q
  | cons q l ih =>
    obtain ⟨Φ, τ⟩ := q
    obtain ⟨⟨h1, h2⟩, h3⟩ := List.forall_mem_cons.1 hl
    have hτ : 0 < τ := h2
    obtain ⟨Q₁, hQ₁⟩ := ih h3
    obtain ⟨Q₂, hQ₂⟩ := onScale_one h1 Q
    refine ⟨max (max Q₁ Q₂) (max τ (1 / τ)), fun Q' hQ' site ρ s hρ hs ↦ ?_⟩
    have g1 : Q₁ ≤ Q' := ((le_max_left _ _).trans (le_max_left _ _)).trans hQ'
    have g2 : Q₂ ≤ Q' := ((le_max_right _ _).trans (le_max_left _ _)).trans hQ'
    have g3 : τ ≤ Q' := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ'
    have g4 : 1 ≤ Q' * τ :=
      (div_le_iff₀ hτ).1 (((le_max_right _ _).trans (le_max_right _ _)).trans hQ')
    have hρ3 : 0 ≤ ρ ^ 3 := pow_nonneg (by linarith) 3
    have h5 : ρ ^ 3 / Q' ≤ τ * ρ ^ 3 := by
      rw [div_le_iff₀ (hτ.trans_le g3)]
      linarith [mul_le_mul_of_nonneg_left g4 hρ3]
    have h6 : OnScale Q' ρ (s * ρ ^ 3 + τ * ρ ^ 3) (onFronts site ρ (s + τ) l)
        (atEnd site ρ (s + τ) l Ψ) := by
      rw [← add_mul]
      exact hQ₁ Q' g1 site ρ (s + τ) hρ hs
    rw [onFronts, atEnd, OnScale]
    exact ⟨hQ₂ Q' g2 site ρ s hρ hs, h5, mul_le_mul_of_nonneg_right g3 hρ3, h6⟩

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

/-! ### Both sides are linear in the function of the start -/

/-- The mean after the time `t` with window moves, minus the mean without them, as a function of the
start. -/
noncomputable def gain (N m : ℕ) (a b c k t : ℝ) (l : List ((Front → ℝ) × ℝ)) (G : Front → ℝ)
    (h : Front) : ℝ :=
  (grow N m a b c k).semi t (chain (grow N m a b c k) l G) h -
    (grow N m a b c 0).semi t (chain (grow N m a b c 0) l G) h

lemma tsum_gain {N m : ℕ} {a b c k t : ℝ} {l : List ((Front → ℝ) × ℝ)} {F G : Front → ℝ}
    (h1 : Summable fun h ↦
      boxWeight N a b h * (chain (grow N m a b c k) ((F, t) :: l) G h - isUp h))
    (h0 : Summable fun h ↦
      boxWeight N a b h * (chain (grow N m a b c 0) ((F, t) :: l) G h - isUp h)) :
    (Summable fun h ↦ boxWeight N a b h * (F h * gain N m a b c k t l G h)) ∧
      ∑' h, boxWeight N a b h * (F h * gain N m a b c k t l G h) =
        boxJ N a b (grow N m a b c k) ((F, t) :: l) G -
          boxJ N a b (grow N m a b c 0) ((F, t) :: l) G := by
  have e : (fun h ↦ boxWeight N a b h * (F h * gain N m a b c k t l G h)) = fun h ↦
      boxWeight N a b h * (chain (grow N m a b c k) ((F, t) :: l) G h - isUp h) -
        boxWeight N a b h * (chain (grow N m a b c 0) ((F, t) :: l) G h - isUp h) := by
    funext h
    change boxWeight N a b h * (F h * ((grow N m a b c k).semi t (chain (grow N m a b c k) l G) h -
        (grow N m a b c 0).semi t (chain (grow N m a b c 0) l G) h)) =
      boxWeight N a b h * (F h * (grow N m a b c k).semi t (chain (grow N m a b c k) l G) h -
          isUp h) -
        boxWeight N a b h * (F h * (grow N m a b c 0).semi t (chain (grow N m a b c 0) l G) h -
          isUp h)
    ring
  rw [e]
  exact ⟨h1.sub h0, h1.tsum_sub h0⟩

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

/-! ### The comparison -/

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

/-- The case of an increasing test function of the start. -/
lemma small_of_isTest (hK : KeepsRising) (hT : TestRises) (hC : Converges) (hS : CornerSqueeze)
    (hE : ExclusionsAgree) {m : ℕ} {a b c k τ : ℝ} {S : Type} [Fintype S] [Nonempty S]
    {y : S → ℝ} {l : List (((S → ℝ) → ℝ) × ℝ)} {Ψ : (S → ℝ) → ℝ} (hab : a ≠ b) (hc : 0 ≤ c)
    (hk : 0 ≤ k) (hτ : 0 < τ)
    (hl : ∀ p ∈ l, IsTest p.1 ∧ 0 < p.2) (hΨ : IsTest Ψ) {F : (S → ℝ) → ℝ} (hF : IsTest F) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ₀ : ℝ, ∀ ρ ≥ ρ₀, 0 < ρ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (Summable fun h ↦ boxWeight N (a / ρ) (b / ρ) h * (onFront (place y ρ) ρ 0 F h *
        gain N m (a / ρ) (b / ρ) c k (τ * ρ ^ 3) (onFronts (place y ρ) ρ τ l)
          (atEnd (place y ρ) ρ τ l Ψ) h)) ∧
      |∑' h, boxWeight N (a / ρ) (b / ρ) h * (onFront (place y ρ) ρ 0 F h *
        gain N m (a / ρ) (b / ρ) c k (τ * ρ ^ 3) (onFronts (place y ρ) ρ τ l)
          (atEnd (place y ρ) ρ τ l Ψ) h)| ≤ ε * ρ := by
  have hL : ∀ p ∈ (F, τ) :: l, IsTest p.1 ∧ 0 < p.2 := List.forall_mem_cons.2 ⟨⟨hF, hτ⟩, hl⟩
  obtain ⟨Q₀, hQ₀⟩ := onScale_onFronts hL hΨ (∑ x, |y x| + 1)
  obtain ⟨c', hc', ρ₁, h1⟩ := hS m ((F, τ) :: l).length c k (ε / 2) a b (max Q₀ 1) hc hk
    (half_pos hε) hab (le_max_right _ _)
  obtain ⟨ρ₂, h2⟩ := hE m a b c c' y ((F, τ) :: l) Ψ hab hc (hc.trans hc') hL hΨ (ε / 2)
    (half_pos hε)
  refine ⟨max (max ρ₁ ρ₂) (max 1 (4 * (|a| + |b|))), fun ρ hρ ↦ ?_⟩
  have g1 : ρ₁ ≤ ρ := ((le_max_left _ _).trans (le_max_left _ _)).trans hρ
  have g2 : ρ₂ ≤ ρ := ((le_max_right _ _).trans (le_max_left _ _)).trans hρ
  have g3 : 1 ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hρ
  have g4 : 4 * (|a| + |b|) ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hρ
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨N₁, h1⟩ := h1 ρ g1
  obtain ⟨N₂, h2⟩ := h2 ρ g2
  refine ⟨hρ0, max N₁ N₂, fun N hN ↦ ?_⟩
  have hsc := hQ₀ (max Q₀ 1) (le_max_left _ _) (place y ρ) ρ 0 g3 (abs_place_le y g3)
  rw [zero_mul] at hsc
  have h3 := h1 N ((le_max_left _ _).trans hN) _ _ (length_onFronts (place y ρ) ρ _ 0) hsc
  have h4 := h2 N ((le_max_right _ _).trans hN)
  have e1 : onFronts (place y ρ) ρ 0 ((F, τ) :: l) =
      (onFront (place y ρ) ρ 0 F, τ * ρ ^ 3) :: onFronts (place y ρ) ρ τ l := by
    rw [onFronts, zero_add]
  have e2 : atEnd (place y ρ) ρ 0 ((F, τ) :: l) Ψ = atEnd (place y ρ) ρ τ l Ψ := by
    rw [atEnd, zero_add]
  rw [e1, e2] at h3
  simp only [e1, e2] at h4
  obtain ⟨s1, s2, s3⟩ := slopes g3 g4
  have hr : ∀ p ∈ (onFront (place y ρ) ρ 0 F, τ * ρ ^ 3) :: onFronts (place y ρ) ρ τ l,
      0 ≤ p.2 ∧ ∃ D, Rising D p.1 := by
    rw [← e1]
    exact rising_onFronts hT (place y ρ) hρ0 hL 0
  have hG := rising_atEnd hT (place y ρ) hρ0 hΨ l τ
  obtain ⟨h5, h6⟩ := tsum_gain (summable_chain (N := N) (m := m) hK hC s1 s2 s3 hc hk hG hr)
    (summable_chain (N := N) (m := m) hK hC s1 s2 s3 hc le_rfl hG hr)
  refine ⟨h5, ?_⟩
  rw [h6]
  have h7 := mul_nonneg hε.le hρ0.le
  have h8 := (abs_le.1 h4).2
  exact abs_le.2 ⟨by linarith [h3.2], by linarith [h3.1]⟩

/-- See `WeightsAgree`.  The first four hypotheses are proved in the library; the last one,
`ExclusionsAgree`, comes from the literature. -/
theorem weightsAgree (hK : KeepsRising) (hT : TestRises) (hC : Converges) (hS : CornerSqueeze)
    (hE : ExclusionsAgree) : WeightsAgree := by
  rintro m a b c k τ S _ _ y f l Ψ hab hc hk ⟨L, hL⟩ hf hτ hl hΨ ε hε
  obtain ⟨M, F₁, F₀, hM, hF₁, hF₀, e⟩ := exists_tests_of_lipschitz hL hf
  have hε' : 0 < ε / (2 * M) := by positivity
  obtain ⟨ρ₁, h1⟩ := small_of_isTest hK hT hC hS hE hab hc hk hτ hl hΨ hF₁ hε'
  obtain ⟨ρ₀, h0⟩ := small_of_isTest hK hT hC hS hE hab hc hk hτ hl hΨ hF₀ hε'
  refine ⟨max ρ₁ ρ₀, fun ρ hρ ↦ ?_⟩
  obtain ⟨hρ0, N₁, h1⟩ := h1 ρ ((le_max_left _ _).trans hρ)
  obtain ⟨-, N₀, h0⟩ := h0 ρ ((le_max_right _ _).trans hρ)
  refine ⟨max N₁ N₀, fun N hN ↦ ?_⟩
  obtain ⟨s1, b1⟩ := h1 N ((le_max_left _ _).trans hN)
  obtain ⟨s0, b0⟩ := h0 N ((le_max_right _ _).trans hN)
  set w := boxWeight N (a / ρ) (b / ρ)
  set g := gain N m (a / ρ) (b / ρ) c k (τ * ρ ^ 3) (onFronts (place y ρ) ρ τ l)
    (atEnd (place y ρ) ρ τ l Ψ)
  have e' : ∑' h, w h * (onFront (place y ρ) ρ 0 f h * g h) =
      M * (∑' h, w h * (onFront (place y ρ) ρ 0 F₁ h * g h) -
        ∑' h, w h * (onFront (place y ρ) ρ 0 F₀ h * g h)) := by
    rw [← s1.tsum_sub s0, ← tsum_mul_left]
    refine tsum_congr fun h ↦ ?_
    have h2 : onFront (place y ρ) ρ 0 f h =
        M * (onFront (place y ρ) ρ 0 F₁ h - onFront (place y ρ) ρ 0 F₀ h) := e _
    rw [h2]
    ring
  change |∑' h, w h * (onFront (place y ρ) ρ 0 f h * g h)| ≤ ε * ρ
  rw [e', abs_mul, abs_of_pos hM]
  calc M * |∑' h, w h * (onFront (place y ρ) ρ 0 F₁ h * g h) -
        ∑' h, w h * (onFront (place y ρ) ρ 0 F₀ h * g h)|
      ≤ M * (ε / (2 * M) * ρ + ε / (2 * M) * ρ) :=
        mul_le_mul_of_nonneg_left ((abs_diff_le _ _).trans (add_le_add b1 b0)) hM.le
    _ = ε * ρ := by
        have h2 : ε / (2 * M) * (2 * M) = ε := div_mul_cancel₀ _ (by positivity)
        linear_combination ρ * h2

end GroupApproximation.Growth.Law
