import GroupApproximation.Growth.Starts.Enclose
import GroupApproximation.Growth.Starts.Order
import GroupApproximation.Growth.Starts.Reading

/-!
# From corners to every start of linear growth: proof

**Relative to `HasLimit` for one exclusion process**, that with the parameter `c₀`.  Let `Φ V` be
the mean of the test functions for the start `V` under the rule with the parameters `c` and `k`,
and `Φ₀ V` the mean under this exclusion process.

* Weighted corners: the mean of `Φ - Φ₀` over all corners is small, also under a weight that is a
  function of the start (`WeightsNear`).
* There is such a weight under which nearly all corners lie above a given start `h` and are close to
  it (`encloses`).  For them `Φ V` is at least `Φ h`, by order, and `Φ₀ V` is close to `Φ₀ h`, by
  continuity (`near_starts`).
* So `Φ h - Φ₀ h` is at most a small number.  Corners below `h` give the bound from the other side.

Continuity is used only for the exclusion process with the parameter `c₀`, where it follows from the
convergence for all starts.  About `c` and `k` one needs the order of two starts only.  So they may
change with the time (`startsAlong`), as long as the comparison of the weighted corners holds.
-/

set_option autoImplicit false

open Filter MeasureTheory Topology
open scoped NNReal

namespace GroupApproximation.Growth.Starts

open Law

/-! ### Functions of the later times do not see the additional places -/

section Places

variable {S S' : Type}

/-- The same functions, for a front that is read at more places. -/
def more (S' : Type) {S : Type} (l : List (((S → ℝ) → ℝ) × ℝ)) :
    List (((S' ⊕ S → ℝ) → ℝ) × ℝ) :=
  l.map fun p ↦ (fun z ↦ p.1 fun x ↦ z (Sum.inr x), p.2)

theorem onFront_more (y' : S' → ℝ) (y : S → ℝ) (ρ s : ℝ) (F : (S → ℝ) → ℝ) :
    onFront (place (Sum.elim y' y) ρ) ρ s (fun z ↦ F fun x ↦ z (Sum.inr x)) =
      onFront (place y ρ) ρ s F :=
  funext fun _ ↦ rfl

theorem onFronts_more (y' : S' → ℝ) (y : S → ℝ) (ρ : ℝ) (l : List (((S → ℝ) → ℝ) × ℝ)) (s : ℝ) :
    onFronts (place (Sum.elim y' y) ρ) ρ s (more S' l) = onFronts (place y ρ) ρ s l := by
  induction l generalizing s with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨F, τ⟩ := p
    change (onFront (place (Sum.elim y' y) ρ) ρ s (fun z ↦ F fun x ↦ z (Sum.inr x)), τ * ρ ^ 3) ::
        onFronts (place (Sum.elim y' y) ρ) ρ (s + τ) (more S' l) =
      (onFront (place y ρ) ρ s F, τ * ρ ^ 3) :: onFronts (place y ρ) ρ (s + τ) l
    rw [onFront_more, ih]

theorem atEnd_more (y' : S' → ℝ) (y : S → ℝ) (ρ : ℝ) (Ψ : (S → ℝ) → ℝ)
    (l : List (((S → ℝ) → ℝ) × ℝ)) (s : ℝ) :
    atEnd (place (Sum.elim y' y) ρ) ρ s (more S' l) (fun z ↦ Ψ fun x ↦ z (Sum.inr x)) =
      atEnd (place y ρ) ρ s l Ψ := by
  induction l generalizing s with
  | nil => exact onFront_more y' y ρ s Ψ
  | cons p l ih =>
    obtain ⟨F, τ⟩ := p
    exact ih (s + τ)

theorem isTest_more [Fintype S] [Fintype S'] {F : (S → ℝ) → ℝ} (hF : Law.IsTest F) :
    Law.IsTest fun z : S' ⊕ S → ℝ ↦ F fun x ↦ z (Sum.inr x) := by
  obtain ⟨L, hL⟩ := hF.lipschitz
  obtain ⟨K, h1, h0⟩ := hF.ends
  refine ⟨fun z z' h ↦ hF.mono fun x ↦ h (Sum.inr x), fun z ↦ hF.nonneg _, fun z ↦ hF.le_one _,
    ⟨L, ?_⟩, ⟨K, fun z h ↦ h1 _ fun x ↦ h _, fun z h ↦ h0 _ fun x ↦ h _⟩⟩
  have h2 : LipschitzWith 1 fun (z : S' ⊕ S → ℝ) (x : S) ↦ z (Sum.inr x) :=
    LipschitzWith.mk_one fun z z' ↦
      (dist_pi_le_iff dist_nonneg).2 fun x ↦ dist_le_pi_dist z z' (Sum.inr x)
  have h3 := hL.comp h2
  rw [mul_one] at h3
  exact h3

theorem tests_more [Fintype S] [Fintype S'] {l : List (((S → ℝ) → ℝ) × ℝ)}
    (hl : ∀ p ∈ l, Law.IsTest p.1 ∧ 0 < p.2) : ∀ p ∈ more S' l, Law.IsTest p.1 ∧ 0 < p.2 := by
  intro p hp
  obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
  exact ⟨isTest_more (hl p' hp').1, (hl p' hp').2⟩

end Places

/-! ### The functions read finitely many sites -/

section Sites

variable {S : Type}

theorem onFront_congr {site : S → ℤ} (ρ s : ℝ) (F : (S → ℝ) → ℝ) {h g : Front}
    (e : ∀ x, h (site x) = g (site x)) : onFront site ρ s F h = onFront site ρ s F g := by
  unfold onFront
  exact congrArg F (funext fun x ↦ by rw [e x])

theorem reads_sites (site : S → ℤ) (ρ : ℝ) (Ψ : (S → ℝ) → ℝ) (l : List (((S → ℝ) → ℝ) × ℝ))
    (s : ℝ) : ∀ F ∈ atEnd site ρ s l Ψ :: (onFronts site ρ s l).map Prod.fst, ∀ h g : Front,
      (∀ x, h (site x) = g (site x)) → F h = F g := by
  induction l generalizing s with
  | nil =>
    intro F hF h g e
    have h1 : F = onFront site ρ s Ψ := List.mem_singleton.1 hF
    rw [h1]
    exact onFront_congr ρ s Ψ e
  | cons p l ih =>
    obtain ⟨Φ, τ⟩ := p
    intro F hF h g e
    have hF' : F ∈ atEnd site ρ (s + τ) l Ψ :: onFront site ρ s Φ ::
        (onFronts site ρ (s + τ) l).map Prod.fst := hF
    rcases List.mem_cons.1 hF' with h1 | h1
    · exact ih (s + τ) F (List.mem_cons.2 (Or.inl h1)) h g e
    · rcases List.mem_cons.1 h1 with h2 | h2
      · have h3 : F = onFront site ρ s Φ := h2
        rw [h3]
        exact onFront_congr ρ s Φ e
      · exact ih (s + τ) F (List.mem_cons.2 (Or.inr h2)) h g e

theorem exists_time {Z : Type*} (l : List (Z × ℝ)) : ∃ t : ℝ, ∀ p ∈ l, p.2 ≤ t := by
  induction l with
  | nil => exact ⟨0, fun p hp ↦ absurd hp List.not_mem_nil⟩
  | cons p l ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨max p.2 t, fun q hq ↦ ?_⟩
    rcases List.mem_cons.1 hq with h1 | h1
    · rw [h1]
      exact le_max_left _ _
    · exact (ht q h1).trans (le_max_right _ _)

variable [Fintype S] [Nonempty S]

/-- **The box and the line**, for the mean after the time `τ * ρ ^ 3`: in a large box it is close to
the mean along any process on the line, for all starts at once. -/
theorem box_near (hT : TestRises) (hB : BoxesFollow.{0}) (m : ℕ) {c k : ℝ} (hc : 0 ≤ c)
    (hk : 0 ≤ k) (y : S → ℝ) {τ : ℝ} (hτ : 0 < τ) {l : List (((S → ℝ) → ℝ) × ℝ)}
    (hl : ∀ p ∈ l, Law.IsTest p.1 ∧ 0 < p.2) {Ψ : (S → ℝ) → ℝ} (hΨ : Law.IsTest Ψ) {ρ : ℝ}
    (hρ : 0 < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (a b : ℝ) (V : Front) (Ω : Type) (_ : MeasurableSpace Ω)
      (P : Measure Ω) (X : ℝ≥0 → Ω → Front), GrowsFrom P m c k V X →
        |(grow N m a b c k).semi (τ * ρ ^ 3) (chain (grow N m a b c k)
            (onFronts (place y ρ) ρ τ l) (atEnd (place y ρ) ρ τ l Ψ)) V -
          pathMean P X y ρ τ l Ψ| ≤ ε := by
  obtain ⟨G, hG⟩ : ∃ G, G = atEnd (place y ρ) ρ τ l Ψ := ⟨_, rfl⟩
  obtain ⟨l', hl'⟩ : ∃ l', l' = onFronts (place y ρ) ρ τ l := ⟨_, rfl⟩
  have hτρ : 0 ≤ τ * ρ ^ 3 := by positivity
  obtain ⟨t₀, ht₀⟩ := exists_time ((fun _ : Front ↦ (1 : ℝ), τ * ρ ^ 3) :: l')
  obtain ⟨N₀, hN₀⟩ := hB m c k ε t₀ (l'.length + 1) (Finset.univ.image (place y ρ)) hc hk hε
  have hr := rising_onFronts hT (place y ρ) hρ hl τ
  obtain ⟨D, hD⟩ := rising_atEnd hT (place y ρ) hρ hΨ l τ
  have hsite := reads_sites (place y ρ) ρ Ψ l τ
  rw [← hl'] at hr
  rw [← hG] at hD
  rw [← hG, ← hl'] at hsite
  filter_upwards [eventually_ge_atTop N₀] with N hN a b V Ω _ P X hX
  have h1 := hN₀ N hN a b V ((fun _ : Front ↦ (1 : ℝ), τ * ρ ^ 3) :: l') G Ω _ P X hX
    (List.length_cons) ?_ ?_
  · have e1 : chain (grow N m a b c k) ((fun _ : Front ↦ (1 : ℝ), τ * ρ ^ 3) :: l') G V =
        (grow N m a b c k).semi (τ * ρ ^ 3) (chain (grow N m a b c k) l' G) V := one_mul _
    have e2 : ∫ ω, lineChain X 0 ((fun _ : Front ↦ (1 : ℝ), τ * ρ ^ 3) :: l') G ω ∂P =
        pathMean P X y ρ τ l Ψ := by
      unfold pathMean
      rw [← hG, ← hl']
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      change 1 * lineChain X (0 + τ * ρ ^ 3) l' G ω = lineChain X (τ * ρ ^ 3) l' G ω
      rw [one_mul, zero_add]
    rw [e1, e2] at h1
    rw [← hG, ← hl']
    exact h1
  · intro F hF
    have h2 : F = (fun _ ↦ 1) ∨ F ∈ G :: l'.map Prod.fst := by
      rcases List.mem_cons.1 hF with h3 | h3
      · exact Or.inr (List.mem_cons.2 (Or.inl h3))
      · rcases List.mem_cons.1 h3 with h4 | h4
        · exact Or.inl h4
        · exact Or.inr (List.mem_cons.2 (Or.inr h4))
    rcases h2 with h2 | h2
    · rw [h2]
      exact ⟨fun _ ↦ by rw [abs_one], fun _ _ _ ↦ rfl⟩
    · refine ⟨fun g ↦ ?_, fun g g' e ↦ hsite F h2 g g' fun x ↦
        e _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))⟩
      have h3 : ∃ D, Rising D F := by
        rcases List.mem_cons.1 h2 with h4 | h4
        · rw [h4]
          exact ⟨D, hD⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h4
          exact (hr p hp).2
      obtain ⟨D', hD'⟩ := h3
      rw [abs_of_nonneg (hD'.nonneg g)]
      exact hD'.le_one g
  · intro g hg
    refine ⟨?_, ht₀ g hg⟩
    rcases List.mem_cons.1 hg with h2 | h2
    · rw [h2]
      exact hτρ
    · exact (hr g h2).1

end Sites

/-! ### Weights in the start, for two rules one after the other -/

/-- `Law.WeightsAgree` is the case `c₀ = c`. -/
theorem weightsNear_of (hW : WeightsAgree) {c k : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k) :
    WeightsNear c k c := by
  intro m a b τ S _ _ y f l Ψ hab hL hf hτ hl hΨ
  exact hW m a b c k τ y f l Ψ hab hc hk hL hf hτ hl hΨ

/-- A Lipschitz function of the start with compact support has a finite sum over all corners. -/
theorem summable_weight (hT : TestRises) (hC : Converges) {S : Type} [Fintype S] [Nonempty S]
    (y : S → ℝ) {f : (S → ℝ) → ℝ} (hL : ∃ L : ℝ≥0, LipschitzWith L f) (hf : HasCompactSupport f)
    {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) {a b : ℝ} (hab : |a - b| ≤ 1 / 2) :
    Summable fun h ↦ boxWeight N a b h * |onFront (place y ρ) ρ 0 f h| := by
  obtain ⟨L, hL⟩ := hL
  obtain ⟨M, F₁, F₀, -, hF₁, hF₀, e⟩ := exists_tests_of_lipschitz hL hf
  obtain ⟨D₁, hD₁⟩ := rising_onFront hT (show Law.IsTest F₁ from hF₁) (place y ρ) hρ 0
  obtain ⟨D₀, hD₀⟩ := rising_onFront hT (show Law.IsTest F₀ from hF₀) (place y ρ) hρ 0
  have g := ((hC N a b D₁ _ hab hD₁).add (hC N a b D₀ _ hab hD₀)).mul_left |M|
  refine Summable.of_nonneg_of_le (fun h ↦ mul_nonneg (weight_nonneg N a b h) (abs_nonneg _))
    (fun h ↦ ?_) g
  have e' : onFront (place y ρ) ρ 0 f h =
      M * (onFront (place y ρ) ρ 0 F₁ h - onFront (place y ρ) ρ 0 F₀ h) := e _
  have h1 : |onFront (place y ρ) ρ 0 F₁ h - onFront (place y ρ) ρ 0 F₀ h| ≤
      |onFront (place y ρ) ρ 0 F₁ h - isUp h| + |onFront (place y ρ) ρ 0 F₀ h - isUp h| := by
    have h3 := abs_add_le (onFront (place y ρ) ρ 0 F₁ h - isUp h)
      (isUp h - onFront (place y ρ) ρ 0 F₀ h)
    rwa [sub_add_sub_cancel, abs_sub_comm (isUp h)] at h3
  have h2 := mul_le_mul_of_nonneg_left h1
    (mul_nonneg (abs_nonneg M) (weight_nonneg N a b h))
  rw [e', abs_mul]
  linarith

/-- **From one exclusion process to another one.** -/
theorem WeightsNear.trans (hK : KeepsRising) (hT : TestRises) (hC : Converges) {c k c₁ c₀ : ℝ}
    (hc : 0 ≤ c) (hk : 0 ≤ k) (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀) (h : WeightsNear c k c₁)
    (h' : WeightsNear c₁ 0 c₀) : WeightsNear c k c₀ := by
  intro m a b τ S _ _ y f l Ψ hab hL hf hτ hl hΨ ε hε
  obtain ⟨ρ₁, h1⟩ := h m a b τ y f l Ψ hab hL hf hτ hl hΨ (ε / 2) (half_pos hε)
  obtain ⟨ρ₀, h0⟩ := h' m a b τ y f l Ψ hab hL hf hτ hl hΨ (ε / 2) (half_pos hε)
  refine ⟨max (max ρ₁ ρ₀) (max 1 (4 * (|a| + |b|))), fun ρ hρ ↦ ?_⟩
  have r1 : 1 ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hρ
  have r2 : 4 * (|a| + |b|) ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hρ
  have hρ0 : 0 < ρ := by linarith
  have hτρ : 0 ≤ τ * ρ ^ 3 := by positivity
  obtain ⟨N₁, h1⟩ := h1 ρ (((le_max_left _ _).trans (le_max_left _ _)).trans hρ)
  obtain ⟨N₀, h0⟩ := h0 ρ (((le_max_right _ _).trans (le_max_left _ _)).trans hρ)
  refine ⟨max N₁ N₀, fun N hN ↦ ?_⟩
  have h1 := h1 N ((le_max_left _ _).trans hN)
  have h0 := h0 N ((le_max_right _ _).trans hN)
  obtain ⟨ha, hb, hd⟩ := slopes r1 r2
  have hr := rising_onFronts hT (place y ρ) hρ0 hl τ
  have hG := rising_atEnd hT (place y ρ) hρ0 hΨ l τ
  have hs := summable_weight hT hC y hL hf hρ0 N hd
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ → Front → ℝ, Φ = fun c k ↦
      (grow N m (a / ρ) (b / ρ) c k).semi (τ * ρ ^ 3) (chain (grow N m (a / ρ) (b / ρ) c k)
        (onFronts (place y ρ) ρ τ l) (atEnd (place y ρ) ρ τ l Ψ)) := ⟨_, rfl⟩
  have hΦ01 : ∀ c k : ℝ, 0 ≤ c → 0 ≤ k → ∀ V, 0 ≤ Φ c k V ∧ Φ c k V ≤ 1 := by
    intro c k hc hk V
    obtain ⟨D, hD⟩ := rising_semi_chain (N := N) (m := m) hK ha hb hc hk hG hr hτρ
    rw [hΦ]
    exact ⟨hD.nonneg V, hD.le_one V⟩
  have hsum : ∀ c k c' k' : ℝ, 0 ≤ c → 0 ≤ k → 0 ≤ c' → 0 ≤ k' → Summable fun V ↦
      boxWeight N (a / ρ) (b / ρ) V * (onFront (place y ρ) ρ 0 f V * (Φ c k V - Φ c' k' V)) := by
    intro c k c' k' hc hk hc' hk'
    refine Summable.of_norm_bounded hs fun V ↦ ?_
    have h2 := hΦ01 c k hc hk V
    have h3 := hΦ01 c' k' hc' hk' V
    have h4 : |Φ c k V - Φ c' k' V| ≤ 1 :=
      abs_le.2 ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (weight_nonneg N _ _ V)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) h4)
      (weight_nonneg N _ _ V)
  have e1 : |∑' V, boxWeight N (a / ρ) (b / ρ) V *
      (onFront (place y ρ) ρ 0 f V * (Φ c k V - Φ c₁ 0 V))| ≤ ε / 2 * ρ := by
    rw [hΦ]
    exact h1
  have e0 : |∑' V, boxWeight N (a / ρ) (b / ρ) V *
      (onFront (place y ρ) ρ 0 f V * (Φ c₁ 0 V - Φ c₀ 0 V))| ≤ ε / 2 * ρ := by
    rw [hΦ]
    exact h0
  have e2 : ∑' V, boxWeight N (a / ρ) (b / ρ) V *
      (onFront (place y ρ) ρ 0 f V * (Φ c k V - Φ c₀ 0 V)) =
        ∑' V, boxWeight N (a / ρ) (b / ρ) V *
          (onFront (place y ρ) ρ 0 f V * (Φ c k V - Φ c₁ 0 V)) +
        ∑' V, boxWeight N (a / ρ) (b / ρ) V *
          (onFront (place y ρ) ρ 0 f V * (Φ c₁ 0 V - Φ c₀ 0 V)) := by
    rw [← (hsum c k c₁ 0 hc hk hc₁ le_rfl).tsum_add (hsum c₁ 0 c₀ 0 hc₁ le_rfl hc₀ le_rfl)]
    exact tsum_congr fun V ↦ by ring
  have e3 : |∑' V, boxWeight N (a / ρ) (b / ρ) V *
      (onFront (place y ρ) ρ 0 f V * (Φ c k V - Φ c₀ 0 V))| ≤ ε * ρ := by
    rw [e2]
    exact (abs_add_le _ _).trans (by linarith)
  rw [hΦ] at e3
  exact e3

/-! ### The theorem -/

/-- **Every start of linear growth, against one exclusion process.**  The only thing that is used
about limits is that the exclusion process with the parameter `c₀` has one from every start of
linear growth (`H`).  This is a theorem of the literature and is not proved here.  The parameters
`c j` and `k j` may change with the time `T j`. -/
theorem startsAlong (hK : KeepsRising) (hT : TestRises) (hL : LineExists) (hB : BoxesFollow.{0})
    {T c k : ℕ → ℝ} {c₀ : ℝ} (hc : ∀ j, 0 ≤ c j) (hk : ∀ j, 0 ≤ k j) (hc₀ : 0 ≤ c₀)
    (hW : WeightsAlong T c k c₀)
    {limit : C(ℝ, ℝ) → (n : ℕ) → (Fin n → ℝ × ℝ) → ProbabilityMeasure (Fin n → ℝ)}
    (H : HasLimit 0 {(c₀, 0)} limit) : StartsAlong T c k c₀ := by
  classical
  intro m f h hconv S _ _ y τ l Ψ hτ hl hΨ Ω Ω' _ _ P P' X X' hX hX'
  have key : ∀ (s : Bool) (e : ℝ), 0 < e → ∀ᶠ j in atTop,
      sgn s * (pathMean (P j) (X j) y (scale (T j)) τ l Ψ -
        pathMean (P' j) (X' j) y (scale (T j)) τ l Ψ) ≤ 8 * e := by
    intro s e he
    obtain ⟨A, hA, hfA, hnear⟩ := near_of_converge hconv
    obtain ⟨A', hEnc⟩ := encloses A hA
    obtain ⟨d, hd, B, hcont⟩ := near_starts H y hΨ hl hτ m hconv (le_max_right A' 0) he
    obtain ⟨S', _, _, y', g, δ, B', p, hgL, hgc, hg0, hδ, hp, hfin⟩ :=
      hEnc (turned f) (continuous_turned f) hfA s d B e hd he y
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -(sgn s * (A + 1)) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = sgn s * (A + 1) := ⟨_, rfl⟩
    have hab : a ≠ b := by
      rw [ha, hb]
      cases s
      · rw [sgn_false]
        intro h1
        linarith
      · rw [sgn_true]
        intro h1
        linarith
    have hw₀ := hW m a b τ (Sum.elim y' y) g (more S' l)
      (fun z ↦ Ψ fun x ↦ z (Sum.inr x)) hab hgL hgc hτ (tests_more hl) (isTest_more hΨ)
      (e * p) (mul_pos he hp)
    have hlim := tendsto_scale hconv.times
    filter_upwards [hlim.eventually hfin, hw₀, hlim.eventually_ge_atTop 1,
      hlim.eventually_ge_atTop (4 * (|a| + |b|)), hnear δ hδ B', hcont] with j h1 h2 h3 h4 h5 h6
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = scale (T j) := ⟨_, rfl⟩
    rw [← hρ] at h1 h2 h3 h4 h5 h6 ⊢
    have hρ0 : 0 < ρ := by linarith
    have hτρ : 0 ≤ τ * ρ ^ 3 := by positivity
    obtain ⟨N₁, hN₁⟩ := h2
    obtain ⟨ha1, hb1, -⟩ := slopes h3 h4
    have hsites : ∀ᶠ N : ℕ in atTop, ∀ x, |place y ρ x| ≤ (N : ℤ) :=
      eventually_all.2 fun x ↦ (eventually_ge_atTop (|place y ρ x|).toNat).mono fun N hN ↦ by omega
    obtain ⟨N, n1, n2, n3, n4, n5, n6⟩ := (h1.and ((eventually_ge_atTop N₁).and
      ((box_near hT hB m (hc j) (hk j) y hτ hl hΨ hρ0 he).and
        ((box_near hT hB m hc₀ le_rfl y hτ hl hΨ hρ0 he).and
          (hsites.and (eventually_gt_atTop 0)))))).exists
    -- the two means as functions of the start
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ → Front → ℝ, Φ = fun c k ↦
        (grow N m (a / ρ) (b / ρ) c k).semi (τ * ρ ^ 3) (chain (grow N m (a / ρ) (b / ρ) c k)
          (onFronts (place y ρ) ρ τ l) (atEnd (place y ρ) ρ τ l Ψ)) := ⟨_, rfl⟩
    have hr := rising_onFronts hT (place y ρ) hρ0 hl τ
    have hr' := rising_atEnd hT (place y ρ) hρ0 hΨ l τ
    have hΦ01 : ∀ c k : ℝ, 0 ≤ c → 0 ≤ k → ∀ V, 0 ≤ Φ c k V ∧ Φ c k V ≤ 1 := by
      intro c k hc hk V
      obtain ⟨D, hD⟩ := rising_semi_chain (N := N) (m := m) hK ha1 hb1 hc hk hr' hr hτρ
      rw [hΦ]
      exact ⟨hD.nonneg V, hD.le_one V⟩
    have hΦle : ∀ V V' : Front, (∀ x : ℤ, |x| ≤ N → V x ≤ V' x) →
        Φ (c j) (k j) V ≤ Φ (c j) (k j) V' := by
      intro V V' hV
      rw [hΦ]
      refine semi_chain_le hK n6 ha1 hb1 (hc j) (hk j) hr' hr (fun F hF h g e ↦ ?_) hτρ hV
      refine reads_sites (place y ρ) ρ Ψ l τ F hF h g fun x ↦ ?_
      obtain ⟨h7, h8⟩ := abs_le.1 (n5 x)
      exact e _ h7 h8
    have m1 : |Φ (c j) (k j) (h j) - pathMean (P j) (X j) y ρ τ l Ψ| ≤ e := by
      rw [hΦ]
      exact n3 _ _ (h j) (Ω j) _ (P j) (X j) (hX j)
    have m0 : |Φ c₀ 0 (h j) - pathMean (P' j) (X' j) y ρ τ l Ψ| ≤ e := by
      rw [hΦ]
      exact n4 _ _ (h j) (Ω' j) _ (P' j) (X' j) (hX' j)
    -- corners that stand for the start
    have hstand : ∀ V, StandsFor s N A' d B ρ (h j) V →
        sgn s * (Φ (c j) (k j) (h j) - Φ c₀ 0 (h j)) - 3 * e ≤
          sgn s * (Φ (c j) (k j) V - Φ c₀ 0 V) := by
      intro V hV
      have h7 : sgn s * Φ (c j) (k j) (h j) ≤ sgn s * Φ (c j) (k j) V := by
        have h8 := hV.order
        cases s
        · rw [sgn_false, neg_one_mul, neg_one_mul, neg_le_neg_iff]
          refine hΦle V (h j) fun x hx ↦ ?_
          have h9 := h8 x hx
          rw [sgn_false, neg_one_mul, neg_one_mul, neg_le_neg_iff] at h9
          exact_mod_cast h9
        · rw [sgn_true, one_mul, one_mul]
          refine hΦle (h j) V fun x hx ↦ ?_
          have h9 := h8 x hx
          rw [sgn_true, one_mul, one_mul] at h9
          exact_mod_cast h9
      obtain ⟨Ωv, iv, Pv, Xv, hXv⟩ := hL m c₀ 0 V hc₀ le_rfl
      have h8 : |Φ c₀ 0 V - pathMean Pv Xv y ρ τ l Ψ| ≤ e := by
        rw [hΦ]
        exact n4 _ _ V Ωv iv Pv Xv hXv
      have h9 : |pathMean Pv Xv y ρ τ l Ψ - pathMean (P' j) (X' j) y ρ τ l Ψ| ≤ e := by
        refine h6 V hV.near (fun x ↦ (hV.growth x).trans ?_) Ωv (Ω' j) iv _ Pv (P' j) Xv (X' j)
          hXv (hX' j)
        have h10 : 0 ≤ ρ * (1 + |(x : ℝ)| / ρ ^ 2) := by positivity
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left A' 0) h10
      have h10 := abs_le.1 h8
      have h11 := abs_le.1 h9
      have h12 := abs_le.1 m0
      have h13 : |sgn s * (Φ c₀ 0 V - Φ c₀ 0 (h j))| ≤ 3 * e := by
        rw [abs_sgn_mul]
        exact abs_le.2 ⟨by linarith [h10.1, h11.1, h12.2], by linarith [h10.2, h11.2, h12.1]⟩
      have h14 := (abs_le.1 h13).2
      linarith
    -- the weight
    obtain ⟨w, hw⟩ : ∃ w : Front → ℝ, w = fun V ↦ boxWeight N (a / ρ) (b / ρ) V *
        onFront (place (Sum.elim y' y) ρ) ρ 0 g V := ⟨_, rfl⟩
    have hwV : ∀ V, w V = boxWeight N (a / ρ) (b / ρ) V *
        onFront (place (Sum.elim y' y) ρ) ρ 0 g V := fun V ↦ by rw [hw]
    have hw0 : ∀ V, 0 ≤ w V := fun V ↦ by
      rw [hwV]
      exact mul_nonneg (weight_nonneg N _ _ V) (hg0 _)
    rw [ha, hb] at hw
    have hwV' : ∀ V, w V = boxWeight N (-(sgn s * (A + 1)) / ρ) (sgn s * (A + 1) / ρ) V *
        onFront (place (Sum.elim y' y) ρ) ρ 0 g V := fun V ↦ by rw [hw]
    have q1 : Summable w := by
      rw [hw]
      exact (n1 (h j) h5).1
    have q2 : p * ρ ≤ ∑' V, w V := by
      rw [hw]
      exact (n1 (h j) h5).2.1
    have q3 : ∑' V, w V * (if ¬ StandsFor s N A' d B ρ (h j) V then 1 else 0) ≤
        e * ∑' V, w V := by
      have h7 := (n1 (h j) h5).2.2
      have h8 : ∑' V, w V * (if ¬ StandsFor s N A' d B ρ (h j) V then (1 : ℝ) else 0) =
          ∑' V, boxWeight N (-(sgn s * (A + 1)) / ρ) (sgn s * (A + 1) / ρ) V *
            (onFront (place (Sum.elim y' y) ρ) ρ 0 g V *
              if StandsFor s N A' d B ρ (h j) V then 0 else 1) := by
        refine tsum_congr fun V ↦ ?_
        rw [hwV']
        by_cases hV : StandsFor s N A' d B ρ (h j) V
        · rw [if_pos hV, if_neg (not_not.2 hV), mul_zero, mul_zero, mul_zero]
        · rw [if_neg hV, if_pos hV, mul_one, mul_one]
      rw [h8, hw]
      exact h7
    have q4 : ∑' V, w V * (sgn s * (Φ (c j) (k j) V - Φ c₀ 0 V)) ≤ e * ∑' V, w V := by
      have h7 := hN₁ N n2
      rw [onFronts_more y' y ρ l τ, atEnd_more y' y ρ Ψ l τ] at h7
      have h8 : ∑' V, w V * (sgn s * (Φ (c j) (k j) V - Φ c₀ 0 V)) =
          sgn s * ∑' V, boxWeight N (a / ρ) (b / ρ) V *
            (onFront (place (Sum.elim y' y) ρ) ρ 0 g V * (Φ (c j) (k j) V - Φ c₀ 0 V)) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun V ↦ ?_
        rw [hwV]
        ring
      rw [h8]
      refine (le_abs_self _).trans ?_
      rw [abs_sgn_mul, hΦ]
      refine h7.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left q2 he.le
    have h7 := le_of_weight (bad := fun V ↦ ¬ StandsFor s N A' d B ρ (h j) V)
      (u := fun V ↦ sgn s * (Φ (c j) (k j) V - Φ c₀ 0 V))
      (u₀ := sgn s * (Φ (c j) (k j) (h j) - Φ c₀ 0 (h j)))
      (r := 3 * e) (e := e) (M := e) hw0 q1 (fun V ↦ ?_) ?_ (by linarith)
      (fun V hV ↦ hstand V (not_not.1 hV)) q3 q4 ((mul_pos hp hρ0).trans_le q2)
    · have h8 : |sgn s * ((pathMean (P j) (X j) y ρ τ l Ψ - pathMean (P' j) (X' j) y ρ τ l Ψ) -
          (Φ (c j) (k j) (h j) - Φ c₀ 0 (h j)))| ≤ 2 * e := by
        rw [abs_sgn_mul]
        have h9 := abs_le.1 m1
        have h10 := abs_le.1 m0
        exact abs_le.2 ⟨by linarith [h9.2, h10.1], by linarith [h9.1, h10.2]⟩
      have h9 := (abs_le.1 h8).2
      linarith
    · rw [abs_sgn_mul]
      have h8 := hΦ01 (c j) (k j) (hc j) (hk j) V
      have h9 := hΦ01 c₀ 0 hc₀ le_rfl V
      exact abs_le.2 ⟨by linarith [h8.1, h9.2], by linarith [h8.2, h9.1]⟩
    · refine (le_abs_self _).trans ?_
      rw [abs_sgn_mul]
      have h8 := hΦ01 (c j) (k j) (hc j) (hk j) (h j)
      have h9 := hΦ01 c₀ 0 hc₀ le_rfl (h j)
      exact abs_le.2 ⟨by linarith [h8.1, h9.2], by linarith [h8.2, h9.1]⟩
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [key true (ε / 16) (by positivity), key false (ε / 16) (by positivity)]
    with j h1 h2
  rw [sgn_true, one_mul] at h1
  rw [sgn_false, neg_one_mul] at h2
  rw [Real.dist_eq, sub_zero]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- At the scales of times that tend to infinity, fixed parameters are a special case. -/
theorem weightsAlong_of_near {c k c₀ : ℝ} (hW : WeightsNear c k c₀) {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) : WeightsAlong T (fun _ ↦ c) (fun _ ↦ k) c₀ := by
  intro m a b τ S _ _ y f l Ψ hab hL hf hτ hl hΨ ε hε
  obtain ⟨ρ₀, h⟩ := hW m a b τ y f l Ψ hab hL hf hτ hl hΨ ε hε
  exact ((tendsto_scale hT).eventually_ge_atTop ρ₀).mono fun j hj ↦ h (scale (T j)) hj

/-- **Every start of linear growth, against one exclusion process**, for fixed parameters `c` and
`k`: see `startsAlong`. -/
theorem startsNear (hK : KeepsRising) (hT : TestRises) (hL : LineExists) (hB : BoxesFollow.{0})
    {c k c₀ : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k) (hc₀ : 0 ≤ c₀) (hW : WeightsNear c k c₀)
    {limit : C(ℝ, ℝ) → (n : ℕ) → (Fin n → ℝ × ℝ) → ProbabilityMeasure (Fin n → ℝ)}
    (H : HasLimit 0 {(c₀, 0)} limit) : StartsNear c k c₀ := fun m f _ h hconv ↦
  startsAlong hK hT hL hB (fun _ ↦ hc) (fun _ ↦ hk) hc₀ (weightsAlong_of_near hW hconv.times) H
    m f h hconv

/-- **Every start of linear growth, relative to `ExclusionLimit`**: window moves do not change the
means. -/
theorem startsAgree (hK : KeepsRising) (hT : TestRises) (hL : LineExists)
    (hB : BoxesFollow.{0}) (hW : WeightsAgree) (H : ExclusionLimit) : StartsAgree := by
  intro m c k hc hk
  have h : HasLimit 0 {(c, 0)} H.limit := fun q hq ↦ H.hasLimit q (by
    rw [Set.mem_singleton_iff.1 hq]
    exact ⟨hc, rfl⟩)
  exact startsNear hK hT hL hB hc hk hc (weightsNear_of hW hc hk) h m

end GroupApproximation.Growth.Starts
