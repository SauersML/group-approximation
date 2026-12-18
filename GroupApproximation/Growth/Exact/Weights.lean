import GroupApproximation.Growth.Exact.Exclusions

/-!
# Two exclusion processes, with a weight in the start

In the place of the first increasing test function there is now a Lipschitz function of compact
support, of finitely many heights of the start.  With narrow weights a given start can be enclosed
by corners.  Such a function is a multiple of the difference of two increasing test functions, and
both sides are linear in it, so this follows from the comparison without a weight.

* `WeightsGrow`: both parameters may grow with `ρ`, more slowly than `ρ`.
* `WeightsMeet`: the case of two fixed parameters.
-/

set_option autoImplicit false

open Finset
open scoped NNReal

namespace GroupApproximation.Growth.Exact

open Law (onFront onFronts atEnd place Small)

/-- **A weight in the start, for parameters that may grow.**  The start is a corner with the slopes
`a / ρ` and `b / ρ`, summed over all heights, with the weight `f`.  After the time `τ` the
increasing test functions of the list `l` follow, and `Ψ` at the end.  For two exclusion processes
the means are nearly the same, if `ρ` is larger than a constant times `1 + c` and `1 + c'`. -/
def WeightsGrow : Prop :=
  ∀ (m : ℕ) (a b τ : ℝ) ⦃S : Type⦄ [Fintype S] [Nonempty S] (y : S → ℝ)
    (f : (S → ℝ) → ℝ) (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ),
    a ≠ b → (∃ L : ℝ≥0, LipschitzWith L f) → HasCompactSupport f → 0 < τ →
    (∀ p ∈ l, Law.IsTest p.1 ∧ 0 < p.2) → Law.IsTest Ψ →
    ∀ ε > 0, ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ c c' : ℝ, 0 ≤ c → 0 ≤ c' → ∀ ρ : ℝ, ρ₀ * (1 + c) ≤ ρ →
      ρ₀ * (1 + c') ≤ ρ → ∃ N₀ : ℕ, ∀ N ≥ N₀,
        |∑' h, boxWeight N (a / ρ) (b / ρ) h * (onFront (place y ρ) ρ 0 f h *
          ((grow N m (a / ρ) (b / ρ) c 0).semi (τ * ρ ^ 3)
              (chain (grow N m (a / ρ) (b / ρ) c 0) (onFronts (place y ρ) ρ τ l)
                (atEnd (place y ρ) ρ τ l Ψ)) h -
            (grow N m (a / ρ) (b / ρ) c' 0).semi (τ * ρ ^ 3)
              (chain (grow N m (a / ρ) (b / ρ) c' 0) (onFronts (place y ρ) ρ τ l)
                (atEnd (place y ρ) ρ τ l Ψ)) h))| ≤ ε * ρ

/-- **A weight in the start.**  The start is a corner with the slopes `a / ρ` and `b / ρ`, summed
over all heights, with the weight `f`.  After the time `τ` the increasing test functions of the
list `l` follow, and `Ψ` at the end.  For two exclusion processes with fixed parameters `c` and `c'`
the means are nearly the same. -/
def WeightsMeet : Prop :=
  ∀ (m : ℕ) (a b c c' τ : ℝ) ⦃S : Type⦄ [Fintype S] [Nonempty S] (y : S → ℝ)
    (f : (S → ℝ) → ℝ) (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ),
    a ≠ b → 0 ≤ c → 0 ≤ c' → (∃ L : ℝ≥0, LipschitzWith L f) → HasCompactSupport f → 0 < τ →
    (∀ p ∈ l, Law.IsTest p.1 ∧ 0 < p.2) → Law.IsTest Ψ →
    Small fun ρ N ↦ ∑' h, boxWeight N (a / ρ) (b / ρ) h * (onFront (place y ρ) ρ 0 f h *
      ((grow N m (a / ρ) (b / ρ) c 0).semi (τ * ρ ^ 3)
          (chain (grow N m (a / ρ) (b / ρ) c 0) (onFronts (place y ρ) ρ τ l)
            (atEnd (place y ρ) ρ τ l Ψ)) h -
        (grow N m (a / ρ) (b / ρ) c' 0).semi (τ * ρ ^ 3)
          (chain (grow N m (a / ρ) (b / ρ) c' 0) (onFronts (place y ρ) ρ τ l)
            (atEnd (place y ρ) ρ τ l Ψ)) h))

variable {N m : ℕ} {a b c c' t : ℝ} {F G : Front → ℝ} {l : List ((Front → ℝ) × ℝ)}

/-- The difference of the two values of `J`, as one sum. -/
theorem hasSum_meet (hC : Converges) (hr : InRange N a b c) (hr' : InRange N a b c') (ht : 0 ≤ t)
    (hF : Goes F) (hG : Goes G) (hl : ∀ p ∈ l, Goes p.1 ∧ 0 ≤ p.2) :
    HasSum (fun h ↦ boxWeight N a b h * (F h *
      ((grow N m a b c 0).semi t (chain (grow N m a b c 0) l G) h -
        (grow N m a b c' 0).semi t (chain (grow N m a b c' 0) l G) h)))
      (boxJ N a b (grow N m a b c 0) ((F, t) :: l) G -
        boxJ N a b (grow N m a b c' 0) ((F, t) :: l) G) := by
  have g1 : Goes fun h ↦ F h * (grow N m a b c 0).semi t (chain (grow N m a b c 0) l G) h :=
    hF.mul ((goes_chain hr.rate hl hG).grow hr.rate ht)
  have g2 : Goes fun h ↦ F h * (grow N m a b c' 0).semi t (chain (grow N m a b c' 0) l G) h :=
    hF.mul ((goes_chain hr'.rate hl hG).grow hr'.rate ht)
  have s1 := (g1.near' (N := N) hC hr.close).hasSum
  have s2 := (g2.near' (N := N) hC hr.close).hasSum
  refine hasSum_of_eq (fun h ↦ ?_) (s1.sub s2)
  ring

/-- See the head of the file. -/
theorem weightsGrow_of (hT : TestRises) (hC : Converges) (hG : GrowingAgree) :
    WeightsGrow := by
  intro m a b τ S _ _ y f l Ψ hab hL hf hτ hl hΨ ε hε
  obtain ⟨L, hL⟩ := hL
  obtain ⟨M, F₁, F₀, hM, hF₁, hF₀, e⟩ := Law.exists_tests_of_lipschitz hL hf
  have hε' : 0 < ε / (2 * M) := by positivity
  have hl₁ : ∀ p ∈ (F₁, τ) :: l, Law.IsTest p.1 ∧ 0 < p.2 := List.forall_mem_cons.2 ⟨⟨hF₁, hτ⟩, hl⟩
  have hl₀ : ∀ p ∈ (F₀, τ) :: l, Law.IsTest p.1 ∧ 0 < p.2 := List.forall_mem_cons.2 ⟨⟨hF₀, hτ⟩, hl⟩
  obtain ⟨ρ₁, -, h1⟩ := growing_two hG m hab y hl₁ hΨ hε'
  obtain ⟨ρ₀, -, h0⟩ := growing_two hG m hab y hl₀ hΨ hε'
  have a0 := abs_nonneg a
  have b0 := abs_nonneg b
  have d0 := abs_nonneg (a - b)
  refine ⟨max (max ρ₁ ρ₀) (1 + (|a| + |b| + 2 * |a - b|)),
    (by positivity : 0 < 1 + (|a| + |b| + 2 * |a - b|)).trans_le (le_max_right _ _),
    fun c c' hc hc' ρ hρ hρ' ↦ ?_⟩
  have up : ∀ {r c : ℝ}, r ≤ max (max ρ₁ ρ₀) (1 + (|a| + |b| + 2 * |a - b|)) → 0 ≤ c →
      max (max ρ₁ ρ₀) (1 + (|a| + |b| + 2 * |a - b|)) * (1 + c) ≤ ρ → r * (1 + c) ≤ ρ :=
    fun hr hc h ↦ (mul_le_mul_of_nonneg_right hr (by linarith)).trans h
  have g1 : ρ₁ ≤ max (max ρ₁ ρ₀) (1 + (|a| + |b| + 2 * |a - b|)) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have g0 : ρ₀ ≤ max (max ρ₁ ρ₀) (1 + (|a| + |b| + 2 * |a - b|)) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have g2 : 1 + (|a| + |b| + 2 * |a - b|) ≤ ρ := by
    have h2 := up (le_max_right _ _) hc hρ
    have h3 : 0 ≤ (1 + (|a| + |b| + 2 * |a - b|)) * c := by positivity
    linarith
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨N₁, h1⟩ := h1 c c' hc hc' ρ (up g1 hc hρ) (up g1 hc' hρ')
  obtain ⟨N₀, h0⟩ := h0 c c' hc hc' ρ (up g0 hc hρ) (up g0 hc' hρ')
  refine ⟨max N₁ N₀ + 1, fun N hN ↦ ?_⟩
  have n1 : N₁ ≤ N := (le_max_left _ _).trans ((Nat.le_succ _).trans hN)
  have n0 : N₀ ≤ N := (le_max_right _ _).trans ((Nat.le_succ _).trans hN)
  have h1 := h1 N n1
  have h0 := h0 N n0
  have hr : InRange N (a / ρ) (b / ρ) c := inRange_scale (by omega) hρ0 (by linarith) hc
  have hr' : InRange N (a / ρ) (b / ρ) c' := inRange_scale (by omega) hρ0 (by linarith) hc'
  have t0 : 0 ≤ τ * ρ ^ 3 := by positivity
  have gG : Goes (atEnd (place y ρ) ρ τ l Ψ) := Law.rising_atEnd hT _ hρ0 hΨ l τ
  have gl := goes_onFronts hT (place y ρ) hρ0 hl τ
  have e1 : ∀ F : (S → ℝ) → ℝ, onFronts (place y ρ) ρ 0 ((F, τ) :: l) =
      (onFront (place y ρ) ρ 0 F, τ * ρ ^ 3) :: onFronts (place y ρ) ρ τ l := fun F ↦ by
    rw [Law.onFronts, zero_add]
  have e2 : ∀ F : (S → ℝ) → ℝ, atEnd (place y ρ) ρ 0 ((F, τ) :: l) Ψ =
      atEnd (place y ρ) ρ τ l Ψ := fun F ↦ by
    rw [Law.atEnd, zero_add]
  rw [e1, e2] at h1 h0
  have s1 := hasSum_meet (m := m) hC hr hr' t0 (Law.rising_onFront hT hF₁ (place y ρ) hρ0 0) gG gl
  have s0 := hasSum_meet (m := m) hC hr hr' t0 (Law.rising_onFront hT hF₀ (place y ρ) hρ0 0) gG gl
  have s := (s1.sub s0).mul_left M
  have hs := hasSum_of_eq (f := fun h ↦ boxWeight N (a / ρ) (b / ρ) h *
    (onFront (place y ρ) ρ 0 f h *
      ((grow N m (a / ρ) (b / ρ) c 0).semi (τ * ρ ^ 3)
          (chain (grow N m (a / ρ) (b / ρ) c 0) (onFronts (place y ρ) ρ τ l)
            (atEnd (place y ρ) ρ τ l Ψ)) h -
        (grow N m (a / ρ) (b / ρ) c' 0).semi (τ * ρ ^ 3)
          (chain (grow N m (a / ρ) (b / ρ) c' 0) (onFronts (place y ρ) ρ τ l)
            (atEnd (place y ρ) ρ τ l Ψ)) h))) (fun h ↦ by
      have h2 : onFront (place y ρ) ρ 0 f h =
          M * (onFront (place y ρ) ρ 0 F₁ h - onFront (place y ρ) ρ 0 F₀ h) := e _
      rw [h2]
      ring) s
  rw [hs.tsum_eq, abs_mul, abs_of_pos hM]
  have h3 := (Law.abs_diff_le _ _).trans (add_le_add h1 h0)
  refine (mul_le_mul_of_nonneg_left h3 hM.le).trans (le_of_eq ?_)
  have h4 : ε / (2 * M) * (2 * M) = ε := div_mul_cancel₀ _ (by positivity)
  linear_combination ρ * h4

/-- The case of two fixed parameters. -/
theorem weightsMeet_of (hW : WeightsGrow) : WeightsMeet := by
  intro m a b c c' τ S _ _ y f l Ψ hab hc hc' hL hf hτ hl hΨ ε hε
  obtain ⟨ρ₀, -, h⟩ := hW m a b τ y f l Ψ hab hL hf hτ hl hΨ ε hε
  exact ⟨max (ρ₀ * (1 + c)) (ρ₀ * (1 + c')), fun ρ hρ ↦
    h c c' hc hc' ρ ((le_max_left _ _).trans hρ) ((le_max_right _ _).trans hρ)⟩

end GroupApproximation.Growth.Exact
