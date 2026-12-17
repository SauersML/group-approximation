import GroupApproximation.Stirring.Close.Constants

/-!
# Endless loops: the finite downward induction

Theorem 7.5 of OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet*
(24 September 2026), with weight one. The induction runs over the number of grid points that are not
pinned. The pin test in the cube is a hypothesis; it is not proved in this development.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace GroupApproximation.Stirring.Close

/-- A single point is sparse. -/
theorem sparse_singleton {d : ℕ} {Q : Type} {L : ℝ} (hL : 1 ≤ L) (site : Q → Fin d → ℤ) (q : Q) :
    Sparse L site {q} := by
  intro z h hh
  have h1 : {x : Q | x ∈ ({q} : Finset Q) ∧ ∀ k, |((site x k - z k : ℤ) : ℝ)| ≤ h}.ncard ≤ 1 := by
    calc {x : Q | x ∈ ({q} : Finset Q) ∧ ∀ k, |((site x k - z k : ℤ) : ℝ)| ≤ h}.ncard
        ≤ ({q} : Set Q).ncard :=
          Set.ncard_le_ncard (fun x hx => Finset.mem_singleton.1 hx.1) (Set.finite_singleton q)
      _ = 1 := Set.ncard_singleton q
  have h2 : (1 : ℝ) ≤ (1 + h) ^ (1 / 100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  calc (({x : Q | x ∈ ({q} : Finset Q) ∧ ∀ k, |((site x k - z k : ℤ) : ℝ)| ≤ h}.ncard : ℕ) : ℝ)
      ≤ ((1 : ℕ) : ℝ) := Nat.cast_le.2 h1
    _ = 1 := Nat.cast_one
    _ ≤ L * (1 + h) ^ (1 / 100 : ℝ) := one_le_mul_of_one_le_of_one_le hL h2

theorem PinModel.ret_nonneg {d : ℕ} (M : PinModel d) (E T : Finset M.Q) : 0 ≤ M.ret E T :=
  div_nonneg (Finset.sum_nonneg fun _ _ => measureReal_nonneg) (Nat.cast_nonneg _)

/-- The induction for one cube. If `I_p(E ∪ T)` makes the return fraction of `(E, T)` at most
`ε ≤ p`, then `I_p(E)` holds for every `E`. -/
theorem PinModel.small_of_step {d : ℕ} (M : PinModel d) {L p ε : ℝ} (hε : ε ≤ p)
    (hpin : M.PinTest)
    (hstep : ∀ E T : Finset M.Q, M.IsTest L T → Disjoint E T → M.Small L p (E ∪ T) →
      M.ret E T ≤ ε) (E : Finset M.Q) : M.Small L p E := by
  induction hk : (Finset.univ \ E).card using Nat.strong_induction_on generalizing E with
  | _ k ih =>
    intro T hT hdisj
    have hP : M.Small L p (E ∪ T) := by
      refine ih _ ?_ (E ∪ T) rfl
      rw [← hk]
      apply Finset.card_lt_card
      obtain ⟨q, hq⟩ := hT.nonempty
      have hqE : q ∉ E := fun h => Finset.disjoint_left.1 hdisj h hq
      refine (Finset.ssubset_iff_of_subset
        (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left)).2 ⟨q, ?_, ?_⟩
      · simp [hqE]
      · simp [hq]
    exact (hpin E T hT.nonempty hT.oneTime hdisj).trans
      (pow_le_pow_left₀ (M.ret_nonneg E T) ((hstep E T hT hdisj hP).trans hε) _)

/-- **Theorem 7.5** with weight one, from the pin test in the cube and the bound for the return
fraction. -/
theorem uniform_pin_estimate {d : ℕ} (hd : 3 ≤ d) : UniformPinEstimate d := by
  intro 𝒦 Cst L p₀ C c ξ R₀ hCst hL hp₀ hC hc hξ hpin hstep
  obtain ⟨p₁, hp₁, herr⟩ := small_error hd C c ξ Cst R₀ hC hc hξ hCst
  have h8 : (0 : ℝ) < 1 / 8 := by norm_num
  refine ⟨min (min p₀ p₁) (1 / 8), lt_min (lt_min hp₀ hp₁) h8,
    (min_le_right _ _).trans_lt (by norm_num), (min_le_left _ _).trans (min_le_left _ _), ?_⟩
  intro p hp hple M hM hfits
  have hpp₀ : p ≤ p₀ := hple.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hpp₁ : p ≤ p₁ := hple.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨hε, hR⟩ := herr p hp hpp₁
  have hsmall : ∀ E : Finset M.Q, M.Small L p E :=
    M.small_of_step hε (hpin M hM) fun E T hT hdisj hP =>
      hstep p hp hpp₀ hR M hM hfits E T hT hdisj hP
  refine ⟨hsmall, fun q => ?_⟩
  have htest : M.IsTest L {q} :=
    ⟨Finset.singleton_nonempty q,
      ⟨M.time q, fun x hx => by rw [Finset.mem_singleton.1 hx]⟩, sparse_singleton hL M.site q⟩
  have h := hsmall ∅ {q} htest (Finset.disjoint_empty_left _)
  simpa using h

/-- From leakage at both ends of a period to the return fraction. -/
theorem return_fraction_le : ReturnFractionBound := by
  intro Ω _ μ m r ε quad fwd rev hm hq hf hr hquad hret hfwd hrev
  have h1 : ∫ ω, (fwd ω + rev ω) / 2 ∂μ ≤ ∫ ω, quad ω ∂μ :=
    integral_mono_ae ((hf.add hr).div_const 2) hq hquad
  have h2 : ∫ ω, (fwd ω + rev ω) / 2 ∂μ = ((∫ ω, fwd ω ∂μ) + ∫ ω, rev ω ∂μ) / 2 := by
    rw [integral_div, integral_add hf hr]
  have h3 : m * (1 - ε) ≤ m * (1 - r) := by
    rw [h2] at h1
    linarith
  have h4 := le_of_mul_le_mul_left h3 hm
  linarith

end GroupApproximation.Stirring.Close
