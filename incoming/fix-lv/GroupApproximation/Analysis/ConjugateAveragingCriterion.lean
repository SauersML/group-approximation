import GroupApproximation.Analysis.PowersPingPongEstimate
import GroupApproximation.Analysis.PowersAveragingFromPowersProperty
import GroupApproximation.Analysis.PowersAveragingComposition
import GroupApproximation.Algebra.NaiveFreeProductPingPong

/-!
# Powers' averaging estimate from averaging translations

`PowersAveragingEstimate G` asks that every element of `C*_r(G)` with vanishing
canonical trace can be averaged, by the canonical unitaries of finitely many group
elements, to arbitrarily small norm.  This module proves it from a condition on
**single translations**:

> `ConjugateAveragingCriterion G`: for every finite `F ⊆ G ∖ {1}` and `ε > 0` there
> are `g₀, …, g_{n-1}` with `‖n⁻¹ ∑ᵢ λ(gᵢ f gᵢ⁻¹)‖ ≤ ε` for every `f ∈ F`.

This is the direction of Haagerup's characterization of C⋆-simplicity that the
argument needs, and it is elementary: approximate the element by a finite
combination `∑ⱼ cⱼ λ(γⱼ)`, delete the identity coefficient (it is small because
the trace vanishes), and average: `λ(g) λ(γ) λ(g)⋆ = λ(g γ g⁻¹)`, so the average of
the combination is `∑ⱼ cⱼ` times the averages of the `λ(γⱼ)`, each of norm at most
`ε`.  Averaging is a contraction, which carries the estimate from the approximant
to the element.

Then:

* `conjugateAveragingCriterion_of_pingPongConjugateProperty` — ping-pong families
  of conjugates give the criterion, through the `2/√n` estimate of
  `Analysis/PowersPingPongEstimate`;
* `powersAveragingEstimate_of_naiveFreeProductProperty` — property `P_naive`
  (`Algebra/NaiveFreeProductProperty`) gives Powers' averaging estimate, hence
  (`Analysis/PowersAveraging`, `Analysis/PowersAveragingUniqueTrace`) simplicity
  of `C*_r(G)` and uniqueness of its tracial state.

## Manuscript status

Infrastructure for `cor:regular-nonmf-algebra`; certifies no printed sentence on
its own.
-/

namespace GroupApproximation
namespace ReducedGroupCStarTrace

open GroupApproximation.GroupVonNeumann
open GroupApproximation.NaiveFreeProduct
open scoped Pointwise

universe u

noncomputable section

variable (G : Type u) [Group G]

/-- **The averaging criterion for single translations.**  For every finite
`F ⊆ G ∖ {1}` and every `ε > 0` there are `g₀, …, g_{n-1}` such that the average of
the translations by the conjugates `gᵢ f gᵢ⁻¹` has norm at most `ε`, for every
`f ∈ F` at once. -/
def ConjugateAveragingCriterion : Prop :=
  ∀ F : Finset G, (1 : G) ∉ F → ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (g : Fin n → G), 0 < n ∧
      ∀ f ∈ F, ‖(n : ℂ)⁻¹ • ∑ i : Fin n, reducedLeftRegular G (g i * f * (g i)⁻¹)‖ ≤ ε

/-- Averaging a combination of translations averages each translation. -/
theorem average_translationSum_eq_sum_smul {m : ℕ} (c : Fin m → ℂ) (γ : Fin m → G)
    {n : ℕ} (g : Fin n → G) :
    ((n : ℂ)⁻¹ • ∑ i : Fin n, reducedLeftRegular G (g i) *
        (∑ j : Fin m, c j • reducedLeftRegular G (γ j)) *
        star (reducedLeftRegular G (g i)))
      = ∑ j : Fin m, c j • ((n : ℂ)⁻¹ • ∑ i : Fin n,
          reducedLeftRegular G (g i * γ j * (g i)⁻¹)) := by
  have hterm : ∀ i : Fin n,
      reducedLeftRegular G (g i) *
          (∑ j : Fin m, c j • reducedLeftRegular G (γ j)) *
          star (reducedLeftRegular G (g i))
        = ∑ j : Fin m, c j • reducedLeftRegular G (g i * γ j * (g i)⁻¹) := by
    intro i
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, conj_reducedLeftRegular]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _

/-- A combination `∑ⱼ cⱼ xⱼ` has norm at most `δ`, if `‖xⱼ‖ ≤ δ / (∑ᵢ ‖cᵢ‖ + 1)`
wherever `cⱼ ≠ 0`. -/
theorem norm_sum_smul_le_of_forall_le_div {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] {m : ℕ} (c : Fin m → ℂ) (x : Fin m → E) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ j, c j = 0 ∨ ‖x j‖ ≤ δ / ((∑ i : Fin m, ‖c i‖) + 1)) :
    ‖∑ j : Fin m, c j • x j‖ ≤ δ := by
  have hS : 0 ≤ ∑ i : Fin m, ‖c i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hS1 : 0 < (∑ i : Fin m, ‖c i‖) + 1 := by linarith
  calc ‖∑ j : Fin m, c j • x j‖ ≤ ∑ j : Fin m, ‖c j • x j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin m, ‖c j‖ * (δ / ((∑ i : Fin m, ‖c i‖) + 1)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_smul]
        rcases h j with hc | hx
        · rw [hc, norm_zero, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ = (∑ j : Fin m, ‖c j‖) * (δ / ((∑ i : Fin m, ‖c i‖) + 1)) := by
        rw [Finset.sum_mul]
    _ ≤ δ := by
        rw [← mul_div_assoc, div_le_iff₀ hS1]
        nlinarith [hδ, hS]

/-- If the average is small on the translations by `γⱼ ≠ 1`, it is small on a
combination of the `λ(γⱼ)` without identity term. -/
theorem norm_average_translationSum_le {m : ℕ} {c : Fin m → ℂ} {γ : Fin m → G}
    (hc : ∀ j, γ j = 1 → c j = 0) {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (g : Fin n → G)
    (hsmall : ∀ j, γ j ≠ 1 →
      ‖(n : ℂ)⁻¹ • ∑ i : Fin n, reducedLeftRegular G (g i * γ j * (g i)⁻¹)‖
        ≤ δ / ((∑ i : Fin m, ‖c i‖) + 1)) :
    ‖(n : ℂ)⁻¹ • ∑ i : Fin n, reducedLeftRegular G (g i) *
        (∑ j : Fin m, c j • reducedLeftRegular G (γ j)) *
        star (reducedLeftRegular G (g i))‖ ≤ δ := by
  rw [average_translationSum_eq_sum_smul G c γ g]
  refine norm_sum_smul_le_of_forall_le_div c _ hδ fun j ↦ ?_
  by_cases hγ : γ j = 1
  · exact Or.inl (hc j hγ)
  · exact Or.inr (hsmall j hγ)

/-- **Powers' averaging estimate from the averaging criterion.** -/
theorem powersAveragingEstimate_of_conjugateAveragingCriterion
    (h : ConjugateAveragingCriterion G) : PowersAveragingEstimate G := by
  classical
  intro a hτa ε hε
  have hδ : 0 < ε / 4 := by positivity
  -- Approximate `a` by a finite combination of translations without identity term.
  obtain ⟨m, c, γ, hc, hab⟩ := exists_translationSum_norm_sub_lt G hτa hδ
  have hS : 0 < (∑ i : Fin m, ‖c i‖) + 1 :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) one_pos
  -- The criterion, at the support of the combination.
  obtain ⟨n, g, hn, hsmall⟩ :=
    h ((Finset.univ.image γ).erase 1) (Finset.notMem_erase 1 _) _ (div_pos hδ hS)
  have hest := norm_average_translationSum_le G hc hδ.le g fun j hj ↦
    hsmall (γ j) (Finset.mem_erase.mpr
      ⟨hj, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)
  -- Averaging is a contraction, which carries the estimate to `a`.
  refine ⟨n, g, hn, ?_⟩
  exact ((norm_reducedAverage_le_add G a _ hn g).trans
    (add_le_add hab.le hest)).trans (by linarith)

/-- **Ping-pong families of conjugates give the averaging criterion**: a ping-pong
family of `n` conjugates averages `λ(f)` to norm at most `2/√n`. -/
theorem conjugateAveragingCriterion_of_pingPongConjugateProperty
    (h : PingPongConjugateProperty G) : ConjugateAveragingCriterion G := by
  intro F hF ε hε
  set n : ℕ := ⌈(2 / ε) ^ 2⌉₊ + 1 with hn
  have hnpos : 0 < n := Nat.succ_pos _
  obtain ⟨g, hg⟩ := h F hF n hnpos
  refine ⟨n, g, hnpos, fun f hf ↦ ?_⟩
  refine le_trans (norm_average_reducedLeftRegular_le_of_isPingPongFamily G hnpos (hg f hf)) ?_
  have hsqrtpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hnpos)
  have h2ε : 2 / ε ≤ Real.sqrt n := by
    have h1 : (2 / ε) ^ 2 ≤ (n : ℝ) := by
      have h3 : (2 / ε) ^ 2 ≤ ((⌈(2 / ε) ^ 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
      have h4 : ((⌈(2 / ε) ^ 2⌉₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
        rw [hn]
        exact_mod_cast Nat.le_succ _
      linarith
    have h5 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h5
  rw [div_le_iff₀ hsqrtpos]
  have h6 := (div_le_iff₀ hε).mp h2ε
  linarith [h6]

/-- **Property `P_naive` gives Powers' averaging estimate.** -/
theorem powersAveragingEstimate_of_naiveFreeProductProperty
    (h : NaiveFreeProductProperty G) : PowersAveragingEstimate G :=
  powersAveragingEstimate_of_conjugateAveragingCriterion G
    (conjugateAveragingCriterion_of_pingPongConjugateProperty G
      (pingPongConjugateProperty_of_naiveFreeProductProperty h))

end

end ReducedGroupCStarTrace
end GroupApproximation

open GroupApproximation.ReducedGroupCStarTrace

#audit_axioms ConjugateAveragingCriterion
#audit_axioms powersAveragingEstimate_of_conjugateAveragingCriterion
#audit_axioms conjugateAveragingCriterion_of_pingPongConjugateProperty
#audit_axioms powersAveragingEstimate_of_naiveFreeProductProperty
