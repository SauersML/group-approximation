import GroupApproximation.TwoTapes.Hotel.Counting

/-!
# Linear algebra: the low part of a quadratic form

* `exists_low`: for a linear map `T` and a number `l` there are a space `U` on which `‖T v‖ ^ 2 ≤ l ‖v‖ ^ 2`, and as many
  linear functions as the dimension of `U`, such that `l ‖v‖ ^ 2 ≤ ‖T v‖ ^ 2` where they all vanish.  These are the
  eigenvectors of `T* T` with eigenvalue at most `l`, and the coordinates in these directions;
* `exists_triple`: if `3 dim U > 2 k`, then for some `v₀, v₁, v₂` in `U`, not all `0`, two times `k` linear conditions on
  a vector that depends linearly on `(v₀, v₁, v₂)` hold.
-/

open Module (finrank)
open scoped InnerProductSpace

namespace GroupApproximation.TwoTapes.Cheap

noncomputable section

section Inner

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- In suitable axes `‖T v‖ ^ 2` is a sum of squares. -/
theorem exists_squares (T : V →ₗ[ℂ] F) :
    ∃ (e : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V) (μ : Fin (finrank ℂ V) → ℝ),
      ∀ v, ‖T v‖ ^ 2 = ∑ k, μ k * ‖⟪e k, v⟫_ℂ‖ ^ 2 := by
  have hL : (LinearMap.adjoint T ∘ₗ T).IsSymmetric := (LinearMap.isPositive_adjoint_comp_self T).isSymmetric
  obtain ⟨e, μ, hLe⟩ : ∃ (e : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V) (μ : Fin (finrank ℂ V) → ℝ),
      ∀ k, LinearMap.adjoint T (T (e k)) = (μ k : ℂ) • e k :=
    ⟨hL.eigenvectorBasis rfl, hL.eigenvalues rfl, fun k => hL.apply_eigenvectorBasis rfl k⟩
  have hinner : ∀ k v, ⟪T (e k), T v⟫_ℂ = (μ k : ℂ) * ⟪e k, v⟫_ℂ := fun k v => by
    rw [← LinearMap.adjoint_inner_left T v (T (e k)), hLe, inner_smul_left, Complex.conj_ofReal]
  refine ⟨e, μ, fun v => ?_⟩
  have h1 : ⟪T v, T v⟫_ℂ = ∑ k, ((μ k * ‖⟪e k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← LinearMap.adjoint_inner_right T v (T v), ← e.sum_inner_mul_inner v (LinearMap.adjoint T (T v))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.adjoint_inner_right, hinner, ← inner_conj_symm v (e k), Complex.ofReal_mul,
      Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  have h2 := congrArg Complex.re h1
  rw [← Complex.ofReal_sum, Complex.ofReal_re] at h2
  rw [← h2]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (T v)).symm

theorem exists_low_inner (T : V →ₗ[ℂ] F) (l : ℝ) :
    ∃ (κ : Type) (_ : Fintype κ) (U : Submodule ℂ V) (π : V →ₗ[ℂ] (κ → ℂ)), finrank ℂ U = Fintype.card κ ∧
      (∀ v ∈ U, ‖T v‖ ^ 2 ≤ l * ‖v‖ ^ 2) ∧ ∀ v, π v = 0 → l * ‖v‖ ^ 2 ≤ ‖T v‖ ^ 2 := by
  classical
  obtain ⟨e, μ, h⟩ := exists_squares T
  obtain ⟨π, hπ⟩ : ∃ π : V →ₗ[ℂ] ({k // μ k ≤ l} → ℂ), ∀ v k, π v k = ⟪e k, v⟫_ℂ :=
    ⟨{ toFun := fun v k => ⟪e k, v⟫_ℂ
       map_add' := fun v w => funext fun k => inner_add_right _ _ _
       map_smul' := fun c v => funext fun k => inner_smul_right _ _ _ }, fun _ _ => rfl⟩
  refine ⟨{k // μ k ≤ l}, inferInstance, Submodule.span ℂ (Set.range fun k : {k // μ k ≤ l} => e k), π, ?_, ?_, ?_⟩
  · exact finrank_span_eq_card (e.orthonormal.linearIndependent.comp _ Subtype.val_injective)
  · intro v hv
    have h0 : ∀ j, ¬ μ j ≤ l → ⟪e j, v⟫_ℂ = 0 := fun j hj => by
      have h1 : Submodule.span ℂ (Set.range fun k : {k // μ k ≤ l} => e k) ≤ (Submodule.span ℂ {e j})ᗮ := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        have h2 : ⟪e j, e k⟫_ℂ = 0 := e.orthonormal.2 fun h2 => hj (by rw [h2]; exact k.2)
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 h2
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (h1 hv)
    rw [h, ← e.sum_sq_norm_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : μ k ≤ l
    · exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
    · rw [h0 k hk, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
  · intro v hv
    rw [h, ← e.sum_sq_norm_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : μ k ≤ l
    · have h0 : ⟪e k, v⟫_ℂ = 0 := by
        rw [← hπ v ⟨k, hk⟩, hv]
        rfl
      rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (not_le.1 hk).le (sq_nonneg _)

end Inner

section Linear

variable {W E F : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- **The low part.**  Lengths in `W` are measured by an injective linear map `J` to a space with an inner product. -/
theorem exists_low (J : W →ₗ[ℂ] E) (hJ : Function.Injective J) (T : W →ₗ[ℂ] F) (l : ℝ) :
    ∃ (κ : Type) (_ : Fintype κ) (U : Submodule ℂ W) (π : W →ₗ[ℂ] (κ → ℂ)), finrank ℂ U = Fintype.card κ ∧
      (∀ v ∈ U, ‖T v‖ ^ 2 ≤ l * ‖J v‖ ^ 2) ∧ ∀ v, π v = 0 → l * ‖J v‖ ^ 2 ≤ ‖T v‖ ^ 2 := by
  obtain ⟨e, he⟩ : ∃ e : W ≃ₗ[ℂ] LinearMap.range J, ∀ x, ((e x : LinearMap.range J) : E) = J x :=
    ⟨LinearEquiv.ofInjective J hJ, fun _ => rfl⟩
  have he' : ∀ y : LinearMap.range J, J (e.symm y) = (y : E) := fun y => by
    rw [← he, e.apply_symm_apply]
  obtain ⟨κ, hκ, U, π, h1, h2, h3⟩ := exists_low_inner (T ∘ₗ e.symm.toLinearMap) l
  refine ⟨κ, hκ, U.map e.symm.toLinearMap, π ∘ₗ e.toLinearMap, ?_, ?_, ?_⟩
  · rw [e.symm.finrank_map_eq]
    exact h1
  · rintro v ⟨y, hy, rfl⟩
    have h4 := h2 y hy
    change ‖T (e.symm y)‖ ^ 2 ≤ l * ‖J (e.symm y)‖ ^ 2
    rw [he']
    exact h4
  · intro v hv
    have h4 : l * ‖e v‖ ^ 2 ≤ ‖T (e.symm (e v))‖ ^ 2 := h3 (e v) hv
    have h5 : ‖e v‖ = ‖J v‖ := congrArg norm (he v)
    rw [e.symm_apply_apply, h5] at h4
    exact h4

/-- Three vectors of `U` that satisfy two times `card κ` linear conditions. -/
theorem exists_triple {κ : Type} [Fintype κ] {U : Submodule ℂ W} (h : 2 * Fintype.card κ < 3 * finrank ℂ U)
    {X : Type*} [AddCommGroup X] [Module ℂ X] (Ψ : W × W × W →ₗ[ℂ] X) (p₁ p₂ : X →ₗ[ℂ] (κ → ℂ)) :
    ∃ v₀ ∈ U, ∃ v₁ ∈ U, ∃ v₂ ∈ U, ¬ (v₀ = 0 ∧ v₁ = 0 ∧ v₂ = 0) ∧
      p₁ (Ψ (v₀, v₁, v₂)) = 0 ∧ p₂ (Ψ (v₀, v₁, v₂)) = 0 := by
  obtain ⟨f, hf⟩ : ∃ f : U × U × U →ₗ[ℂ] (κ → ℂ) × (κ → ℂ), ∀ v₀ v₁ v₂ : U,
      f (v₀, v₁, v₂) = (p₁ (Ψ ((v₀ : W), (v₁ : W), (v₂ : W))), p₂ (Ψ ((v₀ : W), (v₁ : W), (v₂ : W)))) :=
    ⟨(p₁.prod p₂) ∘ₗ Ψ ∘ₗ (U.subtype.prodMap (U.subtype.prodMap U.subtype)), fun _ _ _ => rfl⟩
  have hd : finrank ℂ ((κ → ℂ) × (κ → ℂ)) < finrank ℂ (U × U × U) := by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
    omega
  obtain ⟨⟨⟨v₀, h0⟩, ⟨v₁, h1⟩, ⟨v₂, h2⟩⟩, hy, hy0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hd)
  have h3 := LinearMap.mem_ker.1 hy
  rw [hf] at h3
  refine ⟨v₀, h0, v₁, h1, v₂, h2, ?_, congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  rintro ⟨rfl, rfl, rfl⟩
  exact hy0 rfl

end Linear

end

end GroupApproximation.TwoTapes.Cheap
