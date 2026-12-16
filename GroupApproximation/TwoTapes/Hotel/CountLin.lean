import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Linear algebra for the counting of quiet matrices

* `exists_quiet_part_one`: if the squares `‖T b_j‖ ^ 2` over an orthonormal basis of a space of dimension `D` add
  up to at most `t D`, then `‖T v‖ ^ 2 ≤ 4 t ‖v‖ ^ 2` on a subspace of dimension more than `3 / 4 D`.  This is the
  statement about the eigenvalues of `L = T* T`: their sum is the trace, so fewer than `D / 4` exceed `4 t`;
* `exists_quiet_part`: the same for one of `n` maps `T_i` whose squares add up to at most `n t ‖v‖ ^ 2`;
* `exists_max_finrank`: among the subspaces with some property there is one of the largest dimension.
-/

open Module
open scoped InnerProductSpace

namespace GroupApproximation.TwoTapes.Hotel

noncomputable section

section Inner

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The sum of the squares over an orthonormal basis is a trace, so it does not depend on the basis. -/
theorem sum_norm_sq_eq_trace {ι : Type*} [Fintype ι] (T : V →ₗ[ℂ] F) (b : OrthonormalBasis ι ℂ V) :
    ∑ j, ‖T (b j)‖ ^ 2 = (LinearMap.trace ℂ V (LinearMap.adjoint T ∘ₗ T)).re := by
  rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (T (b j))).symm

/-- If the trace of `T* T` is at most `t D`, then `T* T` is at most `4 t` on more than `3 / 4` of the dimension. -/
theorem exists_quiet_part_one {ι : Type*} [Fintype ι] (T : V →ₗ[ℂ] F) (b : OrthonormalBasis ι ℂ V) {t : ℝ}
    (ht : 0 < t) (hV : 0 < finrank ℂ V) (h : ∑ j, ‖T (b j)‖ ^ 2 ≤ t * finrank ℂ V) :
    ∃ U : Submodule ℂ V, 3 * finrank ℂ V < 4 * finrank ℂ U ∧ ∀ v ∈ U, ‖T v‖ ^ 2 ≤ 4 * t * ‖v‖ ^ 2 := by
  classical
  have hL : (LinearMap.adjoint T ∘ₗ T).IsSymmetric := (LinearMap.isPositive_adjoint_comp_self T).isSymmetric
  -- the eigenvectors and the eigenvalues
  obtain ⟨e, μ, hLe⟩ : ∃ (e : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V) (μ : Fin (finrank ℂ V) → ℝ),
      ∀ k, LinearMap.adjoint T (T (e k)) = (μ k : ℂ) • e k :=
    ⟨hL.eigenvectorBasis rfl, hL.eigenvalues rfl, fun k => hL.apply_eigenvectorBasis rfl k⟩
  have hinner : ∀ k v, ⟪T (e k), T v⟫_ℂ = (μ k : ℂ) * ⟪e k, v⟫_ℂ := fun k v => by
    rw [← LinearMap.adjoint_inner_left T v (T (e k)), hLe, inner_smul_left, Complex.conj_ofReal]
  have hTe : ∀ k, ‖T (e k)‖ ^ 2 = μ k := fun k => by
    have h1 := hinner k (e k)
    have h2 : ⟪e k, e k⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, e.norm_eq_one]
      simp
    rw [h2, mul_one] at h1
    have h3 := congrArg Complex.re h1
    rw [Complex.ofReal_re] at h3
    rw [← h3]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (T (e k))).symm
  have hμ : ∀ k, 0 ≤ μ k := fun k => by
    rw [← hTe k]
    exact sq_nonneg _
  have hsum : ∑ k, μ k ≤ t * finrank ℂ V := by
    rw [sum_norm_sq_eq_trace T b, ← sum_norm_sq_eq_trace T e] at h
    simpa only [hTe] using h
  -- few eigenvalues are large
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin (finrank ℂ V)), ∀ k, k ∈ B ↔ 4 * t < μ k :=
    ⟨Finset.univ.filter fun k => 4 * t < μ k, fun k => by rw [Finset.mem_filter, and_iff_right (Finset.mem_univ k)]⟩
  have hcard : 4 * B.card < finrank ℂ V := by
    rcases B.eq_empty_or_nonempty with h0 | h0
    · rw [h0, Finset.card_empty, mul_zero]
      exact hV
    · have h1 : ∑ _k ∈ B, 4 * t < ∑ k ∈ B, μ k := Finset.sum_lt_sum_of_nonempty h0 fun k hk => (hB k).1 hk
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : ∑ k ∈ B, μ k ≤ ∑ k, μ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun k _ _ => hμ k
      have h3 : t * (4 * (B.card : ℝ)) < t * (finrank ℂ V : ℝ) := by linarith
      have h4 : (4 * (B.card : ℝ)) < (finrank ℂ V : ℝ) := lt_of_mul_lt_mul_left h3 ht.le
      exact_mod_cast h4
  -- the vectors orthogonal to their eigenvectors
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℂ V, W = Submodule.span ℂ ((B.image e : Finset V) : Set V) := ⟨_, rfl⟩
  have hWd : finrank ℂ W ≤ B.card := by
    rw [hW]
    exact (finrank_span_finset_le_card (R := ℂ) (B.image e)).trans Finset.card_image_le
  have hd := W.finrank_add_finrank_orthogonal
  refine ⟨Wᗮ, by omega, fun v hv => ?_⟩
  have hv0 : ∀ k ∈ B, ⟪e k, v⟫_ℂ = 0 := fun k hk => by
    refine (W.mem_orthogonal v).1 hv (e k) ?_
    rw [hW]
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem e hk))
  have hT : ‖T v‖ ^ 2 = ∑ k, μ k * ‖⟪e k, v⟫_ℂ‖ ^ 2 := by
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
  rw [hT, ← e.sum_sq_norm_inner_right v, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : k ∈ B
  · rw [hv0 k hk, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (not_lt.1 fun h1 => hk ((hB k).2 h1)) (sq_nonneg _)

/-- One of `n` maps is small on more than `3 / 4` of the dimension. -/
theorem exists_quiet_part_inner {n : ℕ} (hn : 0 < n) (T : Fin n → V →ₗ[ℂ] F) {c t : ℝ} (ht : 0 < t)
    (hc : c ≤ n * t) (hV : 0 < finrank ℂ V) (h : ∀ v, ∑ i, ‖T i v‖ ^ 2 ≤ c * ‖v‖ ^ 2) :
    ∃ (i : Fin n) (U : Submodule ℂ V), 3 * finrank ℂ V < 4 * finrank ℂ U ∧
      ∀ v ∈ U, ‖T i v‖ ^ 2 ≤ 4 * t * ‖v‖ ^ 2 := by
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (finrank ℂ V)) ℂ V) := ⟨stdOrthonormalBasis ℂ V⟩
  have h1 : ∑ i, ∑ j, ‖T i (b j)‖ ^ 2 ≤ ∑ _i : Fin n, t * (finrank ℂ V : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, ‖T i (b j)‖ ^ 2 ≤ ∑ _j : Fin (finrank ℂ V), c := Finset.sum_le_sum fun j _ => by
          have h2 := h (b j)
          rwa [b.norm_eq_one, one_pow, mul_one] at h2
      _ = (finrank ℂ V : ℝ) * c := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (finrank ℂ V : ℝ) * (n * t) := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
      _ = ∑ _i : Fin n, t * (finrank ℂ V : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le hne h1
  exact ⟨i, exists_quiet_part_one (T i) b ht hV hi⟩

end Inner

section Linear

variable {W E F : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- **Room for the quiet part.**  The same on a space `W` without a norm of its own: lengths are measured by an
injective linear map `J` to a space with an inner product. -/
theorem exists_quiet_part (J : W →ₗ[ℂ] E) (hJ : Function.Injective J) {n : ℕ} (hn : 0 < n)
    (T : Fin n → W →ₗ[ℂ] F) {c t : ℝ} (ht : 0 < t) (hc : c ≤ n * t) (hW : 0 < finrank ℂ W)
    (h : ∀ v, ∑ i, ‖T i v‖ ^ 2 ≤ c * ‖J v‖ ^ 2) :
    ∃ (i : Fin n) (U : Submodule ℂ W), 3 * finrank ℂ W < 4 * finrank ℂ U ∧
      ∀ v ∈ U, ‖T i v‖ ^ 2 ≤ 4 * t * ‖J v‖ ^ 2 := by
  obtain ⟨e, he⟩ : ∃ e : W ≃ₗ[ℂ] LinearMap.range J, ∀ x, ((e x : LinearMap.range J) : E) = J x :=
    ⟨LinearEquiv.ofInjective J hJ, fun _ => rfl⟩
  have he' : ∀ y : LinearMap.range J, J (e.symm y) = (y : E) := fun y => by
    rw [← he, e.apply_symm_apply]
  obtain ⟨i, U, h1, h2⟩ := exists_quiet_part_inner hn (fun i => T i ∘ₗ e.symm.toLinearMap) ht hc
    (by rw [← e.finrank_eq]; exact hW) (fun y => by
      have h3 := h (e.symm y)
      rw [he'] at h3
      exact h3)
  refine ⟨i, U.map e.symm.toLinearMap, ?_, ?_⟩
  · rw [e.symm.finrank_map_eq, e.finrank_eq]
    exact h1
  · rintro v ⟨y, hy, rfl⟩
    have h3 := h2 y hy
    change ‖T i (e.symm y)‖ ^ 2 ≤ 4 * t * ‖J (e.symm y)‖ ^ 2
    rw [he']
    exact h3

/-- Among the subspaces with some property there is one of the largest dimension. -/
theorem exists_max_finrank {P : Submodule ℂ W → Prop} (h : ∃ U, P U) :
    ∃ U, P U ∧ ∀ U', P U' → finrank ℂ U' ≤ finrank ℂ U := by
  have hb : BddAbove {m | ∃ U : Submodule ℂ W, P U ∧ finrank ℂ U = m} :=
    ⟨finrank ℂ W, by rintro m ⟨U, -, rfl⟩; exact U.finrank_le⟩
  obtain ⟨U₀, h₀⟩ := h
  have hne : ({m | ∃ U : Submodule ℂ W, P U ∧ finrank ℂ U = m} : Set ℕ).Nonempty :=
    ⟨finrank ℂ U₀, U₀, h₀, rfl⟩
  obtain ⟨U, hU, hm⟩ := Nat.sSup_mem hne hb
  exact ⟨U, hU, fun U' h' => (le_csSup hb ⟨U', h', rfl⟩).trans hm.ge⟩

end Linear

end

end GroupApproximation.TwoTapes.Hotel
