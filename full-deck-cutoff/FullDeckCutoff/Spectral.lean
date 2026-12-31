/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Eigenvectors of real symmetric matrices, and traces of exponentials

Everything is written for plain functions `X → ℝ` and the dot product.

* `IsEigenFamily A e μ`: the functions `e j` are orthonormal and `A *ᵥ e j = μ j • e j`.
* `exists_eigenFamily`: an invariant subspace of a symmetric matrix is spanned by such a family.
* `trace_exp_eq_sum`: for a family that spans everything, `trace (exp A) = ∑ j, exp (μ j)`.
* `sum_le_sum_of_mem_span`: if the family `e` lies in the span of eigenvectors `b i` with eigenvalues `ν i`,
  then `∑ j, φ (μ j) ≤ ∑ i, φ (ν i)` for every `φ ≥ 0`. This bounds the trace on a sum of invariant subspaces
  by the sum of the traces.
* `sum_exp_neg_energy_le`: the inequality of Peierls and Bogoliubov.
-/

@[expose] public section


set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix

namespace FullDeckCutoff

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Orthonormal eigenvectors `e j` of `A` with eigenvalues `μ j`. -/
structure IsEigenFamily {J : Type*} [DecidableEq J] (A : Matrix X X ℝ) (e : J → X → ℝ) (μ : J → ℝ) :
    Prop where
  orth : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0
  eig : ∀ j, A *ᵥ e j = μ j • e j

section Orthonormal

variable {J : Type*} [Fintype J] [DecidableEq J] {e : J → X → ℝ}

lemma dotProduct_sum_smul (he : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) (c : J → ℝ) (j : J) :
    e j ⬝ᵥ ∑ i, c i • e i = c j := by
  simp [dotProduct_sum, he]

/-- Expansion of a function in the span of an orthonormal family. -/
lemma eq_sum_of_mem_span (he : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) {f : X → ℝ}
    (hf : f ∈ Submodule.span ℝ (Set.range e)) : f = ∑ j, (e j ⬝ᵥ f) • e j := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hf
  exact Finset.sum_congr rfl fun j _ => by rw [dotProduct_sum_smul he]

/-- Parseval's identity. -/
lemma dotProduct_self_eq_sum_sq (he : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) {f : X → ℝ}
    (hf : f ∈ Submodule.span ℝ (Set.range e)) : f ⬝ᵥ f = ∑ j, (e j ⬝ᵥ f) ^ 2 := by
  conv_lhs => rw [eq_sum_of_mem_span he hf]
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← eq_sum_of_mem_span he hf, smul_dotProduct, smul_eq_mul, sq]

/-- Bessel's inequality. -/
lemma sum_sq_le_dotProduct_self (he : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) (f : X → ℝ) :
    ∑ j, (e j ⬝ᵥ f) ^ 2 ≤ f ⬝ᵥ f := by
  set p : X → ℝ := ∑ j, (e j ⬝ᵥ f) • e j with hp
  have h1 : p ⬝ᵥ f = ∑ j, (e j ⬝ᵥ f) ^ 2 := by
    rw [hp, sum_dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_dotProduct, smul_eq_mul, sq]
  have h2 : p ⬝ᵥ p = ∑ j, (e j ⬝ᵥ f) ^ 2 := by
    conv_lhs => rw [hp, sum_dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_dotProduct, dotProduct_sum_smul he, smul_eq_mul, sq]
  have h3 : 0 ≤ (f - p) ⬝ᵥ (f - p) := by
    simpa [dotProduct] using Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) =>
      mul_self_nonneg ((f - p) x)
  have h4 : (f - p) ⬝ᵥ (f - p) = f ⬝ᵥ f - 2 * (p ⬝ᵥ f) + p ⬝ᵥ p := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm f p]; ring
  linarith

lemma linearIndependent_of_orth (he : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) :
    LinearIndependent ℝ e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  rw [← dotProduct_sum_smul he c j, hc, dotProduct_zero]

end Orthonormal

/-! ### Existence -/

lemma dotProduct_mulVec_comm {A : Matrix X X ℝ} (hA : A.IsSymm) (f g : X → ℝ) :
    (A *ᵥ f) ⬝ᵥ g = f ⬝ᵥ (A *ᵥ g) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq]

/-- A subspace that is invariant under a symmetric matrix is spanned by orthonormal eigenvectors. -/
theorem exists_eigenFamily {A : Matrix X X ℝ} (hA : A.IsSymm) (U : Submodule ℝ (X → ℝ))
    (hU : ∀ f ∈ U, A *ᵥ f ∈ U) :
    ∃ (n : ℕ) (e : Fin n → X → ℝ) (μ : Fin n → ℝ), IsEigenFamily A e μ ∧ (∀ j, e j ∈ U) ∧
      U ≤ Submodule.span ℝ (Set.range e) := by
  classical
  set T := Matrix.toEuclideanLin A with hT
  have hTs : T.IsSymmetric := by
    refine Matrix.isSymmetric_toEuclideanLin_iff.mpr ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA
  set U' : Submodule ℝ (EuclideanSpace ℝ X) :=
    U.comap (WithLp.linearEquiv 2 ℝ (X → ℝ)).toLinearMap with hU'
  have hmem : ∀ v : EuclideanSpace ℝ X, v ∈ U' ↔ WithLp.ofLp v ∈ U := fun v => Iff.rfl
  have hTo : ∀ v : EuclideanSpace ℝ X, WithLp.ofLp (T v) = A *ᵥ WithLp.ofLp v := fun v => by
    rw [hT]; exact Matrix.ofLp_toLpLin 2 2 A v
  have hV : ∀ v ∈ U', T v ∈ U' := fun v hv => by
    rw [hmem, hTo]; exact hU _ hv
  have hr := hTs.restrict_invariant hV
  set b := hr.eigenvectorBasis rfl with hb
  refine ⟨Module.finrank ℝ U', fun j => WithLp.ofLp (b j : EuclideanSpace ℝ X),
    hr.eigenvalues rfl, ⟨fun i j => ?_, fun j => ?_⟩, fun j => (b j).2, fun f hf => ?_⟩
  · have h := orthonormal_iff_ite.1 b.orthonormal i j
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [dotProduct_comm]
    simpa using h
  · have h := congrArg (fun u : U' => WithLp.ofLp (u : EuclideanSpace ℝ X))
      (hr.apply_eigenvectorBasis rfl j)
    simp only [LinearMap.coe_restrict_apply, hTo] at h
    simpa using h
  · have hx : WithLp.toLp 2 f ∈ U' := hf
    have h := congrArg (fun u : U' => WithLp.ofLp (u : EuclideanSpace ℝ X))
      (b.sum_repr ⟨WithLp.toLp 2 f, hx⟩)
    have h' : f = ∑ j, b.repr ⟨WithLp.toLp 2 f, hx⟩ j • WithLp.ofLp (b j : EuclideanSpace ℝ X) := by
      simpa using h.symm
    rw [h']
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- A symmetric matrix has an orthonormal family of eigenvectors that spans all functions. -/
theorem exists_eigenFamily_top {A : Matrix X X ℝ} (hA : A.IsSymm) :
    ∃ (n : ℕ) (e : Fin n → X → ℝ) (μ : Fin n → ℝ), IsEigenFamily A e μ ∧
      ∀ f, f ∈ Submodule.span ℝ (Set.range e) := by
  obtain ⟨n, e, μ, h, -, hs⟩ := exists_eigenFamily hA ⊤ fun _ _ => Submodule.mem_top
  exact ⟨n, e, μ, h, fun f => hs Submodule.mem_top⟩

/-! ### Exponentials -/

open scoped Matrix.Norms.Operator in
/-- An eigenvector of `A` is an eigenvector of `exp A`. -/
lemma exp_mulVec_of_eig {A : Matrix X X ℝ} {f : X → ℝ} {c : ℝ} (h : A *ᵥ f = c • f) :
    NormedSpace.exp A *ᵥ f = Real.exp c • f := by
  have hpow : ∀ n : ℕ, (A ^ n) *ᵥ f = c ^ n • f := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
  let L : Matrix X X ℝ →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun M => M *ᵥ f
      map_add' := fun M N => Matrix.add_mulVec M N f
      map_smul' := fun r M => Matrix.smul_mulVec r M f }
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map L.toAddMonoidHom
    L.continuous_of_finiteDimensional
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) c).smul_const f
  rw [← Real.exp_eq_exp_ℝ] at h2
  have hfun : (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • c ^ n) • f) =
      L.toAddMonoidHom ∘ fun n : ℕ => (n.factorial : ℝ)⁻¹ • A ^ n := by
    funext n
    simp [L, Matrix.smul_mulVec, hpow, smul_smul]
  rw [hfun] at h2
  exact h1.unique h2

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The trace of a matrix in an orthonormal family that spans everything. -/
lemma trace_eq_sum_dotProduct {e : J → X → ℝ} (he : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (hs : ∀ f, f ∈ Submodule.span ℝ (Set.range e)) (M : Matrix X X ℝ) :
    trace M = ∑ j, e j ⬝ᵥ (M *ᵥ e j) := by
  have hδ : ∀ x y, ∑ j, e j x * e j y = if x = y then 1 else 0 := by
    intro x y
    have h := congrFun (eq_sum_of_mem_span he (hs (Pi.single y 1))) x
    simp only [dotProduct_single, mul_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply] at h
    rw [h]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  calc trace M = ∑ x, ∑ y, M x y * ∑ j, e j x * e j y := by
        simp [Matrix.trace, hδ]
    _ = ∑ x, ∑ y, ∑ j, e j x * (M x y * e j y) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ x, ∑ j, ∑ y, e j x * (M x y * e j y) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ j, ∑ x, ∑ y, e j x * (M x y * e j y) := Finset.sum_comm
    _ = ∑ j, e j ⬝ᵥ (M *ᵥ e j) := by
        simp only [dotProduct, mulVec, Finset.mul_sum]

theorem trace_exp_eq_sum {A : Matrix X X ℝ} {e : J → X → ℝ} {μ : J → ℝ} (h : IsEigenFamily A e μ)
    (hs : ∀ f, f ∈ Submodule.span ℝ (Set.range e)) :
    trace (NormedSpace.exp A) = ∑ j, Real.exp (μ j) := by
  rw [trace_eq_sum_dotProduct h.orth hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [exp_mulVec_of_eig (h.eig j), dotProduct_smul, h.orth, if_pos rfl, smul_eq_mul, mul_one]

/-- The energy of a function in terms of its coefficients. -/
lemma energy_eq_sum {A : Matrix X X ℝ} {e : J → X → ℝ} {μ : J → ℝ} (h : IsEigenFamily A e μ)
    {f : X → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range e)) :
    f ⬝ᵥ (A *ᵥ f) = ∑ j, (e j ⬝ᵥ f) ^ 2 * μ j := by
  have hAf : A *ᵥ f = ∑ j, (e j ⬝ᵥ f) • (μ j • e j) := by
    conv_lhs => rw [eq_sum_of_mem_span h.orth hf]
    rw [mulVec_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mulVec_smul, h.eig]
  rw [hAf, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_smul, dotProduct_smul, dotProduct_comm f (e j), smul_eq_mul, smul_eq_mul]
  ring

/-! ### Sums of invariant subspaces -/

variable {I : Type*} [Fintype I]

/-- Counting eigenvalues with multiplicity: if orthonormal eigenvectors `e j` lie in the span of eigenvectors
`b i`, then every nonnegative function of the eigenvalues has the smaller sum over `j`. -/
theorem sum_le_sum_of_mem_span {A : Matrix X X ℝ} (hA : A.IsSymm) {e : J → X → ℝ} {μ : J → ℝ}
    (h : IsEigenFamily A e μ) {b : I → X → ℝ} {ν : I → ℝ} (hb : ∀ i, A *ᵥ b i = ν i • b i)
    (hs : ∀ j, e j ∈ Submodule.span ℝ (Set.range b)) {φ : ℝ → ℝ} (hφ : ∀ t, 0 ≤ φ t) :
    ∑ j, φ (μ j) ≤ ∑ i, φ (ν i) := by
  classical
  obtain ⟨n, v, κ, hv, hvs⟩ := exists_eigenFamily_top hA
  -- the projection on the eigenspace of `t`
  let P : ℝ → (X → ℝ) →ₗ[ℝ] (X → ℝ) := fun t =>
    { toFun := fun f => ∑ k, if κ k = t then (v k ⬝ᵥ f) • v k else 0
      map_add' := fun f g => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp [dotProduct_add, add_smul]
      map_smul' := fun r f => by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp [dotProduct_smul, smul_smul] }
  have hcoef : ∀ {f : X → ℝ} {s : ℝ}, A *ᵥ f = s • f → ∀ k, κ k ≠ s → v k ⬝ᵥ f = 0 := by
    intro f s hf k hk
    have h1 := dotProduct_mulVec_comm hA (v k) f
    rw [hv.eig, hf, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    have h2 : (κ k - s) * (v k ⬝ᵥ f) = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hk)
  have hPeq : ∀ {f : X → ℝ} {t : ℝ}, A *ᵥ f = t • f → P t f = f := by
    intro f t hf
    have h1 := eq_sum_of_mem_span hv.orth (hvs f)
    conv_rhs => rw [h1]
    change (∑ k, if κ k = t then (v k ⬝ᵥ f) • v k else (0 : X → ℝ)) = _
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : κ k = t
    · rw [if_pos hk]
    · rw [if_neg hk, hcoef hf k hk, zero_smul]
  have hPne : ∀ {f : X → ℝ} {s t : ℝ}, A *ᵥ f = s • f → s ≠ t → P t f = 0 := by
    intro f s t hf hst
    change (∑ k, if κ k = t then (v k ⬝ᵥ f) • v k else (0 : X → ℝ)) = 0
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : κ k = t
    · rw [if_pos hk, hcoef hf k (by rw [hk]; exact hst.symm), zero_smul]
    · rw [if_neg hk]
  -- multiplicities
  have hcard : ∀ t : ℝ, (Finset.univ.filter fun j => μ j = t).card ≤
      (Finset.univ.filter fun i => ν i = t).card := by
    intro t
    set s : Finset (X → ℝ) := (Finset.univ.filter fun i => ν i = t).image b with hsdef
    have hmem : ∀ j, μ j = t → e j ∈ Submodule.span ℝ (s : Set (X → ℝ)) := by
      intro j hj
      have h1 : P t (e j) = e j := hPeq (by rw [h.eig, hj])
      have h2 : P t (e j) ∈ (Submodule.span ℝ (Set.range b)).map (P t) := ⟨e j, hs j, rfl⟩
      rw [h1, Submodule.map_span] at h2
      refine (Submodule.span_le.2 ?_) h2
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      by_cases hi : ν i = t
      · rw [hPeq (by rw [hb, hi])]
        exact Submodule.subset_span (by
          rw [hsdef]
          exact Finset.mem_coe.2 (Finset.mem_image_of_mem b (by simp [hi])))
      · rw [hPne (hb i) hi]
        exact Submodule.zero_mem _
    have hli : LinearIndependent ℝ fun j : {j // μ j = t} => e j :=
      (linearIndependent_of_orth h.orth).comp _ Subtype.val_injective
    have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : {j // μ j = t} => e j)) =
        Fintype.card {j // μ j = t} := finrank_span_eq_card hli
    have h2 : Submodule.span ℝ (Set.range fun j : {j // μ j = t} => e j) ≤
        Submodule.span ℝ (s : Set (X → ℝ)) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hmem j j.2
    calc (Finset.univ.filter fun j => μ j = t).card = Fintype.card {j // μ j = t} :=
          (Fintype.card_subtype _).symm
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (s : Set (X → ℝ))) := by
          rw [← h1]; exact Submodule.finrank_mono h2
      _ ≤ s.card := finrank_span_finset_le_card s
      _ ≤ _ := Finset.card_image_le
  -- sum over the values
  set R : Finset ℝ := Finset.univ.image μ ∪ Finset.univ.image ν with hR
  have e1 : ∑ j, φ (μ j) = ∑ t ∈ R, (Finset.univ.filter fun j => μ j = t).card * φ t := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := R) (g := μ)
      (fun j _ => by rw [hR]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2], Finset.sum_const,
      nsmul_eq_mul]
  have e2 : ∑ i, φ (ν i) = ∑ t ∈ R, (Finset.univ.filter fun i => ν i = t).card * φ t := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := R) (g := ν)
      (fun i _ => by rw [hR]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const,
      nsmul_eq_mul]
  rw [e1, e2]
  exact Finset.sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard t) (hφ t)

/-! ### The inequality of Peierls and Bogoliubov -/

/-- Let `e` be eigenvectors of `A` that span everything, and `g` an orthonormal family that is orthogonal to all
`e j` with `j` outside `K`. Then `∑ i, exp (-⟨g i, A g i⟩) ≤ ∑ j ∈ K, exp (-μ j)`. -/
theorem sum_exp_neg_energy_le [DecidableEq I] {A : Matrix X X ℝ} {e : J → X → ℝ} {μ : J → ℝ}
    (h : IsEigenFamily A e μ) (hs : ∀ f, f ∈ Submodule.span ℝ (Set.range e)) (K : Finset J)
    {g : I → X → ℝ} (hg : ∀ i i', g i ⬝ᵥ g i' = if i = i' then 1 else 0)
    (hK : ∀ i, ∀ j ∉ K, e j ⬝ᵥ g i = 0) :
    ∑ i, Real.exp (-(g i ⬝ᵥ (A *ᵥ g i))) ≤ ∑ j ∈ K, Real.exp (-μ j) := by
  have hone : ∀ i, ∑ j ∈ K, (e j ⬝ᵥ g i) ^ 2 = 1 := by
    intro i
    have h1 := dotProduct_self_eq_sum_sq h.orth (hs (g i))
    rw [hg, if_pos rfl] at h1
    rw [h1]
    exact Finset.sum_subset (Finset.subset_univ K) fun j _ hj => by rw [hK i j hj]; simp
  have hjensen : ∀ i, Real.exp (-(g i ⬝ᵥ (A *ᵥ g i))) ≤
      ∑ j ∈ K, (e j ⬝ᵥ g i) ^ 2 * Real.exp (-μ j) := by
    intro i
    have h1 := convexOn_exp.map_sum_le (t := K) (w := fun j => (e j ⬝ᵥ g i) ^ 2)
      (p := fun j => -μ j) (fun j _ => sq_nonneg _) (hone i) (fun j _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h1
    refine le_of_eq_of_le ?_ h1
    congr 1
    rw [energy_eq_sum h (hs (g i)), ← Finset.sum_subset (Finset.subset_univ K)
      (fun j _ hj => by rw [hK i j hj]; simp), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  calc ∑ i, Real.exp (-(g i ⬝ᵥ (A *ᵥ g i)))
      ≤ ∑ i, ∑ j ∈ K, (e j ⬝ᵥ g i) ^ 2 * Real.exp (-μ j) := Finset.sum_le_sum fun i _ => hjensen i
    _ = ∑ j ∈ K, (∑ i, (g i ⬝ᵥ e j) ^ 2) * Real.exp (-μ j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_comm]
    _ ≤ ∑ j ∈ K, 1 * Real.exp (-μ j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h1 := sum_sq_le_dotProduct_self hg (e j)
        rwa [h.orth, if_pos rfl] at h1
    _ = ∑ j ∈ K, Real.exp (-μ j) := by simp

end FullDeckCutoff
