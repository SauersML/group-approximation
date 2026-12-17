/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BergelsonQuestion118.Averages.LimitState
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Averages of products along commuting actions converge

`converges`: for every sequence of measures with the two properties `Averaging`, the averages of
`T 0 g (f 0) * T 0 g (T 1 g (f 1)) * ⋯` converge in `L²`, uniformly over all right translates, for
all commuting actions `T 0, T 1, ...` that preserve a state. The group `Γ` is an arbitrary countable
group.

The proof is by induction on the number of factors. `Setup` collects the objects of the induction
step: the limit state `θ`, the Hilbert space `K` of the algebra `corrAlg` spanned by the products of
`n + 1` factors, the unitary representation `π` of `Γ` on it, and the maps `J r`, which send the
last function to the product with the other functions `r` fixed.

* If the last function is orthogonal to all `(J r)† η` with `η` invariant under `π`, the averages
  tend to 0 (`Setup.conv_of_orth`).
* If the last function is `(J r)† η` with `η` invariant under `π`, the averages are images of
  averages with one factor less, in the limit system (`Setup.conv_sigma`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace GroupApproximation.MultipleAverages

universe u

/-! ### Two facts on inner products -/

lemma norm_sq_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {κ : Type*}
    (S : Finset κ) (β : κ → ℝ) (v : κ → H) :
    ‖∑ b ∈ S, β b • v b‖ ^ 2 = ∑ b ∈ S, ∑ c ∈ S, (β b * β c) * ⟪v b, v c⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]

lemma inner_map_of_norm_map {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (hT : ∀ v, ‖T v‖ = ‖v‖) (u v : H) : ⟪T u, T v⟫_ℝ = ⟪u, v⟫_ℝ :=
  LinearIsometry.inner_map_map (⟨T.toLinearMap, hT⟩ : H →ₗᵢ[ℝ] H) u v

/-! ### The objects of the induction step -/

section Step

variable {Γ : Type u} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  [TopologicalSpace Γ] [DiscreteTopology Γ]
variable {A : Type u} [NormedCommRing A] [NormedAlgebra ℝ A]
variable {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

/-- The objects of the induction step. -/
structure Setup (ν : ℕ → Measure Γ) (n : ℕ) {s : State A} (ι : A →ₗ[ℝ] L)
    {W : (ℕ → Γ) →* (A →ₐ[ℝ] A)} (hW : IsAction s W) where
  /-- the limit state -/
  θ : State (Γ →ᵇ A)
  lim : ∀ Φ : Γ →ᵇ A,
    Tendsto (fun N => ∫ b, s.τ (Φ b) ∂ν N) (hyperfilter ℕ : Filter ℕ) (𝓝 (θ.τ Φ))
  corr : ∀ p, ConvTo ν (fun g => s.τ (U W p (n + 1) g)) (θ.τ (gen hW n p))
  /-- the Hilbert space of `corrAlg` -/
  K : Type u
  [normK : NormedAddCommGroup K]
  [innerK : InnerProductSpace ℝ K]
  [completeK : CompleteSpace K]
  /-- the map from `corrAlg` to its Hilbert space -/
  κ : corrAlg hW n →ₗ[ℝ] K
  hκ : IsL2 (θ.restrict (corrAlg hW n)) κ
  /-- the representation of `Γ` on `K` -/
  π : Γ →* (K →L[ℝ] K)
  π_apply : ∀ g p, π g (κ (genD hW n p)) = κ (genD hW n (tw W g p))
  π_norm : ∀ g v, ‖π g v‖ = ‖v‖
  /-- multiplication on `L` -/
  m : A → (L →L[ℝ] L)
  m_apply : ∀ a b, m a (ι b) = ι (a * b)
  m_norm : ∀ a v, ‖m a v‖ ≤ ‖a‖ * ‖v‖
  /-- the unitary operators of the actions on `L` -/
  Wh : (ℕ → Γ) →* (L →L[ℝ] L)
  Wh_apply : ∀ x a, Wh x (ι a) = ι (W x a)
  Wh_norm : ∀ x v, ‖Wh x v‖ = ‖v‖
  /-- the product with all functions but the last one fixed -/
  J : (ℕ → A) → (L →L[ℝ] K)
  J_apply : ∀ r a, J r (ι a) = κ (genD hW n (Function.update r n a))
  J_norm : ∀ r v, ‖J r v‖ ≤ bd r n * ‖v‖

attribute [instance] Setup.normK Setup.innerK Setup.completeK

variable {ν : ℕ → Measure Γ} {n : ℕ} {s : State A} {ι : A →ₗ[ℝ] L}
  {W : (ℕ → Γ) →* (A →ₐ[ℝ] A)}

omit [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [TopologicalSpace Γ]
  [DiscreteTopology Γ] in
lemma U_update (W : (ℕ → Γ) →* (A →ₐ[ℝ] A)) (r : ℕ → A) (n : ℕ) (a : A) (g : Γ) :
    U W (Function.update r n a) (n + 1) g = U W r n g * W (seg 0 (n + 1) g) a := by
  rw [U_succ, Function.update_self]
  congr 1
  unfold U
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_range.1 hj).ne]

/-- The linear map behind `J r`. -/
noncomputable def jLin (hW : IsAction s W) (n : ℕ) {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] (κ : corrAlg hW n →ₗ[ℝ] K) (r : ℕ → A) : A →ₗ[ℝ] K where
  toFun a := κ (genD hW n (Function.update r n a))
  map_add' a b := by
    rw [← map_add]
    congr 1
    refine Subtype.ext ?_
    ext x
    change U W _ (n + 1) x⁻¹ = U W _ (n + 1) x⁻¹ + U W _ (n + 1) x⁻¹
    rw [U_update, U_update, U_update, map_add, mul_add]
  map_smul' c a := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    refine Subtype.ext ?_
    ext x
    change U W _ (n + 1) x⁻¹ = c • U W _ (n + 1) x⁻¹
    rw [U_update, U_update, map_smul, mul_smul_comm]

lemma norm_jLin_le (hν : ∀ N, IsProbabilityMeasure (ν N)) (hι : IsL2 s ι) (hW : IsAction s W)
    {θ : State (Γ →ᵇ A)}
    (hθ : ∀ Φ : Γ →ᵇ A,
      Tendsto (fun N => ∫ b, s.τ (Φ b) ∂ν N) (hyperfilter ℕ : Filter ℕ) (𝓝 (θ.τ Φ)))
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {κ : corrAlg hW n →ₗ[ℝ] K}
    (hκ : IsL2 (θ.restrict (corrAlg hW n)) κ) (r : ℕ → A) (a : A) :
    ‖jLin hW n κ r a‖ ≤ bd r n * ‖ι a‖ := by
  refine le_of_sq_le (mul_nonneg (bd_nonneg r n) (norm_nonneg _)) ?_
  rw [mul_pow, hι.norm_sq]
  change ‖κ (genD hW n (Function.update r n a))‖ ^ 2 ≤ _
  rw [hκ.norm_sq]
  change θ.τ (gen hW n (Function.update r n a) * gen hW n (Function.update r n a)) ≤ _
  refine le_of_tendsto' (hθ _) fun N => ?_
  haveI := hν N
  refine (Real.le_norm_self _).trans (norm_integral_le_of_bdd (ν N) fun b => ?_)
  change |s.τ (U W (Function.update r n a) (n + 1) b⁻¹ * U W (Function.update r n a) (n + 1) b⁻¹)|
    ≤ _
  rw [abs_of_nonneg (s.nonneg _), U_update]
  refine (s.bound _ _).trans ?_
  rw [← map_mul, hW.inv]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_U_le hW r n b⁻¹) 2) (s.nonneg a)

/-- All objects of the induction step exist. -/
theorem exists_setup (hν : ∀ N, IsProbabilityMeasure (ν N)) (IH : Converges ν n)
    (hι : IsL2 s ι) (hW : IsAction s W) : Nonempty (Setup ν n ι hW) := by
  obtain ⟨θ, hθ⟩ := exists_limitState (Γ := Γ) hν hι
  obtain ⟨K, _, _, _, κ, hκ⟩ := (θ.restrict (corrAlg hW n)).exists_isL2
  obtain ⟨π, hπ, hπn⟩ := hκ.exists_rep (translD hW n) (theta_translD hν IH hι hW hθ)
  obtain ⟨m, hm, hmn⟩ := hι.exists_mul
  obtain ⟨Wh, hWh, hWhn⟩ := hι.exists_rep W hW.inv
  exact ⟨{ θ := θ
           lim := hθ
           corr := fun p => (corr_theta hν IH hι hW hθ p).1
           K := K
           κ := κ
           hκ := hκ
           π := π
           π_apply := fun g p => by rw [hπ, translD_genD]
           π_norm := hπn
           m := m
           m_apply := hm
           m_norm := hmn
           Wh := Wh
           Wh_apply := hWh
           Wh_norm := hWhn
           J := fun r => (jLin hW n κ r).extendOfNorm ι
           J_apply := fun r a =>
             LinearMap.extendOfNorm_eq hι.dense ⟨_, norm_jLin_le hν hι hW hθ hκ r⟩ a
           J_norm := fun r v =>
             LinearMap.norm_extendOfNorm_apply_le hι.dense _ (norm_jLin_le hν hι hW hθ hκ r) v }⟩

namespace Setup

variable {hW : IsAction s W} (S : Setup ν n ι hW)

/-- The product of `n + 1` factors, with a vector of `L²` as the last function. -/
noncomputable def w (q : ℕ → A) (f : L) (g : Γ) : L :=
  S.m (U W q n g) (S.Wh (seg 0 (n + 1) g) f)

lemma w_apply (q : ℕ → A) (a : A) (g : Γ) :
    S.w q (ι a) g = ι (U W (Function.update q n a) (n + 1) g) := by
  unfold w
  rw [S.Wh_apply, S.m_apply, U_update]

lemma norm_w_le (q : ℕ → A) (f : L) (g : Γ) : ‖S.w q f g‖ ≤ bd q n * ‖f‖ := by
  refine (S.m_norm _ _).trans ?_
  rw [S.Wh_norm]
  exact mul_le_mul_of_nonneg_right (norm_U_le hW q n g) (norm_nonneg _)

lemma w_add (q : ℕ → A) (f f' : L) (g : Γ) : S.w q (f + f') g = S.w q f g + S.w q f' g := by
  unfold w
  rw [map_add, map_add]

lemma w_sub (q : ℕ → A) (f f' : L) (g : Γ) : S.w q (f - f') g = S.w q f g - S.w q f' g := by
  unfold w
  rw [map_sub, map_sub]

lemma w_smul (q : ℕ → A) (c : ℝ) (f : L) (g : Γ) : S.w q (c • f) g = c • S.w q f g := by
  unfold w
  rw [map_smul, map_smul]

lemma norm_J_le (r : ℕ → A) : ‖S.J r‖ ≤ bd r n :=
  ContinuousLinearMap.opNorm_le_bound _ (bd_nonneg r n) (S.J_norm r)

lemma norm_adj_le (r : ℕ → A) (y : S.K) : ‖(S.J r).adjoint y‖ ≤ bd r n * ‖y‖ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (S.norm_J_le r) (norm_nonneg _)

/-! ### Step 1: the last function is orthogonal to the structured ones -/

/-- The averages of the squares of finite sums of translates, computed in `K`. -/
lemma conv_sq (hν : ∀ N, IsProbabilityMeasure (ν N)) (hι : IsL2 s ι) (p : ℕ → A) (T : Finset Γ)
    (β : Γ → ℝ) :
    ConvTo ν (fun g => ‖∑ b ∈ T, β b • ι (U W p (n + 1) (g * b))‖ ^ 2)
      (‖∑ b ∈ T, β b • S.π b (S.κ (genD hW n p))‖ ^ 2) := by
  have e1 : (fun g => ‖∑ b ∈ T, β b • ι (U W p (n + 1) (g * b))‖ ^ 2) = fun g =>
      ∑ b ∈ T, ∑ c ∈ T, (β b * β c) •
        s.τ (U W (fun j => tw W b p j * tw W c p j) (n + 1) g) := by
    funext g
    rw [norm_sq_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [hι.inner_eq, U_mul_right, U_mul_right, U_mul, smul_eq_mul]
  have e2 : ‖∑ b ∈ T, β b • S.π b (S.κ (genD hW n p))‖ ^ 2 =
      ∑ b ∈ T, ∑ c ∈ T, (β b * β c) •
        S.θ.τ (gen hW n fun j => tw W b p j * tw W c p j) := by
    rw [norm_sq_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [S.π_apply, S.π_apply, S.hκ.inner_eq, smul_eq_mul, ← gen_mul]
    rfl
  have hb : ∀ b c, ∃ C, ∀ g,
      ‖s.τ (U W (fun j => tw W b p j * tw W c p j) (n + 1) g)‖ ≤ C := fun b c =>
    ⟨_, fun g => (hι.abs_le _).trans (norm_U_le hW _ (n + 1) g)⟩
  have hb' : ∀ b c, ∃ C, ∀ g,
      ‖(β b * β c) • s.τ (U W (fun j => tw W b p j * tw W c p j) (n + 1) g)‖ ≤ C := fun b c => by
    obtain ⟨C, hC⟩ := hb b c
    refine ⟨‖β b * β c‖ * C, fun g => ?_⟩
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg _)
  rw [e1, e2]
  refine ConvTo.sum hν T (fun b => ?_) fun b => ConvTo.sum hν T (hb' b) fun c =>
    ConvTo.const_smul hν (hb b c) _ (S.corr _)
  choose C hC using hb' b
  exact ⟨∑ c ∈ T, C c, fun g => norm_sum_le_of_le _ fun c _ => hC c g⟩

/-- If the last function is orthogonal to all `(J r)† η` with `η` invariant, the averages tend
to 0. -/
theorem conv_of_orth (hν : Averaging ν) (hι : IsL2 s ι) (f : L)
    (hf : ∀ (r : ℕ → A) (η : S.K), (∀ g, S.π g η = η) → ⟪f, (S.J r).adjoint η⟫_ℝ = 0)
    (q : ℕ → A) : ConvTo ν (S.w q f) 0 := by
  intro ε hε
  obtain ⟨c, hc⟩ : ∃ c, c = bd q n := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ bd_nonneg q n
  have hζ : ∀ η, (∀ g, S.π g η = η) → ⟪S.J q f, η⟫_ℝ = 0 := fun η h => by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact hf q η h
  obtain ⟨C, hC⟩ : ∃ C, C = c * (‖f‖ + 1) + 1 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (ε / 8) (ε / (4 * C)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ ε / 8 := hδ ▸ min_le_left _ _
  have hδ2 : δ * C ≤ ε / 4 := by
    have h : δ ≤ ε / (4 * C) := hδ ▸ min_le_right _ _
    calc δ * C ≤ ε / (4 * C) * C := mul_le_mul_of_nonneg_right h hC0.le
      _ = ε / 4 := by field_simp
  obtain ⟨T, β, h1, h2⟩ := hν.absorb S.K S.π S.π_norm (S.J q f) hζ δ hδ0
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ b ∈ T, |β b| := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- approximate `f` by an element of `A`
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = min 1 (ε / (8 * ((B + 1) * (c + 1)))) := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := by rw [hδ']; positivity
  obtain ⟨a, ha⟩ := hι.dense.exists_dist_lt f hδ'0
  rw [dist_eq_norm] at ha
  have ha1 : ‖f - ι a‖ ≤ 1 := ha.le.trans (hδ' ▸ min_le_left _ _)
  have ha2 : (B + 1) * (c + 1) * ‖f - ι a‖ ≤ ε / 8 := by
    have h : ‖f - ι a‖ ≤ ε / (8 * ((B + 1) * (c + 1))) := ha.le.trans (hδ' ▸ min_le_right _ _)
    calc (B + 1) * (c + 1) * ‖f - ι a‖ ≤ (B + 1) * (c + 1) * (ε / (8 * ((B + 1) * (c + 1)))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = ε / 8 := by field_simp
  have ha3 : c * ‖f - ι a‖ ≤ ε / 8 := by
    refine le_trans ?_ ha2
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    nlinarith
  have ha4 : B * (c * ‖f - ι a‖) ≤ ε / 8 := by
    refine le_trans ?_ ha2
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    nlinarith
  obtain ⟨p, hp⟩ : ∃ p, p = Function.update q n a := ⟨_, rfl⟩
  have hwp : ∀ g, S.w q (ι a) g = ι (U W p (n + 1) g) := fun g => by rw [hp, S.w_apply]
  -- the finite sum for the approximation is small in `K`
  have hX : ‖∑ b ∈ T, β b • S.π b (S.κ (genD hW n p))‖ ≤ ε / 4 := by
    have e : ∑ b ∈ T, β b • S.π b (S.κ (genD hW n p))
        = ∑ b ∈ T, β b • S.π b (S.J q f) - ∑ b ∈ T, β b • S.π b (S.J q (f - ι a)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← smul_sub, ← map_sub, ← map_sub, sub_sub_cancel, S.J_apply, hp]
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h3 : ‖∑ b ∈ T, β b • S.π b (S.J q (f - ι a))‖ ≤ B * (c * ‖f - ι a‖) := by
      rw [hB, Finset.sum_mul]
      refine norm_sum_le_of_le _ fun b _ => ?_
      rw [norm_smul, S.π_norm, Real.norm_eq_abs, hc]
      exact mul_le_mul_of_nonneg_left (S.J_norm q _) (abs_nonneg _)
    linarith
  have hbd : ∀ g, ‖ι (U W p (n + 1) g)‖ ≤ C := fun g => by
    rw [← hwp]
    refine (S.norm_w_le q _ g).trans ?_
    have h4 : ‖ι a‖ ≤ ‖f‖ + 1 := by
      have := norm_sub_norm_le (ι a) f
      rw [norm_sub_rev] at this
      linarith
    rw [← hc, hC]
    nlinarith [mul_le_mul_of_nonneg_left h4 hc0]
  filter_upwards [h2, S.conv_sq hν.prob hι p T β ((ε / 4) ^ 2) (by positivity)] with N hN1 hN2 h
  haveI := hν.prob N
  rw [sub_zero]
  -- (i) replace `f` by `ι a`
  have t1 : ‖(∫ g, S.w q f (h * g) ∂ν N) - ∫ g, ι (U W p (n + 1) (h * g)) ∂ν N‖ ≤ ε / 8 := by
    rw [← integral_sub (integrable_of_bdd (ν N) fun g => S.norm_w_le q f (h * g))
      (integrable_of_bdd (ν N) fun g => hbd (h * g))]
    refine norm_integral_le_of_bdd (ν N) fun g => ?_
    rw [← hwp, ← S.w_sub]
    refine (S.norm_w_le q _ _).trans ?_
    rw [← hc]
    exact ha3
  -- (ii) replace the average by the average of the finite sums
  have t2 := absorb_vec hδ0.le hN1 hC0 hbd h
  -- (iii) the average of the finite sums is small
  have hv : ∀ g, ‖∑ b ∈ T, β b • ι (U W p (n + 1) (h * (g * b)))‖ ≤ ∑ b ∈ T, |β b| * C :=
    fun g => norm_sum_le_of_le _ fun b _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hbd _) (abs_nonneg _)
  have t3 : ‖∫ g, ∑ b ∈ T, β b • ι (U W p (n + 1) (h * (g * b))) ∂ν N‖ ≤ ε / 2 := by
    refine le_of_sq_le (by positivity) ?_
    refine (sq_norm_integral_le (ν N) hv).trans ?_
    have h5 := hN2 h
    simp only [mul_assoc] at h5
    have h6 := (abs_le.1 (show |_| ≤ _ from h5)).2
    have h7 := pow_le_pow_left₀ (norm_nonneg _) hX 2
    nlinarith
  have e : ∫ g, S.w q f (h * g) ∂ν N
      = ((∫ g, S.w q f (h * g) ∂ν N) - ∫ g, ι (U W p (n + 1) (h * g)) ∂ν N)
        + (((∫ g, ι (U W p (n + 1) (h * g)) ∂ν N)
            - ∫ g, ∑ b ∈ T, β b • ι (U W p (n + 1) (h * (g * b))) ∂ν N)
          + ∫ g, ∑ b ∈ T, β b • ι (U W p (n + 1) (h * (g * b))) ∂ν N) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have t4 := norm_add_le ((∫ g, ι (U W p (n + 1) (h * g)) ∂ν N)
      - ∫ g, ∑ b ∈ T, β b • ι (U W p (n + 1) (h * (g * b))) ∂ν N)
    (∫ g, ∑ b ∈ T, β b • ι (U W p (n + 1) (h * (g * b))) ∂ν N)
  linarith

/-! ### Step 2: the last function is structured -/

omit [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [TopologicalSpace Γ]
  [DiscreteTopology Γ] in
lemma tw_update (W : (ℕ → Γ) →* (A →ₐ[ℝ] A)) (g : Γ) (r : ℕ → A) (n : ℕ) (a : A) :
    tw W g (Function.update r n (W (seg 0 (n + 1) g)⁻¹ a)) = Function.update (tw W g r) n a := by
  funext j
  rcases eq_or_ne j n with h | h
  · subst h
    unfold tw
    rw [Function.update_self, Function.update_self, act_act, mul_inv_cancel, act_one]
  · unfold tw
    rw [Function.update_of_ne h, Function.update_of_ne h]

/-- The actions move `(J r)† η` by moving `r`, if `η` is invariant. -/
lemma Wh_adj (hι : IsL2 s ι) (r : ℕ → A) {η : S.K} (hη : ∀ g, S.π g η = η) (g : Γ) :
    S.Wh (seg 0 (n + 1) g) ((S.J r).adjoint η) = (S.J (tw W g r)).adjoint η := by
  refine hι.vec_ext fun a => ?_
  have e : ι a = S.Wh (seg 0 (n + 1) g) (ι (W (seg 0 (n + 1) g)⁻¹ a)) := by
    rw [S.Wh_apply, act_act, mul_inv_cancel, act_one]
  calc ⟪ι a, S.Wh (seg 0 (n + 1) g) ((S.J r).adjoint η)⟫_ℝ
      = ⟪ι (W (seg 0 (n + 1) g)⁻¹ a), (S.J r).adjoint η⟫_ℝ := by
        conv_lhs => rw [e]
        exact inner_map_of_norm_map _ (S.Wh_norm _) _ _
    _ = ⟪S.π g (S.κ (genD hW n (Function.update r n (W (seg 0 (n + 1) g)⁻¹ a)))),
          S.π g η⟫_ℝ := by
        rw [ContinuousLinearMap.adjoint_inner_right, S.J_apply,
          inner_map_of_norm_map _ (S.π_norm g)]
    _ = ⟪ι a, (S.J (tw W g r)).adjoint η⟫_ℝ := by
        rw [S.π_apply, hη, tw_update, ContinuousLinearMap.adjoint_inner_right, S.J_apply]

lemma norm_sigma_le (q r : ℕ → A) (y : S.K) (g : Γ) :
    ‖S.m (U W q n g) ((S.J (tw W g r)).adjoint y)‖ ≤ bd q n * (bd r n * ‖y‖) := by
  refine (S.m_norm _ _).trans ?_
  refine mul_le_mul (norm_U_le hW q n g) ?_ (norm_nonneg _) (bd_nonneg q n)
  refine (S.norm_adj_le _ y).trans ?_
  exact mul_le_mul_of_nonneg_right (bd_tw_le hW g r n) (norm_nonneg _)

/-- The actions on the bounded functions, value by value. -/
noncomputable def lift (hW : IsAction s W) : (ℕ → Γ) →* ((Γ →ᵇ A) →ₐ[ℝ] (Γ →ᵇ A)) where
  toFun x :=
    { toFun := fun Φ => mkB (fun b => W x (Φ b)) ‖Φ‖ fun b =>
        (hW.norm_le _ _).trans (Φ.norm_coe_le_norm b)
      map_one' := by ext b; exact map_one (W x)
      map_mul' := fun Φ Ψ => by ext b; exact map_mul (W x) (Φ b) (Ψ b)
      map_zero' := by ext b; exact map_zero (W x)
      map_add' := fun Φ Ψ => by ext b; exact map_add (W x) (Φ b) (Ψ b)
      commutes' := fun c => by ext b; exact (W x).commutes c }
  map_one' := by
    ext Φ b
    exact act_one W (Φ b)
  map_mul' x y := by
    ext Φ b
    exact (act_act W x y (Φ b)).symm

lemma lift_apply (hW : IsAction s W) (x : ℕ → Γ) (Φ : Γ →ᵇ A) (b : Γ) :
    lift hW x Φ b = W x (Φ b) := rfl

lemma lift_isAction : IsAction S.θ (lift hW) where
  inv x Φ := limitState_congr S.lim fun b => by rw [lift_apply, hW.inv]
  norm_le x Φ := (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun b =>
    (hW.norm_le _ _).trans (Φ.norm_coe_le_norm b)

/-- The value of a product of bounded functions at a point. -/
lemma prod_bcf_apply (k : ℕ) (Φ : ℕ → (Γ →ᵇ A)) (b : Γ) :
    (∏ j ∈ Finset.range k, Φ j) b = ∏ j ∈ Finset.range k, Φ j b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← ih]
    rfl

/-- The functions of the limit system. -/
noncomputable def qf (hW : IsAction s W) (n : ℕ) (q r : ℕ → A) (j : ℕ) : Γ →ᵇ A :=
  mkB (fun b => q j * W (seg (j + 1) (n + 1) b) (r j)) (‖q j‖ * ‖r j‖) fun _ =>
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hW.norm_le _ _) (norm_nonneg _))

/-- The multiplier of the limit system. -/
noncomputable def mf (hW : IsAction s W) (n : ℕ) (p : ℕ → A) : Γ →ᵇ A :=
  mkB (fun b => p n * ∏ j ∈ Finset.range n, W (seg (j + 1) (n + 1) b) (p j)) (‖p n‖ * bd p n)
    fun _ => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (norm_prod_le_bd (fun j => hW.norm_le _ (p j)) n) (norm_nonneg _))

/-- The computation behind the reduction to `n` factors: it uses that the partial products of the
actions commute with the products of the remaining ones. -/
lemma key_pointwise (hW : IsAction s W) (q r p : ℕ → A) (a : A) (g b : Γ) :
    s.τ ((gen hW n (Function.update (tw W g r) n (U W q n g * a)) * gen hW n p) b)
      = s.τ (a * (mf hW n p b * U (lift hW) (qf hW n q r) n g b)) := by
  have e1 : (gen hW n (Function.update (tw W g r) n (U W q n g * a)) * gen hW n p) b
      = U W (fun j => Function.update (tw W g r) n (U W q n g * a) j * p j) (n + 1) b⁻¹ :=
    U_mul W _ p (n + 1) b⁻¹
  have e2 : U (lift hW) (qf hW n q r) n g b = U W q n g *
      ∏ j ∈ Finset.range n, W (seg 0 (j + 1) g) (W (seg (j + 1) (n + 1) b) (r j)) := by
    unfold U
    rw [prod_bcf_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [lift_apply, ← map_mul]
    rfl
  have e3 : ∏ j ∈ Finset.range n, W (seg (j + 1) (n + 1) b)
        (Function.update (tw W g r) n (U W q n g * a) j * p j)
      = (∏ j ∈ Finset.range n, W (seg 0 (j + 1) g) (W (seg (j + 1) (n + 1) b) (r j))) *
        ∏ j ∈ Finset.range n, W (seg (j + 1) (n + 1) b) (p j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.mem_range.1 hj).ne, map_mul]
    unfold tw
    rw [act_act, act_act, seg_comm]
  rw [e1, ← hW.inv (seg 0 (n + 1) b), act_U_inv, e3, e2, Function.update_self]
  change _ = s.τ (a * ((p n * ∏ j ∈ Finset.range n, W (seg (j + 1) (n + 1) b) (p j)) * _))
  congr 1
  ring

/-- For the generators `gen p` of `corrAlg` in place of `η`, the averages are images of averages of
`n` factors in the limit system. -/
theorem conv_gen (hν : ∀ N, IsProbabilityMeasure (ν N)) (IH : Converges ν n) (hι : IsL2 s ι)
    (q r p : ℕ → A) :
    Conv ν fun g => S.m (U W q n g) ((S.J (tw W g r)).adjoint (S.κ (genD hW n p))) := by
  obtain ⟨M, _, _, _, μ, hμ⟩ := S.θ.exists_isL2
  obtain ⟨mM, hmM, -⟩ := hμ.exists_mul
  -- the embedding of `L` as the constant functions, and its adjoint
  let cl : A →ₗ[ℝ] M :=
    { toFun := fun a => μ (BoundedContinuousFunction.const Γ a)
      map_add' := fun a b => by
        rw [← map_add]
        rfl
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← map_smul]
        rfl }
  have hcl : ∀ a, ‖cl a‖ ≤ 1 * ‖ι a‖ := fun a => by
    rw [one_mul]
    refine le_of_sq_le (norm_nonneg _) ?_
    change ‖μ (BoundedContinuousFunction.const Γ a)‖ ^ 2 ≤ _
    rw [hμ.norm_sq, hι.norm_sq]
    refine le_of_tendsto' (S.lim _) fun N => ?_
    haveI := hν N
    refine (Real.le_norm_self _).trans (norm_integral_le_of_bdd (ν N) fun b => ?_)
    exact (Real.norm_of_nonneg (s.nonneg a)).le
  obtain ⟨Cs, hCs⟩ : ∃ Cs : L →L[ℝ] M, ∀ a, Cs (ι a) = μ (BoundedContinuousFunction.const Γ a) :=
    ⟨cl.extendOfNorm ι, fun a => LinearMap.extendOfNorm_eq hι.dense ⟨1, hcl⟩ a⟩
  have hself : ∀ (a b : A) (x : L), ⟪ι b, S.m a x⟫_ℝ = ⟪ι (a * b), x⟫_ℝ := by
    intro a b x
    refine hι.dense.induction_on x (isClosed_eq ?_ ?_) fun c => ?_
    · exact continuous_const.inner (S.m a).continuous
    · exact continuous_const.inner continuous_id
    · rw [S.m_apply, hι.inner_eq, hι.inner_eq]
      congr 1
      ring
  have e : (fun g => S.m (U W q n g) ((S.J (tw W g r)).adjoint (S.κ (genD hW n p)))) = fun g =>
      (Cs.adjoint ∘L mM (mf hW n p)) (μ (U (lift hW) (qf hW n q r) n g)) := by
    funext g
    refine hι.vec_ext fun a => ?_
    rw [hself, ContinuousLinearMap.adjoint_inner_right, S.J_apply, S.hκ.inner_eq,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hCs, hmM,
      hμ.inner_eq]
    exact limitState_congr S.lim fun b => key_pointwise hW q r p a g b
  rw [e]
  obtain ⟨F, hF⟩ := IH (Γ →ᵇ A) S.θ M μ hμ (lift hW) S.lift_isAction (qf hW n q r)
  exact ⟨_, hF.clm hν ⟨_, fun g => (hμ.norm_le _).trans (norm_U_le S.lift_isAction _ n g)⟩ _⟩

/-- The same for all elements of `corrAlg`. -/
theorem conv_corrAlg (hν : ∀ N, IsProbabilityMeasure (ν N)) (IH : Converges ν n) (hι : IsL2 s ι)
    (q r : ℕ → A) (d : corrAlg hW n) :
    Conv ν fun g => S.m (U W q n g) ((S.J (tw W g r)).adjoint (S.κ d)) := by
  obtain ⟨d, hd⟩ := d
  refine Submodule.span_induction
    (p := fun x hx => Conv ν fun g =>
      S.m (U W q n g) ((S.J (tw W g r)).adjoint (S.κ ⟨x, hx⟩))) ?_ ?_ ?_ ?_ hd
  · rintro _ ⟨p, rfl⟩
    exact S.conv_gen hν IH hι q r p
  · refine ⟨0, ?_⟩
    have e : (fun g => S.m (U W q n g) ((S.J (tw W g r)).adjoint
        (S.κ (⟨0, Submodule.zero_mem _⟩ : corrAlg hW n)))) = fun _ => 0 := by
      funext g
      have h0 : (⟨0, Submodule.zero_mem _⟩ : corrAlg hW n) = 0 := rfl
      rw [h0, map_zero, map_zero, map_zero]
    rw [e]
    exact convTo_const hν 0
  · rintro x y hx hy ⟨F, hF⟩ ⟨F', hF'⟩
    refine ⟨F + F', ?_⟩
    have e : (fun g => S.m (U W q n g) ((S.J (tw W g r)).adjoint
        (S.κ (⟨x + y, Submodule.add_mem _ hx hy⟩ : corrAlg hW n)))) = fun g =>
        S.m (U W q n g) ((S.J (tw W g r)).adjoint (S.κ (⟨x, hx⟩ : corrAlg hW n)))
        + S.m (U W q n g) ((S.J (tw W g r)).adjoint (S.κ (⟨y, hy⟩ : corrAlg hW n))) := by
      funext g
      have h0 : (⟨x + y, Submodule.add_mem _ hx hy⟩ : corrAlg hW n)
        = (⟨x, hx⟩ : corrAlg hW n) + (⟨y, hy⟩ : corrAlg hW n) := rfl
      rw [h0, map_add, map_add, map_add]
    rw [e]
    exact hF.add hν ⟨_, S.norm_sigma_le q r _⟩ ⟨_, S.norm_sigma_le q r _⟩ hF'
  · rintro c x hx ⟨F, hF⟩
    refine ⟨c • F, ?_⟩
    have e : (fun g => S.m (U W q n g) ((S.J (tw W g r)).adjoint
        (S.κ (⟨c • x, Submodule.smul_mem _ c hx⟩ : corrAlg hW n)))) = fun g =>
        c • S.m (U W q n g) ((S.J (tw W g r)).adjoint (S.κ (⟨x, hx⟩ : corrAlg hW n))) := by
      funext g
      have h0 : (⟨c • x, Submodule.smul_mem _ c hx⟩ : corrAlg hW n)
        = c • (⟨x, hx⟩ : corrAlg hW n) := rfl
      rw [h0, map_smul, map_smul, map_smul]
    rw [e]
    exact hF.const_smul hν ⟨_, S.norm_sigma_le q r _⟩ c

/-- If the last function is `(J r)† η` with `η` invariant, the averages converge. -/
theorem conv_sigma (hν : ∀ N, IsProbabilityMeasure (ν N)) (IH : Converges ν n) (hι : IsL2 s ι)
    (q r : ℕ → A) {η : S.K} (hη : ∀ g, S.π g η = η) : Conv ν (S.w q ((S.J r).adjoint η)) := by
  have e : S.w q ((S.J r).adjoint η) = fun g =>
      S.m (U W q n g) ((S.J (tw W g r)).adjoint η) := by
    funext g
    unfold w
    rw [S.Wh_adj hι r hη g]
  rw [e]
  refine conv_of_approx hν ⟨_, S.norm_sigma_le q r η⟩ fun δ hδ => ?_
  obtain ⟨C, hC⟩ : ∃ C, C = bd q n * bd r n := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ mul_nonneg (bd_nonneg q n) (bd_nonneg r n)
  obtain ⟨d, hd⟩ := S.hκ.dense.exists_dist_lt η (show 0 < δ / (C + 1) by positivity)
  rw [dist_eq_norm] at hd
  refine ⟨_, ⟨_, S.norm_sigma_le q r (S.κ d)⟩, S.conv_corrAlg hν IH hι q r d, fun g => ?_⟩
  rw [← map_sub, ← map_sub]
  refine (S.norm_sigma_le q r _ g).trans ?_
  rw [← mul_assoc, ← hC]
  calc C * ‖η - S.κ d‖ ≤ C * (δ / (C + 1)) := mul_le_mul_of_nonneg_left hd.le hC0
    _ ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith

/-! ### Step 3: all functions are good -/

/-- The vectors that can be the last function of a product with converging averages. -/
def good (hν : ∀ N, IsProbabilityMeasure (ν N)) : Submodule ℝ L where
  carrier := {f | ∀ q, Conv ν (S.w q f)}
  zero_mem' := fun q => ⟨0, by
    have e : S.w q 0 = fun _ => 0 := by
      funext g
      unfold w
      rw [map_zero, map_zero]
    rw [e]
    exact convTo_const hν 0⟩
  add_mem' := by
    intro f f' hf hf' q
    obtain ⟨F, hF⟩ := hf q
    obtain ⟨F', hF'⟩ := hf' q
    refine ⟨F + F', ?_⟩
    have e : S.w q (f + f') = fun g => S.w q f g + S.w q f' g := funext (S.w_add q f f')
    rw [e]
    exact hF.add hν ⟨_, S.norm_w_le q f⟩ ⟨_, S.norm_w_le q f'⟩ hF'
  smul_mem' := by
    intro c f hf q
    obtain ⟨F, hF⟩ := hf q
    refine ⟨c • F, ?_⟩
    have e : S.w q (c • f) = fun g => c • S.w q f g := funext (S.w_smul q c f)
    rw [e]
    exact hF.const_smul hν ⟨_, S.norm_w_le q f⟩ c

lemma isClosed_good (hν : ∀ N, IsProbabilityMeasure (ν N)) : IsClosed (S.good hν : Set L) := by
  refine isClosed_of_closure_subset fun f hf q => ?_
  refine conv_of_approx hν ⟨_, S.norm_w_le q f⟩ fun δ hδ => ?_
  have hb := bd_nonneg q n
  obtain ⟨f', hf', hd⟩ := Metric.mem_closure_iff.1 hf (δ / (bd q n + 1)) (by positivity)
  rw [dist_eq_norm] at hd
  refine ⟨S.w q f', ⟨_, S.norm_w_le q f'⟩, hf' q, fun g => ?_⟩
  rw [← S.w_sub]
  refine (S.norm_w_le q _ g).trans ?_
  calc bd q n * ‖f - f'‖ ≤ bd q n * (δ / (bd q n + 1)) := mul_le_mul_of_nonneg_left hd.le hb
    _ ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith

theorem good_eq_top (hν : Averaging ν) (IH : Converges ν n) (hι : IsL2 s ι) :
    S.good hν.prob = ⊤ := by
  haveI : CompleteSpace (S.good hν.prob) := (S.isClosed_good hν.prob).completeSpace_coe
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal'] at hf
  have h : f ∈ S.good hν.prob := fun q => ⟨0, S.conv_of_orth hν hι f
    (fun r η hη => hf _ fun q' => S.conv_sigma hν.prob IH hι q' r hη) q⟩
  exact inner_self_eq_zero.1 (hf f h)

end Setup

/-- The induction step. -/
theorem converges_succ (hν : Averaging ν) (IH : Converges ν n) : Converges ν (n + 1) := by
  intro A _ _ s L _ _ _ ι hι W hW f
  obtain ⟨S⟩ := exists_setup hν.prob IH hι hW
  have h : ι (f n) ∈ S.good hν.prob := by
    rw [S.good_eq_top hν IH hι]
    exact Submodule.mem_top
  have e : (fun g => ι (U W f (n + 1) g)) = S.w f (ι (f n)) := by
    funext g
    rw [S.w_apply, Function.update_eq_self]
  rw [e]
  exact h f

/-- **Averages of products along commuting actions converge**, for every number of factors, every
countable group, and all averaging measures with the two properties `Averaging`. -/
theorem converges (hν : Averaging ν) (n : ℕ) : Converges ν n := by
  induction n with
  | zero =>
    intro A _ _ s L _ _ _ ι hι W hW f
    refine ⟨ι 1, ?_⟩
    have e : (fun g => ι (U W f 0 g)) = fun _ => ι 1 := rfl
    rw [e]
    exact convTo_const hν.prob _
  | succ n ih => exact converges_succ hν ih

/-- The limit does not depend on the averaging measures. -/
theorem limit_unique {ν' : ℕ → Measure Γ} (hν : ∀ N, IsProbabilityMeasure (ν N))
    (hν' : Averaging ν') (hι : IsL2 s ι) (hW : IsAction s W) (f : ℕ → A) (n : ℕ) {F F' : L}
    (h : ConvTo ν (fun g => ι (U W f n g)) F) (h' : ConvTo ν' (fun g => ι (U W f n g)) F') :
    F = F' := by
  refine hι.vec_ext fun a => ?_
  obtain ⟨p, hp0, hp⟩ : ∃ p : ℕ → A, p 0 = a ∧ ∀ j, p (j + 1) = f j :=
    ⟨fun j => Nat.casesOn j a f, rfl, fun _ => rfl⟩
  have hW' := hW.comp unshiftHom
  have hWW : (W.comp unshiftHom).comp shiftHom = W := by
    rw [MonoidHom.comp_assoc, unshiftHom_comp_shiftHom, MonoidHom.comp_id]
  have e : (fun g => s.τ (U (W.comp unshiftHom) p (n + 1) g)) = fun g =>
      innerSL ℝ (ι a) (ι (U W f n g)) := by
    funext g
    change _ = ⟪ι a, ι (U W f n g)⟫_ℝ
    rw [hι.inner_eq, corr_left hW', hWW, hp0]
    simp only [hp]
  have hb : ∃ C, ∀ g, ‖ι (U W f n g)‖ ≤ C :=
    ⟨_, fun g => (hι.norm_le _).trans (norm_U_le hW f n g)⟩
  have h1 : ConvTo ν (fun g => s.τ (U (W.comp unshiftHom) p (n + 1) g)) ⟪ι a, F⟫_ℝ := by
    rw [e]
    exact h.clm hν hb (innerSL ℝ (ι a))
  have h2 : ConvTo ν' (fun g => s.τ (U (W.comp unshiftHom) p (n + 1) g)) ⟪ι a, F'⟫_ℝ := by
    rw [e]
    exact h'.clm hν'.prob hb (innerSL ℝ (ι a))
  obtain ⟨c, -, hc⟩ := corr_conv hν'.prob (converges hν' n) hι hW' p
  have hφ : ∀ g, ‖s.τ (U (W.comp unshiftHom) p (n + 1) g)‖ ≤ bd p (n + 1) := fun g =>
    (hι.abs_le _).trans (norm_U_le hW' p (n + 1) g)
  rw [mean_unique hν hν'.prob hφ h1 hc, mean_unique hν'.prob hν'.prob hφ h2 hc]

end Step

end GroupApproximation.MultipleAverages
