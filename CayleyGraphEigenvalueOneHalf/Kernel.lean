/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CayleyGraphEigenvalueOneHalf.Spectral

/-!
# A vector in the kernel, from an inequality between traces

`G` is a group, `L2 G = ℓ²(G, ℂ)`, and `rep : ℤ[G] → B(ℓ²(G))` is the left regular
representation. Let `P`, `f`, `t` be elements of `ℤ[G]` with `P = P*`, `P² = D P`, `f = f*`,
`f² = d f`, `f t = d t`, `t P = D t`. So `P / D` and `f / d` are projections and `t` maps the
range of the first to the range of the second. If the trace of `P / D` is larger than the
trace of `f / d`, then some nonzero `ξ` has `P ξ = D ξ` and `t ξ = 0`.

The usual reason is the dimension theory of von Neumann algebras. Here is a direct proof: with
`R = k - t* t` and `R' = k - t t*` the numbers `d τ(P Rⁿ) - D τ(f R'ⁿ)` are `kⁿ` times the first
one, `τ(f R'²ⁿ)` is a sum of squares, and the mean ergodic theorem for the contraction
`(1 - t* t / k)²` gives the vector.
-/

@[expose] public section

set_option autoImplicit false

namespace CayleyGraphEigenvalueOneHalf

open Filter Topology
open scoped InnerProductSpace

noncomputable section

/-! ## Operators on a Hilbert space -/

section Ergodic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The operator `1 - T* T / k`. -/
def damp (T : E →L[ℂ] E) (k : ℝ) : E →L[ℂ] E :=
  1 - ((k⁻¹ : ℝ) : ℂ) • (T.adjoint ∘L T)

lemma damp_apply (T : E →L[ℂ] E) (k : ℝ) (x : E) :
    damp T k x = x - ((k⁻¹ : ℝ) : ℂ) • T.adjoint (T x) := rfl

lemma norm_damp_sq_le (T : E →L[ℂ] E) {k : ℝ} (hk : 0 < k) (hT : ‖T‖ ^ 2 ≤ k) (x : E) :
    ‖damp T k x‖ ^ 2 ≤ ‖x‖ ^ 2 - k⁻¹ * ‖T x‖ ^ 2 := by
  have hk' : 0 ≤ k⁻¹ := (inv_pos.2 hk).le
  have h1 : ‖T.adjoint (T x)‖ ^ 2 ≤ k * ‖T x‖ ^ 2 := by
    have h : ‖T.adjoint (T x)‖ ≤ ‖T‖ * ‖T x‖ := by
      have h0 := (T.adjoint).le_opNorm (T x)
      rwa [LinearIsometryEquiv.norm_map] at h0
    calc ‖T.adjoint (T x)‖ ^ 2 ≤ (‖T‖ * ‖T x‖) ^ 2 := by gcongr
      _ = ‖T‖ ^ 2 * ‖T x‖ ^ 2 := by ring
      _ ≤ k * ‖T x‖ ^ 2 := by gcongr
  have h2 : RCLike.re ⟪x, ((k⁻¹ : ℝ) : ℂ) • T.adjoint (T x)⟫_ℂ = k⁻¹ * ‖T x‖ ^ 2 := by
    rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
    have h3 : (⟪T x, T x⟫_ℂ).re = ‖T x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (T x)
    change (((k⁻¹ : ℝ) : ℂ) * ⟪T x, T x⟫_ℂ).re = _
    rw [Complex.re_ofReal_mul, h3]
  have h4 : ‖((k⁻¹ : ℝ) : ℂ) • T.adjoint (T x)‖ ^ 2 ≤ k⁻¹ * ‖T x‖ ^ 2 := by
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hk']
    calc k⁻¹ ^ 2 * ‖T.adjoint (T x)‖ ^ 2 ≤ k⁻¹ ^ 2 * (k * ‖T x‖ ^ 2) := by gcongr
      _ = k⁻¹ * ‖T x‖ ^ 2 := by field_simp
  rw [damp_apply, norm_sub_sq (𝕜 := ℂ), h2]
  linarith

lemma norm_damp_le_one (T : E →L[ℂ] E) {k : ℝ} (hk : 0 < k) (hT : ‖T‖ ^ 2 ≤ k) :
    ‖damp T k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have h := norm_damp_sq_le T hk hT x
  have h' : 0 ≤ k⁻¹ * ‖T x‖ ^ 2 := mul_nonneg (inv_pos.2 hk).le (sq_nonneg _)
  rw [one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

omit [CompleteSpace E] in
lemma iterate_eq_pow (S : E →L[ℂ] E) (n : ℕ) (x : E) : S^[n] x = (S ^ n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, pow_succ]; rfl

/-- If the numbers `⟨y, (1 - T* T / k)²ⁿ e⟩` stay above some `δ > 0`, then `T` has a kernel
vector that is not orthogonal to `y`. -/
lemma exists_kernel_vector (T : E →L[ℂ] E) {k δ : ℝ} (hk : 0 < k) (hT : ‖T‖ ^ 2 ≤ k)
    (hδ : 0 < δ) (e y : E) (h : ∀ n : ℕ, δ ≤ (⟪y, ((damp T k ^ 2) ^ n) e⟫_ℂ).re) :
    ∃ η : E, T η = 0 ∧ ⟪y, η⟫_ℂ ≠ 0 := by
  obtain ⟨S, hS⟩ : ∃ S : E →L[ℂ] E, S = damp T k ^ 2 := ⟨_, rfl⟩
  have hS1 : ‖S‖ ≤ 1 := by
    rw [hS]
    exact (norm_pow_le' _ (by norm_num)).trans
      (pow_le_one₀ (norm_nonneg _) (norm_damp_le_one T hk hT))
  have hex : ∃ η : E, S η = η ∧
      Tendsto (fun n => birkhoffAverage ℂ S _root_.id n e) atTop (𝓝 η) := by
    have h9 := SetLike.coe_mem ((S.eqLocus (1 : E →L[ℂ] E)).orthogonalProjectionOnto e)
    exact ⟨_, h9, ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection S hS1 e⟩
  obtain ⟨η, hfix, hlim⟩ := hex
  refine ⟨η, ?_, ?_⟩
  · have hfix' : damp T k (damp T k η) = η := by
      rw [hS, pow_two] at hfix
      exact hfix
    have h1 := norm_damp_sq_le T hk hT η
    have h2 := norm_damp_sq_le T hk hT (damp T k η)
    rw [hfix'] at h2
    have h3 : 0 ≤ k⁻¹ * ‖T (damp T k η)‖ ^ 2 := mul_nonneg (inv_pos.2 hk).le (sq_nonneg _)
    have h4 : ‖T η‖ ^ 2 ≤ 0 := by
      by_contra hc
      have h5 := mul_pos (inv_pos.2 hk) (not_le.1 hc)
      linarith
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _)))
  · intro h0
    have hlim2 : Tendsto (fun n => (⟪y, birkhoffAverage ℂ S _root_.id n e⟫_ℂ).re) atTop
        (𝓝 (⟪y, η⟫_ℂ).re) :=
      (Complex.continuous_re.tendsto _).comp (tendsto_const_nhds.inner hlim)
    have hge : ∀ᶠ n : ℕ in atTop, δ ≤ (⟪y, birkhoffAverage ℂ S _root_.id n e⟫_ℂ).re := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h6 : birkhoffAverage ℂ S _root_.id n e =
          (((n : ℝ)⁻¹ : ℝ) : ℂ) • ∑ i ∈ Finset.range n, (S ^ i) e := by
        simp only [birkhoffAverage, birkhoffSum, _root_.id, iterate_eq_pow]
        rw [Complex.ofReal_inv, Complex.ofReal_natCast]
      rw [h6, inner_smul_right, inner_sum, Complex.re_ofReal_mul, Complex.re_sum]
      have h7 : (n : ℝ) * δ ≤ ∑ i ∈ Finset.range n, (⟪y, (S ^ i) e⟫_ℂ).re := by
        calc (n : ℝ) * δ = ∑ _i ∈ Finset.range n, δ := by simp
          _ ≤ _ := Finset.sum_le_sum fun i _ => by rw [hS]; exact h i
      calc δ = (n : ℝ)⁻¹ * (n * δ) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h7 (inv_pos.2 hn').le
    have h8 := ge_of_tendsto hlim2 hge
    rw [h0, Complex.zero_re] at h8
    linarith

end Ergodic

/-! ## The involution and the trace of a group ring -/

section GroupRing

variable {R : Type*} [CommRing R] {G : Type*} [Group G]

/-- Induction for elements of a group ring. -/
@[elab_as_elim]
lemma group_ring_induction {p : MonoidAlgebra R G → Prop} (a : MonoidAlgebra R G)
    (of : ∀ g, p (MonoidAlgebra.of R G g)) (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (r : R) (x), p x → p (r • x)) : p a :=
  MonoidAlgebra.induction_on a of add smul

/-- The involution `g ↦ g⁻¹` of the group ring. -/
def adj : MonoidAlgebra R G ≃ₗ[R] MonoidAlgebra R G :=
  MonoidAlgebra.mapDomainLinearEquiv R R (Equiv.inv G)

@[simp]
lemma adj_single (g : G) (r : R) :
    adj (MonoidAlgebra.single g r) = MonoidAlgebra.single g⁻¹ r := by
  simp [adj]

lemma adj_coeff (a : MonoidAlgebra R G) (g : G) : (adj a).coeff g = a.coeff g⁻¹ := by
  simp [adj, MonoidAlgebra.coeff_mapDomainLinearEquiv, Finsupp.equivMapDomain_apply]

lemma adj_mul (a b : MonoidAlgebra R G) : adj (a * b) = adj b * adj a := by
  induction a using group_ring_induction with
  | of g => ?_
  | add x y hx hy => ?_
  | smul r x hx => ?_
  · induction b using group_ring_induction with
    | of h => ?_
    | add x y hx hy => ?_
    | smul r x hx => ?_
    · simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]
    · rw [mul_add, map_add, hx, hy, map_add, add_mul]
    · rw [mul_smul_comm, map_smul, hx, map_smul, smul_mul_assoc]
  · rw [add_mul, map_add, hx, hy, map_add, mul_add]
  · rw [smul_mul_assoc, map_smul, hx, map_smul, mul_smul_comm]

lemma adj_adj (a : MonoidAlgebra R G) : adj (adj a) = a := by
  induction a using group_ring_induction with
  | of g => ?_
  | add x y hx hy => ?_
  | smul r x hx => ?_
  · simp [MonoidAlgebra.of_apply]
  · rw [map_add, map_add, hx, hy]
  · rw [map_smul, map_smul, hx]

lemma adj_one : adj (1 : MonoidAlgebra R G) = 1 := by
  rw [MonoidAlgebra.one_def, adj_single, inv_one]

lemma adj_pow (a : MonoidAlgebra R G) (n : ℕ) : adj (a ^ n) = adj a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, adj_one]
  | succ n ih => rw [pow_succ, adj_mul, ih, ← pow_succ']

/-- The trace: the coefficient at the identity. -/
def tau : MonoidAlgebra R G →ₗ[R] R :=
  (Finsupp.lapply (1 : G)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

lemma tau_apply (a : MonoidAlgebra R G) : tau a = a.coeff 1 := rfl

lemma tau_mul_comm (a b : MonoidAlgebra R G) : tau (a * b) = tau (b * a) := by
  rw [tau_apply, tau_apply, MonoidAlgebra.coeff_mul_apply_left a b 1,
    MonoidAlgebra.coeff_mul_apply_right b a 1]
  refine Finsupp.sum_congr fun h _ => ?_
  change a.coeff h * b.coeff (h⁻¹ * 1) = b.coeff (1 * h⁻¹) * a.coeff h
  rw [mul_one, one_mul, mul_comm]

lemma tau_adj_mul_self (a : MonoidAlgebra ℤ G) :
    tau (adj a * a) = ∑ g ∈ a.coeff.support, a.coeff g ^ 2 := by
  rw [tau_mul_comm, tau_apply, MonoidAlgebra.coeff_mul_apply_left]
  refine Finset.sum_congr rfl fun g _ => ?_
  change a.coeff g * (adj a).coeff (g⁻¹ * 1) = _
  rw [adj_coeff, mul_one, inv_inv, pow_two]

lemma tau_adj_mul_self_nonneg (a : MonoidAlgebra ℤ G) : 0 ≤ tau (adj a * a) := by
  rw [tau_adj_mul_self]
  exact Finset.sum_nonneg fun g _ => sq_nonneg _

lemma tau_adj_mul_self_pos {a : MonoidAlgebra ℤ G} (ha : a ≠ 0) : 0 < tau (adj a * a) := by
  rw [tau_adj_mul_self]
  have h : a.coeff ≠ 0 := fun h => ha (MonoidAlgebra.coeff_eq_zero.1 h)
  obtain ⟨g, hg⟩ := Finsupp.support_nonempty_iff.2 h
  exact Finset.sum_pos' (fun g _ => sq_nonneg _)
    ⟨g, hg, by have := Finsupp.mem_support_iff.1 hg; positivity⟩

/-- Two traces that move in step. -/
lemma trace_step (P f t : MonoidAlgebra ℤ G) (D d k : ℤ) (hP : adj P = P)
    (htP : t * P = D • t) (hft : f * t = d • t) (n : ℕ) :
    d * tau (P * (k • 1 - adj t * t) ^ n) - D * tau (f * (k • 1 - t * adj t) ^ n) =
      k ^ n * (d * tau P - D * tau f) := by
  have hPs : P * adj t = D • adj t := by
    have h := congrArg adj htP
    rwa [adj_mul, hP, map_smul] at h
  have hcomm : SemiconjBy (adj t) (k • 1 - t * adj t) (k • 1 - adj t * t) := by
    change adj t * (k • 1 - t * adj t) = (k • 1 - adj t * t) * adj t
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mul_assoc]
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : P * (k • 1 - adj t * t) ^ (n + 1) =
        k • (P * (k • 1 - adj t * t) ^ n) - D • (adj t * (t * (k • 1 - adj t * t) ^ n)) := by
      rw [pow_succ', ← mul_assoc, mul_sub, mul_smul_comm, mul_one, ← mul_assoc, hPs, sub_mul,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_assoc]
    have h2 : f * (k • 1 - t * adj t) ^ (n + 1) =
        k • (f * (k • 1 - t * adj t) ^ n) - d • (t * (adj t * (k • 1 - t * adj t) ^ n)) := by
      rw [pow_succ', ← mul_assoc, mul_sub, mul_smul_comm, mul_one, ← mul_assoc, hft, sub_mul,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_assoc]
    have h3 : tau (t * (adj t * (k • 1 - t * adj t) ^ n)) =
        tau (adj t * (t * (k • 1 - adj t * t) ^ n)) := by
      rw [(hcomm.pow_right n).eq, ← mul_assoc, tau_mul_comm]
    rw [h1, h2, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul, h3]
    simp only [smul_eq_mul]
    rw [pow_succ]
    linear_combination k * ih

lemma trace_lower_bound (P f t : MonoidAlgebra ℤ G) (D d k : ℤ) (hP : adj P = P)
    (hf : adj f = f) (htP : t * P = D • t) (hft : f * t = d • t) (hff : f * f = d • f)
    (hD : 0 ≤ D) (hd : 0 < d) (n : ℕ) :
    k ^ (2 * n) * (d * tau P - D * tau f) ≤ d * tau (P * (k • 1 - adj t * t) ^ (2 * n)) := by
  have h := trace_step P f t D d k hP htP hft (2 * n)
  obtain ⟨Q, hQ⟩ : ∃ Q : MonoidAlgebra ℤ G, Q = (k • 1 - t * adj t) ^ n := ⟨_, rfl⟩
  have hQs : adj Q = Q := by
    rw [hQ, adj_pow, map_sub, map_smul, adj_one, adj_mul, adj_adj]
  have h1 : d * tau (f * (k • 1 - t * adj t) ^ (2 * n)) = tau (adj (Q * f) * (Q * f)) := by
    have h2 : (k • 1 - t * adj t) ^ (2 * n) = Q * Q := by rw [hQ, two_mul, pow_add]
    rw [h2]
    calc d * tau (f * (Q * Q)) = tau ((d • f) * (Q * Q)) := by
          rw [smul_mul_assoc, map_smul, smul_eq_mul]
      _ = tau (f * (f * (Q * Q))) := by rw [← hff, mul_assoc]
      _ = tau (f * (Q * Q) * f) := tau_mul_comm _ _
      _ = tau (adj (Q * f) * (Q * f)) := by
          rw [adj_mul, hf, hQs]
          simp only [mul_assoc]
  have h3 : 0 ≤ tau (f * (k • 1 - t * adj t) ^ (2 * n)) := by
    have h4 := tau_adj_mul_self_nonneg (Q * f)
    rw [← h1] at h4
    by_contra hc
    have h6 := mul_neg_of_pos_of_neg hd (not_le.1 hc)
    linarith
  have h5 := mul_nonneg hD h3
  linarith

end GroupRing

/-! ## The left regular representation -/

/-- The Hilbert space `ℓ²(V, ℂ)`. -/
abbrev L2 (V : Type*) := lp (fun _ : V => ℂ) 2

section Permutation

variable {V : Type*}

lemma memℓp_perm (σ : Equiv.Perm V) (f : L2 V) : Memℓp (fun x => f (σ x)) 2 := by
  apply memℓp_gen
  exact σ.summable_iff.2 ((memℓp_gen_iff (by norm_num)).1 (lp.memℓp f))

/-- `(permIso σ f)(x) = f(σ x)`, as a linear isometry. -/
def permIso (σ : Equiv.Perm V) : L2 V →ₗᵢ[ℂ] L2 V where
  toFun f := ⟨fun x => f (σ x), memℓp_perm σ f⟩
  map_add' _ _ := lp.ext (funext fun _ => rfl)
  map_smul' _ _ := lp.ext (funext fun _ => rfl)
  norm_map' f := by
    have h2 : 0 < (2 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
    congr 1
    exact σ.tsum_eq fun x => ‖f x‖ ^ (2 : ENNReal).toReal

/-- The same as a bounded operator. -/
def permOp (σ : Equiv.Perm V) : L2 V →L[ℂ] L2 V := (permIso σ).toContinuousLinearMap

lemma permOp_apply (σ : Equiv.Perm V) (f : L2 V) (x : V) : permOp σ f x = f (σ x) := rfl

lemma inner_permOp (σ : Equiv.Perm V) (f h : L2 V) :
    ⟪permOp σ f, h⟫_ℂ = ⟪f, permOp σ.symm h⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← σ.tsum_eq fun x => ⟪f x, permOp σ.symm h x⟫_ℂ]
  refine tsum_congr fun x => ?_
  change ⟪f (σ x), h x⟫_ℂ = ⟪f (σ x), h (σ.symm (σ x))⟫_ℂ
  rw [Equiv.symm_apply_apply]

end Permutation

section Regular

variable {G : Type*} [Group G]

/-- The left translations of `ℓ²(G)`: `(shift g f)(x) = f(g⁻¹ x)`. -/
def shift : G →* (L2 G →L[ℂ] L2 G) where
  toFun g := permOp (Equiv.mulLeft g⁻¹)
  map_one' := by
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
    change f (1⁻¹ * x) = f x
    rw [inv_one, one_mul]
  map_mul' g h := by
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
    change f ((g * h)⁻¹ * x) = f (h⁻¹ * (g⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

lemma shift_apply (g : G) (f : L2 G) (x : G) : shift g f x = f (g⁻¹ * x) := rfl

lemma inner_shift (g : G) (f h : L2 G) : ⟪shift g f, h⟫_ℂ = ⟪f, shift g⁻¹ h⟫_ℂ := by
  change ⟪permOp (Equiv.mulLeft g⁻¹) f, h⟫_ℂ = ⟪f, permOp (Equiv.mulLeft g⁻¹⁻¹) h⟫_ℂ
  rw [inner_permOp, Equiv.mulLeft_symm]

/-- The left regular representation of the integral group ring. -/
def rep : MonoidAlgebra ℤ G →ₐ[ℤ] (L2 G →L[ℂ] L2 G) :=
  MonoidAlgebra.lift ℤ (L2 G →L[ℂ] L2 G) G shift

lemma rep_of (g : G) : rep (MonoidAlgebra.of ℤ G g) = shift g :=
  MonoidAlgebra.lift_of shift g

lemma rep_zsmul_apply (r : ℤ) (a : MonoidAlgebra ℤ G) (f : L2 G) :
    rep (r • a) f = (r : ℂ) • rep a f := by
  rw [map_smul, Int.cast_smul_eq_zsmul]
  rfl

lemma inner_rep (a : MonoidAlgebra ℤ G) (f h : L2 G) :
    ⟪rep a f, h⟫_ℂ = ⟪f, rep (adj a) h⟫_ℂ := by
  induction a using group_ring_induction with
  | of g => ?_
  | add x y hx hy => ?_
  | smul r x hx => ?_
  · have h1 : adj (MonoidAlgebra.of ℤ G g) = MonoidAlgebra.of ℤ G g⁻¹ := by
      simp [MonoidAlgebra.of_apply]
    rw [h1, rep_of, rep_of, inner_shift]
  · rw [map_add, map_add, map_add, op_add, op_add,
      inner_add_left, inner_add_right, hx, hy]
  · rw [map_smul adj, rep_zsmul_apply, rep_zsmul_apply, inner_smul_left, inner_smul_right, hx]
    simp

lemma rep_adj (a : MonoidAlgebra ℤ G) : rep (adj a) = (rep a).adjoint := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f h
  rw [inner_rep, adj_adj]

open scoped Classical in
/-- The unit vector at the identity. -/
def delta : L2 G := lp.single 2 (1 : G) (1 : ℂ)

lemma delta_one : (delta : L2 G) 1 = 1 := by
  classical
  rw [delta, lp.single_apply]
  simp

lemma delta_of_ne {x : G} (h : x ≠ 1) : (delta : L2 G) x = 0 := by
  classical
  rw [delta, lp.single_apply]
  simp [h]

/-- The representation as a sum. -/
lemma rep_apply (a : MonoidAlgebra ℤ G) (f : L2 G) (x : G) :
    rep a f x = a.coeff.sum fun g r => (r : ℂ) * f (g⁻¹ * x) := by
  induction a using group_ring_induction with
  | of g => ?_
  | add b c hb hc => ?_
  | smul r b hb => ?_
  · rw [rep_of, shift_apply, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp)]
    simp
  · rw [map_add]
    change rep b f x + rep c f x = _
    rw [hb, hc, MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (by simp)]
    intro g r s
    rw [Int.cast_add, add_mul]
  · rw [rep_zsmul_apply]
    change (r : ℂ) * rep b f x = _
    rw [hb, MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (by simp), Finsupp.mul_sum]
    refine Finsupp.sum_congr fun g _ => ?_
    rw [smul_eq_mul, Int.cast_mul, mul_assoc]

lemma rep_delta (a : MonoidAlgebra ℤ G) (x : G) : rep a delta x = (a.coeff x : ℂ) := by
  classical
  induction a using group_ring_induction with
  | of g => ?_
  | add b c hb hc => ?_
  | smul r b hb => ?_
  · rw [rep_of, shift_apply, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]
    by_cases h : x = g
    · subst h
      rw [inv_mul_cancel, delta_one]
      simp
    · have h1 : g⁻¹ * x ≠ 1 := fun h2 => h (inv_mul_eq_one.1 h2).symm
      rw [delta_of_ne h1]
      simp [h]
  · rw [map_add]
    change rep b delta x + rep c delta x = _
    rw [hb, hc, MonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add]
  · rw [rep_zsmul_apply]
    change (r : ℂ) * rep b delta x = _
    rw [hb, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul]

lemma inner_delta (f : L2 G) : ⟪delta, f⟫_ℂ = f 1 := by
  classical
  rw [delta, lp.inner_single_left]
  simp

/-- **The vector.** If the trace of `P / D` is larger than the trace of `f / d`, then `t` has a
kernel in the range of `P`. -/
theorem exists_vector (P f t : MonoidAlgebra ℤ G) (D d : ℤ) (hP : adj P = P) (hf : adj f = f)
    (hPP : P * P = D • P) (hff : f * f = d • f) (htP : t * P = D • t) (hft : f * t = d • t)
    (hD : 0 ≤ D) (hd : 0 < d) (htr : 0 < d * tau P - D * tau f) :
    ∃ ξ : L2 G, ξ ≠ 0 ∧ rep P ξ = (D : ℂ) • ξ ∧ rep t ξ = 0 := by
  obtain ⟨k, hk⟩ := exists_nat_ge (max 1 (‖rep t‖ ^ 2))
  have hk1 : (0 : ℝ) < k := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hk)
  have hkt : ‖rep t‖ ^ 2 ≤ (k : ℝ) := (le_max_right _ _).trans hk
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = d * tau P - D * tau f := ⟨_, rfl⟩
  have hc0 : (0 : ℝ) < c := by rw [hc]; exact_mod_cast htr
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdamp : damp (rep t) k = ((k⁻¹ : ℝ) : ℂ) • rep ((k : ℤ) • 1 - adj t * t) := by
    refine ContinuousLinearMap.ext fun f => ?_
    rw [damp_apply, op_smul, map_sub, op_sub,
      rep_zsmul_apply, map_one, map_mul, rep_adj, smul_sub, smul_smul]
    have h1 : ((k⁻¹ : ℝ) : ℂ) * (((k : ℤ) : ℂ)) = 1 := by
      push_cast
      exact inv_mul_cancel₀ (by exact_mod_cast hk1.ne')
    rw [h1, one_smul]
    rfl
  have hpow : ∀ n : ℕ, (damp (rep t) k ^ 2) ^ n =
      (((k : ℝ)⁻¹ ^ (2 * n) : ℝ) : ℂ) • rep (((k : ℤ) • 1 - adj t * t) ^ (2 * n)) := by
    intro n
    rw [← pow_mul, hdamp, smul_pow, map_pow, Complex.ofReal_pow]
  obtain ⟨η, hη, hη1⟩ := exists_kernel_vector (rep t) hk1 hkt (δ := (d : ℝ)⁻¹ * c)
    (mul_pos (inv_pos.2 hd0) hc0) delta (rep P delta) (by
      intro n
      have h1 := trace_lower_bound P f t D d k hP hf htP hft hff hD hd n
      rw [← hc] at h1
      have h2 : (k : ℝ) ^ (2 * n) * c ≤
          d * (tau (P * ((k : ℤ) • 1 - adj t * t) ^ (2 * n)) : ℤ) := by exact_mod_cast h1
      rw [hpow, op_smul, inner_smul_right, inner_rep, hP,
        ← op_mul, ← map_mul, inner_delta, rep_delta, ← tau_apply,
        Complex.re_ofReal_mul, Complex.intCast_re]
      have hkn : (0 : ℝ) < (k : ℝ) ^ (2 * n) := pow_pos hk1 _
      rw [inv_pow, inv_mul_le_iff₀ hd0, mul_left_comm, ← mul_le_mul_iff_right₀ hkn,
        mul_inv_cancel_left₀ hkn.ne']
      exact h2)
  refine ⟨rep P η, ?_, ?_, ?_⟩
  · intro h0
    apply hη1
    rw [inner_rep, hP, h0, inner_zero_right]
  · rw [← op_mul, ← map_mul, hPP, rep_zsmul_apply]
  · rw [← op_mul, ← map_mul, htP, rep_zsmul_apply, hη, smul_zero]

end Regular

end

end CayleyGraphEigenvalueOneHalf
