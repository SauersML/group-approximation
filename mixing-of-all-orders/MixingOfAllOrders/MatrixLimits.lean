module

public import Mathlib

/-! # Piece 11. Bounded conjugation by matrices (Mathlib only)

`H` is a closed group of matrices, `d b ∈ H`, and conjugation by `d b` stays bounded. The limit of
these conjugations needn't be conjugation by an element of `H`. It is conjugation by an invertible
element of the algebra that `H` spans, and that is enough. No Lie algebra, no torus.

Everything is proved for the units of a finite-dimensional normed algebra. Matrices come at the end.
-/

@[expose] public section

namespace MixingOfAllOrders

open Filter Matrix
open scoped Topology

/-! ## Linear maps on a finite-dimensional space -/

section Linear

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Pointwise convergence of linear maps on a finite-dimensional space is uniform on the ball. -/
theorem exists_uniform_error (Φ : ℕ → V →ₗ[ℝ] W) (Φ₀ : V →ₗ[ℝ] W)
    (h : ∀ v, Tendsto (fun b => Φ b v) atTop (𝓝 (Φ₀ v))) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ b v, ‖Φ b v - Φ₀ v‖ ≤ ε b * ‖v‖ := by
  let B := Module.finBasis ℝ V
  let R : V →L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    LinearMap.toContinuousLinearMap B.equivFun.toLinearMap
  refine ⟨fun b => ∑ i, ‖Φ b (B i) - Φ₀ (B i)‖ * ‖R‖, ?_, fun b v => ?_⟩
  · have h1 : Tendsto (fun b => ∑ i, ‖Φ b (B i) - Φ₀ (B i)‖ * ‖R‖) atTop
        (𝓝 (∑ i, ‖Φ₀ (B i) - Φ₀ (B i)‖ * ‖R‖)) :=
      tendsto_finsetSum _ fun i _ => ((h (B i)).sub_const _).norm.mul_const _
    simpa only [sub_self, norm_zero, zero_mul, Finset.sum_const_zero] using h1
  · have h1 : Φ b v - Φ₀ v = ∑ i, B.repr v i • (Φ b (B i) - Φ₀ (B i)) := by
      conv_lhs => rw [← B.sum_repr v]
      simp only [map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
    rw [h1, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h2 : ‖B.repr v i‖ ≤ ‖R‖ * ‖v‖ := (norm_le_pi_norm (R v) i).trans (R.le_opNorm v)
    calc ‖B.repr v i • (Φ b (B i) - Φ₀ (B i))‖
        = ‖Φ b (B i) - Φ₀ (B i)‖ * ‖B.repr v i‖ := by rw [norm_smul]; exact mul_comm _ _
      _ ≤ ‖Φ b (B i) - Φ₀ (B i)‖ * (‖R‖ * ‖v‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = ‖Φ b (B i) - Φ₀ (B i)‖ * ‖R‖ * ‖v‖ := (mul_assoc _ _ _).symm

/-- A pointwise bounded family of linear maps is bounded. -/
theorem exists_uniform_bound {ι : Type*} (Ψ : ι → V →ₗ[ℝ] W)
    (h : ∀ v, ∃ C : ℝ, ∀ b, ‖Ψ b v‖ ≤ C) : ∃ K : ℝ, ∀ b v, ‖Ψ b v‖ ≤ K * ‖v‖ := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨K, hK⟩ := banach_steinhaus (g := fun b => LinearMap.toContinuousLinearMap (Ψ b)) h
  exact ⟨K, fun b v => ((LinearMap.toContinuousLinearMap (Ψ b)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hK b) (norm_nonneg v))⟩

/-- A pointwise bounded sequence of linear maps has a subsequence that converges pointwise. -/
theorem exists_subseq_tendsto [FiniteDimensional ℝ W] (Ψ : ℕ → V →ₗ[ℝ] W)
    (h : ∀ v, ∃ C : ℝ, ∀ b, ‖Ψ b v‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ v, ∃ y, Tendsto (fun b => Ψ (φ b) v) atTop (𝓝 y) := by
  let B := Module.finBasis ℝ V
  choose C hC using fun j => h (B j)
  have hbdd : Bornology.IsBounded (Set.range fun b => fun j => Ψ b (B j)) := by
    refine isBounded_iff_forall_norm_le.2 ⟨∑ j, |C j|, ?_⟩
    rintro _ ⟨b, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg (C j))).2 fun j => ?_
    exact ((hC j b).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg (C j))
        (Finset.mem_univ j))
  obtain ⟨y, -, φ, hφ, hy⟩ := tendsto_subseq_of_bounded hbdd fun b => Set.mem_range_self b
  refine ⟨φ, hφ, fun v => ⟨∑ j, B.repr v j • y j, ?_⟩⟩
  have h1 : ∀ b, ∑ j, B.repr v j • Ψ (φ b) (B j) = Ψ (φ b) v := fun b => by
    conv_rhs => rw [← B.sum_repr v]
    simp only [map_sum, map_smul]
  refine Tendsto.congr h1 (tendsto_finsetSum _ fun j _ => ?_)
  exact (tendsto_pi_nhds.1 hy j).const_smul _

/-- 11.1 If linear maps converge and their kernels don't get smaller in the limit than they were,
then every vector of the limit's kernel is a limit of vectors of the kernels. Proof. Let `C` be a
complement of `ker Φ₀`. On `C` the map `Φ₀` is bounded below, so for large `b` also `Φ b`, with a
fixed bound. So `C ∩ ker (Φ b) = 0`, and by dimension `V = ker (Φ b) ⊕ C`. Write `v = w b + r b`.
Then `Φ b (r b) = Φ b v → Φ₀ v = 0`, so `r b → 0`. -/
theorem exists_tendsto_mem_ker (Φ : ℕ → V →ₗ[ℝ] W) (Φ₀ : V →ₗ[ℝ] W)
    (h : ∀ v, Tendsto (fun b => Φ b v) atTop (𝓝 (Φ₀ v)))
    (hdim : ∀ b, Module.finrank ℝ (LinearMap.ker Φ₀) ≤ Module.finrank ℝ (LinearMap.ker (Φ b)))
    {v : V} (hv : Φ₀ v = 0) :
    ∃ w : ℕ → V, (∀ᶠ b in atTop, Φ b (w b) = 0) ∧ Tendsto w atTop (𝓝 v) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker Φ₀)
  obtain ⟨ε, hε, hΦ⟩ := exists_uniform_error Φ Φ₀ h
  have hinj : LinearMap.ker (Φ₀.domRestrict C) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (Submodule.disjoint_def.1 hC.disjoint (x : V) (LinearMap.mem_ker.2 hx) x.2)
  obtain ⟨K, -, hK⟩ := (Φ₀.domRestrict C).exists_antilipschitzWith hinj
  have hK' : ∀ x ∈ C, ‖x‖ ≤ K * ‖Φ₀ x‖ := by
    intro x hx
    have h1 := hK.le_mul_dist (⟨x, hx⟩ : C) 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h1
    exact h1
  have hev : ∀ᶠ b in atTop, (K : ℝ) * ε b ≤ 1 / 2 := by
    have h1 : Tendsto (fun b => (K : ℝ) * ε b) atTop (𝓝 ((K : ℝ) * 0)) := hε.const_mul (K : ℝ)
    rw [mul_zero] at h1
    exact h1.eventually_le_const (by norm_num)
  have hlow : ∀ b, (K : ℝ) * ε b ≤ 1 / 2 → ∀ x ∈ C, ‖x‖ ≤ 2 * K * ‖Φ b x‖ := by
    intro b hb x hx
    have h1 := hK' x hx
    have h2 : ‖Φ₀ x‖ ≤ ‖Φ b x‖ + ε b * ‖x‖ := by
      have h3 : ‖Φ₀ x‖ - ‖Φ b x‖ ≤ ‖Φ b x - Φ₀ x‖ :=
        (norm_sub_norm_le (Φ₀ x) (Φ b x)).trans (norm_sub_rev _ _).le
      linarith [hΦ b x]
    have h4 : (K : ℝ) * ‖Φ₀ x‖ ≤ K * (‖Φ b x‖ + ε b * ‖x‖) :=
      mul_le_mul_of_nonneg_left h2 K.coe_nonneg
    have h5 : (K : ℝ) * ε b * ‖x‖ ≤ 1 / 2 * ‖x‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg x)
    have h6 : (K : ℝ) * (‖Φ b x‖ + ε b * ‖x‖) = K * ‖Φ b x‖ + K * ε b * ‖x‖ := by ring
    have h7 : 2 * (K : ℝ) * ‖Φ b x‖ = 2 * (K * ‖Φ b x‖) := by ring
    rw [h7]
    linarith
  have hsum : ∀ b, (K : ℝ) * ε b ≤ 1 / 2 → ∃ r ∈ C, Φ b (v - r) = 0 := by
    intro b hb
    have hdis : Disjoint C (LinearMap.ker (Φ b)) := by
      rw [Submodule.disjoint_def]
      intro x hx hx'
      have h1 := hlow b hb x hx
      rw [LinearMap.mem_ker.1 hx', norm_zero, mul_zero] at h1
      exact norm_le_zero_iff.1 h1
    have hfin := Submodule.finrank_add_eq_of_isCompl hC
    have hle := hdim b
    have htop := Submodule.eq_top_of_disjoint C (LinearMap.ker (Φ b)) (by omega) hdis
    have hmem : v ∈ C ⊔ LinearMap.ker (Φ b) := by rw [htop]; exact Submodule.mem_top
    obtain ⟨r, hr, w, hw, hrw⟩ := Submodule.mem_sup.1 hmem
    have h1 : v - r = w := by rw [← hrw]; exact add_sub_cancel_left r w
    exact ⟨r, hr, by rw [h1]; exact LinearMap.mem_ker.1 hw⟩
  have hex : ∀ b, ∃ r : V, (K : ℝ) * ε b ≤ 1 / 2 → r ∈ C ∧ Φ b (v - r) = 0 := by
    intro b
    by_cases hb : (K : ℝ) * ε b ≤ 1 / 2
    · obtain ⟨r, hr, hr'⟩ := hsum b hb
      exact ⟨r, fun _ => ⟨hr, hr'⟩⟩
    · exact ⟨0, fun h' => absurd h' hb⟩
  choose r hr using hex
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have h1 : Tendsto (fun b => 2 * (K : ℝ) * ‖Φ b v‖) atTop (𝓝 0) := by
      have h2 := (h v).norm.const_mul (2 * (K : ℝ))
      rw [hv, norm_zero, mul_zero] at h2
      exact h2
    refine squeeze_zero_norm' (hev.mono fun b hb => ?_) h1
    have h2 := hlow b hb (r b) (hr b hb).1
    have h3 : Φ b v = Φ b (r b) := by
      have h4 := (hr b hb).2
      rw [map_sub] at h4
      exact sub_eq_zero.1 h4
    rw [h3]
    exact h2
  refine ⟨fun b => v - r b, hev.mono fun b hb => (hr b hb).2, ?_⟩
  have h1 : Tendsto (fun b => v - r b) atTop (𝓝 (v - 0)) := tendsto_const_nhds.sub hr0
  rw [sub_zero] at h1
  exact h1

end Linear

/-! ## Three identities in a group -/

section Group

variable {G : Type*} [Group G]

theorem conj_mul_inv_of_commute {x z g : G} (h : Commute z g) :
    x * z⁻¹ * g * (x * z⁻¹)⁻¹ = x * g * x⁻¹ := by
  calc x * z⁻¹ * g * (x * z⁻¹)⁻¹ = x * (z⁻¹ * g) * z * x⁻¹ := by group
    _ = x * (g * z⁻¹) * z * x⁻¹ := by rw [h.inv_left.eq]
    _ = x * g * x⁻¹ := by group

theorem inv_conj_mul_inv_of_commute {x z g : G} (hx : Commute z x) (h : Commute z g) :
    (x * z⁻¹)⁻¹ * g * (x * z⁻¹) = x⁻¹ * g * x := by
  have h1 : Commute z (x⁻¹ * g * x) := (hx.inv_right.mul_right h).mul_right hx
  calc (x * z⁻¹)⁻¹ * g * (x * z⁻¹) = z * (x⁻¹ * g * x) * z⁻¹ := by group
    _ = x⁻¹ * g * x * z * z⁻¹ := by rw [h1.eq]
    _ = x⁻¹ * g * x := by group

theorem commutator_mul_of_commute {a b p q : G} (h1 : Commute p b) (h2 : Commute p q)
    (h3 : Commute q a) :
    a * p * (b * q) * (a * p)⁻¹ * (b * q)⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  calc a * p * (b * q) * (a * p)⁻¹ * (b * q)⁻¹
      = a * (p * b) * q * p⁻¹ * a⁻¹ * q⁻¹ * b⁻¹ := by group
    _ = a * (b * p) * q * p⁻¹ * a⁻¹ * q⁻¹ * b⁻¹ := by rw [h1.eq]
    _ = a * b * (p * q) * p⁻¹ * a⁻¹ * q⁻¹ * b⁻¹ := by group
    _ = a * b * (q * p) * p⁻¹ * a⁻¹ * q⁻¹ * b⁻¹ := by rw [h2.eq]
    _ = a * b * (q * a⁻¹) * q⁻¹ * b⁻¹ := by group
    _ = a * b * (a⁻¹ * q) * q⁻¹ * b⁻¹ := by rw [h3.inv_right.eq]
    _ = a * b * a⁻¹ * b⁻¹ := by group

theorem tendsto_conj_of_tendsto_one [TopologicalSpace G] [IsTopologicalGroup G] {y : ℕ → G}
    (h : Tendsto y atTop (𝓝 1)) (g : G) :
    Tendsto (fun b => y b * g * (y b)⁻¹) atTop (𝓝 g) := by
  have h1 := (h.mul_const g).mul h.inv
  rw [one_mul, inv_one, mul_one] at h1
  exact h1

end Group

/-! ## The algebra spanned by a group of units -/

section Span

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- The algebra spanned by a group of units, for example by a group of matrices. -/
def spanAlgebra (H : Subgroup Aˣ) : Subalgebra ℝ A :=
  Algebra.adjoin ℝ ((fun h : Aˣ => (h : A)) '' (H : Set Aˣ))

/-- `z` lies in the centre of the algebra spanned by `H`. -/
def CentralFor (H : Subgroup Aˣ) (z : A) : Prop :=
  z ∈ spanAlgebra H ∧ ∀ a ∈ spanAlgebra H, z * a = a * z

/-- Conjugation by a unit, as a linear map. -/
def conjLin (u : Aˣ) : A →ₗ[ℝ] A :=
  LinearMap.mulLeft ℝ (u : A) ∘ₗ LinearMap.mulRight ℝ ((u⁻¹ : Aˣ) : A)

theorem conjLin_apply (u : Aˣ) (a : A) : conjLin u a = u * a * ((u⁻¹ : Aˣ) : A) :=
  (mul_assoc _ _ _).symm

theorem conjLin_val (u h : Aˣ) : conjLin u (h : A) = ((u * h * u⁻¹ : Aˣ) : A) :=
  conjLin_apply u h

theorem conjLin_algebraMap (u : Aˣ) (r : ℝ) :
    conjLin u (algebraMap ℝ A r) = algebraMap ℝ A r := by
  rw [conjLin_apply, ← Algebra.commutes r (u : A), mul_assoc, Units.mul_inv, mul_one]

theorem conjLin_mul (u : Aˣ) (a b : A) : conjLin u (a * b) = conjLin u a * conjLin u b := by
  simp only [conjLin_apply, mul_assoc, Units.inv_mul_cancel_left]

theorem conjLin_mul_left (u v : Aˣ) (a : A) : conjLin (u * v) a = conjLin u (conjLin v a) := by
  simp only [conjLin_apply, Units.val_mul, _root_.mul_inv_rev, mul_assoc]

theorem conjLin_inv_apply (u : Aˣ) (a : A) : conjLin u⁻¹ (conjLin u a) = a := by
  rw [← conjLin_mul_left, inv_mul_cancel, conjLin_apply, inv_one, Units.val_one, one_mul, mul_one]

variable {H : Subgroup Aˣ}

theorem val_mem_spanAlgebra {h : Aˣ} (hh : h ∈ H) : (h : A) ∈ spanAlgebra H :=
  Algebra.subset_adjoin (Set.mem_image_of_mem (fun h : Aˣ => (h : A)) hh)

theorem conjLin_mem {u : Aˣ} (hu : u ∈ H) {a : A} (ha : a ∈ spanAlgebra H) :
    conjLin u a ∈ spanAlgebra H := by
  rw [conjLin_apply]
  exact mul_mem (mul_mem (val_mem_spanAlgebra hu) ha) (val_mem_spanAlgebra (H.inv_mem hu))

theorem CentralFor.commute {z v : Aˣ} (hz : CentralFor H (z : A))
    (hv : (v : A) ∈ spanAlgebra H) : Commute z v := by
  have h1 : z * v = v * z := Units.ext (by
    rw [Units.val_mul, Units.val_mul]
    exact hz.2 _ hv)
  exact h1

/-- The linear map `x ↦ (x * B j - c (B j) * x)_j`, for a basis `B` of `T`. -/
noncomputable def commMap [Module.Finite ℝ A] (T : Submodule ℝ A) (c : A →ₗ[ℝ] A) :
    T →ₗ[ℝ] (Fin (Module.finrank ℝ T) → A) :=
  LinearMap.pi fun j =>
    (LinearMap.mulRight ℝ ((Module.finBasis ℝ T j : T) : A) -
      LinearMap.mulLeft ℝ (c ((Module.finBasis ℝ T j : T) : A))) ∘ₗ T.subtype

theorem commMap_apply [Module.Finite ℝ A] (T : Submodule ℝ A) (c : A →ₗ[ℝ] A) (x : T)
    (j : Fin (Module.finrank ℝ T)) :
    commMap T c x j = (x : A) * ((Module.finBasis ℝ T j : T) : A) -
      c ((Module.finBasis ℝ T j : T) : A) * x :=
  rfl

theorem commMap_eq_zero_iff [Module.Finite ℝ A] (T : Submodule ℝ A) (c : A →ₗ[ℝ] A) (x : T) :
    commMap T c x = 0 ↔ ∀ a ∈ T, (x : A) * a = c a * x := by
  constructor
  · intro h a ha
    have h1 : LinearMap.mulLeft ℝ (x : A) ∘ₗ T.subtype =
        LinearMap.mulRight ℝ (x : A) ∘ₗ c ∘ₗ T.subtype := by
      refine (Module.finBasis ℝ T).ext fun j => ?_
      have h2 := congrFun h j
      rw [commMap_apply] at h2
      exact sub_eq_zero.1 h2
    exact LinearMap.congr_fun h1 ⟨a, ha⟩
  · intro h
    funext j
    rw [commMap_apply]
    exact sub_eq_zero.2 (h _ (Module.finBasis ℝ T j).2)

end Span

/-! ## The theorem for the units of a finite-dimensional normed algebra -/

section Normed

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {H : Subgroup Aˣ}

theorem exists_bound_conjLin {ι : Type*} {e : ι → Aˣ}
    (hb : ∀ h ∈ H, ∃ C : ℝ, ∀ b, ‖conjLin (e b) (h : A)‖ ≤ C) {a : A} (ha : a ∈ spanAlgebra H) :
    ∃ C : ℝ, ∀ b, ‖conjLin (e b) a‖ ≤ C := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨h, hh, rfl⟩ := hx
    exact hb h hh
  | algebraMap r =>
    exact ⟨‖algebraMap ℝ A r‖, fun b => (congrArg norm (conjLin_algebraMap (e b) r)).le⟩
  | add x y _ _ hx hy =>
    obtain ⟨C, hC⟩ := hx
    obtain ⟨D, hD⟩ := hy
    refine ⟨C + D, fun b => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hC b) (hD b))
  | mul x y _ _ hx hy =>
    obtain ⟨C, hC⟩ := hx
    obtain ⟨D, hD⟩ := hy
    refine ⟨C * D, fun b => ?_⟩
    rw [conjLin_mul]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (hC b) (hD b) (norm_nonneg _) ((norm_nonneg _).trans (hC b)))

theorem tendsto_conjLin {e : ℕ → Aˣ}
    (hconj : ∀ h ∈ H, Tendsto (fun b => conjLin (e b) (h : A)) atTop (𝓝 (h : A))) {a : A}
    (ha : a ∈ spanAlgebra H) : Tendsto (fun b => conjLin (e b) a) atTop (𝓝 a) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨h, hh, rfl⟩ := hx
    exact hconj h hh
  | algebraMap r => exact tendsto_const_nhds.congr fun b => (conjLin_algebraMap (e b) r).symm
  | add x y _ _ hx hy => exact (hx.add hy).congr fun b => (map_add (conjLin (e b)) x y).symm
  | mul x y _ _ hx hy => exact (hx.mul hy).congr fun b => (conjLin_mul (e b) x y).symm

variable [FiniteDimensional ℝ A]

/-- 11.2 for units. If conjugation by `e b ∈ H` tends to the identity on `H`, then `e b` is near 1
up to a factor in the centre of the algebra `𝒜` that `H` spans. Proof. Take a basis `B` of `𝒜`. Let
`Φ b x = (x B_j - (e b B_j (e b)⁻¹) x)_j` on `𝒜`, and `Φ₀ x = (x B_j - B_j x)_j`. The kernel of `Φ₀`
is the centre `Z`, and that of `Φ b` contains `e b • Z`, of the same dimension. So 11.1 with `v = 1`
gives `e b * z b → 1` with `z b ∈ Z`. -/
theorem exists_centralFor_tendsto_one (H : Subgroup Aˣ) (e : ℕ → Aˣ) (he : ∀ b, e b ∈ H)
    (hconj : ∀ h ∈ H, Tendsto (fun b => conjLin (e b) (h : A)) atTop (𝓝 (h : A))) :
    ∃ z : ℕ → A, (∀ b, CentralFor H (z b)) ∧
      Tendsto (fun b => (e b : A) * z b) atTop (𝓝 1) := by
  classical
  let T : Submodule ℝ A := Subalgebra.toSubmodule (spanAlgebra H)
  have hlim : ∀ v : T, Tendsto (fun b => commMap T (conjLin (e b)) v) atTop
      (𝓝 (commMap T LinearMap.id v)) := by
    intro v
    refine tendsto_pi_nhds.2 fun j => ?_
    have h1 := tendsto_conjLin hconj (Module.finBasis ℝ T j).2
    have h2 : Tendsto (fun _ : ℕ => (v : A) * ((Module.finBasis ℝ T j : T) : A)) atTop
        (𝓝 ((v : A) * ((Module.finBasis ℝ T j : T) : A))) := tendsto_const_nhds
    have h3 := h2.sub (h1.mul_const (v : A))
    rw [commMap_apply]
    exact h3.congr fun b => (commMap_apply T (conjLin (e b)) v j).symm
  have hdim : ∀ b, Module.finrank ℝ (LinearMap.ker (commMap T LinearMap.id)) ≤
      Module.finrank ℝ (LinearMap.ker (commMap T (conjLin (e b)))) := by
    intro b
    let L : T →ₗ[ℝ] T := (LinearMap.mulLeft ℝ (e b : A)).restrict (p := T) (q := T)
      fun x hx => (spanAlgebra H).mul_mem (val_mem_spanAlgebra (he b)) hx
    have hL : ∀ x ∈ LinearMap.ker (commMap T LinearMap.id),
        L x ∈ LinearMap.ker (commMap T (conjLin (e b))) := by
      intro x hx
      have h1 := (commMap_eq_zero_iff T LinearMap.id x).1 (LinearMap.mem_ker.1 hx)
      refine LinearMap.mem_ker.2 ((commMap_eq_zero_iff T (conjLin (e b)) (L x)).2 fun a ha => ?_)
      have h2 : (x : A) * a = a * x := h1 a ha
      have h3 : ((L x : T) : A) = e b * x := rfl
      rw [h3, conjLin_apply, mul_assoc, h2]
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    refine LinearMap.finrank_le_finrank_of_injective (f := L.restrict hL) fun x y hxy => ?_
    have h1 : (e b : A) * ((x : T) : A) = e b * ((y : T) : A) :=
      congrArg (fun t : LinearMap.ker (commMap T (conjLin (e b))) => ((t : T) : A)) hxy
    exact Subtype.ext (Subtype.ext ((Units.mul_right_inj (e b)).1 h1))
  let one : T := ⟨1, (spanAlgebra H).one_mem⟩
  have hone : commMap T LinearMap.id one = 0 :=
    (commMap_eq_zero_iff T LinearMap.id one).2 fun a _ => (one_mul a).trans (mul_one a).symm
  obtain ⟨w, hw0, hw⟩ := exists_tendsto_mem_ker (fun b => commMap T (conjLin (e b)))
    (commMap T LinearMap.id) hlim hdim hone
  have hex : ∀ b, ∃ z : A, CentralFor H z ∧
      (commMap T (conjLin (e b)) (w b) = 0 → ((w b : T) : A) = e b * z) := by
    intro b
    by_cases hb : commMap T (conjLin (e b)) (w b) = 0
    · refine ⟨(((e b)⁻¹ : Aˣ) : A) * (w b : T), ⟨?_, fun a ha => ?_⟩, fun _ => ?_⟩
      · exact mul_mem (val_mem_spanAlgebra (H.inv_mem (he b))) (w b).2
      · have h1 := (commMap_eq_zero_iff T (conjLin (e b)) (w b)).1 hb a ha
        rw [mul_assoc, h1, conjLin_apply]
        simp only [mul_assoc, Units.inv_mul_cancel_left]
      · exact (Units.mul_inv_cancel_left (e b) _).symm
    · exact ⟨1, ⟨(spanAlgebra H).one_mem, fun a _ => (one_mul a).trans (mul_one a).symm⟩,
        fun h => absurd h hb⟩
  choose z hz hz' using hex
  refine ⟨z, hz, ?_⟩
  have h1 : Tendsto (fun b => ((w b : T) : A)) atTop (𝓝 ((one : T) : A)) :=
    (continuous_subtypeVal.tendsto one).comp hw
  exact h1.congr' (hw0.mono fun b hb => hz' b hb)

/-- `c` corrects the sequence `d`: up to factors in the centre of the algebra that `H` spans, `d b`
tends to `c`, and all of this happens in that algebra. -/
def Corrects (H : Subgroup Aˣ) (d : ℕ → Aˣ) (c : Aˣ) : Prop :=
  (c : A) ∈ spanAlgebra H ∧ ∃ x z : ℕ → Aˣ, Tendsto x atTop (𝓝 c) ∧
    (∀ b, (x b : A) ∈ spanAlgebra H) ∧ (∀ b, CentralFor H (z b : A)) ∧ ∀ b, d b * z b = x b

omit [FiniteDimensional ℝ A] in
theorem Corrects.comp {d : ℕ → Aˣ} {c : Aˣ} (h : Corrects H d c) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) : Corrects H (fun b => d (ψ b)) c := by
  obtain ⟨hc, x, z, hx, hxS, hz, hxz⟩ := h
  exact ⟨hc, fun b => x (ψ b), fun b => z (ψ b), hx.comp hψ.tendsto_atTop, fun b => hxS _,
    fun b => hz _, fun b => hxz _⟩

/-- One sequence with bounded conjugations has a subsequence that can be corrected. Proof. For a
subsequence conjugation by `d b` converges on the algebra `𝒜`, so conjugation by `(d m)⁻¹ d b` is
near the identity when `m` and `b` are large. By 11.2 there is an `m` such that for every large `b`
some central `z b ∈ 𝒜` has `‖(d m)⁻¹ d b z b - 1‖ ≤ 1/2`. (Otherwise there were `f m ≥ m` without
such a `z`, against 11.2 for `(d m)⁻¹ d (f m)`.) This ball is compact and consists of units. For a
subsequence `(d m)⁻¹ d b z b → x₀ ∈ 𝒜`, and `c = d m * x₀`. -/
theorem exists_corrects (H : Subgroup Aˣ) (d : ℕ → Aˣ) (hd : ∀ b, d b ∈ H)
    (hbdd : ∀ h ∈ H, ∃ C : ℝ, ∀ b, ‖conjLin (d b) (h : A)‖ ≤ C)
    (hbdd' : ∀ h ∈ H, ∃ C : ℝ, ∀ b, ‖conjLin (d b)⁻¹ (h : A)‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (c : Aˣ), StrictMono φ ∧ Corrects H (fun b => d (φ b)) c := by
  have : CompleteSpace A := FiniteDimensional.completeSpace ℝ A
  let T : Submodule ℝ A := Subalgebra.toSubmodule (spanAlgebra H)
  obtain ⟨K, hK⟩ := exists_uniform_bound (fun b => (conjLin (d b)⁻¹).domRestrict T)
    fun v => exists_bound_conjLin hbdd' v.2
  obtain ⟨φ₁, hφ₁, hlim⟩ := exists_subseq_tendsto (fun b => (conjLin (d b)).domRestrict T)
    fun v => exists_bound_conjLin hbdd v.2
  obtain ⟨e, he⟩ : ∃ e : ℕ → Aˣ, ∀ b, e b = d (φ₁ b) := ⟨fun b => d (φ₁ b), fun _ => rfl⟩
  have heH : ∀ b, e b ∈ H := fun b => by rw [he]; exact hd _
  have heK : ∀ b, ∀ a ∈ spanAlgebra H, ‖conjLin (e b)⁻¹ a‖ ≤ K * ‖a‖ := by
    intro b a ha
    rw [he]
    exact hK (φ₁ b) ⟨a, ha⟩
  have helim : ∀ a ∈ spanAlgebra H, ∃ y, Tendsto (fun b => conjLin (e b) a) atTop (𝓝 y) := by
    intro a ha
    obtain ⟨y, hy⟩ := hlim ⟨a, ha⟩
    exact ⟨y, hy.congr fun b => (congrArg (fun u => conjLin u a) (he b)).symm⟩
  have hclaim : ∃ m, ∀ᶠ b in atTop, ∃ z : A, CentralFor H z ∧
      ‖(((e m)⁻¹ * e b : Aˣ) : A) * z - 1‖ ≤ 1 / 2 := by
    by_contra hcon
    have h1 : ∀ m, ∃ b, m ≤ b ∧ ∀ z : A, CentralFor H z →
        ¬ ‖(((e m)⁻¹ * e b : Aˣ) : A) * z - 1‖ ≤ 1 / 2 := by
      intro m
      by_contra h2
      refine hcon ⟨m, (eventually_ge_atTop m).mono fun b hb => ?_⟩
      by_contra h3
      exact h2 ⟨b, hb, fun z hz h4 => h3 ⟨z, hz, h4⟩⟩
    choose f hf hf' using h1
    have hconj : ∀ h ∈ H,
        Tendsto (fun m => conjLin ((e m)⁻¹ * e (f m)) (h : A)) atTop (𝓝 (h : A)) := by
      intro h hh
      have hhS : (h : A) ∈ spanAlgebra H := val_mem_spanAlgebra hh
      obtain ⟨y, hy⟩ := helim h hhS
      have hftop : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
      have h2 : Tendsto (fun m => conjLin (e (f m)) (h : A) - conjLin (e m) (h : A)) atTop
          (𝓝 (y - y)) := (hy.comp hftop).sub hy
      have h3 : Tendsto (fun m => K * ‖conjLin (e (f m)) (h : A) - conjLin (e m) (h : A)‖) atTop
          (𝓝 (K * ‖y - y‖)) := h2.norm.const_mul K
      rw [sub_self, norm_zero, mul_zero] at h3
      refine tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) h3)
      have h4 : conjLin ((e m)⁻¹ * e (f m)) (h : A) - h =
          conjLin (e m)⁻¹ (conjLin (e (f m)) (h : A) - conjLin (e m) (h : A)) := by
        rw [map_sub, conjLin_mul_left, conjLin_inv_apply]
      rw [h4]
      exact heK m _ (sub_mem (conjLin_mem (heH _) hhS) (conjLin_mem (heH m) hhS))
    obtain ⟨z, hz, hz1⟩ := exists_centralFor_tendsto_one H (fun m => (e m)⁻¹ * e (f m))
      (fun m => H.mul_mem (H.inv_mem (heH m)) (heH _)) hconj
    obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.1 hz1 (1 / 2) (by norm_num)).exists
    refine hf' m (z m) (hz m) ?_
    rw [← dist_eq_norm]
    exact le_of_lt hm
  obtain ⟨m, hm⟩ := hclaim
  obtain ⟨N, hN⟩ := eventually_atTop.1 hm
  choose z hz hz' using fun b => hN (b + N) (Nat.le_add_left N b)
  have hball : ∀ b, (((e m)⁻¹ * e (b + N) : Aˣ) : A) * z b ∈ Metric.closedBall (1 : A) (1 / 2) := by
    intro b
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hz' b
  have hspan : ∀ b, (((e m)⁻¹ * e (b + N) : Aˣ) : A) * z b ∈ spanAlgebra H := fun b =>
    mul_mem (val_mem_spanAlgebra (H.mul_mem (H.inv_mem (heH m)) (heH _))) (hz b).1
  have hunit : ∀ y ∈ Metric.closedBall (1 : A) (1 / 2), ∃ U : Aˣ, (U : A) = y := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy
    exact ⟨Units.oneSub (1 - y) (hy.trans_lt (by norm_num)), sub_sub_cancel 1 y⟩
  obtain ⟨x₀, hx₀, χ, hχ, hχlim⟩ :=
    (isCompact_closedBall (1 : A) (1 / 2)).tendsto_subseq hball
  have hx₀S : x₀ ∈ spanAlgebra H :=
    (Submodule.isClosed_of_finiteDimensional T).mem_of_tendsto hχlim
      (Eventually.of_forall fun b => hspan (χ b))
  obtain ⟨X₀, hX₀⟩ := hunit x₀ hx₀
  choose X hX using fun b => hunit _ (hball b)
  have hXlim : Tendsto (fun b => X (χ b)) atTop (𝓝 X₀) := by
    refine (Units.isOpenEmbedding_val (R := A)).isEmbedding.tendsto_nhds_iff.2 ?_
    rw [hX₀]
    exact hχlim.congr fun b => (hX (χ b)).symm
  refine ⟨fun b => φ₁ (χ b + N), e m * X₀, fun a b hab => hφ₁ (Nat.add_lt_add_right (hχ hab) N),
    ?_, fun b => e m * X (χ b), fun b => (e (χ b + N))⁻¹ * e m * X (χ b),
    hXlim.const_mul (e m), fun b => ?_, fun b => ?_, fun b => ?_⟩
  · rw [Units.val_mul, hX₀]
    exact mul_mem (val_mem_spanAlgebra (heH m)) hx₀S
  · rw [Units.val_mul, hX]
    exact mul_mem (val_mem_spanAlgebra (heH m)) (hspan _)
  · have h1 : (e (χ b + N))⁻¹ * e m * ((e m)⁻¹ * e (χ b + N)) = 1 := by group
    have h2 : (((e (χ b + N))⁻¹ * e m * X (χ b) : Aˣ) : A) = z (χ b) := by
      rw [Units.val_mul, hX, ← mul_assoc, ← Units.val_mul, h1, Units.val_one, one_mul]
    rw [h2]
    exact hz _
  · have h1 := he (χ b + N)
    simp only [← h1]
    group

/-- 11.3 for units. *(iii)* A central `z` commutes with everything in the group generated by `H` and
the `c i`. So conjugation of `g` by `(c i)⁻¹ d b = (c i)⁻¹ x b (z b)⁻¹` is conjugation by
`(c i)⁻¹ x b → 1`. *(i)* `c h c⁻¹ = lim x b h (x b)⁻¹ = lim d b h (d b)⁻¹ ∈ H`, since `H` is closed,
and in the same way `c⁻¹ h c`. *(ii)* `[c i, c j] = lim [x_i b, x_j b] = lim [d b i, d b j] ∈ H`. -/
theorem exists_correction_units (H : Subgroup Aˣ) (hclosed : IsClosed (H : Set Aˣ)) {k : ℕ}
    (d : ℕ → Fin k → Aˣ) (hd : ∀ b i, d b i ∈ H)
    (hbdd : ∀ i, ∀ h ∈ H, ∃ C : ℝ, ∀ b, ‖conjLin (d b i) (h : A)‖ ≤ C)
    (hbdd' : ∀ i, ∀ h ∈ H, ∃ C : ℝ, ∀ b, ‖conjLin (d b i)⁻¹ (h : A)‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (c : Fin k → Aˣ), StrictMono φ ∧
      (∀ i, ∀ h ∈ H, c i * h * (c i)⁻¹ ∈ H ∧ (c i)⁻¹ * h * c i ∈ H) ∧
      (∀ i j, c i * c j * (c i)⁻¹ * (c j)⁻¹ ∈ H) ∧
      ∀ i, ∀ g ∈ Subgroup.closure ((H : Set Aˣ) ∪ Set.range c),
        Tendsto (fun b => (c i)⁻¹ * d (φ b) i * g * ((c i)⁻¹ * d (φ b) i)⁻¹) atTop (𝓝 g) := by
  have hall : ∀ s : Finset (Fin k), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i ∈ s, ∃ c, Corrects H (fun b => d (φ b) i) c := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert a s _ ih =>
      obtain ⟨φ, hφ, h⟩ := ih
      obtain ⟨ψ, c, hψ, hc⟩ := exists_corrects H (fun b => d (φ b) a) (fun b => hd _ a)
        (fun h hh => (hbdd a h hh).imp fun _ hC b => hC (φ b))
        (fun h hh => (hbdd' a h hh).imp fun _ hC b => hC (φ b))
      refine ⟨fun b => φ (ψ b), hφ.comp hψ, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with hi | hi
      · rw [hi]
        exact ⟨c, hc⟩
      · obtain ⟨c', hc'⟩ := h i hi
        exact ⟨c', hc'.comp hψ⟩
  obtain ⟨φ, hφ, hcor⟩ := hall Finset.univ
  choose c hc using fun i => hcor i (Finset.mem_univ i)
  choose x z hx hxS hz hxz using fun i => (hc i).2
  have hdx : ∀ i b, d (φ b) i = x i b * (z i b)⁻¹ := fun i b => eq_mul_inv_of_mul_eq (hxz i b)
  refine ⟨φ, c, hφ, fun i h hh => ⟨?_, ?_⟩, fun i j => ?_, fun i g hg => ?_⟩
  · refine hclosed.mem_of_tendsto (((hx i).mul_const h).mul (hx i).inv)
      (Eventually.of_forall fun b => ?_)
    have h1 := H.mul_mem (H.mul_mem (hd (φ b) i) hh) (H.inv_mem (hd (φ b) i))
    rw [hdx, conj_mul_inv_of_commute ((hz i b).commute (val_mem_spanAlgebra hh))] at h1
    exact h1
  · refine hclosed.mem_of_tendsto (((hx i).inv.mul_const h).mul (hx i))
      (Eventually.of_forall fun b => ?_)
    have h1 := H.mul_mem (H.mul_mem (H.inv_mem (hd (φ b) i)) hh) (hd (φ b) i)
    rw [hdx, inv_conj_mul_inv_of_commute ((hz i b).commute (hxS i b))
      ((hz i b).commute (val_mem_spanAlgebra hh))] at h1
    exact h1
  · refine hclosed.mem_of_tendsto ((((hx i).mul (hx j)).mul (hx i).inv).mul (hx j).inv)
      (Eventually.of_forall fun b => ?_)
    have h1 := H.mul_mem (H.mul_mem (H.mul_mem (hd (φ b) i) (hd (φ b) j))
      (H.inv_mem (hd (φ b) i))) (H.inv_mem (hd (φ b) j))
    rw [hdx i, hdx j, commutator_mul_of_commute ((hz i b).commute (hxS j b)).inv_left
      ((hz i b).commute (hz j b).1).inv_left.inv_right
      ((hz j b).commute (hxS i b)).inv_left] at h1
    exact h1
  · have hcomm : ∀ b, Commute (z i b) g := by
      intro b
      have hle : Subgroup.closure ((H : Set Aˣ) ∪ Set.range c) ≤
          Subgroup.centralizer {z i b} := by
        refine (Subgroup.closure_le _).2 fun v hv => ?_
        refine Subgroup.mem_centralizer_iff.2 fun w hw => ?_
        rw [Set.mem_singleton_iff.1 hw]
        rcases hv with hv | ⟨j, rfl⟩
        · exact ((hz i b).commute (val_mem_spanAlgebra hv)).eq
        · exact ((hz i b).commute (hc j).1).eq
      exact Subgroup.mem_centralizer_iff.1 (hle hg) (z i b) (Set.mem_singleton _)
    have h1 : Tendsto (fun b => (c i)⁻¹ * x i b) atTop (𝓝 ((c i)⁻¹ * c i)) :=
      (hx i).const_mul (c i)⁻¹
    rw [inv_mul_cancel] at h1
    refine (tendsto_conj_of_tendsto_one h1 g).congr fun b => ?_
    rw [hdx, ← mul_assoc (c i)⁻¹ (x i b) (z i b)⁻¹, conj_mul_inv_of_commute (hcomm b)]

end Normed

/-! ## Matrices -/

variable {n : ℕ}

open scoped Matrix.Norms.Operator in
theorem exists_norm_le_of_entries (n : ℕ) (C : ℝ) :
    ∃ D : ℝ, ∀ M : Matrix (Fin n) (Fin n) ℝ, (∀ p q, |M p q| ≤ C) → ‖M‖ ≤ D := by
  refine ⟨∑ p, ∑ q, C * ‖(Matrix.single p q 1 : Matrix (Fin n) (Fin n) ℝ)‖, fun M hM => ?_⟩
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_))
  have h1 : (Matrix.single p q (M p q) : Matrix (Fin n) (Fin n) ℝ) =
      M p q • Matrix.single p q (1 : ℝ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h1, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM p q) (norm_nonneg _)

/-- 11.2 If conjugation by `e b ∈ H` tends to the identity on `H`, then `e b` is near 1 up to a
factor in the centre of the algebra that `H` spans. -/
theorem exists_mul_central_tendsto_one (H : Subgroup (GL (Fin n) ℝ)) (e : ℕ → GL (Fin n) ℝ)
    (he : ∀ b, e b ∈ H) (hconj : ∀ h ∈ H, Tendsto (fun b => e b * h * (e b)⁻¹) atTop (𝓝 h)) :
    ∃ z : ℕ → Matrix (Fin n) (Fin n) ℝ,
      (∀ b, z b ∈ spanAlgebra H ∧ ∀ a ∈ spanAlgebra H, z b * a = a * z b) ∧
      Tendsto (fun b => (e b : Matrix (Fin n) (Fin n) ℝ) * z b) atTop (𝓝 1) := by
  have h1 : ∀ h ∈ H, Tendsto (fun b => conjLin (e b) (h : Matrix (Fin n) (Fin n) ℝ)) atTop
      (𝓝 (h : Matrix (Fin n) (Fin n) ℝ)) := fun h hh =>
    ((Units.continuous_val.tendsto h).comp (hconj h hh)).congr fun b => (conjLin_val (e b) h).symm
  open scoped Matrix.Norms.Operator in
  exact exists_centralFor_tendsto_one H e he h1

/-- Conjugation by the `d b` is bounded on every element of `H`. -/
def BoundedConj (H : Subgroup (GL (Fin n) ℝ)) (d : ℕ → GL (Fin n) ℝ) : Prop :=
  ∀ h ∈ H, ∃ C : ℝ, ∀ b p q,
    |((d b * h * (d b)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) p q| ≤ C

open scoped Matrix.Norms.Operator in
theorem BoundedConj.exists_norm_le {H : Subgroup (GL (Fin n) ℝ)} {d : ℕ → GL (Fin n) ℝ}
    (hb : BoundedConj H d) (h : GL (Fin n) ℝ) (hh : h ∈ H) :
    ∃ C : ℝ, ∀ b, ‖conjLin (d b) (h : Matrix (Fin n) (Fin n) ℝ)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb h hh
  obtain ⟨D, hD⟩ := exists_norm_le_of_entries n C
  refine ⟨D, fun b => ?_⟩
  rw [conjLin_val]
  exact hD _ (hC b)

/-- 11.3 **The correction.** If conjugation by the `d b i ∈ H` and by their inverses stays bounded
on `H`, then for a subsequence there are invertible `c i`, which normalise `H` and commute modulo
`H`, such that conjugation by `(c i)⁻¹ d b i` tends to the identity on the group generated by `H`
and the `c i`. -/
theorem exists_correction (H : Subgroup (GL (Fin n) ℝ))
    (hclosed : IsClosed (H : Set (GL (Fin n) ℝ))) {k : ℕ} (d : ℕ → Fin k → GL (Fin n) ℝ)
    (hd : ∀ b i, d b i ∈ H) (hbdd : ∀ i, BoundedConj H fun b => d b i)
    (hbdd' : ∀ i, BoundedConj H fun b => (d b i)⁻¹) :
    ∃ (φ : ℕ → ℕ) (c : Fin k → GL (Fin n) ℝ), StrictMono φ ∧
      (∀ i, ∀ h ∈ H, c i * h * (c i)⁻¹ ∈ H ∧ (c i)⁻¹ * h * c i ∈ H) ∧
      (∀ i j, c i * c j * (c i)⁻¹ * (c j)⁻¹ ∈ H) ∧
      ∀ i, ∀ g ∈ Subgroup.closure ((H : Set (GL (Fin n) ℝ)) ∪ Set.range c),
        Tendsto (fun b => (c i)⁻¹ * d (φ b) i * g * ((c i)⁻¹ * d (φ b) i)⁻¹) atTop (𝓝 g) := by
  open scoped Matrix.Norms.Operator in
  exact exists_correction_units H hclosed d hd (fun i => (hbdd i).exists_norm_le)
    fun i => (hbdd' i).exists_norm_le

end MixingOfAllOrders
