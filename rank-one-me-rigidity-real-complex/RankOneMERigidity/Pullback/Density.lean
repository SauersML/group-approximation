/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Pullback.Cuts
public import RankOneMERigidity.Pullback.Field

/-!
# Density of the pulled back cocycles

For almost every point, every cocycle of the source is a limit of coboundaries plus combinations
of pulled back target cocycles.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

namespace RankOneMERigidity.Lib.Pull

open ContinuousLinearMap Filter Topology Finset Finsupp MeasureTheory Lib.Chains
open scoped InnerProductSpace ENNReal Pointwise Classical

/-! ### Hilbert space lemmas -/

section Hilbert

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem norm_le_of_inner_eq {C : Submodule ℂ E} [C.HasOrthogonalProjection] {e a : E}
    (ha : a ∈ C) (h : ⟪a, a⟫_ℂ = ⟪e, a⟫_ℂ) : ‖a‖ ≤ ‖C.starProjection e‖ := by
  have h1 : ⟪e, a⟫_ℂ = ⟪C.starProjection e, a⟫_ℂ := by
    rw [C.inner_starProjection_left_eq_right, C.starProjection_eq_self_iff.2 ha]
  have h2 : ‖a‖ * ‖a‖ ≤ ‖C.starProjection e‖ * ‖a‖ := by
    have h3 := congrArg norm (h.trans h1)
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two] at h3
    rw [h3]
    exact norm_inner_le_norm _ _
  rcases (norm_nonneg a).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right h2 h0

/-- A projection split along two orthogonal pieces. -/
theorem norm_sq_proj_le (W N C1 C2 : Submodule ℂ E) [W.HasOrthogonalProjection]
    [N.HasOrthogonalProjection] [C1.HasOrthogonalProjection] [C2.HasOrthogonalProjection]
    (hN : N ≤ W) (h1 : ∀ b ∈ W, b ∈ Nᗮ → b ∈ C1) (h2 : ∀ a ∈ N, a ∈ C2) (e : E) :
    ‖W.starProjection e‖ ^ 2 ≤ ‖C1.starProjection e‖ ^ 2 + ‖C2.starProjection e‖ ^ 2 := by
  set p := W.starProjection e with hp
  set a := N.starProjection p with ha
  set b := p - a with hb
  have pW : p ∈ W := W.starProjection_apply_mem e
  have aN : a ∈ N := N.starProjection_apply_mem p
  have bN : b ∈ Nᗮ := N.sub_starProjection_mem_orthogonal p
  have bW : b ∈ W := W.sub_mem pW (hN aN)
  have ab : ⟪a, b⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal aN bN
  have pe : ∀ c ∈ W, ⟪p, c⟫_ℂ = ⟪e, c⟫_ℂ := by
    intro c hc
    rw [hp, W.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.2 hc]
  have epab : p = a + b := by
    rw [hb]
    abel
  have ka : ⟪a, a⟫_ℂ = ⟪e, a⟫_ℂ := by
    rw [← pe a (hN aN), epab, inner_add_left, inner_eq_zero_symm.1 ab, add_zero]
  have kb : ⟪b, b⟫_ℂ = ⟪e, b⟫_ℂ := by
    rw [← pe b bW, epab, inner_add_left, ab, zero_add]
  have na := norm_le_of_inner_eq (C := C2) (h2 a aN) ka
  have nb := norm_le_of_inner_eq (C := C1) (h1 b bW bN) kb
  have pyth : ‖p‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [epab, pow_two, pow_two, pow_two]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a b ab
  rw [pyth, add_comm]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) nb 2)
    (pow_le_pow_left₀ (norm_nonneg _) na 2)

/-- A closed subspace containing the range of the composition with a projection. -/
theorem mem_crange_of (W : Submodule ℂ E) [W.HasOrthogonalProjection] (T : F →L[ℂ] E)
    (hT : ∀ w, T w ∈ W) {b : E} (bW : b ∈ W)
    (h : ∀ v ∈ W, adjoint T v = 0 → ⟪v, b⟫_ℂ = 0) : b ∈ crange T := by
  set c := (crange T).starProjection b with hc
  have cC : c ∈ crange T := (crange T).starProjection_apply_mem b
  have cW : c ∈ W := by
    have hle : crange T ≤ W := by
      have hW : IsClosed (W : Set E) := by
        have e : (W : Set E) = {x | W.starProjection x = x} :=
          Set.ext fun x => (W.starProjection_eq_self_iff).symm
        rw [e]
        exact isClosed_eq W.starProjection.continuous continuous_id
      refine Submodule.topologicalClosure_minimal _ ?_ hW
      rintro _ ⟨w, rfl⟩
      exact hT w
    exact hle cC
  have orth : b - c ∈ (crange T)ᗮ := (crange T).sub_starProjection_mem_orthogonal b
  have z : adjoint T (b - c) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), adjoint_inner_right]
    exact Submodule.inner_right_of_mem_orthogonal (mem_crange T _) orth
  have h1 := h (b - c) (W.sub_mem bW cW) z
  have h2 : ⟪b - c, c⟫_ℂ = 0 := Submodule.inner_left_of_mem_orthogonal cC orth
  have h3 : b - c = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), inner_sub_right, h1, h2, sub_zero]
  rw [sub_eq_zero.1 h3]
  exact cC

/-- Unitaries intertwining two generating families intertwine the projections. -/
theorem starProjection_conj {Λ : Type*} (u u' : Λ → E) (U : E ≃ₗᵢ[ℂ] E)
    (h1 : ∀ j, ∃ j', U (u j) = u' j') (h2 : ∀ j', ∃ j, u' j' = U (u j)) (v : E) :
    (cspan u').starProjection (U v) = U ((cspan u).starProjection v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
  · have hle : cspan u ≤ (cspan u').comap (U.toContinuousLinearEquiv : E →L[ℂ] E).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
        ((Submodule.isClosed_topologicalClosure _).preimage U.continuous)
      rintro _ ⟨j, rfl⟩
      obtain ⟨j', hj⟩ := h1 j
      change U (u j) ∈ cspan u'
      rw [hj]
      exact mem_cspan u' j'
    exact hle ((cspan u).starProjection_apply_mem v)
  · have hle : cspan u' ≤ (ℂ ∙ (U v - U ((cspan u).starProjection v)))ᗮ := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
        (Submodule.isClosed_orthogonal _)
      rintro _ ⟨j', rfl⟩
      obtain ⟨j, hj⟩ := h2 j'
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, ← map_sub, hj,
        U.inner_map_map]
      exact (cspan u).starProjection_inner_eq_zero v _ (mem_cspan u j)
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hw)

end Hilbert

/-! ### Simplices up to translation -/

section Base

variable {G : Type} [Group G] (R : Sc G)

/-- Simplices with first vertex `1`. -/
abbrev Base (n : ℕ) := {t : Tup R (n + 1) // t.1 0 = 1}

instance (n : ℕ) : Finite (Base R n) := by
  have h : ∀ t : Base R n, t.1 ∈ starts R {1} n := fun t =>
    mem_starts R (mem_singleton.2 t.2)
  exact Finite.of_injective (β := starts R {1} n) (fun t => ⟨t.1, h t⟩)
    fun a b e => Subtype.ext (by simpa using e)

/-- A simplex is a translate of a base simplex. -/
def split (n : ℕ) : G × Base R n ≃ Tup R (n + 1) where
  toFun p := tact R p.1 (n + 1) p.2.1
  invFun t := (t.1 0, ⟨tact R (t.1 0)⁻¹ (n + 1) t, inv_mul_cancel _⟩)
  left_inv := by
    rintro ⟨g, b, hb⟩
    have h0 : (tact R g (n + 1) b).1 0 = g := by
      change g * b.1 0 = g
      rw [hb, mul_one]
    refine Prod.ext h0 (Subtype.ext (Subtype.ext (funext fun i => ?_)))
    change ((tact R g (n + 1) b).1 0)⁻¹ * (g * b.1 i) = b.1 i
    rw [h0, inv_mul_cancel_left]
  right_inv t := Subtype.ext (funext fun _ => mul_inv_cancel_left _ _)

theorem split_mul (n : ℕ) (g g' : G) (b : Base R n) :
    split R n (g * g', b) = tact R g (n + 1) (split R n (g', b)) :=
  Subtype.ext (funext fun i => mul_assoc g g' (b.1.1 i))

theorem split_one (n : ℕ) (b : Base R n) : split R n (1, b) = b.1 :=
  Subtype.ext (funext fun i => one_mul (b.1.1 i))

end Base

/-! ### Measures of the bad sets -/

theorem tendsto_bad {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (P : ℕ → Ω → Prop) (hm : ∀ n, Measurable fun ω => P n ω)
    (h : ∀ᵐ ω ∂ν, ∀ᶠ n in atTop, P n ω) :
    Tendsto (fun n => ν {ω | ¬P n ω}) atTop (𝓝 0) := by
  have s : ∀ n, MeasurableSet {ω | ¬P n ω} := fun n => (hm n).not.setOf
  have e : ∀ n, ν {ω | ¬P n ω} = ∫⁻ ω, {ω | ¬P n ω}.indicator 1 ω ∂ν :=
    fun n => (lintegral_indicator_one (s n)).symm
  simp only [e]
  have hz : ∫⁻ _ : Ω, (0 : ℝ≥0∞) ∂ν = 0 := lintegral_zero
  rw [← hz]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun n => measurable_one.indicator (s n))
    (fun n => Eventually.of_forall fun ω => Set.indicator_le_self _ _ ω)
    (by simp [measure_ne_top]) ?_
  filter_upwards [h] with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hω] with n hn
  exact (Set.indicator_of_notMem (s := {ω | ¬P n ω}) (not_not_intro hn) 1).symm

namespace Geo

variable {G H : Type} [Group G] [Group H] [Countable G] [Countable H]
  {Ω : Type*} [MeasurableSpace Ω] [MulAction G Ω] [MulAction H Ω] [SMulCommClass G H Ω]
  {R : Sc G} {R' : Sc H} {k : ℕ} {μ : Measure Ω} (𝒢 : Geo R R' k μ)

/-! ### The pulled back cocycles -/

/-- The pull back of a target cochain. -/
def pulled (ω : Ω) (z : L2 (Tup R' (k + 2))) (x : Tup R (k + 2)) : ℂ :=
  ev R' z (𝒢.θ ω (k + 2) (single x.1 1))

open Classical in
def Th (ω : Ω) (z : L2 (Tup R' (k + 2))) : L2 (Tup R (k + 2)) :=
  if h : Memℓp (𝒢.pulled ω z) 2 then ⟨𝒢.pulled ω z, h⟩ else 0

theorem Th_apply {ω : Ω} {z : L2 (Tup R' (k + 2))} (h : Memℓp (𝒢.pulled ω z) 2)
    (x : Tup R (k + 2)) : 𝒢.Th ω z x = 𝒢.pulled ω z x := by
  classical
  unfold Th
  rw [dif_pos h]
  rfl

theorem measurable_pulled (z : L2 (Tup R' (k + 2))) (x : Tup R (k + 2)) :
    Measurable fun ω => 𝒢.pulled ω z x := by
  have hs : ∀ ω, HasSum (fun y => (𝒢.θ ω (k + 2) (single x.1 1) y : ℂ) * ext0 R' z y)
      (𝒢.pulled ω z x) := by
    intro ω
    have e : 𝒢.pulled ω z x = ∑ y ∈ (𝒢.θ ω (k + 2) (single x.1 1)).support,
        (𝒢.θ ω (k + 2) (single x.1 1) y : ℂ) * ext0 R' z y := by
      rw [pulled, ev, linearCombination_apply, Finsupp.sum]
      exact sum_congr rfl fun y _ => Complex.real_smul
    rw [e]
    refine hasSum_sum_of_ne_finset_zero fun y hy => ?_
    rw [Finsupp.notMem_support_iff.1 hy, Complex.ofReal_zero, zero_mul]
  exact (stronglyMeasurable_of_tendsto (u := (atTop : Filter (Finset (Fin (k + 2) → H))))
    (f := fun s ω => ∑ y ∈ s, (𝒢.θ ω (k + 2) (single x.1 1) y : ℂ) * ext0 R' z y)
    (fun s => (Finset.measurable_fun_sum _ fun y _ =>
      (Complex.measurable_ofReal.comp (𝒢.θ_meas _ x.1 y)).mul_const _).stronglyMeasurable)
    (tendsto_pi_nhds.2 hs)).measurable

theorem measurable_Th (z : L2 (Tup R' (k + 2))) : StronglyMeasurable fun ω => 𝒢.Th ω z := by
  classical
  refine stronglyMeasurable_L2 fun x => ?_
  have hm : Measurable fun ω => Memℓp (𝒢.pulled ω z) 2 := by
    have e : (fun ω => Memℓp (𝒢.pulled ω z) 2) =
        fun ω => ∑' x, ENNReal.ofReal (‖𝒢.pulled ω z x‖ ^ 2) ≠ ⊤ := by
      funext ω
      refine propext (memL2_iff.trans ⟨fun h => h.tsum_ofReal_ne_top, fun h => ?_⟩)
      refine (ENNReal.summable_toReal h).congr fun x => ?_
      rw [ENNReal.toReal_ofReal (sq_nonneg _)]
    rw [e]
    have h : Measurable fun ω => ∑' x, ENNReal.ofReal (‖𝒢.pulled ω z x‖ ^ 2) :=
      measurable_tsum_ennreal fun x =>
        ((𝒢.measurable_pulled z x).norm.pow_const 2).ennreal_ofReal
    exact (h (measurableSet_singleton ⊤)).compl.mem
  have e : (fun ω => 𝒢.Th ω z x) =
      fun ω => if Memℓp (𝒢.pulled ω z) 2 then 𝒢.pulled ω z x else 0 := by
    funext ω
    unfold Th
    split_ifs <;> rfl
  rw [e]
  exact Measurable.ite hm.setOf (𝒢.measurable_pulled z x) measurable_const

theorem dop_Th {ω : Ω} (hω : ω ∈ 𝒢.good) {z : L2 (Tup R' (k + 2))} (hz : dop R' (k + 2) z = 0) :
    dop R (k + 2) (𝒢.Th ω z) = 0 := by
  by_cases h : Memℓp (𝒢.pulled ω z) 2
  swap
  · have e : 𝒢.Th ω z = 0 := by
      unfold Th
      rw [dif_neg h]
    rw [e, map_zero]
  ext t
  rw [dop_apply]
  have e1 : ev R (𝒢.Th ω z) (bd (k + 2) (single t.1 1)) =
      ev R' z (𝒢.θ ω (k + 2) (bd (k + 2) (single t.1 1))) := by
    refine ev_eq_of R _ ((ev R' z).comp (𝒢.θ ω (k + 2))) _ fun y hy => ?_
    rw [ext0_val R (𝒢.Th ω z) ⟨y, rips_bd R t.2 y hy⟩, 𝒢.Th_apply h]
    rfl
  have h3 : ∀ y ∈ (𝒢.θ ω (k + 3) (single t.1 1)).support, Rips R' y :=
    𝒢.θ_rips ω hω _ _ t.2
  rw [e1, 𝒢.θ_bd ω hω, ← ev_dop R' z _ h3, hz]
  have h0 : ev R' (0 : L2 (Tup R' (k + 3))) (𝒢.θ ω (k + 3) (single t.1 1)) = 0 := by
    refine ev_eq_of R' _ 0 _ fun y _ => ?_
    unfold ext0
    split <;> rfl
  rw [h0]
  rfl

theorem pulled_g (g : G) {ω : Ω} (hω : ω ∈ 𝒢.good) (z : L2 (Tup R' (k + 2)))
    (x : Tup R (k + 2)) : 𝒢.pulled (g • ω) z (tact R g _ x) = 𝒢.pulled ω z x := by
  have e : (tact R g (k + 2) x).1 = (g * ·) ∘ x.1 := rfl
  rw [pulled, pulled, e, 𝒢.θ_g_eq g hω]

theorem pulled_h (t : H) {ω : Ω} (hω : ω ∈ 𝒢.good) (z : L2 (Tup R' (k + 2)))
    (x : Tup R (k + 2)) : 𝒢.pulled (t • ω) (tr R' t _ z) x = 𝒢.pulled ω z x := by
  rw [pulled, pulled, 𝒢.θ_h t ω hω, ev_tr]

theorem Th_g (g : G) {ω : Ω} (hω : ω ∈ 𝒢.good) (z : L2 (Tup R' (k + 2))) :
    𝒢.Th (g • ω) z = tr R g _ (𝒢.Th ω z) := by
  classical
  have e : ∀ x, 𝒢.pulled (g • ω) z (tact R g _ x) = 𝒢.pulled ω z x := 𝒢.pulled_g g hω z
  have hm : Memℓp (𝒢.pulled (g • ω) z) 2 ↔ Memℓp (𝒢.pulled ω z) 2 := by
    rw [memL2_iff, memL2_iff, ← (tact R g (k + 2)).summable_iff]
    simp only [Function.comp_def, e]
  ext x
  obtain ⟨x, rfl⟩ := (tact R g (k + 2)).surjective x
  rw [tr_apply]
  by_cases h : Memℓp (𝒢.pulled ω z) 2
  · rw [𝒢.Th_apply h, 𝒢.Th_apply (hm.2 h), e]
  · unfold Th
    rw [dif_neg h, dif_neg (mt hm.1 h)]
    rfl

theorem Th_h (t : H) {ω : Ω} (hω : ω ∈ 𝒢.good) (z : L2 (Tup R' (k + 2))) :
    𝒢.Th (t • ω) (tr R' t _ z) = 𝒢.Th ω z := by
  have e : 𝒢.pulled (t • ω) (tr R' t _ z) = 𝒢.pulled ω z := funext (𝒢.pulled_h t hω z)
  unfold Th
  simp only [e]

/-! ### The field of subspaces -/

variable (D : Set (L2 (Tup R' (k + 2))))

abbrev Gen (R : Sc G) (k : ℕ) (D : Set (L2 (Tup R' (k + 2)))) :=
  Tup R (k + 1) ⊕ Tup R (k + 3) ⊕ D

/-- The generators: coboundaries, adjoint coboundaries and pulled back cocycles. -/
def gen (ω : Ω) : Gen R k D → L2 (Tup R (k + 2))
  | .inl y => dop R (k + 1) (e y)
  | .inr (.inl t) => adjoint (dop R (k + 2)) (e t)
  | .inr (.inr z) => 𝒢.Th ω z.1

theorem adj_tr (g : G) (w : L2 (Tup R (k + 3))) :
    adjoint (dop R (k + 2)) (tr R g _ w) = tr R g _ (adjoint (dop R (k + 2)) w) :=
  adj_conj _ _ (tr R g _) (tr R g _) (fun x => dop_tr R g _ x) w

theorem tr_e (g : G) (n : ℕ) (t : Tup R n) : tr R g n (e t) = e (tact R g n t) := perm_e _ _

theorem gen_g (g : G) {ω : Ω} (hω : ω ∈ 𝒢.good) :
    (∀ j, ∃ j', tr R g _ (𝒢.gen D ω j) = 𝒢.gen D (g • ω) j') ∧
      ∀ j', ∃ j, 𝒢.gen D (g • ω) j' = tr R g _ (𝒢.gen D ω j) := by
  have a : ∀ y : Tup R (k + 1), tr R g _ (𝒢.gen D ω (.inl y)) =
      𝒢.gen D (g • ω) (.inl (tact R g _ y)) := by
    intro y
    change tr R g _ (dop R (k + 1) (e y)) = dop R (k + 1) (e (tact R g _ y))
    rw [← dop_tr, tr_e]
  have b : ∀ t : Tup R (k + 3), tr R g _ (𝒢.gen D ω (.inr (.inl t))) =
      𝒢.gen D (g • ω) (.inr (.inl (tact R g _ t))) := by
    intro t
    change tr R g _ (adjoint (dop R (k + 2)) (e t)) =
      adjoint (dop R (k + 2)) (e (tact R g _ t))
    rw [← adj_tr, tr_e]
  have c : ∀ z : D, tr R g _ (𝒢.gen D ω (.inr (.inr z))) = 𝒢.gen D (g • ω) (.inr (.inr z)) :=
    fun z => (𝒢.Th_g g hω z.1).symm
  constructor
  · rintro (y | t | z)
    exacts [⟨_, a y⟩, ⟨_, b t⟩, ⟨_, c z⟩]
  · rintro (y | t | z)
    · obtain ⟨y, rfl⟩ := (tact R g (k + 1)).surjective y
      exact ⟨_, (a y).symm⟩
    · obtain ⟨t, rfl⟩ := (tact R g (k + 3)).surjective t
      exact ⟨_, (b t).symm⟩
    · exact ⟨_, (c z).symm⟩

theorem gen_h (hDh : ∀ t : H, ∀ z ∈ D, tr R' t (k + 2) z ∈ D) (t : H) {ω : Ω}
    (hω : ω ∈ 𝒢.good) :
    (∀ j, ∃ j', 𝒢.gen D ω j = 𝒢.gen D (t • ω) j') ∧
      ∀ j', ∃ j, 𝒢.gen D (t • ω) j' = 𝒢.gen D ω j := by
  constructor
  · rintro (y | s | z)
    exacts [⟨.inl y, rfl⟩, ⟨.inr (.inl s), rfl⟩,
      ⟨.inr (.inr ⟨_, hDh t _ z.2⟩), (𝒢.Th_h t hω z.1).symm⟩]
  · rintro (y | s | z)
    · exact ⟨.inl y, rfl⟩
    · exact ⟨.inr (.inl s), rfl⟩
    · refine ⟨.inr (.inr ⟨_, hDh t⁻¹ _ z.2⟩), ?_⟩
      change 𝒢.Th (t • ω) z.1 = 𝒢.Th ω (tr R' t⁻¹ _ z.1)
      have h := 𝒢.Th_h t hω (tr R' t⁻¹ (k + 2) z.1)
      have e : tr R' t (k + 2) (tr R' t⁻¹ (k + 2) z.1) = z.1 := by
        ext x
        obtain ⟨x, rfl⟩ := (tact R' t (k + 2)).surjective x
        rw [tr_apply, tr_apply']
        rw [inv_inv]
      rwa [e] at h

/-- The projection onto the orthogonal complement of the generators. -/
def P (ω : Ω) : L2 (Tup R (k + 2)) →L[ℂ] L2 (Tup R (k + 2)) :=
  (cspan (𝒢.gen D ω))ᗮ.starProjection

theorem P_eq (ω : Ω) (v : L2 (Tup R (k + 2))) :
    𝒢.P D ω v = v - (cspan (𝒢.gen D ω)).starProjection v := by
  rw [P, Submodule.starProjection_orthogonal']
  rfl

theorem norm_P_le (ω : Ω) : ‖𝒢.P D ω‖ ≤ 1 := Submodule.starProjection_norm_le _

theorem measOp_P [Countable D] : MeasOp (𝒢.P D) := by
  have h : MeasOp fun ω => (cspan (𝒢.gen D ω)).starProjection := by
    refine measurable_starProjection_cspan _ fun j => ?_
    rcases j with y | t | z
    exacts [stronglyMeasurable_const, stronglyMeasurable_const, 𝒢.measurable_Th z.1]
  intro v
  simp only [P_eq]
  exact stronglyMeasurable_const.sub (h v)

theorem P_g (g : G) {ω : Ω} (hω : ω ∈ 𝒢.good) (v : L2 (Tup R (k + 2))) :
    𝒢.P D (g • ω) (tr R g _ v) = tr R g _ (𝒢.P D ω v) := by
  obtain ⟨h1, h2⟩ := 𝒢.gen_g D g hω
  rw [P_eq, P_eq, starProjection_conj _ _ (tr R g _) h1 h2, map_sub]

theorem P_h (hDh : ∀ t : H, ∀ z ∈ D, tr R' t (k + 2) z ∈ D) (t : H) {ω : Ω}
    (hω : ω ∈ 𝒢.good) (v : L2 (Tup R (k + 2))) : 𝒢.P D (t • ω) v = 𝒢.P D ω v := by
  obtain ⟨h1, h2⟩ := 𝒢.gen_h D hDh t hω
  rw [P_eq, P_eq]
  exact congrArg (v - ·) (starProjection_conj (𝒢.gen D ω) (𝒢.gen D (t • ω))
    (LinearIsometryEquiv.refl ℂ _) h1 h2 v)

theorem mem_perp {ω : Ω} {w : L2 (Tup R (k + 2))} (hw : w ∈ (cspan (𝒢.gen D ω))ᗮ) :
    dop R (k + 2) w = 0 ∧ (∀ v, ⟪dop R (k + 1) v, w⟫_ℂ = 0) ∧
      ∀ z ∈ D, ⟪𝒢.Th ω z, w⟫_ℂ = 0 := by
  have h : ∀ j, ⟪𝒢.gen D ω j, w⟫_ℂ = 0 := fun j =>
    Submodule.inner_right_of_mem_orthogonal (mem_cspan _ j) hw
  refine ⟨?_, fun v => ?_, fun z hz => h (.inr (.inr ⟨z, hz⟩))⟩
  · ext t
    have h1 := h (.inr (.inl t))
    change ⟪adjoint (dop R (k + 2)) (e t), w⟫_ℂ = 0 at h1
    rw [adjoint_inner_left, inner_e] at h1
    exact h1
  · have e1 : adjoint (dop R (k + 1)) w = 0 := by
      ext y
      rw [← inner_e y, adjoint_inner_right]
      exact h (.inl y)
    rw [← adjoint_inner_right, e1, inner_zero_right]

/-! ### The two operators -/

/-- The cut of the composite of the chain map with the target coboundary. -/
def dB (n : ℕ) (ω : Ω) : L2 (Tup R (k + 2)) →L[ℂ] L2 (Tup R' (k + 3)) :=
  dop R' (k + 2) ∘L 𝒢.Bop n ω

theorem norm_dB (n : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ ω, ‖𝒢.dB n ω‖ ≤ c := by
  obtain ⟨N, h⟩ := 𝒢.sparse_B n
  refine ⟨‖dop R' (k + 2)‖ * (N : ℝ) ^ 2 + 1, by positivity, fun ω => ?_⟩
  refine (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left ?_
    (norm_nonneg _)).trans (le_add_of_nonneg_right zero_le_one))
  exact opNorm_le_bound _ (by positivity) fun v => norm_sop_le (h ω) v

def cB (n : ℕ) : ℝ := (𝒢.norm_dB n).choose

open Classical in
def T1 (n : ℕ) (ω : Ω) : L2 (Tup R' (k + 3)) →L[ℂ] L2 (Tup R (k + 2)) :=
  if ω ∈ 𝒢.good then ((𝒢.cB n)⁻¹ : ℂ) • (𝒢.P D ω ∘L adjoint (𝒢.dB n ω)) else 0

open Classical in
def T2 (n : ℕ) (ω : Ω) : L2 (Tup R (k + 2)) →L[ℂ] L2 (Tup R (k + 2)) :=
  if ω ∈ 𝒢.good then 𝒢.P D ω ∘L 𝒢.Jop n ω else 0

theorem T1_of {n : ℕ} {ω : Ω} (hω : ω ∈ 𝒢.good) :
    𝒢.T1 D n ω = ((𝒢.cB n)⁻¹ : ℂ) • (𝒢.P D ω ∘L adjoint (𝒢.dB n ω)) := by
  classical
  rw [T1, if_pos hω]

theorem T2_of {n : ℕ} {ω : Ω} (hω : ω ∈ 𝒢.good) : 𝒢.T2 D n ω = 𝒢.P D ω ∘L 𝒢.Jop n ω := by
  classical
  rw [T2, if_pos hω]

theorem norm_cB_inv (n : ℕ) : ‖((𝒢.cB n)⁻¹ : ℂ)‖ = (𝒢.cB n)⁻¹ := by
  have h : 0 ≤ 𝒢.cB n := (𝒢.norm_dB n).choose_spec.1.le
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg h]

theorem norm_T1 (n : ℕ) (ω : Ω) : ‖𝒢.T1 D n ω‖ ≤ 1 := by
  classical
  unfold T1
  split_ifs
  swap
  · rw [norm_zero]
    exact zero_le_one
  have hc : 0 < 𝒢.cB n ∧ ∀ ω, ‖𝒢.dB n ω‖ ≤ 𝒢.cB n := (𝒢.norm_dB n).choose_spec
  rw [norm_smul, norm_cB_inv, inv_mul_le_one₀ hc.1]
  refine (opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) (𝒢.norm_P_le D ω)).trans (hc.2 ω)

theorem norm_Jop (n : ℕ) (ω : Ω) : ‖𝒢.Jop n ω‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun v => ?_
  have h := norm_sop_le (𝒢.sparse_J n ω) v
  rwa [Nat.cast_one, one_pow] at h

theorem norm_T2 (n : ℕ) (ω : Ω) : ‖𝒢.T2 D n ω‖ ≤ 1 := by
  classical
  unfold T2
  split_ifs
  swap
  · rw [norm_zero]
    exact zero_le_one
  exact (opNorm_comp_le _ _).trans
    (mul_le_one₀ (𝒢.norm_P_le D ω) (norm_nonneg _) (𝒢.norm_Jop n ω))

theorem measOp_Bop (n : ℕ) : MeasOp (𝒢.Bop n) := by
  classical
  obtain ⟨N, h⟩ := 𝒢.sparse_B n
  refine measOp_sop h fun x t => ?_
  have e : (fun ω => 𝒢.Brow n ω x t) = fun ω => if 𝒢.Bg n ω x.1 then
      (fun v : Fin (k + 2) → G => 𝒢.ρ (k + 2) (single v 1) t.1) (fun i => 𝒢.v ω (x.1 i))
      else 0 := by
    funext ω
    unfold Brow
    split_ifs
    · rw [row_apply, β_single]
      rfl
    · rfl
  rw [e]
  exact Measurable.ite (𝒢.measurable_Bg n x.1).setOf (𝒢.measurable_of_v x.1 fun v => 𝒢.ρ (k + 2) (single v 1) t.1) measurable_const

theorem measOp_Jop (n : ℕ) : MeasOp (𝒢.Jop n) := by
  classical
  refine measOp_sop (𝒢.sparse_J n) fun x t => ?_
  have e : (fun ω => 𝒢.Jrow n ω x t) =
      fun ω => if 𝒢.Ag n ω x.1 then 0 else (single x 1 : Tup R (k + 2) →₀ ℝ) t := by
    funext ω
    unfold Jrow
    split_ifs <;> rfl
  rw [e]
  exact Measurable.ite (𝒢.measurable_Ag n x.1).setOf measurable_const measurable_const

theorem measOp_T1 [Countable D] (n : ℕ) : MeasOp (𝒢.T1 D n) := by
  classical
  have h1 : MeasOp fun ω => adjoint (𝒢.dB n ω) :=
    MeasOp.adjoint (MeasOp.comp (T := fun _ => dop R' (k + 2))
      (fun _ => stronglyMeasurable_const) (𝒢.measOp_Bop n))
  intro v
  have e : (fun ω => 𝒢.T1 D n ω v) =
      𝒢.good.indicator fun ω => ((𝒢.cB n)⁻¹ : ℂ) • 𝒢.P D ω (adjoint (𝒢.dB n ω) v) := by
    funext ω
    by_cases hω : ω ∈ 𝒢.good
    · rw [Set.indicator_of_mem hω, 𝒢.T1_of D hω]
      rfl
    · rw [Set.indicator_of_notMem hω, T1, if_neg hω]
      rfl
  rw [e]
  exact (((𝒢.measOp_P D).apply (h1 v)).const_smul ((𝒢.cB n)⁻¹ : ℂ)).indicator 𝒢.good_meas

theorem measOp_T2 [Countable D] (n : ℕ) : MeasOp (𝒢.T2 D n) := by
  classical
  intro v
  have e : (fun ω => 𝒢.T2 D n ω v) =
      𝒢.good.indicator fun ω => 𝒢.P D ω (𝒢.Jop n ω v) := by
    funext ω
    by_cases hω : ω ∈ 𝒢.good
    · rw [Set.indicator_of_mem hω, 𝒢.T2_of D hω]
      rfl
    · rw [Set.indicator_of_notMem hω, T2, if_neg hω]
      rfl
  rw [e]
  exact ((𝒢.measOp_P D).apply (𝒢.measOp_Jop n v)).indicator 𝒢.good_meas

/-! ### Equivariance of the two operators -/

theorem Bop_g (g : G) (n : ℕ) {ω : Ω} (hω : ω ∈ 𝒢.good) (η : L2 (Tup R (k + 2))) :
    𝒢.Bop n (g • ω) (tr R g _ η) = 𝒢.Bop n ω η := by
  classical
  obtain ⟨N, h⟩ := 𝒢.sparse_B n
  have key : ∀ (x : Tup R' (k + 2)) (s : Tup R (k + 2)),
      𝒢.Brow n (g • ω) x (tact R g _ s) = 𝒢.Brow n ω x s := by
    intro x s
    unfold Brow
    rw [𝒢.Bg_g]
    split_ifs
    swap
    · rfl
    have e : 𝒢.v (g • ω) ∘ x.1 = (g * ·) ∘ (𝒢.v ω ∘ x.1) := funext fun i => 𝒢.v_g g ω hω _
    have es : (tact R g (k + 2) s).1 = (g * ·) ∘ s.1 := rfl
    rw [row_apply, row_apply, β_single, β_single, e, es, ← push_single, 𝒢.ρ_g,
      push_apply_of_injective (mul_right_injective g)]
  have h1 := sop_conj (h ω) (h (g • ω)) (Equiv.refl _) (tact R g (k + 2)) key η
  refine h1.trans ?_
  ext x
  rfl

theorem Bop_h (t : H) (n : ℕ) {ω : Ω} (hω : ω ∈ 𝒢.good) (η : L2 (Tup R (k + 2))) :
    𝒢.Bop n (t • ω) η = tr R' t _ (𝒢.Bop n ω η) := by
  classical
  obtain ⟨N, h⟩ := 𝒢.sparse_B n
  have key : ∀ (x : Tup R' (k + 2)) (s : Tup R (k + 2)),
      𝒢.Brow n (t • ω) (tact R' t _ x) s = 𝒢.Brow n ω x s := by
    intro x s
    have ex : (tact R' t (k + 2) x).1 = (t * ·) ∘ x.1 := rfl
    have e : 𝒢.v (t • ω) ∘ ((t * ·) ∘ x.1) = 𝒢.v ω ∘ x.1 := funext fun i => 𝒢.v_h t ω hω _
    unfold Brow
    rw [ex, 𝒢.Bg_h]
    split_ifs
    swap
    · rfl
    rw [row_apply, row_apply, β_single, β_single, e]
  have h1 := sop_conj (h ω) (h (t • ω)) (tact R' t (k + 2)) (Equiv.refl _) key η
  have e : perm (Equiv.refl (Tup R (k + 2))) η = η := by
    ext x
    rfl
  rw [e] at h1
  exact h1

theorem Jop_g (g : G) (n : ℕ) (ω : Ω) (w : L2 (Tup R (k + 2))) :
    𝒢.Jop n (g • ω) (tr R g _ w) = tr R g _ (𝒢.Jop n ω w) := by
  classical
  refine sop_conj (𝒢.sparse_J n ω) (𝒢.sparse_J n (g • ω)) (tact R g (k + 2))
    (tact R g (k + 2)) (fun x s => ?_) w
  have ex : (tact R g (k + 2) x).1 = (g * ·) ∘ x.1 := rfl
  unfold Jrow
  rw [ex, 𝒢.Ag_g]
  split_ifs
  · rfl
  rw [Finsupp.single_apply, Finsupp.single_apply]
  simp only [(tact R g (k + 2)).injective.eq_iff]

theorem Jop_h (t : H) (n : ℕ) (ω : Ω) : 𝒢.Jop n (t • ω) = 𝒢.Jop n ω := by
  have e : 𝒢.Jrow n (t • ω) = 𝒢.Jrow n ω := by
    funext x
    unfold Jrow
    exact if_congr (𝒢.Ag_h t n ω x.1) rfl rfl
  unfold Jop
  rw [e]

theorem T1_g (g : G) (n : ℕ) (ω : Ω) (w : L2 (Tup R' (k + 3))) :
    𝒢.T1 D n (g • ω) (perm (Equiv.refl _) w) = perm (tact R g _) (𝒢.T1 D n ω w) := by
  have ew : perm (Equiv.refl (Tup R' (k + 3))) w = w := by
    ext x
    rfl
  rw [ew]
  by_cases hω : ω ∈ 𝒢.good
  swap
  · have h' : g • ω ∉ 𝒢.good := by rwa [𝒢.good_g]
    classical
    simp [T1, hω, h']
  have h' : g • ω ∈ 𝒢.good := (𝒢.good_g g ω).2 hω
  have ha : adjoint (𝒢.dB n (g • ω)) w = tr R g _ (adjoint (𝒢.dB n ω) w) := by
    refine adj_conj (𝒢.dB n ω) (𝒢.dB n (g • ω)) (tr R g _) (LinearIsometryEquiv.refl ℂ _)
      (fun x => ?_) w
    exact congrArg (dop R' (k + 2)) (𝒢.Bop_g g n hω x)
  rw [𝒢.T1_of D h', 𝒢.T1_of D hω, _root_.smul_apply, _root_.smul_apply, comp_apply, comp_apply,
    ha, 𝒢.P_g D g hω, map_smul]
  rfl

theorem T1_h (hDh : ∀ t : H, ∀ z ∈ D, tr R' t (k + 2) z ∈ D) (t : H) (n : ℕ) (ω : Ω)
    (w : L2 (Tup R' (k + 3))) :
    𝒢.T1 D n (t • ω) (perm (tact R' t _) w) = perm (Equiv.refl _) (𝒢.T1 D n ω w) := by
  have ev : ∀ v : L2 (Tup R (k + 2)), perm (Equiv.refl _) v = v := by
    intro v
    ext x
    rfl
  rw [ev]
  by_cases hω : ω ∈ 𝒢.good
  swap
  · have h' : t • ω ∉ 𝒢.good := by rwa [𝒢.good_h]
    classical
    simp [T1, hω, h']
  have h' : t • ω ∈ 𝒢.good := (𝒢.good_h t ω).2 hω
  have ha : adjoint (𝒢.dB n (t • ω)) (tr R' t _ w) = adjoint (𝒢.dB n ω) w := by
    refine adj_conj (𝒢.dB n ω) (𝒢.dB n (t • ω)) (LinearIsometryEquiv.refl ℂ _) (tr R' t _)
      (fun x => ?_) w
    exact (congrArg (dop R' (k + 2)) (𝒢.Bop_h t n hω x)).trans (dop_tr R' t _ _)
  change 𝒢.T1 D n (t • ω) (tr R' t _ w) = _
  rw [𝒢.T1_of D h', 𝒢.T1_of D hω, _root_.smul_apply, _root_.smul_apply, comp_apply, comp_apply,
    ha, 𝒢.P_h D hDh t hω]

theorem T2_g (g : G) (n : ℕ) (ω : Ω) (w : L2 (Tup R (k + 2))) :
    𝒢.T2 D n (g • ω) (perm (tact R g _) w) = perm (tact R g _) (𝒢.T2 D n ω w) := by
  change 𝒢.T2 D n (g • ω) (tr R g _ w) = tr R g _ (𝒢.T2 D n ω w)
  by_cases hω : ω ∈ 𝒢.good
  swap
  · have h' : g • ω ∉ 𝒢.good := by rwa [𝒢.good_g]
    classical
    rw [T2, T2, if_neg hω, if_neg h', _root_.zero_apply, _root_.zero_apply, map_zero]
  have h' : g • ω ∈ 𝒢.good := (𝒢.good_g g ω).2 hω
  rw [𝒢.T2_of D h', 𝒢.T2_of D hω, comp_apply, comp_apply, 𝒢.Jop_g, 𝒢.P_g D g hω]

theorem T2_h (hDh : ∀ t : H, ∀ z ∈ D, tr R' t (k + 2) z ∈ D) (t : H) (n : ℕ) (ω : Ω)
    (w : L2 (Tup R (k + 2))) :
    𝒢.T2 D n (t • ω) (perm (Equiv.refl _) w) = perm (Equiv.refl _) (𝒢.T2 D n ω w) := by
  have ev : ∀ v : L2 (Tup R (k + 2)), perm (Equiv.refl _) v = v := by
    intro v
    ext x
    rfl
  rw [ev, ev]
  by_cases hω : ω ∈ 𝒢.good
  swap
  · have h' : t • ω ∉ 𝒢.good := by rwa [𝒢.good_h]
    classical
    rw [T2, T2, if_neg hω, if_neg h']
  have h' : t • ω ∈ 𝒢.good := (𝒢.good_h t ω).2 hω
  rw [𝒢.T2_of D h', 𝒢.T2_of D hω, comp_apply, comp_apply, 𝒢.Jop_h, 𝒢.P_h D hDh t hω]

/-! ### Where the columns vanish -/

theorem T1_e {n : ℕ} {ω : Ω} (y : Tup R' (k + 3)) (hy : 𝒢.Bg n ω y.1) :
    𝒢.T1 D n ω (e y) = 0 := by
  have hω := hy.1
  set c := 𝒢.β ω (k + 3) (single y.1 1) with hc
  have hr : ∀ t ∈ c.support, Rips R t := 𝒢.β_rips ω _
  set u : L2 (Tup R (k + 3)) := ∑ t ∈ (row R c).support, (row R c t : ℂ) • e t with hu
  have hu' : ∀ f : L2 (Tup R (k + 3)), ⟪u, f⟫_ℂ = ev R f c := by
    intro f
    rw [← rowv_row R (fun _ : Unit => c) f () hr, hu, sum_inner, rowv]
    refine sum_congr rfl fun t _ => ?_
    rw [inner_smul_left, inner_e, Complex.conj_ofReal]
  have ha : adjoint (𝒢.dB n ω) (e y) = adjoint (dop R (k + 2)) u := by
    refine ext_inner_right ℂ fun f => ?_
    rw [adjoint_inner_left, adjoint_inner_left, inner_e, hu']
    exact 𝒢.dop_Bop f y hy
  have hm : adjoint (dop R (k + 2)) u ∈ cspan (𝒢.gen D ω) := by
    rw [hu, map_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (mem_cspan (𝒢.gen D ω) (.inr (.inl t)))
  rw [𝒢.T1_of D hω, _root_.smul_apply, comp_apply, ha, P_eq,
    (cspan (𝒢.gen D ω)).starProjection_eq_self_iff.2 hm, sub_self, smul_zero]

theorem Jop_apply (n : ℕ) (ω : Ω) (v : L2 (Tup R (k + 2))) (x : Tup R (k + 2))
    [Decidable (𝒢.Ag n ω x.1)] :
    𝒢.Jop n ω v x = if 𝒢.Ag n ω x.1 then 0 else v x := by
  classical
  rw [Jop, sop_apply (𝒢.sparse_J n ω)]
  unfold rowv Jrow
  split_ifs
  · simp
  · have hs : (single x (1 : ℝ)).support = {x} := by
      ext y
      rw [Finsupp.mem_support_iff, Finsupp.single_apply, mem_singleton]
      split_ifs with h'
      · exact ⟨fun _ => h', fun _ => one_ne_zero⟩
      · exact ⟨fun h'' => absurd rfl h'', fun h'' => absurd h'' h'⟩
    rw [hs, sum_singleton, Finsupp.single_eq_same,
      Complex.ofReal_one, one_mul]

theorem Jop_e (n : ℕ) (ω : Ω) (x : Tup R (k + 2)) [Decidable (𝒢.Ag n ω x.1)] :
    𝒢.Jop n ω (e x) = if 𝒢.Ag n ω x.1 then 0 else e x := by
  classical
  ext s
  rw [Jop_apply]
  by_cases h : s = x
  · subst h
    split_ifs <;> rfl
  · have e0 : (e x : L2 (Tup R (k + 2))) s = 0 := by rw [e_apply, if_neg h]
    split_ifs <;> simp [e0]

theorem T2_e {n : ℕ} {ω : Ω} (x : Tup R (k + 2)) (hx : 𝒢.Ag n ω x.1) :
    𝒢.T2 D n ω (e x) = 0 := by
  classical
  rw [𝒢.T2_of D hx.1, comp_apply, Jop_e, if_pos hx, map_zero]

/-! ### The pointwise estimate -/

theorem norm_P_split (hD : ∀ z ∈ D, dop R' (k + 2) z = 0)
    (hDd : ∀ z, dop R' (k + 2) z = 0 → z ∈ closure D) {ω : Ω} (hω : ω ∈ 𝒢.good)
    (hDm : ∀ z ∈ D, Memℓp (𝒢.pulled ω z) 2) (n : ℕ) (v : L2 (Tup R (k + 2))) :
    ‖𝒢.P D ω v‖ ^ 2 ≤ ‖(crange (𝒢.T1 D n ω)).starProjection v‖ ^ 2 +
      ‖(crange (𝒢.T2 D n ω)).starProjection v‖ ^ 2 := by
  classical
  set W : Submodule ℂ (L2 (Tup R (k + 2))) := (cspan (𝒢.gen D ω))ᗮ with hW
  set N : Submodule ℂ (L2 (Tup R (k + 2))) :=
    W ⊓ LinearMap.ker (𝒢.dB n ω : L2 (Tup R (k + 2)) →ₗ[ℂ] L2 (Tup R' (k + 3))) with hN
  have hNc : IsClosed (N : Set (L2 (Tup R (k + 2)))) :=
    (Submodule.isClosed_orthogonal _).inter (ContinuousLinearMap.isClosed_ker (𝒢.dB n ω))
  haveI : CompleteSpace N := hNc.completeSpace_coe
  have hP : ∀ w, 𝒢.P D ω w ∈ W := fun w => W.starProjection_apply_mem w
  have hPW : ∀ w ∈ W, 𝒢.P D ω w = w := fun w hw => W.starProjection_eq_self_iff.2 hw
  have Padj : adjoint (𝒢.P D ω) = 𝒢.P D ω :=
    (isSelfAdjoint_starProjection W).adjoint_eq
  refine norm_sq_proj_le W N (crange (𝒢.T1 D n ω)) (crange (𝒢.T2 D n ω))
    inf_le_left (fun b bW bN => ?_) (fun a aN => ?_) v
  · refine mem_crange_of W (𝒢.T1 D n ω) (fun w => ?_) bW fun u uW hu => ?_
    · rw [𝒢.T1_of D hω]
      exact W.smul_mem _ (hP _)
    refine Submodule.inner_right_of_mem_orthogonal (K := N) ⟨uW, ?_⟩ bN
    rw [𝒢.T1_of D hω, map_smulₛₗ, adjoint_comp, adjoint_adjoint, Padj, _root_.smul_apply,
      comp_apply, hPW u uW] at hu
    refine (smul_eq_zero.1 hu).resolve_left ?_
    rw [map_inv₀, Complex.conj_ofReal, inv_eq_zero, Complex.ofReal_eq_zero]
    exact (𝒢.norm_dB n).choose_spec.1.ne'
  · obtain ⟨aW, aker⟩ := aN
    change 𝒢.dB n ω a = 0 at aker
    refine mem_crange_of W (𝒢.T2 D n ω) (fun w => ?_) aW fun u uW hu => ?_
    · rw [𝒢.T2_of D hω]
      exact hP _
    have hbad : ∀ x : Tup R (k + 2), ¬𝒢.Ag n ω x.1 → u x = 0 := by
      intro x hx
      have h1 : ⟪e x, adjoint (𝒢.T2 D n ω) u⟫_ℂ = 0 := by rw [hu, inner_zero_right]
      rw [adjoint_inner_right, 𝒢.T2_of D hω, comp_apply, Jop_e, if_neg hx,
        ← adjoint_inner_right, Padj, hPW u uW, inner_e] at h1
      exact h1
    obtain ⟨hdu, horth, hTh⟩ := 𝒢.mem_perp D uW
    obtain ⟨hda, -, -⟩ := 𝒢.mem_perp D aW
    have agree : ∀ f g : L2 (Tup R (k + 2)), (∀ x, 𝒢.Ag n ω x.1 → f x = g x) →
        ⟪u, f⟫_ℂ = ⟪u, g⟫_ℂ := by
      intro f g h
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun x => ?_
      by_cases hx : 𝒢.Ag n ω x.1
      · rw [h x hx]
      · rw [hbad x hx, inner_zero_left, inner_zero_left]
    have hz : ∀ z ∈ closure D, ⟪u, 𝒢.Aop n ω z⟫_ℂ = 0 := by
      intro z hz
      have hcl : IsClosed {z | ⟪u, 𝒢.Aop n ω z⟫_ℂ = 0} :=
        isClosed_eq ((innerSL ℂ u).continuous.comp (𝒢.Aop n ω).continuous) continuous_const
      refine closure_minimal (fun z hz => ?_) hcl hz
      change ⟪u, 𝒢.Aop n ω z⟫_ℂ = 0
      rw [agree _ (𝒢.Th ω z) fun x hx => ?_, inner_eq_zero_symm]
      · exact hTh z hz
      · rw [𝒢.Aop_apply z x hx, 𝒢.Th_apply (hDm z hz)]
        rfl
    have hBa : 𝒢.Bop n ω a ∈ closure D := hDd _ aker
    have h1 := hz _ hBa
    rw [agree _ (a - dop R (k + 1) (𝒢.Uop n ω a)) fun x hx => ?_, inner_sub_right,
      inner_eq_zero_symm.1 (horth _), sub_zero] at h1
    · exact h1
    · rw [𝒢.Aop_Bop hda x hx, lp.coeFn_sub, Pi.sub_apply]

/-! ### The theorem -/

variable {X Y : Set Ω} [MeasurableConstSMul G Ω] [MeasurableConstSMul H Ω]
  [SMulInvariantMeasure G Ω μ] [SMulInvariantMeasure H Ω μ]

/-- **Density of the pulled back cocycles.** -/
theorem density (hX : IsFundamentalDomain G X μ) (hY : IsFundamentalDomain H Y μ)
    (hXf : μ X ≠ ⊤) (hYf : μ Y ≠ ⊤) (hDc : D.Countable)
    (hDh : ∀ t : H, ∀ z ∈ D, tr R' t (k + 2) z ∈ D) (hD : ∀ z ∈ D, dop R' (k + 2) z = 0)
    (hDd : ∀ z, dop R' (k + 2) z = 0 → z ∈ closure D)
    (hDm : ∀ z ∈ D, ∀ᵐ ω ∂μ, Memℓp (𝒢.pulled ω z) 2) :
    ∀ᵐ ω ∂μ, ∀ ξ : L2 (Tup R (k + 2)), dop R (k + 2) ξ = 0 →
      ξ ∈ closure (Submodule.span ℂ (Set.range (dop R (k + 1)) ∪ 𝒢.Th ω '' D) :
        Set (L2 (Tup R (k + 2)))) := by
  classical
  haveI : Countable D := hDc.to_subtype
  haveI : IsFiniteMeasure (μ.restrict X) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hXf.lt_top⟩
  haveI : IsFiniteMeasure (μ.restrict Y) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hYf.lt_top⟩
  letI : Fintype (Base R (k + 1)) := Fintype.ofFinite _
  letI : Fintype (Base R' (k + 2)) := Fintype.ofFinite _
  have hDm' : ∀ᵐ ω ∂μ, ω ∈ 𝒢.good ∧ ∀ z ∈ D, Memℓp (𝒢.pulled ω z) 2 :=
    𝒢.good_ae.and ((ae_ball_iff hDc).2 hDm)
  -- the bound at level `n`
  set B1 : ℕ → ℝ≥0∞ := fun n =>
    ∑ j : Base R' (k + 2), μ.restrict X {ω | ¬𝒢.Bg n ω j.1.1} with hB1
  set B2 : ℕ → ℝ≥0∞ := fun n =>
    ∑ j : Base R (k + 1), μ.restrict Y {ω | ¬𝒢.Ag n ω j.1.1} with hB2
  set base : Finset (Tup R (k + 2)) := univ.image fun b : Base R (k + 1) => b.1 with hbase
  have inj : Set.InjOn (fun b : Base R (k + 1) => b.1) (univ : Finset (Base R (k + 1))) :=
    fun a _ b _ h => Subtype.ext h
  have sum_base : ∀ f : Tup R (k + 2) → ℝ≥0∞,
      ∑ x ∈ base, f x = ∑ i : Base R (k + 1), f (split R (k + 1) (1, i)) := by
    intro f
    rw [hbase, sum_image inj]
    simp only [split_one]
  have bound1 : ∀ n, ∑ x ∈ base, ∫⁻ ω in Y,
      ENNReal.ofReal (‖(crange (𝒢.T1 D n ω)).starProjection (e x)‖ ^ 2) ∂μ ≤ B1 n := by
    intro n
    refine lintegral_dim_le (𝒢.measOp_T1 D n) (𝒢.norm_T1 D n) _ base _ fun kk => ?_
    set a : Ω → G × Base R (k + 1) → H × Base R' (k + 2) → ℝ≥0∞ := fun ω x y =>
      entry (𝒢.T1 D n) kk ω (split R (k + 1) x) (split R' (k + 2) y) with ha
    have am : ∀ x y, Measurable fun ω => a ω x y := fun x y =>
      measurable_entry (𝒢.measOp_T1 D n) (𝒢.norm_T1 D n) kk _ _
    have ag : ∀ (g : G) ω x y, a (g • ω) (g * x.1, x.2) y = a ω x y := by
      intro g ω x y
      simp only [ha, split_mul]
      exact entry_conj (𝒢.T1 D n) (𝒢.norm_T1 D n) kk ω (g • ω) (tact R g _) (Equiv.refl _)
        (𝒢.T1_g D g n ω) _ _
    have ah : ∀ (h : H) ω x y, a (h • ω) x (h * y.1, y.2) = a ω x y := by
      intro h ω x y
      simp only [ha, split_mul]
      exact entry_conj (𝒢.T1 D n) (𝒢.norm_T1 D n) kk ω (h • ω) (Equiv.refl _) (tact R' h _)
        (𝒢.T1_h D hDh h n ω) _ _
    have l : ∀ ω x, ∑' y, entry (𝒢.T1 D n) kk ω x y =
        ∑' h : H, ∑ j : Base R' (k + 2), entry (𝒢.T1 D n) kk ω x (split R' (k + 2) (h, j)) := by
      intro ω x
      rw [← (split R' (k + 2)).tsum_eq]
      exact tsum_prod_fin _
    have r : ∀ ω y, ∑' x, entry (𝒢.T1 D n) kk ω x y =
        ∑' g : G, ∑ i : Base R (k + 1), entry (𝒢.T1 D n) kk ω (split R (k + 1) (g, i)) y := by
      intro ω y
      rw [← (split R (k + 1)).tsum_eq]
      exact tsum_prod_fin _
    rw [sum_base]
    simp only [l]
    refine (transport_free hX hY a am ag ah univ univ).trans_le (sum_le_sum fun j _ => ?_)
    simp only [ha, ← r, split_one]
    have s : MeasurableSet {ω | ¬𝒢.Bg n ω j.1.1} := (𝒢.measurable_Bg n j.1.1).not.setOf
    rw [← lintegral_indicator_one s]
    refine lintegral_mono fun ω => ?_
    refine (tsum_entry_row_le (𝒢.T1 D n) (𝒢.norm_T1 D n) kk ω j.1).trans ?_
    have sub : {ω | 𝒢.T1 D n ω (e j.1) ≠ 0} ⊆ {ω | ¬𝒢.Bg n ω j.1.1} :=
      fun ω h hb => h (𝒢.T1_e D j.1 hb)
    exact Set.indicator_le_indicator_of_subset sub (fun _ => zero_le) ω
  have bound2 : ∀ n, ∑ x ∈ base, ∫⁻ ω in Y,
      ENNReal.ofReal (‖(crange (𝒢.T2 D n ω)).starProjection (e x)‖ ^ 2) ∂μ ≤ B2 n := by
    intro n
    refine lintegral_dim_le (𝒢.measOp_T2 D n) (𝒢.norm_T2 D n) _ base _ fun kk => ?_
    set a : Ω → G × Base R (k + 1) → G × Base R (k + 1) → ℝ≥0∞ := fun ω x y =>
      entry (𝒢.T2 D n) kk ω (split R (k + 1) x) (split R (k + 1) y) with ha
    have am : ∀ x y, Measurable fun ω => a ω x y := fun x y =>
      measurable_entry (𝒢.measOp_T2 D n) (𝒢.norm_T2 D n) kk _ _
    have ag : ∀ (g : G) ω x y, a (g • ω) (g * x.1, x.2) (g * y.1, y.2) = a ω x y := by
      intro g ω x y
      simp only [ha, split_mul]
      exact entry_conj (𝒢.T2 D n) (𝒢.norm_T2 D n) kk ω (g • ω) (tact R g _) (tact R g _)
        (𝒢.T2_g D g n ω) _ _
    have ah : ∀ (h : H) ω x y, a (h • ω) x y = a ω x y := by
      intro h ω x y
      exact entry_conj (𝒢.T2 D n) (𝒢.norm_T2 D n) kk ω (h • ω) (Equiv.refl _) (Equiv.refl _)
        (𝒢.T2_h D hDh h n ω) _ _
    have l : ∀ ω x, ∑' y, entry (𝒢.T2 D n) kk ω x y =
        ∑' g : G, ∑ j : Base R (k + 1), entry (𝒢.T2 D n) kk ω x (split R (k + 1) (g, j)) := by
      intro ω x
      rw [← (split R (k + 1)).tsum_eq]
      exact tsum_prod_fin _
    have r : ∀ ω y, ∑' x, entry (𝒢.T2 D n) kk ω x y =
        ∑' g : G, ∑ i : Base R (k + 1), entry (𝒢.T2 D n) kk ω (split R (k + 1) (g, i)) y := by
      intro ω y
      rw [← (split R (k + 1)).tsum_eq]
      exact tsum_prod_fin _
    rw [sum_base]
    simp only [l]
    refine (transport_diag hY a am ag ah univ univ).trans_le
      (sum_le_sum fun j _ => ?_)
    simp only [ha, ← r, split_one]
    have s : MeasurableSet {ω | ¬𝒢.Ag n ω j.1.1} := (𝒢.measurable_Ag n j.1.1).not.setOf
    rw [← lintegral_indicator_one s]
    refine lintegral_mono fun ω => ?_
    refine (tsum_entry_row_le (𝒢.T2 D n) (𝒢.norm_T2 D n) kk ω j.1).trans ?_
    have sub : {ω | 𝒢.T2 D n ω (e j.1) ≠ 0} ⊆ {ω | ¬𝒢.Ag n ω j.1.1} :=
      fun ω h hb => h (𝒢.T2_e D j.1 hb)
    exact Set.indicator_le_indicator_of_subset sub (fun _ => zero_le) ω
  -- the bounds tend to zero
  have lim : Tendsto (fun n => B1 n + B2 n) atTop (𝓝 0) := by
    have h1 : Tendsto B1 atTop (𝓝 (∑ _j : Base R' (k + 2), 0)) := by
      refine tendsto_finsetSum _ fun j _ => tendsto_bad _ _ (fun n => 𝒢.measurable_Bg n _) ?_
      filter_upwards [ae_restrict_of_ae 𝒢.good_ae] with ω hω
      exact 𝒢.eventually_Bg hω _
    have h2 : Tendsto B2 atTop (𝓝 (∑ _j : Base R (k + 1), 0)) := by
      refine tendsto_finsetSum _ fun j _ => tendsto_bad _ _ (fun n => 𝒢.measurable_Ag n _) ?_
      filter_upwards [ae_restrict_of_ae 𝒢.good_ae] with ω hω
      exact 𝒢.eventually_Ag hω _
    simpa only [sum_const_zero, add_zero] using h1.add h2
  -- so the projection vanishes on the base simplices
  have Pm : ∀ x : Tup R (k + 2), Measurable fun ω => ENNReal.ofReal (‖𝒢.P D ω (e x)‖ ^ 2) :=
    fun x => ((𝒢.measOp_P D (e x)).norm.measurable.pow_const 2).ennreal_ofReal
  have zero : ∑ x ∈ base, ∫⁻ ω in Y, ENNReal.ofReal (‖𝒢.P D ω (e x)‖ ^ 2) ∂μ = 0 := by
    refine le_antisymm (ge_of_tendsto' lim fun n => ?_) zero_le
    refine le_trans ?_ (add_le_add (bound1 n) (bound2 n))
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have m1 : Measurable fun ω =>
        ENNReal.ofReal (‖(crange (𝒢.T1 D n ω)).starProjection (e x)‖ ^ 2) := by
      refine measurable_of_tendsto_metrizable
        (f := fun j ω => ENNReal.ofReal (‖Vk (𝒢.T1 D n ω) j (e x)‖ ^ 2)) (fun j => ?_)
        (tendsto_pi_nhds.2 fun ω =>
          ENNReal.tendsto_ofReal (tendsto_norm_sq_Vk _ (𝒢.norm_T1 D n ω) _))
      simp only [← tsum_entry_col]
      exact measurable_tsum_ennreal fun y =>
        measurable_entry (𝒢.measOp_T1 D n) (𝒢.norm_T1 D n) j x y
    rw [← lintegral_add_left m1]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae hDm'] with ω hω
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (𝒢.norm_P_split D hD hDd hω.1 hω.2 n (e x))
  have onY : ∀ᵐ ω ∂μ.restrict Y, ∀ i : Base R (k + 1), 𝒢.P D ω (e i.1) = 0 := by
    refine ae_all_iff.2 fun i => ?_
    have h := (sum_eq_zero_iff.1 zero) i.1 (mem_image.2 ⟨i, mem_univ _, rfl⟩)
    filter_upwards [(lintegral_eq_zero_iff (Pm i.1)).1 h] with ω hω
    have h1 : ‖𝒢.P D ω (e i.1)‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hω
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))
  -- everywhere, by invariance
  set bad : Set Ω := {ω | ¬(ω ∈ 𝒢.good → ∀ i : Base R (k + 1), 𝒢.P D ω (e i.1) = 0)} with hbad
  have badH : ∀ h : H, h • bad = bad := by
    intro h
    ext ω
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    simp only [hbad, Set.mem_setOf_eq]
    rw [𝒢.good_h]
    refine not_congr (imp_congr_right fun hω => forall_congr' fun i => ?_)
    rw [𝒢.P_h D hDh h⁻¹ hω]
  have bad0 : μ bad = 0 := by
    refine hY.measure_zero_of_invariant bad badH ?_
    have h : ∀ᵐ ω ∂μ.restrict Y, ω ∉ bad := by
      filter_upwards [onY] with ω hω h
      exact h fun _ => hω
    have h' := ae_iff.1 h
    simp only [not_not, Set.setOf_mem_eq] at h'
    exact nonpos_iff_eq_zero.1 ((Measure.le_restrict_apply _ _).trans h'.le)
  have everywhere : ∀ᵐ ω ∂μ, ∀ g : G, g • ω ∉ bad := by
    refine ae_all_iff.2 fun g => ?_
    have h : ∀ᵐ ω ∂μ, ω ∉ bad := measure_eq_zero_iff_ae_notMem.1 bad0
    exact (measurePreserving_smul g μ).quasiMeasurePreserving.ae h
  filter_upwards [everywhere, hDm'] with ω hω hgood ξ hξ
  have Pzero : 𝒢.P D ω = 0 := by
    refine clm_ext_e fun t => ?_
    obtain ⟨⟨g, i⟩, rfl⟩ := (split R (k + 1)).surjective t
    have h0 : 𝒢.P D (g⁻¹ • ω) (e i.1) = 0 := by
      have h := hω g⁻¹
      simp only [hbad, Set.mem_setOf_eq, not_not] at h
      exact h ((𝒢.good_g _ _).2 hgood.1) i
    have h1 := 𝒢.P_g D g ((𝒢.good_g g⁻¹ ω).2 hgood.1) (e i.1)
    rw [smul_inv_smul, h0, map_zero, tr_e] at h1
    exact h1
  have ξK : ξ ∈ cspan (𝒢.gen D ω) := by
    have h : 𝒢.P D ω ξ = 0 := by rw [Pzero]; rfl
    rw [P_eq, sub_eq_zero] at h
    exact (cspan (𝒢.gen D ω)).starProjection_eq_self_iff.1 h.symm
  -- remove the adjoint coboundaries
  set Z : Submodule ℂ (L2 (Tup R (k + 2))) :=
    LinearMap.ker (dop R (k + 2) : L2 (Tup R (k + 2)) →ₗ[ℂ] L2 (Tup R (k + 3))) with hZ
  haveI : CompleteSpace Z := (ContinuousLinearMap.isClosed_ker (dop R (k + 2))).completeSpace_coe
  set A : Submodule ℂ (L2 (Tup R (k + 2))) :=
    Submodule.span ℂ (Set.range (dop R (k + 1)) ∪ 𝒢.Th ω '' D) with hA
  have AZ : A ≤ Z := by
    rw [hA, Submodule.span_le]
    rintro _ (⟨w, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact dop_dop R k w
    · exact 𝒢.dop_Th hgood.1 (hD z hz)
  have map : Submodule.span ℂ (Set.range (𝒢.gen D ω)) ≤
      A.comap (Z.starProjection : L2 (Tup R (k + 2)) →ₗ[ℂ] L2 (Tup R (k + 2))) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change Z.starProjection (𝒢.gen D ω j) ∈ A
    have inA : ∀ a ∈ A, Z.starProjection a ∈ A := fun a ha => by
      rwa [Z.starProjection_eq_self_iff.2 (AZ ha)]
    rcases j with y | t | z
    · exact inA _ (Submodule.subset_span (.inl ⟨_, rfl⟩))
    · have h : Z.starProjection (adjoint (dop R (k + 2)) (e t)) = 0 := by
        rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
        intro u hu
        change dop R (k + 2) u = 0 at hu
        rw [adjoint_inner_right, hu, inner_zero_left]
      change Z.starProjection (adjoint (dop R (k + 2)) (e t)) ∈ A
      rw [h]
      exact A.zero_mem
    · exact inA _ (Submodule.subset_span (.inr ⟨z.1, z.2, rfl⟩))
  have hcl : ξ ∈ closure (Submodule.span ℂ (Set.range (𝒢.gen D ω)) : Set _) := by
    rw [← Submodule.topologicalClosure_coe]
    exact ξK
  have h := map_mem_closure (t := (A : Set (L2 (Tup R (k + 2)))))
    Z.starProjection.continuous hcl fun x hx => map hx
  rwa [Z.starProjection_eq_self_iff.2 hξ] at h

end Geo

end RankOneMERigidity.Lib.Pull
