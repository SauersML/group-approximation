/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Beta
public import SmoothAsphericalDimFour.Geometry.GraphL
public import SmoothAsphericalDimFour.Geometry.GraphSmooth
public import SmoothAsphericalDimFour.Geometry.Regular

/-!
# The place of the piece: the smooth section `a ↦ (a, z a)` of `W` near `L_#`

`Lsh D Q` is the union of the convex hulls of the points `a_S` of families of simplices with a common
vertex inside a simplex of `Q` (it contains the complex `L_#`).  `exists_place`: there are an open set
`O ⊇ Lsh` and a smooth `z` on `O` with `(a, z a) ∈ W`, off all mirrors.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped BigOperators ContDiff Real

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

/-- The closed cone `|arg z| ≤ θ`, from the argument. -/
theorem norm_mul_cos_le_re {z : ℂ} {θ : ℝ} (hθ : θ ≤ π) (h : |z.arg| ≤ θ) :
    ‖z‖ * Real.cos θ ≤ z.re := by
  have h1 : Real.cos θ ≤ Real.cos z.arg := by
    rw [← Real.cos_abs z.arg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθ h
  calc ‖z‖ * Real.cos θ ≤ ‖z‖ * Real.cos z.arg := mul_le_mul_of_nonneg_left h1 (norm_nonneg z)
    _ = z.re := Complex.norm_mul_cos_arg z

theorem abs_arg_le_of_norm_mul_cos_le {z : ℂ} {θ : ℝ} (hz : z ≠ 0) (h0 : 0 ≤ θ)
    (h : ‖z‖ * Real.cos θ ≤ z.re) : |z.arg| ≤ θ := by
  rw [← Complex.norm_mul_cos_arg z] at h
  have h1 : Real.cos θ ≤ Real.cos |z.arg| := by
    rw [Real.cos_abs]
    exact le_of_mul_le_mul_left h (norm_pos_iff.2 hz)
  by_contra h2
  exact absurd h1 (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi h0 (Complex.abs_arg_le_pi z)
    (not_le.1 h2)))

/-- In the thin cone `4 |im| < re`. -/
theorem four_abs_im_lt_re {z : ℂ} {θ : ℝ} (hz : z ≠ 0) (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 20)
    (h : ‖z‖ * Real.cos θ ≤ z.re) : 4 * |z.im| < z.re := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have ha := abs_arg_le_of_norm_mul_cos_le hz h0 h
  have hc : 1 / 2 ≤ Real.cos θ := by
    have := Real.one_sub_sq_div_two_le_cos (x := θ)
    have := pow_le_pow_left₀ h0 h1 2
    linarith
  have hi : |z.im| ≤ ‖z‖ * (1 / 20) := by
    rw [← Complex.norm_mul_sin_arg z, abs_mul, abs_norm]
    exact mul_le_mul_of_nonneg_left ((Real.abs_sin_le_abs).trans (ha.trans h1)) hn.le
  have := mul_le_mul_of_nonneg_left hc hn.le
  linarith

/-- `K * r < a` for small `r > 0`. -/
theorem eventually_mul_lt (K : ℝ) {a : ℝ} (ha : 0 < a) : ∀ᶠ r : ℝ in 𝓝[>] 0, K * r < a := by
  have : Tendsto (fun r : ℝ => K * r) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul K
  exact (this.eventually_lt_const ha).filter_mono nhdsWithin_le_nhds

namespace PlaneData

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype X] [DecidableEq X] (D : PlaneData E X)
variable {ε R ν t δ : ℝ}

theorem contDiff_w (u : X) : ContDiff ℝ ∞ fun p : E => D.w u p := by
  have e : (fun p : E => D.w u p)
      = fun p => (D.w u).linear.toContinuousLinearMap p + D.w u 0 := by
    funext p
    exact congrFun (D.w u).decomp p
  rw [e]
  exact (D.w u).linear.toContinuousLinearMap.contDiff.add contDiff_const

namespace TubeSystem

variable {D} (T : D.TubeSystem ε R ν t δ)

/-- Squeezing the tubes moves the values `w u` only by a constant times `r`. -/
theorem exists_norm_hat_sub_le (hc : IsCompact (poly (D.P1 ε R ν))) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → 2 * r ≤ T.ρ → ∀ u : X,
    ∀ p ∈ D.PP ε R ν t δ, ‖T.hat r u p - D.w u p‖ ≤ C * r := by
  classical
  have hb : ∀ S : Finset X, ∃ M : ℝ, 0 ≤ M ∧ (D.Simp S →
      ∀ e ∈ cthickening T.ρ (D.KS ε R ν t δ S), ‖T.σ S e‖ ≤ M) := by
    intro S
    by_cases hS : D.Simp S
    swap
    · exact ⟨0, le_rfl, fun h => absurd h hS⟩
    obtain ⟨M, hM⟩ := ((D.isCompact_KS (t := t) (δ := δ) hc S).cthickening
      (r := T.ρ)).exists_bound_of_continuousOn (T.smooth S hS).continuous.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun _ e he => (hM e he).trans (le_max_left _ _)⟩
  choose M hM0 hM using hb
  set Ms := ∑ S, M S with hMs
  set L := ∑ u : X, ‖(D.w u).linear.toContinuousLinearMap‖ with hL
  have hMs0 : 0 ≤ Ms := Finset.sum_nonneg fun S _ => hM0 S
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨L * (Ms * 2), by positivity, fun r hr0 hr u p hp => ?_⟩
  set S := D.supp (2 * r) p with hSd
  have hv := T.norm_val_supp hr p
  obtain ⟨hS, heK, heq⟩ := T.of_near hp hv
  set y : S → ℂ := fun v => T.squeeze r u p v.1 * D.w v.1 p with hy
  have hsqz : T.sqz r u p = T.H S (T.π S p) y := rfl
  have hdiff : T.sqz r u p - p = T.σ S (T.π S p) (y - D.val S p) := by
    conv_lhs => arg 2; rw [← heq]
    rw [hsqz, H, H, map_sub]
    abel
  have hyv : ‖y - D.val S p‖ ≤ 2 * r := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun v => ?_
    have hvr : ‖D.w v.1 p‖ < 2 * r := D.mem_supp.1 v.2
    change ‖T.squeeze r u p v.1 * D.w v.1 p - D.w v.1 p‖ ≤ 2 * r
    unfold squeeze
    split_ifs
    · rw [one_mul, sub_self, norm_zero]
      positivity
    · have e : ((1 - chi r (D.w v.1 p) : ℝ) : ℂ) * D.w v.1 p - D.w v.1 p
          = -((chi r (D.w v.1 p) : ℂ) * D.w v.1 p) := by
        push_cast
        ring
      rw [e, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h0 : 0 ≤ chi r (D.w v.1 p) := Real.smoothTransition.nonneg _
      have h1 : chi r (D.w v.1 p) ≤ 1 := Real.smoothTransition.le_one _
      rw [abs_of_nonneg h0]
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hvr.le
  have hσ : ‖T.σ S (T.π S p)‖ ≤ Ms :=
    (hM S hS _ (self_subset_cthickening _ heK)).trans
      (Finset.single_le_sum (fun S _ => hM0 S) (Finset.mem_univ S))
  have hd : ‖T.sqz r u p - p‖ ≤ Ms * (2 * r) := by
    rw [hdiff]
    exact ((T.σ S (T.π S p)).le_opNorm _).trans
      (mul_le_mul hσ hyv (norm_nonneg _) hMs0)
  have hw : T.hat r u p - D.w u p
      = (D.w u).linear.toContinuousLinearMap (T.sqz r u p - p) := by
    have h := (D.w u).linear_apply_vsub (T.sqz r u p) p
    rw [vsub_eq_sub, vsub_eq_sub] at h
    exact h.symm
  rw [hw]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have hLu : ‖(D.w u).linear.toContinuousLinearMap‖ ≤ L :=
    Finset.single_le_sum (f := fun u => ‖(D.w u).linear.toContinuousLinearMap‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ u)
  refine (mul_le_mul hLu hd (norm_nonneg _) hL0).trans_eq ?_
  ring

end TubeSystem

end PlaneData

end SmoothAsphericalDimFour.Geometry

namespace SmoothAsphericalDimFour.Planes

open SmoothAsphericalDimFour.Geometry

variable {κ η μ : ℝ} {X : Finset (Fin 4 → ℤ)}
variable (D : PlaneData ((Fin 4 → ℝ) × ℂ) X)
variable {ε R ν t δ : ℝ}

/-- The union of the hulls of the points of families of simplices with a common vertex. -/
def Lsh (Q : Finset X → Prop) : Set (Fin 4 → ℝ) :=
  ⋃ (C : Finset (Finset X)) (_ : (∃ U, Q U ∧ ∀ S ∈ C, S ⊆ U) ∧ ∃ v, ∀ S ∈ C, v ∈ S),
    convexHull ℝ ((C.image fun S => (D.pt S).1 : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ))

theorem isCompact_Lsh (Q : Finset X → Prop) : IsCompact (Lsh D Q) := by
  unfold Lsh
  refine isCompact_iUnion fun C => isCompact_iUnion fun _ => ?_
  exact (C.image fun S => (D.pt S).1).finite_toSet.isCompact_convexHull (𝕜 := ℝ)

theorem Dv_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (a : ι → Fin 4 → ℝ) (hc : ∑ i ∈ s, c i = 1)
    (n : Fin 4 → ℤ) : Dv κ η n (∑ i ∈ s, c i • a i) = ∑ i ∈ s, c i • Dv κ η n (a i) := by
  have h1 : ∑ i ∈ s, c i • dc κ η n = dc κ η n := by
    rw [← Finset.sum_smul, hc, one_smul]
  simp only [Dv_eq, lin_sum, lin_smul, smul_sub, Finset.sum_sub_distrib]
  rw [h1]

theorem continuous_Dv (n : Fin 4 → ℤ) : Continuous fun a : Fin 4 → ℝ => Dv κ η n a := by
  set l : (Fin 4 → ℝ) →ₗ[ℝ] ℂ :=
    { toFun := lin η n
      map_add' := lin_add η n
      map_smul' := fun t a => lin_smul η n t a } with hl
  have e : (fun a => Dv κ η n a) = fun a => dc κ η n - l a := funext fun a => Dv_eq κ η n a
  rw [e]
  exact continuous_const.sub l.continuous_of_finiteDimensional

/-- The data of a point of `Lsh`. -/
theorem data_of_mem_Lsh (hκ : 0 ≤ κ) (hμ : 0 < μ) (hX : ∀ n ∈ X, IsVertex n)
    (hw : ∀ v, D.w v = wA κ η v.1)
    (hpt : ∀ S, D.Simp S → S.Nonempty →
      IsPointOf κ η μ (S.map (Function.Embedding.subtype _)) (D.pt S).1)
    {Q : Finset X → Prop} (hQ : ∀ U, Q U → D.Simp U) {β : ℝ}
    (hβ : ∀ S, D.Simp S → (∀ c, D.P1 ε R ν c (D.pt S) ≤ 1 - β) ∧
      ∀ q : Face (D.P1 ε R ν), β ≤ D.gfun t q (D.pt S))
    {a : Fin 4 → ℝ} {C : Finset (Finset X)} {U : Finset X} (hU : Q U) (hCU : ∀ S ∈ C, S ⊆ U)
    (v : X) (hv : ∀ S ∈ C, v ∈ S)
    (ha : a ∈ convexHull ℝ
      ((C.image fun S => (D.pt S).1 : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ))) :
      (∀ u : X, 0 ≤ (delta κ η u.1 v.1 a).re ∧
        |(delta κ η u.1 v.1 a).im| ≤ 16 * |η| * (1 + 2 / μ) * (delta κ η u.1 v.1 a).re) ∧
      (∀ u ∉ U, μ ≤ (delta κ η u.1 v.1 a).re) ∧
      (∀ c, D.P1 ε R ν c (a, Dv κ η v.1 a) ≤ 1 - β) ∧
      ∀ q : Face (D.P1 ε R ν), β ≤ D.gfun t q (a, Dv κ η v.1 a) := by
  classical
  obtain ⟨c, hc0, hc1, hca⟩ := Finset.mem_convexHull'.1 ha
  set s := C.image fun S => (D.pt S).1 with hs
  have hex : ∀ y ∈ s, ∃ S ∈ C, (D.pt S).1 = y := fun y hy => Finset.mem_image.1 hy
  choose! Sf hSC hSy using hex
  have hsimp : ∀ y ∈ s, D.Simp (Sf y) := fun y hy => D.mono _ _ (hCU _ (hSC y hy)) (hQ U hU)
  have hvS : ∀ y ∈ s, v ∈ Sf y := fun y hy => hv _ (hSC y hy)
  have hmap : ∀ (S : Finset X) (u : X), u.1 ∈ S.map (Function.Embedding.subtype _) ↔ u ∈ S :=
    fun S u => Finset.mem_map' (Function.Embedding.subtype _)
  have hP : ∀ y ∈ s, IsPointOf κ η μ ((Sf y).map (Function.Embedding.subtype _)) y := by
    intro y hy
    have h := hpt _ (hsimp y hy) ⟨v, hvS y hy⟩
    rwa [hSy y hy] at h
  have hsub := fun u : X => delta_subdivision (κ := κ) (η := η) (μ := μ) hκ hμ s c (fun y => y)
    (fun y => (Sf y).map (Function.Embedding.subtype _)) hc0 hc1 hP
    (v := v.1) (fun y hy => (hmap _ v).2 (hvS y hy)) u.1 (hX _ u.2)
  have hq : (a, Dv κ η v.1 a) = ∑ y ∈ s, c y • D.pt (Sf y) := by
    have h2 : ∀ y ∈ s, D.pt (Sf y) = (y, Dv κ η v.1 y) := by
      intro y hy
      have h := D.w_pt _ (hsimp y hy) v (hvS y hy)
      rw [hw, wA_apply, w_eq, sub_eq_zero, hSy y hy] at h
      exact Prod.ext (hSy y hy) h
    rw [Finset.sum_congr rfl fun y hy => by rw [h2 y hy]]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      exact hca.symm
    · rw [Prod.snd_sum]
      change Dv κ η v.1 a = ∑ y ∈ s, c y • Dv κ η v.1 y
      rw [← hca, Dv_sum s c (fun y => y) hc1]
  refine ⟨fun u => ?_, fun u hu => ?_, fun i => ?_, fun q => ?_⟩
  · have h := hsub u
    rw [hca] at h
    exact ⟨h.1, h.2.2.2⟩
  · have h := (hsub u).2.2.1 fun y hy h => hu (hCU _ (hSC y hy) ((hmap _ u).1 h))
    rwa [hca] at h
  · rw [hq]
    exact ((convex_Iic (1 - β)).affine_preimage (D.P1 ε R ν i)).sum_mem hc0 hc1
      fun y hy => (hβ _ (hsimp y hy)).1 i
  · have e : D.gfun t q = fun x => 1 - t ^ (D.dim q + 1) - meanOn (D.P1 ε R ν) q.1 x := rfl
    have hm : (a, Dv κ η v.1 a)
        ∈ meanOn (D.P1 ε R ν) q.1 ⁻¹' Iic (1 - t ^ (D.dim q + 1) - β) := by
      rw [hq]
      refine ((convex_Iic _).affine_preimage (meanOn (D.P1 ε R ν) q.1)).sum_mem hc0 hc1
        fun y hy => ?_
      have h := (hβ _ (hsimp y hy)).2 q
      rw [e] at h
      change meanOn (D.P1 ε R ν) q.1 (D.pt (Sf y)) ≤ 1 - t ^ (D.dim q + 1) - β
      linarith
    change meanOn (D.P1 ε R ν) q.1 (a, Dv κ η v.1 a) ≤ 1 - t ^ (D.dim q + 1) - β at hm
    rw [e]
    linarith

/-- **The smooth section of `W` over a neighbourhood of `L_#`** (`lem:graph` and the text after
it). -/
theorem exists_place (hκ : 0 ≤ κ) (hμ : 0 < μ) (hX : ∀ n ∈ X, IsVertex n) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, |η| ≤ η₀ → ∀ D : PlaneData ((Fin 4 → ℝ) × ℂ) X,
      (∀ v, D.w v = wA κ η v.1) →
      (∀ S, D.Simp S → S.Nonempty →
        IsPointOf κ η μ (S.map (Function.Embedding.subtype _)) (D.pt S).1) →
      ∀ (Q : Finset X → Prop), (∀ U, Q U → D.Simp U) →
      ∀ n : X → X → ℤ, (∀ U, Q U → ∀ a ∈ U, ∀ b ∈ U, n a b = 0) →
      ∀ ε R ν t : ℝ, IsCompact (poly (D.P1 ε R ν)) → ∀ β : ℝ, 0 < β →
      (∀ S, D.Simp S → (∀ c, D.P1 ε R ν c (D.pt S) ≤ 1 - β) ∧
        ∀ q : Face (D.P1 ε R ν), β ≤ D.gfun t q (D.pt S)) →
      ∀ δ : ℝ, 0 ≤ δ → ∀ T : D.TubeSystem ε R ν t δ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∃ (O : Set (Fin 4 → ℝ)) (z : (Fin 4 → ℝ) → ℂ), IsOpen O ∧ Lsh D Q ⊆ O ∧
        ContDiffOn ℝ ∞ z O ∧
        (∀ a ∈ O, (a, z a) ∈ T.WW r n ∧ (∀ c, D.P1 ε R ν c (a, z a) < 1) ∧
          (∀ q : Face (D.P1 ε R ν), β / 2 < D.gfun t q (a, z a)) ∧
          (∀ u, 4 * |(D.w u (a, z a)).im| < -(D.w u (a, z a)).re) ∧
          ∀ᶠ p in 𝓝 (a, z a), p ∈ T.WW r n → p.2 = z p.1) ∧
        ∀ (C : Finset (Finset X)) (U : Finset X), Q U → (∀ S ∈ C, S ⊆ U) →
          ∀ v : X, (∀ S ∈ C, v ∈ S) → ∀ a ∈ convexHull ℝ
            ((C.image fun S => (D.pt S).1 : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)),
            D.supp r (a, z a) ⊆ U := by
  classical
  obtain ⟨θ₁, κ', hθ, hκ', hκθ, hθ20, H⟩ := exists_unique_graph X.card
  have hμ' : 0 < 1 + 2 / μ := by positivity
  set η₀ : ℝ := κ' / (32 * (1 + 2 / μ)) with hη₀
  have hη₀0 : 0 < η₀ := by positivity
  refine ⟨η₀, hη₀0, fun η hη D hw hpt Q hQ n hn0 ε R ν t hc β hβ0 hβ δ hδ0 T => ?_⟩
  have := Fintype.ofFinite (Face (D.P1 ε R ν))
  have := Fintype.ofFinite (D.Index × (X → Bool × Bool))
  set M₀ : ℝ := (∑ c, ‖(D.P1 ε R ν c).linear.toContinuousLinearMap‖)
    + ∑ q : Face (D.P1 ε R ν), ‖D.dm q‖ with hM₀
  have hP0 : 0 ≤ ∑ c, ‖(D.P1 ε R ν c).linear.toContinuousLinearMap‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hd0 : 0 ≤ ∑ q : Face (D.P1 ε R ν), ‖D.dm q‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨C₁, hC₁0, hC₁⟩ := T.exists_norm_hat_sub_le hc
  have hρ := T.ρ_pos
  filter_upwards [self_mem_nhdsWithin, eventually_mul_lt 8 hρ, eventually_mul_lt 1 hμ,
    eventually_mul_lt (4 * M₀) hβ0, eventually_mul_lt (16 * C₁) hρ]
    with r (hr0 : 0 < r) h8 hrμ hrM hrC
  rw [one_mul] at hrμ
  have hr2 : 2 * r ≤ T.ρ := by linarith
  -- the equations
  set Gf : (Fin 4 → ℝ) × ℂ → ℝ := fun p => ∑ u, chi r (D.w u p) * (-(D.w u p)).arg with hGf
  set F : (Fin 4 → ℝ) × ℂ → ℂ := fun p => (D.tauSum r p : ℂ) + (Gf p : ℂ) * Complex.I with hF
  set Φ : (Fin 4 → ℝ) × ℂ → (Fin 4 → ℝ) × ℂ := fun p => (p.1, F p) with hΦ
  have hF1 : ∀ p, F p = 1 ↔ D.tauSum r p = 1 ∧ Gf p = 0 := by
    intro p
    rw [Complex.ext_iff]
    simp [hF]
  set Cn : Set ((Fin 4 → ℝ) × ℂ) := {p | D.tauSum r p = 1 ∧
    ∀ u, ‖-(D.w u p)‖ * Real.cos θ₁ ≤ (-(D.w u p)).re} with hCn
  have hCne : ∀ p ∈ Cn, ∀ u, -(D.w u p) ≠ 0 := by
    intro p hp u h
    rw [neg_eq_zero] at h
    have h1 := Finset.single_le_sum (f := fun v => D.tau r v p) (fun v _ => D.tau_nonneg r v p)
      (Finset.mem_univ u)
    have h2 : ∑ v, D.tau r v p = 1 := hp.1
    rw [h2, D.tau_of_w_eq_zero r h] at h1
    norm_num at h1
  have hCim : ∀ p ∈ Cn, ∀ u, 4 * |(-(D.w u p)).im| < (-(D.w u p)).re := fun p hp u =>
    four_abs_im_lt_re (hCne p hp u) hθ.le hθ20 (hp.2 u)
  have hFs : ∀ p, (∀ u, 0 < (-(D.w u p)).re) → ContDiffAt ℝ ∞ F p := by
    intro p hp
    have h1 : ContDiffAt ℝ ∞ (D.tauSum r) p := (D.contDiff_tauSum r).contDiffAt
    have h2 : ContDiffAt ℝ ∞ Gf p := by
      refine ContDiffAt.sum fun u _ => ?_
      have hwu : ContDiffAt ℝ ∞ (fun p => D.w u p) p := (D.contDiff_w u).contDiffAt
      have h5 : ContDiffAt ℝ ∞ Complex.arg (-(D.w u p)) := contDiffAt_arg (Or.inl (hp u))
      exact ((contDiff_chi r).contDiffAt.comp p hwu).mul
        (ContDiffAt.comp p (g := Complex.arg) h5 hwu.neg)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p h1).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp p h2).mul contDiffAt_const)
  have hΦd : ∀ p, ContDiffAt ℝ ∞ F p → HasFDerivAt Φ
      ((ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℂ).prod (fderiv ℝ F p)) p := fun p h =>
    hasFDerivAt_fst.prodMk (h.differentiableAt (by simp)).hasFDerivAt
  -- the points of the graph
  have hDw : ∀ (u : X) p, D.w u p = w κ η u.1 p := fun u p => by
    rw [hw, wA_apply]
  have hZw : ∀ (u v : X) (a : Fin 4 → ℝ) (q : ℝ × ℝ), -(D.w u (overPt κ η v.1 a q))
      = wpt (fun u : X => delta κ η u.1 v.1 a) u q.1 q.2 := by
    intro u v a q
    rw [hDw, w_overPt, neg_neg]
    rfl
  have hZs : ∀ (v : X) (a : Fin 4 → ℝ) (q : ℝ × ℝ),
      D.tauSum r (overPt κ η v.1 a q) = gsum r (fun u : X => delta κ η u.1 v.1 a) q := by
    intro v a q
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [PlaneData.tau, hDw, w_overPt, Complex.normSq_neg]
    rfl
  have hZg : ∀ (v : X) (a : Fin 4 → ℝ) (q : ℝ × ℝ),
      Gf (overPt κ η v.1 a q) = gang r (fun u : X => delta κ η u.1 v.1 a) q := by
    intro v a q
    refine Finset.sum_congr rfl fun u _ => ?_
    have e : chi r (D.w u (overPt κ η v.1 a q)) = chi r (-(D.w u (overPt κ η v.1 a q))) := by
      rw [chi, chi, Complex.normSq_neg]
    rw [e, hZw]
  have harg : ∀ (v : X) (a : Fin 4 → ℝ), (∀ u : X, 0 ≤ (delta κ η u.1 v.1 a).re ∧
      |(delta κ η u.1 v.1 a).im| ≤ 16 * |η| * (1 + 2 / μ) * (delta κ η u.1 v.1 a).re) →
      ∀ u : X, |(delta κ η u.1 v.1 a).arg| ≤ κ' := by
    intro v a h u
    have hC : 0 ≤ 16 * |η| * (1 + 2 / μ) := by positivity
    refine (abs_arg_le_of_abs_im_le hC (h u).1 (h u).2).trans ?_
    have h5 := mul_le_mul_of_nonneg_right hη (show 0 ≤ 32 * (1 + 2 / μ) by positivity)
    have h6 : η₀ * (32 * (1 + 2 / μ)) = κ' := by
      rw [hη₀]
      exact div_mul_cancel₀ _ (by positivity)
    linarith
  have hcard : Fintype.card X ≤ X.card := (Fintype.card_coe X).le
  have hsol : ∀ (v : X) (a : Fin 4 → ℝ), (∀ u : X, |(delta κ η u.1 v.1 a).arg| ≤ κ') → _ :=
    fun v a h => H X hcard (fun u => delta κ η u.1 v.1 a) v (sub_self _) (fun u => Or.inr (h u))
      r hr0
  -- every point of the cone is `overPt` in polar coordinates
  have hpolar : ∀ p ∈ Cn, ∀ v : X,
      p = overPt κ η v.1 p.1 ((-(D.w v p)).arg, ‖-(D.w v p)‖) ∧ |(-(D.w v p)).arg| ≤ θ₁ := by
    intro p hp v
    refine ⟨Prod.ext rfl ?_, abs_arg_le_of_norm_mul_cos_le (hCne p hp v) hθ.le (hp.2 v)⟩
    have h := Complex.norm_mul_exp_arg_mul_I (-(D.w v p))
    have h2 : D.w v p = p.2 - Dv κ η v.1 p.1 := by rw [hDw, w_eq]
    change p.2 = omega κ η v.1 p.1 - ⟨∑ l, p.1 l ^ 2, G η p.1⟩
      - ((‖-(D.w v p)‖ : ℝ) : ℂ) * Complex.exp (((-(D.w v p)).arg : ℂ) * Complex.I)
    rw [h, h2, ← omega_zero κ η]
    simp only [Dv]
    ring
  set K := Lsh D Q with hK
  have hmem : ∀ a ∈ K, ∃ (C : Finset (Finset X)) (U : Finset X), Q U ∧ (∀ S ∈ C, S ⊆ U) ∧
      ∃ v : X, (∀ S ∈ C, v ∈ S) ∧ a ∈ convexHull ℝ
        ((C.image fun S => (D.pt S).1 : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)) := by
    intro a ha
    simp only [hK, Lsh, mem_iUnion] at ha
    obtain ⟨C, ⟨⟨U, hU, hCU⟩, v, hv⟩, ha⟩ := ha
    exact ⟨C, U, hU, hCU, v, hv, ha⟩
  have hdata : ∀ (C : Finset (Finset X)) (U : Finset X), Q U → (∀ S ∈ C, S ⊆ U) →
      ∀ v : X, (∀ S ∈ C, v ∈ S) → ∀ a ∈ convexHull ℝ
        ((C.image fun S => (D.pt S).1 : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)),
      (∀ u : X, 0 ≤ (delta κ η u.1 v.1 a).re ∧
        |(delta κ η u.1 v.1 a).im| ≤ 16 * |η| * (1 + 2 / μ) * (delta κ η u.1 v.1 a).re) ∧
      (∀ u ∉ U, μ ≤ (delta κ η u.1 v.1 a).re) ∧
      (∀ c, D.P1 ε R ν c (a, Dv κ η v.1 a) ≤ 1 - β) ∧
      ∀ q : Face (D.P1 ε R ν), β ≤ D.gfun t q (a, Dv κ η v.1 a) :=
    fun C U hU hCU v hv a ha =>
      data_of_mem_Lsh D (κ := κ) (η := η) (μ := μ) (ε := ε) (R := R) (ν := ν) (t := t) (β := β)
        hκ hμ hX hw hpt hQ hβ hU hCU v hv ha
  set Γ : Set ((Fin 4 → ℝ) × ℂ) := {p | p.1 ∈ K ∧ p ∈ Cn ∧ Gf p = 0} with hΓ
  have hrep : ∀ γ ∈ Γ, ∀ v : X, ∃ q : ℝ × ℝ, γ = overPt κ η v.1 γ.1 q ∧ |q.1| ≤ θ₁ ∧ 0 ≤ q.2 ∧
      gsum r (fun u : X => delta κ η u.1 v.1 γ.1) q = 1 ∧
      gang r (fun u : X => delta κ η u.1 v.1 γ.1) q = 0 := by
    intro γ hγ v
    obtain ⟨e, ha⟩ := hpolar γ hγ.2.1 v
    refine ⟨_, e, ha, norm_nonneg _, ?_, ?_⟩
    · rw [← hZs, ← e]
      exact hγ.2.1.1
    · rw [← hZg, ← e]
      exact hγ.2.2
  have hΓinj : InjOn Φ Γ := by
    intro p hp p' hp' h
    have h1 : p.1 = p'.1 := (congrArg Prod.fst h :)
    obtain ⟨C, U, hU, hCU, v, hv, ha⟩ := hmem p.1 hp.1
    obtain ⟨hd, -⟩ := hdata C U hU hCU v hv p.1 ha
    obtain ⟨hex, -⟩ := hsol v p.1 (harg v p.1 hd)
    obtain ⟨q, e, q1, q2, q3, q4⟩ := hrep p hp v
    obtain ⟨q', e', q1', q2', q3', q4'⟩ := hrep p' hp' v
    rw [← h1] at e' q3' q4'
    have hq : q = q' := hex.unique ⟨q1, q2, q3, q4⟩ ⟨q1', q2', q3', q4'⟩
    rw [e, e', hq]
  have hθπ : θ₁ ≤ π := by
    have := Real.pi_gt_three
    linarith
  have hcosθ : 0 ≤ Real.cos θ₁ := by
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;>
      linarith [Real.pi_gt_three]
  have hΓex : ∀ a ∈ K, ∃ γ ∈ Γ, γ.1 = a := by
    intro a haK
    obtain ⟨C, U, hU, hCU, v, hv, ha⟩ := hmem a haK
    obtain ⟨hd, -⟩ := hdata C U hU hCU v hv a ha
    have hd' := harg v a hd
    obtain ⟨hex, -⟩ := hsol v a hd'
    obtain ⟨q, q1, q2, q3, q4⟩ := hex.exists
    refine ⟨overPt κ η v.1 a q, ⟨haK, ⟨?_, fun u => ?_⟩, ?_⟩, rfl⟩
    · rw [hZs]
      exact q3
    · rw [hZw]
      have h1 : ‖delta κ η u.1 v.1 a‖ * Real.cos θ₁ ≤ (delta κ η u.1 v.1 a).re :=
        norm_mul_cos_le_re hθπ ((hd' u).trans hκθ)
      set e : ℂ := (q.2 : ℂ) * Complex.exp ((q.1 : ℂ) * Complex.I) with he
      have h2 : ‖e‖ * Real.cos θ₁ ≤ e.re := by
        have n1 : ‖e‖ = q.2 := by
          rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg q2]
        have n2 : e.re = q.2 * Real.cos q.1 := by
          rw [he, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        rw [n1, n2]
        refine mul_le_mul_of_nonneg_left ?_ q2
        rw [← Real.cos_abs q.1]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθπ q1
      change ‖delta κ η u.1 v.1 a + e‖ * Real.cos θ₁ ≤ (delta κ η u.1 v.1 a + e).re
      have h3 := mul_le_mul_of_nonneg_right (norm_add_le (delta κ η u.1 v.1 a) e) hcosθ
      rw [add_mul] at h3
      rw [Complex.add_re]
      linarith
    · rw [hZg]
      exact q4
  -- what holds at the points of the graph
  have hfacts : ∀ (C : Finset (Finset X)) (U : Finset X), Q U → (∀ S ∈ C, S ⊆ U) →
      ∀ v : X, (∀ S ∈ C, v ∈ S) → ∀ a ∈ convexHull ℝ
        ((C.image fun S => (D.pt S).1 : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)),
      ∀ γ ∈ Γ, γ.1 = a → (∀ c, D.P1 ε R ν c γ < 1) ∧
        (∀ q : Face (D.P1 ε R ν), β / 2 < D.gfun t q γ) ∧
        (∀ u ∉ U, r < ‖D.w u γ‖) ∧ (∀ V : ℂ, fderiv ℝ F γ (0, V) = 0 → V = 0) := by
    intro C U hU hCU v hv a ha γ hγ hγa
    obtain ⟨hd, hfar, hP, hg⟩ := hdata C U hU hCU v hv a ha
    obtain ⟨q, e, q1, q2, q3, q4⟩ := hrep γ hγ v
    rw [hγa] at e q3 q4
    obtain ⟨-, hprop⟩ := hsol v a (harg v a hd)
    obtain ⟨hθlt, hm0, hmr, hdiff, -, hinj⟩ := hprop q q1 q2 q3 q4
    set vv : (Fin 4 → ℝ) × ℂ := (0, -((q.2 : ℂ) * Complex.exp ((q.1 : ℂ) * Complex.I))) with hvv
    have e2 : γ = (a, Dv κ η v.1 a) + vv := by
      rw [e]
      refine Prod.ext (by simp [overPt, hvv]) ?_
      change omega κ η v.1 a - ⟨∑ l, a l ^ 2, G η a⟩
        - (q.2 : ℂ) * Complex.exp ((q.1 : ℂ) * Complex.I)
        = Dv κ η v.1 a + -((q.2 : ℂ) * Complex.exp ((q.1 : ℂ) * Complex.I))
      rw [← omega_zero κ η]
      simp only [Dv]
      ring
    have hn : ‖vv‖ = q.2 := by
      rw [hvv, Prod.norm_def]
      simp only [norm_zero, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg q2]
      exact max_eq_right q2
    have hM : M₀ * ‖vv‖ < β / 2 := by
      rw [hn]
      have h1 : M₀ * q.2 ≤ M₀ * r := mul_le_mul_of_nonneg_left hmr.le (add_nonneg hP0 hd0)
      have h2 : 4 * M₀ * r = 4 * (M₀ * r) := by ring
      linarith
    refine ⟨fun c => ?_, fun f => ?_, fun u hu => ?_, fun V hV => ?_⟩
    · have h := (D.P1 ε R ν c).map_vadd (a, Dv κ η v.1 a) vv
      rw [vadd_eq_add, vadd_eq_add, add_comm vv, ← e2] at h
      have hle : ‖(D.P1 ε R ν c).linear.toContinuousLinearMap‖ ≤ M₀ :=
        (Finset.single_le_sum (f := fun c => ‖(D.P1 ε R ν c).linear.toContinuousLinearMap‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ c)).trans (le_add_of_nonneg_right hd0)
      have h1 : ‖(D.P1 ε R ν c).linear vv‖ ≤ M₀ * ‖vv‖ :=
        ((D.P1 ε R ν c).linear.toContinuousLinearMap.le_opNorm vv).trans
          (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
      rw [Real.norm_eq_abs] at h1
      have h2 := le_abs_self ((D.P1 ε R ν c).linear vv)
      have h3 := hP c
      rw [h]
      linarith
    · have h := D.gfun_add (t := t) f (a, Dv κ η v.1 a) vv
      rw [← e2] at h
      have hle : ‖D.dm f‖ ≤ M₀ :=
        (Finset.single_le_sum (f := fun f => ‖D.dm f‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ f)).trans (le_add_of_nonneg_left hP0)
      have h1 : ‖D.dm f vv‖ ≤ M₀ * ‖vv‖ :=
        ((D.dm f).le_opNorm vv).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
      rw [Real.norm_eq_abs] at h1
      have h2 := le_abs_self (D.dm f vv)
      have h3 := hg f
      rw [h]
      linarith
    · have h1 : -(D.w u γ) = delta κ η u.1 v.1 a
          + (q.2 : ℂ) * Complex.exp ((q.1 : ℂ) * Complex.I) := by
        rw [e, hZw]
        rfl
      have h2 : μ ≤ (-(D.w u γ)).re := by
        rw [h1, Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        have hc : 0 ≤ Real.cos q.1 := by
          have := abs_le.1 q1
          refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;>
            linarith [Real.pi_gt_three, this.1, this.2]
        have := mul_nonneg q2 hc
        have := hfar u hu
        linarith
      have h3 := Complex.re_le_norm (-(D.w u γ))
      rw [norm_neg] at h3
      linarith
    · set c0 : ℂ := omega κ η v.1 a - ⟨∑ l, a l ^ 2, G η a⟩ with hc0
      have d1 : HasFDerivAt (fun q : ℝ × ℝ => (q.2 : ℂ))
          (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
        (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt
      have d2 : HasFDerivAt (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.I)
          (Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt.mul_const Complex.I
      have d3 := d2.cexp
      have d4 := (hasFDerivAt_const a q).prodMk ((d1.mul d3).const_sub c0)
      have hZ : HasFDerivAt (fun q => overPt κ η v.1 a q) _ q := d4
      have hz : ∀ u, 0 < (-(D.w u γ)).re := by
        intro u
        have := hCim γ hγ.2.1 u
        have := abs_nonneg (-(D.w u γ)).im
        linarith
      have hFd : HasFDerivAt F (fderiv ℝ F γ) (overPt κ η v.1 a q) := by
        rw [← e]
        exact ((hFs γ hz).differentiableAt (by simp)).hasFDerivAt
      have hc := hFd.comp q hZ
      have hs : HasFDerivAt (gsum r (fun u : X => delta κ η u.1 v.1 a))
          (fderiv ℝ (gsum r (fun u : X => delta κ η u.1 v.1 a)) q) q :=
        (((contDiff_gsum r _).differentiable (by simp)) q).hasFDerivAt
      have hR := (Complex.ofRealCLM.hasFDerivAt.comp q hs).add
        ((Complex.ofRealCLM.hasFDerivAt.comp q hdiff.hasFDerivAt).mul_const Complex.I)
      have heq : (F ∘ fun q => overPt κ η v.1 a q)
          = (Complex.ofRealCLM ∘ gsum r (fun u : X => delta κ η u.1 v.1 a))
            + fun q => (Complex.ofRealCLM ∘ gang r (fun u : X => delta κ η u.1 v.1 a)) q
              * Complex.I := by
        funext q'
        change (D.tauSum r (overPt κ η v.1 a q') : ℂ)
          + (Gf (overPt κ η v.1 a q') : ℂ) * Complex.I = _
        rw [hZs, hZg]
        rfl
      rw [heq] at hc
      have huq := hc.unique hR
      set E1 : ℂ := Complex.exp ((q.1 : ℂ) * Complex.I) with hE1
      set w0 : ℂ := -V * Complex.exp (-((q.1 : ℂ) * Complex.I)) with hw0
      set hk : ℝ × ℝ := (w0.im / q.2, w0.re) with hhk
      have hm : (q.2 : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      have hEw : E1 * w0 = -V := by
        have : E1 * Complex.exp (-((q.1 : ℂ) * Complex.I)) = 1 := by
          rw [hE1, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        rw [hw0, mul_left_comm, this, mul_one]
      have hval : (q.2 : ℂ) * (E1 * (Complex.I * ((w0.im / q.2 : ℝ) : ℂ))) + E1 * (w0.re : ℂ)
          = -V := by
        rw [← hEw]
        conv_rhs => rw [← Complex.re_add_im w0]
        push_cast
        field_simp
        ring
      have happ := DFunLike.congr_fun huq hk
      have hl : ((fderiv ℝ F γ).comp
          ((0 : ℝ × ℝ →L[ℝ] (Fin 4 → ℝ)).prod
            (-((q.2 : ℂ) • (E1 • (Complex.I • Complex.ofRealCLM.comp
                (ContinuousLinearMap.fst ℝ ℝ ℝ)))
              + E1 • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))))) hk
          = fderiv ℝ F γ (0, V) := by
        rw [ContinuousLinearMap.comp_apply]
        congr 1
        refine Prod.ext rfl ?_
        change -((q.2 : ℂ) * (E1 * (Complex.I * ((w0.im / q.2 : ℝ) : ℂ))) + E1 * (w0.re : ℂ)) = V
        rw [hval, neg_neg]
      have h0 := (hl.symm.trans happ).symm.trans hV
      change ((fderiv ℝ (gsum r (fun u : X => delta κ η u.1 v.1 a)) q hk : ℝ) : ℂ)
        + Complex.I * ((fderiv ℝ (gang r (fun u : X => delta κ η u.1 v.1 a)) q hk : ℝ) : ℂ)
          = 0 at h0
      have hre := congrArg Complex.re h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
        zero_mul, one_mul, mul_zero, sub_self, add_zero, zero_add] at hre him
      have hk0 := hinj hk hre him
      have h1 : w0.im / q.2 = 0 := congrArg Prod.fst hk0
      have h2 : w0.re = 0 := congrArg Prod.snd hk0
      rw [h1, h2] at hval
      simp only [Complex.ofReal_zero, mul_zero, add_zero] at hval
      exact neg_eq_zero.1 hval.symm
  -- the graph is compact
  have hCnc : IsClosed Cn := by
    have e : Cn = {p | D.tauSum r p = 1} ∩ ⋂ u : X,
        {p | ‖-(D.w u p)‖ * Real.cos θ₁ ≤ (-(D.w u p)).re} := by
      ext p
      simp [hCn]
    rw [e]
    refine (isClosed_eq (D.contDiff_tauSum r).continuous continuous_const).inter
      (isClosed_iInter fun u => ?_)
    have hc : Continuous fun p => -(D.w u p) := (D.contDiff_w u).continuous.neg
    exact isClosed_le (hc.norm.mul continuous_const) (Complex.continuous_re.comp hc)
  have hFC : ∀ p ∈ Cn, ContDiffAt ℝ ∞ F p := fun p hp => hFs p fun u => by
    have := hCim p hp u
    have := abs_nonneg (-(D.w u p)).im
    linarith
  have hΓc : IsCompact Γ := by
    have e : Γ = (Prod.fst ⁻¹' K) ∩ (Cn ∩ F ⁻¹' {1}) := by
      ext p
      change p.1 ∈ K ∧ p ∈ Cn ∧ Gf p = 0 ↔ p.1 ∈ K ∧ p ∈ Cn ∧ F p = 1
      rw [hF1]
      exact ⟨fun h => ⟨h.1, h.2.1, h.2.1.1, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.2⟩⟩
    have hKc : IsCompact K := isCompact_Lsh D Q
    have hclosed : IsClosed Γ := by
      rw [e]
      refine (hKc.isClosed.preimage continuous_fst).inter ?_
      exact ContinuousOn.preimage_isClosed_of_isClosed
        (fun p hp => (hFC p hp).continuousAt.continuousWithinAt) hCnc isClosed_singleton
    have hbig : IsCompact (⋃ v : X, (fun x : (Fin 4 → ℝ) × ℂ => (x.1, x.2 + Dv κ η v.1 x.1))
        '' (K ×ˢ closedBall (0 : ℂ) r)) := by
      refine isCompact_iUnion fun v => (hKc.prod (isCompact_closedBall _ _)).image ?_
      exact continuous_fst.prodMk (continuous_snd.add ((continuous_Dv _).comp continuous_fst))
    refine hbig.of_isClosed_subset hclosed fun p hp => ?_
    obtain ⟨v, hv⟩ : ∃ v : X, D.tau r v p ≠ 0 := by
      by_contra h
      have h0 : D.tauSum r p = 0 :=
        Finset.sum_eq_zero fun v _ => not_not.1 fun hv => h ⟨v, hv⟩
      rw [hp.2.1.1] at h0
      exact one_ne_zero h0
    have hlt : ‖D.w v p‖ < r := not_le.1 fun h => hv (D.tau_eq_zero hr0 h)
    refine mem_iUnion.2 ⟨v, (p.1, D.w v p), ⟨hp.1, mem_closedBall_zero_iff.2 hlt.le⟩, ?_⟩
    refine Prod.ext rfl ?_
    change D.w v p + Dv κ η v.1 p.1 = p.2
    rw [hDw, w_eq, sub_add_cancel]
  -- the derivative of `p ↦ (p.1, F p)`
  have hstr : ∀ p, ContDiffAt ℝ ∞ F p → (∀ V : ℂ, fderiv ℝ F p (0, V) = 0 → V = 0) →
      ∃ e : ((Fin 4 → ℝ) × ℂ) ≃L[ℝ] ((Fin 4 → ℝ) × ℂ),
        HasStrictFDerivAt Φ (e : (Fin 4 → ℝ) × ℂ →L[ℝ] (Fin 4 → ℝ) × ℂ) p := by
    intro p hFp hinj
    set L : (Fin 4 → ℝ) × ℂ →L[ℝ] (Fin 4 → ℝ) × ℂ :=
      (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℂ).prod (fderiv ℝ F p) with hL
    have hLinj : Function.Injective (L : (Fin 4 → ℝ) × ℂ →ₗ[ℝ] (Fin 4 → ℝ) × ℂ) := by
      refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun V hV => ?_)
      rw [LinearMap.mem_ker] at hV
      have h1 : V.1 = 0 := congrArg Prod.fst hV
      have h2 : fderiv ℝ F p V = 0 := congrArg Prod.snd hV
      have h3 : V = (0, V.2) := Prod.ext h1 rfl
      rw [h3] at h2
      rw [h3, hinj _ h2]
      rfl
    set e := (LinearEquiv.ofInjectiveEndo
      (L : (Fin 4 → ℝ) × ℂ →ₗ[ℝ] (Fin 4 → ℝ) × ℂ) hLinj).toContinuousLinearEquiv with he
    have heL : (e : (Fin 4 → ℝ) × ℂ →L[ℝ] (Fin 4 → ℝ) × ℂ) = L :=
      ContinuousLinearMap.ext fun x => rfl
    have hΦs : ContDiffAt ℝ ∞ Φ p := contDiffAt_fst.prodMk hFp
    have hFe : HasFDerivAt Φ (e : (Fin 4 → ℝ) × ℂ →L[ℝ] (Fin 4 → ℝ) × ℂ) p :=
      heL.symm ▸ hΦd p hFp
    exact ⟨e, hΦs.hasStrictFDerivAt' hFe (by simp)⟩
  -- a neighbourhood of the graph
  set Good : Set ((Fin 4 → ℝ) × ℂ) := {p | (∀ c, D.P1 ε R ν c p < 1) ∧
    (∀ q : Face (D.P1 ε R ν), β / 2 < D.gfun t q p) ∧
    (∀ u, 4 * |(-(D.w u p)).im| < (-(D.w u p)).re) ∧
    (∃ U, Q U ∧ D.supp r p ⊆ U) ∧ (fderiv ℝ Φ p).det ≠ 0} with hGood
  have hgoodF : ∀ p ∈ Good, ContDiffAt ℝ ∞ F p := fun p hp => hFs p fun u => by
    have := hp.2.2.1 u
    have := abs_nonneg (-(D.w u p)).im
    linarith
  have hΓgood : ∀ γ ∈ Γ, Good ∈ 𝓝 γ := by
    intro γ hγ
    obtain ⟨C, U, hU, hCU, v, hv, ha⟩ := hmem γ.1 hγ.1
    obtain ⟨h1, h2, h3, h4⟩ := hfacts C U hU hCU v hv γ.1 ha γ hγ rfl
    have hwc : ∀ u, Continuous fun p => D.w u p := fun u => (D.contDiff_w u).continuous
    have e1 : ∀ᶠ p in 𝓝 γ, ∀ c, D.P1 ε R ν c p < 1 := eventually_all.2 fun c =>
      ((D.P1 ε R ν c).continuous_of_finiteDimensional.tendsto γ).eventually_lt_const (h1 c)
    have e2 : ∀ᶠ p in 𝓝 γ, ∀ q : Face (D.P1 ε R ν), β / 2 < D.gfun t q p :=
      eventually_all.2 fun q => ((D.continuous_gfun q).tendsto γ).eventually_const_lt (h2 q)
    have e3 : ∀ᶠ p in 𝓝 γ, ∀ u, 4 * |(-(D.w u p)).im| < (-(D.w u p)).re := by
      refine eventually_all.2 fun u => ?_
      have hc : Continuous fun p => -(D.w u p) := (hwc u).neg
      have hd : Continuous fun p => (-(D.w u p)).re - 4 * |(-(D.w u p)).im| :=
        (Complex.continuous_re.comp hc).sub
          (continuous_const.mul (Complex.continuous_im.comp hc).abs)
      refine ((hd.tendsto γ).eventually_const_lt (sub_pos.2 (hCim γ hγ.2.1 u))).mono
        fun p hp => sub_pos.1 hp
    have e4 : ∀ᶠ p in 𝓝 γ, ∀ u, u ∉ U → r < ‖D.w u p‖ := by
      refine eventually_all.2 fun u => ?_
      by_cases hu : u ∈ U
      · exact Eventually.of_forall fun _ h => absurd hu h
      exact (((hwc u).norm.tendsto γ).eventually_const_lt (h3 u hu)).mono fun _ h _ => h
    have e5 : ∀ᶠ p in 𝓝 γ, (fderiv ℝ Φ p).det ≠ 0 := by
      have hFγ := hFC γ hγ.2.1
      have hΦs : ContDiffAt ℝ ∞ Φ γ := contDiffAt_fst.prodMk hFγ
      have hc : ContinuousAt (fun p => (fderiv ℝ Φ p).det) γ :=
        ContinuousLinearMap.continuous_det.continuousAt.comp (hΦs.continuousAt_fderiv (by simp))
      obtain ⟨e, he⟩ := hstr γ hFγ h4
      refine hc.eventually_ne ?_
      rw [he.hasFDerivAt.fderiv]
      exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
    filter_upwards [e1, e2, e3, e4, e5] with p f1 f2 f3 f4 f5
    refine ⟨f1, f2, f3, ⟨U, hU, fun u hu => ?_⟩, f5⟩
    by_contra h
    exact absurd (D.mem_supp.1 hu) (not_lt.2 (f4 u h).le)
  have hloc : ∀ x ∈ Γ, ∃ u ∈ 𝓝 x, InjOn Φ u := by
    intro x hx
    obtain ⟨C, U, hU, hCU, v, hv, ha⟩ := hmem x.1 hx.1
    obtain ⟨-, -, -, h4⟩ := hfacts C U hU hCU v hv x.1 ha x hx rfl
    obtain ⟨e, he⟩ := hstr x (hFC x hx.2.1) h4
    refine ⟨_, he.eventually_left_inverse, fun p hp p' hp' h => ?_⟩
    exact hp.symm.trans ((congrArg (he.localInverse Φ e x) h).trans hp')
  obtain ⟨W, hW, hWinj⟩ := hΓinj.exists_mem_nhdsSet hΓc
    (fun x hx => (continuousAt_fst.prodMk (hFC x hx.2.1).continuousAt)) hloc
  set N : Set ((Fin 4 → ℝ) × ℂ) := interior W ∩ interior Good with hN
  have hNo : IsOpen N := isOpen_interior.inter isOpen_interior
  have hΓN : Γ ⊆ N := fun γ hγ =>
    ⟨subset_interior_iff_mem_nhdsSet.2 hW hγ, mem_interior_iff_mem_nhds.2 (hΓgood γ hγ)⟩
  have hNinj : InjOn Φ N := hWinj.mono fun p hp => interior_subset hp.1
  have hNgood : ∀ p ∈ N, p ∈ Good := fun p hp => interior_subset hp.2
  have hNd : ∀ p ∈ N, ∀ V : ℂ, fderiv ℝ F p (0, V) = 0 → V = 0 := by
    intro p hp V hV
    have hg := hNgood p hp
    have h5 := (hΦd p (hgoodF p hg)).fderiv
    have hdet := hg.2.2.2.2
    have hinj := (LinearMap.equivOfDetNeZero
      (fderiv ℝ Φ p : (Fin 4 → ℝ) × ℂ →ₗ[ℝ] (Fin 4 → ℝ) × ℂ) hdet).injective
    have h6 : fderiv ℝ Φ p (0, V) = fderiv ℝ Φ p 0 := by
      rw [map_zero, h5]
      exact Prod.ext rfl hV
    exact congrArg Prod.snd (hinj h6)
  have hheight : ∀ p ∈ Good, p ∈ D.PP ε R ν t δ →
      T.height r n p = ((Gf p / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
    intro p hg hP
    obtain ⟨-, -, g3, ⟨U, hU, hsupp⟩, -⟩ := hg
    have hlam : T.lam r n p = 0 := by
      unfold PlaneData.TubeSystem.lam
      split_ifs with h
      swap
      · rfl
      have h0 : ∑ u, D.tau r u p * (n h.choose u : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hu : u ∈ D.supp r p
        · rw [hn0 U hU _ (hsupp h.choose_spec) u (hsupp hu), Int.cast_zero, mul_zero]
        · rw [D.tau_eq_zero hr0 (not_lt.1 fun h => hu (D.mem_supp.2 h)), zero_mul]
      rw [h0]
      rfl
    have hdir : ∀ u, dir r (T.hat r u p)
        = ((chi r (D.w u p) * (-(D.w u p)).arg / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
      intro u
      have hre : 0 < (-(D.w u p)).re := by
        have := g3 u
        have := abs_nonneg (-(D.w u p)).im
        linarith
      have hsmall : ∀ y : ℂ, 0 ≤ y.re → |y.im| ≤ (1 / 2) * y.re → jay y.arg = 0 := by
        intro y h1 h2
        refine jay_eq_zero ?_
        have := abs_arg_le_of_abs_im_le (by norm_num : (0 : ℝ) ≤ 1 / 2) h1 h2
        linarith [Real.pi_gt_three]
      unfold dir dirVal
      by_cases hu : ‖D.w u p‖ ≤ T.ρ
      · rw [T.hat_of_small hr0 hr2 hP hu, hsmall _ hre.le (by linarith [g3 u]), mul_zero,
          add_zero, mul_div_assoc]
      have hu' : T.ρ < ‖D.w u p‖ := not_le.1 hu
      have c1 : chi r (D.w u p) = 0 := chi_eq_zero hr0 (hr2.trans hu'.le)
      have c2 : chi r (T.hat r u p) = 0 :=
        chi_eq_zero hr0 (hr2.trans (T.lt_norm_hat hr0 hr2 hP hu').le)
      have he := hC₁ r hr0 hr2 u p hP
      set y : ℂ := -(D.w u p) with hy
      set y' : ℂ := -(T.hat r u p) with hy'
      have hee : ‖y' - y‖ ≤ T.ρ / 16 := by
        have e : y' - y = -(T.hat r u p - D.w u p) := by
          rw [hy, hy']
          ring
        rw [e, norm_neg]
        linarith
      have hny : T.ρ < ‖y‖ := by rwa [hy, norm_neg]
      have h1 := Complex.norm_le_abs_re_add_abs_im y
      rw [abs_of_pos hre] at h1
      have h2 := g3 u
      have h3 := (Complex.abs_re_le_norm (y' - y)).trans hee
      have h4 := (Complex.abs_im_le_norm (y' - y)).trans hee
      rw [Complex.sub_re] at h3
      rw [Complex.sub_im] at h4
      have h5 := (abs_le.1 h3).1
      have h6 : |y'.im| ≤ |y.im| + T.ρ / 16 := by
        have := abs_sub_abs_le_abs_sub y'.im y.im
        linarith
      have j : jay y'.arg = 0 := hsmall y' (by linarith) (by linarith)
      rw [c1, c2, j]
      simp
    unfold PlaneData.TubeSystem.height
    rw [hlam, zero_add, Finset.sum_congr rfl fun u _ => hdir u]
    have hs := map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
      (fun u => chi r (D.w u p) * (-(D.w u p)).arg / (2 * π)) Finset.univ
    refine hs.symm.trans ?_
    rw [← Finset.sum_div]
    rfl
  -- the domain and the function
  set O : Set (Fin 4 → ℝ) := (fun a => (a, (1 : ℂ))) ⁻¹' (Φ '' N) with hO
  have hOo : IsOpen O := by
    refine (isOpen_iff_mem_nhds.2 ?_ : IsOpen (Φ '' N)).preimage
      (continuous_id.prodMk continuous_const)
    rintro y ⟨p, hp, rfl⟩
    obtain ⟨e, he⟩ := hstr p (hgoodF p (hNgood p hp)) (hNd p hp)
    rw [← he.map_nhds_eq_of_equiv]
    exact image_mem_map (hNo.mem_nhds hp)
  have hOex : ∀ a ∈ O, ∃ z : ℂ, (a, z) ∈ N ∧ F (a, z) = 1 := by
    rintro a ⟨p, hp, h⟩
    have h1 : p.1 = a := congrArg Prod.fst h
    have h2 : F p = 1 := congrArg Prod.snd h
    have h3 : (a, p.2) = p := Prod.ext h1.symm rfl
    exact ⟨p.2, h3.symm ▸ hp, h3.symm ▸ h2⟩
  have hNO : ∀ a z, (a, z) ∈ N → F (a, z) = 1 → a ∈ O := fun a z h1 h2 =>
    ⟨(a, z), h1, Prod.ext rfl h2⟩
  choose! z hzN hzF using hOex
  have hzu : ∀ a ∈ O, ∀ q, (a, q) ∈ N → F (a, q) = 1 → q = z a := by
    intro a ha q hq hqF
    have h : Φ (a, q) = Φ (a, z a) := Prod.ext rfl (hqF.trans (hzF a ha).symm)
    exact congrArg Prod.snd (hNinj hq (hzN a ha) h)
  have hΓz : ∀ a ∈ K, a ∈ O ∧ (a, z a) ∈ Γ := by
    intro a ha
    obtain ⟨γ, hγ, rfl⟩ := hΓex a ha
    have hF : F γ = 1 := (hF1 γ).2 ⟨hγ.2.1.1, hγ.2.2⟩
    have hO1 : γ.1 ∈ O := hNO γ.1 γ.2 (hΓN hγ) hF
    have h := hzu γ.1 hO1 γ.2 (hΓN hγ) hF
    exact ⟨hO1, h ▸ hγ⟩
  have hzs : ContDiffOn ℝ ∞ z O := by
    intro a0 ha0
    refine ContDiffAt.contDiffWithinAt ?_
    have h0 := hzN a0 ha0
    obtain ⟨A, B, hA, hB, haA, hzB, hAB⟩ := isOpen_prod_iff.1 hNo a0 (z a0) h0
    refine contDiffAt_of_unique_solution F a0 (z a0) (hgoodF _ (hNgood _ h0)) (hNd _ h0) z B hB
      hzB ?_
    filter_upwards [hA.mem_nhds haA, hOo.mem_nhds ha0] with a h1 h2 q hq hqF
    exact hzu a h2 q (hAB ⟨h1, hq⟩) (hqF.trans (hzF a0 ha0))
  refine ⟨O, z, hOo, fun a ha => (hΓz a ha).1, hzs, fun a ha => ?_, ?_⟩
  · have hg := hNgood _ (hzN a ha)
    obtain ⟨g1, g2, g3, ⟨U, hU, hsupp⟩, -⟩ := hg
    obtain ⟨f1, f2⟩ := (hF1 _).1 (hzF a ha)
    set p : (Fin 4 → ℝ) × ℂ := (a, z a) with hp
    have hP : p ∈ D.PP ε R ν t δ :=
      ⟨fun c => (g1 c).le, fun q => le_trans (by linarith) (g2 q).le⟩
    have hΘ : p ∈ D.Theta ε R ν t δ r := ⟨hP, f1⟩
    have him : ∀ u, 4 * |(D.w u p).im| < -(D.w u p).re := fun u => by
      have := g3 u
      rwa [Complex.neg_im, Complex.neg_re, abs_neg] at this
    refine ⟨⟨hΘ, ?_⟩, g1, g2, him, ?_⟩
    · rw [hheight p (hNgood _ (hzN a ha)) hP, f2, zero_div, AddCircle.coe_zero]
    have hpN : p ∈ N := hzN a ha
    have hGc : ContinuousAt (fun q => |Gf q|) p := by
      have h := (hgoodF p (hNgood p hpN)).continuousAt
      have e : Gf = fun q => (F q).im := by
        funext q
        simp [hF]
      rw [e]
      exact (Complex.continuous_im.continuousAt.comp h).abs
    have hsmallG : ∀ᶠ q in 𝓝 p, |Gf q| < 1 := by
      refine hGc.tendsto.eventually_lt_const ?_
      rw [f2, abs_zero]
      exact one_pos
    filter_upwards [hNo.mem_nhds hpN, hsmallG] with q hqN hqG hqW
    have h1 := hqW.1.2
    have h2 := hqW.2
    rw [hheight q (hNgood q hqN) hqW.1.1] at h2
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 h2
    rw [zsmul_eq_mul, mul_one, eq_div_iff (by positivity)] at hm
    have hm0 : m = 0 := by
      by_contra h
      have h3 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs h
      have h4 : |(m : ℝ) * (2 * π)| < 1 := hm ▸ hqG
      rw [abs_mul, abs_of_pos (show 0 < 2 * π by positivity)] at h4
      have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 2 * π by positivity)
      linarith [Real.pi_gt_three]
    rw [hm0, Int.cast_zero, zero_mul] at hm
    have hqF : F q = 1 := (hF1 q).2 ⟨h1, hm.symm⟩
    have hqN' : (q.1, q.2) ∈ N := hqN
    have hqF' : F (q.1, q.2) = 1 := hqF
    exact hzu q.1 (hNO _ _ hqN' hqF') q.2 hqN' hqF'
  · intro C U hU hCU v hv a ha u hu
    have haK : a ∈ K := by
      simp only [hK, Lsh, mem_iUnion]
      exact ⟨C, ⟨⟨U, hU, hCU⟩, v, hv⟩, ha⟩
    obtain ⟨-, -, h3, -⟩ := hfacts C U hU hCU v hv a ha _ (hΓz a haK).2 rfl
    by_contra h
    exact absurd (D.mem_supp.1 hu) (not_lt.2 (h3 u h).le)

end SmoothAsphericalDimFour.Planes
