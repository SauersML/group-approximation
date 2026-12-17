import Mathlib

/-!
# The generalized Schoenflies theorem

This file proves the theorem of M. Brown (*A proof of the generalized Schoenflies theorem*,
Bull. Amer. Math. Soc. 66 (1960), 74-76): a bicollared sphere of dimension `n` in the sphere of
dimension `n + 1` bounds a closed ball on both sides.

The two sides `A` and `B` and the bicollar `c` are given, so no separation theorem is needed.

## The proof

* Collapsing the part `M` of `A` which the collar does not reach gives a map `F` from `A` to the
  closed unit ball. Its only fibre with more than one point is `M`, the fibre of `0`. The structure
  `Brown.Pinch` records this situation, together with the inverse `G` of `F` off `M`.
* `Brown.Pinch.exists_cell`: every neighbourhood of `M` contains an open ball which contains `M`.
  A homeomorphism of the unit ball which moves the centre gives, through `F` and `G`, a map which
  sends `M` to one point `p` and blows up one other point `q`. The sphere without `q` is a
  Euclidean space, so `M` lies in a ball `C` there. The image of `C` is pushed towards `p` without
  moving the points near `p`, and is then taken back.
* `Brown.Pinch.exists_shrink`: hence homeomorphisms supported near `M` make `M` small.
* `Brown.Pinch.exists_disc`: by the category theorem of Baire, a limit of the maps `F ∘ H`, for
  homeomorphisms `H` supported in the interior of `A`, is injective. This is Bing's shrinking
  argument. The limit is a homeomorphism from `A` to the closed ball.
-/

open Set Metric Topology Filter

noncomputable section

namespace Brown

set_option linter.unusedSectionVars false

/-! ### Homeomorphisms of a normed space which change only the length of vectors -/

section Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vector `v` with its length changed from `‖v‖` to `f ‖v‖`. -/
def radial (f : ℝ → ℝ) (v : E) : E := (f ‖v‖ / ‖v‖) • v

theorem norm_radial {f : ℝ → ℝ} (h0 : f 0 = 0) (hf : ∀ r, 0 ≤ r → 0 ≤ f r) (v : E) :
    ‖radial f v‖ = f ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [radial, h0]
  · rw [radial, norm_smul, Real.norm_of_nonneg (div_nonneg (hf _ (norm_nonneg v)) (norm_nonneg v)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]

theorem radial_eq_self {f : ℝ → ℝ} {v : E} (h : f ‖v‖ = ‖v‖) : radial f v = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [radial]
  · rw [radial, h, div_self (norm_ne_zero_iff.2 hv), one_smul]

theorem radial_radial {f g : ℝ → ℝ} (h0 : f 0 = 0) (hf : ∀ r, 0 ≤ r → 0 ≤ f r)
    (hgf : ∀ r, g (f r) = r) (v : E) : radial g (radial f v) = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [radial]
  · have h : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have h1 : f ‖v‖ ≠ 0 := by
      intro h2
      have h3 := hgf ‖v‖
      have h4 := hgf 0
      rw [h2] at h3
      rw [h0] at h4
      exact h (h3.symm.trans h4)
    rw [radial, norm_radial h0 hf, hgf, radial, smul_smul, div_mul_div_comm,
      mul_comm ‖v‖ (f ‖v‖), div_self (mul_ne_zero h1 h), one_smul]

theorem continuous_radial {f : ℝ → ℝ} (hc : Continuous f) (h0 : f 0 = 0)
    (hf : ∀ r, 0 ≤ r → 0 ≤ f r) : Continuous (radial f : E → E) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h1 : Tendsto (fun v : E => f ‖v‖) (𝓝 0) (𝓝 (f ‖(0 : E)‖)) :=
      (hc.comp continuous_norm).tendsto 0
    rw [norm_zero, h0] at h1
    filter_upwards [(tendsto_order.1 h1).2 ε hε] with w hw
    have h2 : radial f (0 : E) = 0 := by simp [radial]
    rw [h2, dist_zero_right, norm_radial h0 hf]
    exact hw
  · have h : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have h1 : ContinuousAt (fun w : E => f ‖w‖ / ‖w‖) v :=
      ContinuousAt.div₀ (by fun_prop) (by fun_prop) h
    have h2 := h1.smul (continuousAt_id (x := v))
    exact h2

theorem exists_radialHomeo (f : ℝ ≃ₜ ℝ) (hm : StrictMono f) (h0 : f 0 = 0) :
    ∃ h : E ≃ₜ E, (∀ v, h v = radial f v) ∧ ∀ v, ‖h v‖ = f ‖v‖ := by
  have hf : ∀ r, 0 ≤ r → 0 ≤ f r := by
    intro r hr
    have h1 := hm.monotone hr
    rwa [h0] at h1
  have hf' : ∀ r, 0 ≤ r → 0 ≤ f.symm r := by
    intro r hr
    by_contra hlt
    have h1 := hm (not_le.1 hlt)
    rw [h0, f.apply_symm_apply] at h1
    exact absurd hr (not_le.2 h1)
  have h0' : f.symm 0 = 0 := (congrArg f.symm h0.symm).trans (f.symm_apply_apply 0)
  exact ⟨{ toFun := radial f
           invFun := radial f.symm
           left_inv := fun v => radial_radial h0 hf f.symm_apply_apply v
           right_inv := fun v => radial_radial h0' hf' f.apply_symm_apply v
           continuous_toFun := continuous_radial f.continuous h0 hf
           continuous_invFun := continuous_radial f.symm.continuous h0' hf' },
    fun _ => rfl, fun v => norm_radial h0 hf v⟩

/-- A strictly increasing piecewise linear function: the identity up to `δ / 2`, then of slope `s`,
then of slope `2`, and the identity again from `2 * ρ` on. -/
def profile (δ s ρ r : ℝ) : ℝ :=
  min r (max (min r (δ / 2 + s * (r - δ / 2))) (2 * r - 2 * ρ))

theorem min_lt_min_of_lt {a b c d : ℝ} (h1 : a < c) (h2 : b < d) : min a b < min c d :=
  lt_min (lt_of_le_of_lt (min_le_left a b) h1) (lt_of_le_of_lt (min_le_right a b) h2)

theorem exists_profile {δ ρ : ℝ} (hδ : 0 < δ) (hρ : δ ≤ ρ) :
    ∃ f : ℝ ≃ₜ ℝ, StrictMono f ∧ (∀ r, r ≤ δ / 2 → f r = r) ∧ (∀ r, 2 * ρ ≤ r → f r = r) ∧
      ∀ r, r ≤ ρ → f r ≤ δ := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le hδ hρ
  obtain ⟨s, hs0, hs1, hsρ⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s * ρ = δ / 2 :=
    ⟨δ / 2 / ρ, div_pos (half_pos hδ) hρ0, (div_le_one hρ0).2 (by linarith),
      div_mul_cancel₀ _ hρ0.ne'⟩
  have hm : StrictMono (profile δ s ρ) := by
    intro x y hxy
    have h1 : s * (x - δ / 2) < s * (y - δ / 2) := mul_lt_mul_of_pos_left (by linarith) hs0
    have h2 : δ / 2 + s * (x - δ / 2) < δ / 2 + s * (y - δ / 2) := by linarith
    have h3 : 2 * x - 2 * ρ < 2 * y - 2 * ρ := by linarith
    exact min_lt_min_of_lt hxy (max_lt_max (min_lt_min_of_lt hxy h2) h3)
  have hlow : ∀ r, r ≤ δ / 2 → profile δ s ρ r = r := by
    intro r hr
    have h1 : r ≤ δ / 2 + s * (r - δ / 2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hs1)]
    rw [profile, min_eq_left h1, min_eq_left (le_max_left _ _)]
  have hhigh : ∀ r, 2 * ρ ≤ r → profile δ s ρ r = r := by
    intro r hr
    have h1 : r ≤ 2 * r - 2 * ρ := by linarith
    rw [profile]
    exact min_eq_left (le_max_of_le_right h1)
  have hmid : ∀ r, r ≤ ρ → profile δ s ρ r ≤ δ := by
    intro r hr
    have h1 : s * r ≤ s * ρ := mul_le_mul_of_nonneg_left hr hs0.le
    have h2 : 0 < s * δ := mul_pos hs0 hδ
    have h3 : δ / 2 + s * (r - δ / 2) ≤ δ := by nlinarith [h1, h2, hsρ]
    have h4 : 2 * r - 2 * ρ ≤ δ := by linarith
    rw [profile]
    exact (min_le_right _ _).trans (max_le ((min_le_right _ _).trans h3) h4)
  have hc : Continuous (profile δ s ρ) := by
    have h : Continuous fun r : ℝ =>
        min r (max (min r (δ / 2 + s * (r - δ / 2))) (2 * r - 2 * ρ)) := by fun_prop
    exact h
  have hsurj : Function.Surjective (profile δ s ρ) := by
    have h1 : id =ᶠ[atTop] profile δ s ρ := by
      filter_upwards [eventually_ge_atTop (2 * ρ)] with r hr
      exact (hhigh r hr).symm
    have h2 : id =ᶠ[atBot] profile δ s ρ := by
      filter_upwards [eventually_le_atBot (δ / 2)] with r hr
      exact (hlow r hr).symm
    exact hc.surjective (tendsto_id.congr' h1) (tendsto_id.congr' h2)
  obtain ⟨f, hf⟩ : ∃ f : ℝ ≃ₜ ℝ, (f : ℝ → ℝ) = profile δ s ρ :=
    ⟨(StrictMono.orderIsoOfSurjective _ hm hsurj).toHomeomorph, rfl⟩
  refine ⟨f, ?_⟩
  rw [hf]
  exact ⟨hm, hlow, hhigh, hmid⟩

/-- A homeomorphism which takes the ball of radius `ρ` around `z` into the ball of radius `δ`, and
which does not move the points near `z` or far from `z`. -/
theorem exists_squeeze (z : E) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : δ ≤ ρ) :
    ∃ h : E ≃ₜ E, (∀ v, ‖v - z‖ ≤ δ / 2 → h v = v) ∧ (∀ v, 2 * ρ ≤ ‖v - z‖ → h v = v) ∧
      ∀ v, ‖v - z‖ ≤ ρ → ‖h v - z‖ ≤ δ := by
  obtain ⟨f, hm, hlow, hhigh, hmid⟩ := exists_profile hδ hρ
  obtain ⟨k, hk, hkn⟩ := exists_radialHomeo (E := E) f hm (hlow 0 (half_pos hδ).le)
  obtain ⟨h, hh⟩ : ∃ h : E ≃ₜ E, ∀ v, h v = k (v - z) + z :=
    ⟨{ toFun := fun v => k (v - z) + z
       invFun := fun v => k.symm (v - z) + z
       left_inv := fun v => by simp
       right_inv := fun v => by simp
       continuous_toFun :=
        (k.continuous.comp (continuous_id.sub continuous_const)).add continuous_const
       continuous_invFun :=
        (k.symm.continuous.comp (continuous_id.sub continuous_const)).add continuous_const },
      fun _ => rfl⟩
  refine ⟨h, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [hh, hk, radial_eq_self (hlow _ hv), sub_add_cancel]
  · rw [hh, hk, radial_eq_self (hhigh _ hv), sub_add_cancel]
  · rw [hh, add_sub_cancel_right, hkn]
    exact hmid _ hv

/-- A homeomorphism which moves the centre of the unit ball, but no point of norm at least `3 / 4`.
-/
theorem exists_move [Nontrivial E] :
    ∃ h : E ≃ₜ E, (∀ v, 3 / 4 ≤ ‖v‖ → h v = v) ∧ h 0 ≠ 0 := by
  obtain ⟨z, hz⟩ : ∃ z : E, ‖z‖ = 1 / 4 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨(1 / 4 : ℝ) • (‖v‖⁻¹ • v), ?_⟩
    rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv), mul_one,
      Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
  obtain ⟨h, -, h2, h3⟩ :=
    exists_squeeze z (show (0 : ℝ) < 1 / 8 by norm_num) (show (1 / 8 : ℝ) ≤ 1 / 4 by norm_num)
  refine ⟨h, fun v hv => h2 v ?_, fun h0 => ?_⟩
  · have h4 := norm_sub_norm_le v z
    rw [hz] at h4
    linarith
  · have h4 : ‖(0 : E) - z‖ ≤ 1 / 4 := by
      rw [zero_sub, norm_neg]
      exact hz.le
    have h5 := h3 0 h4
    rw [h0, zero_sub, norm_neg, hz] at h5
    norm_num at h5

end Radial

/-! ### Extension of homeomorphisms of a chart -/

section Extend

theorem symm_eq_self {Y : Type*} [TopologicalSpace Y] (h : Y ≃ₜ Y) {y : Y} (hy : h y = y) :
    h.symm y = y :=
  (congrArg h.symm hy).symm.trans (h.symm_apply_apply y)

theorem extend_extend {V Y : Type*} {ψ : V → Y} (hψ : Function.Injective ψ) {h h' : V → V}
    (hh : ∀ v, h' (h v) = v) (x : Y) :
    Function.extend ψ (ψ ∘ h') id (Function.extend ψ (ψ ∘ h) id x) = x := by
  by_cases hx : x ∈ range ψ
  · obtain ⟨v, rfl⟩ := hx
    rw [hψ.extend_apply, Function.comp_apply, hψ.extend_apply, Function.comp_apply, hh]
  · have h1 : Function.extend ψ (ψ ∘ h) id x = x := Function.extend_apply' _ _ x hx
    rw [h1]
    exact Function.extend_apply' _ _ x hx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem continuous_extend {ψ : E → X} (hψ : IsOpenEmbedding ψ) {h : E → E} (hc : Continuous h)
    {R : ℝ} (hR : ∀ v, R ≤ ‖v‖ → h v = v) : Continuous (Function.extend ψ (ψ ∘ h) id) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ range ψ
  · obtain ⟨v, rfl⟩ := hx
    refine hψ.continuousAt_iff.1 ?_
    have h1 : Function.extend ψ (ψ ∘ h) id ∘ ψ = ψ ∘ h :=
      funext fun w => hψ.injective.extend_apply _ _ w
    rw [h1]
    exact (hψ.continuous.comp hc).continuousAt
  · have hK : IsClosed (ψ '' closedBall 0 R) :=
      ((isCompact_closedBall (0 : E) R).image hψ.continuous).isClosed
    have hx' : x ∈ (ψ '' closedBall 0 R)ᶜ := by
      rintro ⟨v, -, hv⟩
      exact hx ⟨v, hv⟩
    have h1 : id =ᶠ[𝓝 x] Function.extend ψ (ψ ∘ h) id := by
      filter_upwards [hK.isOpen_compl.mem_nhds hx'] with y hy
      by_cases hy' : y ∈ range ψ
      · obtain ⟨v, rfl⟩ := hy'
        have hv : R ≤ ‖v‖ := by
          by_contra hlt
          exact hy ⟨v, mem_closedBall_zero_iff.2 (not_le.1 hlt).le, rfl⟩
        exact ((hψ.injective.extend_apply (ψ ∘ h) id v).trans (congrArg ψ (hR v hv))).symm
      · exact (Function.extend_apply' (ψ ∘ h) id y hy').symm
    exact continuousAt_id.congr h1

/-- A homeomorphism of a chart which does not move the points far out extends by the identity. -/
theorem exists_extend {ψ : E → X} (hψ : IsOpenEmbedding ψ) (h : E ≃ₜ E) {R : ℝ}
    (hR : ∀ v, R ≤ ‖v‖ → h v = v) :
    ∃ H : X ≃ₜ X, (∀ v, H (ψ v) = ψ (h v)) ∧ ∀ x, x ∉ range ψ → H x = x :=
  ⟨{ toFun := Function.extend ψ (ψ ∘ h) id
     invFun := Function.extend ψ (ψ ∘ h.symm) id
     left_inv := fun x => extend_extend hψ.injective h.symm_apply_apply x
     right_inv := fun x => extend_extend hψ.injective h.apply_symm_apply x
     continuous_toFun := continuous_extend hψ h.continuous hR
     continuous_invFun :=
      continuous_extend hψ h.symm.continuous fun v hv => symm_eq_self h (hR v hv) },
    fun v => hψ.injective.extend_apply _ _ v, fun x hx => Function.extend_apply' _ _ x hx⟩

/-- A compact set in a chart can be moved into any neighbourhood of a point `p` of the chart by a
homeomorphism which does not move the points near `p` or outside the chart. -/
theorem exists_absorb {e : E → X} (he : IsOpenEmbedding e) {p : X} (hp : p ∈ range e) {K N : Set X}
    (hK : IsCompact K) (hKe : K ⊆ range e) (hN : N ∈ 𝓝 p) :
    ∃ θ : X ≃ₜ X, (∀ x, x ∉ range e → θ x = x) ∧ (∀ᶠ y in 𝓝 p, θ y = y) ∧ ∀ x ∈ K, θ x ∈ N := by
  obtain ⟨p', rfl⟩ := hp
  have h1 : e ⁻¹' N ∈ 𝓝 p' := he.continuous.continuousAt.preimage_mem_nhds hN
  obtain ⟨δ, hδ, hδN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  have hK' : IsCompact (e ⁻¹' K) := he.toIsEmbedding.toIsInducing.isCompact_preimage' hK hKe
  obtain ⟨ρ, hρ, hρK⟩ := hK'.isBounded.subset_closedBall_lt δ p'
  obtain ⟨h, h2, h3, h4⟩ := exists_squeeze p' hδ hρ.le
  have hfix : ∀ v, 2 * ρ + ‖p'‖ ≤ ‖v‖ → h v = v := by
    intro v hv
    have h5 := norm_sub_norm_le v p'
    exact h3 v (by linarith)
  obtain ⟨θ, hθ, hθ'⟩ := exists_extend he h hfix
  refine ⟨θ, hθ', ?_, fun x hx => ?_⟩
  · rw [← he.map_nhds_eq p', eventually_map]
    filter_upwards [closedBall_mem_nhds p' (half_pos hδ)] with v hv
    rw [hθ, h2 v (mem_closedBall_iff_norm.1 hv)]
  · obtain ⟨v, rfl⟩ := hKe hx
    rw [hθ]
    have h5 : v ∈ closedBall p' ρ := hρK (show v ∈ e ⁻¹' K from hx)
    exact hδN (mem_closedBall_iff_norm.2 (h4 v (mem_closedBall_iff_norm.1 h5)))

theorem exists_ball_embedding {R : ℝ} (hR : 0 < R) :
    ∃ u : E → E, IsOpenEmbedding u ∧ range u = ball 0 R := by
  refine ⟨OpenPartialHomeomorph.univBall (0 : E) R, ?_, ?_⟩
  · exact (OpenPartialHomeomorph.univBall (0 : E) R).to_isOpenEmbedding
      (OpenPartialHomeomorph.univBall_source _ _)
  · have h := (OpenPartialHomeomorph.univBall (0 : E) R).image_source_eq_target
    rw [OpenPartialHomeomorph.univBall_source, OpenPartialHomeomorph.univBall_target _ hR,
      image_univ] at h
    exact h

/-- If the complement of the point `b` is a chart, a compact set `K` which misses `b` lies in a
chart whose closure is compact and misses `b`. -/
theorem exists_chart {b : X} (hb : ∃ e : E → X, IsOpenEmbedding e ∧ range e = {b}ᶜ) {K : Set X}
    (hK : IsCompact K) (hbK : b ∉ K) :
    ∃ (ψ : E → X) (C : Set X), IsOpenEmbedding ψ ∧ K ⊆ range ψ ∧ range ψ ⊆ C ∧ IsCompact C ∧
      b ∉ C := by
  obtain ⟨e, he, hr⟩ := hb
  have hKe : K ⊆ range e := by
    intro x hx
    rw [hr, mem_compl_singleton_iff]
    intro hxb
    rw [hxb] at hx
    exact hbK hx
  have hK' : IsCompact (e ⁻¹' K) := he.toIsEmbedding.toIsInducing.isCompact_preimage' hK hKe
  obtain ⟨R, hR, hRK⟩ := hK'.isBounded.subset_closedBall_lt 0 (0 : E)
  obtain ⟨u, hu, hur⟩ := exists_ball_embedding (E := E) (show 0 < R + 1 by linarith)
  refine ⟨e ∘ u, e '' closedBall 0 (R + 1), he.comp hu, ?_, ?_,
    (isCompact_closedBall (0 : E) (R + 1)).image he.continuous, ?_⟩
  · intro x hx
    obtain ⟨v, rfl⟩ := hKe hx
    have h1 := mem_closedBall_zero_iff.1 (hRK (show v ∈ e ⁻¹' K from hx))
    have hv : v ∈ range u := by
      rw [hur]
      exact mem_ball_zero_iff.2 (by linarith)
    obtain ⟨w, rfl⟩ := hv
    exact ⟨w, rfl⟩
  · rintro x ⟨w, rfl⟩
    have h1 : u w ∈ ball (0 : E) (R + 1) := by
      rw [← hur]
      exact mem_range_self w
    exact ⟨u w, ball_subset_closedBall h1, rfl⟩
  · rintro ⟨v, -, hv⟩
    have h1 : b ∈ range e := ⟨v, hv⟩
    rw [hr, mem_compl_singleton_iff] at h1
    exact h1 rfl

end Extend

/-! ### Local homeomorphisms -/

theorem map_nhds_of_inverse {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → Z}
    {g : Z → Y} {x : Y} (hf : ContinuousAt f x) (hg : ContinuousAt g (f x)) (hgf : g (f x) = x)
    (hfg : ∀ᶠ z in 𝓝 (f x), f (g z) = z) : map f (𝓝 x) = 𝓝 (f x) := by
  refine le_antisymm hf ?_
  have h1 : Tendsto g (𝓝 (f x)) (𝓝 (g (f x))) := hg
  rw [hgf] at h1
  have h2 : f ∘ g =ᶠ[𝓝 (f x)] id := hfg
  calc 𝓝 (f x) = map (f ∘ g) (𝓝 (f x)) := by rw [Filter.map_congr h2, Filter.map_id]
    _ = map f (map g (𝓝 (f x))) := Filter.map_map.symm
    _ ≤ map f (𝓝 x) := Filter.map_mono h1

/-! ### Maps with one large fibre -/

section Pinch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- The map `F` takes the open set `W` onto the open unit ball. Its fibre over `0` is `M`, and off
`M` it is a homeomorphism with inverse `G`. The points of `W` near the frontier of `W` go to points
near the unit sphere. -/
structure Pinch (W M : Set X) (F : X → E) (G : E → X) : Prop where
  isOpen : IsOpen W
  subset : M ⊆ W
  contF : ContinuousOn F W
  contG : ∀ y : E, y ≠ 0 → ‖y‖ < 1 → ContinuousAt G y
  norm_lt : ∀ x ∈ W, ‖F x‖ < 1
  zero_iff : ∀ x ∈ W, (F x = 0 ↔ x ∈ M)
  memG : ∀ y : E, y ≠ 0 → ‖y‖ < 1 → G y ∈ W
  FG : ∀ y : E, y ≠ 0 → ‖y‖ < 1 → F (G y) = y
  GF : ∀ x ∈ W, x ∉ M → G (F x) = x
  closed : ∀ r : ℝ, 0 ≤ r → r < 1 → IsClosed {x | x ∈ W ∧ ‖F x‖ ≤ r}

/-- A map which respects the open unit ball and does not move the points near the unit sphere and
beyond. -/
structure Mild (h : E → E) : Prop where
  cont : Continuous h
  lt_one : ∀ y, ‖y‖ < 1 → ‖h y‖ < 1
  fix : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ y, r ≤ ‖y‖ → h y = y

theorem mild_of_homeo (h : E ≃ₜ E) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hr : ∀ y, r ≤ ‖y‖ → h y = y) : Mild h := by
  refine ⟨h.continuous, fun y hy => ?_, r, hr0, hr1, hr⟩
  by_contra hlt
  have h1 : h y = y := h.injective (hr _ (hr1.le.trans (not_lt.1 hlt)))
  rw [h1] at hlt
  exact hlt hy

open Classical in
/-- The map of `X` which a map `h` of the unit ball induces through `F` and `G`. -/
def carry (W : Set X) (F : X → E) (G : E → X) (h : E → E) (x : X) : X :=
  if x ∈ W then G (h (F x)) else x

variable {W M : Set X} {F : X → E} {G : E → X}

theorem carry_of_mem {h : E → E} {x : X} (hx : x ∈ W) : carry W F G h x = G (h (F x)) :=
  if_pos hx

theorem carry_of_notMem {h : E → E} {x : X} (hx : x ∉ W) : carry W F G h x = x :=
  if_neg hx

namespace Pinch

theorem continuousAt (P : Pinch W M F G) {x : X} (hx : x ∈ W) : ContinuousAt F x :=
  P.contF.continuousAt (P.isOpen.mem_nhds hx)

theorem isClosed (P : Pinch W M F G) : IsClosed M := by
  have h1 : M = {x | x ∈ W ∧ ‖F x‖ ≤ 0} := by
    ext x
    constructor
    · intro hx
      exact ⟨P.subset hx, norm_le_zero_iff.2 ((P.zero_iff x (P.subset hx)).2 hx)⟩
    · rintro ⟨h1, h2⟩
      exact (P.zero_iff x h1).1 (norm_le_zero_iff.1 h2)
  rw [h1]
  exact P.closed 0 le_rfl one_pos

/-- The points with small image are near `M`. -/
theorem small (P : Pinch W M F G) {U : Set X} (hU : IsOpen U) (hM : M ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ W, ‖F x‖ < r → x ∈ U := by
  have hK : IsCompact ({x | x ∈ W ∧ ‖F x‖ ≤ 1 / 2} ∩ Uᶜ) :=
    ((P.closed (1 / 2) (by norm_num) (by norm_num)).inter hU.isClosed_compl).isCompact
  rcases ({x | x ∈ W ∧ ‖F x‖ ≤ 1 / 2} ∩ Uᶜ).eq_empty_or_nonempty with hem | hne
  · refine ⟨1 / 2, by norm_num, fun x hx hr => ?_⟩
    by_contra hxU
    have h1 : x ∈ {x | x ∈ W ∧ ‖F x‖ ≤ 1 / 2} ∩ Uᶜ := ⟨⟨hx, hr.le⟩, hxU⟩
    rw [hem] at h1
    exact h1
  · have hc : ContinuousOn (fun x => ‖F x‖) ({x | x ∈ W ∧ ‖F x‖ ≤ 1 / 2} ∩ Uᶜ) :=
      (P.contF.mono fun x hx => hx.1.1).norm
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hc
    have h0 : 0 < ‖F x₀‖ :=
      norm_pos_iff.2 fun h => hx₀.2 (hM ((P.zero_iff x₀ hx₀.1.1).1 h))
    refine ⟨min (1 / 2) ‖F x₀‖, lt_min (by norm_num) h0, fun x hx hr => ?_⟩
    by_contra hxU
    have h1 := lt_min_iff.1 hr
    have h2 : ‖F x₀‖ ≤ ‖F x‖ := isMinOn_iff.1 hmin x ⟨⟨hx, h1.1.le⟩, hxU⟩
    exact absurd h2 (not_le.2 h1.2)

theorem carry_eq_self (P : Pinch W M F G) {h : E → E} {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ y, r ≤ ‖y‖ → h y = y) {x : X} (hx : ¬(x ∈ W ∧ ‖F x‖ ≤ r)) : carry W F G h x = x := by
  by_cases hxW : x ∈ W
  · have h1 : r < ‖F x‖ := not_le.1 fun h2 => hx ⟨hxW, h2⟩
    have h2 : x ∉ M := by
      intro hxM
      rw [(P.zero_iff x hxW).2 hxM, norm_zero] at h1
      exact absurd hr0 (not_le.2 h1)
    rw [carry_of_mem hxW, hr _ h1.le, P.GF x hxW h2]
  · exact carry_of_notMem hxW

theorem continuousAt_carry (P : Pinch W M F G) {h : E → E} (hm : Mild h) {x : X}
    (hx : x ∈ W → h (F x) ≠ 0) : ContinuousAt (carry W F G h) x := by
  by_cases hxW : x ∈ W
  · have h2 : ContinuousAt (fun y => h (F y)) x :=
      hm.cont.continuousAt.comp (P.continuousAt hxW)
    have h3 : ContinuousAt G (h (F x)) :=
      P.contG _ (hx hxW) (hm.lt_one _ (P.norm_lt x hxW))
    have h1 : ContinuousAt (fun y => G (h (F y))) x := ContinuousAt.comp (x := x) h3 h2
    refine h1.congr ?_
    filter_upwards [P.isOpen.mem_nhds hxW] with y hy
    exact (carry_of_mem hy).symm
  · obtain ⟨r, hr0, hr1, hr⟩ := hm.fix
    have h1 : x ∈ {x | x ∈ W ∧ ‖F x‖ ≤ r}ᶜ := fun h' => hxW h'.1
    refine continuousAt_id.congr ?_
    filter_upwards [(P.closed r hr0 hr1).isOpen_compl.mem_nhds h1] with y hy
    exact (P.carry_eq_self hr0 hr hy).symm

theorem isOpen_good (P : Pinch W M F G) {h : E → E} (hm : Mild h) :
    IsOpen {x | x ∉ M ∧ (x ∈ W → h (F x) ≠ 0)} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  by_cases hxW : x ∈ W
  · have h2 : ContinuousAt (fun y => h (F y)) x :=
      hm.cont.continuousAt.comp (P.continuousAt hxW)
    filter_upwards [P.isClosed.isOpen_compl.mem_nhds hx.1, h2.eventually_ne (hx.2 hxW)] with y h3 h4
    exact ⟨h3, fun _ => h4⟩
  · obtain ⟨r, hr0, hr1, hr⟩ := hm.fix
    have h1 : x ∈ {x | x ∈ W ∧ ‖F x‖ ≤ r}ᶜ := fun h' => hxW h'.1
    filter_upwards [P.isClosed.isOpen_compl.mem_nhds hx.1,
      (P.closed r hr0 hr1).isOpen_compl.mem_nhds h1] with y h3 h4
    refine ⟨h3, fun hyW h5 => h4 ⟨hyW, ?_⟩⟩
    by_contra h6
    rw [hr _ (not_le.1 h6).le] at h5
    rw [h5, norm_zero] at h6
    exact h6 hr0

theorem good_carry (P : Pinch W M F G) {h h' : E → E} (hm : Mild h) (hh : ∀ y, h' (h y) = y)
    {x : X} (hx : x ∉ M) (hx' : x ∈ W → h (F x) ≠ 0) :
    carry W F G h x ∉ M ∧ (carry W F G h x ∈ W → h' (F (carry W F G h x)) ≠ 0) := by
  by_cases hxW : x ∈ W
  · have h1 := hx' hxW
    have h2 := hm.lt_one _ (P.norm_lt x hxW)
    have h3 := P.FG _ h1 h2
    rw [carry_of_mem hxW]
    refine ⟨fun h4 => h1 (h3.symm.trans ((P.zero_iff _ (P.memG _ h1 h2)).2 h4)), fun _ => ?_⟩
    rw [h3, hh]
    exact fun h4 => hx ((P.zero_iff x hxW).1 h4)
  · rw [carry_of_notMem hxW]
    exact ⟨hx, fun h4 => absurd h4 hxW⟩

theorem carry_carry (P : Pinch W M F G) {h h' : E → E} (hm : Mild h) (hh : ∀ y, h' (h y) = y)
    {x : X} (hx : x ∉ M) (hx' : x ∈ W → h (F x) ≠ 0) :
    carry W F G h' (carry W F G h x) = x := by
  by_cases hxW : x ∈ W
  · have h1 := hx' hxW
    have h2 := hm.lt_one _ (P.norm_lt x hxW)
    rw [carry_of_mem hxW, carry_of_mem (P.memG _ h1 h2), P.FG _ h1 h2, hh, P.GF x hxW hx]
  · rw [carry_of_notMem hxW, carry_of_notMem hxW]

theorem map_nhds_carry (P : Pinch W M F G) {h h' : E → E} (hm : Mild h) (hm' : Mild h')
    (hh : ∀ y, h' (h y) = y) (hh' : ∀ y, h (h' y) = y) {x : X} (hx : x ∉ M)
    (hx' : x ∈ W → h (F x) ≠ 0) : map (carry W F G h) (𝓝 x) = 𝓝 (carry W F G h x) := by
  have hg := P.good_carry hm hh hx hx'
  refine map_nhds_of_inverse (g := carry W F G h') (P.continuousAt_carry hm hx')
    (P.continuousAt_carry hm' hg.2) (P.carry_carry hm hh hx hx') ?_
  filter_upwards [(P.isOpen_good hm').mem_nhds hg] with z hz
  exact P.carry_carry hm' hh' hz.1 hz.2

/-! ### The large fibre has small ball neighbourhoods -/

variable [ProperSpace E] [Nontrivial E]

/-- Every neighbourhood of `M` contains an open ball around `M`. -/
theorem exists_cell (P : Pinch W M F G)
    (hX : ∀ b : X, ∃ e : E → X, IsOpenEmbedding e ∧ range e = {b}ᶜ) (hM : M.Nonempty)
    {U : Set X} (hU : IsOpen U) (hMU : M ⊆ U) :
    ∃ ψ : E → X, IsOpenEmbedding ψ ∧ M ⊆ range ψ ∧ range ψ ⊆ U := by
  classical
  obtain ⟨r₀, hr₀, hsmall⟩ := P.small hU hMU
  obtain ⟨h, hfix, h0⟩ := exists_move (E := E)
  have hm : Mild h := mild_of_homeo h (by norm_num) (by norm_num) hfix
  have hm' : Mild h.symm :=
    mild_of_homeo h.symm (by norm_num) (by norm_num) fun y hy => symm_eq_self h (hfix y hy)
  have hh : ∀ y, h.symm (h y) = y := h.symm_apply_apply
  have hh' : ∀ y, h (h.symm y) = y := h.apply_symm_apply
  have hz1 : ‖(0 : E)‖ < 1 := by
    rw [norm_zero]
    exact one_pos
  -- the point `G (h 0)` to which `M` goes
  have h0lt : ‖h 0‖ < 1 := hm.lt_one 0 hz1
  have hpW : G (h 0) ∈ W := P.memG _ h0 h0lt
  have hFp : F (G (h 0)) = h 0 := P.FG _ h0 h0lt
  have hpM : G (h 0) ∉ M := fun hp => h0 (hFp.symm.trans ((P.zero_iff _ hpW).2 hp))
  -- the point `G (h.symm 0)` which is blown up
  have hq : h.symm 0 ≠ 0 := by
    intro hq
    have h1 := hh' 0
    rw [hq] at h1
    exact h0 h1
  have hqlt : ‖h.symm 0‖ < 1 := hm'.lt_one 0 hz1
  have hqW : G (h.symm 0) ∈ W := P.memG _ hq hqlt
  have hFq : F (G (h.symm 0)) = h.symm 0 := P.FG _ hq hqlt
  have hqM : G (h.symm 0) ∉ M := fun hp => hq (hFq.symm.trans ((P.zero_iff _ hqW).2 hp))
  -- a compact set which contains `M` and misses the point which is blown up
  obtain ⟨ψ₀, C, hψ₀, hMψ, hψC, hC, hqC⟩ := exists_chart (hX _) P.isClosed.isCompact hqM
  have hCgood : ∀ x ∈ C, x ∈ W → h (F x) ≠ 0 := by
    intro x hxC hxW hx0
    have hFx : F x = h.symm 0 := (hh (F x)).symm.trans (congrArg h.symm hx0)
    have hxM : x ∉ M := fun hxM => hq (hFx.symm.trans ((P.zero_iff x hxW).2 hxM))
    have hxq : x = G (h.symm 0) := (P.GF x hxW hxM).symm.trans (congrArg G hFx)
    rw [hxq] at hxC
    exact hqC hxC
  have hkM : ∀ x ∈ M, carry W F G h x = G (h 0) := by
    intro x hx
    rw [carry_of_mem (P.subset hx), (P.zero_iff x (P.subset hx)).2 hx]
  have hkC : ContinuousOn (carry W F G h) C := fun x hx =>
    (P.continuousAt_carry hm (hCgood x hx)).continuousWithinAt
  obtain ⟨b, hb⟩ := hM
  have hkb : b ∉ carry W F G h '' C := by
    rintro ⟨x, hxC, hx⟩
    by_cases hxM : x ∈ M
    · rw [hkM x hxM] at hx
      rw [hx] at hpM
      exact hpM hb
    · have h1 := (P.good_carry hm hh hxM (hCgood x hxC)).1
      rw [hx] at h1
      exact h1 hb
  -- push the image of `C` towards the point `G (h 0)`
  obtain ⟨e, he, hr⟩ := hX b
  have hKe : carry W F G h '' C ⊆ range e := by
    intro x hx
    rw [hr, mem_compl_singleton_iff]
    intro hxb
    rw [hxb] at hx
    exact hkb hx
  have hpe : G (h 0) ∈ range e := by
    rw [hr, mem_compl_singleton_iff]
    intro h1
    rw [h1] at hpM
    exact hpM hb
  have hN : {y | y ∈ W ∧ y ∉ M ∧ ‖h.symm (F y)‖ < r₀} ∈ 𝓝 (G (h 0)) := by
    have h1 : ContinuousAt (fun y => h.symm (F y)) (G (h 0)) :=
      h.symm.continuous.continuousAt.comp (P.continuousAt hpW)
    have h2 : ContinuousAt (fun y => ‖h.symm (F y)‖) (G (h 0)) := h1.norm
    have h3 : ‖h.symm (F (G (h 0)))‖ < r₀ := by
      rw [hFp, hh, norm_zero]
      exact hr₀
    filter_upwards [P.isOpen.mem_nhds hpW, P.isClosed.isOpen_compl.mem_nhds hpM,
      h2.eventually_lt continuousAt_const h3] with y h4 h5 h6
    exact ⟨h4, h5, h6⟩
  obtain ⟨θ, -, hθp, hθN⟩ := exists_absorb he hpe (hC.image_of_continuousOn hkC) hKe hN
  have hθ1 : θ (G (h 0)) = G (h 0) := hθp.self_of_nhds
  -- the map which takes `C` into `U` without moving the points near `M`
  obtain ⟨j, hjM, hj⟩ : ∃ j : X → X, (∀ x ∈ M, j x = x) ∧
      ∀ x, x ∉ M → j x = carry W F G h.symm (θ (carry W F G h x)) :=
    ⟨fun x => if x ∈ M then x else carry W F G h.symm (θ (carry W F G h x)),
      fun x hx => if_pos hx, fun x hx => if_neg hx⟩
  have hz : ∀ x ∈ C, x ∉ M → θ (carry W F G h x) ∉ M ∧
      (θ (carry W F G h x) ∈ W → h.symm (F (θ (carry W F G h x))) ≠ 0) := by
    intro x hxC hxM
    obtain ⟨h1, h2, -⟩ := hθN _ (mem_image_of_mem _ hxC)
    refine ⟨h2, fun _ h3 => ?_⟩
    have h4 : F (θ (carry W F G h x)) = h 0 := (hh' _).symm.trans (congrArg h h3)
    have h5 : θ (carry W F G h x) = G (h 0) := (P.GF _ h1 h2).symm.trans (congrArg G h4)
    have h6 : carry W F G h x = G (h 0) := θ.injective (h5.trans hθ1.symm)
    have h7 := (P.good_carry hm hh hxM (hCgood x hxC)).2
    rw [h6] at h7
    exact h7 hpW (by rw [hFp, hh])
  have hjid : ∀ x ∈ M, ∀ᶠ y in 𝓝 x, j y = y := by
    intro x hx
    have hxW := P.subset hx
    have hFx : F x = 0 := (P.zero_iff x hxW).2 hx
    have h1 : h (F x) ≠ 0 := by
      rw [hFx]
      exact h0
    have h2 : Tendsto (carry W F G h) (𝓝 x) (𝓝 (carry W F G h x)) :=
      P.continuousAt_carry hm fun _ => h1
    rw [hkM x hx] at h2
    have h3 : ContinuousAt (fun y => h (F y)) x :=
      hm.cont.continuousAt.comp (P.continuousAt hxW)
    filter_upwards [h2.eventually hθp, h3.eventually_ne h1] with y h4 h5
    by_cases hy : y ∈ M
    · exact hjM y hy
    · rw [hj y hy, h4]
      exact P.carry_carry hm hh hy fun _ => h5
  have hjnhds : ∀ x ∈ C, map j (𝓝 x) = 𝓝 (j x) := by
    intro x hxC
    by_cases hxM : x ∈ M
    · have h1 : j =ᶠ[𝓝 x] id := hjid x hxM
      rw [Filter.map_congr h1, Filter.map_id, hjM x hxM]
    · have h1 : j =ᶠ[𝓝 x] carry W F G h.symm ∘ θ ∘ carry W F G h := by
        filter_upwards [P.isClosed.isOpen_compl.mem_nhds hxM] with y hy
        exact hj y hy
      obtain ⟨h2, h3⟩ := hz x hxC hxM
      calc map j (𝓝 x) = map (carry W F G h.symm ∘ θ ∘ carry W F G h) (𝓝 x) :=
          Filter.map_congr h1
        _ = map (carry W F G h.symm) (map θ (map (carry W F G h) (𝓝 x))) := by
          rw [Filter.map_map, Filter.map_map, Function.comp_assoc]
        _ = 𝓝 (j x) := by
          rw [P.map_nhds_carry hm hm' hh hh' hxM (hCgood x hxC), θ.map_nhds_eq,
            P.map_nhds_carry hm' hm hh' hh h2 h3, hj x hxM]
  have hjinj : InjOn j C := by
    have hoff : ∀ x ∈ C, x ∉ M → j x ∉ M := by
      intro x hxC hxM
      rw [hj x hxM]
      exact (P.good_carry hm' hh' (hz x hxC hxM).1 (hz x hxC hxM).2).1
    intro x hxC y hyC hxy
    by_cases hxM : x ∈ M
    · by_cases hyM : y ∈ M
      · rwa [hjM x hxM, hjM y hyM] at hxy
      · refine absurd ?_ (hoff y hyC hyM)
        rw [← hxy, hjM x hxM]
        exact hxM
    · by_cases hyM : y ∈ M
      · refine absurd ?_ (hoff x hxC hxM)
        rw [hxy, hjM y hyM]
        exact hyM
      · rw [hj x hxM, hj y hyM] at hxy
        have h1 := congrArg (carry W F G h) hxy
        rw [P.carry_carry hm' hh' (hz x hxC hxM).1 (hz x hxC hxM).2,
          P.carry_carry hm' hh' (hz y hyC hyM).1 (hz y hyC hyM).2] at h1
        have h2 := congrArg (carry W F G h.symm) (θ.injective h1)
        rwa [P.carry_carry hm hh hxM (hCgood x hxC),
          P.carry_carry hm hh hyM (hCgood y hyC)] at h2
  have hjU : ∀ x ∈ C, j x ∈ U := by
    intro x hxC
    by_cases hxM : x ∈ M
    · rw [hjM x hxM]
      exact hMU hxM
    · obtain ⟨h1, -, h3⟩ := hθN _ (mem_image_of_mem _ hxC)
      have h4 := (hz x hxC hxM).2 h1
      have h5 := hm'.lt_one _ (P.norm_lt _ h1)
      rw [hj x hxM, carry_of_mem h1]
      refine hsmall _ (P.memG _ h4 h5) ?_
      rw [P.FG _ h4 h5]
      exact h3
  have hmem : ∀ v, ψ₀ v ∈ C := fun v => hψC (mem_range_self v)
  have hmap : ∀ v, map (j ∘ ψ₀) (𝓝 v) = 𝓝 (j (ψ₀ v)) := by
    intro v
    rw [← Filter.map_map, hψ₀.map_nhds_eq, hjnhds _ (hmem v)]
  refine ⟨j ∘ ψ₀, IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_, ?_, ?_⟩
  · exact continuous_iff_continuousAt.2 fun v => (hmap v).le
  · exact fun v w hvw => hψ₀.injective (hjinj (hmem v) (hmem w) hvw)
  · exact isOpenMap_iff_nhds_le.2 fun v => (hmap v).ge
  · intro x hx
    obtain ⟨v, rfl⟩ := hMψ hx
    exact ⟨v, hjM _ hx⟩
  · rintro x ⟨v, rfl⟩
    exact hjU _ (hmem v)

/-- A homeomorphism supported near `M` which makes `M` small. -/
theorem exists_shrink (P : Pinch W M F G)
    (hX : ∀ b : X, ∃ e : E → X, IsOpenEmbedding e ∧ range e = {b}ᶜ) (hM : M.Nonempty)
    {U : Set X} (hU : IsOpen U) (hMU : M ⊆ U) {η : ℝ} (hη : 0 < η) :
    ∃ H : X ≃ₜ X, (∀ x, x ∉ U → H x = x) ∧ ∀ x y, H x ∈ M → H y ∈ M → dist x y < η := by
  obtain ⟨ψ, hψ, hMψ, hψU⟩ := P.exists_cell hX hM hU hMU
  obtain ⟨b, hb⟩ := hM
  obtain ⟨θ, hθ, -, hθM⟩ := exists_absorb hψ (hMψ hb) P.isClosed.isCompact hMψ
    (ball_mem_nhds b (half_pos hη))
  refine ⟨θ.symm, fun x hx => symm_eq_self θ (hθ x fun h => hx (hψU h)), fun x y hx hy => ?_⟩
  have h1 := hθM _ hx
  have h2 := hθM _ hy
  rw [θ.apply_symm_apply, mem_ball] at h1 h2
  have h3 := dist_triangle_right x y b
  linarith

end Pinch

/-! ### Homeomorphisms supported in an open set -/

theorem homeo_mem {H : X ≃ₜ X} (hH : ∀ x, x ∉ W → H x = x) {x : X} (hx : x ∈ W) : H x ∈ W := by
  by_contra h
  have h1 : H x = x := H.injective (hH _ h)
  rw [h1] at h
  exact h hx

theorem homeo_mem_of_subset {H : X ≃ₜ X} (hH : ∀ x, x ∉ W → H x = x) {A : Set X} (hWA : W ⊆ A)
    {x : X} (hx : x ∈ A) : H x ∈ A := by
  by_cases hxW : x ∈ W
  · exact hWA (homeo_mem hH hxW)
  · rw [hH x hxW]
    exact hx

/-- The maps `F ∘ H` on `A`, where the homeomorphism `H` moves only points of `W`. -/
def family (W A : Set X) (F : X → E) : Set C(A, E) :=
  {g | ∃ H : X ≃ₜ X, (∀ x, x ∉ W → H x = x) ∧ ∀ a : A, g a = F (H a)}

/-- The maps on `A` all of whose fibres have diameter less than `η`. -/
def thin (E : Type*) [NormedAddCommGroup E] (A : Set X) (η : ℝ) : Set C(A, E) :=
  {g | ∀ a b : A, g a = g b → dist a b < η}

theorem isOpen_thin (A : Set X) [CompactSpace A] (η : ℝ) : IsOpen (thin E A η) := by
  have h1 : IsClosed {p : C(A, E) × (A × A) | p.1 p.2.1 = p.1 p.2.2} :=
    isClosed_eq (continuous_fst.eval (continuous_fst.comp continuous_snd))
      (continuous_fst.eval (continuous_snd.comp continuous_snd))
  have h2 : IsClosed {p : C(A, E) × (A × A) | η ≤ dist p.2.1 p.2.2} :=
    isClosed_le continuous_const
      ((continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd))
  have h3 := isClosedMap_fst_of_compactSpace _ (h1.inter h2)
  have h4 : (thin E A η)ᶜ = Prod.fst '' ({p : C(A, E) × (A × A) | p.1 p.2.1 = p.1 p.2.2} ∩
      {p : C(A, E) × (A × A) | η ≤ dist p.2.1 p.2.2}) := by
    ext g
    constructor
    · intro hg
      by_contra hne
      refine hg fun a b hab => ?_
      by_contra hlt
      exact hne ⟨(g, (a, b)), ⟨hab, not_lt.1 hlt⟩, rfl⟩
    · rintro ⟨⟨g', a, b⟩, ⟨h5, h6⟩, rfl⟩ hg
      exact absurd (hg a b h5) (not_lt.2 h6)
  rw [← isClosed_compl_iff, h4]
  exact h3

namespace Pinch

theorem fibre (P : Pinch W M F G) {A : Set X} (h1 : ∀ a ∈ A, a ∉ W → ‖F a‖ = 1)
    (hinj : ∀ a ∈ A, a ∉ W → ∀ b ∈ A, b ∉ W → F a = F b → a = b) {y y' : X} (hy : y ∈ A)
    (hy' : y' ∈ A) (h : F y = F y') (hne : y ≠ y') : y ∈ M ∧ y' ∈ M := by
  have hW : y ∈ W := by
    by_contra hyW
    have hyW' : y' ∉ W := by
      intro hW
      have h2 := P.norm_lt y' hW
      rw [← h, h1 y hy hyW] at h2
      exact lt_irrefl _ h2
    exact hne (hinj y hy hyW y' hy' hyW' h)
  have hW' : y' ∈ W := by
    by_contra hyW
    have h2 := P.norm_lt y hW
    rw [h, h1 y' hy' hyW] at h2
    exact lt_irrefl _ h2
  have h3 : y ∈ M → y' ∈ M := fun h4 =>
    (P.zero_iff y' hW').1 (h.symm.trans ((P.zero_iff y hW).2 h4))
  have h5 : y' ∈ M → y ∈ M := fun h4 =>
    (P.zero_iff y hW).1 (h.trans ((P.zero_iff y' hW').2 h4))
  by_cases hM : y ∈ M
  · exact ⟨hM, h3 hM⟩
  · have h6 : y = y' := (P.GF y hW hM).symm.trans
      ((congrArg G h).trans (P.GF y' hW' fun h7 => hM (h5 h7)))
    exact absurd h6 hne

variable [ProperSpace E] [Nontrivial E]

/-- A map of the family can be changed a little so that its fibres become small. -/
theorem exists_near (P : Pinch W M F G)
    (hX : ∀ b : X, ∃ e : E → X, IsOpenEmbedding e ∧ range e = {b}ᶜ) (hM : M.Nonempty)
    {A : Set X} [CompactSpace A] (hWA : W ⊆ A) (hFA : ContinuousOn F A)
    (h1 : ∀ a ∈ A, a ∉ W → ‖F a‖ = 1)
    (hinj : ∀ a ∈ A, a ∉ W → ∀ b ∈ A, b ∉ W → F a = F b → a = b)
    {g : C(A, E)} (hg : g ∈ family W A F) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ g' ∈ family W A F, g' ∈ thin E A η ∧ dist g g' < ε := by
  obtain ⟨H₀, hH₀, hg₀⟩ := hg
  obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous H₀.symm.continuous) η hη
  have hU : IsOpen (W ∩ (fun x => ‖F x‖) ⁻¹' Iio (ε / 8)) :=
    P.contF.norm.isOpen_inter_preimage P.isOpen isOpen_Iio
  have hMU : M ⊆ W ∩ (fun x => ‖F x‖) ⁻¹' Iio (ε / 8) := by
    intro x hx
    have h2 : ‖F x‖ < ε / 8 := by
      rw [(P.zero_iff x (P.subset hx)).2 hx, norm_zero]
      linarith
    exact ⟨P.subset hx, h2⟩
  obtain ⟨H, hHU, hHM⟩ := P.exists_shrink hX hM hU hMU hd
  have hHW : ∀ x, x ∉ W → (H₀.trans H) x = x := by
    intro x hx
    rw [Homeomorph.trans_apply, hH₀ x hx]
    exact hHU x fun h => hx h.1
  have hmem' : ∀ a : A, (H₀.trans H) a ∈ A := fun a => homeo_mem_of_subset hHW hWA a.2
  have hmem : ∀ a : A, H (H₀ a) ∈ A := hmem'
  have hcont : Continuous (F ∘ fun a : A => H (H₀ a)) :=
    hFA.comp_continuous (H.continuous.comp (H₀.continuous.comp continuous_subtype_val)) hmem
  obtain ⟨g', hg'⟩ : ∃ g' : C(A, E), ∀ a : A, g' a = F (H (H₀ a)) := ⟨⟨_, hcont⟩, fun _ => rfl⟩
  refine ⟨g', ⟨H₀.trans H, hHW, hg'⟩, ?_, ?_⟩
  · intro a b hab
    rw [hg' a, hg' b] at hab
    by_cases hy : H (H₀ a) = H (H₀ b)
    · have h2 : a = b := Subtype.ext (H₀.injective (H.injective hy))
      rw [h2, dist_self]
      exact hη
    · have h2 : H (H₀ a) ∈ M ∧ H (H₀ b) ∈ M := P.fibre h1 hinj (hmem a) (hmem b) hab hy
      have h4 := hd' (hHM _ _ h2.1 h2.2)
      rw [H₀.symm_apply_apply, H₀.symm_apply_apply] at h4
      exact h4
  · have h2 : dist g g' ≤ ε / 2 := by
      refine (ContinuousMap.dist_le (half_pos hε).le).2 fun a => ?_
      rw [hg₀ a, hg' a]
      by_cases ha : H₀ a ∈ W ∩ (fun x => ‖F x‖) ⁻¹' Iio (ε / 8)
      · have h3 : ‖F (H₀ a)‖ < ε / 8 := ha.2
        have h4 : ‖F (H (H₀ a))‖ < ε / 8 := (homeo_mem hHU ha).2
        have h5 := norm_sub_le (F (H₀ a)) (F (H (H₀ a)))
        rw [dist_eq_norm]
        linarith
      · rw [hHU _ ha, dist_self]
        exact (half_pos hε).le
    linarith

/-- Bing's shrinking argument: if the only large fibre of `F` can be made small, then `A` is a
closed ball. -/
theorem exists_disc (P : Pinch W M F G)
    (hX : ∀ b : X, ∃ e : E → X, IsOpenEmbedding e ∧ range e = {b}ᶜ) (hM : M.Nonempty)
    {A : Set X} (hA : IsClosed A) (hWA : W ⊆ A) (hFA : ContinuousOn F A)
    (h1 : ∀ a ∈ A, a ∉ W → ‖F a‖ = 1)
    (hinj : ∀ a ∈ A, a ∉ W → ∀ b ∈ A, b ∉ W → F a = F b → a = b)
    (hsurj : ∀ y : E, ‖y‖ = 1 → ∃ a ∈ A, a ∉ W ∧ F a = y) :
    ∃ f : A ≃ₜ closedBall (0 : E) 1, ∀ a : A, (a : X) ∉ W ↔ ‖(f a : E)‖ = 1 := by
  haveI : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  haveI : CompleteSpace (closure (family W A F)) :=
    completeSpace_coe_iff_isComplete.2 isClosed_closure.isComplete
  have hne : (⟨A.restrict F, continuousOn_iff_continuous_restrict.1 hFA⟩ : C(A, E)) ∈
      family W A F := ⟨Homeomorph.refl X, fun _ _ => rfl, fun _ => rfl⟩
  haveI : Nonempty (closure (family W A F)) := ⟨⟨_, subset_closure hne⟩⟩
  -- the limit
  have hopen : ∀ n : ℕ, IsOpen ((Subtype.val : closure (family W A F) → C(A, E)) ⁻¹'
      thin E A (1 / ((n : ℝ) + 1))) := fun n =>
    (isOpen_thin A _).preimage continuous_subtype_val
  have hdense : ∀ n : ℕ, Dense ((Subtype.val : closure (family W A F) → C(A, E)) ⁻¹'
      thin E A (1 / ((n : ℝ) + 1))) := by
    intro n
    rw [Metric.dense_iff]
    rintro ⟨g, hg⟩ ε hε
    obtain ⟨g₁, hg₁, h2⟩ := Metric.mem_closure_iff.1 hg (ε / 2) (half_pos hε)
    obtain ⟨g₂, hg₂, h3, h4⟩ := P.exists_near hX hM hWA hFA h1 hinj hg₁ (half_pos hε)
      (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    have h5 : dist g₂ g < ε := by
      have h6 := dist_triangle g g₁ g₂
      rw [dist_comm]
      linarith
    exact ⟨⟨g₂, subset_closure hg₂⟩, h5, h3⟩
  obtain ⟨⟨g, hg⟩, hgn⟩ := (dense_iInter_of_isOpen_nat hopen hdense).nonempty
  have hthin : ∀ n : ℕ, g ∈ thin E A (1 / ((n : ℝ) + 1)) := fun n => mem_iInter.1 hgn n
  have hginj : Function.Injective g := by
    intro a b hab
    by_contra hab'
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hab')
    exact absurd (hthin n a b hab) (not_lt.2 hn.le)
  -- what all maps of the family have in common
  have hev : ∀ a : A, Continuous fun g' : C(A, E) => g' a := fun a =>
    Continuous.eval_const continuous_id a
  have hgW : ∀ a : A, (a : X) ∉ W → g a = F a := by
    intro a ha
    have hs : family W A F ⊆ {g' : C(A, E) | g' a = F a} := by
      rintro g' ⟨H, hH, hg'⟩
      have h2 := hg' a
      rw [hH a ha] at h2
      exact h2
    exact closure_minimal hs (isClosed_eq (hev a) continuous_const) hg
  have hgle : ∀ a : A, ‖g a‖ ≤ 1 := by
    intro a
    have hs : family W A F ⊆ {g' : C(A, E) | ‖g' a‖ ≤ 1} := by
      rintro g' ⟨H, hH, hg'⟩
      have h2 : ‖F (H a)‖ ≤ 1 := by
        by_cases h3 : H a ∈ W
        · exact (P.norm_lt _ h3).le
        · exact (h1 _ (homeo_mem_of_subset hH hWA a.2) h3).le
      rw [← hg' a] at h2
      exact h2
    exact closure_minimal hs (isClosed_le (hev a).norm continuous_const) hg
  have hgonto : ∀ y : E, ‖y‖ ≤ 1 → ∃ a : A, g a = y := by
    intro y hy
    have hcl : IsClosed (range g) := (isCompact_range g.continuous).isClosed
    have h2 : y ∈ closure (range g) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨g', ⟨H, hH, hg'⟩, h3⟩ := Metric.mem_closure_iff.1 hg ε hε
      obtain ⟨a, ha⟩ : ∃ a : A, F (H a) = y := by
        by_cases hy1 : ‖y‖ = 1
        · obtain ⟨a, haA, haW, hay⟩ := hsurj y hy1
          refine ⟨⟨a, haA⟩, ?_⟩
          have h4 : H a = a := hH a haW
          exact (congrArg F h4).trans hay
        · obtain ⟨x, hxW, hxy⟩ : ∃ x ∈ W, F x = y := by
            by_cases hy0 : y = 0
            · obtain ⟨m, hm⟩ := hM
              exact ⟨m, P.subset hm, ((P.zero_iff m (P.subset hm)).2 hm).trans hy0.symm⟩
            · have hy2 : ‖y‖ < 1 := lt_of_le_of_ne hy hy1
              exact ⟨G y, P.memG y hy0 hy2, P.FG y hy0 hy2⟩
          have h4 : H.symm x ∈ W := homeo_mem (fun z hz => symm_eq_self H (hH z hz)) hxW
          exact ⟨⟨H.symm x, hWA h4⟩, (congrArg F (H.apply_symm_apply x)).trans hxy⟩
      refine ⟨g a, mem_range_self a, ?_⟩
      have h4 : g' a = y := (hg' a).trans ha
      have h5 := (ContinuousMap.dist_apply_le_dist (f := g) (g := g') a).trans_lt h3
      rw [h4, dist_comm] at h5
      exact h5
    rw [hcl.closure_eq] at h2
    exact h2
  -- the homeomorphism
  have hmem : ∀ a : A, g a ∈ closedBall (0 : E) 1 := fun a => mem_closedBall_zero_iff.2 (hgle a)
  have hbij : Function.Bijective fun a : A => (⟨g a, hmem a⟩ : closedBall (0 : E) 1) := by
    refine ⟨fun a b hab => hginj (congrArg Subtype.val hab), fun y => ?_⟩
    obtain ⟨a, ha⟩ := hgonto y (mem_closedBall_zero_iff.1 y.2)
    exact ⟨a, Subtype.ext ha⟩
  have hcont : Continuous fun a : A => (⟨g a, hmem a⟩ : closedBall (0 : E) 1) :=
    g.continuous.subtype_mk hmem
  have hcont' : Continuous (Equiv.ofBijective _ hbij) := hcont
  obtain ⟨f, hf⟩ : ∃ f : A ≃ₜ closedBall (0 : E) 1, ∀ a : A, (f a : E) = g a :=
    ⟨hcont'.homeoOfEquivCompactToT2, fun _ => rfl⟩
  refine ⟨f, fun a => ?_⟩
  rw [hf a]
  constructor
  · intro ha
    rw [hgW a ha]
    exact h1 a a.2 ha
  · intro hn haW
    obtain ⟨b, hbA, hbW, hb⟩ := hsurj (g a) hn
    have h2 : g ⟨b, hbA⟩ = g a := (hgW ⟨b, hbA⟩ hbW).trans hb
    have h3 : b = (a : X) := congrArg Subtype.val (hginj h2)
    rw [h3] at hbW
    exact hbW haW

end Pinch

/-! ### One side of a bicollared sphere -/

variable [ProperSpace E] [Nontrivial E]

/-- One side of a bicollared unit sphere of `E` in a compact space in which the complement of every
point is homeomorphic to `E` is a closed ball. -/
theorem side (hX : ∀ b : X, ∃ e : E → X, IsOpenEmbedding e ∧ range e = {b}ᶜ)
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (c : sphere (0 : E) 1 × Ioo (-1 : ℝ) 1 → X) (hc : IsOpenEmbedding c)
    (h0 : A ∩ B = c '' {p | (p.2 : ℝ) = 0})
    (hcA : ∀ p, c p ∈ A ↔ (p.2 : ℝ) ≤ 0) (hcB : ∀ p, c p ∈ B ↔ 0 ≤ (p.2 : ℝ)) :
    ∃ f : A ≃ₜ closedBall (0 : E) 1, ∀ a : A, (a : X) ∈ B ↔ ‖(f a : E)‖ = 1 := by
  classical
  have hs : ∀ p : sphere (0 : E) 1, ‖(p : E)‖ = 1 := fun p => mem_sphere_zero_iff_norm.1 p.2
  have hunit : ∀ y : E, y ≠ 0 → ‖y‖⁻¹ • y ∈ sphere (0 : E) 1 := by
    intro y hy
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
  have hioo : ∀ y : E, y ≠ 0 → ‖y‖ < 1 → ‖y‖ - 1 ∈ Ioo (-1 : ℝ) 1 := by
    intro y hy hy1
    have h1 := norm_pos_iff.2 hy
    exact ⟨by linarith, by linarith⟩
  -- the map to the ball
  obtain ⟨F, hFc, hF0⟩ : ∃ F : X → E, (∀ p, F (c p) = (1 + (p.2 : ℝ)) • (p.1 : E)) ∧
      ∀ x, x ∉ range c → F x = 0 :=
    ⟨Function.extend c (fun p => (1 + (p.2 : ℝ)) • (p.1 : E)) 0,
      fun p => hc.injective.extend_apply _ _ p, fun x hx => Function.extend_apply' _ _ x hx⟩
  have hn : ∀ p, ‖F (c p)‖ = 1 + (p.2 : ℝ) := by
    intro p
    have h1 : (0 : ℝ) ≤ 1 + (p.2 : ℝ) := by linarith [p.2.2.1]
    rw [hFc, norm_smul, hs, mul_one, Real.norm_of_nonneg h1]
  have hWc : ∀ p, c p ∈ Bᶜ ↔ (p.2 : ℝ) < 0 := by
    intro p
    rw [mem_compl_iff, hcB, not_le]
  have hWA : Bᶜ ⊆ A := by
    intro x hx
    have h1 : x ∈ A ∪ B := by
      rw [hAB]
      exact mem_univ x
    exact Or.resolve_right h1 hx
  have hcases : ∀ x ∈ A, x ∉ range c ∨ ∃ p, c p = x ∧ (p.2 : ℝ) ≤ 0 := by
    intro x hx
    by_cases h1 : x ∈ range c
    · obtain ⟨p, rfl⟩ := h1
      exact Or.inr ⟨p, rfl, (hcA p).1 hx⟩
    · exact Or.inl h1
  have hMW : A \ range c ⊆ Bᶜ := by
    intro x hx hxB
    have h1 : x ∈ A ∩ B := ⟨hx.1, hxB⟩
    rw [h0] at h1
    obtain ⟨p, -, hp⟩ := h1
    exact hx.2 ⟨p, hp⟩
  have hFA : ContinuousOn F A := by
    intro x _
    by_cases hxc : x ∈ range c
    · obtain ⟨p, rfl⟩ := hxc
      refine ContinuousAt.continuousWithinAt (hc.continuousAt_iff.1 ?_)
      have h1 : Continuous fun p : sphere (0 : E) 1 × Ioo (-1 : ℝ) 1 =>
          (1 + (p.2 : ℝ)) • (p.1 : E) := by fun_prop
      have h2 : (fun p : sphere (0 : E) 1 × Ioo (-1 : ℝ) 1 => (1 + (p.2 : ℝ)) • (p.1 : E)) =
          F ∘ c := funext fun q => (hFc q).symm
      rw [← h2]
      exact h1.continuousAt
    · refine Metric.tendsto_nhds.2 fun ε hε => ?_
      have hε1 : 0 < min ε 1 := lt_min hε one_pos
      have hT : IsCompact (Subtype.val ⁻¹' Icc (min ε 1 - 1) 0 : Set (Ioo (-1 : ℝ) 1)) := by
        refine IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc ?_
        intro t ht
        exact ⟨⟨t, by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
      have hK := ((isCompact_univ (X := sphere (0 : E) 1)).prod hT).image hc.continuous
      have hxK : x ∈ (c '' ((univ : Set (sphere (0 : E) 1)) ×ˢ
          (Subtype.val ⁻¹' Icc (min ε 1 - 1) 0 : Set (Ioo (-1 : ℝ) 1))))ᶜ := by
        rintro ⟨p, -, hp⟩
        exact hxc ⟨p, hp⟩
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hxK)] with y hyA hyK
      rw [hF0 x hxc, dist_zero_right]
      rcases hcases y hyA with h1 | ⟨p, rfl, h1⟩
      · rw [hF0 y h1, norm_zero]
        exact hε
      · rw [hn p]
        by_contra h2
        have h3 : min ε 1 - 1 ≤ (p.2 : ℝ) := by
          have h4 := min_le_left ε 1
          linarith [not_lt.1 h2]
        exact hyK ⟨p, ⟨mem_univ _, h3, h1⟩, rfl⟩
  -- the collar does not fill the side
  have hM : (A \ range c).Nonempty := by
    by_contra hempty
    have hall : ∀ x ∈ A, ∃ p, c p = x ∧ (p.2 : ℝ) ≤ 0 := fun x hx =>
      (hcases x hx).resolve_left fun h => hempty ⟨x, hx, h⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hA0 : A.Nonempty :=
      ⟨c (⟨_, hunit v hv⟩, ⟨0, by norm_num, by norm_num⟩), (hcA _).2 (le_refl (0 : ℝ))⟩
    obtain ⟨a, haA, hmin⟩ := hA.isCompact.exists_isMinOn hA0 hFA.norm
    obtain ⟨p, rfl, hp⟩ := hall a haA
    have hp1 : -1 < (p.2 : ℝ) := p.2.2.1
    obtain ⟨q, hq⟩ : ∃ q : sphere (0 : E) 1 × Ioo (-1 : ℝ) 1, (q.2 : ℝ) = ((p.2 : ℝ) - 1) / 2 :=
      ⟨(p.1, ⟨((p.2 : ℝ) - 1) / 2, by linarith, by linarith⟩), rfl⟩
    have hqA : c q ∈ A := by
      rw [hcA, hq]
      linarith
    have h2 : ‖F (c p)‖ ≤ ‖F (c q)‖ := isMinOn_iff.1 hmin _ hqA
    rw [hn, hn, hq] at h2
    linarith
  -- the inverse map
  obtain ⟨G, hG⟩ : ∃ G : E → X, ∀ (y : E) (h1 : ‖y‖⁻¹ • y ∈ sphere (0 : E) 1)
      (h2 : ‖y‖ - 1 ∈ Ioo (-1 : ℝ) 1), G y = c (⟨‖y‖⁻¹ • y, h1⟩, ⟨‖y‖ - 1, h2⟩) :=
    ⟨fun y => if h : ‖y‖⁻¹ • y ∈ sphere (0 : E) 1 ∧ ‖y‖ - 1 ∈ Ioo (-1 : ℝ) 1 then
        c (⟨‖y‖⁻¹ • y, h.1⟩, ⟨‖y‖ - 1, h.2⟩) else hM.some,
      fun y h1 h2 => dif_pos ⟨h1, h2⟩⟩
  have hGO : ContinuousOn G {y : E | y ≠ 0 ∧ ‖y‖ < 1} := by
    rw [continuousOn_iff_continuous_restrict]
    have h1 : Continuous fun y : {y : E | y ≠ 0 ∧ ‖y‖ < 1} => ‖(y : E)‖ :=
      continuous_subtype_val.norm
    have h2 := h1.inv₀ fun y => norm_ne_zero_iff.2 y.2.1
    have h3 : Continuous fun y : {y : E | y ≠ 0 ∧ ‖y‖ < 1} => ‖(y : E)‖⁻¹ := h2
    have h4 := h3.smul continuous_subtype_val
    have h5 : Continuous fun y : {y : E | y ≠ 0 ∧ ‖y‖ < 1} => ‖(y : E)‖⁻¹ • (y : E) := h4
    have h6 : Continuous fun y : {y : E | y ≠ 0 ∧ ‖y‖ < 1} => ‖(y : E)‖ - 1 :=
      h1.sub continuous_const
    have h7 : Continuous fun y : {y : E | y ≠ 0 ∧ ‖y‖ < 1} =>
        (⟨‖(y : E)‖⁻¹ • (y : E), hunit y y.2.1⟩ : sphere (0 : E) 1) :=
      h5.subtype_mk fun y => hunit y y.2.1
    have h8 : Continuous fun y : {y : E | y ≠ 0 ∧ ‖y‖ < 1} =>
        (⟨‖(y : E)‖ - 1, hioo y y.2.1 y.2.2⟩ : Ioo (-1 : ℝ) 1) :=
      h6.subtype_mk fun y => hioo y y.2.1 y.2.2
    have h9 := hc.continuous.comp (h7.prodMk h8)
    exact h9.congr fun y => (hG y (hunit y y.2.1) (hioo y y.2.1 y.2.2)).symm
  have hO : IsOpen {y : E | y ≠ 0 ∧ ‖y‖ < 1} := by
    have h1 : IsOpen {y : E | y ≠ 0} := isOpen_ne
    have h2 : IsOpen {y : E | ‖y‖ < 1} := isOpen_lt continuous_norm continuous_const
    have h3 := h1.inter h2
    exact h3
  have P : Pinch Bᶜ (A \ range c) F G := by
    refine
      { isOpen := hB.isOpen_compl
        subset := hMW
        contF := hFA.mono hWA
        contG := fun y hy hy1 => hGO.continuousAt (hO.mem_nhds ⟨hy, hy1⟩)
        norm_lt := ?_
        zero_iff := ?_
        memG := ?_
        FG := ?_
        GF := ?_
        closed := ?_ }
    · intro x hx
      rcases hcases x (hWA hx) with h1 | ⟨p, rfl, -⟩
      · rw [hF0 x h1, norm_zero]
        exact one_pos
      · rw [hn p]
        linarith [(hWc p).1 hx]
    · intro x hx
      constructor
      · intro h1
        refine ⟨hWA hx, ?_⟩
        rintro ⟨p, rfl⟩
        have h2 := hn p
        rw [h1, norm_zero] at h2
        linarith [p.2.2.1]
      · intro h1
        exact hF0 x h1.2
    · intro y hy hy1
      have h1 : ‖y‖ - 1 < 0 := by linarith
      rw [hG y (hunit y hy) (hioo y hy hy1), hWc]
      exact h1
    · intro y hy hy1
      have h1 : (1 + (‖y‖ - 1)) • (‖y‖⁻¹ • y) = y := by
        rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]
      rw [hG y (hunit y hy) (hioo y hy hy1), hFc]
      exact h1
    · intro x hx hxM
      rcases hcases x (hWA hx) with h1 | ⟨p, rfl, -⟩
      · exact (hxM ⟨hWA hx, h1⟩).elim
      · have hp := (hWc p).1 hx
        have hpos : 0 < 1 + (p.2 : ℝ) := by linarith [p.2.2.1]
        have h2 : F (c p) ≠ 0 := by
          intro h3
          have h4 := hn p
          rw [h3, norm_zero] at h4
          linarith
        have h3 : ‖F (c p)‖ < 1 := by
          rw [hn p]
          linarith
        have h4 : ‖F (c p)‖⁻¹ • F (c p) = (p.1 : E) := by
          rw [hn p, hFc p, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
        have h5 : ‖F (c p)‖ - 1 = (p.2 : ℝ) := by
          rw [hn p]
          ring
        rw [hG _ (hunit _ h2) (hioo _ h2 h3)]
        exact congrArg c (Prod.ext (Subtype.ext h4) (Subtype.ext h5))
    · intro r hr0 hr1
      have h1 : IsOpen {p : sphere (0 : E) 1 × Ioo (-1 : ℝ) 1 | r - 1 < (p.2 : ℝ)} :=
        isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
      have h2 : {x | x ∈ Bᶜ ∧ ‖F x‖ ≤ r} = A ∩ (c '' {p | r - 1 < (p.2 : ℝ)})ᶜ := by
        ext x
        constructor
        · rintro ⟨hx, hxr⟩
          refine ⟨hWA hx, ?_⟩
          rintro ⟨p, hp, rfl⟩
          have hp' : r - 1 < (p.2 : ℝ) := hp
          rw [hn p] at hxr
          linarith
        · rintro ⟨hx, hxr⟩
          rcases hcases x hx with h3 | ⟨p, rfl, -⟩
          · refine ⟨hMW ⟨hx, h3⟩, ?_⟩
            rw [hF0 x h3, norm_zero]
            exact hr0
          · have h4 : (p.2 : ℝ) ≤ r - 1 := not_lt.1 fun h5 => hxr ⟨p, h5, rfl⟩
            refine ⟨(hWc p).2 (by linarith), ?_⟩
            rw [hn p]
            linarith
      rw [h2]
      exact hA.inter (hc.isOpenMap _ h1).isClosed_compl
  -- the points of the sphere
  have hbd : ∀ a ∈ A, a ∉ Bᶜ → ∃ p, c p = a ∧ (p.2 : ℝ) = 0 := by
    intro a ha haB
    have h1 : a ∈ A ∩ B := ⟨ha, not_notMem.1 haB⟩
    rw [h0] at h1
    obtain ⟨p, hp, hpa⟩ := h1
    exact ⟨p, hpa, hp⟩
  have h1 : ∀ a ∈ A, a ∉ Bᶜ → ‖F a‖ = 1 := by
    intro a ha haB
    obtain ⟨p, rfl, hp⟩ := hbd a ha haB
    rw [hn p, hp, add_zero]
  have h2 : ∀ a ∈ A, a ∉ Bᶜ → ∀ b ∈ A, b ∉ Bᶜ → F a = F b → a = b := by
    intro a ha haB b hb hbB hab
    obtain ⟨p, rfl, hp⟩ := hbd a ha haB
    obtain ⟨q, rfl, hq⟩ := hbd b hb hbB
    have h3 : F (c p) = (p.1 : E) := by rw [hFc, hp, add_zero, one_smul]
    have h4 : F (c q) = (q.1 : E) := by rw [hFc, hq, add_zero, one_smul]
    exact congrArg c (Prod.ext (Subtype.ext (h3.symm.trans (hab.trans h4)))
      (Subtype.ext (hp.trans hq.symm)))
  have h3 : ∀ y : E, ‖y‖ = 1 → ∃ a ∈ A, a ∉ Bᶜ ∧ F a = y := by
    intro y hy
    obtain ⟨p, hp1, hp2⟩ : ∃ p : sphere (0 : E) 1 × Ioo (-1 : ℝ) 1,
        (p.1 : E) = y ∧ (p.2 : ℝ) = 0 :=
      ⟨(⟨y, mem_sphere_zero_iff_norm.2 hy⟩, ⟨0, by norm_num, by norm_num⟩), rfl, rfl⟩
    refine ⟨c p, (hcA p).2 hp2.le, fun h => ?_, ?_⟩
    · have h4 := (hWc p).1 h
      rw [hp2] at h4
      exact lt_irrefl _ h4
    · rw [hFc, hp1, hp2, add_zero, one_smul]
  obtain ⟨f, hf⟩ := P.exists_disc hX hM hA hWA hFA h1 h2 h3
  refine ⟨f, fun a => ?_⟩
  have h4 := hf a
  rw [mem_compl_iff, not_not] at h4
  exact h4

end Pinch

/-! ### The theorem -/

/-- The complement of a point in a sphere is a Euclidean space. -/
theorem sphere_charts (n : ℕ) (b : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    ∃ e : EuclideanSpace ℝ (Fin (n + 1)) → sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      IsOpenEmbedding e ∧ range e = {b}ᶜ := by
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = n + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hs : (stereographic' (n + 1) b).symm.source = univ := by
    rw [OpenPartialHomeomorph.symm_source, stereographic'_target]
  refine ⟨(stereographic' (n + 1) b).symm,
    (stereographic' (n + 1) b).symm.to_isOpenEmbedding hs, ?_⟩
  have h := (stereographic' (n + 1) b).symm.image_source_eq_target
  rw [hs, image_univ, OpenPartialHomeomorph.symm_target, stereographic'_source] at h
  exact h

/-- The homeomorphism which exchanges the two ends of a collar. -/
theorem exists_flip (S : Type*) [TopologicalSpace S] :
    ∃ σ : (S × Ioo (-1 : ℝ) 1) ≃ₜ (S × Ioo (-1 : ℝ) 1),
      ∀ p, (σ p).1 = p.1 ∧ ((σ p).2 : ℝ) = -(p.2 : ℝ) := by
  have hmem : ∀ t : Ioo (-1 : ℝ) 1, -(t : ℝ) ∈ Ioo (-1 : ℝ) 1 := fun t =>
    ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
  have h1 : Continuous fun p : S × Ioo (-1 : ℝ) 1 => -(p.2 : ℝ) :=
    (continuous_subtype_val.comp continuous_snd).neg
  have h2 : Continuous fun p : S × Ioo (-1 : ℝ) 1 =>
      ((p.1, ⟨-(p.2 : ℝ), hmem p.2⟩) : S × Ioo (-1 : ℝ) 1) :=
    continuous_fst.prodMk (h1.subtype_mk fun p => hmem p.2)
  exact ⟨{ toFun := fun p => (p.1, ⟨-(p.2 : ℝ), hmem p.2⟩)
           invFun := fun p => (p.1, ⟨-(p.2 : ℝ), hmem p.2⟩)
           left_inv := fun p => Prod.ext rfl (Subtype.ext (neg_neg (p.2 : ℝ)))
           right_inv := fun p => Prod.ext rfl (Subtype.ext (neg_neg (p.2 : ℝ)))
           continuous_toFun := h2
           continuous_invFun := h2 }, fun _ => ⟨rfl, rfl⟩⟩

/-- **The generalized Schoenflies theorem** (M. Brown). Let the sphere of dimension `n + 1` be the
union of two closed sets `A` and `B` whose intersection is a sphere of dimension `n` with a
bicollar `c`, with the part `t ≤ 0` of the collar in `A` and the part `0 ≤ t` in `B`. Then `A` and
`B` are closed balls, with the intersection as their boundary. -/
theorem schoenflies {n : ℕ} {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (c : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Ioo (-1 : ℝ) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) (hc : IsOpenEmbedding c)
    (h0 : A ∩ B = c '' {p | (p.2 : ℝ) = 0})
    (hcA : ∀ p, c p ∈ A ↔ (p.2 : ℝ) ≤ 0) (hcB : ∀ p, c p ∈ B ↔ 0 ≤ (p.2 : ℝ)) :
    (∃ f : A ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∀ a : A, (a : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) ∈ B ↔
        ‖(f a : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1) ∧
    (∃ f : B ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∀ b : B, (b : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) ∈ A ↔
        ‖(f b : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1) := by
  haveI : Nontrivial (EuclideanSpace ℝ (Fin (n + 1))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by
      rw [finrank_euclideanSpace_fin]
      exact Nat.succ_pos n)
  refine ⟨side (sphere_charts n) hA hB hAB c hc h0 hcA hcB, ?_⟩
  obtain ⟨σ, hσ⟩ := exists_flip (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hσ0 : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Ioo (-1 : ℝ) 1,
      (p.2 : ℝ) = 0 → σ p = p := by
    intro p hp
    have h1 : ((σ p).2 : ℝ) = p.2 := by rw [(hσ p).2, hp, neg_zero]
    exact Prod.ext (hσ p).1 (Subtype.ext h1)
  refine side (sphere_charts n) hB hA ((union_comm B A).trans hAB) (c ∘ σ)
    (hc.comp σ.isOpenEmbedding) ?_ (fun p => ?_) fun p => ?_
  · rw [inter_comm, h0]
    exact image_congr fun p hp => (congrArg c (hσ0 p hp)).symm
  · rw [Function.comp_apply, hcB, (hσ p).2, neg_nonneg]
  · rw [Function.comp_apply, hcA, (hσ p).2, neg_nonpos]

end Brown
