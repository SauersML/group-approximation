import Mathlib

/-!
# Moving a point of a surface by homeomorphisms with compact support

`X` is a Hausdorff space with charts in the complex plane.

* `compactSupport X`: the normal subgroup of homeomorphisms that are the identity outside a compact set.
* `exists_local_push`: near every point there are homeomorphisms `w a b` with a common compact support that
  move `a` to `b`, are the identity for `a = b`, and depend continuously on `a`, `b` and the point.
* `exists_compactSupport_apply_eq`: if `X` is connected, they act transitively.
* `exists_push_along_path`: for a path `γ` there is an isotopy `u` with compact support, `u 0 = 1` and
  `u t (γ t) = γ 0`.
-/

namespace GroupApproximation.LochNess

open Set Metric Topology

/-! ### The plane -/

/-- Moves `x₀` by `r • v` and is the identity outside the disc of radius `r` around `x₀`. -/
noncomputable def pushFun (r : ℝ) (x₀ v x : ℂ) : ℂ := x + (max (r - ‖x - x₀‖) 0 : ℝ) • v

theorem pushFun_self {r : ℝ} (hr : 0 ≤ r) (x₀ v : ℂ) : pushFun r x₀ v x₀ = x₀ + r • v := by
  unfold pushFun
  rw [sub_self, norm_zero, sub_zero, max_eq_left hr]

theorem pushFun_outside {r : ℝ} {x₀ x : ℂ} (v : ℂ) (h : r ≤ ‖x - x₀‖) : pushFun r x₀ v x = x := by
  unfold pushFun
  rw [max_eq_right (by linarith), zero_smul, add_zero]

theorem pushFun_zero (r : ℝ) (x₀ x : ℂ) : pushFun r x₀ 0 x = x := by
  unfold pushFun
  rw [smul_zero, add_zero]

theorem continuous_pushFun (r : ℝ) :
    Continuous fun p : ℂ × ℂ × ℂ => pushFun r p.1 p.2.1 p.2.2 := by
  unfold pushFun
  fun_prop

theorem pushFun_approx (r : ℝ) (x₀ v : ℂ) :
    ApproximatesLinearOn (pushFun r x₀ v)
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ ‖v‖₊ := by
  intro x _ y _
  have e : pushFun r x₀ v x - pushFun r x₀ v y -
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (x - y) =
      (max (r - ‖x - x₀‖) 0 - max (r - ‖y - x₀‖) 0 : ℝ) • v := by
    change pushFun r x₀ v x - pushFun r x₀ v y - (x - y) = _
    unfold pushFun
    rw [sub_smul]
    abel
  rw [e, norm_smul, Real.norm_eq_abs, coe_nnnorm, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg v)
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have h := abs_norm_sub_norm_le (y - x₀) (x - x₀)
  rw [show r - ‖x - x₀‖ - (r - ‖y - x₀‖) = ‖y - x₀‖ - ‖x - x₀‖ by ring]
  refine h.trans (le_of_eq ?_)
  rw [show y - x₀ - (x - x₀) = -(x - y) by ring, norm_neg]

/-- `pushFun` as a homeomorphism of the plane. -/
noncomputable def push (r : ℝ) (x₀ v : ℂ) (hv : ‖v‖ < 1) : ℂ ≃ₜ ℂ :=
  (pushFun_approx r x₀ v).toHomeomorph _ (Or.inr (by
    have h : ‖(((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ).symm : ℂ ≃L[ℝ] ℂ) :
        ℂ →L[ℝ] ℂ)‖₊ = 1 := by
      apply NNReal.eq
      exact ContinuousLinearMap.norm_id
    rw [h, inv_one]
    exact_mod_cast hv))

theorem push_apply (r : ℝ) (x₀ v : ℂ) (hv : ‖v‖ < 1) (x : ℂ) :
    push r x₀ v hv x = pushFun r x₀ v x := rfl

/-- Near `c` there are homeomorphisms `w a b` of the plane that move `a` to `b`, are the identity outside
a disc and for `a = b`, and depend continuously on `a` and `b`. -/
theorem exists_plane_push (c : ℂ) {r : ℝ} (hr : 0 < r) : ∃ w : ℂ → ℂ → (ℂ ≃ₜ ℂ),
    (∀ a ∈ ball c r, ∀ b ∈ ball c r, w a b a = b) ∧ (∀ a ∈ ball c r, w a a = 1) ∧
    (∀ a ∈ ball c r, ∀ b ∈ ball c r, ∀ x, x ∉ closedBall c (3 * r) → w a b x = x) ∧
    ContinuousOn (fun p : (ℂ × ℂ) × ℂ => w p.1.1 p.1.2 p.2) ((ball c r ×ˢ ball c r) ×ˢ univ) := by
  have h2 : 0 < 2 * r := by positivity
  have hv : ∀ a ∈ ball c r, ∀ b ∈ ball c r, ‖((2 * r)⁻¹ : ℝ) • (b - a)‖ < 1 := by
    intro a ha b hb
    have h1 : ‖b - a‖ < 2 * r := by
      rw [← dist_eq_norm]
      have t := dist_triangle_right b a c
      have t1 : dist a c < r := ha
      have t2 : dist b c < r := hb
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h2), inv_mul_lt_iff₀ h2, mul_one]
    exact h1
  have h : ∀ a b : ℂ, ∃ w : ℂ ≃ₜ ℂ, a ∈ ball c r → b ∈ ball c r →
      ∀ x, w x = pushFun (2 * r) a (((2 * r)⁻¹ : ℝ) • (b - a)) x := by
    intro a b
    by_cases h : a ∈ ball c r ∧ b ∈ ball c r
    · exact ⟨push (2 * r) a _ (hv a h.1 b h.2), fun _ _ x => push_apply _ _ _ _ x⟩
    · exact ⟨1, fun ha hb => absurd ⟨ha, hb⟩ h⟩
  choose w hw using h
  refine ⟨w, fun a ha b hb => ?_, fun a ha => ?_, fun a ha b hb x hx => ?_, ?_⟩
  · rw [hw a b ha hb, pushFun_self h2.le, smul_smul, mul_inv_cancel₀ h2.ne', one_smul]
    ring
  · refine Homeomorph.ext fun x => ?_
    rw [hw a a ha ha, sub_self, smul_zero, pushFun_zero]
    rfl
  · rw [hw a b ha hb]
    apply pushFun_outside
    have h3 : 3 * r < dist x c := not_le.1 hx
    have h4 : dist a c < r := ha
    have t := dist_triangle x a c
    rw [← dist_eq_norm]
    linarith
  · have h5 : Continuous fun p : (ℂ × ℂ) × ℂ =>
        pushFun (2 * r) p.1.1 (((2 * r)⁻¹ : ℝ) • (p.1.2 - p.1.1)) p.2 :=
      (continuous_pushFun (2 * r)).comp
        (f := fun p : (ℂ × ℂ) × ℂ => (p.1.1, ((2 * r)⁻¹ : ℝ) • (p.1.2 - p.1.1), p.2)) (by fun_prop)
    exact h5.continuousOn.congr fun p hp => hw _ _ hp.1.1 hp.1.2 _

/-! ### Extension by the identity -/

section Extend

variable {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ)

open Classical in
/-- A map of the plane, transported by a chart and extended by the identity. -/
noncomputable def extFun (f : ℂ → ℂ) (x : X) : X := if x ∈ e.source then e.symm (f (e x)) else x

theorem mem_iff_of_fix {K : Set ℂ} (f : ℂ ≃ₜ ℂ) (hf : ∀ x, x ∉ K → f x = x) (x : ℂ) :
    f x ∈ K ↔ x ∈ K := by
  constructor
  · intro h
    by_contra hx
    rw [hf x hx] at h
    exact hx h
  · intro h
    by_contra hx
    have := f.injective (hf (f x) hx)
    rw [this] at hx
    exact hx h

theorem mapsTo_target {K : Set ℂ} (hK : K ⊆ e.target) (f : ℂ ≃ₜ ℂ) (hf : ∀ x, x ∉ K → f x = x)
    {x : ℂ} (hx : x ∈ e.target) : f x ∈ e.target := by
  by_cases h : x ∈ K
  · exact hK ((mem_iff_of_fix f hf x).2 h)
  · rw [hf x h]
    exact hx

theorem extFun_leftInverse {K : Set ℂ} (hK : K ⊆ e.target) (f : ℂ ≃ₜ ℂ)
    (hf : ∀ x, x ∉ K → f x = x) (x : X) : extFun e f.symm (extFun e f x) = x := by
  unfold extFun
  by_cases hx : x ∈ e.source
  · have h1 := mapsTo_target e hK f hf (e.map_source hx)
    rw [if_pos hx, if_pos (e.map_target h1), e.right_inv h1, f.symm_apply_apply, e.left_inv hx]
  · rw [if_neg hx, if_neg hx]

theorem extFun_outside {K : Set ℂ} {f : ℂ → ℂ} (hf : ∀ x, x ∉ K → f x = x) {x : X}
    (hx : x ∉ e.symm '' K) : extFun e f x = x := by
  unfold extFun
  by_cases h : x ∈ e.source
  · rw [if_pos h, hf (e x) fun hk => hx ⟨e x, hk, e.left_inv h⟩, e.left_inv h]
  · rw [if_neg h]

/-- Continuity, also in a parameter. -/
theorem continuousOn_extFun [T2Space X] {Y : Type*} [TopologicalSpace Y] {S : Set Y} {K : Set ℂ}
    (hKc : IsCompact K) (hK : K ⊆ e.target) {g : Y → ℂ → ℂ}
    (hg : ContinuousOn (fun p : Y × ℂ => g p.1 p.2) (S ×ˢ univ))
    (hfix : ∀ y ∈ S, ∀ x, x ∉ K → g y x = x)
    (hmap : ∀ y ∈ S, ∀ x ∈ e.target, g y x ∈ e.target) :
    ContinuousOn (fun p : Y × X => extFun e (g p.1) p.2) (S ×ˢ univ) := by
  rintro ⟨y, x⟩ ⟨hy, -⟩
  by_cases hx : x ∈ e.source
  · have c1 : ContinuousWithinAt (fun p : Y × X => (p.1, e p.2)) (S ×ˢ univ) (y, x) :=
      continuousWithinAt_fst.prodMk
        (ContinuousAt.comp_continuousWithinAt (f := fun p : Y × X => p.2) (e.continuousAt hx)
          continuousWithinAt_snd)
    have c2 : ContinuousWithinAt (fun p : Y × ℂ => g p.1 p.2) (S ×ˢ univ) (y, e x) :=
      hg (y, e x) ⟨hy, mem_univ _⟩
    have c3 : ContinuousWithinAt (fun p : Y × X => g p.1 (e p.2)) (S ×ˢ univ) (y, x) :=
      ContinuousWithinAt.comp (f := fun p : Y × X => (p.1, e p.2)) (x := (y, x))
        (g := fun p : Y × ℂ => g p.1 p.2) (t := S ×ˢ univ) c2 c1
        fun p (hp : p ∈ S ×ˢ (univ : Set X)) => ⟨hp.1, mem_univ _⟩
    have c4 : ContinuousWithinAt (fun p : Y × X => e.symm (g p.1 (e p.2))) (S ×ˢ univ) (y, x) :=
      ContinuousAt.comp_continuousWithinAt (f := fun p : Y × X => g p.1 (e p.2))
        (e.continuousAt_symm (hmap y hy _ (e.map_source hx))) c3
    refine c4.congr_of_eventuallyEq ?_ (if_pos hx)
    have h1 : ∀ᶠ p : Y × X in 𝓝[S ×ˢ univ] (y, x), p.2 ∈ e.source :=
      mem_nhdsWithin_of_mem_nhds
        (continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx))
    filter_upwards [h1] with p hp
    exact if_pos hp
  · have hc : IsClosed (e.symm '' K) :=
      (hKc.image_of_continuousOn (e.continuousOn_symm.mono hK)).isClosed
    have hxK : x ∉ e.symm '' K := by
      rintro ⟨k, hk, rfl⟩
      exact hx (e.map_target (hK hk))
    have c1 : ContinuousWithinAt (fun p : Y × X => p.2) (S ×ˢ univ) (y, x) :=
      continuousWithinAt_snd
    refine c1.congr_of_eventuallyEq ?_ (extFun_outside e (hfix y hy) hxK)
    have h1 : ∀ᶠ p : Y × X in 𝓝[S ×ˢ univ] (y, x), p.2 ∈ (e.symm '' K)ᶜ :=
      mem_nhdsWithin_of_mem_nhds
        (continuous_snd.continuousAt.preimage_mem_nhds (hc.isOpen_compl.mem_nhds hxK))
    filter_upwards [h1, self_mem_nhdsWithin] with p hp hp'
    exact extFun_outside e (hfix p.1 hp'.1) hp

theorem continuous_extFun [T2Space X] {K : Set ℂ} (hKc : IsCompact K) (hK : K ⊆ e.target)
    (f : ℂ ≃ₜ ℂ) (hf : ∀ x, x ∉ K → f x = x) : Continuous (extFun e f) := by
  have h := continuousOn_extFun (Y := Unit) (S := univ) e hKc hK (g := fun _ => f)
    (f.continuous.comp continuous_snd).continuousOn (fun _ _ => hf)
    (fun _ _ _ hx => mapsTo_target e hK f hf hx)
  rw [univ_prod_univ] at h
  have h1 : Continuous fun p : Unit × X => extFun e f p.2 :=
    continuous_iff_continuousAt.2 fun p => (h p (mem_univ p)).continuousAt Filter.univ_mem
  exact h1.comp (continuous_const.prodMk continuous_id : Continuous fun x : X => ((), x))

/-- The extension by the identity as a homeomorphism. -/
noncomputable def extHomeo [T2Space X] {K : Set ℂ} (hKc : IsCompact K) (hK : K ⊆ e.target)
    (f : ℂ ≃ₜ ℂ) (hf : ∀ x, x ∉ K → f x = x) : X ≃ₜ X where
  toFun := extFun e f
  invFun := extFun e f.symm
  left_inv := extFun_leftInverse e hK f hf
  right_inv := by
    have hf' : ∀ x, x ∉ K → f.symm x = x := fun x hx => by
      rw [Homeomorph.symm_apply_eq, hf x hx]
    exact extFun_leftInverse e hK f.symm hf'
  continuous_toFun := continuous_extFun e hKc hK f hf
  continuous_invFun := by
    have hf' : ∀ x, x ∉ K → f.symm x = x := fun x hx => by
      rw [Homeomorph.symm_apply_eq, hf x hx]
    exact continuous_extFun e hKc hK f.symm hf'

end Extend

/-! ### Surfaces -/

section Surface

variable (X : Type*) [TopologicalSpace X]

/-- The homeomorphisms that are the identity outside a compact set. -/
def compactSupport : Subgroup (X ≃ₜ X) where
  carrier := {h | ∃ K : Set X, IsCompact K ∧ ∀ x, x ∉ K → h x = x}
  one_mem' := ⟨∅, isCompact_empty, fun _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨K, hK, hg⟩ ⟨K', hK', hh⟩
    refine ⟨K ∪ K', hK.union hK', fun x hx => ?_⟩
    change g (h x) = x
    rw [hh x fun hx' => hx (Or.inr hx'), hg x fun hx' => hx (Or.inl hx')]
  inv_mem' := by
    rintro g ⟨K, hK, hg⟩
    refine ⟨K, hK, fun x hx => ?_⟩
    change g.symm x = x
    rw [Homeomorph.symm_apply_eq, hg x hx]

instance : (compactSupport X).Normal where
  conj_mem := by
    rintro h ⟨K, hK, hh⟩ g
    refine ⟨g '' K, hK.image g.continuous, fun x hx => ?_⟩
    change g (h (g.symm x)) = x
    rw [hh (g.symm x) fun hx' => hx ⟨g.symm x, hx', g.apply_symm_apply x⟩, g.apply_symm_apply]

variable {X} [T2Space X] [ChartedSpace ℂ X]

theorem exists_local_push (q : X) : ∃ U : Set X, IsOpen U ∧ q ∈ U ∧ ∃ w : X → X → (X ≃ₜ X),
    (∀ a ∈ U, ∀ b ∈ U, w a b a = b) ∧ (∀ a ∈ U, w a a = 1) ∧
    (∀ a ∈ U, ∀ b ∈ U, w a b ∈ compactSupport X) ∧
    ContinuousOn (fun p : (X × X) × X => w p.1.1 p.1.2 p.2) ((U ×ˢ U) ×ˢ univ) := by
  obtain ⟨e, hq⟩ : ∃ e : OpenPartialHomeomorph X ℂ, q ∈ e.source :=
    ⟨chartAt ℂ q, mem_chart_source ℂ q⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target (e q) (e.map_source hq)
  obtain ⟨r, hr, hK⟩ : ∃ r : ℝ, 0 < r ∧ closedBall (e q) (3 * r) ⊆ e.target :=
    ⟨ε / 4, by positivity, (closedBall_subset_ball (by linarith)).trans hball⟩
  have hKc : IsCompact (closedBall (e q) (3 * r)) := isCompact_closedBall _ _
  obtain ⟨W, W1, W2, W3, W4⟩ := exists_plane_push (e q) hr
  obtain ⟨U, hUo, hqU, hUs, hUb⟩ : ∃ U : Set X, IsOpen U ∧ q ∈ U ∧ (∀ a ∈ U, a ∈ e.source) ∧
      ∀ a ∈ U, e a ∈ ball (e q) r :=
    ⟨e.source ∩ e ⁻¹' ball (e q) r, e.isOpen_inter_preimage isOpen_ball, ⟨hq, mem_ball_self hr⟩,
      fun _ ha => ha.1, fun _ ha => ha.2⟩
  have h : ∀ a b : X, ∃ w : X ≃ₜ X, a ∈ U → b ∈ U → ∀ x, w x = extFun e (W (e a) (e b)) x := by
    intro a b
    by_cases h : a ∈ U ∧ b ∈ U
    · exact ⟨extHomeo e hKc hK (W (e a) (e b)) (W3 _ (hUb a h.1) _ (hUb b h.2)), fun _ _ _ => rfl⟩
    · exact ⟨1, fun ha hb => absurd ⟨ha, hb⟩ h⟩
  choose w hw using h
  refine ⟨U, hUo, hqU, w, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    rw [hw a b ha hb]
    unfold extFun
    rw [if_pos (hUs a ha), W1 _ (hUb a ha) _ (hUb b hb), e.left_inv (hUs b hb)]
  · intro a ha
    refine Homeomorph.ext fun x => ?_
    rw [hw a a ha ha, W2 _ (hUb a ha)]
    change extFun e (⇑(1 : ℂ ≃ₜ ℂ)) x = x
    by_cases hx : x ∈ e.source
    · exact (if_pos hx).trans (e.left_inv hx)
    · exact if_neg hx
  · intro a ha b hb
    refine ⟨e.symm '' closedBall (e q) (3 * r),
      hKc.image_of_continuousOn (e.continuousOn_symm.mono hK), fun x hx => ?_⟩
    rw [hw a b ha hb]
    exact extFun_outside e (W3 _ (hUb a ha) _ (hUb b hb)) hx
  · have hc : ContinuousOn (fun p : (X × X) × ℂ => W (e p.1.1) (e p.1.2) p.2)
        ((U ×ˢ U) ×ˢ univ) := by
      have c1 : ContinuousOn (fun p : (X × X) × ℂ => e p.1.1) ((U ×ˢ U) ×ˢ univ) :=
        e.continuousOn.comp (f := fun p : (X × X) × ℂ => p.1.1)
          (continuous_fst.comp continuous_fst).continuousOn fun p hp => hUs _ hp.1.1
      have c2 : ContinuousOn (fun p : (X × X) × ℂ => e p.1.2) ((U ×ˢ U) ×ˢ univ) :=
        e.continuousOn.comp (f := fun p : (X × X) × ℂ => p.1.2)
          (continuous_snd.comp continuous_fst).continuousOn fun p hp => hUs _ hp.1.2
      exact W4.comp (f := fun p : (X × X) × ℂ => ((e p.1.1, e p.1.2), p.2))
        ((c1.prodMk c2).prodMk continuous_snd.continuousOn)
        fun p hp => ⟨⟨hUb _ hp.1.1, hUb _ hp.1.2⟩, mem_univ _⟩
    have h := continuousOn_extFun (Y := X × X) (S := U ×ˢ U) e hKc hK
      (g := fun p => W (e p.1) (e p.2)) hc
      (fun p hp => W3 _ (hUb _ hp.1) _ (hUb _ hp.2))
      (fun p hp x hx => mapsTo_target e hK (W (e p.1) (e p.2))
        (W3 _ (hUb _ hp.1) _ (hUb _ hp.2)) hx)
    exact h.congr fun p hp => hw _ _ hp.1.1 hp.1.2 _

/-- On a connected surface the homeomorphisms with compact support act transitively. -/
theorem exists_compactSupport_apply_eq [ConnectedSpace X] (p q : X) :
    ∃ c ∈ compactSupport X, c p = q := by
  let O : Set X := {q | ∃ c ∈ compactSupport X, c p = q}
  have key : ∀ q : X, ∃ U : Set X, IsOpen U ∧ q ∈ U ∧ ∀ a ∈ U, ∀ b ∈ U, a ∈ O → b ∈ O := by
    intro q
    obtain ⟨U, hU, hq, w, h1, -, h3, -⟩ := exists_local_push q
    refine ⟨U, hU, hq, fun a ha b hb => ?_⟩
    rintro ⟨c, hc, hca⟩
    refine ⟨w a b * c, (compactSupport X).mul_mem (h3 a ha b hb) hc, ?_⟩
    change w a b (c p) = b
    rw [hca, h1 a ha b hb]
  have hO : IsOpen O := by
    rw [isOpen_iff_forall_mem_open]
    intro q hq
    obtain ⟨U, hU, hqU, h⟩ := key q
    exact ⟨U, fun b hb => h q hqU b hb hq, hU, hqU⟩
  have hO' : IsClosed O := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro q hq
    obtain ⟨U, hU, hqU, h⟩ := key q
    exact ⟨U, fun b hb hb' => hq (h b hb q hqU hb'), hU, hqU⟩
  have hu : O = univ := IsClopen.eq_univ ⟨hO', hO⟩ ⟨p, 1, (compactSupport X).one_mem, rfl⟩
  have : q ∈ O := by
    rw [hu]
    exact mem_univ q
  exact this

/-- A path can be pulled back to its start by an isotopy with compact support. -/
theorem exists_push_along_path (γ : C(unitInterval, X)) :
    ∃ u : unitInterval → (X ≃ₜ X), Continuous (fun p : unitInterval × X => u p.1 p.2) ∧ u 0 = 1 ∧
      (∀ t, u t ∈ compactSupport X) ∧ ∀ t, u t (γ t) = γ 0 := by
  choose U hUo hqU w h1 h2 h3 h4 using fun q : X => exists_local_push q
  obtain ⟨s, s0, smono, ⟨N, hN⟩, hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun q => γ ⁻¹' U q) (fun q => (hUo q).preimage γ.continuous)
    (fun t _ => mem_iUnion.2 ⟨γ t, hqU (γ t)⟩)
  -- after `n` steps the path is pulled back up to the time `s n`, and nothing moves later
  have step : ∀ n, ∃ u : unitInterval → (X ≃ₜ X),
      Continuous (fun p : unitInterval × X => u p.1 p.2) ∧ u 0 = 1 ∧
      (∀ t, u t ∈ compactSupport X) ∧ (∀ t, t ≤ s n → u t (γ t) = γ 0) ∧
      (∀ t, s n ≤ t → u t = u (s n)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => 1, continuous_snd, rfl, fun _ => (compactSupport X).one_mem, fun t ht => ?_,
        fun _ _ => rfl⟩
      have : t = 0 := le_antisymm (by rwa [s0] at ht) unitInterval.nonneg'
      rw [this]
      rfl
    | succ n ih =>
      obtain ⟨u, u1, u2, u3, u4, u5⟩ := ih
      obtain ⟨q, hq⟩ := hs n
      have hle : s n ≤ s (n + 1) := smono (Nat.le_succ n)
      let cl : unitInterval → unitInterval := fun t => max (s n) (min t (s (n + 1)))
      have hcl : Continuous cl := by fun_prop
      have hclU : ∀ t, γ (cl t) ∈ U q := fun t =>
        hq ⟨le_max_left _ _, max_le hle (min_le_right _ _)⟩
      have hnU : γ (s n) ∈ U q := hq ⟨le_rfl, hle⟩
      have cl_low : ∀ t, t ≤ s n → cl t = s n := fun t ht =>
        max_eq_left ((min_le_left _ _).trans ht)
      have cl_mid : ∀ t, s n ≤ t → t ≤ s (n + 1) → cl t = t := fun t h h' => by
        simp only [cl, min_eq_left h', max_eq_right h]
      have cl_high : ∀ t, s (n + 1) ≤ t → cl t = s (n + 1) := fun t h => by
        simp only [cl, min_eq_right h, max_eq_right hle]
      let z : unitInterval → (X ≃ₜ X) := fun t => w q (γ (cl t)) (γ (s n))
      have hz : Continuous fun p : unitInterval × X => z p.1 p.2 := by
        have hc : Continuous fun p : unitInterval × X => ((γ (cl p.1), γ (s n)), p.2) := by
          fun_prop
        exact (h4 q).comp_continuous hc fun p => ⟨⟨hclU p.1, hnU⟩, mem_univ _⟩
      have z_low : ∀ t, t ≤ s n → z t = 1 := fun t ht => by
        simp only [z, cl_low t ht]
        exact h2 q _ hnU
      refine ⟨fun t => u t * z t, ?_, ?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
      · exact u1.comp (continuous_fst.prodMk hz)
      · change u 0 * z 0 = 1
        rw [u2, z_low 0 unitInterval.nonneg', one_mul]
      · exact (compactSupport X).mul_mem (u3 t) (h3 q _ (hclU t) _ hnU)
      · change u t (z t (γ t)) = γ 0
        rcases le_total t (s n) with h | h
        · rw [z_low t h]
          exact u4 t h
        · have : z t (γ t) = γ (s n) := by
            simp only [z, cl_mid t h ht]
            exact h1 q _ (by simpa only [cl_mid t h ht] using hclU t) _ hnU
          rw [this, u5 t h]
          exact u4 (s n) le_rfl
      · change u t * z t = u (s (n + 1)) * z (s (n + 1))
        have hzt : z t = z (s (n + 1)) := by
          simp only [z, cl_high t ht, cl_high (s (n + 1)) le_rfl]
        rw [u5 t (hle.trans ht), u5 (s (n + 1)) hle, hzt]
  obtain ⟨u, u1, u2, u3, u4, -⟩ := step N
  exact ⟨u, u1, u2, u3, fun t => u4 t (by rw [hN N le_rfl]; exact unitInterval.le_one')⟩

end Surface

end GroupApproximation.LochNess
