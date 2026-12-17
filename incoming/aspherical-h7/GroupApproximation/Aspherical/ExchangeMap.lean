import GroupApproximation.Aspherical.Conical
import GroupApproximation.Aspherical.Exchange

/-!
# The classifying map of a space after the exchange of a conical piece

Let `O` be a conical space with core `ρ = 0`, and let `i : O → W` and `i' : O → M` be open
embeddings.  The space `Y = h.Exchange` of the file `Conical.lean` consists of `W` without the core
and `M` without the core, glued along `O` without the core by the flip `x ↦ ρ(x)⁻² • x`.

Let `c : W → Cls Q` be the map that belongs to a covering `p : E → W` with group `N` and to a
homomorphism `φ : N → Q`.  Let `s : L → M` be a covering with group `G`.

* `exists_lift_deformation`: a deformation of a subset `S` in `X` lifts to every covering of `X`
  with a group, and the lift commutes with the group.  Here a deformation of `S` in `X` is a
  homotopy of maps from `S` to `X` that begins with the inclusion.  The points of `S` may leave `S`.
* `isPathConnected_preimage_of_deformation`: if the preimage of `S` in the covering is path
  connected, and `S` can be deformed in `X` into `S₁ ⊆ S`, inside `S₁` for the points of `S₁`, then
  the preimage of `S₁` is path connected.
* `IsConical.isPathConnected_preimage_far`, `IsConical.isPathConnected_preimage_near`: two examples.
  They compare the complement of the core with the complement of `ρ ≤ 1`, and `O` without the core
  with the part `0 < ρ < 1`.
* `IsConical.exists_classifying_exchange`: there is a map `c' : Y → Cls Q` that agrees with `c`
  outside of `ρ < 1`, if the preimage of `O` in `L` is path connected and all loops of this preimage
  go to `1` in `Q`.  The old map `c` on `O`, and `c'` on `M` without the core, lift over `L` to
  `StepFun Q`, both compatible with the same homomorphism `μ : G → Q`.

No covering of `O` has to be given: it is the preimage of `O` in `L`.  The flip is homotopic to the
identity, so it lifts to this preimage.
-/

namespace GroupApproximation.Aspherical

open Set Topology HopfDegreeOne.Detect
open scoped unitInterval NNReal

noncomputable section

/-! ## 1. Deformations and coverings -/

section Lift

variable {E X N : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group N] [MulAction N E]
  {p : E → X} {S S₁ : Set X}

/-- **A deformation of a subset `S` in `X` lifts to a covering of `X` with a group**, and the lift
commutes with the group.  The deformation begins with the inclusion of `S`, and the points of `S`
may leave `S`. -/
theorem exists_lift_deformation (hp : IsQuotientCoveringMap p N) (H : C(I × S, X))
    (h0 : ∀ x : S, H (0, x) = x) :
    ∃ K : C(I × ↥(p ⁻¹' S), E), (∀ e, K (0, e) = e) ∧
      (∀ t e, p (K (t, e)) = H (t, ⟨p e, e.2⟩)) ∧
        ∀ (n : N) (e e' : ↥(p ⁻¹' S)), (e' : E) = n • (e : E) → ∀ t, K (t, e') = n • K (t, e) := by
  have hc := hp.isCoveringMap
  have := hp.toContinuousConstSMul
  let H' : C(I × ↥(p ⁻¹' S), X) := ⟨fun q ↦ H (q.1, ⟨p q.2, q.2.2⟩), H.continuous.comp
    (continuous_fst.prodMk ((hc.continuous.comp
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _))⟩
  let f : C(↥(p ⁻¹' S), E) := ⟨Subtype.val, continuous_subtype_val⟩
  have hf : ∀ e, H' (0, e) = p (f e) := fun e ↦ h0 ⟨p e, e.2⟩
  obtain ⟨K, hK⟩ : ∃ K, K = hc.liftHomotopy H' f hf := ⟨_, rfl⟩
  have h1 : ∀ e, K (0, e) = e := fun e ↦ by
    rw [hK]
    exact hc.liftHomotopy_zero H' f hf e
  have h2 : ∀ t e, p (K (t, e)) = H (t, ⟨p e, e.2⟩) := fun t e ↦ by
    rw [hK]
    exact congrFun (hc.liftHomotopy_lifts H' f hf) (t, e)
  refine ⟨K, h1, h2, fun n e e' he t ↦ ?_⟩
  have c : ∀ a, Continuous fun t : I ↦ K (t, a) := fun a ↦
    K.continuous.comp (continuous_id.prodMk continuous_const)
  -- two lifts of the same path
  have h3 : (fun t ↦ K (t, e')) = fun t ↦ n • K (t, e) := by
    refine hc.eq_of_comp_eq (c e') ((c e).const_smul n) (funext fun t ↦ ?_) 0 ?_
    · change p (K (t, e')) = p (n • K (t, e))
      have h4 : (⟨p e', e'.2⟩ : S) = ⟨p e, e.2⟩ :=
        Subtype.ext ((congrArg p he).trans (hp.map_smul n))
      rw [hp.map_smul, h2, h2, h4]
    · rw [h1, h1, he]
  exact congrFun h3 t

/-- Let `p` be a covering with a group, and let `S` be a set with a path connected preimage.
Suppose that `S` can be deformed in `X` into the subset `S₁` of `S`, and that the points of `S₁`
stay in `S₁` during the deformation.  Then the preimage of `S₁` is path connected. -/
theorem isPathConnected_preimage_of_deformation (hp : IsQuotientCoveringMap p N)
    (H : C(I × S, X)) (h0 : ∀ x : S, H (0, x) = x) (hS : S₁ ⊆ S) (h1 : ∀ x, H (1, x) ∈ S₁)
    (h2 : ∀ t (x : S), (x : X) ∈ S₁ → H (t, x) ∈ S₁) (hc : IsPathConnected (p ⁻¹' S)) :
    IsPathConnected (p ⁻¹' S₁) := by
  obtain ⟨K, K0, K1, -⟩ := exists_lift_deformation hp H h0
  have hS' : p ⁻¹' S₁ ⊆ p ⁻¹' S := preimage_mono hS
  have track : ∀ (x : E) (hx : x ∈ p ⁻¹' S₁), JoinedIn (p ⁻¹' S₁) x (K (1, ⟨x, hS' hx⟩)) := by
    intro x hx
    refine ⟨⟨⟨fun t ↦ K (t, ⟨x, hS' hx⟩), K.continuous.comp
      (continuous_id.prodMk continuous_const)⟩, K0 _, rfl⟩, fun t ↦ ?_⟩
    change p (K (t, ⟨x, hS' hx⟩)) ∈ S₁
    rw [K1]
    exact h2 t _ hx
  refine isPathConnected_iff.2 ⟨?_, fun x hx y hy ↦ ?_⟩
  · obtain ⟨e, he⟩ := hc.nonempty
    refine ⟨K (1, ⟨e, he⟩), ?_⟩
    change p (K (1, ⟨e, he⟩)) ∈ S₁
    rw [K1]
    exact h1 _
  · obtain ⟨γ, hγ⟩ := hc.joinedIn x (hS' hx) y (hS' hy)
    have mid : JoinedIn (p ⁻¹' S₁) (K (1, ⟨x, hS' hx⟩)) (K (1, ⟨y, hS' hy⟩)) := by
      refine ⟨⟨⟨fun t ↦ K (1, ⟨γ t, hγ t⟩), K.continuous.comp
        (continuous_const.prodMk (γ.continuous.subtype_mk _))⟩, ?_, ?_⟩, fun t ↦ ?_⟩
      · exact congrArg (fun e ↦ K (1, e)) (Subtype.ext γ.source)
      · exact congrArg (fun e ↦ K (1, e)) (Subtype.ext γ.target)
      · change p (K (1, ⟨γ t, hγ t⟩)) ∈ S₁
        rw [K1]
        exact h1 _
    exact (track x hx).trans (mid.trans (track y hy).symm)

end Lift

namespace IsConical

/-! ## 2. Radial deformations -/

/-- The number `(1 - t) + t * a`. -/
def mix (t : I) (a : ℝ≥0) : ℝ≥0 := unitInterval.toNNReal (σ t) + unitInterval.toNNReal t * a

theorem continuous_mix : Continuous fun q : I × ℝ≥0 ↦ mix q.1 q.2 :=
  (unitInterval.toNNReal_continuous.comp (unitInterval.continuous_symm.comp continuous_fst)).add
    ((unitInterval.toNNReal_continuous.comp continuous_fst).mul continuous_snd)

theorem mix_zero (a : ℝ≥0) : mix 0 a = 1 := by
  unfold mix
  rw [unitInterval.symm_zero, unitInterval.toNNReal_one, unitInterval.toNNReal_zero, zero_mul,
    add_zero]

theorem mix_one (a : ℝ≥0) : mix 1 a = a := by
  unfold mix
  rw [unitInterval.symm_one, unitInterval.toNNReal_one, unitInterval.toNNReal_zero, one_mul,
    zero_add]

theorem mix_self (t : I) : mix t 1 = 1 := by
  unfold mix
  rw [mul_one, unitInterval.toNNReal_symm_add_toNNReal]

theorem min_le_mix (t : I) (a : ℝ≥0) : min 1 a ≤ mix t a := by
  unfold mix
  calc min 1 a = (unitInterval.toNNReal (σ t) + unitInterval.toNNReal t) * min 1 a := by
        rw [unitInterval.toNNReal_symm_add_toNNReal, one_mul]
    _ = unitInterval.toNNReal (σ t) * min 1 a + unitInterval.toNNReal t * min 1 a := add_mul _ _ _
    _ ≤ unitInterval.toNNReal (σ t) * 1 + unitInterval.toNNReal t * a :=
        add_le_add (mul_le_mul' le_rfl (min_le_left 1 a)) (mul_le_mul' le_rfl (min_le_right 1 a))
    _ = unitInterval.toNNReal (σ t) + unitInterval.toNNReal t * a := by rw [mul_one]

theorem mix_le_max (t : I) (a : ℝ≥0) : mix t a ≤ max 1 a := by
  unfold mix
  calc unitInterval.toNNReal (σ t) + unitInterval.toNNReal t * a
      = unitInterval.toNNReal (σ t) * 1 + unitInterval.toNNReal t * a := by rw [mul_one]
    _ ≤ unitInterval.toNNReal (σ t) * max 1 a + unitInterval.toNNReal t * max 1 a :=
        add_le_add (mul_le_mul' le_rfl (le_max_left 1 a)) (mul_le_mul' le_rfl (le_max_right 1 a))
    _ = (unitInterval.toNNReal (σ t) + unitInterval.toNNReal t) * max 1 a := (add_mul _ _ _).symm
    _ = max 1 a := by rw [unitInterval.toNNReal_symm_add_toNNReal, one_mul]

theorem mix_ne_zero (t : I) {a : ℝ≥0} (ha : a ≠ 0) : mix t a ≠ 0 :=
  ((lt_min one_pos (pos_iff_ne_zero.2 ha)).trans_le (min_le_mix t a)).ne'

theorem one_lt_mix_mul (t : I) {a r : ℝ≥0} (h1 : 1 < r) (h2 : 1 < a * r) : 1 < mix t a * r := by
  have h3 : 1 < min 1 a * r := by
    rcases min_choice 1 a with h | h
    · rw [h, one_mul]
      exact h1
    · rw [h]
      exact h2
  exact h3.trans_le (mul_le_mul' (min_le_mix t a) le_rfl)

theorem mix_mul_lt_one (t : I) {a r : ℝ≥0} (h1 : r < 1) (h2 : a * r < 1) : mix t a * r < 1 := by
  have h3 : max 1 a * r < 1 := by
    rcases max_choice 1 a with h | h
    · rw [h, one_mul]
      exact h1
    · rw [h]
      exact h2
  exact (mul_le_mul' (mix_le_max t a) le_rfl).trans_lt h3

variable {O W M : Type*} [TopologicalSpace O] [MulAction ℝ≥0 O] {ρ : O → ℝ≥0} [TopologicalSpace W]
  [TopologicalSpace M] {i : O → W} {i' : O → M}

/-- **A radial deformation** of `O` without the core: at the end `x` is multiplied by `a (ρ x)`. -/
theorem exists_radial (h : IsConical ρ) (hi : IsOpenEmbedding i) {a : ℝ≥0 → ℝ≥0}
    (ha : ContinuousOn a {0}ᶜ) :
    ∃ H : C(I × ↥(i '' {x | ρ x ≠ 0}), W), ∀ (t : I) (x : O) (hx : ρ x ≠ 0),
      H (t, ⟨i x, mem_image_of_mem i hx⟩) = i (mix t (a (ρ x)) • x) := by
  let back : ↥(i '' {x | ρ x ≠ 0}) → O := fun w ↦
    hi.isEmbedding.toHomeomorph.symm ⟨w, image_subset_range _ _ w.2⟩
  have hback : Continuous back := hi.isEmbedding.toHomeomorph.symm.continuous.comp
    (continuous_subtype_val.subtype_mk _)
  have hb : ∀ (x : O) (hx : ρ x ≠ 0), back ⟨i x, mem_image_of_mem i hx⟩ = x := fun x _ ↦
    hi.isEmbedding.toHomeomorph.symm_apply_apply x
  have hρ : ∀ w, ρ (back w) ∈ ({0} : Set ℝ≥0)ᶜ := by
    rintro ⟨_, x, hx, rfl⟩
    rw [hb x hx]
    exact hx
  have ha' : Continuous fun w ↦ a (ρ (back w)) :=
    ha.comp_continuous (h.continuous.comp hback) hρ
  refine ⟨⟨fun q ↦ i (mix q.1 (a (ρ (back q.2))) • back q.2), hi.continuous.comp
    (h.continuous_act.comp ((continuous_mix.comp (continuous_fst.prodMk
      (ha'.comp continuous_snd))).prodMk (hback.comp continuous_snd)))⟩, fun t x hx ↦ ?_⟩
  change i (mix t (a (ρ (back ⟨i x, mem_image_of_mem i hx⟩))) •
    back ⟨i x, mem_image_of_mem i hx⟩) = i (mix t (a (ρ x)) • x)
  rw [hb x hx]

/-- The same on the whole space without the core, if `a r = 1` for `r ≥ 2`: the points outside of
`O` do not move. -/
theorem exists_radial_far [T2Space W] (h : IsConical ρ) (hi : IsOpenEmbedding i) {a : ℝ≥0 → ℝ≥0}
    (ha : ContinuousOn a {0}ᶜ) (ha1 : ∀ r, 2 ≤ r → a r = 1) :
    ∃ H : C(I × ↥(i '' {x | ρ x = 0})ᶜ, W),
      (∀ (t : I) (x : O) (hx : i x ∈ (i '' {x | ρ x = 0})ᶜ),
        H (t, ⟨i x, hx⟩) = i (mix t (a (ρ x)) • x)) ∧
          ∀ (t : I) (w : ↥(i '' {x | ρ x = 0})ᶜ), (w : W) ∉ range i → H (t, w) = w := by
  classical
  obtain ⟨H₀, hH₀⟩ := h.exists_radial hi ha
  let H : I × ↥(i '' {x | ρ x = 0})ᶜ → W := fun q ↦
    if hq : (q.2 : W) ∈ i '' {x | ρ x ≠ 0} then H₀ (q.1, ⟨q.2, hq⟩) else q.2
  have hc0 : Continuous fun q : I × ↥(i '' {x | ρ x = 0})ᶜ ↦ (q.2 : W) :=
    continuous_subtype_val.comp continuous_snd
  have hin : ∀ (t : I) (x : O) (hx : i x ∈ (i '' {x | ρ x = 0})ᶜ),
      H (t, ⟨i x, hx⟩) = i (mix t (a (ρ x)) • x) := by
    intro t x hx
    have h1 : ρ x ≠ 0 := fun e ↦ hx ⟨x, e, rfl⟩
    have h3 : i x ∈ i '' {x | ρ x ≠ 0} := mem_image_of_mem i h1
    have h2 : H (t, ⟨i x, hx⟩) = H₀ (t, ⟨i x, mem_image_of_mem i h1⟩) := dif_pos h3
    rw [h2, hH₀ t x h1]
  have hout : ∀ (t : I) (w : ↥(i '' {x | ρ x = 0})ᶜ), (w : W) ∉ range i → H (t, w) = w := by
    intro t w hw
    have h1 : (w : W) ∉ i '' {x | ρ x ≠ 0} := fun h' ↦ hw (image_subset_range _ _ h')
    exact dif_neg h1
  -- far from the core nothing moves
  have hfar : ∀ q : I × ↥(i '' {x | ρ x = 0})ᶜ, (q.2 : W) ∉ i '' {x | ρ x ≤ 2} → H q = q.2 := by
    rintro ⟨t, w, hw⟩ hq
    change H (t, ⟨w, hw⟩) = w
    by_cases hr : w ∈ range i
    · obtain ⟨x, rfl⟩ := hr
      have h1 : 2 < ρ x := not_le.1 fun e ↦ hq ⟨x, e, rfl⟩
      rw [hin t x hw, ha1 _ h1.le, mix_self, one_smul]
    · exact hout t ⟨w, hw⟩ hr
  have hH : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases hq : (q.2 : W) ∈ i '' {x | ρ x ≠ 0}
    · have hU : IsOpen {q : I × ↥(i '' {x | ρ x = 0})ᶜ | (q.2 : W) ∈ i '' {x | ρ x ≠ 0}} :=
        (hi.isOpenMap _ (isOpen_ne_fun h.continuous continuous_const)).preimage hc0
      have h1 : ContinuousOn H
          {q : I × ↥(i '' {x | ρ x = 0})ᶜ | (q.2 : W) ∈ i '' {x | ρ x ≠ 0}} := by
        rw [continuousOn_iff_continuous_restrict]
        have h2 : Continuous fun q : {q : I × ↥(i '' {x | ρ x = 0})ᶜ |
            (q.2 : W) ∈ i '' {x | ρ x ≠ 0}} ↦ H₀ (q.1.1, ⟨q.1.2, q.2⟩) :=
          H₀.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
            ((hc0.comp continuous_subtype_val).subtype_mk _))
        have h3 : ∀ (q : I × ↥(i '' {x | ρ x = 0})ᶜ) (hq : (q.2 : W) ∈ i '' {x | ρ x ≠ 0}),
            H q = H₀ (q.1, ⟨q.2, hq⟩) := fun q hq ↦ dif_pos hq
        exact h2.congr fun q ↦ (h3 q.1 q.2).symm
      exact h1.continuousAt (hU.mem_nhds hq)
    · have hV : IsOpen {q : I × ↥(i '' {x | ρ x = 0})ᶜ | (q.2 : W) ∉ i '' {x | ρ x ≤ 2}} :=
        ((h.compact 2).image hi.continuous).isClosed.isOpen_compl.preimage hc0
      have h1 : (q.2 : W) ∉ i '' {x | ρ x ≤ 2} := by
        rintro ⟨x, -, e⟩
        by_cases hx : ρ x = 0
        · exact q.2.2 ⟨x, hx, e⟩
        · exact hq ⟨x, hx, e⟩
      refine hc0.continuousAt.congr ?_
      filter_upwards [hV.mem_nhds h1] with q' hq'
      exact (hfar q' hq').symm
  exact ⟨⟨H, hH⟩, hin, hout⟩

section Connected

variable {E L N G : Type*} [TopologicalSpace E] [TopologicalSpace L] [Group N] [Group G]
  [MulAction N E] [MulAction G L] {p : E → W} {s : L → M}

/-- **The complement of `ρ ≤ 1`.**  If the complement of the core has a path connected preimage in a
covering of `W`, then so does the complement of the points with `ρ ≤ 1`. -/
theorem isPathConnected_preimage_far [T2Space W] (h : IsConical ρ) (hi : IsOpenEmbedding i)
    (hp : IsQuotientCoveringMap p N) (hc : IsPathConnected (p ⁻¹' (i '' {x | ρ x = 0})ᶜ)) :
    IsPathConnected (p ⁻¹' (i '' {x | ρ x ≤ 1})ᶜ) := by
  -- the factor by which the points are moved outwards
  let a : ℝ≥0 → ℝ≥0 := fun r ↦ max (2⁻¹ + r⁻¹) 1
  have ha : ContinuousOn a {0}ᶜ := by
    have h1 : Continuous fun r : ℝ≥0 ↦ max (2⁻¹ + r) 1 :=
      (continuous_const.add continuous_id).max continuous_const
    exact h1.comp_continuousOn continuousOn_inv₀
  have ha1 : ∀ r, 2 ≤ r → a r = 1 := by
    intro r hr
    refine max_eq_right ?_
    calc (2 : ℝ≥0)⁻¹ + r⁻¹ ≤ 2⁻¹ + 2⁻¹ := add_le_add le_rfl (inv_anti₀ two_pos hr)
      _ = 1 := by rw [← two_mul, mul_inv_cancel₀ two_ne_zero]
  have ha2 : ∀ r, r ≠ 0 → 1 < a r * r := by
    intro r hr
    calc (1 : ℝ≥0) < 2⁻¹ * r + 1 :=
          lt_add_of_pos_left 1 (mul_pos (inv_pos.2 two_pos) (pos_iff_ne_zero.2 hr))
      _ = (2⁻¹ + r⁻¹) * r := by rw [add_mul, inv_mul_cancel₀ hr]
      _ ≤ a r * r := mul_le_mul' (le_max_left _ _) le_rfl
  obtain ⟨H, H1, H2⟩ := h.exists_radial_far hi ha ha1
  have key : ∀ (t : I) (w : ↥(i '' {x | ρ x = 0})ᶜ),
      (∀ x, i x = w → 1 < mix t (a (ρ x)) * ρ x) → H (t, w) ∈ (i '' {x | ρ x ≤ 1})ᶜ := by
    rintro t ⟨w, hw⟩ h1
    by_cases hr : w ∈ range i
    · obtain ⟨x, rfl⟩ := hr
      rw [H1 t x hw]
      rintro ⟨y, hy, e⟩
      have h2 : ρ y ≤ 1 := hy
      rw [hi.injective e, h.smul] at h2
      exact absurd (h1 x rfl) (not_lt.2 h2)
    · rw [H2 t ⟨w, hw⟩ hr]
      exact fun h' ↦ hr (image_subset_range _ _ h')
  refine isPathConnected_preimage_of_deformation hp H ?_ ?_ (fun w ↦ key 1 w fun x hx ↦ ?_)
    (fun t w hw ↦ key t w fun x hx ↦ ?_) hc
  · rintro ⟨w, hw⟩
    by_cases hr : w ∈ range i
    · obtain ⟨x, rfl⟩ := hr
      rw [H1 0 x hw, mix_zero, one_smul]
    · exact H2 0 ⟨w, hw⟩ hr
  · rintro w hw ⟨x, hx, e⟩
    exact hw ⟨x, (show ρ x = 0 from hx).le.trans zero_le_one, e⟩
  · rw [mix_one]
    exact ha2 _ fun e ↦ w.2 ⟨x, e, hx⟩
  · have h1 : 1 < ρ x := not_le.1 fun e ↦ hw ⟨x, e, hx⟩
    exact one_lt_mix_mul t h1 (ha2 _ (one_pos.trans h1).ne')

/-- **The part `0 < ρ < 1`.**  If `O` without the core has a path connected preimage in a covering
of `M`, then so does the part with `0 < ρ < 1`. -/
theorem isPathConnected_preimage_near (h : IsConical ρ) (hi' : IsOpenEmbedding i')
    (hs : IsQuotientCoveringMap s G) (hc : IsPathConnected (s ⁻¹' (i' '' {x | ρ x ≠ 0}))) :
    IsPathConnected (s ⁻¹' (i' '' {x | 0 < ρ x ∧ ρ x < 1})) := by
  have h0 : Continuous fun r : ℝ≥0 ↦ 1 + r := continuous_const.add continuous_id
  have ha : ContinuousOn (fun r : ℝ≥0 ↦ (1 + r)⁻¹) {0}ᶜ :=
    (h0.inv₀ fun r ↦ (one_add_pos r).ne').continuousOn
  have ha1 : ∀ r : ℝ≥0, (1 + r)⁻¹ * r < 1 := fun r ↦
    calc (1 + r)⁻¹ * r < (1 + r)⁻¹ * (1 + r) :=
          mul_lt_mul_of_pos_left (lt_add_of_pos_left r one_pos) (inv_pos.2 (one_add_pos r))
      _ = 1 := inv_mul_cancel₀ (one_add_pos r).ne'
  obtain ⟨H, hH⟩ := h.exists_radial hi' ha
  have key : ∀ (t : I) (x : O) (hx : ρ x ≠ 0), mix t (1 + ρ x)⁻¹ * ρ x < 1 →
      H (t, ⟨i' x, mem_image_of_mem i' hx⟩) ∈ i' '' {x | 0 < ρ x ∧ ρ x < 1} := by
    intro t x hx h1
    rw [hH t x hx]
    refine ⟨mix t (1 + ρ x)⁻¹ • x, ⟨?_, ?_⟩, rfl⟩
    · rw [h.smul]
      exact mul_pos (pos_iff_ne_zero.2 (mix_ne_zero t (inv_ne_zero (one_add_pos _).ne')))
        (pos_iff_ne_zero.2 hx)
    · rw [h.smul]
      exact h1
  refine isPathConnected_preimage_of_deformation hs H ?_ ?_ ?_ ?_ hc
  · rintro ⟨_, x, hx, rfl⟩
    rw [hH 0 x hx, mix_zero, one_smul]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx.1.ne', rfl⟩
  · rintro ⟨_, x, hx, rfl⟩
    refine key 1 x hx ?_
    rw [mix_one]
    exact ha1 _
  · rintro t ⟨_, x, hx, rfl⟩ ⟨y, hy, e⟩
    have h1 : ρ x < 1 := by
      rw [← hi'.injective e]
      exact hy.2
    exact key t x hx (mix_mul_lt_one t h1 (ha1 _))

end Connected

/-! ## 3. The classifying map -/

/-- **The classifying map after the exchange.**  Let `p : E → W` be a covering of the Hausdorff
space `W` with group `N`, and `c : W → Cls Q` the map that belongs to `φ : N → Q`.  Let `s : L → M`
be a covering of the compact Hausdorff space `M` with group `G`, such that `L` is locally path
connected and the preimage of `i' O` in `L` is path connected.
Suppose that `φ n = 1` whenever a loop of `O` lifts to a loop of `L` and to a path of `E` from `e₀`
to `n • e₀`.  Then there are a homomorphism `μ : G → Q` and a map `c'` from the exchange to `Cls Q`
such that

* `c'` is `c` on the old part, outside of `ρ < 1`,
* on the preimage of `i' O` in `L` the map `c ∘ i` lifts to `StepFun Q`, compatible with `μ`,
* on the preimage of `M` without the core `c'` lifts to `StepFun Q`, compatible with `μ`,
* if a loop of `O` lifts to a path of `L` from `v₀` to `g • v₀` and to a path of `E` from `e₀` to
  `n • e₀`, then `μ g = φ n`. -/
theorem exists_classifying_exchange [T2Space W] [CompactSpace M] [T2Space M] (h : IsConical ρ)
    (hi : IsOpenEmbedding i) (hi' : IsOpenEmbedding i') {E N Q : Type*} [TopologicalSpace E]
    [Group N] [Group Q] [MulAction N E] {p : E → W} {φ : N →* Q} {F : C(E, StepFun Q)}
    {c : C(W, Cls Q)} (hp : IsQuotientCoveringMap p N)
    (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e) (hc : ∀ e, c (p e) = proj (F e))
    {L G : Type*} [TopologicalSpace L] [LocallyPathConnectedSpace L] [Group G] [MulAction G L]
    {s : L → M} (hs : IsQuotientCoveringMap s G) (hV : IsPathConnected (s ⁻¹' range i')) {x₀ : O}
    {v₀ : L} {e₀ : E} (hv₀ : s v₀ = i' x₀) (he₀ : p e₀ = i x₀)
    (hloops : ∀ (δ : Path x₀ x₀) (γ : Path v₀ v₀) (n : N) (Γ : Path e₀ (n • e₀)),
      (∀ t, s (γ t) = i' (δ t)) → (∀ t, p (Γ t) = i (δ t)) → φ n = 1) :
    ∃ (μ : G →* Q) (Φ₁ : C(↥(s ⁻¹' range i'), StepFun Q))
      (Φ₂ : C(↥(s ⁻¹' (i' '' {x | ρ x = 0})ᶜ), StepFun Q))
      (c' : C(h.Exchange hi.injective hi'.injective, Cls Q)),
      (∀ w : Off i ρ, w.1 ∉ i '' {x | ρ x < 1} →
        c' (h.old hi.injective hi'.injective w) = c w.1) ∧
      (∀ b x, s b.1 = i' x → c (i x) = proj (Φ₁ b)) ∧
      (∀ (g : G) b b', b'.1 = g • b.1 → Φ₁ b' = μ g • Φ₁ b) ∧
      (∀ b, c' (h.new hi.injective hi'.injective ⟨s b.1, b.2⟩) = proj (Φ₂ b)) ∧
      (∀ (g : G) b b', b'.1 = g • b.1 → Φ₂ b' = μ g • Φ₂ b) ∧
      ∀ (g : G) (n : N) (δ : Path x₀ x₀) (γ : Path v₀ (g • v₀)) (Γ : Path e₀ (n • e₀)),
        (∀ t, s (γ t) = i' (δ t)) → (∀ t, p (Γ t) = i (δ t)) → μ g = φ n := by
  classical
  have hsc := hs.isCoveringMap
  have := hs.toContinuousConstSMul
  -- the covering of `O`
  have hVo : IsOpen (s ⁻¹' range i') := hi'.isOpen_range.preimage hsc.continuous
  have : PathConnectedSpace ↥(s ⁻¹' range i') := isPathConnected_iff_pathConnectedSpace.1 hV
  have : LocallyPathConnectedSpace ↥(s ⁻¹' range i') := hVo.locallyPathConnectedSpace
  have hVs : ∀ (g : G) (v : L), v ∈ s ⁻¹' range i' → g • v ∈ s ⁻¹' range i' := by
    intro g v hv
    change s (g • v) ∈ range i'
    rw [hs.map_smul]
    exact hv
  letI act : MulAction G ↥(s ⁻¹' range i') :=
    { smul := fun g v ↦ ⟨g • v.1, hVs g v.1 v.2⟩
      one_smul := fun v ↦ Subtype.ext (one_smul G v.1)
      mul_smul := fun a b v ↦ Subtype.ext (mul_smul a b v.1) }
  have : ContinuousConstSMul G ↥(s ⁻¹' range i') :=
    ⟨fun g ↦ ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  let β : ↥(s ⁻¹' range i') → O := fun v ↦ hi'.isEmbedding.toHomeomorph.symm ⟨s v, v.2⟩
  have hβ : Continuous β := hi'.isEmbedding.toHomeomorph.symm.continuous.comp
    ((hsc.continuous.comp continuous_subtype_val).subtype_mk _)
  have hβ1 : ∀ v, i' (β v) = s v := fun v ↦
    congrArg Subtype.val (hi'.isEmbedding.toHomeomorph.apply_symm_apply ⟨s v, v.2⟩)
  have hβ2 : ∀ (v : ↥(s ⁻¹' range i')) (x : O), s v = i' x → β v = x := fun v x hx ↦
    hi'.injective ((hβ1 v).trans hx)
  have hβ3 : ∀ (g : G) (v : ↥(s ⁻¹' range i')), β (g • v) = β v := fun g v ↦
    hβ2 _ _ ((hs.map_smul g (e := (v : L))).trans (hβ1 v).symm)
  let k : C(↥(s ⁻¹' range i'), W) := ⟨fun v ↦ i (β v), hi.continuous.comp hβ⟩
  let v₁ : ↥(s ⁻¹' range i') := ⟨v₀, x₀, hv₀.symm⟩
  have hx₀ : β v₁ = x₀ := hβ2 v₁ x₀ hv₀
  have hk₀ : p e₀ = k v₁ := he₀.trans (congrArg i hx₀.symm)
  have hlift : ∀ (γ : Path v₁ v₁) (n : N) (Γ : Path e₀ (n • e₀)),
      (∀ t, p (Γ t) = k (γ t)) → φ n = 1 := by
    intro γ n Γ hΓ
    exact hloops ((γ.map hβ).cast hx₀.symm hx₀.symm) (γ.map continuous_subtype_val) n Γ
      (fun t ↦ (hβ1 (γ t)).symm) hΓ
  obtain ⟨G₁, hG0, hG⟩ := exists_lift_of_loops hp hF hc k hk₀ hlift
  obtain ⟨μ, hμ⟩ := exists_deck_hom (M := G) v₁ G₁ fun g v ↦ by
    rw [hG, hG]
    exact congrArg (fun x ↦ c (i x)) (hβ3 g v)
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_equivariant hs μ
  -- the flip, lifted to `L`
  have hinv : ContinuousOn (fun r : ℝ≥0 ↦ r⁻¹ ^ 2) {0}ᶜ := continuousOn_inv₀.pow 2
  obtain ⟨H, hH⟩ := h.exists_radial hi' hinv
  obtain ⟨K, -, K1, K2⟩ := exists_lift_deformation hs H (by
    rintro ⟨_, x, hx, rfl⟩
    rw [hH 0 x hx, mix_zero, one_smul])
  have K3 : ∀ (b : ↥(s ⁻¹' (i' '' {x | ρ x ≠ 0}))) (x : O), s b = i' x → ρ x ≠ 0 →
      s (K (1, b)) = i' ((ρ x)⁻¹ ^ 2 • x) := by
    intro b x hb hx
    have h1 : (⟨s b, b.2⟩ : ↥(i' '' {x | ρ x ≠ 0})) = ⟨i' x, mem_image_of_mem i' hx⟩ :=
      Subtype.ext hb
    rw [K1, h1, hH 1 x hx, mix_one]
  have K4 : ∀ b, K (1, b) ∈ s ⁻¹' range i' := by
    rintro ⟨b, x, hx, hb⟩
    exact ⟨_, (K3 ⟨b, x, hx, hb⟩ x hb.symm hx).symm⟩
  let g : L → StepFun Q := fun b ↦
    if hb : b ∈ s ⁻¹' (i' '' {x | ρ x ≠ 0}) then G₁ ⟨K (1, ⟨b, hb⟩), K4 _⟩ else cst 1
  have hgd : ∀ (b : L) (hb : b ∈ s ⁻¹' (i' '' {x | ρ x ≠ 0})),
      g b = G₁ ⟨K (1, ⟨b, hb⟩), K4 _⟩ := fun b hb ↦ dif_pos hb
  have hg : ContinuousOn g (s ⁻¹' (i' '' {x | ρ x ≠ 0})) := by
    rw [continuousOn_iff_continuous_restrict]
    have h1 : Continuous fun b : ↥(s ⁻¹' (i' '' {x | ρ x ≠ 0})) ↦ G₁ ⟨K (1, b), K4 b⟩ :=
      G₁.continuous.comp ((K.continuous.comp
        (continuous_const.prodMk continuous_id)).subtype_mk _)
    exact h1.congr fun b ↦ (hgd b.1 b.2).symm
  have hgp : ∀ (b : L) (x : O), s b = i' x → ρ x ≠ 0 →
      proj (g b) = c (i ((ρ x)⁻¹ ^ 2 • x)) := by
    intro b x hb hx
    have hbR : b ∈ s ⁻¹' (i' '' {x | ρ x ≠ 0}) := ⟨x, hx, hb.symm⟩
    rw [hgd b hbR, hG]
    exact congrArg (fun x ↦ c (i x)) (hβ2 _ _ (K3 ⟨b, hbR⟩ x hb hx))
  have hgs : ∀ (a : G) (b : L), b ∈ s ⁻¹' (i' '' {x | ρ x ≠ 0}) → g (a • b) = μ a • g b := by
    intro a b hb
    have hb' : a • b ∈ s ⁻¹' (i' '' {x | ρ x ≠ 0}) := by
      change s (a • b) ∈ i' '' {x | ρ x ≠ 0}
      rw [hs.map_smul]
      exact hb
    rw [hgd b hb, hgd (a • b) hb', ← hμ]
    exact congrArg G₁ (Subtype.ext (K2 a ⟨b, hb⟩ ⟨a • b, hb'⟩ rfl 1))
  -- the lift on `L` without the core: near the core it is `g`, far away it is `Ψ`
  have hC : IsClosed (i' '' {x | ρ x ≤ 1}) := ((h.compact 1).image hi'.continuous).isClosed
  obtain ⟨τ, U, -, hU, τ0, τ1⟩ := exists_bump hi'.isOpen_range hC (image_subset_range _ _)
  let Φ : L → StepFun Q := fun b ↦ cut (τ (s b)) (Ψ b) (g b)
  have hΦ : ContinuousOn Φ (s ⁻¹' (i' '' {x | ρ x = 0})ᶜ) := by
    refine continuousOn_cut (U := s ⁻¹' range i') (τ := fun b ↦ τ (s b)) hVo
      (τ.continuous.comp hsc.continuous) hΨ.continuousOn (hg.mono ?_) fun b hb ↦
        (hsc.continuous.tendsto b).eventually (τ1 (s b) hb)
    rintro b ⟨⟨x, hx⟩, hb⟩
    exact ⟨x, fun h0 ↦ hb ⟨x, h0, hx⟩, hx⟩
  have hΦs : ∀ (a : G) (b : L), b ∈ s ⁻¹' (i' '' {x | ρ x = 0})ᶜ → Φ (a • b) = μ a • Φ b := by
    intro a b hb
    change cut (τ (s (a • b))) (Ψ (a • b)) (g (a • b)) = μ a • cut (τ (s b)) (Ψ b) (g b)
    have h1 : s (a • b) = s b := hs.map_smul a
    rw [h1, hΨ' a b]
    by_cases hr : s b ∈ range i'
    · obtain ⟨x, hx⟩ := hr
      rw [hgs a b ⟨x, fun h0 ↦ hb ⟨x, h0, hx⟩, hx⟩, cut_smul]
    · have h2 : τ (s b) = 1 := (τ1 _ hr).self_of_nhds
      rw [h2, cut_one, cut_one]
  have hΦ1 : ∀ (b : L) (x : O), s b = i' x → ρ x ≠ 0 → ρ x ≤ 1 →
      proj (Φ b) = c (i ((ρ x)⁻¹ ^ 2 • x)) := by
    intro b x hb h0 h1
    have h2 : Φ b = g b := by
      change cut (τ (s b)) (Ψ b) (g b) = g b
      rw [τ0 (s b) (hU ⟨x, h1, hb.symm⟩), cut_zero]
    rw [h2, hgp b x hb h0]
  -- the map on `M` without the core
  let d : M → Cls Q := fun m ↦ proj (Φ (Function.surjInv hs.surjective m))
  have hd : ∀ b ∈ s ⁻¹' (i' '' {x | ρ x = 0})ᶜ, d (s b) = proj (Φ b) := by
    intro b hb
    obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp
      (hs.apply_eq_iff_mem_orbit.mp (Function.surjInv_eq hs.surjective (s b)))
    change proj (Φ (Function.surjInv hs.surjective (s b))) = proj (Φ b)
    rw [← ha, hΦs a b hb, proj_smul]
  have hDo : IsOpen (s ⁻¹' (i' '' {x | ρ x = 0})ᶜ) :=
    (h.isCompact_core.image hi'.continuous).isClosed.isOpen_compl.preimage hsc.continuous
  have hdc : ∀ m, m ∉ i' '' {x | ρ x = 0} → ContinuousAt d m := by
    intro m hm
    obtain ⟨b, rfl⟩ := hs.surjective m
    refine hs.isOpenQuotientMap.continuousAt_comp_iff.1 ?_
    have hb : s ⁻¹' (i' '' {x | ρ x = 0})ᶜ ∈ 𝓝 b := hDo.mem_nhds hm
    have h1 : ContinuousAt (fun b ↦ proj (Φ b)) b :=
      isCoveringMap_proj.continuous.continuousAt.comp (hΦ.continuousAt hb)
    refine h1.congr ?_
    filter_upwards [hb] with b' hb'
    exact (hd b' hb').symm
  -- the map on `W` without the core
  let c₁ : W → Cls Q := fun w ↦ if hw : ∃ x, ρ x < 1 ∧ i x = w then
    d (i' ((ρ hw.choose)⁻¹ ^ 2 • hw.choose)) else c w
  have h1c : ∀ w, w ∉ i '' {x | ρ x < 1} → c₁ w = c w := fun w hw ↦ dif_neg hw
  have h2c : ∀ x, ρ x ≠ 0 → c₁ (i x) = d (i' ((ρ x)⁻¹ ^ 2 • x)) := by
    intro x hx
    by_cases h1 : ρ x < 1
    · have hw : ∃ y, ρ y < 1 ∧ i y = i x := ⟨x, h1, rfl⟩
      have h2 : hw.choose = x := hi.injective hw.choose_spec.2
      have h3 : c₁ (i x) = d (i' ((ρ hw.choose)⁻¹ ^ 2 • hw.choose)) := dif_pos hw
      rw [h3, h2]
    · have h2 : c₁ (i x) = c (i x) := h1c _ (by
        rintro ⟨y, hy, e⟩
        refine h1 ?_
        rw [← hi.injective e]
        exact hy)
      obtain ⟨b, hb⟩ := hs.surjective (i' ((ρ x)⁻¹ ^ 2 • x))
      have h3 : ρ ((ρ x)⁻¹ ^ 2 • x) = (ρ x)⁻¹ := h.rho_flip ⟨x, hx⟩
      have h4 : ρ ((ρ x)⁻¹ ^ 2 • x) ≠ 0 := h.flip_ne ⟨x, hx⟩
      have h5 : ρ ((ρ x)⁻¹ ^ 2 • x) ≤ 1 := by
        rw [h3]
        exact (inv_anti₀ one_pos (not_lt.1 h1)).trans_eq inv_one
      have h6 := hΦ1 b _ hb h4 h5
      have h7 : (ρ ((ρ x)⁻¹ ^ 2 • x))⁻¹ ^ 2 • (ρ x)⁻¹ ^ 2 • x = x := h.flip_flip ⟨x, hx⟩
      have h8 : b ∈ s ⁻¹' (i' '' {x | ρ x = 0})ᶜ := by
        rintro ⟨y, hy, e⟩
        refine h4 ?_
        rw [← hi'.injective (e.trans hb)]
        exact hy
      rw [h7] at h6
      rw [h2, ← hb, hd b h8, h6]
  have h3c : ∀ w, w ∉ i '' {x | ρ x = 0} → ContinuousAt c₁ w := by
    intro w hw
    by_cases hr : w ∈ range i
    · obtain ⟨x, rfl⟩ := hr
      have hx : ρ x ≠ 0 := fun h0 ↦ hw ⟨x, h0, rfl⟩
      refine hi.continuousAt_iff.1 ?_
      have h1 : ContinuousAt (fun x ↦ (ρ x)⁻¹ ^ 2 • x) x :=
        h.continuous_act.continuousAt.comp
          (((h.continuous.continuousAt.inv₀ hx).pow 2).prodMk continuousAt_id)
      have h2 : ContinuousAt d (i' ((ρ x)⁻¹ ^ 2 • x)) := hdc _ (by
        rintro ⟨y, hy, e⟩
        refine h.flip_ne ⟨x, hx⟩ ?_
        change ρ ((ρ x)⁻¹ ^ 2 • x) = 0
        rw [← hi'.injective e]
        exact hy)
      have h3 : ContinuousAt (fun x ↦ i' ((ρ x)⁻¹ ^ 2 • x)) x :=
        hi'.continuous.continuousAt.comp h1
      have h4 : ContinuousAt (fun x ↦ d (i' ((ρ x)⁻¹ ^ 2 • x))) x :=
        ContinuousAt.comp (g := d) (f := fun x ↦ i' ((ρ x)⁻¹ ^ 2 • x)) h2 h3
      refine h4.congr ?_
      filter_upwards [(isOpen_ne_fun h.continuous continuous_const).mem_nhds hx] with y hy
      exact (h2c y hy).symm
    · have h1 : IsOpen (i '' {x | ρ x ≤ 1})ᶜ :=
        ((h.compact 1).image hi.continuous).isClosed.isOpen_compl
      have h2 : (i '' {x | ρ x ≤ 1})ᶜ ∈ 𝓝 w :=
        h1.mem_nhds fun h' ↦ hr (image_subset_range _ _ h')
      refine c.continuous.continuousAt.congr ?_
      filter_upwards [h2] with w' hw'
      refine (h1c w' ?_).symm
      rintro ⟨x, hx, e⟩
      exact hw' ⟨x, (show ρ x < 1 from hx).le, e⟩
  let c' : C(h.Exchange hi.injective hi'.injective, Cls Q) := Glued.desc _ _
    ⟨fun a : Off i ρ ↦ c₁ a.1, continuous_iff_continuousAt.2 fun a ↦
      (h3c a.1 a.2).comp continuous_subtype_val.continuousAt⟩
    ⟨fun b : Off i' ρ ↦ d b.1, continuous_iff_continuousAt.2 fun b ↦
      (hdc b.1 b.2).comp continuous_subtype_val.continuousAt⟩
    fun x ↦ h2c x.1 x.2
  refine ⟨μ, G₁, ⟨fun b ↦ Φ b.1, continuousOn_iff_continuous_restrict.1 hΦ⟩, c',
    fun w hw ↦ h1c w.1 hw, fun b x hb ↦ ?_, fun a b b' hb ↦ ?_, fun b ↦ hd b.1 b.2,
    fun a b b' hb ↦ ?_, fun a n δ γ Γ h1 h2 ↦ ?_⟩
  · exact ((hG b).trans (congrArg (fun x ↦ c (i x)) (hβ2 b x hb))).symm
  · have h1 : b' = a • b := Subtype.ext hb
    rw [h1, hμ]
  · change Φ b'.1 = μ a • Φ b.1
    rw [hb, hΦs a b.1 b.2]
  · -- two lifts of the same loop
    let γ' : C(I, ↥(s ⁻¹' range i')) :=
      ⟨fun t ↦ ⟨γ t, δ t, (h1 t).symm⟩, γ.continuous.subtype_mk _⟩
    have h3 : (fun t ↦ G₁ (γ' t)) = fun t ↦ F (Γ t) := by
      refine isCoveringMap_proj.eq_of_comp_eq (G₁.continuous.comp γ'.continuous)
        (F.continuous.comp Γ.continuous) (funext fun t ↦ ?_) 0 ?_
      · have h4 : k (γ' t) = p (Γ t) :=
          (congrArg i (hβ2 (γ' t) (δ t) (h1 t))).trans (h2 t).symm
        exact (hG (γ' t)).trans ((congrArg c h4).trans (hc (Γ t)))
      · have h4 : γ' 0 = v₁ := Subtype.ext γ.source
        change G₁ (γ' 0) = F (Γ 0)
        rw [h4, Γ.source, hG0]
    have h4 : G₁ (γ' 1) = F (Γ 1) := congrFun h3 1
    have h5 : γ' 1 = a • v₁ := Subtype.ext γ.target
    rw [h5, Γ.target, hμ, hF, hG0] at h4
    have hfree := (isQuotientCoveringMap_proj (Q := Q)).isCancelSMul
    exact IsCancelSMul.right_cancel _ _ (F e₀) h4

end IsConical

end

end GroupApproximation.Aspherical
