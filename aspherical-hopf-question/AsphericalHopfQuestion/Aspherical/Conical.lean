/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.ConicalDef
public import AsphericalHopfQuestion.Aspherical.GlueOpen

/-!
# Conical neighbourhoods, the flip, and the exchange of a piece without boundaries

A space `O` is *conical* (`IsConical`) if the monoid `[0, ∞)` acts on it, with a proper function
`ρ : O → [0, ∞)` such that `ρ (c • x) = c * ρ x`, and such that the points of the *core* `ρ = 0` do
not move.  An example is a regular neighbourhood of a subcomplex: the action multiplies the
coordinates outside of the subcomplex.

* `IsConical.flip`: away from the core, `x ↦ ρ(x)⁻² • x` is an involution that maps `ρ` to `1/ρ`.
* `IsConical.Exchange`: let `O` be an open subset of `W` and of `M`.  Take the core out of both spaces,
  and glue what is left of them along `O` without the core, *by the flip*.  This replaces a
  neighbourhood of the core in `W` by the complement of the core in `M`.
* `IsConical.t2Space_exchange`, `IsConical.compactSpace_exchange`: the new space is Hausdorff, and
  compact if `W` and `M` are.
* `IsConical.isOpenEmbedding_old`, `IsConical.isOpenEmbedding_new`: `W` and `M`, both without the core,
  are open subspaces of it.  So the new space has the local properties of `W` and of `M`.
* `IsConical.trunc`: the compact neighbourhoods `ρ ≤ s` of the core are retracts of `O`.
* `IsConical.isOpenEmbedding_shrink`, `IsConical.exists_shrink`: `O` can be moved into every
  neighbourhood of the core.

No boundaries and no collars occur.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology
open scoped NNReal

noncomputable section

namespace IsConical

variable {O W M : Type*} [TopologicalSpace O] [MulAction ℝ≥0 O] {ρ : O → ℝ≥0}

/-! ## 1. The flip -/

/-- The points outside of the core. -/
abbrev Rim (ρ : O → ℝ≥0) : Type _ := {x : O // ρ x ≠ 0}

theorem rho_flip (h : IsConical ρ) (x : Rim ρ) : ρ ((ρ x.1)⁻¹ ^ 2 • x.1) = (ρ x.1)⁻¹ := by
  rw [h.smul, pow_two, mul_assoc, inv_mul_cancel₀ x.2, mul_one]

theorem flip_flip (h : IsConical ρ) (x : Rim ρ) :
    (ρ ((ρ x.1)⁻¹ ^ 2 • x.1))⁻¹ ^ 2 • (ρ x.1)⁻¹ ^ 2 • x.1 = x.1 := by
  rw [h.rho_flip x, inv_inv, smul_smul, ← mul_pow, mul_inv_cancel₀ x.2, one_pow, one_smul]

theorem continuous_flip (h : IsConical ρ) :
    Continuous fun x : Rim ρ ↦ (ρ x.1)⁻¹ ^ 2 • x.1 :=
  h.continuous_act.comp ((((h.continuous.comp continuous_subtypeVal).inv₀ fun x ↦ x.2).pow 2).prodMk
    continuous_subtypeVal)

theorem flip_ne (h : IsConical ρ) (x : Rim ρ) : ρ ((ρ x.1)⁻¹ ^ 2 • x.1) ≠ 0 := by
  rw [h.rho_flip x]
  exact inv_ne_zero x.2

/-- **The flip.** -/
def flip (h : IsConical ρ) : Rim ρ ≃ₜ Rim ρ where
  toFun x := ⟨(ρ x.1)⁻¹ ^ 2 • x.1, h.flip_ne x⟩
  invFun x := ⟨(ρ x.1)⁻¹ ^ 2 • x.1, h.flip_ne x⟩
  left_inv x := Subtype.ext (h.flip_flip x)
  right_inv x := Subtype.ext (h.flip_flip x)
  continuous_toFun := h.continuous_flip.subtype_mk _
  continuous_invFun := h.continuous_flip.subtype_mk _

theorem rho_flip_val (h : IsConical ρ) (x : Rim ρ) : ρ (h.flip x).1 = (ρ x.1)⁻¹ := h.rho_flip x

theorem flip_apply_flip (h : IsConical ρ) (x : Rim ρ) : h.flip (h.flip x) = x :=
  Subtype.ext (h.flip_flip x)

/-! ## 2. Compact neighbourhoods of the core -/

theorem isCompact_core (h : IsConical ρ) : IsCompact {x | ρ x = 0} := by
  have e : {x | ρ x = 0} = {x | ρ x ≤ 0} := Set.ext fun x ↦ nonpos_iff_eq_zero.symm
  rw [e]
  exact h.compact 0

/-- The points with `ρ > s` are moved to `ρ = s`. -/
def trunc (ρ : O → ℝ≥0) (s : ℝ≥0) (x : O) : O := (s / max s (ρ x)) • x

theorem continuous_trunc (h : IsConical ρ) {s : ℝ≥0} (hs : 0 < s) : Continuous (trunc ρ s) :=
  h.continuous_act.comp ((continuous_const.div (continuous_const.max h.continuous) fun x ↦
    (lt_of_lt_of_le hs (le_max_left s (ρ x))).ne').prodMk continuous_id)

theorem rho_trunc_le (h : IsConical ρ) {s : ℝ≥0} (hs : 0 < s) (x : O) : ρ (trunc ρ s x) ≤ s := by
  unfold trunc
  rw [h.smul]
  calc s / max s (ρ x) * ρ x ≤ s / max s (ρ x) * max s (ρ x) := by
        gcongr
        exact le_max_right s (ρ x)
    _ = s := div_mul_cancel₀ s (lt_of_lt_of_le hs (le_max_left s (ρ x))).ne'

omit [TopologicalSpace O] in
theorem trunc_eq {s : ℝ≥0} (hs : 0 < s) {x : O} (hx : ρ x ≤ s) : trunc ρ s x = x := by
  unfold trunc
  rw [max_eq_left hx, div_self hs.ne', one_smul]

/-! ## 3. Smaller conical neighbourhoods -/

/-- Move `O` into the neighbourhood `ρ < ε` of the core. -/
def shrink (ρ : O → ℝ≥0) (ε : ℝ≥0) (x : O) : O := (ε / (1 + ρ x)) • x

/-- The inverse of `shrink`, for `ρ y < ε`. -/
def grow (ρ : O → ℝ≥0) (ε : ℝ≥0) (y : O) : O := (ε - ρ y)⁻¹ • y

theorem one_add_pos (r : ℝ≥0) : 0 < 1 + r := lt_of_lt_of_le one_pos le_self_add

theorem rho_shrink_lt (h : IsConical ρ) {ε : ℝ≥0} (hε : 0 < ε) (x : O) : ρ (shrink ρ ε x) < ε := by
  unfold shrink
  rw [h.smul]
  calc ε / (1 + ρ x) * ρ x < ε / (1 + ρ x) * (1 + ρ x) :=
        mul_lt_mul_of_pos_left (lt_add_of_pos_left _ one_pos) (div_pos hε (one_add_pos _))
    _ = ε := div_mul_cancel₀ ε (one_add_pos _).ne'

theorem grow_shrink (h : IsConical ρ) {ε : ℝ≥0} (hε : 0 < ε) (x : O) :
    grow ρ ε (shrink ρ ε x) = x := by
  have h1 : ε = ε / (1 + ρ x) + ε / (1 + ρ x) * ρ x := by
    rw [← mul_one_add, div_mul_cancel₀ ε (one_add_pos _).ne']
  have h2 : ε - ρ (shrink ρ ε x) = ε / (1 + ρ x) := by
    unfold shrink
    rw [h.smul]
    exact tsub_eq_of_eq_add h1
  unfold grow
  rw [h2]
  unfold shrink
  rw [smul_smul, inv_mul_cancel₀ (div_pos hε (one_add_pos _)).ne', one_smul]

theorem shrink_grow (h : IsConical ρ) {ε : ℝ≥0} (hε : 0 < ε) {y : O} (hy : ρ y < ε) :
    shrink ρ ε (grow ρ ε y) = y := by
  obtain ⟨d, hd⟩ : ∃ d, ε - ρ y = d := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by
    rw [← hd]
    exact (tsub_pos_of_lt hy).ne'
  have h1 : d + ρ y = ε := by
    rw [← hd]
    exact tsub_add_cancel_of_le hy.le
  have h2 : 1 + d⁻¹ * ρ y = d⁻¹ * ε := by
    rw [← h1, mul_add, inv_mul_cancel₀ hd0]
  unfold shrink grow
  rw [hd, h.smul, smul_smul, h2, div_mul_eq_mul_div, mul_comm ε,
    div_self (mul_ne_zero (inv_ne_zero hd0) hε.ne'), one_smul]

omit [TopologicalSpace O] in
/-- The points of the core do not move. -/
theorem shrink_core (hf : ∀ (c : ℝ≥0) (x : O), ρ x = 0 → c • x = x) (ε : ℝ≥0) {x : O}
    (hx : ρ x = 0) : shrink ρ ε x = x := hf _ x hx

/-- **`O` is homeomorphic to the smaller neighbourhood `ρ < ε`.** -/
theorem isOpenEmbedding_shrink (h : IsConical ρ) {ε : ℝ≥0} (hε : 0 < ε) :
    IsOpenEmbedding (shrink ρ ε) := by
  have h1 : Continuous (shrink ρ ε) :=
    h.continuous_act.comp ((continuous_const.div (continuous_const.add h.continuous) fun x ↦
      (one_add_pos (ρ x)).ne').prodMk continuous_id)
  have h2 : ContinuousOn (grow ρ ε) {y | ρ y < ε} :=
    h.continuous_act.comp_continuousOn
      (((continuous_const.sub h.continuous).continuousOn.inv₀ fun y hy ↦
        (tsub_pos_of_lt (show ρ y < ε from hy)).ne').prodMk continuousOn_id)
  have h3 : Function.LeftInverse (grow ρ ε) (shrink ρ ε) := h.grow_shrink hε
  refine .of_continuous_injective_isOpenMap h1 h3.injective fun U hU ↦ ?_
  have h4 : shrink ρ ε '' U = {y | ρ y < ε} ∩ grow ρ ε ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨h.rho_shrink_lt hε x, ?_⟩
      change grow ρ ε (shrink ρ ε x) ∈ U
      rwa [h.grow_shrink hε]
    · rintro ⟨hy, hy'⟩
      exact ⟨grow ρ ε y, hy', h.shrink_grow hε hy⟩
  rw [h4]
  exact h2.isOpen_inter_preimage (isOpen_lt h.continuous continuous_const) hU

/-- **Every neighbourhood of the core contains a neighbourhood `ρ < ε`.** -/
theorem exists_shrink (h : IsConical ρ) {N : Set O} (hN : IsOpen N) (hc : ∀ x, ρ x = 0 → x ∈ N) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ x, ρ x < ε → x ∈ N := by
  have h1 : IsCompact ({x | ρ x ≤ 1} ∩ Nᶜ) := (h.compact 1).inter_right hN.isClosed_compl
  rcases ({x | ρ x ≤ 1} ∩ Nᶜ).eq_empty_or_nonempty with h2 | h2
  · refine ⟨1, one_pos, fun x hx ↦ Classical.byContradiction fun h3 ↦ ?_⟩
    have h4 : x ∈ {x | ρ x ≤ 1} ∩ Nᶜ := ⟨le_of_lt hx, h3⟩
    rw [h2] at h4
    exact h4
  · obtain ⟨x₀, ⟨h3, h4⟩, h5⟩ := h1.exists_isMinOn h2 h.continuous.continuousOn
    have h3' : ρ x₀ ≤ 1 := h3
    refine ⟨ρ x₀, pos_iff_ne_zero.2 fun e ↦ h4 (hc x₀ e),
      fun x hx ↦ Classical.byContradiction fun h6 ↦ ?_⟩
    have h7 : x ∈ {x | ρ x ≤ 1} ∩ Nᶜ := ⟨hx.le.trans h3', h6⟩
    exact absurd hx (not_lt.2 (isMinOn_iff.1 h5 x h7))

/-- **A partial homeomorphism near the core gives an open embedding of the whole conical space**, with
the same values on the core. -/
theorem exists_openEmbedding (h : IsConical ρ) {Z : Type*} [TopologicalSpace Z]
    (e : OpenPartialHomeomorph O Z) (hc : ∀ x, ρ x = 0 → x ∈ e.source) :
    ∃ i : O → Z, IsOpenEmbedding i ∧ ∀ x, ρ x = 0 → i x = e x := by
  obtain ⟨ε, hε, hN⟩ := h.exists_shrink e.open_source hc
  have h1 : ∀ x, shrink ρ ε x ∈ e.source := fun x ↦ hN _ (h.rho_shrink_lt hε x)
  have h2 : IsOpenEmbedding fun x ↦ (⟨shrink ρ ε x, h1 x⟩ : e.source) :=
    IsOpenEmbedding.of_comp _ e.open_source.isOpenEmbedding_subtypeVal
      (h.isOpenEmbedding_shrink hε)
  exact ⟨fun x ↦ e (shrink ρ ε x), e.isOpenEmbedding_restrict.comp h2, fun x hx ↦
    congrArg e (shrink_core h.fixed ε hx)⟩

/-! ## 4. Spaces without the core -/

/-- The space `W` without the core. -/
abbrev Off (i : O → W) (ρ : O → ℝ≥0) : Type _ := {w : W // w ∉ i '' {x | ρ x = 0}}

/-- The part of `O` in it. -/
def rimMap {i : O → W} (hi : Function.Injective i) (x : Rim ρ) : Off i ρ :=
  ⟨i x.1, by
    rintro ⟨y, hy, e⟩
    exact x.2 ((congrArg ρ (hi e)).symm.trans (show ρ y = 0 from hy))⟩

omit [TopologicalSpace O] [MulAction ℝ≥0 O] in
theorem rimMap_injective {i : O → W} (hi : Function.Injective i) :
    Function.Injective (rimMap (ρ := ρ) hi) := fun _ _ e ↦
  Subtype.ext (hi (congrArg Subtype.val e))

section Spaces

variable [TopologicalSpace W] {i : O → W}

theorem isOpenEmbedding_val [T2Space W] (h : IsConical ρ) (hi : Continuous i) :
    IsOpenEmbedding (Subtype.val : Off i ρ → W) :=
  (h.isCompact_core.image hi).isClosed.isOpen_compl.isOpenEmbedding_subtypeVal

theorem isOpenEmbedding_rimMap [T2Space W] (h : IsConical ρ) (hi : IsOpenEmbedding i) :
    IsOpenEmbedding (rimMap (ρ := ρ) hi.injective) := by
  have h1 : IsOpenEmbedding (Subtype.val : Rim ρ → O) :=
    (isOpen_ne_fun h.continuous continuous_const).isOpenEmbedding_subtypeVal
  exact .of_comp _ (h.isOpenEmbedding_val hi.continuous) (hi.comp h1)

end Spaces

/-! ## 5. The exchange -/

section Exchange

variable {i : O → W} {i' : O → M}

/-- **The exchange**: `W` without the core and `M` without the core, glued along `O` without the core
by the flip. -/
abbrev Exchange (h : IsConical ρ) (hi : Function.Injective i) (hi' : Function.Injective i') :
    Type _ :=
  Glued (j := rimMap (ρ := ρ) hi) (j' := fun x ↦ rimMap (ρ := ρ) hi' (h.flip x))
    (rimMap_injective hi) ((rimMap_injective hi').comp h.flip.injective)

/-- The part of the new space that comes from `W`. -/
def old (h : IsConical ρ) (hi : Function.Injective i) (hi' : Function.Injective i') :
    Off i ρ → h.Exchange hi hi' := Glued.left _ _

/-- The part of the new space that comes from `M`. -/
def new (h : IsConical ρ) (hi : Function.Injective i) (hi' : Function.Injective i') :
    Off i' ρ → h.Exchange hi hi' := Glued.right _ _

variable [TopologicalSpace W] [TopologicalSpace M]

theorem isOpenEmbedding_flipped [T2Space M] (h : IsConical ρ) (hi' : IsOpenEmbedding i') :
    IsOpenEmbedding fun x : Rim ρ ↦ rimMap (ρ := ρ) hi'.injective (h.flip x) :=
  (h.isOpenEmbedding_rimMap hi').comp h.flip.isOpenEmbedding

theorem isOpenEmbedding_old [T2Space W] [T2Space M] (h : IsConical ρ) (hi : IsOpenEmbedding i)
    (hi' : IsOpenEmbedding i') :
    IsOpenEmbedding (h.old hi.injective hi'.injective) :=
  Glued.isOpenEmbedding_left _ _ (h.isOpenEmbedding_rimMap hi).continuous
    (h.isOpenEmbedding_flipped hi').isOpenMap

theorem isOpenEmbedding_new [T2Space W] [T2Space M] (h : IsConical ρ) (hi : IsOpenEmbedding i)
    (hi' : IsOpenEmbedding i') :
    IsOpenEmbedding (h.new hi.injective hi'.injective) :=
  Glued.isOpenEmbedding_right _ _ (h.isOpenEmbedding_flipped hi').continuous
    (h.isOpenEmbedding_rimMap hi).isOpenMap

/-- The pairs of points that are identified form a closed set: near the core of one side the points of
the other side go to the end of `O`. -/
theorem isClosed_pairs [T2Space W] [T2Space M] (h : IsConical ρ) (hi : IsOpenEmbedding i)
    (hi' : IsOpenEmbedding i') :
    IsClosed (range fun x : Rim ρ ↦
      (rimMap (ρ := ρ) hi.injective x, rimMap (ρ := ρ) hi'.injective (h.flip x))) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨a, b⟩ hab
  by_cases ha : a.1 ∈ range i
  · obtain ⟨z, hz⟩ := ha
    have hz0 : ρ z ≠ 0 := fun e ↦ a.2 ⟨z, e, hz⟩
    have hx : rimMap hi.injective (⟨z, hz0⟩ : Rim ρ) = a := Subtype.ext hz
    have hb : rimMap hi'.injective (h.flip ⟨z, hz0⟩) ≠ b := fun e ↦ hab ⟨⟨z, hz0⟩, Prod.ext hx e⟩
    obtain ⟨u, v, hu, hv, hxu, hbv, huv⟩ := t2_separation hb
    have hU : IsOpen (rimMap (ρ := ρ) hi.injective ''
        {x | rimMap (ρ := ρ) hi'.injective (h.flip x) ∈ u}) :=
      (h.isOpenEmbedding_rimMap hi).isOpenMap _
        (hu.preimage (h.isOpenEmbedding_flipped hi').continuous)
    refine Filter.mem_of_superset ((hU.prod hv).mem_nhds ⟨⟨⟨z, hz0⟩, hxu, hx⟩, hbv⟩) ?_
    rintro ⟨_, b'⟩ ⟨⟨x', hx', rfl⟩, hb'⟩ ⟨y, hy⟩
    have h1 : y = x' := rimMap_injective hi.injective (congrArg Prod.fst hy)
    have h2 : rimMap hi'.injective (h.flip y) = b' := congrArg Prod.snd hy
    rw [h1] at h2
    have h3 : rimMap (ρ := ρ) hi'.injective (h.flip x') ∈ u := hx'
    refine Set.disjoint_left.1 huv h3 ?_
    rw [h2]
    exact hb'
  · obtain ⟨ε, hε, hb⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ b.1 ∉ i' '' {x | ρ x ≤ ε} := by
      by_cases hb : b.1 ∈ range i'
      · obtain ⟨z, hz⟩ := hb
        have hz0 : 0 < ρ z := pos_iff_ne_zero.2 fun e ↦ b.2 ⟨z, e, hz⟩
        refine ⟨ρ z / 2, half_pos hz0, ?_⟩
        rintro ⟨y, hy, e⟩
        have h1 : y = z := hi'.injective (e.trans hz.symm)
        have hy' : ρ y ≤ ρ z / 2 := hy
        rw [h1] at hy'
        exact absurd hy' (not_le.2 (half_lt_self hz0))
      · exact ⟨1, one_pos, by
          rintro ⟨y, -, e⟩
          exact hb ⟨y, e⟩⟩
    have hV : IsOpen {m : Off i' ρ | m.1 ∉ i' '' {x | ρ x ≤ ε}} :=
      ((h.compact ε).image hi'.continuous).isClosed.isOpen_compl.preimage continuous_subtypeVal
    have hU : IsOpen {w : Off i ρ | w.1 ∉ i '' {x | ρ x ≤ ε⁻¹}} :=
      ((h.compact ε⁻¹).image hi.continuous).isClosed.isOpen_compl.preimage continuous_subtypeVal
    have ha' : a.1 ∉ i '' {x | ρ x ≤ ε⁻¹} := by
      rintro ⟨y, -, e⟩
      exact ha ⟨y, e⟩
    refine Filter.mem_of_superset ((hU.prod hV).mem_nhds ⟨ha', hb⟩) ?_
    rintro ⟨w, m⟩ ⟨hw, hm⟩ ⟨y, hy⟩
    have h1 : rimMap hi.injective y = w := congrArg Prod.fst hy
    have h2 : rimMap hi'.injective (h.flip y) = m := congrArg Prod.snd hy
    have h3 : ε⁻¹ < ρ y.1 := not_le.1 fun e ↦ hw ⟨y.1, e, congrArg Subtype.val h1⟩
    refine hm ⟨(h.flip y).1, ?_, congrArg Subtype.val h2⟩
    change ρ (h.flip y).1 ≤ ε
    rw [h.rho_flip_val]
    exact (inv_anti₀ (inv_pos.2 hε) h3.le).trans_eq (inv_inv ε)

/-- **The new space is Hausdorff.** -/
theorem t2Space_exchange [T2Space W] [T2Space M] (h : IsConical ρ) (hi : IsOpenEmbedding i)
    (hi' : IsOpenEmbedding i') :
    T2Space (h.Exchange hi.injective hi'.injective) :=
  Glued.t2Space _ _ (h.isOpenEmbedding_old hi hi') (h.isOpenEmbedding_new hi hi')
    (h.isClosed_pairs hi hi')

omit [TopologicalSpace W] in
/-- The flip moves the points with `ρ < 1` away from the core. -/
theorem flip_far (h : IsConical ρ) (hi : Function.Injective i) (x : Rim ρ) (hx : ρ x.1 < 1) :
    (rimMap hi (h.flip x)).1 ∉ i '' {x | ρ x < 1} := by
  rintro ⟨y, hy, e⟩
  have h1 : y = (h.flip x).1 := hi e
  have h2 : ρ y < 1 := hy
  rw [h1, h.rho_flip_val] at h2
  exact absurd h2 (not_lt.2 (((one_lt_inv₀ (pos_iff_ne_zero.2 x.2)).2 hx).le))

theorem isCompact_far [CompactSpace W] (h : IsConical ρ) (hi : IsOpenEmbedding i) :
    IsCompact {w : Off i ρ | w.1 ∉ i '' {x | ρ x < 1}} := by
  have h1 : IsCompact (i '' {x | ρ x < 1})ᶜ :=
    (hi.isOpenMap _ (isOpen_lt h.continuous continuous_const)).isClosed_compl.isCompact
  rw [Subtype.isCompact_iff]
  convert h1 using 1
  ext w
  constructor
  · rintro ⟨w', hw', rfl⟩
    exact hw'
  · intro hw
    refine ⟨⟨w, ?_⟩, hw, rfl⟩
    rintro ⟨x, hx, rfl⟩
    refine hw ⟨x, ?_, rfl⟩
    change ρ x < 1
    rw [show ρ x = 0 from hx]
    exact one_pos

/-- **The new space is compact**, if both old ones are. -/
theorem compactSpace_exchange [CompactSpace W] [CompactSpace M] (h : IsConical ρ)
    (hi : IsOpenEmbedding i) (hi' : IsOpenEmbedding i') :
    CompactSpace (h.Exchange hi.injective hi'.injective) := by
  refine Glued.compactSpace _ _ (h.isCompact_far hi) (h.isCompact_far hi') (fun a ha ↦ ?_)
    fun b hb ↦ ?_
  · obtain ⟨x, hx, e⟩ : a.1 ∈ i '' {x | ρ x < 1} := not_not.1 ha
    have hx0 : ρ x ≠ 0 := fun e' ↦ a.2 ⟨x, e', e⟩
    exact ⟨⟨x, hx0⟩, Subtype.ext e, h.flip_far hi'.injective ⟨x, hx0⟩ hx⟩
  · obtain ⟨x, hx, e⟩ : b.1 ∈ i' '' {x | ρ x < 1} := not_not.1 hb
    have hx0 : ρ x ≠ 0 := fun e' ↦ b.2 ⟨x, e', e⟩
    refine ⟨h.flip ⟨x, hx0⟩, ?_, h.flip_far hi.injective ⟨x, hx0⟩ hx⟩
    rw [h.flip_apply_flip]
    exact Subtype.ext e

end Exchange

end IsConical

end

end AsphericalHopfQuestion.Aspherical
