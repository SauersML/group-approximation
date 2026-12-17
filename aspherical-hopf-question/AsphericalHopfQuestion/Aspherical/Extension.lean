/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.WeakContractible

/-!
# Extending maps into weakly contractible spaces

Let `X` be a compact space that is a neighbourhood retract of some `ℝ^ι` (`IsEuclideanRetract`), and
let `A` be a closed subset that is a neighbourhood retract in `X` (`IsNbhdRetract`).  Then every
continuous map from `A` to a weakly contractible set extends to `X`:
`WeaklyContractible.exists_extension`.

No triangulation of `X` is needed.  Let `R` be the retraction of a neighbourhood of `X` in `ℝ^ι`,
and `r` that of a neighbourhood of `A` in `X`.  Take the cells of a fine grid that lie near `X`, and
among them those that `R` sends to the neighbourhood of `A`.  On these the map is given by
`f ∘ r ∘ R`.  It extends to the other cells one after the other (`exists_carried`), and the result
is restricted to `X`.

* `WeaklyContractible.exists_equivariant_extension`: the same for maps that are compatible with a
  group acting on a covering of `X`.
* `WeaklyContractible.exists_extension_of_covering`: the same for maps from `X` to a space that has
  a weakly contractible covering space.  Here the lifted map has to be given over a neighbourhood
  of `A`.
* `WeaklyContractible.homotopic`: two maps from `X` to a weakly contractible space are homotopic.
* `nullhomotopic_of_loops`: let `X` also be path connected and locally path connected, and let
  `T → Z` be a surjective covering map with `T` weakly contractible.  A map from `X` to `Z` that
  makes all loops contractible is homotopic to a constant map.

Compact manifolds and finite complexes are neighbourhood retracts of this kind; here this is not
proved, and it is a hypothesis.
-/

@[expose] public noncomputable section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Metric Topology
open scoped unitInterval

/-! ## Neighbourhood retracts -/

section Retracts

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- `X` is a neighbourhood retract of a space `ℝ^ι` of finite dimension: `e` embeds it, and `R`
retracts the open set `U` to it. -/
def IsEuclideanRetract (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (e : C(X, ι → ℝ)) (U : Set (ι → ℝ)) (R : (ι → ℝ) → X),
    IsOpen U ∧ ContinuousOn R U ∧ ∀ x, e x ∈ U ∧ R (e x) = x

/-- The set `A` is a retract of an open neighbourhood. -/
def IsNbhdRetract (A : Set X) : Prop :=
  ∃ (O : Set X) (r : X → X), IsOpen O ∧ A ⊆ O ∧ ContinuousOn r O ∧ MapsTo r O A ∧ ∀ a ∈ A, r a = a

theorem isEuclideanRetract_interval : IsEuclideanRetract I := by
  have h : Continuous fun z : Unit → ℝ ↦ projIcc (0 : ℝ) 1 zero_le_one (z ()) :=
    continuous_projIcc.comp (continuous_apply ())
  exact ⟨Unit, inferInstance, ⟨fun t _ ↦ (t : ℝ), continuous_pi fun _ ↦ continuous_subtypeVal⟩,
    univ, fun z ↦ projIcc (0 : ℝ) 1 zero_le_one (z ()), isOpen_univ, h.continuousOn,
    fun t ↦ ⟨mem_univ _, projIcc_val zero_le_one t⟩⟩

theorem IsEuclideanRetract.prod (hX : IsEuclideanRetract X) (hY : IsEuclideanRetract Y) :
    IsEuclideanRetract (X × Y) := by
  obtain ⟨ι, _, e, U, R, hU, hR, he⟩ := hX
  obtain ⟨κ, _, e', U', R', hU', hR', he'⟩ := hY
  have c1 : Continuous fun (z : ι ⊕ κ → ℝ) (i : ι) ↦ z (Sum.inl i) :=
    continuous_pi fun i ↦ continuous_apply (Sum.inl i)
  have c2 : Continuous fun (z : ι ⊕ κ → ℝ) (k : κ) ↦ z (Sum.inr k) :=
    continuous_pi fun k ↦ continuous_apply (Sum.inr k)
  have c3 : Continuous fun (p : X × Y) ↦ (Sum.elim (e p.1) (e' p.2) : ι ⊕ κ → ℝ) := by
    refine continuous_pi ?_
    rintro (i | k)
    · exact (continuous_apply i).comp (e.continuous.comp continuous_fst)
    · exact (continuous_apply k).comp (e'.continuous.comp continuous_snd)
  let W : Set (ι ⊕ κ → ℝ) := {z | (fun i ↦ z (Sum.inl i)) ∈ U ∧ (fun k ↦ z (Sum.inr k)) ∈ U'}
  have hW : IsOpen W := (hU.preimage c1).inter (hU'.preimage c2)
  have d1 : ContinuousOn (fun z : ι ⊕ κ → ℝ ↦ R fun i ↦ z (Sum.inl i)) W := by
    have h : MapsTo (fun (z : ι ⊕ κ → ℝ) (i : ι) ↦ z (Sum.inl i)) W U := fun z hz ↦ hz.1
    exact hR.comp c1.continuousOn h
  have d2 : ContinuousOn (fun z : ι ⊕ κ → ℝ ↦ R' fun k ↦ z (Sum.inr k)) W := by
    have h : MapsTo (fun (z : ι ⊕ κ → ℝ) (k : κ) ↦ z (Sum.inr k)) W U' := fun z hz ↦ hz.2
    exact hR'.comp c2.continuousOn h
  refine ⟨ι ⊕ κ, inferInstance, ⟨_, c3⟩, W,
    fun z ↦ (R fun i ↦ z (Sum.inl i), R' fun k ↦ z (Sum.inr k)), hW, d1.prodMk d2, ?_⟩
  rintro ⟨x, y⟩
  exact ⟨⟨(he x).1, (he' y).1⟩, Prod.ext (he x).2 (he' y).2⟩

end Retracts

/-! ## The grid -/

section Grid

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- A compact neighbourhood retract of `ℝ^ι` lies in a finite complex `K` of cells, with a map `ρ`
from `K` back to `X`.  For a closed set `A` with a neighbourhood `O` there is a subcomplex `L` that
contains `A` and that `ρ` sends to `O`. -/
theorem exists_grid (hX : IsEuclideanRetract X) {A O : Set X} (hA : IsClosed A) (hO : IsOpen O)
    (hAO : A ⊆ O) : ∃ (ι : Type) (_ : Fintype ι) (K L : Finset (ι → ℤ)) (j : C(X, ι → ℝ))
      (ρ : (ι → ℝ) → X), (∀ c ∈ K, ∀ d, Face d c → d ∈ K) ∧ L ⊆ K ∧
        (∀ c ∈ L, ∀ d, Face d c → d ∈ L) ∧ ContinuousOn ρ (⋃ c ∈ K, cell c) ∧
        (∀ c ∈ L, MapsTo ρ (cell c) O) ∧ (∀ x, ρ (j x) = x ∧ ∃ c ∈ K, j x ∈ cell c) ∧
        ∀ x ∈ A, ∃ c ∈ L, j x ∈ cell c := by
  classical
  obtain ⟨ι, _, e, U, R, hU, hR, he⟩ := hX
  -- neighbourhoods of `X` and of `A` in `ℝ^ι`
  have hE : IsCompact (range e) := isCompact_range e.continuous
  have hEU : range e ⊆ U := by
    rintro _ ⟨x, rfl⟩
    exact (he x).1
  have hUO : IsOpen (U ∩ R ⁻¹' O) := hR.isOpen_inter_preimage hU hO
  have hA1 : IsCompact (e '' A) := hA.isCompact.image e.continuous
  have hAU : e '' A ⊆ U ∩ R ⁻¹' O := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨(he a).1, ?_⟩
    change R (e a) ∈ O
    rw [(he a).2]
    exact hAO ha
  obtain ⟨δ₁, hδ₁, h1⟩ := hE.exists_thickening_subset_open hU hEU
  obtain ⟨δ₂, hδ₂, h2⟩ := hA1.exists_thickening_subset_open hUO hAU
  obtain ⟨C, -, hC⟩ := hE.isBounded.exists_pos_norm_le
  -- the scale: the grid divided by `N`
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / min δ₁ δ₂)
  have hN0 : (0 : ℝ) < N := (div_pos two_pos hδ).trans hN
  have hNδ : 2 / (N : ℝ) < min δ₁ δ₂ := by
    have h3 := (div_lt_iff₀ hδ).1 hN
    rw [div_lt_iff₀ hN0, mul_comm]
    exact h3
  let q : (ι → ℝ) → (ι → ℝ) := fun z ↦ (N : ℝ)⁻¹ • z
  have hq : Continuous q := continuous_const_smul (N : ℝ)⁻¹
  have hqe : ∀ x, q ((N : ℝ) • e x) = e x := fun x ↦ inv_smul_smul₀ hN0.ne' (e x)
  have hclose : ∀ (c : ι → ℤ) (z w : ι → ℝ), z ∈ cell c → w ∈ cell c →
      dist (q w) (q z) ≤ 2 / N := by
    intro c z w hz hw
    refine (dist_pi_le_iff (by positivity)).2 fun i ↦ ?_
    obtain ⟨h3, h4⟩ := abs_le.1 ((hz i).trans (width_le_one (c i)))
    obtain ⟨h5, h6⟩ := abs_le.1 ((hw i).trans (width_le_one (c i)))
    have h7 : |w i - z i| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    change dist ((N : ℝ)⁻¹ * w i) ((N : ℝ)⁻¹ * z i) ≤ 2 / N
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hN0), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h7 (inv_pos.2 hN0).le
  -- the cells near `X`, and those near `A`
  obtain ⟨M, hM⟩ := exists_nat_gt ((N : ℝ) * C)
  obtain ⟨K, hK⟩ : ∃ K : Finset (ι → ℤ), ∀ c, c ∈ K ↔
      (∀ i, |c i| ≤ 2 * (M : ℤ)) ∧ ∀ z ∈ cell c, q z ∈ U := by
    refine ⟨(Fintype.piFinset fun _ : ι ↦ Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ))).filter
      fun c ↦ ∀ z ∈ cell c, q z ∈ U, fun c ↦ ?_⟩
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
    rw [Finset.mem_Icc, abs_le]
  obtain ⟨L, hL⟩ : ∃ L : Finset (ι → ℤ), ∀ c, c ∈ L ↔ c ∈ K ∧ ∀ z ∈ cell c, R (q z) ∈ O :=
    ⟨K.filter fun c ↦ ∀ z ∈ cell c, R (q z) ∈ O, fun c ↦ Finset.mem_filter⟩
  have hKf : ∀ c ∈ K, ∀ d, Face d c → d ∈ K := by
    intro c hc d hd
    obtain ⟨h3, h4⟩ := (hK c).1 hc
    exact (hK d).2 ⟨fun i ↦ hd.abs_le (h3 i), fun z hz ↦ h4 z (hd.cell_subset hz)⟩
  have hLf : ∀ c ∈ L, ∀ d, Face d c → d ∈ L := by
    intro c hc d hd
    obtain ⟨h3, h4⟩ := (hL c).1 hc
    exact (hL d).2 ⟨hKf c h3 d hd, fun z hz ↦ h4 z (hd.cell_subset hz)⟩
  -- they cover `X` and `A`
  have hcov : ∀ x, ∃ c ∈ K, (N : ℝ) • e x ∈ cell c ∧ (x ∈ A → c ∈ L) := by
    intro x
    obtain ⟨c, hc, hcM⟩ := exists_mem_cell ((N : ℝ) • e x)
    have h3 : ∀ z ∈ cell c, dist (q z) (e x) < min δ₁ δ₂ := by
      intro z hz
      have h4 := hclose c _ z hc hz
      rw [hqe] at h4
      exact h4.trans_lt hNδ
    have hcK : c ∈ K := by
      refine (hK c).2 ⟨fun i ↦ (hcM i M).1 ?_, fun z hz ↦ h1 (mem_thickening_iff.2
        ⟨e x, mem_range_self x, (h3 z hz).trans_le (min_le_left _ _)⟩)⟩
      have h4 : ‖e x i‖ ≤ C := (norm_le_pi_norm (e x) i).trans (hC _ (mem_range_self x))
      rw [Real.norm_eq_abs] at h4
      have h5 : (N : ℝ) * |e x i| ≤ N * C := mul_le_mul_of_nonneg_left h4 hN0.le
      have h6 : (0 : ℝ) ≤ M := M.cast_nonneg
      change |(N : ℝ) * e x i| ≤ 2 * ((M : ℤ) : ℝ)
      rw [abs_mul, abs_of_pos hN0, Int.cast_natCast]
      linarith
    exact ⟨c, hcK, hc, fun hx ↦ (hL c).2 ⟨hcK, fun z hz ↦ (h2 (mem_thickening_iff.2
      ⟨e x, mem_image_of_mem e hx, (h3 z hz).trans_le (min_le_right _ _)⟩)).2⟩⟩
  have hqU : MapsTo q (⋃ c ∈ K, cell c) U := by
    intro z hz
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hz
    exact ((hK c).1 hc).2 z hzc
  refine ⟨ι, inferInstance, K, L, ⟨fun x ↦ (N : ℝ) • e x, e.continuous.const_smul (N : ℝ)⟩,
    fun z ↦ R (q z), hKf, fun c hc ↦ ((hL c).1 hc).1, hLf, hR.comp hq.continuousOn hqU,
    fun c hc z hz ↦ ((hL c).1 hc).2 z hz, fun x ↦ ⟨?_, ?_⟩, fun x hx ↦ ?_⟩
  · change R (q ((N : ℝ) • e x)) = x
    rw [hqe, (he x).2]
  · obtain ⟨c, hc, h3, -⟩ := hcov x
    exact ⟨c, hc, h3⟩
  · obtain ⟨c, -, h3, h4⟩ := hcov x
    exact ⟨c, h4 hx, h3⟩

end Grid

/-! ## The extension theorem -/

section Extension

variable {X T : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace T]

/-- **Extension of maps into weakly contractible sets.** -/
theorem WeaklyContractible.exists_extension (hX : IsEuclideanRetract X) {A : Set X}
    (hA : IsClosed A) (hA' : IsNbhdRetract A) {s : Set T} (hs : WeaklyContractible s) {f : X → T}
    (hf : ContinuousOn f A) (hfs : MapsTo f A s) :
    ∃ g : C(X, T), (∀ x, g x ∈ s) ∧ ∀ a ∈ A, g a = f a := by
  obtain ⟨O, r, hO, hAO, hr, hrA, hr1⟩ := hA'
  obtain ⟨ι, _, K, L, j, ρ, hK, hLK, hL, hρ, hρO, hj, hjA⟩ := exists_grid hX hA hO hAO
  -- the map on the cells near `A`
  let f' : (ι → ℝ) → T := fun z ↦ f (r (ρ z))
  have hsub : (⋃ c ∈ L, cell c) ⊆ ⋃ c ∈ K, cell c := by
    intro z hz
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨c, hLK hc, hzc⟩
  have hO' : MapsTo ρ (⋃ c ∈ L, cell c) O := by
    intro z hz
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hz
    exact hρO c hc hzc
  have hf' : ContinuousOn f' (⋃ c ∈ L, cell c) :=
    hf.comp (hr.comp (hρ.mono hsub) hO') fun z hz ↦ hrA (hO' hz)
  have hfs' : ∀ c ∈ L, MapsTo f' (cell c) s := fun c hc z hz ↦ hfs (hrA (hρO c hc hz))
  -- extend it to all cells, and restrict
  obtain ⟨g, hg, hgs, hgf⟩ := exists_carried (fun _ ↦ s) (fun _ _ _ ↦ Subset.rfl) K hK
    (fun _ _ ↦ hs) _ L f' rfl hLK hL hf' hfs'
  have hmaps : ∀ x, j x ∈ ⋃ c ∈ K, cell c := by
    intro x
    obtain ⟨-, c, hc, h⟩ := hj x
    exact mem_iUnion₂.2 ⟨c, hc, h⟩
  have hG : Continuous fun x ↦ g (j x) := hg.comp_continuous j.continuous hmaps
  refine ⟨⟨_, hG⟩, fun x ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨-, c, hc, h⟩ := hj x
    exact hgs c hc h
  · obtain ⟨c, hc, h⟩ := hjA a ha
    have h5 : g (j a) = f' (j a) := hgf (mem_iUnion₂.2 ⟨c, hc, h⟩)
    have h6 : f' (j a) = f a := by
      change f (r (ρ (j a))) = f a
      rw [(hj a).1, hr1 a ha]
    exact h5.trans h6

/-! ## Homotopies -/

omit [CompactSpace X] in
/-- Two maps, one for the first half of the interval and one for the second. -/
theorem continuousOn_halves {a b : I × X → T} (ha : Continuous a) (hb : Continuous b) :
    ContinuousOn (fun p ↦ if (p.1 : ℝ) < 1 / 2 then a p else b p) {p | (p.1 : ℝ) ≠ 1 / 2} := by
  have h0 : Continuous fun p : I × X ↦ (p.1 : ℝ) := continuous_subtypeVal.comp continuous_fst
  intro p hp
  have hp' : (p.1 : ℝ) ≠ 1 / 2 := hp
  rcases lt_or_gt_of_ne hp' with h | h
  · have h1 : ∀ᶠ p' : I × X in 𝓝 p, (p'.1 : ℝ) < 1 / 2 :=
      (isOpen_lt h0 continuous_const).mem_nhds h
    have h2 : (fun p : I × X ↦ if (p.1 : ℝ) < 1 / 2 then a p else b p) =ᶠ[𝓝 p] a :=
      h1.mono fun p' hp' ↦ if_pos hp'
    exact (ha.continuousAt.congr h2.symm).continuousWithinAt
  · have h1 : ∀ᶠ p' : I × X in 𝓝 p, 1 / 2 < (p'.1 : ℝ) :=
      (isOpen_lt continuous_const h0).mem_nhds h
    have h2 : (fun p : I × X ↦ if (p.1 : ℝ) < 1 / 2 then a p else b p) =ᶠ[𝓝 p] b :=
      h1.mono fun p' hp' ↦ if_neg (not_lt.2 (le_of_lt hp'))
    exact (hb.continuousAt.congr h2.symm).continuousWithinAt

/-- **Two maps to a weakly contractible space are homotopic.** -/
theorem WeaklyContractible.homotopic (hX : IsEuclideanRetract X)
    (hT : WeaklyContractible (univ : Set T)) (f₀ f₁ : C(X, T)) : f₀.Homotopic f₁ := by
  have h0 : Continuous fun p : I × X ↦ (p.1 : ℝ) := continuous_subtypeVal.comp continuous_fst
  have e0 : ((0 : I) : ℝ) < 1 / 2 := by
    change (0 : ℝ) < 1 / 2
    norm_num
  have e1 : ¬ ((1 : I) : ℝ) < 1 / 2 := by
    change ¬ (1 : ℝ) < 1 / 2
    norm_num
  -- the two ends of the cylinder
  let A : Set (I × X) := {p | p.1 = 0} ∪ {p | p.1 = 1}
  have hA : IsClosed A := (isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_fst continuous_const)
  have hAO : A ⊆ {p : I × X | (p.1 : ℝ) ≠ 1 / 2} := by
    rintro ⟨t, x⟩ (ht | ht)
    · have ht' : t = 0 := ht
      subst ht'
      exact e0.ne
    · have ht' : t = 1 := ht
      subst ht'
      exact fun h ↦ e1 (by
        change (1 : ℝ) = 1 / 2 at h
        norm_num at h)
  have hA' : IsNbhdRetract A := by
    refine ⟨{p | (p.1 : ℝ) ≠ 1 / 2}, fun p ↦ if (p.1 : ℝ) < 1 / 2 then (0, p.2) else (1, p.2),
      isOpen_ne_fun h0 continuous_const, hAO,
      continuousOn_halves (continuous_const.prodMk continuous_snd)
        (continuous_const.prodMk continuous_snd), fun p _ ↦ ?_, ?_⟩
    · by_cases h : (p.1 : ℝ) < 1 / 2
      · simp only [if_pos h]
        exact Or.inl rfl
      · simp only [if_neg h]
        exact Or.inr rfl
    · rintro ⟨t, x⟩ (ht | ht)
      · have ht' : t = 0 := ht
        subst ht'
        exact if_pos e0
      · have ht' : t = 1 := ht
        subst ht'
        exact if_neg e1
  obtain ⟨H, -, hH⟩ := WeaklyContractible.exists_extension (isEuclideanRetract_interval.prod hX)
    hA hA' hT (f := fun p ↦ if (p.1 : ℝ) < 1 / 2 then f₀ p.2 else f₁ p.2)
    ((continuousOn_halves (f₀.continuous.comp continuous_snd)
      (f₁.continuous.comp continuous_snd)).mono hAO) fun _ _ ↦ mem_univ _
  exact ⟨{
    toFun := H
    continuous_toFun := H.continuous
    map_zero_left := fun x ↦ (hH (0, x) (Or.inl rfl)).trans (if_pos e0)
    map_one_left := fun x ↦ (hH (1, x) (Or.inr rfl)).trans (if_neg e1) }⟩

/-- **A map that makes all loops contractible is null-homotopic**, if `X` is path connected and
locally path connected and the target has a weakly contractible covering space. -/
theorem nullhomotopic_of_loops (hX : IsEuclideanRetract X) [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] {Z : Type*} [TopologicalSpace Z] {q : T → Z}
    (hq : IsCoveringMap q) (hq' : Function.Surjective q) (hT : WeaklyContractible (univ : Set T))
    (f : C(X, Z)) (x₀ : X)
    (hf : ∀ γ : Path x₀ x₀, (γ.map f.continuous).Homotopic (Path.refl (f x₀))) :
    f.Nullhomotopic := by
  obtain ⟨t₀, ht₀⟩ := hq' (f x₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hq.existsUnique_continuousMap_lifts_of_range_le (f := f) (a₀ := x₀)
    (e₀ := t₀) ht₀ (by
      rintro _ ⟨g, rfl⟩
      obtain ⟨γ, hγ⟩ : ∃ γ : Path x₀ x₀,
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g :=
        (Path.Homotopic.Quotient.mk_surjective g.toPath).imp fun _ h ↦
          congrArg FundamentalGroup.fromPath h
      subst hγ
      have h1 : FundamentalGroup.map f x₀
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
        have h0 := Path.Homotopic.Quotient.eq.mpr (hf γ)
        exact congrArg FundamentalGroup.fromPath h0
      rw [h1]
      exact one_mem _)
  have h2 : (⟨q, hq.continuous⟩ : C(T, Z)).comp F = f := ContinuousMap.ext fun x ↦ congrFun hF x
  have h3 : F.Homotopic (ContinuousMap.const X t₀) := WeaklyContractible.homotopic hX hT F _
  refine ⟨q t₀, ?_⟩
  have h4 := (ContinuousMap.Homotopic.refl (⟨q, hq.continuous⟩ : C(T, Z))).comp h3
  rw [h2] at h4
  exact h4

end Extension

/-! ## Extension on coverings

Let `p : X' → X` be a covering with group `M`, and let `M` act on the weakly contractible space `T`.
A map `X' → T` that is compatible with `M` is given over a neighbourhood of `A`; it is extended to
`X'`.  If `T` is the covering space of `Z`, this extends a map from `A` to `Z`, whose higher
homotopy groups vanish, as soon as there is no obstruction in the fundamental groups. -/

section PullOver

variable {B X' X : Type*} {p : X' → X} {ρ : B → X}

/-- the points of the covering `p`, pulled back along `ρ`, that lie over the set `S` -/
def pullOver (p : X' → X) (ρ : B → X) (S : Set B) : Set (B × X') :=
  {y | p y.2 = ρ y.1} ∩ {y | y.1 ∈ S}

theorem mem_pullOver {S : Set B} {y : B × X'} :
    y ∈ pullOver p ρ S ↔ p y.2 = ρ y.1 ∧ y.1 ∈ S := Iff.rfl

end PullOver

section Cells

variable {ι : Type} [Fintype ι]

/-- Induction over the cells of a finite complex `K`, from a subcomplex `L` on. -/
theorem cell_induction {P : Finset (ι → ℤ) → Prop} (K : Finset (ι → ℤ))
    (hK : ∀ c ∈ K, ∀ d, Face d c → d ∈ K)
    (step : ∀ (c : ι → ℤ) (L : Finset (ι → ℤ)), c ∈ K → c ∉ L → L ⊆ K →
      (∀ a ∈ L, ∀ d, Face d a → d ∈ L) → (∀ d, Face d c → d ≠ c → d ∈ L) → P L → P (insert c L))
    (n : ℕ) : ∀ L : Finset (ι → ℤ), (K \ L).card = n → L ⊆ K →
      (∀ c ∈ L, ∀ d, Face d c → d ∈ L) → P L → P K := by
  induction n with
  | zero =>
    intro L hn hLK _ hP
    have h : L = K := Finset.Subset.antisymm hLK
      (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn))
    rwa [h] at hP
  | succ n ih =>
    intro L hn hLK hL hP
    have hne : (K \ L).Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image (K \ L) cellDim hne
    have hc' := Finset.mem_sdiff.1 hc
    have hfaces : ∀ d, Face d c → d ≠ c → d ∈ L := fun d hd hdc ↦ by_contra fun hdL ↦
      absurd (hmin d (Finset.mem_sdiff.2 ⟨hK c hc'.1 d hd, hdL⟩)) (not_le.2 (hd.cellDim_lt hdc))
    have hcard : (K \ insert c L).card = n := by
      have h := Finset.card_erase_of_mem hc
      rw [Finset.sdiff_insert]
      omega
    refine ih (insert c L) hcard (Finset.insert_subset hc'.1 hLK) ?_
      (step c L hc'.1 hc'.2 hLK hL hfaces hP)
    intro a ha d hd
    rcases Finset.mem_insert.1 ha with hac | ha
    · rw [hac] at hd
      by_cases h : d = c
      · rw [h]
        exact Finset.mem_insert_self c L
      · exact Finset.mem_insert_of_mem (hfaces d hd h)
    · exact Finset.mem_insert_of_mem (hL a ha d hd)

/-- A map that is continuous on two relatively closed parts is continuous on their union. -/
theorem continuousOn_inter_union {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : Y → Z} {D C₁ C₂ : Set Y} (h₁ : IsClosed C₁) (h₂ : IsClosed C₂)
    (H₁ : ContinuousOn f (D ∩ C₁)) (H₂ : ContinuousOn f (D ∩ C₂)) :
    ContinuousOn f (D ∩ (C₁ ∪ C₂)) := by
  rw [inter_union_distrib_left]
  intro y hy
  have hD : y ∈ D := hy.elim (fun h ↦ h.1) fun h ↦ h.1
  have k : ∀ C : Set Y, IsClosed C → ContinuousOn f (D ∩ C) → ContinuousWithinAt f (D ∩ C) y := by
    intro C hC H
    by_cases h : y ∈ C
    · exact H y ⟨hD, h⟩
    · exact continuousWithinAt_of_notMem_closure fun h' ↦
        h (closure_minimal inter_subset_right hC h')
  exact (k C₁ h₁ H₁).union (k C₂ h₂ H₂)

variable {M X' X T : Type*} [Group M] [TopologicalSpace X'] [MulAction M X'] [TopologicalSpace X]
  [TopologicalSpace T] [MulAction M T] {p : X' → X} {ρ : (ι → ℝ) → X}

/-- Over a cell the covering has a section. -/
theorem exists_section {κ : Type} [Fintype κ] {θ : (κ → ℝ) → X} (hp : IsQuotientCoveringMap p M)
    (c : κ → ℤ) (hθ : ContinuousOn θ (cell c)) :
    ∃ S : C(κ → ℝ, X'), ∀ z ∈ cell c, p (S z) = θ z := by
  -- the retraction of the space to the cell
  let r : (κ → ℝ) → (κ → ℝ) := fun z i ↦
    max ((c i : ℝ) - width (c i)) (min ((c i : ℝ) + width (c i)) (z i))
  have hr : Continuous r := continuous_pi fun i ↦
    continuous_const.max (continuous_const.min (continuous_apply i))
  have hrc : ∀ z, r z ∈ cell c := by
    intro z i
    have h1 := width_nonneg (c i)
    have h2 : (c i : ℝ) - width (c i) ≤ r z i := le_max_left _ _
    have h3 : r z i ≤ (c i : ℝ) + width (c i) := max_le (by linarith) (min_le_left _ _)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hr1 : ∀ z ∈ cell c, r z = z := by
    intro z hz
    funext i
    obtain ⟨h1, h2⟩ := abs_le.1 (hz i)
    have h3 : z i ≤ (c i : ℝ) + width (c i) := by linarith
    have h4 : (c i : ℝ) - width (c i) ≤ z i := by linarith
    change max ((c i : ℝ) - width (c i)) (min ((c i : ℝ) + width (c i)) (z i)) = z i
    rw [min_eq_right h3, max_eq_right h4]
  let k : C(κ → ℝ, X) := ⟨fun z ↦ θ (r z), hθ.comp_continuous hr hrc⟩
  obtain ⟨e₀, he₀⟩ := hp.surjective (k 0)
  obtain ⟨S, ⟨-, hS⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts k 0 e₀ he₀
  refine ⟨S, fun z hz ↦ ?_⟩
  have h : p (S z) = θ (r z) := congrFun hS z
  rw [h, hr1 z hz]

/-- The step from a closed set `Λ` to its union with a cell. -/
theorem exists_extension_over_cell [ContinuousConstSMul M T] (hp : IsQuotientCoveringMap p M)
    (hT : WeaklyContractible (univ : Set T)) (c : ι → ℤ) (hρ : ContinuousOn ρ (cell c))
    {Λ : Set (ι → ℝ)} (hΛ : IsClosed Λ) (hc : rim c ⊆ Λ) (hc' : cell c ∩ Λ ⊆ rim c)
    {f : (ι → ℝ) × X' → T} (hf : ContinuousOn f (pullOver p ρ Λ))
    (hfm : ∀ y ∈ pullOver p ρ Λ, ∀ m : M, f (y.1, m • y.2) = m • f y) :
    ∃ g : (ι → ℝ) × X' → T, ContinuousOn g (pullOver p ρ (cell c ∪ Λ)) ∧
      (∀ y ∈ pullOver p ρ (cell c ∪ Λ), ∀ m : M, g (y.1, m • y.2) = m • g y) ∧
      EqOn g f (pullOver p ρ Λ) := by
  classical
  have hfree := hp.isCancelSMul
  have hsmul := hp.toContinuousConstSMul
  obtain ⟨S, hS⟩ := exists_section hp c hρ
  -- along the section, extend from the boundary of the cell to the cell
  have hm : MapsTo (fun z : ι → ℝ ↦ (z, S z)) (rim c) (pullOver p ρ Λ) :=
    fun z hz ↦ ⟨hS z hz.1, hc hz⟩
  obtain ⟨g, hg, -, hgf⟩ := exists_extension_cell hT c (fun z ↦ f (z, S z))
    (hf.comp (continuous_id.prodMk S.continuous).continuousOn hm) fun _ _ ↦ mem_univ _
  -- the element of the group that leads from the section to a point
  have h0 : ∀ y : (ι → ℝ) × X', ∃ m : M, y ∈ pullOver p ρ (cell c) → m • S y.1 = y.2 := by
    intro y
    by_cases hy : y ∈ pullOver p ρ (cell c)
    · have h1 : p y.2 = p (S y.1) := Eq.trans hy.1 (hS y.1 hy.2).symm
      obtain ⟨m, hm⟩ := MulAction.mem_orbit_iff.mp (hp.apply_eq_iff_mem_orbit.mp h1)
      exact ⟨m, fun _ ↦ hm⟩
    · exact ⟨1, fun h ↦ absurd h hy⟩
  choose δ hδ using h0
  let G : (ι → ℝ) × X' → T := fun y ↦ δ y • g y.1
  have hG : ContinuousOn G (pullOver p ρ (cell c)) := by
    intro y hy
    obtain ⟨U, hU, hd⟩ := hp.disjoint y.2
    have hU' : U ∈ 𝓝 (δ y • S y.1) := by
      rw [hδ y hy]
      exact hU
    have c1 : Continuous fun y' : (ι → ℝ) × X' ↦ δ y • S y'.1 :=
      (S.continuous.comp continuous_fst).const_smul (δ y)
    have hU1 : ∀ᶠ y' : (ι → ℝ) × X' in 𝓝 y, y'.2 ∈ U :=
      continuous_snd.continuousAt.preimage_mem_nhds hU
    have hU2 : ∀ᶠ y' : (ι → ℝ) × X' in 𝓝 y, δ y • S y'.1 ∈ U :=
      c1.continuousAt.preimage_mem_nhds hU'
    have hfst : MapsTo Prod.fst (pullOver p ρ (cell c)) (cell c) := fun y' hy' ↦ hy'.2
    have h3 : ContinuousWithinAt (fun y' : (ι → ℝ) × X' ↦ δ y • g y'.1)
        (pullOver p ρ (cell c)) y :=
      ((hg.comp continuous_fst.continuousOn hfst).const_smul (δ y)) y hy
    refine h3.congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU1,
      mem_nhdsWithin_of_mem_nhds hU2] with y' hy' h4 h5
    have h6 : (δ y' * (δ y)⁻¹) • (δ y • S y'.1) = y'.2 := by
      rw [mul_smul, inv_smul_smul]
      exact hδ y' hy'
    have h7 : δ y' * (δ y)⁻¹ = 1 := hd _ ⟨y'.2, ⟨δ y • S y'.1, h5, h6⟩, h4⟩
    change δ y' • g y'.1 = δ y • g y'.1
    rw [mul_inv_eq_one.1 h7]
  -- both maps together
  let f' : (ι → ℝ) × X' → T := fun y ↦ if y.1 ∈ cell c then G y else f y
  have h1 : ∀ y : (ι → ℝ) × X', y.1 ∈ cell c → f' y = δ y • g y.1 := fun y hy ↦ if_pos hy
  have h2 : EqOn f' f (pullOver p ρ Λ) := by
    intro y hy
    by_cases hyc : y.1 ∈ cell c
    · have hy' : y ∈ pullOver p ρ (cell c) := ⟨hy.1, hyc⟩
      have h3 : g y.1 = f (y.1, S y.1) := hgf (hc' ⟨hyc, hy.2⟩)
      have h4 : (y.1, S y.1) ∈ pullOver p ρ Λ := ⟨hS y.1 hyc, hy.2⟩
      have h5 : f (y.1, δ y • S y.1) = δ y • f (y.1, S y.1) := hfm _ h4 (δ y)
      rw [hδ y hy'] at h5
      rw [h1 y hyc, h3]
      exact h5.symm
    · exact if_neg hyc
  refine ⟨f', ?_, ?_, h2⟩
  · have h3 : ContinuousOn f' ({y | p y.2 = ρ y.1} ∩ (Prod.fst ⁻¹' cell c ∪ Prod.fst ⁻¹' Λ)) :=
      continuousOn_inter_union ((isClosed_cell c).preimage continuous_fst)
        (hΛ.preimage continuous_fst) (hG.congr fun y hy ↦ h1 y hy.2) (hf.congr h2)
    exact h3
  · intro y hy m
    have hym : p (m • y.2) = ρ y.1 := (hp.map_smul m).trans hy.1
    rcases hy.2 with hyc | hyΛ
    · have hy' : y ∈ pullOver p ρ (cell c) := ⟨hy.1, hyc⟩
      have hy'' : (y.1, m • y.2) ∈ pullOver p ρ (cell c) := ⟨hym, hyc⟩
      have h3 : δ (y.1, m • y.2) • S y.1 = (m * δ y) • S y.1 := by
        rw [mul_smul, hδ y hy']
        exact hδ (y.1, m • y.2) hy''
      have h4 : δ (y.1, m • y.2) = m * δ y := IsCancelSMul.right_cancel _ _ (S y.1) h3
      have h5 : f' (y.1, m • y.2) = δ (y.1, m • y.2) • g y.1 := h1 (y.1, m • y.2) hyc
      rw [h5, h1 y hyc, h4, mul_smul]
    · have hy' : y ∈ pullOver p ρ Λ := ⟨hy.1, hyΛ⟩
      have hy'' : (y.1, m • y.2) ∈ pullOver p ρ Λ := ⟨hym, hyΛ⟩
      rw [h2 hy'', h2 hy']
      exact hfm y hy' m

/-- The extension from a subcomplex `L` to the complex `K`. -/
theorem exists_equivariant_carried [ContinuousConstSMul M T] (hp : IsQuotientCoveringMap p M)
    (hT : WeaklyContractible (univ : Set T)) (K L : Finset (ι → ℤ))
    (hK : ∀ c ∈ K, ∀ d, Face d c → d ∈ K) (hLK : L ⊆ K) (hL : ∀ c ∈ L, ∀ d, Face d c → d ∈ L)
    (hρ : ContinuousOn ρ (⋃ c ∈ K, cell c)) {f : (ι → ℝ) × X' → T}
    (hf : ContinuousOn f (pullOver p ρ (⋃ c ∈ L, cell c)))
    (hfm : ∀ y ∈ pullOver p ρ (⋃ c ∈ L, cell c), ∀ m : M, f (y.1, m • y.2) = m • f y) :
    ∃ g : (ι → ℝ) × X' → T, ContinuousOn g (pullOver p ρ (⋃ c ∈ K, cell c)) ∧
      (∀ y ∈ pullOver p ρ (⋃ c ∈ K, cell c), ∀ m : M, g (y.1, m • y.2) = m • g y) ∧
      EqOn g f (pullOver p ρ (⋃ c ∈ L, cell c)) := by
  let P : Finset (ι → ℤ) → Prop := fun L' ↦ L ⊆ L' ∧ ∃ g : (ι → ℝ) × X' → T,
    ContinuousOn g (pullOver p ρ (⋃ c ∈ L', cell c)) ∧
      (∀ y ∈ pullOver p ρ (⋃ c ∈ L', cell c), ∀ m : M, g (y.1, m • y.2) = m • g y) ∧
      EqOn g f (pullOver p ρ (⋃ c ∈ L, cell c))
  have step : ∀ (c : ι → ℤ) (L' : Finset (ι → ℤ)), c ∈ K → c ∉ L' → L' ⊆ K →
      (∀ a ∈ L', ∀ d, Face d a → d ∈ L') → (∀ d, Face d c → d ≠ c → d ∈ L') → P L' →
      P (insert c L') := by
    rintro c L' hcK hcL hLK' hL' hfaces ⟨hLL, g, hg, hgm, hgf⟩
    have hcρ : ContinuousOn ρ (cell c) :=
      hρ.mono fun z hz ↦ mem_iUnion₂.2 ⟨c, hcK, hz⟩
    have hΛ : IsClosed (⋃ d ∈ L', cell d) := isClosed_biUnion_finset fun d _ ↦ isClosed_cell d
    have hrim : rim c ⊆ ⋃ d ∈ L', cell d := by
      intro x hx
      obtain ⟨d, hd, hdc, hxd⟩ := exists_face_of_mem_rim hx
      exact mem_iUnion₂.2 ⟨d, hfaces d hd hdc, hxd⟩
    have hrim' : cell c ∩ (⋃ d ∈ L', cell d) ⊆ rim c := by
      rintro x ⟨hxc, hx⟩
      obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 hx
      exact mem_rim_of_mem_cell hxc hxd fun h ↦ hcL (hL' d hd c h)
    obtain ⟨g', hg', hgm', hgf'⟩ := exists_extension_over_cell hp hT c hcρ hΛ hrim hrim' hg hgm
    refine ⟨hLL.trans (Finset.subset_insert c L'), g', ?_⟩
    rw [Finset.set_biUnion_insert]
    refine ⟨hg', hgm', fun y hy ↦ ?_⟩
    obtain ⟨hy1, hy2⟩ := mem_pullOver.1 hy
    obtain ⟨d, hd, hyd⟩ := mem_iUnion₂.1 hy2
    have hy' : y ∈ pullOver p ρ (⋃ d ∈ L', cell d) :=
      mem_pullOver.2 ⟨hy1, mem_iUnion₂.2 ⟨d, hLL hd, hyd⟩⟩
    exact (hgf' hy').trans (hgf hy)
  have hP : P L := ⟨Finset.Subset.refl L, f, hf, hfm, fun _ _ ↦ rfl⟩
  have key : P K := cell_induction K hK step _ L rfl hLK hL hP
  exact key.2

end Cells

section Coverings

variable {M X' X T : Type*} [Group M] [TopologicalSpace X'] [MulAction M X'] [TopologicalSpace X]
  [CompactSpace X] [TopologicalSpace T] [MulAction M T] [ContinuousConstSMul M T] {p : X' → X}

/-- **Extension of maps that are compatible with a group.**  The map `f` is given over a
neighbourhood `O` of the closed set `A`.  If the groups of the two coverings differ, let `M` act on
`T` by a homomorphism. -/
theorem WeaklyContractible.exists_equivariant_extension (hX : IsEuclideanRetract X)
    (hp : IsQuotientCoveringMap p M) (hT : WeaklyContractible (univ : Set T)) {A O : Set X}
    (hA : IsClosed A) (hO : IsOpen O) (hAO : A ⊆ O) {f : X' → T} (hf : ContinuousOn f (p ⁻¹' O))
    (hfm : ∀ x ∈ p ⁻¹' O, ∀ m : M, f (m • x) = m • f x) :
    ∃ F : C(X', T), (∀ (m : M) (x : X'), F (m • x) = m • F x) ∧ ∀ x ∈ p ⁻¹' A, F x = f x := by
  obtain ⟨ι, _, K, L, j, ρ, hK, hLK, hL, hρ, hρO, hj, hjA⟩ := exists_grid hX hA hO hAO
  have hm : MapsTo Prod.snd (pullOver p ρ (⋃ c ∈ L, cell c)) (p ⁻¹' O) := by
    intro y hy
    obtain ⟨h1, h2⟩ := mem_pullOver.1 hy
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 h2
    change p y.2 ∈ O
    rw [h1]
    exact hρO c hc hyc
  obtain ⟨g, hg, hgm, hgf⟩ := exists_equivariant_carried (f := fun y ↦ f y.2) hp hT K L hK hLK hL hρ
    (hf.comp continuous_snd.continuousOn hm) fun y hy m ↦ hfm y.2 (hm hy) m
  have hin : ∀ x : X', (j (p x), x) ∈ pullOver p ρ (⋃ c ∈ K, cell c) := by
    intro x
    obtain ⟨h1, c, hc, h⟩ := hj (p x)
    exact mem_pullOver.2 ⟨h1.symm, mem_iUnion₂.2 ⟨c, hc, h⟩⟩
  have hF : Continuous fun x ↦ g (j (p x), x) :=
    hg.comp_continuous ((j.continuous.comp hp.continuous).prodMk continuous_id) hin
  refine ⟨⟨_, hF⟩, fun m x ↦ ?_, fun x hx ↦ ?_⟩
  · change g (j (p (m • x)), m • x) = m • g (j (p x), x)
    rw [hp.map_smul m]
    exact hgm _ (hin x) m
  · obtain ⟨c, hc, h⟩ := hjA (p x) hx
    have h2 : (j (p x), x) ∈ pullOver p ρ (⋃ c ∈ L, cell c) :=
      mem_pullOver.2 ⟨(hj (p x)).1.symm, mem_iUnion₂.2 ⟨c, hc, h⟩⟩
    exact hgf h2

/-- **Extension of maps into a space with a weakly contractible covering space.**  The map `k` on
`A` is covered by `f`, and `f` is given over a neighbourhood of `A`.  Of `q` only this is used:
it is continuous and does not change under `M`. -/
theorem WeaklyContractible.exists_extension_of_covering (hX : IsEuclideanRetract X)
    (hp : IsQuotientCoveringMap p M) (hT : WeaklyContractible (univ : Set T)) {A O : Set X}
    (hA : IsClosed A) (hO : IsOpen O) (hAO : A ⊆ O) {f : X' → T} (hf : ContinuousOn f (p ⁻¹' O))
    (hfm : ∀ x ∈ p ⁻¹' O, ∀ m : M, f (m • x) = m • f x) {Z : Type*} [TopologicalSpace Z]
    {q : T → Z} (hq : Continuous q) (hqm : ∀ (m : M) (t : T), q (m • t) = q t) {k : X → Z}
    (hk : ∀ x ∈ p ⁻¹' A, k (p x) = q (f x)) :
    ∃ (g : C(X, Z)) (F : C(X', T)), (∀ x, g (p x) = q (F x)) ∧
      (∀ (m : M) (x : X'), F (m • x) = m • F x) ∧ ∀ a ∈ A, g a = k a := by
  obtain ⟨F, hFm, hFf⟩ :=
    WeaklyContractible.exists_equivariant_extension hX hp hT hA hO hAO hf hfm
  have hs : ∀ a b : X', p a = p b → q (F a) = q (F b) := by
    intro a b h
    obtain ⟨m, hm⟩ := MulAction.mem_orbit_iff.mp (hp.apply_eq_iff_mem_orbit.mp h)
    rw [← hm, hFm, hqm]
  let G : X → Z := fun x ↦ q (F (Function.surjInv hp.surjective x))
  have hG : ∀ x, G (p x) = q (F x) := fun x ↦
    hs _ _ (Function.surjInv_eq hp.surjective (p x))
  have hGc : Continuous G := by
    refine hp.toIsQuotientMap.continuous_iff.2 ?_
    have h : G ∘ p = fun x ↦ q (F x) := funext hG
    rw [h]
    exact hq.comp F.continuous
  refine ⟨⟨G, hGc⟩, F, hG, hFm, fun a ha ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hp.surjective a
  exact (hG x).trans ((congrArg q (hFf x ha)).trans (hk x ha).symm)

end Coverings

end AsphericalHopfQuestion.Aspherical
