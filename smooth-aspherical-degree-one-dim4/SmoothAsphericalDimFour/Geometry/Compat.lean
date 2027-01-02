/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Tubes
public import SmoothAsphericalDimFour.Geometry.TubeMap

/-!
# Compatible tubes of all simplices (property (2) of `lem:tubes`)

`exists_tubes`: smooth families `σ S x` of right inverses of the functions `w v`, `v ∈ S`, killed by
`dg_q` near the mirrors, such that near the plane of a larger simplex `T` the family of `S` is the
restriction of the family of `T`, taken at the projection.  So `H_S (H_T (e, t''), t') = H_T (e, t' + t'')`.
The families are built by induction down on the size of the simplex.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped BigOperators ContDiff

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Near two compact sets means near their intersection. -/
theorem eventually_cthickening_inter {K₁ K₂ V : Set E} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (hV : IsOpen V) (h : K₁ ∩ K₂ ⊆ V) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, cthickening s K₁ ∩ cthickening s K₂ ⊆ V := by
  have small : ∀ a : ℝ, 0 < a → ∀ᶠ s : ℝ in 𝓝[>] 0, s < a := fun a ha =>
    (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds
  rcases K₁.eq_empty_or_nonempty with e1 | n1
  · exact Eventually.of_forall fun s x hx => by simp [e1] at hx
  rcases K₂.eq_empty_or_nonempty with e2 | n2
  · exact Eventually.of_forall fun s x hx => by simp [e2] at hx
  have near : ∀ (K : Set E), IsCompact K → K.Nonempty → ∀ s : ℝ, 0 ≤ s → ∀ x ∈ cthickening s K,
      infDist x K ≤ s := by
    intro K hK hne s hs x hx
    rw [hK.cthickening_eq_biUnion_closedBall hs] at hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
    exact (infDist_le_dist_of_mem hy).trans (mem_closedBall.1 hxy)
  set C : Set E := cthickening 1 K₁ \ V with hC
  have hCc : IsCompact C := h₁.cthickening.diff hV
  have hs0 : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have sub : ∀ s : ℝ, s < 1 → ∀ x ∈ cthickening s K₁, x ∉ V → x ∈ C := fun s hs x hx hxV =>
    ⟨cthickening_mono hs.le _ hx, hxV⟩
  rcases C.eq_empty_or_nonempty with e | n
  · filter_upwards [small 1 one_pos] with s hs x hx
    by_contra hxV
    have := sub s hs x hx.1 hxV
    rw [e] at this
    exact this
  set f : E → ℝ := fun x => infDist x K₁ + infDist x K₂ with hf
  have hfc : Continuous f := (continuous_infDist_pt K₁).add (continuous_infDist_pt K₂)
  obtain ⟨z, hz, hmin⟩ := hCc.exists_isMinOn n hfc.continuousOn
  have hpos : 0 < f z := by
    have h0 : 0 ≤ f z := add_nonneg infDist_nonneg infDist_nonneg
    refine h0.lt_of_ne fun e => hz.2 (h ?_)
    have := (add_eq_zero_iff_of_nonneg infDist_nonneg infDist_nonneg).1 e.symm
    exact ⟨(h₁.isClosed.mem_iff_infDist_zero n1).2 this.1,
      (h₂.isClosed.mem_iff_infDist_zero n2).2 this.2⟩
  filter_upwards [small 1 one_pos, small (f z / 2) (by positivity), hs0] with s hs1 hs2 hs x hx
  by_contra hxV
  have h3 : f z ≤ f x := hmin (sub s hs1 x hx.1 hxV)
  have h4 := near K₁ h₁ n1 s hs.le x hx.1
  have h5 := near K₂ h₂ n2 s hs.le x hx.2
  simp only [hf] at h3 hs2
  linarith

/-- On a compact set, where `f` is small one is near the zeros of `f`. -/
theorem eventually_mem_of_small {E : Type*} [TopologicalSpace E] [T2Space E] {P V : Set E}
    (hP : IsCompact P) (hV : IsOpen V) {f : E → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (h : ∀ x ∈ P, f x = 0 → x ∈ V) : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ x ∈ P, f x ≤ s → x ∈ V := by
  rcases (P \ V).eq_empty_or_nonempty with e | n
  · refine Eventually.of_forall fun s x hx _ => by_contra fun hxV => ?_
    have : x ∈ P \ V := ⟨hx, hxV⟩
    rw [e] at this
    exact this
  obtain ⟨z, hz, hmin⟩ := (hP.diff hV).exists_isMinOn n hf.continuousOn
  have hpos : 0 < f z := (hf0 z).lt_of_ne fun e => hz.2 (h z hz.1 e.symm)
  filter_upwards [(eventually_lt_nhds hpos).filter_mono nhdsWithin_le_nhds] with s hs x hx hfx
  by_contra hxV
  have h1 : f z ≤ f x := hmin ⟨hx, hxV⟩
  linarith

variable {A : E →L[ℝ] F} {σ : E → F →L[ℝ] E} {a : F}

/-- **The projection of the tube.** -/
theorem exists_tube_facts (hσ : ContDiff ℝ ∞ σ)
    (hA : ∀ x, A.comp (σ x) = ContinuousLinearMap.id ℝ F) {K : Set E} (hK : IsCompact K)
    (hKa : ∀ y ∈ K, A y = a) :
    ∃ π : E → E, ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ ContDiffOn ℝ ∞ π W ∧ ∀ ρ : ℝ, 0 < ρ →
      ∀ᶠ s : ℝ in 𝓝[>] 0,
        (∀ x ∈ cthickening s K, x ∈ W ∧ π x ∈ cthickening ρ K ∧ A (π x) = a ∧ ‖π x - x‖ ≤ ρ ∧
          ‖A x - a‖ ≤ ρ ∧ π x + σ (π x) (A x - a) = x) ∧
        ∀ e ∈ cthickening s K, A e = a → ∀ z : F, ‖z‖ ≤ s →
          e + σ e z ∈ cthickening ρ K ∧ π (e + σ e z) = e := by
  obtain ⟨Φ, hΦ, hKs, hKt, hsymm⟩ := exists_tube hσ hA hK hKa
  set π : E → E := fun x => base A σ a (Φ.symm x) with hπ
  have hπW : ContDiffOn ℝ ∞ π Φ.target := contDiff_base.comp_contDiffOn hsymm
  have hfix : ∀ x ∈ K, π x = x := by
    intro x hx
    have h1 : Φ x = x := by rw [hΦ, tubeMap_of_eq (hKa x hx)]
    have h2 : Φ.symm x = x := by
      conv_lhs => rw [← h1]
      exact Φ.left_inv (hKs hx)
    simp only [hπ, h2, base_of_eq (hKa x hx)]
  refine ⟨π, Φ.target, Φ.open_target, hKt, hπW, fun ρ hρ => ?_⟩
  have below : ∀ δ : ℝ, 0 < δ → ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ δ := fun δ hδ =>
    (eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds
  have first : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ x ∈ cthickening s K, x ∈ Φ.target ∧ π x ∈ cthickening ρ K ∧
      A (π x) = a ∧ ‖π x - x‖ ≤ ρ ∧ ‖A x - a‖ ≤ ρ ∧ π x + σ (π x) (A x - a) = x := by
    set g : E → E × E × F := fun x => (π x, π x - x, A x - a) with hg
    have hgc : ContinuousOn g Φ.target :=
      hπW.continuousOn.prodMk ((hπW.continuousOn.sub continuousOn_id).prodMk
        (A.continuous.sub continuous_const).continuousOn)
    set O : Set (E × E × F) := thickening ρ K ×ˢ (ball 0 ρ ×ˢ ball 0 ρ) with hO
    have hOo : IsOpen O := isOpen_thickening.prod (isOpen_ball.prod isOpen_ball)
    have hV := hgc.isOpen_inter_preimage Φ.open_target hOo
    have hKV : K ⊆ Φ.target ∩ g ⁻¹' O := by
      intro x hx
      refine ⟨hKt hx, ?_⟩
      have h1 := hfix x hx
      refine ⟨?_, ?_, ?_⟩
      · change π x ∈ thickening ρ K
        rw [h1]
        exact self_subset_thickening hρ K hx
      · change π x - x ∈ ball (0 : E) ρ
        rw [h1, sub_self]
        exact mem_ball_self hρ
      · change A x - a ∈ ball (0 : F) ρ
        rw [hKa x hx, sub_self]
        exact mem_ball_self hρ
    obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hV hKV
    filter_upwards [below δ hδ] with s hs x hx
    obtain ⟨hxW, h1, h2, h3⟩ := hsub (cthickening_mono hs K hx)
    have hy : tubeMap A σ a (Φ.symm x) = x := by rw [← hΦ, Φ.right_inv hxW]
    have hAy : A (Φ.symm x) = A x := by rw [← A_tubeMap (a := a) hA (Φ.symm x), hy]
    refine ⟨hxW, thickening_subset_cthickening _ _ h1, A_base hA _,
      (mem_ball_zero_iff.1 h2).le, (mem_ball_zero_iff.1 h3).le, ?_⟩
    conv_rhs => rw [← hy]
    rw [tubeMap, hAy]
  have second : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ e ∈ cthickening s K, A e = a → ∀ z : F, ‖z‖ ≤ s →
      e + σ e z ∈ cthickening ρ K ∧ π (e + σ e z) = e := by
    set m₀ : E × F → E := fun p => p.1 + σ 0 p.2 with hm₀
    set m : E × F → E := fun p => p.1 + σ p.1 p.2 with hm
    have h0 : Continuous m₀ := continuous_fst.add ((σ 0).continuous.comp continuous_snd)
    have h1 : Continuous m := continuous_fst.add
      ((hσ.continuous.comp continuous_fst).clm_apply continuous_snd)
    set V : Set (E × F) := m₀ ⁻¹' Φ.source ∩ m ⁻¹' thickening ρ K with hV
    have hVo : IsOpen V := (Φ.open_source.preimage h0).inter (isOpen_thickening.preimage h1)
    have hKV : K ×ˢ ({0} : Set F) ⊆ V := by
      rintro ⟨e, z⟩ ⟨he, hz⟩
      rw [mem_singleton_iff] at hz
      subst hz
      constructor
      · change e + σ 0 0 ∈ Φ.source
        rw [map_zero, add_zero]
        exact hKs he
      · change e + σ e 0 ∈ thickening ρ K
        rw [map_zero, add_zero]
        exact self_subset_thickening hρ K he
    obtain ⟨δ, hδ, hsub⟩ := (hK.prod isCompact_singleton).exists_cthickening_subset_open hVo hKV
    filter_upwards [below δ hδ, self_mem_nhdsWithin] with s hs (hs0 : 0 < s) e he hAe z hz
    have hmem : (e, z) ∈ cthickening δ (K ×ˢ ({0} : Set F)) := by
      have he' := cthickening_mono hs K he
      rw [hK.cthickening_eq_biUnion_closedBall hδ.le] at he'
      obtain ⟨y, hy, hey⟩ := mem_iUnion₂.1 he'
      refine mem_cthickening_of_dist_le (e, z) (y, 0) δ _ ⟨hy, rfl⟩ ?_
      rw [Prod.dist_eq]
      exact max_le (mem_closedBall.1 hey) (by rw [dist_zero_right]; exact hz.trans hs)
    obtain ⟨hsrc, hth⟩ := hsub hmem
    change e + σ 0 z ∈ Φ.source at hsrc
    have hAy : A (e + σ 0 z) - a = z := by
      rw [map_add, rightInv hA, hAe, add_sub_cancel_left]
    have hbase : base A σ a (e + σ 0 z) = e := by rw [base, hAy, add_sub_cancel_right]
    have htube : tubeMap A σ a (e + σ 0 z) = e + σ e z := by rw [tubeMap, hbase, hAy]
    refine ⟨thickening_subset_cthickening _ _ hth, ?_⟩
    have h2 : Φ.symm (e + σ e z) = e + σ 0 z := by
      rw [← htube, ← hΦ]
      exact Φ.left_inv hsrc
    simp only [hπ, h2, hbase]
  exact first.and second

end General

namespace PlaneData

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype X] [DecidableEq X] (D : PlaneData E X)
variable {ε R ν t δ : ℝ}

/-- Extension by zero. -/
def ext (S T : Finset X) : (S → ℂ) →L[ℝ] (T → ℂ) :=
  ContinuousLinearMap.pi fun v =>
    if h : v.1 ∈ S then ContinuousLinearMap.proj (⟨v.1, h⟩ : S) else 0

/-- Restriction. -/
def res {S T : Finset X} (h : S ⊆ T) : (T → ℂ) →L[ℝ] (S → ℂ) :=
  ContinuousLinearMap.pi fun v => ContinuousLinearMap.proj (⟨v.1, h v.2⟩ : T)

theorem res_ext {S T : Finset X} (h : S ⊆ T) (z : S → ℂ) : res h (ext S T z) = z := by
  funext v
  change (ext S T z) ⟨v.1, h v.2⟩ = z v
  simp [ext, v.2]

theorem ext_ext {S T U : Finset X} (h : S ⊆ T) (h' : T ⊆ U) (z : S → ℂ) :
    ext T U (ext S T z) = ext S U z := by
  funext v
  by_cases h1 : v.1 ∈ S
  · simp [ext, h1, h h1]
  · by_cases h2 : v.1 ∈ T <;> simp [ext, h1, h2]

theorem norm_res_le {S T : Finset X} (h : S ⊆ T) (z : T → ℂ) : ‖res h z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun v => norm_le_pi_norm z ⟨v.1, h v.2⟩

theorem norm_sub_ext_res_le {S T : Finset X} (h : S ⊆ T) (z : T → ℂ) :
    ‖z - ext S T (res h z)‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun v => ?_
  by_cases h1 : v.1 ∈ S
  · have : ext S T (res h z) v = z v := by
      simp only [ext, ContinuousLinearMap.coe_pi', h1, dif_pos]
      rfl
    rw [Pi.sub_apply, this, sub_self, norm_zero]
    exact norm_nonneg z
  · have : ext S T (res h z) v = 0 := by simp [ext, h1]
    rw [Pi.sub_apply, this, sub_zero]
    exact norm_le_pi_norm z v

/-- The values of the functions of `S` on its plane. -/
def aS (S : Finset X) : S → ℂ := fun v => -D.w v.1 0

theorem wS_sub_aS (S : Finset X) (x : E) (v : S) : (D.wS S x - D.aS S) v = D.w v.1 x := by
  have h := (D.w v.1).linearMap_vsub x 0
  rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at h
  change (D.w v.1).linear x - -D.w v.1 0 = D.w v.1 x
  rw [h]
  ring

theorem wS_eq_aS (S : Finset X) (x : E) : D.wS S x = D.aS S ↔ ∀ v ∈ S, D.w v x = 0 := by
  rw [← sub_eq_zero]
  constructor
  · intro h v hv
    rw [← D.wS_sub_aS S x ⟨v, hv⟩, h]
    rfl
  · intro h
    funext v
    rw [D.wS_sub_aS]
    exact h v.1 v.2

variable (ε R ν t δ) in
/-- The compact piece `E_S ∩ P` of the plane of `S`, with the mirrors moved out by `δ`. -/
def KS (S : Finset X) : Set E :=
  poly (D.cons ε R ν S) ∩ {y | ∀ q : Face (D.P1 ε R ν), -δ ≤ D.gfun t q y}

theorem mem_KS {S : Finset X} {x : E} : x ∈ D.KS ε R ν t δ S ↔
    (x ∈ poly (D.P1 ε R ν) ∧ ∀ v ∈ S, D.w v x = 0) ∧
      ∀ q : Face (D.P1 ε R ν), -δ ≤ D.gfun t q x := by
  rw [KS, mem_inter_iff, D.mem_poly_cons]
  rfl

theorem continuous_gfun (q : Face (D.P1 ε R ν)) : Continuous (D.gfun t q) := by
  have := (meanOn (D.P1 ε R ν) q.1).continuous_of_finiteDimensional
  unfold gfun
  fun_prop

theorem gfun_le_add (q : Face (D.P1 ε R ν)) (x y : E) :
    D.gfun t q y ≤ D.gfun t q x + ‖D.dm q‖ * ‖y - x‖ := by
  have h := (meanOn (D.P1 ε R ν) q.1).linearMap_vsub y x
  rw [vsub_eq_sub, vsub_eq_sub] at h
  have h1 : D.dm q (y - x) = meanOn (D.P1 ε R ν) q.1 y - meanOn (D.P1 ε R ν) q.1 x := h
  have h2 := (D.dm q).le_opNorm (y - x)
  rw [Real.norm_eq_abs, h1] at h2
  have h3 := neg_abs_le (meanOn (D.P1 ε R ν) q.1 y - meanOn (D.P1 ε R ν) q.1 x)
  unfold gfun
  linarith

theorem isCompact_KS (hc : IsCompact (poly (D.P1 ε R ν))) (S : Finset X) :
    IsCompact (D.KS ε R ν t δ S) := by
  refine (D.isCompact_cons hc S).inter_right ?_
  have e : {y | ∀ q : Face (D.P1 ε R ν), -δ ≤ D.gfun t q y}
      = ⋂ q : Face (D.P1 ε R ν), {y | -δ ≤ D.gfun t q y} := by
    ext y
    simp
  rw [e]
  exact isClosed_iInter fun q => isClosed_le continuous_const (D.continuous_gfun q)

theorem KS_inter (S T : Finset X) :
    D.KS ε R ν t δ S ∩ D.KS ε R ν t δ T = D.KS ε R ν t δ (S ∪ T) := by
  ext x
  simp only [mem_inter_iff, D.mem_KS, Finset.mem_union]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, ⟨⟨-, h4⟩, -⟩⟩
    exact ⟨⟨h1, fun v hv => hv.elim (h2 v) (h4 v)⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨⟨h1, fun v hv => h2 v (Or.inl hv)⟩, h3⟩, ⟨⟨h1, fun v hv => h2 v (Or.inr hv)⟩, h3⟩⟩

theorem flag' (S : Finset X) (h : ∀ v ∈ S, ∀ u ∈ S, D.Simp {v, u}) : D.Simp S :=
  D.flag S fun v hv u hu => by
    intro _
    convert h v hv u hu

/-- Two simplices whose planes meet in the polytope span a simplex. -/
theorem simp_union (hε : 0 < ε) (hν : 0 ≤ ν) {S T : Finset X} (hS : D.Simp S) (hT : D.Simp T)
    {x : E} (hx : x ∈ D.KS ε R ν t δ (S ∪ T)) : D.Simp (S ∪ T) := by
  obtain ⟨⟨hP, h0⟩, -⟩ := D.mem_KS.1 hx
  refine D.flag' _ fun v hv u hu => ?_
  by_cases hvu : v = u
  · subst hvu
    rcases Finset.mem_union.1 hv with h | h
    · exact D.mono _ S (by simpa using h) hS
    · exact D.mono _ T (by simpa using h) hT
  · by_contra h
    refine D.not_both_nonneg hε hν hP hvu h ⟨?_, ?_⟩
    · rw [h0 v hv]
      exact le_rfl
    · rw [h0 u hu]
      exact le_rfl

/-- The compatible families on a set of simplices, with the radius `r`. -/
structure Good (ε R ν t δ : ℝ) (𝒯 : Finset (Finset X))
    (σ : ∀ S : Finset X, E → (S → ℂ) →L[ℝ] E) (r : ℝ) : Prop where
  smooth : ∀ S ∈ 𝒯, ContDiff ℝ ∞ (σ S)
  rinv : ∀ S ∈ 𝒯, ∀ x, (D.wS S).comp (σ S x) = ContinuousLinearMap.id ℝ (S → ℂ)
  kill : ∀ S ∈ 𝒯, ∀ x, infDist x (D.KS ε R ν t δ S) ≤ r → ∀ q : Face (D.P1 ε R ν),
    D.gfun t q x ≤ r → (D.dm q).comp (σ S x) = 0
  compat : ∀ S ∈ 𝒯, ∀ T ∈ 𝒯, S ⊂ T → ∀ e ∈ cthickening r (D.KS ε R ν t δ T),
    D.wS T e = D.aS T → ∀ z : T → ℂ, ‖z‖ ≤ r → σ S (e + σ T e z) = (σ T e).comp (ext S T)

/-- **The induction step**: one more simplex, all larger ones being done. -/
theorem exists_good_insert (hε : 0 < ε) (hν : 0 ≤ ν) (hc : IsCompact (poly (D.P1 ε R ν)))
    (hdir : ∀ S, D.Simp S → ∃ r0 > 0, ∃ σ : E → (S → ℂ) →L[ℝ] E,
      ContDiff ℝ ∞ σ ∧ (∀ x, (D.wS S).comp (σ x) = ContinuousLinearMap.id ℝ (S → ℂ)) ∧
        ∀ x, infDist x (D.KS ε R ν t δ S) ≤ r0 →
          ∀ q : Face (D.P1 ε R ν), D.gfun t q x ≤ r0 → (D.dm q).comp (σ x) = 0)
    (𝒯 : Finset (Finset X)) (σ : ∀ S : Finset X, E → (S → ℂ) →L[ℝ] E) (r : ℝ) (hr : 0 < r)
    (hG : D.Good ε R ν t δ 𝒯 σ r) (S : Finset X) (hS : D.Simp S) (hS𝒯 : S ∉ 𝒯)
    (hsimp : ∀ T ∈ 𝒯, D.Simp T) (hup : ∀ T ∈ 𝒯, ¬ T ⊆ S)
    (hbig : ∀ T, D.Simp T → S ⊂ T → T ∈ 𝒯) :
    ∃ σ' r', 0 < r' ∧ D.Good ε R ν t δ (insert S 𝒯) σ' r' := by
  classical
  have := Fintype.ofFinite (Face (D.P1 ε R ν))
  have below : ∀ δ : ℝ, 0 < δ → ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ δ := fun δ hδ =>
    (eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds
  have pick : ∀ p : ℝ → Prop, (∀ᶠ s : ℝ in 𝓝[>] 0, p s) → ∃ s, 0 < s ∧ p s := fun p h => by
    obtain ⟨s, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨s, h2, h1⟩
  obtain ⟨δ0, hδ0, σ0, hσ0, hσ0A, hσ0k⟩ := hdir S hS
  -- the projections of the tubes of the simplices done
  have facts : ∀ T : Finset X, ∃ π : E → E, ∃ W : Set E, IsOpen W ∧ D.KS ε R ν t δ T ⊆ W ∧
      (T ∈ 𝒯 → ContDiffOn ℝ ∞ π W ∧ ∀ ρ : ℝ, 0 < ρ → ∀ᶠ s : ℝ in 𝓝[>] 0,
        (∀ x ∈ cthickening s (D.KS ε R ν t δ T), x ∈ W ∧ π x ∈ cthickening ρ (D.KS ε R ν t δ T) ∧
          D.wS T (π x) = D.aS T ∧ ‖π x - x‖ ≤ ρ ∧ ‖D.wS T x - D.aS T‖ ≤ ρ ∧
          π x + σ T (π x) (D.wS T x - D.aS T) = x) ∧
        ∀ e ∈ cthickening s (D.KS ε R ν t δ T), D.wS T e = D.aS T → ∀ z : T → ℂ, ‖z‖ ≤ s →
          e + σ T e z ∈ cthickening ρ (D.KS ε R ν t δ T) ∧ π (e + σ T e z) = e) := by
    intro T
    by_cases hT : T ∈ 𝒯
    · obtain ⟨π, W, h1, h2, h3, h4⟩ := exists_tube_facts (a := D.aS T) (hG.smooth T hT)
        (hG.rinv T hT) (D.isCompact_KS (t := t) hc T)
        (fun y hy => (D.wS_eq_aS T y).2 (D.mem_KS.1 hy).1.2)
      exact ⟨π, W, h1, h2, fun _ => ⟨h3, h4⟩⟩
    · exact ⟨id, univ, isOpen_univ, subset_univ _, fun h => absurd h hT⟩
  choose π W _ _ hπ using facts
  -- the radii
  have level : ∀ ρ : ℝ, 0 < ρ → ∃ s, 0 < s ∧ s ≤ ρ ∧ ∀ T ∈ 𝒯,
      (∀ x ∈ cthickening s (D.KS ε R ν t δ T), x ∈ W T ∧ π T x ∈ cthickening ρ (D.KS ε R ν t δ T) ∧
        D.wS T (π T x) = D.aS T ∧ ‖π T x - x‖ ≤ ρ ∧ ‖D.wS T x - D.aS T‖ ≤ ρ ∧
        π T x + σ T (π T x) (D.wS T x - D.aS T) = x) ∧
      ∀ e ∈ cthickening s (D.KS ε R ν t δ T), D.wS T e = D.aS T → ∀ z : T → ℂ, ‖z‖ ≤ s →
        e + σ T e z ∈ cthickening ρ (D.KS ε R ν t δ T) ∧ π T (e + σ T e z) = e := by
    intro ρ hρ
    refine (pick (fun s => s ≤ ρ ∧ ∀ T ∈ 𝒯, _) ((below ρ hρ).and
      ((eventually_all_finset 𝒯).2 fun T hT => (hπ T hT).2 ρ hρ))).imp fun s h => ?_
    exact ⟨h.1, h.2.1, h.2.2⟩
  obtain ⟨ρ0, hρ0, hρ0r, hρ0q⟩ : ∃ ρ0 : ℝ, 0 < ρ0 ∧ ρ0 ≤ r ∧
      ∀ q : Face (D.P1 ε R ν), ‖D.dm q‖ * ρ0 ≤ r / 2 := by
    have h : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ q : Face (D.P1 ε R ν), ‖D.dm q‖ * s ≤ r / 2 := by
      refine eventually_all.2 fun q => ?_
      have hc : Continuous fun s : ℝ => ‖D.dm q‖ * s := continuous_const.mul continuous_id
      have h0 : ‖D.dm q‖ * 0 < r / 2 := by
        rw [mul_zero]
        linarith
      exact (((hc.tendsto 0).eventually_lt_const h0).filter_mono nhdsWithin_le_nhds).mono
        fun _ h => h.le
    obtain ⟨s, hs, h1, h2⟩ := pick _ (h.and (below r hr))
    exact ⟨s, hs, h2, h1⟩
  obtain ⟨s1, hs1, hs1ρ, L1⟩ := level ρ0 hρ0
  obtain ⟨s2, hs2, hs21, L2⟩ := level s1 hs1
  obtain ⟨s3, hs3, hs32, L3⟩ := level s2 hs2
  obtain ⟨s4, hs4, hs43, hint⟩ : ∃ s4, 0 < s4 ∧ s4 ≤ s3 ∧ ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯,
      cthickening s4 (D.KS ε R ν t δ T) ∩ cthickening s4 (D.KS ε R ν t δ T')
        ⊆ thickening s3 (D.KS ε R ν t δ (T ∪ T')) := by
    have h : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯,
        cthickening s (D.KS ε R ν t δ T) ∩ cthickening s (D.KS ε R ν t δ T')
          ⊆ thickening s3 (D.KS ε R ν t δ (T ∪ T')) := by
      refine (eventually_all_finset 𝒯).2 fun T _ => (eventually_all_finset 𝒯).2 fun T' _ => ?_
      refine eventually_cthickening_inter (D.isCompact_KS hc T) (D.isCompact_KS hc T')
        isOpen_thickening ?_
      rw [D.KS_inter]
      exact self_subset_thickening hs3 _
    obtain ⟨s, hs, h1, h2⟩ := pick _ (h.and (below s3 hs3))
    exact ⟨s, hs, h2, h1⟩
  have hs4ρ : s4 ≤ ρ0 := hs43.trans (hs32.trans (hs21.trans hs1ρ))
  -- the prescriptions
  set I := {T : Finset X // T ∈ 𝒯 ∧ S ⊂ T} with hI
  set τ : I → E → (S → ℂ) →L[ℝ] E := fun i x => (σ i.1 (π i.1 x)).comp (ext S i.1) with hτ
  have hsubW : ∀ T ∈ 𝒯, thickening s4 (D.KS ε R ν t δ T) ⊆ W T := fun T hT x hx =>
    ((L1 T hT).1 x (cthickening_mono (hs43.trans (hs32.trans hs21)) _
      (thickening_subset_cthickening _ _ hx))).1
  have agree : ∀ T ∈ 𝒯, ∀ U ∈ 𝒯, S ⊂ T → T ⊆ U → ∀ x,
      x ∈ cthickening s4 (D.KS ε R ν t δ T) → x ∈ thickening s3 (D.KS ε R ν t δ U) →
      (σ T (π T x)).comp (ext S T) = (σ U (π U x)).comp (ext S U) := by
    intro T hT U hU hST hTU x _ hxU
    rcases hTU.eq_or_ssubset with h | h
    · subst h
      rfl
    obtain ⟨-, he, heA, -, hz, hx⟩ :=
      (L3 U hU).1 x (thickening_subset_cthickening _ _ hxU)
    set e := π U x with hee
    set z := D.wS U x - D.aS U with hzz
    set z'' := z - ext T U (res hTU z) with hz''
    have hz''le : ‖z''‖ ≤ s2 := (norm_sub_ext_res_le hTU z).trans hz
    set p := e + σ U e z'' with hp
    have hpK : p ∈ cthickening s1 (D.KS ε R ν t δ U) := ((L2 U hU).2 e he heA z'' hz''le).1
    have hsubK : D.KS ε R ν t δ U ⊆ D.KS ε R ν t δ T := fun y hy => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := D.mem_KS.1 hy
      exact D.mem_KS.2 ⟨⟨h1, fun v hv => h2 v (hTU hv)⟩, h3⟩
    have hpT : p ∈ cthickening s1 (D.KS ε R ν t δ T) := cthickening_subset_of_subset _ hsubK hpK
    have hσp : σ T p = (σ U e).comp (ext T U) :=
      hG.compat T hT U hU h e (cthickening_mono (hs21.trans (hs1ρ.trans hρ0r)) _ he) heA z''
        (hz''le.trans (hs21.trans (hs1ρ.trans hρ0r)))
    have hpA : D.wS T p = D.aS T := by
      refine (D.wS_eq_aS T p).2 fun v hv => ?_
      have h1 : D.wS U p = D.wS U e + z'' := by
        rw [hp, map_add]
        exact congrArg _ (DFunLike.congr_fun (hG.rinv U hU e) z'')
      have h2 := D.wS_sub_aS U p ⟨v, hTU hv⟩
      rw [h1, heA, add_sub_cancel_left] at h2
      rw [← h2, hz'']
      have h3 : ext T U (res hTU z) ⟨v, hTU hv⟩ = z ⟨v, hTU hv⟩ := by
        simp only [ext, ContinuousLinearMap.coe_pi', hv, dif_pos]
        rfl
      rw [Pi.sub_apply, h3, sub_self]
    have hπx : π T x = p := by
      have h1 : p + σ T p (res hTU z) = x := by
        rw [hσp, ← hx, hp]
        change e + σ U e z'' + σ U e (ext T U (res hTU z)) = e + σ U e z
        rw [add_assoc, ← map_add, hz'', sub_add_cancel]
      have h2 := ((L1 T hT).2 p hpT hpA (res hTU z)
        ((norm_res_le hTU z).trans (hz.trans hs21))).2
      rwa [h1] at h2
    rw [hπx, hσp]
    refine ContinuousLinearMap.ext fun y => ?_
    change σ U e (ext T U (ext S T y)) = σ U e (ext S U y)
    rw [ext_ext hST.subset hTU]
  have hloc : ∀ x, ∃ σ1 : (S → ℂ) →L[ℝ] E,
      (D.wS S).comp σ1 = ContinuousLinearMap.id ℝ (S → ℂ) ∧
        ∀ q : Face (D.P1 ε R ν), max (D.gfun t q x) (infDist x (D.KS ε R ν t δ S))
          ≤ min δ0 (r / 2) → (D.dm q).comp σ1 = 0 := by
    intro x
    refine ⟨σ0 x, hσ0A x, fun q hq => hσ0k x ?_ q ?_⟩
    · exact (le_max_right _ _).trans (hq.trans (min_le_left _ _))
    · exact (le_max_left _ _).trans (hq.trans (min_le_left _ _))
  set δm := min δ0 (r / 2) with hδ
  have hδpos : 0 < δm := lt_min hδ0 (by linarith)
  obtain ⟨σS, h1, h2, h3, h4⟩ := exists_smooth_rightInverse (ι := I) (D.wS S) (fun q => D.dm q)
    (fun (q : Face (D.P1 ε R ν)) x => max (D.gfun t q x) (infDist x (D.KS ε R ν t δ S)))
    (fun q => (D.continuous_gfun q).max (continuous_infDist_pt _)) δm
    (fun i => thickening s4 (D.KS ε R ν t δ i.1))
    (fun i => cthickening (s4 / 2) (D.KS ε R ν t δ i.1)) (fun _ => isOpen_thickening)
    (fun _ => isClosed_cthickening)
    (fun i => cthickening_subset_thickening' hs4 (by linarith) _) τ
    (fun i => by
      have hπs : ContDiffOn ℝ ∞ (π i.1) (thickening s4 (D.KS ε R ν t δ i.1)) :=
        (hπ i.1 i.2.1).1.mono (hsubW i.1 i.2.1)
      exact (((hG.smooth i.1 i.2.1).comp_contDiffOn hπs).clm_comp contDiffOn_const))
    (fun i x _ => by
      refine ContinuousLinearMap.ext fun y => funext fun v => ?_
      have := congrFun (DFunLike.congr_fun (hG.rinv i.1 i.2.1 (π i.1 x)) (ext S i.1 y))
        ⟨v.1, i.2.2.subset v.2⟩
      refine this.trans ?_
      exact congrFun (res_ext i.2.2.subset y) v)
    (fun i x hx q hq => by
      have hx1 : x ∈ cthickening s1 (D.KS ε R ν t δ i.1) :=
        cthickening_mono (hs43.trans (hs32.trans hs21)) _ (thickening_subset_cthickening _ _ hx)
      obtain ⟨-, he, -, hd, -, -⟩ := (L1 i.1 i.2.1).1 x hx1
      have hg : D.gfun t q (π i.1 x) ≤ r := by
        have h5 := D.gfun_le_add (t := t) q x (π i.1 x)
        have h6 : ‖D.dm q‖ * ‖π i.1 x - x‖ ≤ r / 2 :=
          (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans (hρ0q q)
        have h7 : D.gfun t q x ≤ r / 2 := (le_max_left _ _).trans (hq.trans (min_le_right _ _))
        linarith
      have hK : infDist (π i.1 x) (D.KS ε R ν t δ i.1) ≤ r := by
        have h5 : infDist (π i.1 x) (D.KS ε R ν t δ i.1) ≤ ρ0 :=
          ENNReal.toReal_le_of_le_ofReal hρ0.le (mem_cthickening_iff.1 he)
        exact h5.trans hρ0r
      have h8 := hG.kill i.1 i.2.1 (π i.1 x) hK q hg
      change (D.dm q).comp ((σ i.1 (π i.1 x)).comp (ext S i.1)) = 0
      rw [← ContinuousLinearMap.comp_assoc, h8, ContinuousLinearMap.zero_comp])
    (fun i j x hx hx' => by
      have hxi := thickening_subset_cthickening _ _ hx
      have hxj := thickening_subset_cthickening _ _ hx'
      have hU := hint i.1 i.2.1 j.1 j.2.1 ⟨hxi, hxj⟩
      have hne : (D.KS ε R ν t δ (i.1 ∪ j.1)).Nonempty := by
        obtain ⟨y, hy, -⟩ := mem_thickening_iff.1 hU
        exact ⟨y, hy⟩
      obtain ⟨y, hy⟩ := hne
      have hsU := D.simp_union hε hν (hsimp _ i.2.1) (hsimp _ j.2.1) hy
      have hUmem : i.1 ∪ j.1 ∈ 𝒯 :=
        hbig _ hsU (i.2.2.trans_le Finset.subset_union_left)
      exact (agree i.1 i.2.1 _ hUmem i.2.2 Finset.subset_union_left x hxi hU).trans
        (agree j.1 j.2.1 _ hUmem j.2.2 Finset.subset_union_right x hxj hU).symm)
    hloc
  -- the new family
  obtain ⟨r', hr', hr'1, hr'2, hr'3⟩ : ∃ r', 0 < r' ∧ r' ≤ δm ∧ r' ≤ r ∧ ∀ T ∈ 𝒯,
      ∀ e ∈ cthickening r' (D.KS ε R ν t δ T), D.wS T e = D.aS T → ∀ z : T → ℂ, ‖z‖ ≤ r' →
        e + σ T e z ∈ cthickening (s4 / 2) (D.KS ε R ν t δ T) ∧ π T (e + σ T e z) = e := by
    obtain ⟨s5, hs5, -, L5⟩ := level (s4 / 2) (by linarith)
    refine ⟨min s5 (min δm r), lt_min hs5 (lt_min hδpos hr),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      fun T hT e he heA z hz => ?_⟩
    exact (L5 T hT).2 e (cthickening_mono (min_le_left _ _) _ he) heA z (hz.trans (min_le_left _ _))
  set σ' := Function.update σ S σS with hσ'
  have hnew : σ' S = σS := Function.update_self ..
  have hold : ∀ T ∈ 𝒯, σ' T = σ T := fun T hT =>
    Function.update_of_ne (fun h : T = S => hS𝒯 (h ▸ hT)) _ _
  refine ⟨σ', r', hr', ⟨fun T hT => ?_, fun T hT => ?_, fun T hT => ?_, fun T hT U hU hTU => ?_⟩⟩
  · rcases Finset.mem_insert.1 hT with rfl | hT
    · rw [hnew]
      exact h1
    · rw [hold T hT]
      exact hG.smooth T hT
  · rcases Finset.mem_insert.1 hT with rfl | hT
    · rw [hnew]
      exact h2
    · rw [hold T hT]
      exact hG.rinv T hT
  · rcases Finset.mem_insert.1 hT with rfl | hT
    · rw [hnew]
      intro x hx q hq
      exact h3 x q (max_le (hq.trans hr'1) (hx.trans hr'1))
    · rw [hold T hT]
      intro x hx q hq
      exact hG.kill T hT x (hx.trans hr'2) q (hq.trans hr'2)
  · intro e he heA z hz
    have hUmem : U ∈ 𝒯 := by
      rcases Finset.mem_insert.1 hU with h | h
      · rcases Finset.mem_insert.1 hT with h' | h'
        · exact absurd (h' ▸ h ▸ hTU) (ssubset_irrefl _)
        · exact absurd (h ▸ hTU.subset) (hup T h')
      · exact h
    rw [hold U hUmem]
    rcases Finset.mem_insert.1 hT with rfl | hT
    · rw [hnew]
      obtain ⟨hp, hπp⟩ := hr'3 U hUmem e he heA z hz
      have h5 := h4 ⟨U, hUmem, hTU⟩ _ hp
      rw [h5]
      change (σ U (π U (e + σ U e z))).comp (ext T U) = _
      rw [hπp]
    · rw [hold T hT]
      exact hG.compat T hT U hUmem hTU e (cthickening_mono hr'2 _ he) heA z (hz.trans hr'2)

/-- **Compatible tubes of all simplices.** -/
theorem exists_good (hε : 0 < ε) (hν : 0 ≤ ν) (hc : IsCompact (poly (D.P1 ε R ν)))
    (hdir : ∀ S, D.Simp S → ∃ r0 > 0, ∃ σ : E → (S → ℂ) →L[ℝ] E,
      ContDiff ℝ ∞ σ ∧ (∀ x, (D.wS S).comp (σ x) = ContinuousLinearMap.id ℝ (S → ℂ)) ∧
        ∀ x, infDist x (D.KS ε R ν t δ S) ≤ r0 →
          ∀ q : Face (D.P1 ε R ν), D.gfun t q x ≤ r0 → (D.dm q).comp (σ x) = 0) :
    ∀ 𝒯 : Finset (Finset X), (∀ T ∈ 𝒯, D.Simp T) →
      (∀ S ∈ 𝒯, ∀ T, D.Simp T → S ⊆ T → T ∈ 𝒯) →
      ∃ σ r, 0 < r ∧ D.Good ε R ν t δ 𝒯 σ r := by
  classical
  intro 𝒯
  induction 𝒯 using Finset.strongInduction with
  | _ 𝒯 IH =>
    intro hsimp hup
    rcases 𝒯.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ _ => 0, 1, one_pos, ⟨fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
    obtain ⟨S, hS, hmin⟩ := 𝒯.exists_min_image Finset.card hne
    have hnot : ∀ T ∈ 𝒯.erase S, ¬ T ⊆ S := fun T hT h =>
      (Finset.mem_erase.1 hT).1 (Finset.eq_of_subset_of_card_le h (hmin T (Finset.mem_of_mem_erase hT)))
    have hup' : ∀ T ∈ 𝒯.erase S, ∀ U, D.Simp U → T ⊆ U → U ∈ 𝒯.erase S := fun T hT U hU hTU =>
      Finset.mem_erase.2 ⟨fun h => hnot T hT (h ▸ hTU), hup T (Finset.mem_of_mem_erase hT) U hU hTU⟩
    obtain ⟨σ, r, hr, hG⟩ := IH _ (Finset.erase_ssubset hS)
      (fun T hT => hsimp T (Finset.mem_of_mem_erase hT)) hup'
    obtain ⟨σ', r', hr', hG'⟩ := D.exists_good_insert hε hν hc hdir (𝒯.erase S) σ r hr hG S
      (hsimp S hS) (Finset.notMem_erase _ _)
      (fun T hT => hsimp T (Finset.mem_of_mem_erase hT)) hnot
      (fun T hT h => Finset.mem_erase.2 ⟨h.ne', hup S hS T hT h.subset⟩)
    rw [Finset.insert_erase hS] at hG'
    exact ⟨σ', r', hr', hG'⟩

/-- For a small offset the directions of `exists_directions` still work. -/
theorem eventually_directions {S : Finset X} (hS : D.Simp S) (hν : 0 ≤ ν)
    (hc : IsCompact (poly (D.P1 ε R ν))) (hpt : ∀ c, D.P1 ε R ν c (D.pt S) < 1)
    (hint : ∀ q : Face (D.P1 ε R ν), 0 < D.gfun t q (D.pt S))
    (hdir : ∃ r > 0, ∃ σ : E → (S → ℂ) →L[ℝ] E,
      ContDiff ℝ ∞ σ ∧ (∀ x, (D.wS S).comp (σ x) = ContinuousLinearMap.id ℝ (S → ℂ)) ∧
        ∀ x, infDist x (D.KS ε R ν t 0 S) ≤ r →
          ∀ q : Face (D.P1 ε R ν), D.gfun t q x ≤ r → (D.dm q).comp (σ x) = 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ r > 0, ∃ σ : E → (S → ℂ) →L[ℝ] E,
      ContDiff ℝ ∞ σ ∧ (∀ x, (D.wS S).comp (σ x) = ContinuousLinearMap.id ℝ (S → ℂ)) ∧
        ∀ x, infDist x (D.KS ε R ν t δ S) ≤ r →
          ∀ q : Face (D.P1 ε R ν), D.gfun t q x ≤ r → (D.dm q).comp (σ x) = 0 := by
  classical
  have := Fintype.ofFinite (Face (D.P1 ε R ν))
  obtain ⟨r, hr, σ, h1, h2, h3⟩ := hdir
  set f : E → ℝ := fun x => ∑ q : Face (D.P1 ε R ν), max (-D.gfun t q x) 0 with hf
  have hfc : Continuous f :=
    continuous_finsetSum _ fun q _ => (D.continuous_gfun q).neg.max continuous_const
  have hf0 : ∀ x, 0 ≤ f x := fun x => Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hpt0 : D.pt S ∈ D.KS ε R ν t 0 S := D.mem_KS.2
    ⟨⟨fun c => (hpt c).le, D.w_pt S hS⟩, fun q => by rw [neg_zero]; exact (hint q).le⟩
  have h4 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ x ∈ poly (D.cons ε R ν S), f x ≤ s →
      x ∈ thickening (r / 2) (D.KS ε R ν t 0 S) := by
    refine eventually_mem_of_small (D.isCompact_cons hc S) isOpen_thickening hfc hf0
      fun x hx h => self_subset_thickening (by linarith) _ ?_
    refine D.mem_KS.2 ⟨D.mem_poly_cons.1 hx, fun q => ?_⟩
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => le_max_right _ _).1 h q
      (Finset.mem_univ q)
    have h6 := le_max_left (-D.gfun t q x) 0
    rw [h5] at h6
    linarith
  obtain ⟨s, h4, hs : 0 < s⟩ := (h4.and self_mem_nhdsWithin).exists
  set n : ℝ := Fintype.card (Face (D.P1 ε R ν)) + 1 with hn
  have hn0 : 0 < n := by positivity
  filter_upwards [(eventually_le_nhds (div_pos hs hn0)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ)
  refine ⟨r / 2, by linarith, σ, h1, h2, fun x hx q hq => h3 x ?_ q (hq.trans (by linarith))⟩
  have hsub : D.KS ε R ν t δ S ⊆ thickening (r / 2) (D.KS ε R ν t 0 S) := by
    intro y hy
    obtain ⟨h5, h6⟩ := D.mem_KS.1 hy
    refine h4 y (D.mem_poly_cons.2 h5) ?_
    have h7 : f y ≤ Fintype.card (Face (D.P1 ε R ν)) * δ := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun q _ => max_le ?_ hδ0.le
      linarith [h6 q]
    refine h7.trans ?_
    have h8 : δ * n ≤ s := (le_div_iff₀ hn0).1 hδ
    rw [hn] at h8
    nlinarith
  have hne : (D.KS ε R ν t δ S).Nonempty := ⟨D.pt S, D.mem_KS.2
    ⟨⟨fun c => (hpt c).le, D.w_pt S hS⟩, fun q => by linarith [hint q]⟩⟩
  have h9 : infDist x (D.KS ε R ν t 0 S) ≤ infDist x (D.KS ε R ν t δ S) + r / 2 := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff hne).1 (lt_add_of_pos_right (infDist x _) hη)
    obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.1 (hsub hy)
    have h10 := infDist_le_dist_of_mem (x := x) hz
    have h11 := dist_triangle x y z
    linarith
  linarith

/-- For small `t` the points of the simplices are off all mirrors. -/
theorem eventually_gfun_pt_pos (hpt : ∀ S, D.Simp S → ∀ c, D.P1 ε R ν c (D.pt S) < 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ S, D.Simp S → ∀ q : Face (D.P1 ε R ν), 0 < D.gfun t q (D.pt S) := by
  classical
  refine eventually_all.2 fun S => ?_
  by_cases hS : D.Simp S
  swap
  · exact Eventually.of_forall fun _ h => absurd h hS
  have := Fintype.ofFinite (Face (D.P1 ε R ν))
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ q : Face (D.P1 ε R ν), 0 < D.gfun t q (D.pt S) := by
    refine eventually_all.2 fun q => ?_
    have hne := activeOn_nonempty _ q.2
    have hlt : meanOn (D.P1 ε R ν) q.1 (D.pt S) < 1 := by
      have h1 := one_sub_meanOn (D.P1 ε R ν) hne (D.pt S)
      have h2 : 0 < ((activeOn (D.P1 ε R ν) q.1).card : ℝ)⁻¹ *
          ∑ j ∈ activeOn (D.P1 ε R ν) q.1, (1 - D.P1 ε R ν j (D.pt S)) :=
        mul_pos (inv_pos.2 (by exact_mod_cast hne.card_pos))
          (Finset.sum_pos (fun j _ => sub_pos.2 (hpt S hS j)) hne)
      linarith
    have hsm := (tendsto_pow_zero (n := D.dim q + 1) (by omega)).eventually_lt_const
      (sub_pos.2 hlt)
    filter_upwards [hsm] with t ht
    unfold gfun
    linarith
  filter_upwards [h] with t ht _
  exact ht

/-- **The tubes of all simplices** (`lem:tubes`, properties (1) and (2), and `dg ∘ σ = 0` near the
mirrors). -/
theorem exists_tubes (hε : 0 < ε) (hν : 0 < ν) (hc : IsCompact (poly (D.P1 ε R ν)))
    (hpt : ∀ S, D.Simp S → ∀ c, D.P1 ε R ν c (D.pt S) < 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∃ σ : ∀ S : Finset X, E → (S → ℂ) →L[ℝ] E, ∃ r > 0,
      (∀ S, D.Simp S → ContDiff ℝ ∞ (σ S)) ∧
      (∀ S, D.Simp S → ∀ x, (D.wS S).comp (σ S x) = ContinuousLinearMap.id ℝ (S → ℂ)) ∧
      (∀ S, D.Simp S → ∀ x, infDist x (D.KS ε R ν t δ S) ≤ r → ∀ q : Face (D.P1 ε R ν),
        D.gfun t q x ≤ r → (D.dm q).comp (σ S x) = 0) ∧
      ∀ S T, D.Simp T → S ⊂ T → ∀ e ∈ cthickening r (D.KS ε R ν t δ T), D.wS T e = D.aS T →
        ∀ z : T → ℂ, ‖z‖ ≤ r → σ S (e + σ T e z) = (σ T e).comp (ext S T) := by
  classical
  have hI := D.eventually_gfun_pt_pos hpt
  filter_upwards [D.exists_directions hν hc hpt, hI] with t ht hint
  set 𝒯 : Finset (Finset X) := Finset.univ.filter fun S => D.Simp S with h𝒯
  have mem : ∀ S, S ∈ 𝒯 ↔ D.Simp S := fun S => by simp [h𝒯]
  have hd : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ S, D.Simp S → ∃ r > 0, ∃ σ : E → (S → ℂ) →L[ℝ] E,
      ContDiff ℝ ∞ σ ∧ (∀ x, (D.wS S).comp (σ x) = ContinuousLinearMap.id ℝ (S → ℂ)) ∧
        ∀ x, infDist x (D.KS ε R ν t δ S) ≤ r →
          ∀ q : Face (D.P1 ε R ν), D.gfun t q x ≤ r → (D.dm q).comp (σ x) = 0 := by
    refine eventually_all.2 fun S => ?_
    by_cases hS : D.Simp S
    swap
    · exact Eventually.of_forall fun _ h => absurd h hS
    refine (D.eventually_directions (t := t) hS hν.le hc (hpt S hS) (hint S hS) ?_).mono
      fun _ h _ => h
    have e : D.KS ε R ν t 0 S = poly (D.cons ε R ν S) ∩
        {y | ∀ q : Face (D.P1 ε R ν), 0 ≤ D.gfun t q y} := by
      rw [KS, neg_zero]
    rw [e]
    exact ht S hS
  filter_upwards [hd] with δ hd
  obtain ⟨σ, r, hr, hG⟩ := D.exists_good (t := t) (δ := δ) hε hν.le hc hd 𝒯
    (fun T hT => (mem T).1 hT) (fun _ _ T hT _ => (mem T).2 hT)
  exact ⟨σ, r, hr, fun S hS => hG.smooth S ((mem S).2 hS), fun S hS => hG.rinv S ((mem S).2 hS),
    fun S hS => hG.kill S ((mem S).2 hS), fun S T hT h => hG.compat S
      ((mem S).2 (D.mono S T h.subset hT)) T ((mem T).2 hT) h⟩

end PlaneData

end SmoothAsphericalDimFour.Geometry
