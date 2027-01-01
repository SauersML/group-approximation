/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Collars of compact level sets

Let `S` be a compact set in a finite dimensional space `E`, and `φ : E × ℝ → E` smooth near `S × 0` with
`φ (p, 0) = p`.  Suppose that `Φ : H × ℝ → E` is `φ` read in local coordinates of `S`.  The two general
facts that give collars are:

* `exists_injOn_nhds`: a continuous map that is injective on a compact set and locally injective at each
  of its points is injective on a neighbourhood of it;
* `exists_collar`: for a smooth `F : E → ℝ` with compact level set on which the derivative does not
  vanish, the normal lines `p + t ∇F(p)` form a neighbourhood of the level set, for `|t|` small, and `F`
  increases along them.
-/

@[expose] public section

open Set Topology Filter Metric
open scoped ContDiff

noncomputable section

namespace SmoothAsphericalDimFour.Smooth

/-- A continuous map that is injective on a compact set and injective near each point of it is injective
on a neighbourhood of the set. -/
theorem exists_injOn_nhds {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ∀ x ∈ K, ContinuousAt f x)
    (hinj : InjOn f K) (hloc : ∀ x ∈ K, ∃ U ∈ 𝓝 x, InjOn f U) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ InjOn f U := by
  -- the pairs that are near each other and not equal, but have the same value, avoid `K × K`
  set Bad : Set (X × X) := {q | q.1 ≠ q.2 ∧ f q.1 = f q.2} with hBad
  have h : ∀ q ∈ K ×ˢ K, ∀ᶠ r in 𝓝 q, r ∉ Bad := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    rcases eq_or_ne a b with rfl | hab
    · obtain ⟨U, hU, hUi⟩ := hloc a ha
      filter_upwards [prod_mem_nhds hU hU] with r hr h
      exact h.1 (hUi hr.1 hr.2 h.2)
    · have hfab : f a ≠ f b := fun e => hab (hinj ha hb e)
      obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := t2_separation hfab
      have h1 := (hf a ha).preimage_mem_nhds (hu.mem_nhds hau)
      have h2 := (hf b hb).preimage_mem_nhds (hv.mem_nhds hbv)
      filter_upwards [prod_mem_nhds h1 h2] with r hr h
      have hr2 : f r.2 ∈ v := hr.2
      rw [← h.2] at hr2
      exact huv.le_bot ⟨hr.1, hr2⟩
  have h' : ∀ᶠ r in 𝓝ˢ (K ×ˢ K), r ∉ Bad := eventually_nhdsSet_iff_forall.2 h
  rw [hK.nhdsSet_prod_eq hK] at h'
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h'
  obtain ⟨U, hUo, hKU, hU⟩ := mem_nhdsSet_iff_exists.1 (inter_mem (show {x | P x} ∈ 𝓝ˢ K from hP)
    (show {x | Q x} ∈ 𝓝ˢ K from hQ))
  refine ⟨U, hUo, hKU, fun a ha b hb hab => ?_⟩
  by_contra hne
  exact hPQ (hU ha).1 (hU hb).2 ⟨hne, hab⟩

/-! ## The normal lines of a compact level set -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : E → ℝ} {c : ℝ}

theorem contDiff_gradient (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (gradient F) := by
  haveI := FiniteDimensional.complete ℝ E
  have h : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by exact_mod_cast le_top)
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp h

/-- **A collar of a compact regular level set.**  Near `S = F ⁻¹' {c}` every point `x` is
`r x + τ x • ∇F (r x)` with `r x ∈ S`; the coordinates `r` and `τ` are smooth, and `τ x` has the sign of
`F x - c`. -/
theorem exists_collar (hF : ContDiff ℝ ∞ F) (hS : IsCompact (F ⁻¹' {c}))
    (hreg : ∀ p, F p = c → gradient F p ≠ 0) :
    ∃ (W : Set E) (r : E → E) (τ : E → ℝ) (ε : ℝ), IsOpen W ∧ F ⁻¹' {c} ⊆ W ∧ 0 < ε ∧
      ContDiffOn ℝ ∞ r W ∧ ContDiffOn ℝ ∞ τ W ∧
      (∀ x ∈ W, F (r x) = c ∧ x = r x + τ x • gradient F (r x)) ∧
      (∀ x ∈ W, (0 < τ x ↔ c < F x) ∧ (τ x = 0 ↔ F x = c)) ∧
      (∀ p, F p = c → ∀ t : ℝ, |t| < ε →
        p + t • gradient F p ∈ W ∧ r (p + t • gradient F p) = p ∧ τ (p + t • gradient F p) = t) := by
  haveI := FiniteDimensional.complete ℝ E
  set V : E → E := gradient F with hV
  have hVs : ContDiff ℝ ∞ V := contDiff_gradient hF
  have hDV : ∀ p v, fderiv ℝ F p v = inner ℝ (V p) v := fun p v => by
    have h := ((hF.differentiable (by simp)) p).hasGradientAt.hasFDerivAt
    rw [h.fderiv]
    rfl
  set Ψ : E × ℝ → E × ℝ := fun q => (q.1 + q.2 • V q.1, F q.1) with hΨ
  have hΨs : ContDiff ℝ ∞ Ψ :=
    (contDiff_fst.add (contDiff_snd.smul (hVs.comp contDiff_fst))).prodMk (hF.comp contDiff_fst)
  -- the derivative at the zero section is invertible
  have hder : ∀ p, F p = c → ∃ g : (E × ℝ) ≃L[ℝ] (E × ℝ),
      HasFDerivAt Ψ (g : E × ℝ →L[ℝ] E × ℝ) (p, 0) := fun p hp => by
    set L : E × ℝ →L[ℝ] E × ℝ :=
      (ContinuousLinearMap.fst ℝ E ℝ + (ContinuousLinearMap.snd ℝ E ℝ).smulRight (V p)).prod
        ((fderiv ℝ F p).comp (ContinuousLinearMap.fst ℝ E ℝ)) with hL
    have hD : HasFDerivAt Ψ L (p, 0) := by
      have h1 : HasFDerivAt (fun q : E × ℝ => q.1) (ContinuousLinearMap.fst ℝ E ℝ) (p, 0) :=
        hasFDerivAt_fst
      have h2 : HasFDerivAt (fun q : E × ℝ => q.2) (ContinuousLinearMap.snd ℝ E ℝ) (p, 0) :=
        hasFDerivAt_snd
      have h3 : HasFDerivAt (fun q : E × ℝ => V q.1)
          ((fderiv ℝ V p).comp (ContinuousLinearMap.fst ℝ E ℝ)) (p, 0) :=
        (((hVs.differentiable (by simp)) p).hasFDerivAt.comp (p, (0 : ℝ)) h1 :)
      have h4 : HasFDerivAt (fun q : E × ℝ => F q.1)
          ((fderiv ℝ F p).comp (ContinuousLinearMap.fst ℝ E ℝ)) (p, 0) :=
        (((hF.differentiable (by simp)) p).hasFDerivAt.comp (p, (0 : ℝ)) h1 :)
      refine ((h1.add (h2.smul h3)).congr_fderiv ?_).prodMk h4
      ext v <;> simp
    have hinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨v, s⟩ h
      have h1 : v + s • V p = 0 := congrArg Prod.fst h
      have h2 : fderiv ℝ F p v = 0 := congrArg Prod.snd h
      have hv : v = -(s • V p) := eq_neg_of_add_eq_zero_left h1
      rw [hv, map_neg, map_smul, hDV, neg_eq_zero, smul_eq_mul] at h2
      have h3 : inner ℝ (V p) (V p) ≠ (0 : ℝ) := fun e => hreg p hp (inner_self_eq_zero.1 e)
      have hs : s = 0 := (mul_eq_zero.1 h2).resolve_right h3
      simp [hv, hs]
    let g := (LinearEquiv.ofBijective (L : E × ℝ →ₗ[ℝ] E × ℝ)
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).toContinuousLinearEquiv
    have hg : (g : E × ℝ →L[ℝ] E × ℝ) = L := ContinuousLinearMap.ext fun _ => rfl
    exact ⟨g, hg ▸ hD⟩
  -- where the derivative is invertible, and where `F` increases along the normal line
  set R : Set (E × ℝ) := fderiv ℝ Ψ ⁻¹' range ((↑) : ((E × ℝ) ≃L[ℝ] (E × ℝ)) → E × ℝ →L[ℝ] E × ℝ)
    with hR
  have hRo : IsOpen R := ContinuousLinearEquiv.isOpen.preimage
    (hΨs.continuous_fderiv (by simp))
  set G : Set (E × ℝ) := {q | ∀ s ∈ Icc (0 : ℝ) 1,
    0 < fderiv ℝ F (q.1 + (s * q.2) • V q.1) (V q.1)} with hG
  have hGo : IsOpen G := by
    have hc : Continuous fun z : (E × ℝ) × ℝ =>
        fderiv ℝ F (z.1.1 + (z.2 * z.1.2) • V z.1.1) (V z.1.1) := by
      have h1 : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
      have h2 : Continuous V := hVs.continuous
      exact (h1.comp (by fun_prop)).clm_apply (by fun_prop)
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have h := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := q)
      (P := fun q' s => 0 < fderiv ℝ F (q'.1 + (s * q'.2) • V q'.1) (V q'.1)) (K := Icc (0 : ℝ) 1)
      fun s hs => (hc.tendsto (q, s)).eventually_const_lt (hq s hs)
    exact h
  set K : Set (E × ℝ) := (F ⁻¹' {c}) ×ˢ {0} with hK
  have hKc : IsCompact K := hS.prod isCompact_singleton
  have hKR : K ⊆ R := by
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    obtain rfl : t = 0 := ht
    obtain ⟨g, hg⟩ := hder p hp
    exact ⟨g, hg.fderiv.symm⟩
  have hKG : K ⊆ G := by
    rintro ⟨p, t⟩ ⟨hp, ht⟩ s -
    obtain rfl : t = 0 := ht
    simp only [mul_zero, zero_smul, add_zero]
    rw [hDV]
    exact real_inner_self_pos.2 (hreg p hp)
  have hinjK : InjOn Ψ K := by
    rintro ⟨p, t⟩ ⟨-, ht⟩ ⟨p', t'⟩ ⟨-, ht'⟩ h
    obtain rfl : t = 0 := ht
    obtain rfl : t' = 0 := ht'
    have h1 := congrArg Prod.fst h
    simp only [hΨ, zero_smul, add_zero] at h1
    rw [h1]
  have hstrict : ∀ q ∈ R, ∃ g : (E × ℝ) ≃L[ℝ] (E × ℝ),
      HasStrictFDerivAt Ψ (g : E × ℝ →L[ℝ] E × ℝ) q := fun q hq => by
    obtain ⟨g, hg⟩ := hq
    refine ⟨g, hΨs.contDiffAt.hasStrictFDerivAt' ?_ (by simp)⟩
    rw [hg]
    exact ((hΨs.differentiable (by simp)) q).hasFDerivAt
  obtain ⟨U₀, hU₀o, hKU₀, hU₀⟩ := exists_injOn_nhds hKc (f := Ψ)
    (fun _ _ => hΨs.continuous.continuousAt) hinjK fun q hq => by
      obtain ⟨g, hg⟩ := hstrict q (hKR hq)
      exact ⟨(hg.toOpenPartialHomeomorph Ψ).source,
        (hg.toOpenPartialHomeomorph Ψ).open_source.mem_nhds hg.mem_toOpenPartialHomeomorph_source,
        (hg.toOpenPartialHomeomorph Ψ).injOn⟩
  set U : Set (E × ℝ) := U₀ ∩ R ∩ G with hUdef
  have hUo : IsOpen U := (hU₀o.inter hRo).inter hGo
  have hKU : K ⊆ U := fun q hq => ⟨⟨hKU₀ hq, hKR hq⟩, hKG hq⟩
  have hUinj : InjOn Ψ U := hU₀.mono fun q hq => hq.1.1
  have himg : ∀ U' : Set (E × ℝ), IsOpen U' → U' ⊆ R → IsOpen (Ψ '' U') := fun U' ho hs => by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨g, hg⟩ := hstrict q (hs hq)
    rw [← hg.map_nhds_eq_of_equiv]
    exact image_mem_map (ho.mem_nhds hq)
  set inv : E × ℝ → E × ℝ := Function.invFunOn Ψ U with hinv
  have hleft : ∀ q ∈ U, inv (Ψ q) = q := fun q hq => hUinj.leftInvOn_invFunOn hq
  have hright : ∀ y ∈ Ψ '' U, inv y ∈ U ∧ Ψ (inv y) = y := fun y hy =>
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hinvs : ContDiffOn ℝ ∞ inv (Ψ '' U) := by
    rintro _ ⟨q, hq, rfl⟩
    refine ContDiffAt.contDiffWithinAt ?_
    obtain ⟨g, hg⟩ := hstrict q hq.1.2
    set e₀ := hg.toOpenPartialHomeomorph Ψ with he₀
    set e := e₀.restrOpen U hUo with he
    have hqe : q ∈ e.source := ⟨hg.mem_toOpenPartialHomeomorph_source, hq⟩
    have hΨe : Ψ q ∈ e.target := e.map_source hqe
    have hsymm : e.symm (Ψ q) = q := e.left_inv hqe
    have h1 : ContDiffAt ℝ ∞ e.symm (Ψ q) := by
      refine e.contDiffAt_symm (f₀' := g) hΨe ?_ ?_
      · rw [hsymm]
        exact hg.hasFDerivAt
      · exact hΨs.contDiffAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds hΨe] with y hy
    have h2 : e.symm y ∈ U := (e.map_target hy).2
    have h3 : Ψ (e.symm y) = y := e.right_inv hy
    conv_lhs => rw [← h3]
    exact hleft _ h2
  set W : Set E := (fun x => (x, c)) ⁻¹' (Ψ '' U) with hW
  have hWo : IsOpen W := (himg U hUo fun q hq => hq.1.2).preimage (by fun_prop)
  obtain ⟨u, v, -, hv, hSu, h0v, huv⟩ :=
    generalized_tube_lemma hS isCompact_singleton hUo hKU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  have hline : ∀ p, F p = c → ∀ t : ℝ, |t| < ε → (p, t) ∈ U := fun p hp t ht =>
    huv ⟨hSu hp, hball (by simpa using ht)⟩
  have hΨline : ∀ p, F p = c → ∀ t : ℝ, Ψ (p, t) = (p + t • V p, c) := fun p hp t => by
    simp [hΨ, hp]
  have hcoord : ∀ x ∈ W, F (inv (x, c)).1 = c ∧
      x = (inv (x, c)).1 + (inv (x, c)).2 • V (inv (x, c)).1 ∧ inv (x, c) ∈ U := fun x hx => by
    obtain ⟨h1, h2⟩ := hright _ hx
    exact ⟨congrArg Prod.snd h2, (congrArg Prod.fst h2).symm, h1⟩
  have hsm : ContDiffOn ℝ ∞ (fun x => inv (x, c)) W :=
    hinvs.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x hx => hx
  refine ⟨W, fun x => (inv (x, c)).1, fun x => (inv (x, c)).2, ε, hWo, ?_, hε,
    contDiff_fst.comp_contDiffOn hsm, contDiff_snd.comp_contDiffOn hsm,
    fun x hx => ⟨(hcoord x hx).1, (hcoord x hx).2.1⟩, fun x hx => ?_, fun p hp t ht => ?_⟩
  · intro p hp
    have h0 := hline p hp 0 (by simpa using hε)
    refine ⟨(p, 0), h0, ?_⟩
    rw [hΨline p hp, zero_smul, add_zero]
  · obtain ⟨h1, h2, h3⟩ := hcoord x hx
    set p := (inv (x, c)).1 with hp
    set t := (inv (x, c)).2 with ht
    have hG3 : (p, t) ∈ G := h3.2
    have hd : ∀ s : ℝ, HasDerivAt (fun s => F (p + (s * t) • V p))
        (fderiv ℝ F (p + (s * t) • V p) (V p) * t) s := fun s => by
      have h4 : HasDerivAt (fun s : ℝ => p + (s * t) • V p) (t • V p) s := by
        have h5 := (((hasDerivAt_id s).mul_const t).smul_const (V p)).const_add p
        simpa using h5
      have h6 := ((hF.differentiable (by simp)) (p + (s * t) • V p)).hasFDerivAt.comp_hasDerivAt s h4
      rw [map_smul, smul_eq_mul, mul_comm] at h6
      exact h6
    obtain ⟨s, hs, hms⟩ := exists_hasDerivAt_eq_slope (fun s => F (p + (s * t) • V p))
      (fun s => fderiv ℝ F (p + (s * t) • V p) (V p) * t) zero_lt_one
      (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s _ => hd s
    have hpos : 0 < fderiv ℝ F (p + (s * t) • V p) (V p) := hG3 s (Ioo_subset_Icc_self hs)
    have hFx : F x - c = fderiv ℝ F (p + (s * t) • V p) (V p) * t := by
      rw [hms]
      simp only [one_mul, zero_mul, zero_smul, add_zero, sub_zero, div_one]
      rw [h1, ← h2]
    constructor
    · rw [← sub_pos (a := F x), hFx, mul_pos_iff_of_pos_left hpos]
    · rw [← sub_eq_zero (a := F x), hFx, mul_eq_zero, or_iff_right hpos.ne']
  · have h := hline p hp t ht
    have hx : (p + t • V p, c) = Ψ (p, t) := (hΨline p hp t).symm
    have hmem : p + t • V p ∈ W := ⟨(p, t), h, hx.symm⟩
    refine ⟨hmem, ?_, ?_⟩
    · change (inv (p + t • V p, c)).1 = p
      rw [hx, hleft _ h]
    · change (inv (p + t • V p, c)).2 = t
      rw [hx, hleft _ h]

end SmoothAsphericalDimFour.Smooth
