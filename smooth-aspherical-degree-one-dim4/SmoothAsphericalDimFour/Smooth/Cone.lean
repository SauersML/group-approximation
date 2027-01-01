/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Smooth.Collar
public import SmoothAsphericalDimFour.Aspherical.ConicalDef

/-!
# A smooth domain has a conical neighbourhood with a smooth flip

Let `F` be smooth, `lvl` a regular value and `N = {F >= lvl}` compact.  Then `N` has an open
neighbourhood `O` with a conical structure whose core is `N` (`exists_conical`): the collar
coordinate, rescaled to run through `[0, ∞)`, is `ρ`, and `a • x` moves `x` along its normal line to
the point with `ρ` multiplied by `a`.  The flip `x ↦ ρ(x)⁻² • x` is smooth.  So the exchange along
`O` of smooth manifolds is smooth (`Smooth/Exchange.lean`).
-/

@[expose] public section

open Set Topology Filter
open scoped Manifold ContDiff NNReal

noncomputable section

namespace SmoothAsphericalDimFour.Smooth

open SmoothAsphericalDimFour.Aspherical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : E → ℝ} {lvl : ℝ}

theorem exists_conical (hF : ContDiff ℝ ∞ F) (hN : IsCompact {x | lvl ≤ F x})
    (hreg : ∀ p, F p = lvl → gradient F p ≠ 0) :
    ∃ (O : TopologicalSpace.Opens E) (_ : MulAction ℝ≥0 O) (ρ : O → ℝ≥0), IsConical ρ ∧
      (∀ x : O, ρ x = 0 ↔ lvl ≤ F x.1) ∧ {x | lvl ≤ F x} ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : O => (ρ x)⁻¹ ^ 2 • x) {x | ρ x ≠ 0} := by
  classical
  have hSc : IsCompact (F ⁻¹' {lvl}) :=
    hN.of_isClosed_subset (isClosed_singleton.preimage hF.continuous) fun x (hx : F x = lvl) =>
      hx.ge
  obtain ⟨W, r, τ, ε, hWo, hSW, hε, hr, hτ, hdec, hsign, hline⟩ := exists_collar hF hSc hreg
  have hg : ContDiff ℝ ∞ (gradient F) := contDiff_gradient hF
  -- the neighbourhood
  set O : Set E := {x | lvl < F x} ∪ {x ∈ W | -ε < τ x} with hO
  have hOo : IsOpen O := by
    refine (isOpen_lt continuous_const hF.continuous).union ?_
    exact hτ.continuousOn.isOpen_inter_preimage hWo isOpen_Ioi
  have hNO : {x | lvl ≤ F x} ⊆ O := by
    intro x (hx : lvl ≤ F x)
    rcases hx.lt_or_eq with h | h
    · exact Or.inl h
    · have hxW : x ∈ W := hSW h.symm
      refine Or.inr ⟨hxW, ?_⟩
      rw [(hsign x hxW).2.2 h.symm]
      exact neg_neg_of_pos hε
  -- outside of `N` we are in the collar
  have out : ∀ x ∈ O, F x ≤ lvl → x ∈ W ∧ -ε < τ x ∧ τ x ≤ 0 := by
    intro x hx hFx
    rcases hx with hx | ⟨hxW, hxε⟩
    · exact absurd hx (not_lt.2 hFx)
    refine ⟨hxW, hxε, ?_⟩
    rcases hFx.lt_or_eq with h | h
    · by_contra hc
      exact absurd ((hsign x hxW).1.1 (not_le.1 hc)) (not_lt.2 h.le)
    · exact ((hsign x hxW).2.2 h).le
  -- the point at height `-s` over `p`
  have at_height : ∀ p, F p = lvl → ∀ s : ℝ, 0 ≤ s → s < ε →
      p + (-s) • gradient F p ∈ O ∧ F (p + (-s) • gradient F p) ≤ lvl ∧
        r (p + (-s) • gradient F p) = p ∧ τ (p + (-s) • gradient F p) = -s := by
    intro p hp s hs0 hs1
    obtain ⟨hW, hrp, hτp⟩ := hline p hp (-s) (by rwa [abs_neg, abs_of_nonneg hs0])
    have hFle : F (p + (-s) • gradient F p) ≤ lvl := by
      by_contra hc
      have := (hsign _ hW).1.2 (not_le.1 hc)
      rw [hτp] at this
      linarith
    exact ⟨Or.inr ⟨hW, by rw [hτp]; linarith⟩, hFle, hrp, hτp⟩
  have level : ∀ x ∈ O, F x ≤ lvl → F (r x) = lvl := fun x hx h => (hdec x (out x hx h).1).1
  have height : ∀ x ∈ O, F x ≤ lvl → 0 ≤ -τ x ∧ -τ x < ε := fun x hx h => by
    obtain ⟨-, h1, h2⟩ := out x hx h
    exact ⟨by linarith, by linarith⟩
  have recon : ∀ x ∈ O, F x ≤ lvl → r x + (-(-τ x)) • gradient F (r x) = x := fun x hx h => by
    rw [neg_neg]
    exact (hdec x (out x hx h).1).2.symm
  have on_level : ∀ x ∈ O, F x = lvl → τ x = 0 ∧ r x = x := by
    intro x hx h
    have hW := (out x hx h.le).1
    have h0 : τ x = 0 := (hsign x hW).2.2 h
    refine ⟨h0, ?_⟩
    have := (hdec x hW).2
    rw [h0, zero_smul, add_zero] at this
    exact this.symm
  -- the coordinate
  set q : E → ℝ := fun x => -τ x / (ε + τ x) with hq
  have q_nonneg : ∀ x ∈ O, F x ≤ lvl → 0 ≤ q x := fun x hx h => by
    have := height x hx h
    exact div_nonneg this.1 (by linarith [this.2])
  set ρr : E → ℝ := fun x => if F x ≤ lvl then q x else 0 with hρr
  have ρr_nonneg : ∀ x : O, 0 ≤ ρr x.1 := fun x => by
    simp only [hρr]
    split_ifs with h
    · exact q_nonneg x.1 x.2 h
    · exact le_rfl
  set ρ : O → ℝ≥0 := fun x => ⟨ρr x.1, ρr_nonneg x⟩ with hρ
  have ρ_out : ∀ x : O, F x.1 ≤ lvl → (ρ x : ℝ) = q x.1 := fun x h => by
    change ρr x.1 = q x.1
    simp only [hρr, if_pos h]
  have ρ_in : ∀ x : O, ¬ F x.1 ≤ lvl → (ρ x : ℝ) = 0 := fun x h => by
    change ρr x.1 = 0
    simp only [hρr, if_neg h]
  -- the height that belongs to a value of the coordinate
  set hgt : ℝ → ℝ := fun y => ε * y / (1 + y) with hhgt
  have hgt_mem : ∀ y : ℝ, 0 ≤ y → 0 ≤ hgt y ∧ hgt y < ε := fun y hy => by
    have h1 : 0 < 1 + y := by linarith
    refine ⟨div_nonneg (mul_nonneg hε.le hy) h1.le, ?_⟩
    simp only [hhgt]
    rw [div_lt_iff₀ h1]
    nlinarith
  have q_hgt : ∀ y : ℝ, 0 ≤ y → hgt y / (ε - hgt y) = y := fun y hy => by
    have h1 : (1 + y) ≠ 0 := by positivity
    have h2 : ε - hgt y = ε / (1 + y) := by
      simp only [hhgt]
      field_simp
      ring
    rw [h2]
    simp only [hhgt]
    field_simp
  have hgt_q : ∀ x ∈ O, F x ≤ lvl → hgt (q x) = -τ x := fun x hx h => by
    have h1 := height x hx h
    have h2 : ε + τ x ≠ 0 := by
      have : 0 < ε + τ x := by linarith [h1.2]
      exact this.ne'
    simp only [hhgt, hq]
    have h3 : 1 + -τ x / (ε + τ x) = ε / (ε + τ x) := by
      field_simp
      ring
    rw [h3]
    field_simp
  -- the action
  set mv : ℝ → E → E := fun y x => r x + (-(hgt y)) • gradient F (r x) with hmv
  have mv_spec : ∀ x ∈ O, F x ≤ lvl → ∀ y : ℝ, 0 ≤ y →
      mv y x ∈ O ∧ F (mv y x) ≤ lvl ∧ r (mv y x) = r x ∧ τ (mv y x) = -(hgt y) := by
    intro x hx h y hy
    exact at_height (r x) (level x hx h) (hgt y) (hgt_mem y hy).1 (hgt_mem y hy).2
  set act : ℝ≥0 → E → E := fun a x => if F x ≤ lvl then mv (a * q x) x else x with hact
  have act_mem : ∀ (a : ℝ≥0) (x : O), act a x.1 ∈ O := by
    intro a x
    simp only [hact]
    split_ifs with h
    · exact (mv_spec x.1 x.2 h _ (mul_nonneg a.2 (q_nonneg x.1 x.2 h))).1
    · exact x.2
  let sm : SMul ℝ≥0 O := ⟨fun a x => ⟨act a x.1, act_mem a x⟩⟩
  have smul_val : ∀ (a : ℝ≥0) (x : O), (sm.smul a x).1 = act a x.1 := fun _ _ => rfl
  have act_out : ∀ (a : ℝ≥0) (x : O), F x.1 ≤ lvl → act a x.1 = mv (a * q x.1) x.1 :=
    fun a x h => by simp only [hact, if_pos h]
  have act_in : ∀ (a : ℝ≥0) (x : O), ¬ F x.1 ≤ lvl → act a x.1 = x.1 :=
    fun a x h => by simp only [hact, if_neg h]
  have q_act : ∀ (a : ℝ≥0) (x : O), F x.1 ≤ lvl →
      F (act a x.1) ≤ lvl ∧ q (act a x.1) = a * q x.1 ∧ r (act a x.1) = r x.1 := by
    intro a x h
    have hy := mul_nonneg a.2 (q_nonneg x.1 x.2 h)
    obtain ⟨-, h2, h3, h4⟩ := mv_spec x.1 x.2 h _ hy
    rw [act_out a x h]
    refine ⟨h2, ?_, h3⟩
    have h5 : q (mv (a * q x.1) x.1) =
        hgt (a * q x.1) / (ε - hgt (a * q x.1)) := by
      refine (congrArg (fun t => -t / (ε + t)) h4).trans ?_
      simp only [neg_neg, ← sub_eq_add_neg]
      try rfl
    rw [h5]
    exact q_hgt _ hy
  have fix : ∀ (a : ℝ≥0) (x : O), lvl ≤ F x.1 → act a x.1 = x.1 := by
    intro a x h
    by_cases h' : F x.1 ≤ lvl
    · obtain ⟨h1, h2⟩ := on_level x.1 x.2 (le_antisymm h' h)
      have h3 : q x.1 = 0 := by simp only [hq, h1, neg_zero, zero_div]
      have h4 : hgt 0 = 0 := by simp only [hhgt, mul_zero, zero_div]
      rw [act_out a x h', h3, mul_zero]
      simp only [hmv, h4, neg_zero, zero_smul, add_zero, h2]
    · exact act_in a x h'
  have one_act : ∀ x : O, act 1 x.1 = x.1 := by
    intro x
    by_cases h : F x.1 ≤ lvl
    · rw [act_out 1 x h, NNReal.coe_one, one_mul]
      simp only [hmv]
      rw [hgt_q x.1 x.2 h]
      exact recon x.1 x.2 h
    · exact act_in 1 x h
  have mul_act : ∀ (a b : ℝ≥0) (x : O), act (a * b) x.1 = act a (act b x.1) := by
    intro a b x
    by_cases h : F x.1 ≤ lvl
    · obtain ⟨h1, h2, h3⟩ := q_act b x h
      have e := act_out a ⟨act b x.1, act_mem b x⟩ h1
      change act a (act b x.1) = mv (a * q (act b x.1)) (act b x.1) at e
      rw [e, act_out _ x h, h2]
      simp only [hmv, h3, NNReal.coe_mul, mul_assoc]
    · rw [act_in b x h, act_in _ x h, act_in _ x h]
  let M : MulAction ℝ≥0 O :=
    { sm with
      one_smul := fun x => Subtype.ext (one_act x)
      mul_smul := fun a b x => Subtype.ext (mul_act a b x) }
  -- continuity
  have rc : ContinuousOn r {x : E | x ∈ O ∧ F x ≤ lvl} :=
    hr.continuousOn.mono fun x hx => (out x hx.1 hx.2).1
  have τc : ContinuousOn τ {x : E | x ∈ O ∧ F x ≤ lvl} :=
    hτ.continuousOn.mono fun x hx => (out x hx.1 hx.2).1
  have qc : ContinuousOn q {x : E | x ∈ O ∧ F x ≤ lvl} :=
    τc.neg.div (continuousOn_const.add τc) fun x hx => by
      have := height x hx.1 hx.2
      have h2 : 0 < ε + τ x := by linarith [this.2]
      exact h2.ne'
  have Fc : Continuous fun x : O => F x.1 := hF.continuous.comp continuous_subtypeVal
  have frontier_sub : frontier {x : O | F x.1 ≤ lvl} ⊆ {x : O | F x.1 = lvl} :=
    frontier_le_subset_eq Fc continuous_const
  have closure_sub : closure {x : O | F x.1 ≤ lvl} ⊆ {x : O | F x.1 ≤ lvl} :=
    (isClosed_le Fc continuous_const).closure_subset
  have ρc : Continuous fun x : O => (ρ x : ℝ) := by
    change Continuous fun x : O => if F x.1 ≤ lvl then q x.1 else 0
    refine continuous_if (fun x hx => ?_) ?_ continuousOn_const
    · have h := frontier_sub hx
      have h1 := (on_level x.1 x.2 h).1
      simp only [hq, h1, neg_zero, zero_div]
    · exact qc.comp continuous_subtypeVal.continuousOn fun x hx => ⟨x.2, closure_sub hx⟩
  have actc : Continuous fun p : ℝ≥0 × O => act p.1 p.2.1 := by
    change Continuous fun p : ℝ≥0 × O =>
      if F p.2.1 ≤ lvl then mv (p.1 * q p.2.1) p.2.1 else p.2.1
    have hc : Continuous fun p : ℝ≥0 × O => F p.2.1 := Fc.comp continuous_snd
    refine continuous_if (fun p hp => ?_) ?_
      (continuous_subtypeVal.comp continuous_snd).continuousOn
    · have h : F p.2.1 = lvl := frontier_le_subset_eq hc continuous_const hp
      have h1 := fix p.1 p.2 h.ge
      rwa [act_out p.1 p.2 h.le] at h1
    · have hcl : closure {p : ℝ≥0 × O | F p.2.1 ≤ lvl} ⊆ {p : ℝ≥0 × O | F p.2.1 ≤ lvl} :=
        (isClosed_le hc continuous_const).closure_subset
      have hm : MapsTo (fun p : ℝ≥0 × O => p.2.1) (closure {p : ℝ≥0 × O | F p.2.1 ≤ lvl})
          {x : E | x ∈ O ∧ F x ≤ lvl} := fun p hp => ⟨p.2.2, hcl hp⟩
      have c2 : Continuous fun p : ℝ≥0 × O => p.2.1 := continuous_subtypeVal.comp continuous_snd
      have hrc := rc.comp c2.continuousOn hm
      have hqc := qc.comp c2.continuousOn hm
      have hy := (NNReal.continuous_coe.comp continuous_fst).continuousOn.mul hqc
      have hh : ContinuousOn (fun p : ℝ≥0 × O => hgt (p.1 * q p.2.1))
          (closure {p : ℝ≥0 × O | F p.2.1 ≤ lvl}) := by
        refine (continuousOn_const.mul hy).div (continuousOn_const.add hy) fun p hp => ?_
        have h0 : 0 ≤ (p.1 : ℝ) * q p.2.1 := mul_nonneg p.1.2 (q_nonneg _ p.2.2 (hcl hp))
        have h2 : (0 : ℝ) < 1 + p.1 * q p.2.1 := by linarith
        exact h2.ne'
      exact hrc.add (hh.neg.smul (hg.continuous.comp_continuousOn hrc))
  have ρ0 : ∀ x : O, ρ x = 0 ↔ lvl ≤ F x.1 := by
    intro x
    rw [← NNReal.coe_eq_zero]
    by_cases h : F x.1 ≤ lvl
    · rw [ρ_out x h]
      have h1 := height x.1 x.2 h
      have h2 : ε + τ x.1 ≠ 0 := by
        have : 0 < ε + τ x.1 := by linarith [h1.2]
        exact this.ne'
      simp only [hq, div_eq_zero_iff, h2, or_false, neg_eq_zero]
      rw [(hsign x.1 (out x.1 x.2 h).1).2]
      exact ⟨fun e => e.ge, fun e => le_antisymm h e⟩
    · rw [ρ_in x h]
      exact iff_of_true rfl (not_le.1 h).le
  refine ⟨⟨O, hOo⟩, M, ρ, ?_, ρ0, hNO, ?_⟩
  · refine ⟨actc.subtype_mk _, NNReal.isEmbedding_coe.continuous_iff.2 ρc, fun a x => ?_, fun a x h => ?_, fun s => ?_⟩
    · refine NNReal.eq ?_
      rw [NNReal.coe_mul]
      by_cases h : F x.1 ≤ lvl
      · obtain ⟨h1, h2, -⟩ := q_act a x h
        have e1 := ρ_out ⟨act a x.1, act_mem a x⟩ h1
        rw [ρ_out x h]
        exact e1.trans h2
      · have e : (⟨act a x.1, act_mem a x⟩ : O) = x := Subtype.ext (act_in a x h)
        have e' : ρ (⟨act a x.1, act_mem a x⟩ : O) = ρ x := by rw [e]
        rw [ρ_in x h, mul_zero]
        exact (congrArg NNReal.toReal e').trans (ρ_in x h)
    · exact Subtype.ext (fix a x ((ρ0 x).1 h))
    · -- compactness
      set S : Set E := {x | lvl ≤ F x} ∪
        (fun z : E × ℝ => z.1 + (-z.2) • gradient F z.1) '' ((F ⁻¹' {lvl}) ×ˢ Icc 0 (hgt s))
        with hS
      have hScpt : IsCompact S := by
        refine hN.union ((hSc.prod isCompact_Icc).image ?_)
        exact continuous_fst.add (continuous_snd.neg.smul (hg.continuous.comp continuous_fst))
      have hSO : S ⊆ O := by
        rintro x (hx | ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩)
        · exact hNO hx
        · exact (at_height p hp t ht.1 (ht.2.trans_lt (hgt_mem s s.2).2)).1
      have eS : Subtype.val '' {x : O | ρ x ≤ s} = S := by
        refine Subset.antisymm ?_ fun x hx => ?_
        · rintro _ ⟨x, hx, rfl⟩
          by_cases h : F x.1 ≤ lvl
          · refine Or.inr ⟨(r x.1, -τ x.1), ⟨level x.1 x.2 h, (height x.1 x.2 h).1, ?_⟩,
              recon x.1 x.2 h⟩
            have h1 : q x.1 ≤ s := by
              rw [← ρ_out x h]
              exact_mod_cast hx
            rw [← hgt_q x.1 x.2 h]
            have h2 := q_nonneg x.1 x.2 h
            simp only [hhgt]
            rw [div_le_div_iff₀ (by linarith) (by linarith [s.2])]
            nlinarith [mul_le_mul_of_nonneg_left h1 hε.le]
          · exact Or.inl (not_le.1 h).le
        · refine ⟨⟨x, hSO hx⟩, ?_, rfl⟩
          rcases hx with hx | ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩
          · change ρ ⟨x, _⟩ ≤ s
            rw [(ρ0 ⟨x, hSO (Or.inl hx)⟩).2 hx]
            exact zero_le
          · obtain ⟨hmem, hFle, -, hτ'⟩ := at_height p hp t ht.1 (ht.2.trans_lt (hgt_mem s s.2).2)
            have h1 := ρ_out ⟨_, hmem⟩ hFle
            have h2 : q (p + (-t) • gradient F p) = t / (ε - t) := by
              simp only [hq, hτ', neg_neg, ← sub_eq_add_neg]
            change ρ ⟨p + (-t) • gradient F p, hmem⟩ ≤ s
            rw [← NNReal.coe_le_coe]
            refine (h1.trans h2).le.trans ?_
            have h3 : t < ε := ht.2.trans_lt (hgt_mem s s.2).2
            rw [div_le_iff₀ (by linarith)]
            have h4 := ht.2
            simp only [hhgt] at h4
            rw [le_div_iff₀ (by linarith [s.2])] at h4
            nlinarith
      rw [Subtype.isCompact_iff]
      exact (congrArg IsCompact eS).mpr hScpt
  · -- the flip is smooth
    intro x hx
    have hx0 : ¬ lvl ≤ F x.1 := fun h => hx ((ρ0 x).2 h)
    have hxlt : F x.1 < lvl := not_le.1 hx0
    have hxW := (out x.1 x.2 hxlt.le).1
    refine ContMDiffAt.contMDiffWithinAt ?_
    set Φ : E → E := fun y => r y + (-(ε / (1 + q y))) • gradient F (r y) with hΦ
    have hΦs : ContDiffAt ℝ ∞ Φ x.1 := by
      have hWn : W ∈ 𝓝 x.1 := hWo.mem_nhds hxW
      have h1 := hr.contDiffAt hWn
      have h2 := hτ.contDiffAt hWn
      have hh := height x.1 x.2 hxlt.le
      have hd : ε + τ x.1 ≠ 0 := by
        have : 0 < ε + τ x.1 := by linarith [hh.2]
        exact this.ne'
      have h3 : ContDiffAt ℝ ∞ q x.1 := h2.neg.div (contDiffAt_const.add h2) hd
      have hd2 : 1 + q x.1 ≠ 0 := by
        have := q_nonneg x.1 x.2 hxlt.le
        have h4 : 0 < 1 + q x.1 := by linarith
        exact h4.ne'
      exact h1.add ((contDiffAt_const.div (contDiffAt_const.add h3) hd2).neg.smul
        (hg.contDiffAt.comp x.1 h1))
    have ev : ∀ᶠ y : (⟨O, hOo⟩ : TopologicalSpace.Opens E) in 𝓝 x,
        act ((ρ y)⁻¹ ^ 2) y.1 = Φ y.1 := by
      have : ∀ᶠ y : (⟨O, hOo⟩ : TopologicalSpace.Opens E) in 𝓝 x, F y.1 < lvl :=
        Fc.continuousAt.eventually_lt_const hxlt
      filter_upwards [this] with y hy
      change act ((ρ y)⁻¹ ^ 2) y.1 = Φ y.1
      rw [act_out _ y hy.le]
      have h1 : 0 < q y.1 := by
        have h2 : (ρ y : ℝ) ≠ 0 := fun h => by
          rw [NNReal.coe_eq_zero] at h
          exact absurd ((ρ0 y).1 h) (not_le.2 hy)
        rw [ρ_out y hy.le] at h2
        exact lt_of_le_of_ne (q_nonneg y.1 y.2 hy.le) (Ne.symm h2)
      have h3 : (((ρ y)⁻¹ ^ 2 : ℝ≥0) : ℝ) * q y.1 = (q y.1)⁻¹ := by
        rw [NNReal.coe_pow, NNReal.coe_inv, ρ_out y hy.le]
        field_simp
      have h4 : hgt (q y.1)⁻¹ = ε / (1 + q y.1) := by
        simp only [hhgt]
        have := h1.ne'
        field_simp
        ring
      simp only [hmv, hΦ, h3, h4]
    have h5 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
        (Subtype.val ∘ fun y : (⟨O, hOo⟩ : TopologicalSpace.Opens E) =>
          (⟨act ((ρ y)⁻¹ ^ 2) y.1, act_mem _ y⟩ : (⟨O, hOo⟩ : TopologicalSpace.Opens E))) x := by
      have h6 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun y : (⟨O, hOo⟩ : TopologicalSpace.Opens E) =>
          Φ y.1) x := (hΦs.contMDiffAt).comp x contMDiff_subtypeVal.contMDiffAt
      exact h6.congr_of_eventuallyEq ev
    exact (ContMDiffAt.subtypeVal_comp_iff ⟨O, hOo⟩ _ x).1 h5

end SmoothAsphericalDimFour.Smooth
