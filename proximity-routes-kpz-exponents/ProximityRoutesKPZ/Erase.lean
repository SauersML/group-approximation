/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.ContactMeas
public import ProximityRoutesKPZ.IrregularProb
public import ProximityRoutesKPZ.Mix

/-!
# Contacts and events which stay unlikely given the outside (Corollary 7.2 of chapter 1)

The points inside the disc are taken from the first sample and the points outside from the second.
An event which has probability at most `y` for every second sample multiplies the probability of a
contact by about `y`, up to a change of scale.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter
open ProximityRoutesKPZ.Good ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Law
open scoped ENNReal

namespace ProximityRoutesKPZ
namespace Cut

universe u

/-! ### Locality -/

lemma In_mix {V W : Set ℂ} {j : ℕ} {q : ℤ × ℤ} (h : In V j q) :
    In (mix (ball (xc q) (sa j)) V W) j q := by
  obtain ⟨⟨s, s10, hs, occ⟩, few⟩ := h
  refine ⟨⟨s, s10, hs, ?_⟩, ?_⟩
  · have s0 : (0 : ℝ) < s := by
      have : 0 < s := by omega
      exact_mod_cast this
    refine (occ_iff_of_agree s0 ?_).1 occ
    exact (mix_inter_of_subset (ball_subset_ball hs)).symm
  · rw [mix_inter_of_subset subset_rfl]
    exact few

lemma Out_mix {V W : Set ℂ} {j : ℕ} {q : ℤ × ℤ} (h : Out W j q) :
    Out (mix (ball (xc q) (sa j)) V W) j q := by
  intro i hi
  obtain ⟨good, few⟩ := h i hi
  have mono := sa_mono hi
  have dis : Disjoint (ann i (xc q)) (ball (xc q) (sa j)) := by
    refine disjoint_left.2 fun v hv hb => hv.2 ?_
    exact mem_closedBall.2 ((mem_ball.1 hb).le.trans mono)
  have dis' : Disjoint (ball (xc q) (4 * sa i) \ ball (xc q) (sa i)) (ball (xc q) (sa j)) := by
    refine disjoint_left.2 fun v hv hb => hv.2 ?_
    exact mem_ball.2 ((mem_ball.1 hb).trans_le mono)
  refine ⟨fun k w hw hwk => ?_, ?_⟩
  · have sub := square_subset_ann (j := i) hw hwk
    have g := good k w hw hwk
    rw [isGood_iff_inter (four_le_sc i)] at g ⊢
    rwa [mix_inter_of_disjoint (dis.mono_left sub)]
  · rw [mix_inter_of_disjoint dis']
    exact few

/-! ### Corollary 7.2 -/

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  {E : Set ℂ → ℂ → ℂ → Prop} {n μ K : ℝ}

/-- The cell is regular at the scale `j` and there is a contact. -/
def Touch (M : Map) (S : Sources) (j : ℕ) (q : ℤ × ℤ) (h g : ℝ) : Prop :=
  Reg M.V j q ∧ Contact M S (xc q) h g

/-- What a contact at the scale `j` gives in another filling of the disc. -/
def Trace (M : Map) (S : Sources) (j : ℕ) (q : ℤ × ℤ) : Prop :=
  Reg M.V j q ∧ (Contact M S (xc q) (sa j ^ 7) ((sa j ^ 7) ^ 6) ∨
    Special M S (xc q) (sa j ^ 7))

/-- **Corollary 7.2.** -/
theorem exists_erase_bound : ∃ j₀ : ℕ, ∀ j ≥ j₀,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ E, IsNetworkRule E → ∀ n μ K : ℝ,
      Valid ⟨E, ∅, n, μ, K⟩ → μ ≤ sa j → 1000 * K ≤ sa j →
      ∀ q : ℤ × ℤ, xc q ∈ strip ⟨E, ∅, n, μ, K⟩ → ∀ S : Sources, S.o₁.re = 0 → S.o₂.re = 0 →
      ∀ g ≤ sa j ^ 6, ∀ Y : Set (Ω × Ω), MeasurableSet Y → ∀ y : ℝ≥0∞,
        (∀ b, P {a | (a, b) ∈ Y} ≤ y) →
        (P.prod P) ({p | Touch ⟨E, mix (ball (xc q) (sa j)) (ω p.1) (ω p.2), n, μ, K⟩ S j q
            (sa j) g} ∩ Y)
          ≤ 2 * y * (P.prod P)
            {p | Trace ⟨E, mix (ball (xc q) (sa j)) (ω p.1) (ω p.2), n, μ, K⟩ S j q} := by
  obtain ⟨CR, hCR, j₁, hreg⟩ := exists_reg_bound.{u}
  have ev : ∀ᶠ j : ℕ in atTop, CR * Real.exp (-(sc j ^ 2 / 4)) ≤ 1 / 2 := by
    have t : Tendsto (fun j => sc j ^ 2 / 4) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_sc).atTop_div_const four_pos
    have z := (Real.tendsto_exp_neg_atTop_nhds_zero.comp t).const_mul CR
    rw [mul_zero] at z
    exact z.eventually (eventually_le_nhds (by norm_num))
  obtain ⟨j₂, hj₂⟩ := eventually_atTop.1 ev
  refine ⟨max j₁ j₂, fun j hj Ω _ P _ ω hω E hE n μ K hv hμ price q hq S s1 s2 g hg Y hY y
    small => ?_⟩
  set U := ball (xc q) (sa j) with hU
  set ω₂ : Ω × Ω → Set ℂ := fun p => mix U (ω p.1) (ω p.2) with hω₂
  have h₂ : IsPoissonProcess (P.prod P) ω₂ := isPoisson_mix hω measurableSet_ball
  have rp : Meas.RandomPoints ω₂ := ⟨h₂.locallyFinite, h₂.measurable_count⟩
  set M : Ω × Ω → Map := fun p => ⟨E, ω₂ p, n, μ, K⟩ with hM
  set good : Ω × Ω → Prop := fun p => GeneralPosition (ω₂ p) ∧ Connected (M p) with hgood
  have ae_good : ∀ᵐ p ∂P.prod P, good p :=
    h₂.ae_generalPosition.and (ae_connected h₂ hE hv)
  have face : ∀ o : ℂ, o.re = 0 → o ∈ strip ⟨E, ∅, n, μ, K⟩ :=
    fun o ho => ⟨ho.ge, ho.le.trans hv.n_nonneg⟩
  -- the measurable version of the trace
  obtain ⟨D, D', Dm, D'm, hD⟩ := exists_measurable_contact rp hE hv
    (α := Ω × Ω) measurable_id (o₁ := S.o₁) (o₂ := S.o₂) s1 s2 (c₁ := fun _ => S.c₁)
    (c₂ := fun _ => S.c₂) measurable_const measurable_const (xc q) (sa j ^ 7)
    ((sa j ^ 7) ^ 6)
  set G : Set (Ω × Ω) := {p | Reg (ω₂ p) j q} ∩ (D ∪ D') with hG
  have Gm : MeasurableSet G :=
    ((measurableSet_in h₂ j q).inter (measurableSet_out h₂ j q)).inter (Dm.union D'm)
  have Geq : ∀ p, good p → (p ∈ G ↔ Trace (M p) S j q) := by
    intro p gp
    have := hD p gp.2
    exact and_congr Iff.rfl (or_congr this.1 this.2)
  set H : Set Ω := {b | (2 : ℝ≥0∞)⁻¹ ≤ P ((fun a => (a, b)) ⁻¹' G)} with hH
  have Hm : MeasurableSet H :=
    measurableSet_le measurable_const (measurable_measure_prodMk_right Gm)
  -- many fillings of the disc are regular
  have many : (2 : ℝ≥0∞)⁻¹ ≤ P {a | In (ω a) j q} := by
    have bad : P {a | ¬ In (ω a) j q} ≤ (2 : ℝ≥0∞)⁻¹ := by
      refine (measure_mono (show {a | ¬ In (ω a) j q} ⊆ {a | ¬ Reg (ω a) j q} from
        fun a ha c => ha c.1)).trans ((hreg j (le_trans (le_max_left _ _) hj) Ω P ω hω q).trans
          ((ENNReal.ofReal_le_ofReal (hj₂ j (le_trans (le_max_right _ _) hj))).trans
            (le_of_eq ?_)))
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    have c := prob_compl_eq_one_sub (μ := P) (measurableSet_in hω j q)
    have e : {a | In (ω a) j q}ᶜ = {a | ¬ In (ω a) j q} := rfl
    rw [e] at c
    rw [c] at bad
    have := tsub_le_iff_left.1 bad
    rw [← ENNReal.inv_two_add_inv_two] at this
    exact (ENNReal.add_le_add_iff_right (by simp)).1 this
  have fubini : ∀ᵐ b ∂P, ∀ᵐ a ∂P, good (a, b) :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae ae_good)
  have key : ∀ᵐ p ∂P.prod P, p ∈ {p | Touch (M p) S j q (sa j) g} ∩ Y →
      p ∈ Y ∩ Prod.snd ⁻¹' H := by
    filter_upwards [ae_good, Measure.quasiMeasurePreserving_snd.ae fubini] with p gp fb
    rintro ⟨⟨reg, contact⟩, py⟩
    refine ⟨py, ?_⟩
    change (2 : ℝ≥0∞)⁻¹ ≤ P ((fun a => (a, p.2)) ⁻¹' G)
    refine many.trans (measure_mono_ae ?_)
    filter_upwards [fb] with a ga ina
    have ina' : In (ω a) j q := ina
    have reg' : Reg (ω₂ (a, p.2)) j q := by
      refine ⟨In_mix ina', Out_mix ?_⟩
      intro i hi
      have out := Out_mix (V := ω p.2) (W := ω₂ p) reg.2 i hi
      have e : mix U (ω p.2) (ω₂ p) = ω p.2 := by
        ext v
        by_cases vU : v ∈ U
        · simp [mix, vU]
        · rw [mem_mix_of_notMem vU]
          exact mem_mix_of_notMem vU
      rwa [e] at out
    have valid : Valid (M p) := ⟨hv.one_le_μ, hv.one_le_K, hv.n_nonneg⟩
    have pair : Pair (M p) (ω₂ (a, p.2)) S j q := by
      refine ⟨⟨⟨valid, hE, gp.1, h₂.locallyFinite p, reg, hq, price⟩,
        ⟨⟨hv.one_le_μ, hv.one_le_K, hv.n_nonneg⟩, hE, ga.1, h₂.locallyFinite (a, p.2), reg',
          hq, price⟩, fun v hv' => ?_⟩, gp.2, ga.2, ⟨face _ s1, Or.inl s1⟩,
        ⟨face _ s2, Or.inl s2⟩, hμ⟩
      have vU : v ∉ U := fun c => not_lt.2 hv' (mem_ball.1 c)
      exact (mem_mix_of_notMem vU).trans (mem_mix_of_notMem vU).symm
    exact (Geq (a, p.2) ga).2 ⟨reg', pair.erase hg contact⟩
  have step1 : (P.prod P) (Y ∩ Prod.snd ⁻¹' H) ≤ y * P H := by
    rw [Measure.prod_apply_symm (hY.inter (measurable_snd Hm)), ← lintegral_indicator_const Hm]
    refine lintegral_mono fun b => ?_
    by_cases bH : b ∈ H
    · rw [indicator_of_mem bH]
      have sub : (fun a => (a, b)) ⁻¹' (Y ∩ Prod.snd ⁻¹' H) ⊆ {a | (a, b) ∈ Y} :=
        fun a ha => ha.1
      exact (measure_mono sub).trans (small b)
    · rw [indicator_of_notMem bH]
      have sub : (fun a => (a, b)) ⁻¹' (Y ∩ Prod.snd ⁻¹' H) ⊆ ∅ :=
        fun a ha => bH ha.2
      exact le_of_eq (measure_mono_null sub measure_empty)
  have step2 : (2 : ℝ≥0∞)⁻¹ * P H ≤ (P.prod P) G := by
    rw [Measure.prod_apply_symm Gm, ← lintegral_indicator_const Hm]
    refine lintegral_mono fun b => ?_
    by_cases bH : b ∈ H
    · rw [indicator_of_mem bH]
      exact bH
    · rw [indicator_of_notMem bH]
      exact zero_le
  have Gmeas : (P.prod P) G = (P.prod P) {p | Trace (M p) S j q} := by
    refine measure_congr ?_
    filter_upwards [ae_good] with p gp
    exact Geq p gp
  have PH : P H ≤ 2 * (P.prod P) G := by
    have := mul_le_mul_right step2 2
    rwa [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul] at this
  refine (measure_mono_ae key).trans (step1.trans ?_)
  rw [← Gmeas, mul_comm 2 y, mul_assoc]
  exact mul_le_mul_right PH y

end Cut
end ProximityRoutesKPZ
