/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Laws
public import ProximityRoutesKPZ.Erase

/-!
# A cell is rarely charged (Proposition 8.1 of chapter 1)

A large scale of a charged cell is rare, decided inside a disc, so that Corollary 7.2 bounds the
probability of the charge by the probability of the trace.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter
open ProximityRoutesKPZ.Good ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Law ProximityRoutesKPZ.Relabel
open ProximityRoutesKPZ.Cut
open scoped ENNReal

namespace ProximityRoutesKPZ
namespace Explore

open PoissonContent

/-- The cell fails to be regular at the scale `j` in a way which is decided nearby. -/
def Bad (V : Set ℂ) (j : ℕ) (q : ℤ × ℤ) : Prop := ¬ In V j q ∨ ¬ Ring V j (xc q)

lemma ring_agree {V V' : Set ℂ} {j : ℕ} {p : ℂ}
    (ag : V ∩ ball p (4 * sa j) = V' ∩ ball p (4 * sa j)) (h : Ring V j p) : Ring V' j p := by
  obtain ⟨good, few⟩ := h
  have sub : ann j p ⊆ ball p (4 * sa j) := sdiff_subset
  have agA : V ∩ ann j p = V' ∩ ann j p := by
    rw [← inter_eq_self_of_subset_right sub, ← inter_assoc, ← inter_assoc, ag]
  refine ⟨fun k w hw hwk => ?_, ?_⟩
  · have s := square_subset_ann (j := j) hw hwk
    have g := good k w hw hwk
    rw [isGood_iff_inter (four_le_sc j)] at g ⊢
    have e : ∀ A : Set ℂ, A ⊆ ann j p → V ∩ A = V' ∩ A := by
      intro A hA
      rw [← inter_eq_self_of_subset_right hA, ← inter_assoc, ← inter_assoc, agA]
    rwa [e _ s] at g
  · have e : V ∩ (ball p (4 * sa j) \ ball p (sa j))
        = V' ∩ (ball p (4 * sa j) \ ball p (sa j)) := by
      rw [← inter_sdiff_assoc, ← inter_sdiff_assoc, ag]
    rwa [e] at few

lemma in_agree {V V' : Set ℂ} {j : ℕ} {q : ℤ × ℤ}
    (ag : V ∩ ball (xc q) (sa j) = V' ∩ ball (xc q) (sa j)) (h : In V j q) : In V' j q := by
  obtain ⟨⟨s, s10, hs, occ⟩, few⟩ := h
  refine ⟨⟨s, s10, hs, ?_⟩, ag ▸ few⟩
  have s0 : (0 : ℝ) < s := by
    have : 0 < s := by omega
    exact_mod_cast this
  refine (occ_iff_of_agree s0 ?_).1 occ
  have sub : ball (xc q) (22 * s) ⊆ ball (xc q) (sa j) := ball_subset_ball hs
  rw [← inter_eq_self_of_subset_right sub, ← inter_assoc, ← inter_assoc, ag]

lemma bad_agree {V V' : Set ℂ} {j : ℕ} {q : ℤ × ℤ}
    (ag : V ∩ ball (xc q) (4 * sa j) = V' ∩ ball (xc q) (4 * sa j)) :
    Bad V j q ↔ Bad V' j q := by
  have one := one_le_sa j
  have sub : ball (xc q) (sa j) ⊆ ball (xc q) (4 * sa j) := ball_subset_ball (by linarith)
  have ag' : V ∩ ball (xc q) (sa j) = V' ∩ ball (xc q) (sa j) := by
    rw [← inter_eq_self_of_subset_right sub, ← inter_assoc, ← inter_assoc, ag]
  refine or_congr (not_congr ⟨in_agree ag', in_agree ag'.symm⟩)
    (not_congr ⟨ring_agree ag, ring_agree ag.symm⟩)

lemma measurableSet_bad (j : ℕ) (q : ℤ × ℤ) :
    MeasurableSet {c : Contents | Bad (Law.glue c) j q} :=
  (measurableSet_in isPoisson0 j q).compl.union (measurableSet_ring isPoisson0 j _).compl

/-- **A large scale of a charged cell means that the cell was irregular just below it.** -/
lemma bad_of_big {j₀ L : ℕ} {V V' : Set ℂ} {q : ℤ × ℤ}
    (e : max (lev j₀ V q) (lev j₀ V' q) + 2 = L) (large : j₀ + 2 < L)
    (hfin : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite)
    (hfin' : ∀ R : ℝ, (V' ∩ closedBall 0 R).Finite) :
    Bad V (L - 3) q ∨ Bad V' (L - 3) q := by
  have one : ∀ W : Set ℂ, (∀ R : ℝ, (W ∩ closedBall 0 R).Finite) → lev j₀ W q = L - 2 →
      Bad W (L - 3) q := by
    intro W fin hl
    have ne : {j | j₀ ≤ j ∧ Reg W j q}.Nonempty := by
      by_contra c
      rw [not_nonempty_iff_eq_empty] at c
      have : lev j₀ W q = 0 := by rw [lev, c, Nat.sInf_empty]
      omega
    have at_l : j₀ ≤ lev j₀ W q ∧ Reg W (lev j₀ W q) q := Nat.sInf_mem ne
    have below : ¬ Reg W (L - 3) q := by
      intro c
      have m : L - 3 < sInf {j | j₀ ≤ j ∧ Reg W j q} := by
        change L - 3 < lev j₀ W q
        omega
      exact Nat.notMem_of_lt_sInf m ⟨by omega, c⟩
    rw [hl] at at_l
    by_contra c
    simp only [Bad, not_or, not_not] at c
    refine below ⟨c.1, fun i hi => ?_⟩
    rcases hi.lt_or_eq with h | h
    · exact at_l.2.2 i (by omega)
    · exact h ▸ c.2
  rcases max_choice (lev j₀ V q) (lev j₀ V' q) with c | c
  · exact Or.inl (one V hfin (by omega))
  · exact Or.inr (one V' hfin' (by omega))

/-- Integrating out what an event on two pairs does not use. -/
lemma map_resample (F : Contents × Contents → Contents) (Fm : Measurable F)
    (hF : (P0.prod P0).map F = P0) :
    ((P0.prod P0).prod (P0.prod P0)).map (fun p => (F (p.1.1, p.2.1), p.1.2)) = P0.prod P0 := by
  have m : Measurable fun p : (Contents × Contents) × (Contents × Contents) =>
      (F (p.1.1, p.2.1), p.1.2) :=
    (Fm.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_fst)
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  rw [Measure.map_apply m (hA.prod hB), Measure.prod_apply (m (hA.prod hB))]
  set g : Contents → ℝ≥0∞ := fun a1 => P0 ((fun b1 => F (a1, b1)) ⁻¹' A) with hg
  have gm : Measurable g := measurable_measure_prodMk_left (Fm hA)
  have slice : ∀ a : Contents × Contents,
      (P0.prod P0) (Prod.mk a ⁻¹' ((fun p : (Contents × Contents) × (Contents × Contents) =>
        (F (p.1.1, p.2.1), p.1.2)) ⁻¹' (A ×ˢ B))) = g a.1 * B.indicator 1 a.2 := by
    intro a
    by_cases c : a.2 ∈ B
    · have e : Prod.mk a ⁻¹' ((fun p : (Contents × Contents) × (Contents × Contents) =>
          (F (p.1.1, p.2.1), p.1.2)) ⁻¹' (A ×ˢ B))
            = ((fun b1 => F (a.1, b1)) ⁻¹' A) ×ˢ (univ : Set Contents) := by
        ext b
        simp [c]
      rw [e, Measure.prod_prod, measure_univ, mul_one, indicator_of_mem c, Pi.one_apply, mul_one]
    · have e : Prod.mk a ⁻¹' ((fun p : (Contents × Contents) × (Contents × Contents) =>
          (F (p.1.1, p.2.1), p.1.2)) ⁻¹' (A ×ˢ B)) = ∅ := by
        ext b
        simp [c]
      rw [e, measure_empty, indicator_of_notMem c, mul_zero]
  simp only [slice]
  rw [lintegral_prod_mul gm.aemeasurable (measurable_one.indicator hB).aemeasurable,
    lintegral_indicator_one hB]
  congr 1
  conv_rhs => rw [← hF]
  rw [Measure.map_apply Fm hA, Measure.prod_apply (Fm hA)]
  rfl

/-- The weight of the scale `L`. -/
noncomputable def weight (CR : ℝ) (j₀ L : ℕ) : ℝ≥0∞ :=
  if L = j₀ + 2 then 1 else ENNReal.ofReal (2 * CR * Real.exp (-(sc (L - 3) ^ 2 / 4)))

/-- **A cell is charged at the scale `L` with probability at most twice the weight of `L` times the
probability of the trace.** -/
theorem exists_charge_bound : ∃ CR : ℝ, 0 < CR ∧ ∃ j₁ : ℕ,
    ∀ (E : Set ℂ → ℂ → ℂ → Prop), IsNetworkRule E → ∀ (N : ℕ) (μ K : ℝ),
      Valid (mapOf E N μ K ∅) → ∀ S : Sources, S.o₁.re = 0 → S.o₂.re = 0 →
      ∀ j₀ ≥ j₁, 1000 * K ≤ sa j₀ → μ ≤ sa j₀ → ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 < N →
      ∀ L ≥ j₀ + 2,
        (P0.prod P0) {p | Reg (Law.glue p.1) L q ∧
            Contact (mapOf E N μ K (Law.glue p.1)) S (xc q) (sa L) (sa L ^ 6) ∧
            big j₀ E N μ K S p.1 p.2 q = L}
          ≤ 2 * weight CR j₀ L * P0 {c | Trace (mapOf E N μ K (Law.glue c)) S L q} := by
  obtain ⟨CR, hCR, j₂, hreg⟩ := exists_reg_bound.{0}
  obtain ⟨j₃, herase⟩ := exists_erase_bound.{0}
  refine ⟨CR, hCR, max j₂ j₃, ?_⟩
  intro E hE N μ K hv S s1 s2 j₀ hj₀ price hμ q q0 qN L hL
  have j2 : j₂ ≤ j₀ := le_trans (le_max_left _ _) hj₀
  have j3 : j₃ ≤ L := le_trans (le_max_right _ _) (hj₀.trans (by omega))
  have saL : sa j₀ ≤ sa L := sa_mono (by omega)
  have qs : xc q ∈ strip ⟨E, ∅, (N : ℝ), μ, K⟩ := by
    have h1 : (0 : ℝ) ≤ q.1 := by exact_mod_cast q0
    have h2 : (q.1 : ℝ) + 1 ≤ N := by exact_mod_cast qN
    refine ⟨?_, ?_⟩
    · change (0 : ℝ) ≤ (q.1 : ℝ) + 1 / 2
      linarith
    · change (q.1 : ℝ) + 1 / 2 ≤ (N : ℝ)
      linarith
  set U := ball (xc q) (sa L) with hU
  have Um : MeasurableSet U := measurableSet_ball
  have hmix : IsPoissonProcess (P0.prod P0) fun p => mix U (Law.glue p.1) (Law.glue p.2) :=
    isPoisson_mix isPoisson0 Um
  set F : Contents × Contents → Contents := fun p => cont (conf hmix p) with hF
  have Fm : Measurable F := measurable_cont.comp (measurable_conf hmix)
  have Fl : (P0.prod P0).map F = P0 := map_cont hmix
  have Fg : ∀ p, Law.glue (F p) = mix U (Law.glue p.1) (Law.glue p.2) :=
    fun p => glue_cont (conf hmix p)
  have locfin : ∀ (y : Contents) (R : ℝ), (Law.glue y ∩ closedBall 0 R).Finite :=
    PoissonContent.randomPoints.locFin
  have mv := measurable_moved E N μ K S hE hv s1 s2
  set Yb : Set (Contents × Contents) := {p | L = j₀ + 2 ∨ Bad (Law.glue p.1) (L - 3) q ∨
    Bad (Law.glue (moved E N μ K S p.1 p.2)) (L - 3) q} with hYb
  have Ym : MeasurableSet Yb :=
    (MeasurableSet.const _).union (((measurableSet_bad (L - 3) q).preimage measurable_fst).union
      ((measurableSet_bad (L - 3) q).preimage mv))
  -- measurable versions of the events
  have valid : Valid ⟨E, ∅, (N : ℝ), μ, K⟩ := ⟨hv.one_le_μ, hv.one_le_K, hv.n_nonneg⟩
  obtain ⟨D, D0, Dm, -, hD⟩ := exists_measurable_contact PoissonContent.randomPoints hE valid
    (α := Contents) measurable_id (o₁ := S.o₁) (o₂ := S.o₂) s1 s2 (c₁ := fun _ => S.c₁)
    (c₂ := fun _ => S.c₂) measurable_const measurable_const (xc q) (sa L) (sa L ^ 6)
  obtain ⟨D₁, D₂, D₁m, D₂m, hD'⟩ := exists_measurable_contact PoissonContent.randomPoints hE valid
    (α := Contents) measurable_id (o₁ := S.o₁) (o₂ := S.o₂) s1 s2 (c₁ := fun _ => S.c₁)
    (c₂ := fun _ => S.c₂) measurable_const measurable_const (xc q) (sa L ^ 7) ((sa L ^ 7) ^ 6)
  set Rg : Set Contents := {c | Reg (Law.glue c) L q} with hRg
  have Rm : MeasurableSet Rg :=
    (measurableSet_in isPoisson0 L q).inter (measurableSet_out isPoisson0 L q)
  set G : Set (Contents × Contents) := ((Rg ∩ D) ×ˢ univ) ∩ Yb with hG
  have Gm : MeasurableSet G := ((Rm.inter Dm).prod MeasurableSet.univ).inter Ym
  have conn : ∀ᵐ c ∂P0, Connected ⟨E, Law.glue c, (N : ℝ), μ, K⟩ :=
    ae_connected isPoisson0 hE valid
  -- the event is inside the measurable one
  have step1 : (P0.prod P0) {p | Reg (Law.glue p.1) L q ∧
        Contact (mapOf E N μ K (Law.glue p.1)) S (xc q) (sa L) (sa L ^ 6) ∧
        big j₀ E N μ K S p.1 p.2 q = L} ≤ (P0.prod P0) G := by
    refine measure_mono_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae conn] with p cp
    rintro ⟨reg, contact, e⟩
    refine ⟨⟨⟨reg, (hD p.1 cp).1.2 contact⟩, mem_univ _⟩, ?_⟩
    by_cases c : L = j₀ + 2
    · exact Or.inl c
    · exact Or.inr (bad_of_big e (by omega) (locfin _) (locfin _))
  -- resampling inside the disc
  set Ψ : (Contents × Contents) × (Contents × Contents) → Contents × Contents :=
    fun p => (F (p.1.1, p.2.1), p.1.2) with hΨ
  have Ψm : Measurable Ψ :=
    (Fm.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_fst)
  have Ψl : ((P0.prod P0).prod (P0.prod P0)).map Ψ = P0.prod P0 := map_resample F Fm Fl
  set Y := Ψ ⁻¹' Yb with hY
  -- the bound on `Y`
  have small : ∀ b : Contents × Contents,
      (P0.prod P0) {a | (a, b) ∈ Y} ≤ weight CR j₀ L := by
    intro b
    unfold weight
    split
    · exact prob_le_one
    rename_i large
    have j2' : j₂ ≤ L - 3 := by omega
    have regb : P0 {c | Bad (Law.glue c) (L - 3) q}
        ≤ ENNReal.ofReal (CR * Real.exp (-(sc (L - 3) ^ 2 / 4))) := by
      refine le_trans (measure_mono ?_) (hreg (L - 3) j2' Contents P0 Law.glue isPoisson0 q)
      intro c hc reg
      rcases hc with h | h
      exacts [h reg.1, h (reg.2 _ le_rfl)]
    have eight : sa L = 8 * sa (L - 3) := by
      have e : L = L - 3 + 3 := by omega
      conv_lhs => rw [e]
      rw [sa_eq, sa_eq, pow_add]
      ring
    have big1 : 400 ≤ sa (L - 3) := by
      rw [sa_eq]
      have : (1 : ℝ) ≤ 2 ^ (L - 3) := one_le_pow₀ one_le_two
      have s0 := sa_eq 0
      nlinarith [sa_eq (L - 3), sa_big (L - 3)]
    set sm := sa (L - 3) with hsm
    set W := Law.glue b.1 with hW
    set φ : ℤ × ℤ → Law.Config → Law.Config := mixc U W (locfin b.1) with hφ
    have φm : ∀ v, Measurable (φ v) := fun v => measurable_mixc Um (locfin b.1) v
    set ρ : ℤ × ℤ → Measure Law.Config := fun v => nu.map (φ v) with hρ
    have ρp : ∀ v, IsProbabilityMeasure (ρ v) := fun v =>
      ⟨by rw [hρ, Measure.map_apply (φm v) MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have Fφ : ∀ a1 : Contents, F (a1, b.1) = fun v => φ v (a1 v) := by
      intro a1
      funext v
      exact Subtype.ext (content_mix U a1 W (locfin b.1) v)
    set s : Finset (ℤ × ℤ) := nbr q (4 * sm) with hs
    have places : ∀ t ∈ s, ρ t = nu ∧ ρ (t - (0, 1)) = nu := by
      intro t ht
      have dt := mem_nbr.1 ht
      have inside : ∀ v : ℤ × ℤ, dist (xc v) (xc t) ≤ 1 → ρ v = nu := by
        intro v dv
        refine map_mixc_inside Um (locfin b.1) fun w hw => ?_
        have tv : tileOf (w + corner v) = v := by
          have t0 : tileOf w = 0 := hw
          have := tileOf_sub_corner (w + corner v) v
          rw [add_sub_cancel_right, t0] at this
          exact sub_eq_zero.1 this.symm
        have d1 := dist_le_of_csq (tile_subset_csq v (show w + corner v ∈ Law.tile v from tv))
        have d2 := dist_triangle4 (w + corner v) (xc v) (xc t) (xc q)
        exact mem_ball.2 (by linarith)
      refine ⟨inside t (by rw [dist_self]; exact zero_le_one), inside _ ?_⟩
      have e : xc t - xc (t - (0, 1)) = Complex.I := by
        apply Complex.ext <;> simp [xc] <;> ring
      rw [dist_comm, dist_eq_norm, e, Complex.norm_I]
    have dep : ∀ y y' : Contents, (∀ i ∈ s, y i = y' i) →
        (y ∈ {c : Contents | Bad (Law.glue c) (L - 3) q}
          ↔ y' ∈ {c : Contents | Bad (Law.glue c) (L - 3) q}) := by
      intro y y' h
      refine bad_agree (Set.ext fun v => and_congr_left fun hv' => ?_)
      have m : tileOf v ∈ s := tileOf_mem_nbr (mem_ball.1 hv')
      change v - corner (tileOf v) ∈ (y (tileOf v)).1 ↔ v - corner (tileOf v) ∈ (y' (tileOf v)).1
      rw [h _ m]
    have old : ∀ a1 : Contents, Bad (Law.glue (F (a1, b.1))) (L - 3) q
        ↔ Bad (Law.glue a1) (L - 3) q := by
      intro a1
      rw [Fg]
      refine bad_agree (mix_inter_of_subset (ball_subset_ball ?_))
      linarith
    have sub : {a : Contents × Contents | (a, b) ∈ Y}
        ⊆ Prod.fst ⁻¹' {c | Bad (Law.glue c) (L - 3) q}
          ∪ Prod.map (fun a1 v => φ v (a1 v)) id ⁻¹'
              {p | moved E N μ K S p.1 p.2 ∈ {c : Contents | Bad (Law.glue c) (L - 3) q}} := by
      rintro a (h | h | h)
      · exact absurd h large
      · exact Or.inl ((old a.1).1 h)
      · change Bad (Law.glue (moved E N μ K S (F (a.1, b.1)) a.2)) (L - 3) q at h
        rw [Fφ] at h
        exact Or.inr h
    have φall : Measurable fun (a1 : Contents) v => φ v (a1 v) :=
      Measurable.of_eval fun v => (φm v).comp (measurable_pi_apply v)
    have law : (P0.prod P0).map (Prod.map (fun a1 v => φ v (a1 v)) id)
        = (Measure.infinitePi ρ).prod P0 := by
      rw [← Measure.map_prod_map _ _ φall measurable_id, Measure.map_id]
      congr 1
      exact Measure.infinitePi_map_pi (fun _ : ℤ × ℤ => nu) φm
    refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
    have e : (2 : ℝ) * CR * Real.exp (-(sc (L - 3) ^ 2 / 4))
        = CR * Real.exp (-(sc (L - 3) ^ 2 / 4)) + CR * Real.exp (-(sc (L - 3) ^ 2 / 4)) := by ring
    have pos : 0 ≤ CR * Real.exp (-(sc (L - 3) ^ 2 / 4)) := by positivity
    rw [e, ENNReal.ofReal_add pos pos]
    refine add_le_add ?_ ?_
    · have e1 : Prod.fst ⁻¹' {c : Contents | Bad (Law.glue c) (L - 3) q}
          = {c : Contents | Bad (Law.glue c) (L - 3) q} ×ˢ (univ : Set Contents) := by
        ext a
        simp
      rw [e1, Measure.prod_prod, measure_univ, mul_one]
      exact regb
    · have m2 : MeasurableSet {p : Contents × Contents |
          moved E N μ K S p.1 p.2 ∈ {c : Contents | Bad (Law.glue c) (L - 3) q}} :=
        mv (measurableSet_bad (L - 3) q)
      rw [← Measure.map_apply (φall.prodMap measurable_id) m2, law,
        law_moved E N μ K S hE hv s1 s2 ρ s places _ (measurableSet_bad _ _) dep]
      exact regb
  -- Corollary 7.2
  have erase := herase L j3 (Contents × Contents) (P0.prod P0) (fun a => Law.glue a.1)
    (by
      have m : (P0.prod P0).map Prod.fst = P0 := by
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      refine ⟨fun a R => isPoisson0.locallyFinite a.1 R,
        fun A hA hAb => (isPoisson0.measurable_count A hA hAb).comp measurable_fst,
        fun n A hA hAb hd k => ?_⟩
      rw [← isPoisson0.law n A hA hAb hd k]
      have sm : MeasurableSet {c : Contents | ∀ j, (Law.glue c ∩ A j).ncard = k j} := by
        rw [ofPred_forall]
        exact MeasurableSet.iInter fun j =>
          isPoisson0.measurable_count _ (hA j) (hAb j) (measurableSet_singleton (k j))
      conv_rhs => rw [← m]
      rw [Measure.map_apply measurable_fst sm]
      rfl)
    E hE N μ K valid (hμ.trans saL) (price.trans saL) q qs S s1 s2 (sa L ^ 6) le_rfl Y
    (Ψm Ym) (weight CR j₀ L) small
  -- `F` of the first coordinates
  set Φ : (Contents × Contents) × (Contents × Contents) → Contents :=
    fun p => F (p.1.1, p.2.1) with hΦ
  have Φm : Measurable Φ := measurable_fst.comp Ψm
  have Φl : ((P0.prod P0).prod (P0.prod P0)).map Φ = P0 := by
    have e : Φ = Prod.fst ∘ Ψ := rfl
    rw [e, ← Measure.map_map measurable_fst Ψm, Ψl, Measure.map_fst_prod, measure_univ,
      one_smul]
  have connΦ : ∀ᵐ p ∂(P0.prod P0).prod (P0.prod P0),
      Connected ⟨E, Law.glue (Φ p), (N : ℝ), μ, K⟩ :=
    ae_of_ae_map Φm.aemeasurable (Φl.symm ▸ conn)
  have Geq : ∀ p, mix U (Law.glue p.1.1) (Law.glue p.2.1) = Law.glue (Φ p) :=
    fun p => (Fg (p.1.1, p.2.1)).symm
  have step2 : (P0.prod P0) G = ((P0.prod P0).prod (P0.prod P0)) (Ψ ⁻¹' G) := by
    conv_lhs => rw [← Ψl]
    rw [Measure.map_apply Ψm Gm]
  have step3 : ((P0.prod P0).prod (P0.prod P0)) (Ψ ⁻¹' G)
      ≤ ((P0.prod P0).prod (P0.prod P0))
        ({p | Touch ⟨E, mix U (Law.glue p.1.1) (Law.glue p.2.1), (N : ℝ), μ, K⟩ S L q (sa L)
          (sa L ^ 6)} ∩ Y) := by
    refine measure_mono_ae ?_
    filter_upwards [connΦ] with p cp
    rintro ⟨⟨⟨reg, d⟩, -⟩, y⟩
    refine ⟨?_, y⟩
    change Touch ⟨E, mix U (Law.glue p.1.1) (Law.glue p.2.1), (N : ℝ), μ, K⟩ S L q (sa L)
      (sa L ^ 6)
    rw [Geq]
    exact ⟨reg, (hD (Φ p) cp).1.1 d⟩
  set T : Set Contents := Rg ∩ (D₁ ∪ D₂) with hT
  have Tm : MeasurableSet T := Rm.inter (D₁m.union D₂m)
  have step4 : ((P0.prod P0).prod (P0.prod P0))
      {p | Trace ⟨E, mix U (Law.glue p.1.1) (Law.glue p.2.1), (N : ℝ), μ, K⟩ S L q}
        ≤ P0 {c | Trace (mapOf E N μ K (Law.glue c)) S L q} := by
    have a : ((P0.prod P0).prod (P0.prod P0))
        {p | Trace ⟨E, mix U (Law.glue p.1.1) (Law.glue p.2.1), (N : ℝ), μ, K⟩ S L q}
          ≤ ((P0.prod P0).prod (P0.prod P0)) (Φ ⁻¹' T) := by
      refine measure_mono_ae ?_
      filter_upwards [connΦ] with p cp
      intro h
      change Trace ⟨E, mix U (Law.glue p.1.1) (Law.glue p.2.1), (N : ℝ), μ, K⟩ S L q at h
      rw [Geq] at h
      obtain ⟨reg, c⟩ := h
      exact ⟨reg, c.imp (hD' (Φ p) cp).1.2 (hD' (Φ p) cp).2.2⟩
    have b : ((P0.prod P0).prod (P0.prod P0)) (Φ ⁻¹' T) = P0 T := by
      conv_rhs => rw [← Φl]
      rw [Measure.map_apply Φm Tm]
    have c : P0 T ≤ P0 {c | Trace (mapOf E N μ K (Law.glue c)) S L q} := by
      refine measure_mono_ae ?_
      filter_upwards [conn] with c cc
      rintro ⟨reg, h⟩
      exact ⟨reg, h.imp (hD' c cc).1.1 (hD' c cc).2.1⟩
    exact a.trans (b.le.trans c)
  refine step1.trans (step2.le.trans (step3.trans (erase.trans ?_)))
  exact mul_le_mul_right step4 _

end Explore
end ProximityRoutesKPZ
