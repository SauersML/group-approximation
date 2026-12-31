/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Copy

/-!
# The laws of the contents (Proposition 8.1 of chapter 1)

The contents after the exploration have the law of independent contents, and resampling inside a
disc is a change of the contents of the cells.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter
open ProximityRoutesKPZ.Good ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Law ProximityRoutesKPZ.Relabel
open ProximityRoutesKPZ.Cut ProbabilityTheory
open scoped ENNReal

namespace ProximityRoutesKPZ
namespace Explore

open PoissonContent

/-- The contents of all cells. -/
abbrev Contents : Type := ℤ × ℤ → Law.Config

/-- Independent contents. -/
noncomputable def P0 : Measure Contents := Measure.infinitePi fun _ => nu

instance : IsProbabilityMeasure P0 := by
  unfold P0
  infer_instance

lemma isPoisson0 : IsPoissonProcess P0 Law.glue := PoissonContent.isPoisson

/-- The contents of the cells of a set of points. -/
def cont (V : Law.Config) : Contents := fun q => contentConfig V q

lemma measurable_cont : Measurable cont :=
  Measurable.of_eval fun q => measurable_contentConfig q

lemma glue_cont (V : Law.Config) : Law.glue (cont V) = V.1 :=
  glue_content fun _ => rfl

/-- **The contents of a Poisson process are independent contents.** -/
lemma map_cont {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ω : Ω → Set ℂ} (h : IsPoissonProcess P ω) : P.map (fun a => cont (conf h a)) = P0 := by
  have law := (iIndepFun_iff_map_fun_eq_infinitePi_map (P := P)
    (X := fun q a => contentConfig (conf h a) q)
    fun q => (measurable_contentConfig q).comp (measurable_conf h)).1 (iIndep_content h)
  have e : tileLaw P h = nu := by
    have m := measurable_contentConfig 0
    have h' := PoissonConstruction.isPoisson
    change P.map ((fun V => contentConfig V 0) ∘ conf h)
      = PoissonConstruction.configLaw.map ((fun V => contentConfig V 0) ∘ conf h')
    rw [← Measure.map_map m (measurable_conf h), ← Measure.map_map m (measurable_conf h'),
      map_conf_eq h h']
  refine law.trans (congrArg Measure.infinitePi (funext fun q => ?_))
  exact (map_content h q).trans e

/-! ### The law after the exploration -/

variable (E : Set ℂ → ℂ → ℂ → Prop) (N : ℕ) (μ K : ℝ) (S : Sources)

lemma measurable_moved (hE : IsNetworkRule E) (hv : Valid (mapOf E N μ K ∅)) (s1 : S.o₁.re = 0)
    (s2 : S.o₂.re = 0) : Measurable fun p : Contents × Contents => moved E N μ K S p.1 p.2 := by
  classical
  refine Measurable.of_eval fun t => ?_
  intro B hB
  have run : ∀ M : ℕ, Measurable fun p : Contents × Contents =>
      (Relabel.run M (strat E N μ K S) p.1 p.2 ∅).1 t := by
    intro M
    refine (measurable_pi_apply t).comp ?_
    exact measurable_run M (fun _ : Contents × Contents => strat E N μ K S)
      (fun n s => (measurableSet_strat hE hv s1 s2 n s).preimage measurable_snd) ∅
      measurable_fst measurable_snd
  have e : (fun p : Contents × Contents => moved E N μ K S p.1 p.2 t) ⁻¹' B
      = ⋃ M : ℕ, ⋂ k : ℕ, ⋂ _ : M ≤ k,
          (fun p : Contents × Contents =>
            (Relabel.run k (strat E N μ K S) p.1 p.2 ∅).1 t) ⁻¹' B := by
    ext p
    have ev : ∀ᶠ k in atTop, (Relabel.run k (strat E N μ K S) p.1 p.2 ∅).1 t
        = moved E N μ K S p.1 p.2 t := eventually_run _ _ _ t
    simp only [mem_iUnion, mem_iInter, mem_preimage]
    obtain ⟨a, ha⟩ := eventually_atTop.1 ev
    constructor
    · exact fun h => ⟨a, fun k hk => (ha k hk).symm ▸ h⟩
    · rintro ⟨M, hM⟩
      have := hM (max M a) (le_max_left _ _)
      rwa [ha _ (le_max_right _ _)] at this
  rw [e]
  exact MeasurableSet.iUnion fun M => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    run k hB

/-- An event which depends on finitely many of the places which are fed by cells of law `nu`
has the same probability after the exploration. -/
lemma law_moved (hE : IsNetworkRule E) (hv : Valid (mapOf E N μ K ∅)) (s1 : S.o₁.re = 0)
    (s2 : S.o₂.re = 0) (ρ : ℤ × ℤ → Measure Law.Config) [∀ i, IsProbabilityMeasure (ρ i)]
    (s : Finset (ℤ × ℤ)) (hs : ∀ t ∈ s, ρ t = nu ∧ ρ (t - (0, 1)) = nu)
    (B : Set Contents) (hB : MeasurableSet B)
    (dep : ∀ y y' : Contents, (∀ i ∈ s, y i = y' i) → (y ∈ B ↔ y' ∈ B)) :
    ((Measure.infinitePi ρ).prod P0) {p | moved E N μ K S p.1 p.2 ∈ B} = P0 B := by
  classical
  set J : Set (ℤ × ℤ) := {t | ρ t = nu ∧ ρ (t - (0, 1)) = nu} with hJ
  have feeds : Feeds nu ρ J (strat E N μ K S) := by
    intro n h t ht tJ
    change some (place (pick E N μ K S (slog E N μ K S n h) h)) = some t at ht
    change ρ (pick E N μ K S (slog E N μ K S n h) h).1 = nu
    have e := Option.some.inj ht
    rcases hp : pick E N μ K S (slog E N μ K S n h) h with ⟨u, b⟩
    rw [hp] at e
    cases b
    · change u = t at e
      subst e
      exact tJ.1
    · change u + (0, 1) = t at e
      have : u = t - (0, 1) := by rw [← e, add_sub_cancel_right]
      change ρ u = nu
      rw [this]
      exact tJ.2
  set R : Contents → (s → Law.Config) := s.restrict with hR
  have Rm : Measurable R := Finset.measurable_restrict s
  have mm := measurable_moved E N μ K S hE hv s1 s2
  have joint : ((Measure.infinitePi ρ).prod P0).map (fun p => R (moved E N μ K S p.1 p.2))
      = Measure.pi fun _ : s => nu := by
    refine (Measure.pi_eq fun A hA => ?_).symm
    set A' : ℤ × ℤ → Set Law.Config := fun i => if h : i ∈ s then A ⟨i, h⟩ else univ with hA'
    have A'm : ∀ i, MeasurableSet (A' i) := by
      intro i
      simp only [hA']
      split
      exacts [hA _, MeasurableSet.univ]
    have m : Measurable fun p : Contents × Contents => R (moved E N μ K S p.1 p.2) := Rm.comp mm
    rw [Measure.map_apply m (MeasurableSet.univ_pi hA)]
    have e : (fun p : Contents × Contents => R (moved E N μ K S p.1 p.2)) ⁻¹' Set.univ.pi A
        = (fun p : Contents × Contents => moved E N μ K S p.1 p.2) ⁻¹' Set.pi (s : Set _) A' := by
      ext p
      simp only [mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe]
      constructor
      · intro h i hi
        simp only [hA', dif_pos hi]
        exact h ⟨i, hi⟩
      · intro h i
        have := h i.1 i.2
        simp only [hA', dif_pos i.2] at this
        exact this
    have Pm : MeasurableSet (Set.pi (s : Set (ℤ × ℤ)) A') :=
      MeasurableSet.pi s.countable_toSet fun i _ => A'm i
    have final := lintegral_final nu ρ J (strat E N μ K S)
      (measurableSet_strat hE hv s1 s2) (fresh_strat E N μ K S) feeds s
      (fun t ht => hs t (Finset.mem_coe.1 ht)) A' A'm
    rw [e, ← lintegral_indicator_one (mm Pm),
      lintegral_prod _ (measurable_one.indicator (mm Pm)).aemeasurable]
    refine final.trans ?_
    rw [← Finset.prod_coe_sort s]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hA', dif_pos i.2]
  -- the event is decided by the restriction
  set ext : (s → Law.Config) → Contents := fun f i => if h : i ∈ s then f ⟨i, h⟩ else none'
    with hext
  have extm : Measurable ext := by
    refine Measurable.of_eval fun i => ?_
    simp only [hext]
    split
    exacts [measurable_pi_apply _, measurable_const]
  have back : ∀ y : Contents, y ∈ B ↔ R y ∈ ext ⁻¹' B := by
    intro y
    refine dep y _ fun i hi => ?_
    simp only [hext, dif_pos hi]
    rfl
  have e1 : {p : Contents × Contents | moved E N μ K S p.1 p.2 ∈ B}
      = (fun p => R (moved E N μ K S p.1 p.2)) ⁻¹' (ext ⁻¹' B) := by
    ext p
    exact back _
  have e2 : B = R ⁻¹' (ext ⁻¹' B) := by
    ext y
    exact back y
  have rm : Measurable fun p : Contents × Contents => R (moved E N μ K S p.1 p.2) := Rm.comp mm
  rw [e1, ← Measure.map_apply rm (extm hB), joint]
  conv_rhs => rw [e2, ← Measure.map_apply Rm (extm hB)]
  rw [hR, P0, Measure.infinitePi_map_restrict]

/-! ### Resampling inside a disc -/

/-- The content of a cell, with the points in `U` from `g` and the points outside `U` from `W`. -/
def mixc (U W : Set ℂ) (hW : ∀ R : ℝ, (W ∩ closedBall 0 R).Finite) (v : ℤ × ℤ)
    (g : Law.Config) : Law.Config :=
  ⟨{w | w ∈ Law.tile 0 ∧ (w + corner v ∈ U ∧ w ∈ g.1 ∨ w + corner v ∉ U ∧ w + corner v ∈ W)},
    fun R => by
      refine ((g.2 R).union (finite_content hW v R)).subset ?_
      rintro w ⟨⟨t, (⟨-, h⟩ | ⟨-, h⟩)⟩, b⟩
      · exact Or.inl ⟨h, b⟩
      · exact Or.inr ⟨⟨h, t⟩, b⟩⟩

lemma measurable_mixc {U W : Set ℂ} (hU : MeasurableSet U)
    (hW : ∀ R : ℝ, (W ∩ closedBall 0 R).Finite) (v : ℤ × ℤ) : Measurable (mixc U W hW v) := by
  refine measurable_comap_iff.2 (Measurable.of_eval fun A => ?_)
  set T : Set ℂ := Law.tile 0 ∩ {w | w + corner v ∈ U} with hT
  have Tm : MeasurableSet T :=
    (measurableSet_tile 0).inter (hU.preimage (measurable_id.add_const _))
  set F : Set ℂ := {w | w ∈ Law.tile 0 ∧ w + corner v ∉ U ∧ w + corner v ∈ W} ∩ A.1 with hF
  have Ff : F.Finite := by
    obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall 0).1 A.2.2.1
    refine (finite_content hW v R).subset ?_
    rintro w ⟨⟨t, -, h⟩, a⟩
    exact ⟨⟨h, t⟩, hR a⟩
  have e : (fun g => counts (mixc U W hW v g) A)
      = fun g : Law.Config => (g.1 ∩ (T ∩ A.1)).ncard + F.ncard := by
    funext g
    have split : (mixc U W hW v g).1 ∩ A.1 = g.1 ∩ (T ∩ A.1) ∪ F := by
      ext w
      simp only [mixc, hF, hT, mem_inter_iff, mem_union, mem_ofPred_eq]
      tauto
    change ((mixc U W hW v g).1 ∩ A.1).ncard = _
    rw [split]
    refine ncard_union_eq (disjoint_left.2 fun w h1 h2 => ?_) ?_ Ff
    · exact h2.1.2.1 h1.2.1.2
    · obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall 0).1 A.2.2.1
      exact (g.2 R).subset (inter_subset_inter_right _ (inter_subset_right.trans hR))
  change Measurable fun g => counts (mixc U W hW v g) A
  rw [e]
  exact (Law.randomPoints.count _ (Tm.inter A.2.1)
    (A.2.2.1.subset inter_subset_right)).add_const _


lemma content_mix (U : Set ℂ) (y : Contents) (W : Set ℂ)
    (hW : ∀ R : ℝ, (W ∩ closedBall 0 R).Finite) (v : ℤ × ℤ) :
    content (mix U (Law.glue y) W) v = (mixc U W hW v (y v)).1 := by
  ext w
  change ((w + corner v ∈ mix U (Law.glue y) W) ∧ w ∈ Law.tile 0) ↔ _
  change _ ↔ w ∈ Law.tile 0 ∧ (w + corner v ∈ U ∧ w ∈ (y v).1
    ∨ w + corner v ∉ U ∧ w + corner v ∈ W)
  rw [and_comm]
  refine and_congr_right fun t => ?_
  have tv : tileOf (w + corner v) = v := by
    have t0 : tileOf w = 0 := t
    have := tileOf_sub_corner (w + corner v) v
    rw [add_sub_cancel_right, t0] at this
    exact sub_eq_zero.1 this.symm
  have g : w + corner v ∈ Law.glue y ↔ w ∈ (y v).1 := by
    change w + corner v - corner (tileOf (w + corner v)) ∈ (y (tileOf (w + corner v))).1 ↔ _
    rw [tv, add_sub_cancel_right]
  simp only [mix, mem_union, mem_inter_iff, Set.mem_sdiff, g]
  tauto

/-- A cell inside the disc keeps its law. -/
lemma map_mixc_inside {U W : Set ℂ} (hU : MeasurableSet U)
    (hW : ∀ R : ℝ, (W ∩ closedBall 0 R).Finite) {v : ℤ × ℤ}
    (inside : ∀ w ∈ Law.tile 0, w + corner v ∈ U) : nu.map (mixc U W hW v) = nu := by
  have h' := PoissonConstruction.isPoisson
  have m : Measurable fun a => contentConfig (conf h' a) 0 :=
    (measurable_contentConfig 0).comp (measurable_conf h')
  change (PoissonConstruction.configLaw.map fun a => contentConfig (conf h' a) 0).map
    (mixc U W hW v) = PoissonConstruction.configLaw.map fun a => contentConfig (conf h' a) 0
  rw [Measure.map_map (measurable_mixc hU hW v) m]
  refine congrArg (fun f => Measure.map f PoissonConstruction.configLaw) (funext fun a => ?_)
  refine Subtype.ext (Set.ext fun w => ?_)
  change (w ∈ Law.tile 0 ∧ (w + corner v ∈ U ∧ w ∈ content (conf h' a).1 0
      ∨ w + corner v ∉ U ∧ w + corner v ∈ W)) ↔ w ∈ content (conf h' a).1 0
  constructor
  · rintro ⟨t, ⟨-, h⟩ | ⟨h, -⟩⟩
    exacts [h, absurd (inside w t) h]
  · exact fun h => ⟨h.2, Or.inl ⟨inside w h.2, h⟩⟩

end Explore
end ProximityRoutesKPZ
