/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FreeActionsGeometricDimension.Defs
public import FreeActionsGeometricDimension.Group
public import FreeActionsGeometricDimension.Levels
public import FreeActionsGeometricDimension.Restrict

/-!
# A treeable action of `Γ` of cost less than `3`

`Γ` maps onto `A` by `t ↦ 1`. So it acts on the sequences of `Levels.lean`. The product of this action with
the Bernoulli shift of `Γ` is free, and `A` has levels in it. The graph `gamTree` of `Group.lean` is a treeing
of this action, and its cost is at most

`1 + 1 + 101 N / M < 3`, if `101 N < M`:

`1` for the steps of level `0`, less than `1` for the steps to the chosen points of the orbits of the cyclic
group, and `1 / M` for each of the `101 N` generators of `J`.
-/

@[expose] public section

set_option autoImplicit false

namespace FreeActionsGeometricDimension

open MeasureTheory Monoid
open scoped ENNReal

/-! ### Two estimates for the cost -/

section Cost

variable {G Z : Type*} [MeasurableSpace Z] {μ : Measure Z}

theorem wordCost_fun_le [Countable G] {p : Z → Prop} (hp : Meas p) {h : Z → G} (hh : Meas h) :
    wordCost μ (fun z g => p z ∧ g = h z) ≤ μ {z | p z} := by
  have h1 : Pairwise (Function.onFun Disjoint fun g => {z | p z ∧ g = h z}) := by
    intro g g' hg
    refine Set.disjoint_left.2 ?_
    rintro z ⟨_, h2⟩ ⟨_, h3⟩
    exact hg (h2.trans h3.symm)
  have h2 : ∀ g, MeasurableSet {z | p z ∧ g = h z} := fun g =>
    (hp.and (hh.map fun a => g = a)).measurableSet
  rw [wordCost, ← measure_iUnion h1 h2]
  refine measure_mono (Set.iUnion_subset fun g => ?_)
  exact fun z hz => hz.1

theorem wordCost_exists_le {ι : Type*} [Fintype ι] (E : ι → Z → G → Prop) :
    wordCost μ (fun z g => ∃ i, E i z g) ≤ ∑ i, wordCost μ (E i) := by
  have h1 : ∀ g, μ {z | ∃ i, E i z g} ≤ ∑' i, μ {z | E i z g} := by
    intro g
    have e : {z | ∃ i, E i z g} = ⋃ i, {z | E i z g} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [e]
    exact measure_iUnion_le _
  rw [← tsum_fintype (L := SummationFilter.unconditional ι)]
  refine (tsum_le_tsum h1).trans (le_of_eq ?_)
  exact ENNReal.tsum_comm

end Cost

/-! ### The Bernoulli shift is free -/

/-- Two coordinates of a point of the Bernoulli space are almost surely different. -/
theorem ae_ne {ι : Type*} {i j : ι} (h : i ≠ j) :
    ∀ᵐ z ∂Measure.infinitePi fun _ : ι => (volume : Measure unitInterval), z i ≠ z j := by
  classical
  have hm : Measurable fun z : ι → unitInterval => (z i, z j) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have h1 : (volume : Measure unitInterval).prod volume =
      (Measure.infinitePi fun _ : ι => (volume : Measure unitInterval)).map
        fun z => (z i, z j) := by
    refine Measure.prod_eq fun s t hs ht => ?_
    have e : (fun z : ι → unitInterval => (z i, z j)) ⁻¹' (s ×ˢ t)
        = Set.pi (({i, j} : Finset ι) : Set ι) fun k => if k = i then s else t := by
      ext z
      constructor
      · rintro ⟨h2, h3⟩ k hk
        have h4 : z k ∈ if k = i then s else t := by
          rcases Finset.mem_insert.1 (Finset.mem_coe.1 hk) with h5 | h5
          · rw [ite_eq_left h5, h5]
            exact h2
          · have h6 := Finset.mem_singleton.1 h5
            rw [h6, ite_eq_right h.symm]
            exact h3
        exact h4
      · intro hz
        have h2 : z i ∈ if i = i then s else t :=
          hz i (Finset.mem_coe.2 (Finset.mem_insert_self i _))
        have h3 : z j ∈ if j = i then s else t :=
          hz j (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)))
        rw [ite_eq_left rfl] at h2
        rw [ite_eq_right h.symm] at h3
        exact ⟨h2, h3⟩
    have hst : ∀ k ∈ ({i, j} : Finset ι), MeasurableSet (if k = i then s else t) := by
      intro k _
      split_ifs
      · exact hs
      · exact ht
    rw [Measure.map_apply hm (hs.prod ht), e, Measure.infinitePi_pi _ hst, Finset.prod_pair h,
      ite_eq_left rfl, ite_eq_right h.symm]
  have hs : MeasurableSet {p : unitInterval × unitInterval | p.1 = p.2} := by
    have e : {p : unitInterval × unitInterval | p.1 = p.2}
        = {p : unitInterval × unitInterval | (p.1 : ℝ) = (p.2 : ℝ)} := by
      ext p
      exact Subtype.ext_iff
    rw [e]
    exact measurableSet_eq_fun (measurable_subtypeVal.comp measurable_fst)
      (measurable_subtypeVal.comp measurable_snd)
  have h2 : ((volume : Measure unitInterval).prod volume)
      {p : unitInterval × unitInterval | p.1 = p.2} = 0 := by
    have h3 : ∀ x : unitInterval, (volume : Measure unitInterval)
        (Prod.mk x ⁻¹' {p : unitInterval × unitInterval | p.1 = p.2}) = 0 := by
      intro x
      have e : Prod.mk x ⁻¹' {p : unitInterval × unitInterval | p.1 = p.2} = {x} := by
        ext y
        exact eq_comm
      rw [e]
      exact measure_singleton x
    rw [Measure.prod_apply hs, lintegral_congr h3, lintegral_zero]
  rw [h1, Measure.map_apply hm hs] at h2
  refine ae_iff.2 ?_
  have e : {z : ι → unitInterval | ¬ z i ≠ z j}
      = (fun z => (z i, z j)) ⁻¹' {p : unitInterval × unitInterval | p.1 = p.2} := by
    ext z
    exact not_not
  rw [e]
  exact h2

/-- The Bernoulli shift is an action, and it preserves the measure. -/
theorem isAction_shift (Γ : Type*) [Group Γ] : IsAction (shift Γ) (shiftMeasure Γ) where
  one z := funext fun h => congrArg z (show (1 : Γ)⁻¹ * h = h by rw [inv_one, one_mul])
  mul g h z := funext fun k =>
    congrArg z (show (g * h)⁻¹ * k = h⁻¹ * (g⁻¹ * k) by rw [mul_inv_rev, mul_assoc])
  measurePreserving g := measurePreserving_reindex volume (mul_right_injective g⁻¹)

/-- The Bernoulli shift of a countable group is free. -/
theorem isFree_shift (Γ : Type*) [Group Γ] [Countable Γ] : IsFree (shift Γ) (shiftMeasure Γ) := by
  refine ae_all_iff.2 fun g => ?_
  by_cases hg : g = 1
  · exact Filter.Eventually.of_forall fun _ _ => hg
  · have h1 : g⁻¹ * 1 ≠ 1 := by
      rw [mul_one]
      exact inv_ne_one.2 hg
    filter_upwards [ae_ne h1] with z hz h2
    exact absurd (congrFun h2 1) hz

instance standardBorelSpace_unitInterval : StandardBorelSpace unitInterval :=
  measurableSet_Icc.standardBorel

/-! ### The action -/

variable {N M : ℕ}

/-- The map of `Γ` onto `A` that sends `t` to `1`. -/
def retr (N M : ℕ) : Gam N M →* FA N :=
  PushoutI.lift
    (fun i => match i with
      | true => MonoidHom.id (FA N)
      | false => (subJ N).subtype.comp (MonoidHom.fst (subJ N) (Cyc M)))
    (subJ N).subtype
    (fun i => match i with
      | true => rfl
      | false => rfl)

theorem retr_inA (g : FA N) : retr N M (inA N M g) = g :=
  PushoutI.lift_of (φ := glue N M) _ _ _ (i := true) g

/-- The space: sequences and points of the Bernoulli space. -/
abbrev Wsp (N M : ℕ) : Type := Seq N × (Gam N M → unitInterval)

instance actW : MulAction (Gam N M) (Wsp N M) where
  smul g w := (seqAct N (retr N M g) w.1, fun h => w.2 (g⁻¹ * h))
  one_smul w := Prod.ext
    (by
      change seqAct N (retr N M 1) w.1 = w.1
      rw [map_one, map_one]
      rfl)
    (funext fun h => congrArg w.2 (show (1 : Gam N M)⁻¹ * h = h by rw [inv_one, one_mul]))
  mul_smul g h w := Prod.ext
    (by
      change seqAct N (retr N M (g * h)) w.1
        = seqAct N (retr N M g) (seqAct N (retr N M h) w.1)
      rw [map_mul, map_mul]
      rfl)
    (funext fun k => congrArg w.2
      (show (g * h)⁻¹ * k = h⁻¹ * (g⁻¹ * k) by rw [mul_inv_rev, mul_assoc]))

/-- The measure. -/
noncomputable def goodMeasure (N M : ℕ) : Measure (Wsp N M) :=
  (seqMeasure N).prod (Measure.infinitePi fun _ : Gam N M => (volume : Measure unitInterval))

instance : IsProbabilityMeasure (goodMeasure N M) :=
  inferInstanceAs (IsProbabilityMeasure ((seqMeasure N).prod
    (Measure.infinitePi fun _ : Gam N M => (volume : Measure unitInterval))))

theorem invariant_good : Invariant (Gam N M) (goodMeasure N M) := fun g =>
  MeasurePreserving.prod (pres_seqAct (retr N M g)).1
    (measurePreserving_reindex (volume : Measure unitInterval) (mul_right_injective g⁻¹))

/-- The action, as a family of maps. -/
def goodAction (N M : ℕ) (g : Gam N M) (w : Wsp N M) : Wsp N M := g • w

/-- The cost of an action is at most the cost of each of its graphings. -/
theorem cost_le {Γ : Type*} [Group Γ] {X : Type*} [MeasurableSpace X] {a : Γ → X → X} {μ : Measure X}
    {K : SimpleGraph X} (h : IsGraphing a μ K) : cost a μ ≤ graphCost μ K :=
  iInf₂_le K h

theorem ae_free_good : ∀ᵐ w ∂goodMeasure N M, ∀ g : Gam N M, g • w = w → g = 1 := by
  have h1 := Measure.quasiMeasurePreserving_snd (μ := seqMeasure N)
    (ν := Measure.infinitePi fun _ : Gam N M => (volume : Measure unitInterval))
  filter_upwards [h1.ae (isFree_shift (Gam N M))] with w hw g hg
  exact hw g (congrArg Prod.snd hg)

theorem ae_zero_good : ∀ᵐ w ∂goodMeasure N M, ∃ n : ℕ, w.1 (-(n : ℤ)) = 0 := by
  have h1 := Measure.quasiMeasurePreserving_fst (μ := seqMeasure N)
    (ν := Measure.infinitePi fun _ : Gam N M => (volume : Measure unitInterval))
  exact h1.ae ae_exists_zero

/-! ### One point in each orbit of the cyclic group -/

section Pick

variable [NeZero M]

/-- The element of `C` that moves `w` to the chosen point of its orbit: the point where a fixed
injective function to the real numbers is smallest. -/
noncomputable def leastC (w : Wsp N M) : Cyc M :=
  first fun c => ∀ c' : Cyc M,
    embeddingReal (Wsp N M) (inC N M c • w) ≤ embeddingReal (Wsp N M) (inC N M c' • w)

theorem leastC_spec (w : Wsp N M) (c' : Cyc M) :
    embeddingReal (Wsp N M) (inC N M (leastC w) • w) ≤ embeddingReal (Wsp N M) (inC N M c' • w) := by
  have h : ∃ c : Cyc M, ∀ c' : Cyc M,
      embeddingReal (Wsp N M) (inC N M c • w) ≤ embeddingReal (Wsp N M) (inC N M c' • w) :=
    Finite.exists_min fun c : Cyc M => embeddingReal (Wsp N M) (inC N M c • w)
  exact first_spec h c'

omit [NeZero M] in
theorem inC_injective : Function.Injective (inC N M) := fun _ _ h =>
  congrArg Prod.snd (PushoutI.of_injective (glue_injective N M) false h)

theorem leastC_smul {w : Wsp N M} (hw : ∀ g : Gam N M, g • w = w → g = 1) (c : Cyc M) :
    leastC (inC N M c • w) = leastC w * c⁻¹ := by
  have h1 : ∀ c' : Cyc M, embeddingReal (Wsp N M) (inC N M (leastC (inC N M c • w) * c) • w) ≤
      embeddingReal (Wsp N M) (inC N M c' • w) := by
    intro c'
    have h2 := leastC_spec (inC N M c • w) (c' * c⁻¹)
    rwa [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, inv_mul_cancel_right] at h2
  have h3 : embeddingReal (Wsp N M) (inC N M (leastC (inC N M c • w) * c) • w)
      = embeddingReal (Wsp N M) (inC N M (leastC w) • w) := le_antisymm (h1 _) (leastC_spec w _)
  have h4 := (measurableEmbedding_embeddingReal (Wsp N M)).injective h3
  exact eq_mul_inv_of_mul_eq (inC_injective (eq_of_smul_eq hw h4))

theorem meas_leastC : Meas (leastC : Wsp N M → Cyc M) := by
  have hr := measurable_embeddingReal (Wsp N M)
  have hact := (invariant_good (N := N) (M := M)).measurable
  exact meas_first fun c => Meas.forall fun c' => meas_iff_measurableSet.2
    (measurableSet_le (hr.comp (hact (inC N M c))) (hr.comp (hact (inC N M c'))))

/-! ### The treeing -/

/-- The graph on the whole space. -/
def bigTree (N M : ℕ) [NeZero M] : Wsp N M → Gam N M → Prop :=
  gamTree (fun _ w => lev w.1) (fun w => levT w.1) leastC

theorem meas_bigTree (g : Gam N M) : Meas fun w => bigTree N M w g := by
  have hact := (invariant_good (N := N) (M := M)).measurable
  have h1 : Meas fun w : Wsp N M => lev w.1 = 0 :=
    (meas_lev.comp measurable_fst).map fun n => n = 0
  have h2 : Meas fun w : Wsp N M => levT w.1 = 0 := meas_levT_eq.comp measurable_fst
  refine ((Meas.exists fun i => h1.and (meas_const _)).or (h2.and (meas_const _))).or
    (((meas_leastC.map fun c => c ≠ 1).and (meas_leastC.map fun c => g = inC N M c)).or
      (Meas.exists fun s => (meas_leastC.map fun c => c = 1).and ?_))
  exact (meas_leastC.comp (hact (inA N M (genJ s)))).map fun c => g = inC N M c * inA N M (genJ s)

/-- A graph is a forest if its edges start in an invariant set and it is a forest there. -/
theorem isForest_of_restrict {G X : Type*} [Group G] [MulAction G X] {Y : SubMulAction G X}
    {D : X → G → Prop} (hD : IsForest fun (y : Y) g => D y.1 g) :
    IsForest fun x g => x ∈ Y ∧ D x g := by
  intro x φ hφ h1
  by_cases hx : x ∈ Y
  · refine hD ⟨x, hx⟩ φ ?_ h1
    exact (path_restrict (E := D) (⟨x, hx⟩ : Y) φ).2 (hφ.mono fun _ _ h => h.2)
  · have hx' : ∀ g : G, g • x ∉ Y := by
      intro g h
      have h2 := Y.smul_mem g⁻¹ h
      rw [inv_smul_smul] at h2
      exact hx h2
    obtain ⟨w, hw, rfl⟩ := hφ
    cases w with
    | nil => rfl
    | cons a w =>
      obtain ⟨g, b⟩ := a
      cases b with
      | true => exact absurd hw.2.1 (hx' _)
      | false =>
        have h2 : g⁻¹ • wordVal w • x ∈ Y := hw.2.1
        rw [← mul_smul] at h2
        exact absurd h2 (hx' _)

/-- The chosen points have measure at most `1 / M`. -/
theorem measure_leastC_le {Y : SubMulAction (Gam N M) (Wsp N M)} (hY : MeasurableSet (Y : Set (Wsp N M)))
    (hfree : ∀ w ∈ Y, ∀ g : Gam N M, g • w = w → g = 1) :
    (M : ℝ≥0∞) * goodMeasure N M {w | w ∈ Y ∧ leastC w = 1} ≤ 1 := by
  have hY' : Meas fun w => w ∈ Y := meas_iff_measurableSet.2 hY
  have hm : ∀ c : Cyc M, MeasurableSet {w : Wsp N M | w ∈ Y ∧ leastC w = c} := fun c =>
    (hY'.and (meas_leastC.map fun a => a = c)).measurableSet
  have h1 : ∀ c : Cyc M, goodMeasure N M {w | w ∈ Y ∧ leastC w = c}
      = goodMeasure N M {w | w ∈ Y ∧ leastC w = 1} := by
    intro c
    rw [← (invariant_good (inC N M c)).measure_preimage (hm 1).nullMeasurableSet]
    refine congrArg _ (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨h2, h3⟩
      refine ⟨Y.smul_mem _ h2, ?_⟩
      change leastC (inC N M c • w) = 1
      rw [leastC_smul (hfree w h2), h3, mul_inv_cancel]
    · rintro ⟨h2, h3⟩
      have h4 : w ∈ Y := by
        have h5 := Y.smul_mem (inC N M c)⁻¹ h2
        rwa [inv_smul_smul] at h5
      have h6 : leastC (inC N M c • w) = 1 := h3
      rw [leastC_smul (hfree w h4)] at h6
      exact ⟨h4, mul_inv_eq_one.1 h6⟩
  have h2 : Pairwise (Function.onFun Disjoint fun c : Cyc M => {w : Wsp N M | w ∈ Y ∧ leastC w = c}) := by
    intro c c' hc
    refine Set.disjoint_left.2 ?_
    rintro w ⟨_, h3⟩ ⟨_, h4⟩
    exact hc (h3.symm.trans h4)
  have h3 : ∑ _c : Cyc M, goodMeasure N M {w | w ∈ Y ∧ leastC w = 1} ≤ 1 := by
    rw [← Finset.sum_congr rfl fun c _ => h1 c,
      ← tsum_fintype (L := SummationFilter.unconditional (Cyc M)), ← measure_iUnion h2 hm]
    exact prob_le_one
  have h4 : Fintype.card (Cyc M) = M := (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card M)
  rwa [Finset.sum_const, Finset.card_univ, h4, nsmul_eq_mul] at h3

/-- **The treeing of the good action**, of cost less than `3`. -/
theorem exists_good_treeing (hM : 101 * N < M) : ∃ T : Wsp N M → Gam N M → Prop,
    IsWordTreeing (goodMeasure N M) T ∧ wordCost (goodMeasure N M) T < 3 := by
  obtain ⟨Y, hY, hY0, hYq⟩ := exists_good_set (invariant_good (N := N) (M := M))
    (ae_free_good.and ae_zero_good)
  have hY' : Meas fun w => w ∈ Y := meas_iff_measurableSet.2 hY
  letI := actA N M Y
  have hlev : IsLeveled (fun (_ : Fin N) (y : Y) => lev y.1.1) (fun y : Y => levT y.1.1)
      fun _ y => y.1.1 1 = 0 :=
    isLeveled_seq (π := fun y : Y => y.1.1)
      (fun g y => by
        change seqAct N (retr N M (inA N M g)) y.1.1 = seqAct N g y.1.1
        rw [retr_inA])
      fun y => (hYq y.1 y.2).2
  have hk : ∀ (c : Cyc M) (y : Y), leastC (inC N M c • y).1 = leastC y.1 * c⁻¹ := fun c y =>
    leastC_smul (hYq y.1 y.2).1 c
  have hforest : IsForest fun (y : Y) g => bigTree N M y.1 g :=
    isForest_gamTree (levA := fun (_ : Fin N) (y : Y) => lev y.1.1) (levC := fun y : Y => levT y.1.1)
      (k := fun y : Y => leastC y.1) (kind := fun _ y => y.1.1 1 = 0) hlev hk
  have hgen : ∀ (y : Y) g, Gen (fun (y : Y) g => bigTree N M y.1 g) y g :=
    gen_gamTree (levA := fun (_ : Fin N) (y : Y) => lev y.1.1) (levC := fun y : Y => levT y.1.1)
      (k := fun y : Y => leastC y.1) (kind := fun _ y => y.1.1 1 = 0) hlev hk
  refine ⟨fun w g => w ∈ Y ∧ bigTree N M w g,
    ⟨fun g => hY'.and (meas_bigTree g), isForest_of_restrict hforest, ?_⟩, ?_⟩
  · have h1 : ∀ᵐ w ∂goodMeasure N M, w ∈ (Y : Set (Wsp N M)) := mem_ae_iff.2 hY0
    filter_upwards [h1] with w hw g
    exact (gen_restrict (E := fun w g => w ∈ Y ∧ bigTree N M w g) (⟨w, hw⟩ : Y) g).1
      ((hgen ⟨w, hw⟩ g).mono fun y _ h => ⟨y.2, h⟩)
  · -- the cost
    have hact := (invariant_good (N := N) (M := M)).measurable
    obtain ⟨e, he⟩ : ∃ e : ℝ≥0∞, e = ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p, p = goodMeasure N M {w | w ∈ Y ∧ leastC w = 1} := ⟨_, rfl⟩
    have hletter : ∀ i : ℤ, goodMeasure N M {w | w.1 i = 0} = e := by
      intro i
      have h1 := (measurePreserving_fst (μ := seqMeasure N)
        (ν := Measure.infinitePi fun _ : Gam N M => (volume : Measure unitInterval))).measure_preimage
        (((meas_letter (N := N) i).map fun a => a = 0).measurableSet).nullMeasurableSet
      rw [he, ← seqMeasure_letter i (0 : Fin (N + 1))]
      exact h1
    have hlevm : Meas fun w : Wsp N M => lev w.1 = 0 :=
      (meas_lev.comp measurable_fst).map fun n => n = 0
    have hA : wordCost (goodMeasure N M)
        (fun w g => ∃ i : Fin N, (w ∈ Y ∧ lev w.1 = 0) ∧ g = inA N M (elA i)) ≤ N * e := by
      refine (wordCost_exists_le _).trans ?_
      have h1 : ∀ i ∈ (Finset.univ : Finset (Fin N)), wordCost (goodMeasure N M)
          (fun w g => (w ∈ Y ∧ lev w.1 = 0) ∧ g = inA N M (elA i)) ≤ e := by
        intro i _
        refine (wordCost_fun_le (hY'.and hlevm) (meas_const _)).trans ?_
        rw [← hletter 0]
        refine measure_mono fun w hw => ?_
        exact (lev_eq_zero (hYq w hw.1).2).1 hw.2
      refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hB : wordCost (goodMeasure N M) (fun w g => levT w.1 = 0 ∧ g = inA N M elC) ≤ e := by
      refine (wordCost_fun_le (meas_levT_eq.comp measurable_fst) (meas_const _)).trans ?_
      rw [← hletter 1]
      exact measure_mono fun w hw => levT_eq_zero.1 hw
    have hC : wordCost (goodMeasure N M) (fun w g => leastC w ≠ 1 ∧ g = inC N M (leastC w)) ≤ 1 :=
      (wordCost_fun_le (meas_leastC.map fun c => c ≠ 1) (meas_leastC.map fun c => inC N M c)).trans
        prob_le_one
    have hD : wordCost (goodMeasure N M) (fun w g => ∃ s : NamesJ N, (w ∈ Y ∧ leastC w = 1) ∧
        g = inC N M (leastC (inA N M (genJ s) • w)) * inA N M (genJ s)) ≤ (101 * N : ℕ) * p := by
      refine (wordCost_exists_le _).trans ?_
      have h1 : ∀ s ∈ (Finset.univ : Finset (NamesJ N)), wordCost (goodMeasure N M)
          (fun w g => (w ∈ Y ∧ leastC w = 1) ∧
            g = inC N M (leastC (inA N M (genJ s) • w)) * inA N M (genJ s)) ≤ p := by
        intro s _
        rw [hp]
        exact wordCost_fun_le (hY'.and (meas_leastC.map fun c => c = 1))
          ((meas_leastC.comp (hact (inA N M (genJ s)))).map fun c => inC N M c * inA N M (genJ s))
      refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
      have h2 : Fintype.card (NamesJ N) = 101 * N := by
        rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        ring
      rw [Finset.sum_const, Finset.card_univ, h2, nsmul_eq_mul]
    have hsum : wordCost (goodMeasure N M) (fun w g => w ∈ Y ∧ bigTree N M w g) ≤
        (N * e + e) + (1 + (101 * N : ℕ) * p) := by
      refine le_trans ?_ (add_le_add (add_le_add hA hB) (add_le_add hC hD))
      refine le_trans ?_ (add_le_add (wordCost_or_le _ _) (wordCost_or_le _ _))
      refine le_trans ?_ (wordCost_or_le _ _)
      refine wordCost_mono ?_
      rintro w g ⟨h0, (⟨i, h1, h2⟩ | h1) | h1 | ⟨s, h1, h2⟩⟩
      · exact Or.inl (Or.inl ⟨i, ⟨h0, h1⟩, h2⟩)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨s, ⟨h0, h1⟩, h2⟩)
    have h1 : N * e + e = 1 := by
      have h2 : (N : ℝ≥0∞) * e + e = ((N + 1 : ℕ) : ℝ≥0∞) * e := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [h2, he]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (Nat.succ_ne_zero N))
        (ENNReal.natCast_ne_top _)
    have h2 : ((101 * N : ℕ) : ℝ≥0∞) * p < 1 := by
      have h3 : (M : ℝ≥0∞) * p ≤ 1 := by
        rw [hp]
        exact measure_leastC_le hY fun w hw => (hYq w hw).1
      have h4 : p ≠ ∞ := by
        rw [hp]
        exact measure_ne_top _ _
      by_cases h5 : p = 0
      · rw [h5, mul_zero]
        exact one_pos
      · refine lt_of_lt_of_le (ENNReal.lt_add_right (ENNReal.mul_ne_top
          (ENNReal.natCast_ne_top _) h4) h5) (le_trans ?_ h3)
        have h6 : ((101 * N : ℕ) : ℝ≥0∞) * p + p = ((101 * N + 1 : ℕ) : ℝ≥0∞) * p := by
          rw [Nat.cast_add (101 * N) 1, Nat.cast_one, add_mul, one_mul]
        rw [h6]
        exact mul_le_mul_left (Nat.cast_le.2 hM) p
    rw [h1] at hsum
    refine lt_of_le_of_lt hsum ?_
    have h7 : (1 : ℝ≥0∞) + (1 + 1) = 3 := by norm_num
    rw [← h7]
    exact ENNReal.add_lt_add_left ENNReal.one_ne_top (ENNReal.add_lt_add_left ENNReal.one_ne_top h2)

/-- **The good action** is free and treeable, its cost is less than `3`, and it maps onto the Bernoulli
shift: forget the sequence. -/
theorem goodAction_spec (hM : 101 * N < M) : IsAction (goodAction N M) (goodMeasure N M) ∧
    IsFree (goodAction N M) (goodMeasure N M) ∧ IsTreeable (goodAction N M) (goodMeasure N M) ∧
    cost (goodAction N M) (goodMeasure N M) < 3 ∧
    ∃ π : Wsp N M → Gam N M → unitInterval,
      MeasurePreserving π (goodMeasure N M) (shiftMeasure (Gam N M)) ∧
        ∀ g w, π (goodAction N M g w) = shift (Gam N M) g (π w) := by
  obtain ⟨T, hT, hc⟩ := exists_good_treeing hM
  have hr := measurableEmbedding_embeddingReal (Wsp N M)
  obtain ⟨h1, h2, h3⟩ := treeing_graphOf (invariant_good (N := N) (M := M)) hr.measurable hr.injective
    ae_free_good hT
  have h4 : IsGraphing (goodAction N M) (goodMeasure N M) (graphOf T) := ⟨h1, h2⟩
  exact ⟨⟨one_smul _, mul_smul, invariant_good⟩, ae_free_good, ⟨graphOf T, h4, h3⟩,
    ((cost_le h4).trans (graphCost_graphOf_le invariant_good hT.meas)).trans_lt hc, Prod.snd,
    measurePreserving_snd (μ := seqMeasure N)
      (ν := Measure.infinitePi fun _ : Gam N M => (volume : Measure unitInterval)),
    fun _ _ => rfl⟩

end Pick

end FreeActionsGeometricDimension
