/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RandomStirring.Clocks
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Some cycle is infinite with probability zero or one
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped symmDiff ENNReal

namespace RandomStirring

variable {d : ℕ}

/-- The clocks seen from `v`. -/
def shiftRings (v : Site d) (ω : Rings d) : Rings d := fun e => ω (e.1 + v, e.2)

lemma measurable_shiftRings (v : Site d) : Measurable (shiftRings (d := d) v) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

lemma map_shiftRings (β : ℝ) (v : Site d) :
    (stirLaw d β).map (shiftRings v) = stirLaw d β := by
  classical
  unfold stirLaw
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have inj : Function.Injective fun e : Edge d => ((e.1 + v, e.2) : Edge d) := by
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (add_right_cancel h1) h2
  set t' : Edge d → Set Clock := fun e => t (e.1 - v, e.2) with ht'
  have e : shiftRings v ⁻¹' Set.pi (s : Set (Edge d)) t
      = Set.pi (s.image fun e => (e.1 + v, e.2) : Finset (Edge d)) t' := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, coe_image, Set.forall_mem_image, ht',
      add_sub_cancel_right, Prod.mk.eta]
    rfl
  rw [Measure.map_apply (measurable_shiftRings v)
    (MeasurableSet.pi s.countable_toSet ht), e,
    Measure.infinitePi_pi _ (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
      simpa [ht'] using ht a ha), prod_image fun a _ b _ h => inj h]
  refine prod_congr rfl fun a _ => ?_
  simp [ht']

/-! ### Measurability -/

/-- `Carries` with a given number of jumps. -/
def CarriesN (ω : Rings d) : ℕ → Site d → ℝ → Site d → Prop
  | 0, x, t, y => y = x ∧ ∀ z u, t < u → u ≤ 1 → ¬ RingsAt ω x z u
  | n + 1, x, t, y => ∃ z : Site d, ∃ e : Edge d, ∃ i : ℕ,
      ((e.1 = x ∧ edgeHead e = z) ∨ (e.1 = z ∧ edgeHead e = x)) ∧ i < (ω e).1 ∧
      t < (ω e).2 i ∧ (ω e).2 i ≤ 1 ∧
      (∀ z' v, t < v → v < (ω e).2 i → ¬ RingsAt ω x z' v) ∧ CarriesN ω n z ((ω e).2 i) y

lemma carries_iff (ω : Rings d) (x y : Site d) (t : ℝ) :
    Carries ω x t y ↔ ∃ n, CarriesN ω n x t y := by
  constructor
  · intro h
    induction h with
    | stay h => exact ⟨0, rfl, h⟩
    | @jump x z y t u hr htu hu hfirst _ ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨e, ends, i, hi, rfl⟩ := hr
      exact ⟨n + 1, z, e, i, ends, hi, htu, hu, hfirst, hn⟩
  · rintro ⟨n, h⟩
    induction n generalizing x t with
    | zero => obtain ⟨rfl, h⟩ := h; exact Carries.stay h
    | succ n ih =>
      obtain ⟨z, e, i, ends, hi, h1, h2, h3, h4⟩ := h
      exact Carries.jump ⟨e, ends, i, hi, rfl⟩ h1 h2 h3 (ih _ _ h4)

lemma measurableSet_count (e : Edge d) (i : ℕ) : MeasurableSet {ω : Rings d | i < (ω e).1} :=
  by
  have m : Measurable fun ω : Rings d => (ω e).1 := measurable_fst.comp (measurable_pi_apply e)
  exact m (measurableSet_Ioi (a := i))

/-- No ring at `x` at a time `v` with a measurable condition. -/
lemma measurableSet_noRing (x z : Site d) (C : Rings d → ℝ → Prop)
    (hC : ∀ e i, MeasurableSet {ω : Rings d | C ω ((ω e).2 i)}) :
    MeasurableSet {ω : Rings d | ∀ v, C ω v → ¬ RingsAt ω x z v} := by
  have e : {ω : Rings d | ∀ v, C ω v → ¬ RingsAt ω x z v}
      = ⋂ e : Edge d, ⋂ i : ℕ, ⋂ (_ : (e.1 = x ∧ edgeHead e = z) ∨ (e.1 = z ∧ edgeHead e = x)),
        ({ω | i < (ω e).1} ∩ {ω | C ω ((ω e).2 i)})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff, not_and,
      RingsAt, not_exists]
    constructor
    · intro h e i he hi hc
      exact h _ hc e he i hi rfl
    · intro h v hc e he i hi ht
      subst ht
      exact h e i he hi hc
  rw [e]
  exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    ((measurableSet_count e i).inter (hC e i)).compl

lemma measurableSet_carriesN (n : ℕ) (x y : Site d) (T : Rings d → ℝ) (hT : Measurable T) :
    MeasurableSet {ω : Rings d | CarriesN ω n x (T ω) y} := by
  induction n generalizing x T with
  | zero =>
    simp only [CarriesN, Set.setOf_and, Set.ofPred_forall]
    refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun z => ?_)
    have m := measurableSet_noRing (d := d) x z (fun ω v => T ω < v ∧ v ≤ 1) fun e i =>
      (measurableSet_lt hT (measurable_ringtime e i)).inter
        (measurableSet_le (measurable_ringtime e i) measurable_const)
    have e : (⋂ u : ℝ, {ω : Rings d | T ω < u → u ≤ 1 → ¬ RingsAt ω x z u})
        = {ω | ∀ v, T ω < v ∧ v ≤ 1 → ¬ RingsAt ω x z v} := by
      ext ω; simp [and_imp]
    have e' : (⋂ u : ℝ, ⋂ (_ : u ≤ 1), {ω : Rings d | T ω < u → ¬ RingsAt ω x z u})
        = {ω | ∀ v, T ω < v ∧ v ≤ 1 → ¬ RingsAt ω x z v} := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, and_imp]
      exact forall_congr' fun v => ⟨fun h a b => h b a, fun h b a => h a b⟩
    have : {ω : Rings d | ∀ u, T ω < u → u ≤ 1 → ¬ RingsAt ω x z u}
        = {ω | ∀ v, T ω < v ∧ v ≤ 1 → ¬ RingsAt ω x z v} := by
      ext ω; simp [and_imp]
    simp only [← Set.ofPred_forall]
    rw [this]
    exact m
  | succ n ih =>
    have e : {ω : Rings d | CarriesN ω (n + 1) x (T ω) y}
        = ⋃ z : Site d, ⋃ e : Edge d, ⋃ i : ℕ,
          ⋃ (_ : (e.1 = x ∧ edgeHead e = z) ∨ (e.1 = z ∧ edgeHead e = x)),
          ({ω | i < (ω e).1} ∩ {ω | T ω < (ω e).2 i} ∩ {ω | (ω e).2 i ≤ 1} ∩
            (⋂ z' : Site d, {ω | ∀ v, T ω < v ∧ v < (ω e).2 i → ¬ RingsAt ω x z' v}) ∩
            {ω | CarriesN ω n z ((ω e).2 i) y}) := by
      ext ω
      simp only [CarriesN, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        and_imp, exists_prop]
      constructor
      · rintro ⟨z, e, i, a, b, c, d', f, g⟩
        exact ⟨z, e, i, a, ⟨⟨⟨b, c⟩, d'⟩, fun z' v => f z' v⟩, g⟩
      · rintro ⟨z, e, i, a, ⟨⟨⟨b, c⟩, d'⟩, f⟩, g⟩
        exact ⟨z, e, i, a, b, c, d', fun z' v => f z' v, g⟩
    rw [e]
    refine MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun e =>
      MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => ?_
    refine ((((measurableSet_count e i).inter
      (measurableSet_lt hT (measurable_ringtime e i))).inter
      (measurableSet_le (measurable_ringtime e i) measurable_const)).inter
      (MeasurableSet.iInter fun z' => ?_)).inter (ih z _ (measurable_ringtime e i))
    exact measurableSet_noRing x z' (fun ω v => T ω < v ∧ v < (ω e).2 i) fun e' i' =>
      (measurableSet_lt hT (measurable_ringtime e' i')).inter
        (measurableSet_lt (measurable_ringtime e' i') (measurable_ringtime e i))

lemma measurableSet_carries (x y : Site d) : MeasurableSet {ω : Rings d | Carries ω x 0 y} := by
  have e : {ω : Rings d | Carries ω x 0 y} = ⋃ n, {ω | CarriesN ω n x 0 y} := by
    ext ω; simp [carries_iff]
  rw [e]
  exact MeasurableSet.iUnion fun n => measurableSet_carriesN n x y _ measurable_const

lemma measurableSet_reach (x y : Site d) :
    MeasurableSet {ω : Rings d | Relation.ReflTransGen (fun a b => Carries ω a 0 b) x y} := by
  set R : ℕ → Site d → Rings d → Prop := fun n => Nat.rec (motive := fun _ => Site d → Rings d → Prop)
    (fun y _ => y = x) (fun _ ih y ω => ∃ z, ih z ω ∧ Carries ω z 0 y) n with hR
  have m : ∀ n y, MeasurableSet {ω | R n y ω} := by
    intro n
    induction n with
    | zero => intro y; exact MeasurableSet.const _
    | succ n ih =>
      intro y
      have e : {ω | R (n + 1) y ω} = ⋃ z, ({ω | R n z ω} ∩ {ω | Carries ω z 0 y}) := by
        ext ω
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        rfl
      rw [e]
      exact MeasurableSet.iUnion fun z => (ih z).inter (measurableSet_carries z y)
  have e : {ω : Rings d | Relation.ReflTransGen (fun a b => Carries ω a 0 b) x y}
      = ⋃ n, {ω | R n y ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      induction h with
      | refl => exact ⟨0, rfl⟩
      | tail _ c ih =>
        obtain ⟨n, hn⟩ := ih
        exact ⟨n + 1, _, hn, c⟩
    · rintro ⟨n, hn⟩
      induction n generalizing y with
      | zero =>
        have : y = x := hn
        rw [this]
      | succ n ih =>
        obtain ⟨z, hz, c⟩ := hn
        exact (ih z hz).tail c
  rw [e]
  exact MeasurableSet.iUnion fun n => m n y

/-- Some cycle is infinite. -/
def SomeInfinite (d : ℕ) : Set (Rings d) := {ω | ∃ x, (cycleOf ω x).Infinite}

lemma measurableSet_someInfinite : MeasurableSet (SomeInfinite d) := by
  have e : SomeInfinite d = ⋃ x : Site d, ⋂ s : Finset (Site d), ⋃ y : Site d,
      ⋃ (_ : y ∉ s), {ω | Relation.ReflTransGen (fun a b => Carries ω a 0 b) x y} := by
    ext ω
    simp only [SomeInfinite, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
    refine exists_congr fun x => ⟨fun h s => ?_, fun h fin => ?_⟩
    · obtain ⟨y, hy, hs⟩ := h.exists_notMem_finset s
      exact ⟨y, hs, hy⟩
    · obtain ⟨y, hs, hy⟩ := h fin.toFinset
      exact hs (fin.mem_toFinset.2 hy)
  rw [e]
  exact MeasurableSet.iUnion fun x => MeasurableSet.iInter fun s => MeasurableSet.iUnion fun y =>
    MeasurableSet.iUnion fun _ => measurableSet_reach x y

/-! ### Invariance -/

lemma ringsAt_shift (ω : Rings d) (v x y : Site d) (u : ℝ) :
    RingsAt (shiftRings v ω) x y u ↔ RingsAt ω (x + v) (y + v) u := by
  have head : ∀ e : Edge d, edgeHead (e.1 + v, e.2) = edgeHead e + v := fun e => by
    unfold edgeHead; exact add_right_comm _ _ _
  constructor
  · rintro ⟨e, ends, h⟩
    refine ⟨(e.1 + v, e.2), ?_, h⟩
    rcases ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [← h1], by rw [head, h2]⟩
    · exact Or.inr ⟨by rw [← h1], by rw [head, h2]⟩
  · rintro ⟨e, ends, h⟩
    have back : ((e.1 - v + v, e.2) : Edge d) = e := by simp
    have head' : edgeHead (e.1 - v, e.2) = edgeHead e - v := by
      unfold edgeHead; exact sub_add_eq_add_sub _ _ _
    refine ⟨(e.1 - v, e.2), ?_, by simpa only [shiftRings, back] using h⟩
    rcases ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by simp [h1], by rw [head', h2, add_sub_cancel_right]⟩
    · exact Or.inr ⟨by simp [h1], by rw [head', h2, add_sub_cancel_right]⟩

lemma carries_shift {ω : Rings d} {v x y : Site d} {t : ℝ}
    (h : Carries ω (x + v) t (y + v)) : Carries (shiftRings v ω) x t y := by
  generalize ha : x + v = a at h
  generalize hb : y + v = b at h
  induction h generalizing x with
  | stay h =>
    have : x = y := add_right_cancel (ha.trans hb.symm)
    subst this
    refine Carries.stay fun z u h1 h2 c => ?_
    rw [ringsAt_shift, ha] at c
    exact h _ u h1 h2 c
  | @jump a z b t u hr htu hu hfirst _ ih =>
    refine Carries.jump (z := z - v) ?_ htu hu (fun z' w h1 h2 c => ?_)
      (ih (sub_add_cancel z v) hb)
    · rw [ringsAt_shift, sub_add_cancel, ha]; exact hr
    · rw [ringsAt_shift, ha] at c
      exact hfirst _ w h1 h2 c

lemma shift_someInfinite {v : Site d} {ω : Rings d} (h : ω ∈ SomeInfinite d) :
    shiftRings v ω ∈ SomeInfinite d := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x - v, ?_⟩
  have sub : cycleOf ω x ⊆ (fun y => y + v) '' cycleOf (shiftRings v ω) (x - v) := by
    intro y hy
    refine ⟨y - v, ?_, sub_add_cancel y v⟩
    change Relation.ReflTransGen _ x y at hy
    change Relation.ReflTransGen _ (x - v) (y - v)
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ c ih =>
      refine ih.tail (carries_shift ?_)
      rwa [sub_add_cancel, sub_add_cancel]
  intro fin
  exact hx ((fin.image _).subset sub)

lemma preimage_someInfinite (v : Site d) : shiftRings v ⁻¹' SomeInfinite d = SomeInfinite d := by
  ext ω
  refine ⟨fun h => ?_, shift_someInfinite⟩
  have := shift_someInfinite (v := -v) h
  have e : shiftRings (-v) (shiftRings v ω) = ω := by
    funext e
    simp [shiftRings]
  rwa [e] at this

/-! ### Zero or one -/

lemma real_someInfinite_sq (hd : 0 < d) (β : ℝ) :
    (stirLaw d β).real (SomeInfinite d)
      ≤ (stirLaw d β).real (SomeInfinite d) * (stirLaw d β).real (SomeInfinite d) := by
  classical
  set μ := stirLaw d β with hμ
  set A := SomeInfinite d with hA
  have mA : MeasurableSet A := measurableSet_someInfinite
  set a := μ.real A with ha
  have a0 : 0 ≤ a := measureReal_nonneg
  have a1 : a ≤ 1 := measureReal_le_one
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := min (ε / 6) 1 with hδ
  have δ0 : 0 < δ := lt_min (by linarith) one_pos
  obtain ⟨B, hB, hBA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ)
    (C := measurableCylinders fun _ : Edge d => Clock) isSetRing_measurableCylinders
    ⟨{Set.univ}, Set.countable_singleton _, by
      rw [Set.singleton_subset_iff]
      exact isSetAlgebra_measurableCylinders.univ_mem, by simp⟩
    generateFrom_measurableCylinders.symm mA (ε := ENNReal.ofReal δ)
    (ENNReal.ofReal_pos.2 δ0)
  obtain ⟨J, S, mS, rfl⟩ := (mem_measurableCylinders _).1 hB
  set B := cylinder (α := fun _ : Edge d => Clock) J S with hBdef
  have mB : MeasurableSet B := mS.cylinder J
  have dist : μ.real (B ∆ A) ≤ δ := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal δ0.le hBA.le
  -- a far shift
  set k0 : Fin d := ⟨0, hd⟩ with hk0
  set D : ℕ := J.sup (fun e => (e.1 k0).natAbs) with hD
  set v : Site d := Pi.single k0 (2 * (D : ℤ) + 1) with hv
  set J' := J.image fun e : Edge d => ((e.1 + v, e.2) : Edge d) with hJ'
  have disj : Disjoint J J' := by
    refine Finset.disjoint_left.2 fun e he he' => ?_
    obtain ⟨f, hf, rfl⟩ := mem_image.1 he'
    have b1 : ((f.1 + v) k0).natAbs ≤ D := Finset.le_sup (f := fun e : Edge d => (e.1 k0).natAbs) he
    have b2 : (f.1 k0).natAbs ≤ D := Finset.le_sup (f := fun e : Edge d => (e.1 k0).natAbs) hf
    rw [Pi.add_apply, hv, Pi.single_eq_same] at b1
    omega
  set C := shiftRings v ⁻¹' B with hC
  have indep : μ.real (B ∩ C) = μ.real B * μ.real C := by
    have ind : iIndepFun (fun (e : Edge d) (ω : Rings d) => ω e) μ := by
      rw [hμ]; unfold stirLaw
      exact iIndepFun_infinitePi (P := fun _ : Edge d => clockLaw β) (X := fun _ c => c)
        fun _ => measurable_id
    have two := ind.indepFun_finset J J' disj fun e => measurable_pi_apply e
    set S' : Set (J' → Clock) :=
      (fun g (i : J) => g ⟨((i : Edge d).1 + v, (i : Edge d).2),
        mem_image_of_mem _ i.2⟩) ⁻¹' S with hS'
    have mS' : MeasurableSet S' :=
      (measurable_pi_iff.2 fun i => measurable_pi_apply _) mS
    have eC : C = (fun (ω : Rings d) (i : J') => ω i) ⁻¹' S' := rfl
    have eB : B = (fun (ω : Rings d) (i : J) => ω i) ⁻¹' S := rfl
    have := two.measure_inter_preimage_eq_mul S S' mS mS'
    rw [← eB, ← eC] at this
    rw [measureReal_def, measureReal_def, measureReal_def, this, ENNReal.toReal_mul]
  have shiftB : μ.real C = μ.real B := by
    rw [hC, measureReal_def, measureReal_def, ← Measure.map_apply (measurable_shiftRings v) mB,
      hμ, map_shiftRings]
  have shiftd : μ.real (C ∆ A) = μ.real (B ∆ A) := by
    have e : C ∆ A = shiftRings v ⁻¹' (B ∆ A) := by
      rw [Set.preimage_symmDiff, preimage_someInfinite]
    rw [e, measureReal_def, measureReal_def,
      ← Measure.map_apply (measurable_shiftRings v) (mB.symmDiff mA), hμ, map_shiftRings]
  have le1 : a ≤ μ.real (B ∩ C) + μ.real (B ∆ A) + μ.real (C ∆ A) := by
    have sub : A ⊆ (B ∩ C) ∪ (B ∆ A) ∪ (C ∆ A) := by
      intro ω hω
      by_cases h1 : ω ∈ B
      · by_cases h2 : ω ∈ C
        · exact Or.inl (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hω, h2⟩)
      · exact Or.inl (Or.inr (Or.inr ⟨hω, h1⟩))
    refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
    exact add_le_add (measureReal_union_le _ _) le_rfl
  have leB : μ.real B ≤ a + μ.real (B ∆ A) := by
    have sub : B ⊆ A ∪ (B ∆ A) := by
      intro ω hω
      by_cases h : ω ∈ A
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hω, h⟩)
    exact (measureReal_mono sub).trans (measureReal_union_le _ _)
  rw [indep, shiftB, shiftd] at le1
  have b0 : 0 ≤ μ.real B := measureReal_nonneg
  have b1 : μ.real B ≤ 1 := measureReal_le_one
  have prod : μ.real B * μ.real B ≤ a * a + 3 * δ := by
    have h1 : μ.real B ≤ a + δ := leB.trans (by linarith)
    rcases le_total (μ.real B) a with c | c
    · have := mul_le_mul c c b0 a0
      linarith
    · have e : μ.real B * μ.real B - a * a = (μ.real B - a) * (μ.real B + a) := by ring
      have : (μ.real B - a) * (μ.real B + a) ≤ δ * 2 :=
        mul_le_mul (by linarith) (by linarith) (by linarith) δ0.le
      linarith
  have : δ ≤ ε / 6 := min_le_left _ _
  linarith

/-- An event of positive probability that some cycle is infinite has probability one. -/
lemma ae_someInfinite (hd : 0 < d) (β : ℝ) (h : 0 < (stirLaw d β).real (SomeInfinite d)) :
    ∀ᵐ ω ∂stirLaw d β, ω ∈ SomeInfinite d := by
  have s := real_someInfinite_sq hd β
  have one : (stirLaw d β).real (SomeInfinite d) = 1 := by
    refine le_antisymm measureReal_le_one ?_
    by_contra c
    rw [not_le] at c
    have := mul_lt_mul_of_pos_left c h
    linarith
  have z : (stirLaw d β).real (SomeInfinite d)ᶜ = 0 := by
    rw [probReal_compl_eq_one_sub measurableSet_someInfinite, one, sub_self]
  rw [measureReal_eq_zero_iff] at z
  exact ae_iff.2 z

end RandomStirring
