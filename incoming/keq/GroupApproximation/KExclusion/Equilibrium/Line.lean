import GroupApproximation.KExclusion.Equilibrium.Motion
import GroupApproximation.KExclusion.Equilibrium.Rings
import GroupApproximation.KExclusion.Line.Law
import Mathlib.Probability.Independence.InfinitePi

/-!
# K-exclusion on the line is a random motion of rows

Here the particles move to the left, as in `KExclusion/Statement`.  `rowAfter K t (x, ω)` is the row
at the time `t`, if the start is `x` and the clocks show `ω`, and `pairAfter K t` moves two rows by
the same clocks.

* `rowAfter_eq_rowBox`: the number of particles at a place at the time `t` is the one that one gets
  with the clocks of a large finite set of bonds.  How large depends on the clocks, but not on the
  start.  So for given clocks it depends continuously on the start (`continuous_rowAfter`).
* `mean_pairBox`: with finitely many clocks the means are those of `Growth/Rings`.
* `motion_pair`, `motion_row`: both are motions in the sense of `Motion`, on the rows with at most
  `K` particles at each place: the means are continuous in the start and in the time, and after the
  time `s` the process goes on with fresh clocks.
* `integral_shift_pairAfter`: all places are alike.

*Idea.*  For each time there are bonds arbitrarily far on both sides that do not ring up to this
time (T. E. Harris 1972), and nothing passes such a bond.  With finitely many clocks the process
goes on with fresh clocks (`Rings.semi_add`), and this is kept in the limit of all clocks.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction NNReal Topology

namespace GroupApproximation.KExclusion.Equilibrium

open Growth (Rings)
open Growth.Line (Simple IsRecord)
open Growth.Neighbours (Sparse Follows course only only_univ course_congr course_only_eq asRings
  move)

variable {K : ℕ}

/-! ### Rings of finitely many bonds -/

/-- The bonds from `-n` to `n`. -/
noncomputable abbrev bonds (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(n : ℤ)) n

/-- Rows moved by the clocks of the bonds in `A`. -/
def rowRings (K : ℕ) (A : Finset ℤ) : Rings (ℤ → ℕ) A where
  rate _ := 1
  move i x := ringRow K i x

/-- Pairs of rows moved by the clocks of the bonds in `A`. -/
def pairRings (K : ℕ) (A : Finset ℤ) : Rings ((ℤ → ℕ) × (ℤ → ℕ)) A where
  rate _ := 1
  move i z := ringPair K i z

theorem nonneg_pairRings (K : ℕ) (A : Finset ℤ) : (pairRings K A).Nonneg :=
  fun _ ↦ zero_le_one

theorem run_pairRings (A : Finset ℤ) (l : List A) : ∀ z : (ℤ → ℕ) × (ℤ → ℕ),
    (pairRings K A).run z l = ((rowRings K A).run z.1 l, (rowRings K A).run z.2 l) := by
  induction l with
  | nil => exact fun _ ↦ rfl
  | cons i l ih => exact fun z ↦ ih (ringPair K i z)

theorem run_rowRings_le (A : Finset ℤ) (l : List A) : ∀ {x : ℤ → ℕ}, (∀ j, x j ≤ K) →
    ∀ j, (rowRings K A).run x l j ≤ K := by
  induction l with
  | nil => exact fun h ↦ h
  | cons i l ih => exact fun h ↦ ih (ringRow_le h i)

theorem run_rowRings_mono (A : Finset ℤ) (l : List A) : ∀ {x y : ℤ → ℕ}, x ≤ y →
    (rowRings K A).run x l ≤ (rowRings K A).run y l := by
  induction l with
  | nil => exact fun h ↦ h
  | cons i l ih => exact fun h ↦ ih (ringRow_mono h K i)

theorem continuous_ringRow (K : ℕ) (i : ℤ) : Continuous (ringRow K i) := by
  refine continuous_pi fun j ↦ ?_
  have e : (fun x : ℤ → ℕ ↦ ringRow K i x j) =
      (fun q : ℕ × ℕ × ℕ ↦ if 0 < q.2.1 ∧ q.1 < K then
        if j = i then q.1 + 1 else if j = i + 1 then q.2.1 - 1 else q.2.2 else q.2.2) ∘
        fun x : ℤ → ℕ ↦ (x i, x (i + 1), x j) := rfl
  rw [e]
  exact continuous_of_discreteTopology.comp
    ((continuous_apply i).prodMk ((continuous_apply (i + 1)).prodMk (continuous_apply j)))

theorem continuous_run_rowRings (A : Finset ℤ) (l : List A) :
    Continuous fun x : ℤ → ℕ ↦ (rowRings K A).run x l := by
  induction l with
  | nil => exact continuous_id
  | cons i l ih => exact ih.comp (continuous_ringRow K i)

/-- The rows and the numbers of crossings belong together, ring after ring. -/
theorem load_run {η : ℤ → ℕ} (A : Finset ℤ) (l : List A) : ∀ {c x : ℤ → ℕ},
    (∀ j, load η c j = x j) → ∀ j, load η ((asRings (jump K η) A fun _ ↦ 1).run c l) j =
      (rowRings K A).run x l j := by
  induction l with
  | nil => exact fun h ↦ h
  | cons i l ih => exact fun h ↦ ih (load_ring h i)

/-! ### Good readings of the clocks -/

/-- The properties of the clocks that are used. -/
structure Nice (ω : Clocks) : Prop where
  simple : Simple ω
  mem : ∀ (e : ℤ × ℕ) (k : Fin (ω e).1), (ω e).2 k ∈ Ioc (e.2 : ℝ) ((e.2 + 1 : ℕ) : ℝ)
  sparse : Sparse (RingsAt ω)

theorem ae_nice : ∀ᵐ ω ∂law, Nice ω := by
  have e1 := Growth.Line.ae_simple_rates fun _ : ℤ ↦ (1 : ℝ)
  have e2 := Growth.Line.ae_rates_mem fun _ : ℤ ↦ (1 : ℝ)
  rw [← law_eq_field] at e1 e2
  filter_upwards [e1, e2, ae_sparse] with ω g1 g2 g3
  exact ⟨g1, g2, g3⟩

/-- A measurable set of readings with these properties. -/
noncomputable def good : Set Clocks :=
  (toMeasurable law {ω | ¬ Nice ω})ᶜ

theorem measurableSet_good : MeasurableSet good :=
  (measurableSet_toMeasurable _ _).compl

theorem nice_of_good {ω : Clocks} (h : ω ∈ good) : Nice ω :=
  by_contra fun h' ↦ absurd (subset_toMeasurable law {ω | ¬ Nice ω} h') h

theorem ae_good : ∀ᵐ ω ∂law, ω ∈ good := by
  have h : law (toMeasurable law {ω | ¬ Nice ω}) = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 ae_nice
  exact (measure_eq_zero_iff_ae_notMem.1 h).mono fun _ hω ↦ hω

/-- A given time is no time of a ring. -/
theorem ae_not_ringsAt (t : ℝ≥0) : ∀ᵐ ω ∂law, ∀ i, ¬ RingsAt ω i t := by
  have hz : volume {(t : ℝ)} = 0 := measure_singleton _
  have h0 : ∀ᵐ v : ℝ, v ≠ t :=
    (measure_eq_zero_iff_ae_notMem.1 hz).mono fun v hv h ↦ hv (mem_singleton_iff.2 h)
  have h : ∀ᵐ ω ∂law, ∀ (e : ℤ × ℕ) (k : Fin (ω e).1), (ω e).2 k ≠ (t : ℝ) := by
    unfold law
    rw [ae_all_iff]
    intro e
    exact Growth.Line.ae_forall_ring _ e (Q := fun v _ ↦ v ≠ (t : ℝ))
      (measurable_fst (measurableSet_singleton (t : ℝ)).compl)
      ((ae_restrict_of_ae h0).mono fun _ hv ↦ ae_of_all _ fun _ ↦ hv)
  filter_upwards [h] with ω hω i hi
  obtain ⟨n, k, hk⟩ := hi
  exact hω (i, n) k hk

/-! ### The list of the rings of finitely many bonds -/

theorem exists_record (n N : ℕ) : ∃ L : ℝ × Bool → (ℤ × ℕ → Growth.Line.Reading) → List (bonds n),
    IsRecord (bonds n) N L :=
  Growth.Line.exists_record (r := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (bonds n) N

/-- The rings of the bonds from `-n` to `n` up to the time `t`, in the order of time. -/
noncomputable def heard (n : ℕ) (t : ℝ≥0) (ω : Clocks) : List (bonds n) :=
  (exists_record n ⌈t⌉₊).choose ((t : ℝ), true) ω

theorem measurableSet_heard (n : ℕ) (t : ℝ≥0) (l : List (bonds n)) :
    MeasurableSet {ω | heard n t ω = l} := by
  have h : Measurable fun ω : Clocks ↦ (((t : ℝ), true), ω) := measurable_prodMk_left
  exact h ((exists_record n ⌈t⌉₊).choose_spec.measurable l)

/-- **The mean over these lists is `semi`.** -/
theorem mean_heard {Ω : Type*} {n : ℕ} {R : Rings Ω (bonds n)} (hR : ∀ a, R.rate a = 1)
    {f : Ω → ℝ} (hf : R.Tame f) (t : ℝ≥0) (x : Ω) :
    ∫ ω, f (R.run x (heard n t ω)) ∂law = R.semi t f x := by
  have ht : (t : ℝ) ≤ (⌈t⌉₊ : ℕ) := by exact_mod_cast Nat.le_ceil t
  rw [law_eq_field]
  exact (exists_record n ⌈t⌉₊).choose_spec.mean (r := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    t.coe_nonneg ht hR hf x

/-! ### The rows on the line -/

/-- The row at the time `t`, if only the clocks of the bonds in `Λ` count. -/
noncomputable def rowIn (K : ℕ) (Λ : Set ℤ) (t : ℝ≥0) (x : ℤ → ℕ) (ω : Clocks) (j : ℤ) : ℕ :=
  (load x (fun i ↦ crossings K x Λ t i ω) j).toNat

theorem load_crossings_bonds {ω : Clocks} (hω : Nice ω) (n : ℕ) (t : ℝ≥0) (x : ℤ → ℕ) (j : ℤ) :
    load x (fun i ↦ crossings K x (bonds n : Set ℤ) t i ω) j =
      (rowRings K (bonds n)).run x (heard n t ω) j := by
  have h : (fun i ↦ crossings K x (bonds n : Set ℤ) t i ω) =
      (asRings (jump K x) (bonds n) fun _ ↦ 1).run (fun _ ↦ 0) (heard n t ω) :=
    funext fun i ↦ course_only_eq (u := jump K x) (x₀ := fun _ ↦ 0)
      (exists_record n ⌈t⌉₊).choose_spec hω.simple hω.mem hω.sparse (fun _ _ ↦ Iff.rfl)
      (fun _ ↦ 1) (Nat.le_ceil t) i
  have h0 : ∀ j, load x (fun _ ↦ 0) j = x j := fun j ↦ by
    simp only [load, Nat.cast_zero, add_zero, sub_zero]
  rw [h]
  exact load_run (bonds n) _ h0 j

/-- In a large box the value is the one on the line, for every rule and every start at once. -/
theorem exists_large_box {R : ℤ → ℝ≥0 → Prop} (hR : Sparse R) (t : ℝ≥0) (i : ℤ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (u : ℤ → ℕ → ℕ → ℕ → ℕ) (x₀ : ℤ → ℕ),
      course u x₀ R t i = course u x₀ (only (bonds n : Set ℤ) R) t i := by
  obtain ⟨a, ha, ha'⟩ := hR.left i t
  obtain ⟨b, hb, hb'⟩ := hR.right i t
  refine ⟨max a.natAbs b.natAbs, fun n hn u x₀ ↦
    course_congr hR (hR.only _) ha' hb' (fun j h1 h2 r _ ↦ ?_) le_rfl ha hb⟩
  have h3 : a.natAbs ≤ n := (le_max_left _ _).trans hn
  have h4 : b.natAbs ≤ n := (le_max_right _ _).trans hn
  have h5 : j ∈ bonds n := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  exact ⟨fun h ↦ ⟨Finset.mem_coe.2 h5, h⟩, fun h ↦ h.2⟩

open Classical in
/-- **The row at the time `t`**, if the start is `p.1` and the clocks show `p.2`.  For the
exceptional readings, which have probability zero, it is the start. -/
noncomputable def rowAfter (K : ℕ) (t : ℝ≥0) (p : (ℤ → ℕ) × Clocks) : ℤ → ℕ :=
  if p.2 ∈ good then rowIn K univ t p.1 p.2 else p.1

open Classical in
/-- The same with the clocks of the bonds from `-n` to `n` alone. -/
noncomputable def rowBox (K n : ℕ) (t : ℝ≥0) (p : (ℤ → ℕ) × Clocks) : ℤ → ℕ :=
  if p.2 ∈ good then (rowRings K (bonds n)).run p.1 (heard n t p.2) else p.1

theorem rowAfter_of_good {ω : Clocks} (h : ω ∈ good) (t : ℝ≥0) (x : ℤ → ℕ) :
    rowAfter K t (x, ω) = rowIn K univ t x ω := by
  unfold rowAfter
  exact if_pos h

theorem rowAfter_of_not_good {ω : Clocks} (h : ω ∉ good) (t : ℝ≥0) (x : ℤ → ℕ) :
    rowAfter K t (x, ω) = x := by
  unfold rowAfter
  exact if_neg h

theorem rowBox_of_good {ω : Clocks} (h : ω ∈ good) (n : ℕ) (t : ℝ≥0) (x : ℤ → ℕ) :
    rowBox K n t (x, ω) = (rowRings K (bonds n)).run x (heard n t ω) := by
  unfold rowBox
  exact if_pos h

theorem rowBox_of_not_good {ω : Clocks} (h : ω ∉ good) (n : ℕ) (t : ℝ≥0) (x : ℤ → ℕ) :
    rowBox K n t (x, ω) = x := by
  unfold rowBox
  exact if_neg h

/-- The crossings on the line belong to the rows in large boxes, for all starts at once. -/
theorem load_crossings_univ (K : ℕ) {ω : Clocks} (hω : Nice ω) (t : ℝ≥0) (j : ℤ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ x : ℤ → ℕ, load x (fun i ↦ crossings K x univ t i ω) j =
      (rowRings K (bonds n)).run x (heard n t ω) j := by
  obtain ⟨n₁, h1⟩ := exists_large_box hω.sparse t j
  obtain ⟨n₂, h2⟩ := exists_large_box hω.sparse t (j - 1)
  refine ⟨max n₁ n₂, fun n hn x ↦ ?_⟩
  have e1 : crossings K x univ t j ω = crossings K x (bonds n : Set ℤ) t j ω := by
    unfold crossings
    rw [only_univ]
    exact h1 n ((le_max_left _ _).trans hn) _ _
  have e2 : crossings K x univ t (j - 1) ω = crossings K x (bonds n : Set ℤ) t (j - 1) ω := by
    unfold crossings
    rw [only_univ]
    exact h2 n ((le_max_right _ _).trans hn) _ _
  rw [← load_crossings_bonds (K := K) hω n t x j]
  simp only [load, e1, e2]

/-- The number of particles at `j` is the one that belongs to the crossings. -/
theorem cast_rowAfter {ω : Clocks} (h : ω ∈ good) (t : ℝ≥0) (x : ℤ → ℕ) (j : ℤ) :
    ((rowAfter K t (x, ω) j : ℕ) : ℤ) = load x (fun i ↦ crossings K x univ t i ω) j := by
  obtain ⟨n, hn⟩ := load_crossings_univ K (nice_of_good h) t j
  rw [rowAfter_of_good h]
  unfold rowIn
  rw [hn n le_rfl x, Int.toNat_natCast]

/-- **A large box gives the same number of particles at `j` as the whole line, for all starts at
once.** -/
theorem rowAfter_eq_rowBox (K : ℕ) (t : ℝ≥0) (ω : Clocks) (j : ℤ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ x, rowAfter K t (x, ω) j = rowBox K n t (x, ω) j := by
  by_cases h : ω ∈ good
  · obtain ⟨n₀, h0⟩ := load_crossings_univ K (nice_of_good h) t j
    refine ⟨n₀, fun n hn x ↦ ?_⟩
    rw [rowAfter_of_good h, rowBox_of_good h]
    unfold rowIn
    rw [h0 n hn x, Int.toNat_natCast]
  · refine ⟨0, fun n _ x ↦ ?_⟩
    rw [rowAfter_of_not_good h, rowBox_of_not_good h]

theorem rowBox_le {x : ℤ → ℕ} (hx : ∀ j, x j ≤ K) (n : ℕ) (t : ℝ≥0) (ω : Clocks) (j : ℤ) :
    rowBox K n t (x, ω) j ≤ K := by
  by_cases h : ω ∈ good
  · rw [rowBox_of_good h]
    exact run_rowRings_le _ _ hx j
  · rw [rowBox_of_not_good h]
    exact hx j

/-- There are never more than `K` particles at a place. -/
theorem rowAfter_le {x : ℤ → ℕ} (hx : ∀ j, x j ≤ K) (t : ℝ≥0) (ω : Clocks) (j : ℤ) :
    rowAfter K t (x, ω) j ≤ K := by
  obtain ⟨n, hn⟩ := rowAfter_eq_rowBox K t ω j
  rw [hn n le_rfl]
  exact rowBox_le hx n t ω j

/-- **The same clocks keep the order of two rows.** -/
theorem rowAfter_mono {x y : ℤ → ℕ} (h : x ≤ y) (t : ℝ≥0) (ω : Clocks) :
    rowAfter K t (x, ω) ≤ rowAfter K t (y, ω) := by
  intro j
  obtain ⟨n, hn⟩ := rowAfter_eq_rowBox K t ω j
  rw [hn n le_rfl, hn n le_rfl]
  by_cases hω : ω ∈ good
  · rw [rowBox_of_good hω, rowBox_of_good hω]
    exact run_rowRings_mono _ _ h j
  · rw [rowBox_of_not_good hω, rowBox_of_not_good hω]
    exact h j

/-! ### Continuity in the start -/

theorem continuous_rowBox (K n : ℕ) (t : ℝ≥0) (ω : Clocks) :
    Continuous fun x ↦ rowBox K n t (x, ω) := by
  by_cases h : ω ∈ good
  · simp only [rowBox_of_good h]
    exact continuous_run_rowRings _ _
  · simp only [rowBox_of_not_good h]
    exact continuous_id

/-- **For given clocks the row at the time `t` depends continuously on the start.** -/
theorem continuous_rowAfter (K : ℕ) (t : ℝ≥0) (ω : Clocks) :
    Continuous fun x ↦ rowAfter K t (x, ω) := by
  refine continuous_pi fun j ↦ ?_
  obtain ⟨n, hn⟩ := rowAfter_eq_rowBox K t ω j
  have e : (fun x ↦ rowAfter K t (x, ω) j) = fun x ↦ rowBox K n t (x, ω) j :=
    funext (hn n le_rfl)
  rw [e]
  exact (continuous_apply j).comp (continuous_rowBox K n t ω)

/-- The rows in large boxes converge to the row on the line, also if the starts converge only. -/
theorem tendsto_rowBox {y : ℕ → ℤ → ℕ} {x : ℤ → ℕ} (hy : Tendsto y atTop (𝓝 x)) (K : ℕ) (t : ℝ≥0)
    (ω : Clocks) : Tendsto (fun n ↦ rowBox K n t (y n, ω)) atTop (𝓝 (rowAfter K t (x, ω))) := by
  refine tendsto_pi_nhds.2 fun j ↦ ?_
  obtain ⟨n₀, h⟩ := rowAfter_eq_rowBox K t ω j
  have h1 : Tendsto (fun n ↦ rowAfter K t (y n, ω) j) atTop (𝓝 (rowAfter K t (x, ω) j)) :=
    (((continuous_apply j).comp (continuous_rowAfter K t ω)).tendsto x).comp hy
  exact h1.congr' (eventually_atTop.2 ⟨n₀, fun n hn ↦ h n hn (y n)⟩)

/-! ### Measurability -/

/-- A function that depends on a point and on the entry of a countable list which belongs to this
point is measurable, if it is for each entry. -/
theorem measurable_of_list {S Z Y : Type*} [Countable S] [MeasurableSpace Z] [MeasurableSpace Y]
    {L : Z → S} (hL : ∀ s, MeasurableSet {z | L z = s}) {F : S → Z → Y}
    (hF : ∀ s, Measurable (F s)) : Measurable fun z ↦ F (L z) z := by
  intro B hB
  have e : (fun z ↦ F (L z) z) ⁻¹' B = ⋃ s, {z | L z = s} ∩ F s ⁻¹' B := by
    ext z
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_setOf_eq]
    constructor
    · exact fun h ↦ ⟨L z, rfl, h⟩
    · rintro ⟨s, rfl, h⟩
      exact h
  rw [e]
  exact MeasurableSet.iUnion fun s ↦ (hL s).inter (hF s hB)

theorem measurable_rowBox (K n : ℕ) (t : ℝ≥0) : Measurable (rowBox K n t) := by
  have h : Measurable fun p : (ℤ → ℕ) × Clocks ↦
      (rowRings K (bonds n)).run p.1 (heard n t p.2) :=
    measurable_of_list (L := fun p : (ℤ → ℕ) × Clocks ↦ heard n t p.2)
      (F := fun l p ↦ (rowRings K (bonds n)).run p.1 l)
      (fun l ↦ measurable_snd (measurableSet_heard n t l))
      fun l ↦ (continuous_run_rowRings (bonds n) l).measurable.comp measurable_fst
  exact Measurable.ite (p := fun p : (ℤ → ℕ) × Clocks ↦ p.2 ∈ good)
    (measurable_snd measurableSet_good) h measurable_fst

/-- **The row at the time `t` is measurable** in the start and the clocks together. -/
theorem measurable_rowAfter (K : ℕ) (t : ℝ≥0) : Measurable (rowAfter K t) := by
  refine measurable_pi_lambda _ fun j ↦ ?_
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) p ↦ rowBox K n t p j)
    (fun n ↦ (measurable_pi_apply j).comp (measurable_rowBox K n t)) ?_
  refine tendsto_pi_nhds.2 fun p ↦ ?_
  obtain ⟨n₀, h⟩ := rowAfter_eq_rowBox K t p.2 j
  exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n₀, fun n hn ↦ h n hn p.1⟩)

/-! ### Continuity in the time -/

/-- **If no clock rings at the time `t₀`, then the row is continuous in the time there.** -/
theorem tendsto_rowAfter_time {ω : Clocks} (hω : ω ∈ good) {t₀ : ℝ≥0}
    (h0 : ∀ i, ¬ RingsAt ω i t₀) (x : ℤ → ℕ) :
    Tendsto (fun t ↦ rowAfter K t (x, ω)) (𝓝 t₀) (𝓝 (rowAfter K t₀ (x, ω))) := by
  have hs := (nice_of_good hω).sparse
  have hc : ∀ i, ∀ᶠ t in 𝓝 t₀, crossings K x univ t i ω = crossings K x univ t₀ i ω := by
    intro i
    have hf := follows_crossings (K := K) (η := x) hs univ
    have e1 : ∀ᶠ t in 𝓝 t₀, ∀ r ∈ {r | r ≤ t₀ + 1 ∧ RingsAt ω i r},
        (t₀ < r → t < r) ∧ (r < t₀ → r < t) := by
      refine (eventually_all_finite (hs.finite i (t₀ + 1))).2 fun r _ ↦ Eventually.and ?_ ?_
      · by_cases h : t₀ < r
        · exact (eventually_lt_nhds h).mono fun _ h' _ ↦ h'
        · exact Eventually.of_forall fun _ h' ↦ absurd h' h
      · by_cases h : r < t₀
        · exact (eventually_gt_nhds h).mono fun _ h' _ ↦ h'
        · exact Eventually.of_forall fun _ h' ↦ absurd h' h
    have e2 : ∀ᶠ t in 𝓝 t₀, t < t₀ + 1 := eventually_lt_nhds (lt_add_one t₀)
    filter_upwards [e1, e2] with t h1 h2
    rcases le_total t₀ t with h3 | h3
    · refine hf.still i t₀ t h3 fun r a b hr ↦ ?_
      exact absurd ((h1 r ⟨b.trans h2.le, hr.2⟩).1 a) (not_lt.2 b)
    · refine (hf.still i t t₀ h3 fun r a b hr ↦ ?_).symm
      have h4 : r ≠ t₀ := fun e ↦ h0 i (e ▸ hr.2)
      have h5 : r ≤ t₀ + 1 := b.trans (le_add_of_nonneg_right zero_le_one)
      exact absurd ((h1 r ⟨h5, hr.2⟩).2 (lt_of_le_of_ne b h4)) (not_lt.2 a.le)
  refine tendsto_pi_nhds.2 fun j ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [hc j, hc (j - 1)] with t h1 h2
  rw [rowAfter_of_good hω, rowAfter_of_good hω]
  simp only [rowIn, load, h1, h2]

/-! ### Two rows -/

/-- **Both rows at the time `t`**, moved by the same clocks. -/
noncomputable def pairAfter (K : ℕ) (t : ℝ≥0) (p : ((ℤ → ℕ) × (ℤ → ℕ)) × Clocks) :
    (ℤ → ℕ) × (ℤ → ℕ) :=
  (rowAfter K t (p.1.1, p.2), rowAfter K t (p.1.2, p.2))

/-- The same with the clocks of the bonds from `-n` to `n` alone. -/
noncomputable def pairBox (K n : ℕ) (t : ℝ≥0) (p : ((ℤ → ℕ) × (ℤ → ℕ)) × Clocks) :
    (ℤ → ℕ) × (ℤ → ℕ) :=
  (rowBox K n t (p.1.1, p.2), rowBox K n t (p.1.2, p.2))

theorem measurable_pairAfter (K : ℕ) (t : ℝ≥0) : Measurable (pairAfter K t) :=
  ((measurable_rowAfter K t).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    ((measurable_rowAfter K t).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

theorem measurable_pairBox (K n : ℕ) (t : ℝ≥0) : Measurable (pairBox K n t) :=
  ((measurable_rowBox K n t).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    ((measurable_rowBox K n t).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

theorem continuous_pairAfter (K : ℕ) (t : ℝ≥0) (ω : Clocks) :
    Continuous fun z ↦ pairAfter K t (z, ω) :=
  ((continuous_rowAfter K t ω).comp continuous_fst).prodMk
    ((continuous_rowAfter K t ω).comp continuous_snd)

theorem tendsto_pairBox {y : ℕ → (ℤ → ℕ) × (ℤ → ℕ)} {z : (ℤ → ℕ) × (ℤ → ℕ)}
    (hy : Tendsto y atTop (𝓝 z)) (K : ℕ) (t : ℝ≥0) (ω : Clocks) :
    Tendsto (fun n ↦ pairBox K n t (y n, ω)) atTop (𝓝 (pairAfter K t (z, ω))) :=
  (tendsto_rowBox ((continuous_fst.tendsto z).comp hy) K t ω).prodMk_nhds
    (tendsto_rowBox ((continuous_snd.tendsto z).comp hy) K t ω)

/-- **With finitely many clocks the means are those of `Growth/Rings`.** -/
theorem mean_pairBox (n : ℕ) (t : ℝ≥0) (z : (ℤ → ℕ) × (ℤ → ℕ)) {f : (ℤ → ℕ) × (ℤ → ℕ) → ℝ} {C : ℝ}
    (hf : ∀ z, |f z| ≤ C) :
    ∫ ω, f (pairBox K n t (z, ω)) ∂law = (pairRings K (bonds n)).semi t f z := by
  rw [← mean_heard (R := pairRings K (bonds n)) (fun _ ↦ rfl) (Rings.tame_of_bounded hf) t z]
  refine integral_congr_ae (ae_good.mono fun ω h ↦ ?_)
  have e : pairBox K n t (z, ω) = (pairRings K (bonds n)).run z (heard n t ω) := by
    rw [run_pairRings]
    exact Prod.ext (rowBox_of_good h n t z.1) (rowBox_of_good h n t z.2)
  exact congrArg f e

/-! ### Limits of means -/

section Means

variable (K) (t : ℝ≥0) (f : (ℤ → ℕ) × (ℤ → ℕ) →ᵇ ℝ)

theorem abs_apply_le (z : (ℤ → ℕ) × (ℤ → ℕ)) : |f z| ≤ ‖f‖ :=
  f.norm_coe_le_norm z

theorem measurable_mean (n : ℕ) :
    StronglyMeasurable fun z ↦ ∫ ω, f (pairBox K n t (z, ω)) ∂law :=
  (f.continuous.stronglyMeasurable.comp_measurable (measurable_pairBox K n t)).integral_prod_right'

/-- The means in large boxes converge to the mean on the line, also if the starts converge only. -/
theorem tendsto_mean {y : ℕ → (ℤ → ℕ) × (ℤ → ℕ)} {z : (ℤ → ℕ) × (ℤ → ℕ)}
    (hy : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun n ↦ ∫ ω, f (pairBox K n t (y n, ω)) ∂law) atTop
      (𝓝 (∫ ω, f (pairAfter K t (z, ω)) ∂law)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖) (fun n ↦ ?_) (integrable_const _)
    (fun n ↦ ae_of_all _ fun ω ↦ f.norm_coe_le_norm _)
    (ae_of_all _ fun ω ↦ (f.continuous.tendsto _).comp (tendsto_pairBox hy K t ω))
  exact (f.continuous.stronglyMeasurable.comp_measurable
    ((measurable_pairBox K n t).comp measurable_prodMk_left)).aestronglyMeasurable

/-- The mean at the time `t` is a continuous function of the start. -/
theorem continuous_mean : Continuous fun z ↦ ∫ ω, f (pairAfter K t (z, ω)) ∂law := by
  refine continuous_of_dominated (bound := fun _ ↦ ‖f‖) (fun z ↦ ?_)
    (fun z ↦ ae_of_all _ fun ω ↦ f.norm_coe_le_norm _) (integrable_const _)
    (ae_of_all _ fun ω ↦ f.continuous.comp (continuous_pairAfter K t ω))
  exact (f.continuous.stronglyMeasurable.comp_measurable
    ((measurable_pairAfter K t).comp measurable_prodMk_left)).aestronglyMeasurable

/-- The mean is a continuous function of the time. -/
theorem continuous_mean_time (z : (ℤ → ℕ) × (ℤ → ℕ)) :
    Continuous fun t ↦ ∫ ω, f (pairAfter K t (z, ω)) ∂law := by
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
    (Eventually.of_forall fun t ↦ ?_)
    (Eventually.of_forall fun t ↦ ae_of_all _ fun ω ↦ f.norm_coe_le_norm _) (integrable_const _) ?_
  · exact (f.continuous.stronglyMeasurable.comp_measurable
      ((measurable_pairAfter K t).comp measurable_prodMk_left)).aestronglyMeasurable
  · filter_upwards [ae_not_ringsAt t₀, ae_good] with ω h1 h2
    exact (f.continuous.tendsto _).comp
      ((tendsto_rowAfter_time h2 h1 z.1).prodMk_nhds (tendsto_rowAfter_time h2 h1 z.2))

/-- With finitely many clocks the process goes on with fresh clocks. -/
theorem mean_pairBox_add (n : ℕ) (s : ℝ≥0) (z : (ℤ → ℕ) × (ℤ → ℕ)) :
    ∫ ω, f (pairBox K n (s + t) (z, ω)) ∂law =
      ∫ ω, ∫ ω', f (pairBox K n t (pairBox K n s (z, ω), ω')) ∂law ∂law := by
  have hb := abs_apply_le f
  have hb' : ∀ y, |(pairRings K (bonds n)).semi t f y| ≤ ‖f‖ :=
    Rings.abs_semi_le (nonneg_pairRings K (bonds n)) t.coe_nonneg hb
  calc ∫ ω, f (pairBox K n (s + t) (z, ω)) ∂law
      = (pairRings K (bonds n)).semi ((s + t : ℝ≥0) : ℝ) f z := mean_pairBox n (s + t) z hb
    _ = (pairRings K (bonds n)).semi s ((pairRings K (bonds n)).semi t f) z := by
        rw [NNReal.coe_add, Rings.semi_add (Rings.tame_of_bounded hb)]
    _ = ∫ ω, (pairRings K (bonds n)).semi t f (pairBox K n s (z, ω)) ∂law :=
        (mean_pairBox n s z hb').symm
    _ = ∫ ω, ∫ ω', f (pairBox K n t (pairBox K n s (z, ω), ω')) ∂law ∂law :=
        integral_congr_ae (ae_of_all _ fun ω ↦ (mean_pairBox n t _ hb).symm)

/-- **After the time `s` the process on the line goes on with fresh clocks.** -/
theorem mean_pairAfter_add (s : ℝ≥0) (z : (ℤ → ℕ) × (ℤ → ℕ)) :
    ∫ ω, f (pairAfter K (s + t) (z, ω)) ∂law =
      ∫ ω, ∫ ω', f (pairAfter K t (pairAfter K s (z, ω), ω')) ∂law ∂law := by
  have h1 := tendsto_mean K (s + t) f (tendsto_const_nhds (x := z) (f := atTop))
  simp only [mean_pairBox_add] at h1
  refine tendsto_nhds_unique h1 ?_
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖) (fun n ↦ ?_) (integrable_const _)
    (fun n ↦ ae_of_all _ fun ω ↦ abs_integral_le_of_abs_le fun ω' ↦ abs_apply_le f _)
    (ae_of_all _ fun ω ↦ tendsto_mean K t f (tendsto_pairBox tendsto_const_nhds K s ω))
  exact ((measurable_mean K t f n).comp_measurable
    ((measurable_pairBox K n s).comp measurable_prodMk_left)).aestronglyMeasurable

end Means

/-! ### The motions -/

/-- The rows with at most `K` particles at every place. -/
def atMost (K : ℕ) : Set (ℤ → ℕ) :=
  {x | ∀ j, x j ≤ K}

theorem isCompact_atMost (K : ℕ) : IsCompact (atMost K) := by
  have e : atMost K = Set.pi univ fun _ ↦ Iic K := by
    ext x
    simp only [atMost, mem_setOf_eq, mem_univ_pi, mem_Iic]
  rw [e]
  exact isCompact_univ_pi fun _ ↦ (finite_Iic K).isCompact

/-- **Two rows with the same clocks are a motion.** -/
theorem motion_pair (K : ℕ) : Motion law (atMost K ×ˢ atMost K) (pairAfter K) where
  measurable := measurable_pairAfter K
  mem t _ hz := ae_of_all _ fun ω ↦ ⟨rowAfter_le hz.1 t ω, rowAfter_le hz.2 t ω⟩
  cont t f := (continuous_mean K t f).continuousOn
  time z _ f := continuous_mean_time K f z
  add s t z _ f := mean_pairAfter_add K t f s z

/-- **One row is a motion.** -/
theorem motion_row (K : ℕ) : Motion law (atMost K) (rowAfter K) where
  measurable := measurable_rowAfter K
  mem t _ hx := ae_of_all _ fun ω ↦ rowAfter_le hx t ω
  cont t f := ((continuous_mean K t (f.compContinuous ⟨Prod.fst, continuous_fst⟩)).comp
    (continuous_id.prodMk continuous_id)).continuousOn
  time x _ f := continuous_mean_time K (f.compContinuous ⟨Prod.fst, continuous_fst⟩) (x, x)
  add s t x _ f := mean_pairAfter_add K t (f.compContinuous ⟨Prod.fst, continuous_fst⟩) s (x, x)

/-! ### All places are alike -/

/-- The clocks seen from the next bond. -/
def moveClocks (ω : Clocks) : Clocks :=
  fun e ↦ ω (e.1 + 1, e.2)

theorem measurePreserving_moveClocks : MeasurePreserving moveClocks law law := by
  refine ⟨measurable_pi_lambda _ fun e ↦ measurable_pi_apply (e.1 + 1, e.2), ?_⟩
  have inj : Function.Injective fun e : ℤ × ℕ ↦ (e.1 + 1, e.2) := fun e e' h ↦
    Prod.ext (add_right_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2
  exact Measure.map_infinitePi_infinitePi_of_inj (Ω := fun _ : ℤ × ℕ ↦ Growth.Line.Reading)
    (P := fun e : ℤ × ℕ ↦
      Growth.Line.poissonClock (volume.restrict (Ioc (e.2 : ℝ) (e.2 + 1)))) inj

theorem crossings_move {ω : Clocks} (hω : Sparse (RingsAt ω))
    (hω' : Sparse (RingsAt (moveClocks ω))) (x : ℤ → ℕ) (t : ℝ≥0) (j : ℤ) :
    crossings K x univ t (j + 1) ω = crossings K (shift x) univ t j (moveClocks ω) := by
  have h := follows_crossings (K := K) (η := x) hω univ
  have h' : Follows (jump K (shift x)) (fun _ ↦ 0) (only univ (RingsAt (moveClocks ω)))
      fun t i ↦ crossings K x univ t (i + 1) ω := by
    refine ⟨fun i ↦ h.start (i + 1), fun i s t hst hr ↦
      h.still (i + 1) s t hst fun r a b hr' ↦ hr r a b ⟨mem_univ _, hr'.2⟩, fun i t hr ↦
      (h.ring (i + 1) t ⟨mem_univ _, hr.2⟩).mono fun s hs ↦ hs.trans ?_⟩
    have e : i + 1 - 1 = i - 1 + 1 := by omega
    unfold move
    rw [e]
    rfl
  exact h'.eq_course (hω'.only univ) t j

theorem shift_rowAfter {ω : Clocks} (hω : ω ∈ good) (hω' : moveClocks ω ∈ good) (t : ℝ≥0)
    (x : ℤ → ℕ) : shift (rowAfter K t (x, ω)) = rowAfter K t (shift x, moveClocks ω) := by
  rw [rowAfter_of_good hω, rowAfter_of_good hω']
  funext j
  have h1 := (nice_of_good hω).sparse
  have h2 := (nice_of_good hω').sparse
  have e1 := crossings_move (K := K) h1 h2 x t j
  have e2 := crossings_move (K := K) h1 h2 x t (j - 1)
  have e : j - 1 + 1 = j + 1 - 1 := by omega
  rw [e] at e2
  change ((x (j + 1) : ℤ) + (crossings K x univ t (j + 1) ω : ℕ) -
      (crossings K x univ t (j + 1 - 1) ω : ℕ)).toNat =
    ((x (j + 1) : ℤ) + (crossings K (shift x) univ t j (moveClocks ω) : ℕ) -
      (crossings K (shift x) univ t (j - 1) (moveClocks ω) : ℕ)).toNat
  rw [e1, e2]

/-- **The motion of two rows looks the same from the next place.** -/
theorem integral_shift_pairAfter (K : ℕ) (t : ℝ≥0) (z : (ℤ → ℕ) × (ℤ → ℕ))
    (f : (ℤ → ℕ) × (ℤ → ℕ) →ᵇ ℝ) :
    ∫ ω, f (Prod.map shift shift (pairAfter K t (z, ω))) ∂law =
      ∫ ω, f (pairAfter K t (Prod.map shift shift z, ω)) ∂law := by
  have hm : Measurable fun ω ↦ pairAfter K t (Prod.map shift shift z, ω) :=
    (measurable_pairAfter K t).comp measurable_prodMk_left
  have h1 : ∫ ω, f (pairAfter K t (Prod.map shift shift z, ω)) ∂law =
      ∫ ω, f (pairAfter K t (Prod.map shift shift z, moveClocks ω)) ∂law := by
    have h2 := integral_map (μ := law) measurePreserving_moveClocks.measurable.aemeasurable
      (f := fun ω ↦ f (pairAfter K t (Prod.map shift shift z, ω)))
      (f.continuous.stronglyMeasurable.comp_measurable hm).aestronglyMeasurable
    rwa [measurePreserving_moveClocks.map_eq] at h2
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [ae_good, measurePreserving_moveClocks.quasiMeasurePreserving.ae ae_good]
    with ω h2 h3
  exact congrArg f (Prod.ext (shift_rowAfter h2 h3 t z.1) (shift_rowAfter h2 h3 t z.2))

/-- The motion of one row looks the same from the next place. -/
theorem integral_shift_rowAfter (K : ℕ) (t : ℝ≥0) (x : ℤ → ℕ) (f : (ℤ → ℕ) →ᵇ ℝ) :
    ∫ ω, f (shift (rowAfter K t (x, ω))) ∂law = ∫ ω, f (rowAfter K t (shift x, ω)) ∂law :=
  integral_shift_pairAfter K t (x, x) (f.compContinuous ⟨Prod.fst, continuous_fst⟩)

end GroupApproximation.KExclusion.Equilibrium
