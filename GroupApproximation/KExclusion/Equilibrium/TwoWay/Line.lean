import GroupApproximation.KExclusion.Equilibrium.Line
import GroupApproximation.KExclusion.Equilibrium.TwoWay.Boxes
import GroupApproximation.KExclusion.Equilibrium.TwoWay.Rings

/-!
# The process on the line, with jumps in both directions

Every bond has two clocks, one for each direction.  If only the clocks of the bonds from `-n` to `n`
are heard, the row at the time `t` is found by letting the particles jump ring after ring.  For
almost all readings of the clocks the number of particles at a given place is then the same for all
large `n` (`TwoWay/Boxes`), and this common value is the process on the line.

* `rowBox`, `rowAfter`: the row at the time `t`, with finitely many bonds and with all.
* `rowAfter_eq_rowBox`: at each place the two agree for all large boxes.
* `rowAfter_le`, `rowAfter_mono`, `continuous_rowAfter`, `measurable_rowAfter`: the row on the line
  has room for at most `K` particles at a place, keeps the order of two starts, and depends on the
  start continuously.
* `mean_pairBox`: the means in a box are those of the process with finitely many clocks.
* `tendsto_mean`: they converge to the means on the line.

The plan is that of `KExclusion/Equilibrium/Line`, which has one clock at each bond.  For the
readings in a set of probability zero, `good` leaves them out, nothing moves; so all statements
about single readings hold without exception.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

namespace GroupApproximation.KExclusion.Equilibrium.TwoWay

open Growth (Rings)
open Growth.Line (Simple IsRecord)

variable {K : ℕ} {p q : ℝ}

/-! ### Finitely many clocks -/

/-- Rows, with the clocks in `A`. -/
def rowRings (K : ℕ) (p q : ℝ) (A : Finset (ℤ × Bool)) : Rings (ℤ → ℕ) A where
  rate c := rate p q c
  move c := hop K c

/-- Two rows moved by the same clocks. -/
def pairRings (K : ℕ) (p q : ℝ) (A : Finset (ℤ × Bool)) :
    Rings ((ℤ → ℕ) × (ℤ → ℕ)) A where
  rate c := rate p q c
  move c := hopPair K c

theorem rate_nonneg (hp : 0 ≤ p) (hq : 0 ≤ q) (c : ℤ × Bool) : 0 ≤ rate p q c := by
  unfold rate
  split_ifs
  · exact hp
  · exact hq

theorem touchesBond_hop (K : ℕ) : TouchesBond (hop K) where
  away _ _ _ _ h h' := hop_of_ne h h'
  congr _ _ _ _ _ h h' hl := hop_congr h h' hl

theorem run_rowRings_le (A : Finset (ℤ × Bool)) (l : List A) : ∀ {x : ℤ → ℕ},
    (∀ j, x j ≤ K) → ∀ j, (rowRings K p q A).run x l j ≤ K := by
  induction l with
  | nil => exact fun h ↦ h
  | cons c l ih => exact fun h ↦ ih (hop_le h c)

theorem run_rowRings_mono (A : Finset (ℤ × Bool)) (l : List A) : ∀ {x y : ℤ → ℕ},
    x ≤ y → (rowRings K p q A).run x l ≤ (rowRings K p q A).run y l := by
  induction l with
  | nil => exact fun h ↦ h
  | cons c l ih => exact fun h ↦ ih (hop_mono h K c)

theorem continuous_hop (K : ℕ) (c : ℤ × Bool) : Continuous (hop K c) := by
  obtain ⟨i, _ | _⟩ := c
  · have h : hop K (i, false) = ringRow K i := funext (hop_false K i)
    rw [h]
    exact continuous_ringRow K i
  · refine continuous_pi fun j ↦ ?_
    have e : (fun x : ℤ → ℕ ↦ hop K (i, true) x j) =
        (fun v : ℕ × ℕ × ℕ ↦ if 0 < v.1 ∧ v.2.1 < K then
          if j = i + 1 then v.2.1 + 1 else if j = i then v.1 - 1 else v.2.2 else v.2.2) ∘
          fun x : ℤ → ℕ ↦ (x i, x (i + 1), x j) :=
      funext fun x ↦ congrFun (hop_true K i x) j
    rw [e]
    exact continuous_of_discreteTopology.comp
      ((continuous_apply i).prodMk ((continuous_apply (i + 1)).prodMk (continuous_apply j)))

theorem continuous_run_rowRings (A : Finset (ℤ × Bool)) (l : List A) :
    Continuous fun x : ℤ → ℕ ↦ (rowRings K p q A).run x l := by
  induction l with
  | nil => exact continuous_id
  | cons c l ih => exact ih.comp (continuous_hop K c)

theorem run_pairRings (A : Finset (ℤ × Bool)) (l : List A) : ∀ z : (ℤ → ℕ) × (ℤ → ℕ),
    (pairRings K p q A).run z l =
      ((rowRings K p q A).run z.1 l, (rowRings K p q A).run z.2 l) := by
  induction l with
  | nil => exact fun _ ↦ rfl
  | cons c l ih => exact fun z ↦ ih (hopPair K c z)

/-! ### The rings that are heard -/

theorem exists_heard (A : Finset (ℤ × Bool)) (N : ℕ) :
    ∃ L : ℝ × Bool → Readings → List A, IsRecord A N L :=
  Growth.Line.exists_record (r := fun _ ↦ 0) (fun _ ↦ le_rfl) A N

/-- The clocks in `A` that have rung up to a moment before `N`, in their order. -/
noncomputable def heard (A : Finset (ℤ × Bool)) (N : ℕ) : ℝ × Bool → Readings → List A :=
  (exists_heard A N).choose

theorem isRecord_heard (A : Finset (ℤ × Bool)) (N : ℕ) : IsRecord A N (heard A N) :=
  (exists_heard A N).choose_spec

/-! ### Good readings -/

/-- No two rings at one time, and silent bonds on both sides of every place, for every time. -/
def IsGood (ω : Readings) : Prop :=
  Simple ω ∧ ∀ (N : ℕ) (m : ℤ), (∃ i, i < m ∧ Silent ω N i) ∧ ∃ i, m < i ∧ Silent ω N i

theorem ae_isGood (p q : ℝ) : ∀ᵐ ω ∂law p q, IsGood ω := by
  filter_upwards [Growth.Line.ae_simple_rates (rate p q), ae_silent p q] with ω h₁ h₂
  exact ⟨h₁, h₂⟩

/-- A measurable set of good readings that has probability one. -/
noncomputable def good (p q : ℝ) : Set Readings :=
  (toMeasurable (law p q) {ω | ¬ IsGood ω})ᶜ

theorem measurableSet_good (p q : ℝ) : MeasurableSet (good p q) :=
  (measurableSet_toMeasurable _ _).compl

theorem isGood_of_mem {ω : Readings} (hω : ω ∈ good p q) : IsGood ω := by
  by_contra h
  exact hω (subset_toMeasurable (law p q) {ω | ¬ IsGood ω} h)

theorem ae_good (p q : ℝ) : ∀ᵐ ω ∂law p q, ω ∈ good p q := by
  have h : law p q (toMeasurable (law p q) {ω | ¬ IsGood ω}) = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 (ae_isGood p q)
  exact (measure_eq_zero_iff_ae_notMem.1 h).mono fun _ hω ↦ hω

/-! ### The row in a box -/

open scoped Classical in
/-- The row at the time `t`, if only the clocks of the bonds from `-n` to `n` are heard. -/
noncomputable def rowBox (K : ℕ) (p q : ℝ) (n : ℕ) (t : ℝ≥0) (z : (ℤ → ℕ) × Readings) : ℤ → ℕ :=
  if z.2 ∈ good p q then
    (rowRings K p q (box n)).run z.1 (heard (box n) ⌈(t : ℝ)⌉₊ ((t : ℝ), true) z.2)
  else z.1

theorem rowBox_of_good {ω : Readings} (hω : ω ∈ good p q) (n : ℕ) (t : ℝ≥0) (x : ℤ → ℕ) :
    rowBox K p q n t (x, ω) =
      (rowRings K p q (box n)).run x (heard (box n) ⌈(t : ℝ)⌉₊ ((t : ℝ), true) ω) :=
  if_pos hω

theorem rowBox_of_bad {ω : Readings} (hω : ω ∉ good p q) (n : ℕ) (t : ℝ≥0) (x : ℤ → ℕ) :
    rowBox K p q n t (x, ω) = x :=
  if_neg hω

theorem rowBox_le {x : ℤ → ℕ} (h : ∀ j, x j ≤ K) (n : ℕ) (t : ℝ≥0) (ω : Readings) (j : ℤ) :
    rowBox K p q n t (x, ω) j ≤ K := by
  by_cases hω : ω ∈ good p q
  · rw [rowBox_of_good hω]
    exact run_rowRings_le _ _ h j
  · rw [rowBox_of_bad hω]
    exact h j

theorem rowBox_mono {x y : ℤ → ℕ} (h : x ≤ y) (n : ℕ) (t : ℝ≥0) (ω : Readings) :
    rowBox K p q n t (x, ω) ≤ rowBox K p q n t (y, ω) := by
  by_cases hω : ω ∈ good p q
  · rw [rowBox_of_good hω, rowBox_of_good hω]
    exact run_rowRings_mono _ _ h
  · rw [rowBox_of_bad hω, rowBox_of_bad hω]
    exact h

theorem continuous_rowBox (K : ℕ) (p q : ℝ) (n : ℕ) (t : ℝ≥0) (ω : Readings) :
    Continuous fun x ↦ rowBox K p q n t (x, ω) := by
  by_cases hω : ω ∈ good p q
  · simp only [rowBox_of_good hω]
    exact continuous_run_rowRings _ _
  · simp only [rowBox_of_bad hω]
    exact continuous_id

theorem measurable_rowBox (K : ℕ) (p q : ℝ) (n : ℕ) (t : ℝ≥0) :
    Measurable (rowBox K p q n t) := by
  classical
  refine Measurable.ite (measurable_snd (measurableSet_good p q)) ?_ measurable_fst
  exact measurable_of_list
    (L := fun z : (ℤ → ℕ) × Readings ↦ heard (box n) ⌈(t : ℝ)⌉₊ ((t : ℝ), true) z.2)
    (F := fun l z ↦ (rowRings K p q (box n)).run z.1 l)
    (fun l ↦ measurable_snd ((isRecord_heard (box n) ⌈(t : ℝ)⌉₊).measurableSet_eq t l))
    fun l ↦ (continuous_run_rowRings (box n) l).measurable.comp measurable_fst

/-! ### The row on the line -/

/-- At each place all large boxes give the same number of particles, whatever the start. -/
theorem exists_size (K : ℕ) (p q : ℝ) (t : ℝ≥0) (ω : Readings) (j : ℤ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ x : ℤ → ℕ,
      rowBox K p q n t (x, ω) j = rowBox K p q n₀ t (x, ω) j := by
  by_cases hω : ω ∈ good p q
  · obtain ⟨n₀, h⟩ := exists_box (touchesBond_hop K) (R := fun n ↦ rowRings K p q (box n))
      (fun _ _ _ ↦ rfl) (L := fun n ↦ heard (box n) ⌈(t : ℝ)⌉₊)
      (fun n ↦ isRecord_heard (box n) ⌈(t : ℝ)⌉₊) (isGood_of_mem hω).1
      ((isGood_of_mem hω).2 ⌈(t : ℝ)⌉₊ j)
    refine ⟨n₀, fun n hn x ↦ ?_⟩
    rw [rowBox_of_good hω, rowBox_of_good hω]
    exact h n hn x _
  · refine ⟨0, fun n _ x ↦ ?_⟩
    rw [rowBox_of_bad hω, rowBox_of_bad hω]

/-- **The row on the line at the time `t`**, for the start `z.1` and the readings `z.2`: at each
place the number of particles that all large boxes give. -/
noncomputable def rowAfter (K : ℕ) (p q : ℝ) (t : ℝ≥0) (z : (ℤ → ℕ) × Readings) (j : ℤ) : ℕ :=
  rowBox K p q (exists_size K p q t z.2 j).choose t z j

/-- **At each place the row on the line is the one in every large box.** -/
theorem rowAfter_eq_rowBox (K : ℕ) (p q : ℝ) (t : ℝ≥0) (ω : Readings) (j : ℤ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ x : ℤ → ℕ,
      rowAfter K p q t (x, ω) j = rowBox K p q n t (x, ω) j :=
  ⟨(exists_size K p q t ω j).choose, fun n hn x ↦
    ((exists_size K p q t ω j).choose_spec n hn x).symm⟩

/-- There are never more than `K` particles at a place. -/
theorem rowAfter_le {x : ℤ → ℕ} (h : ∀ j, x j ≤ K) (t : ℝ≥0) (ω : Readings) (j : ℤ) :
    rowAfter K p q t (x, ω) j ≤ K :=
  rowBox_le h _ t ω j

/-- **The process keeps the order of two starts.** -/
theorem rowAfter_mono {x y : ℤ → ℕ} (h : x ≤ y) (t : ℝ≥0) (ω : Readings) :
    rowAfter K p q t (x, ω) ≤ rowAfter K p q t (y, ω) :=
  fun j ↦ rowBox_mono h _ t ω j

theorem continuous_rowAfter (K : ℕ) (p q : ℝ) (t : ℝ≥0) (ω : Readings) :
    Continuous fun x ↦ rowAfter K p q t (x, ω) := by
  refine continuous_pi fun j ↦ ?_
  obtain ⟨n, hn⟩ := rowAfter_eq_rowBox K p q t ω j
  have e : (fun x ↦ rowAfter K p q t (x, ω) j) = fun x ↦ rowBox K p q n t (x, ω) j :=
    funext (hn n le_rfl)
  rw [e]
  exact (continuous_apply j).comp (continuous_rowBox K p q n t ω)

/-- The rows in large boxes converge to the row on the line, also if the starts converge only. -/
theorem tendsto_rowBox {y : ℕ → ℤ → ℕ} {x : ℤ → ℕ} (hy : Tendsto y atTop (𝓝 x)) (K : ℕ)
    (p q : ℝ) (t : ℝ≥0) (ω : Readings) :
    Tendsto (fun n ↦ rowBox K p q n t (y n, ω)) atTop (𝓝 (rowAfter K p q t (x, ω))) := by
  refine tendsto_pi_nhds.2 fun j ↦ ?_
  obtain ⟨n₀, h⟩ := rowAfter_eq_rowBox K p q t ω j
  have h₁ : Tendsto (fun n ↦ rowAfter K p q t (y n, ω) j) atTop
      (𝓝 (rowAfter K p q t (x, ω) j)) :=
    (((continuous_apply j).comp (continuous_rowAfter K p q t ω)).tendsto x).comp hy
  refine h₁.congr' ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  exact h n hn (y n)

theorem measurable_rowAfter (K : ℕ) (p q : ℝ) (t : ℝ≥0) : Measurable (rowAfter K p q t) := by
  refine measurable_pi_iff.2 fun j ↦ ?_
  refine measurable_of_tendsto_metrizable (f := fun n z ↦ rowBox K p q n t z j)
    (fun n ↦ (measurable_pi_apply j).comp (measurable_rowBox K p q n t))
    (tendsto_pi_nhds.2 fun z ↦ ?_)
  exact tendsto_pi_nhds.1 (tendsto_rowBox tendsto_const_nhds K p q t z.2) j

/-! ### Two rows -/

/-- **Both rows at the time `t`**, moved by the same clocks. -/
noncomputable def pairAfter (K : ℕ) (p q : ℝ) (t : ℝ≥0)
    (z : ((ℤ → ℕ) × (ℤ → ℕ)) × Readings) : (ℤ → ℕ) × (ℤ → ℕ) :=
  (rowAfter K p q t (z.1.1, z.2), rowAfter K p q t (z.1.2, z.2))

/-- The same with the clocks of the bonds from `-n` to `n` alone. -/
noncomputable def pairBox (K : ℕ) (p q : ℝ) (n : ℕ) (t : ℝ≥0)
    (z : ((ℤ → ℕ) × (ℤ → ℕ)) × Readings) : (ℤ → ℕ) × (ℤ → ℕ) :=
  (rowBox K p q n t (z.1.1, z.2), rowBox K p q n t (z.1.2, z.2))

theorem pairBox_of_good {ω : Readings} (hω : ω ∈ good p q) (n : ℕ) (t : ℝ≥0)
    (z : (ℤ → ℕ) × (ℤ → ℕ)) :
    pairBox K p q n t (z, ω) =
      (pairRings K p q (box n)).run z (heard (box n) ⌈(t : ℝ)⌉₊ ((t : ℝ), true) ω) := by
  rw [run_pairRings]
  exact Prod.ext (rowBox_of_good hω n t z.1) (rowBox_of_good hω n t z.2)

theorem measurable_pairAfter (K : ℕ) (p q : ℝ) (t : ℝ≥0) : Measurable (pairAfter K p q t) :=
  ((measurable_rowAfter K p q t).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    ((measurable_rowAfter K p q t).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

theorem measurable_pairBox (K : ℕ) (p q : ℝ) (n : ℕ) (t : ℝ≥0) :
    Measurable (pairBox K p q n t) :=
  ((measurable_rowBox K p q n t).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    ((measurable_rowBox K p q n t).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

theorem continuous_pairAfter (K : ℕ) (p q : ℝ) (t : ℝ≥0) (ω : Readings) :
    Continuous fun z ↦ pairAfter K p q t (z, ω) :=
  ((continuous_rowAfter K p q t ω).comp continuous_fst).prodMk
    ((continuous_rowAfter K p q t ω).comp continuous_snd)

theorem tendsto_pairBox {y : ℕ → (ℤ → ℕ) × (ℤ → ℕ)} {z : (ℤ → ℕ) × (ℤ → ℕ)}
    (hy : Tendsto y atTop (𝓝 z)) (K : ℕ) (p q : ℝ) (t : ℝ≥0) (ω : Readings) :
    Tendsto (fun n ↦ pairBox K p q n t (y n, ω)) atTop (𝓝 (pairAfter K p q t (z, ω))) :=
  (tendsto_rowBox ((continuous_fst.tendsto z).comp hy) K p q t ω).prodMk_nhds
    (tendsto_rowBox ((continuous_snd.tendsto z).comp hy) K p q t ω)

/-! ### Means -/

/-- **The means in a box are those of the process with finitely many clocks.** -/
theorem mean_pairBox (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) (t : ℝ≥0) (z : (ℤ → ℕ) × (ℤ → ℕ))
    {f : (ℤ → ℕ) × (ℤ → ℕ) → ℝ} {C : ℝ} (hf : ∀ z, |f z| ≤ C) :
    ∫ ω, f (pairBox K p q n t (z, ω)) ∂law p q = (pairRings K p q (box n)).semi t f z := by
  have h : ∫ ω, f (pairBox K p q n t (z, ω)) ∂law p q =
      ∫ ω, f ((pairRings K p q (box n)).run z
        (heard (box n) ⌈(t : ℝ)⌉₊ ((t : ℝ), true) ω)) ∂law p q := by
    refine integral_congr_ae ((ae_good p q).mono fun ω hω ↦ ?_)
    exact congrArg f (pairBox_of_good hω n t z)
  rw [h]
  exact (isRecord_heard (box n) ⌈(t : ℝ)⌉₊).mean (rate_nonneg hp hq) t.coe_nonneg (Nat.le_ceil _)
    (fun _ ↦ rfl) (Rings.tame_of_bounded hf) z

/-- **The means in large boxes converge to the mean on the line**, also if the starts converge
only. -/
theorem tendsto_mean (K : ℕ) (p q : ℝ) (t : ℝ≥0) (f : (ℤ → ℕ) × (ℤ → ℕ) →ᵇ ℝ)
    {y : ℕ → (ℤ → ℕ) × (ℤ → ℕ)} {z : (ℤ → ℕ) × (ℤ → ℕ)} (hy : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun n ↦ ∫ ω, f (pairBox K p q n t (y n, ω)) ∂law p q) atTop
      (𝓝 (∫ ω, f (pairAfter K p q t (z, ω)) ∂law p q)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖) (fun n ↦ ?_) (integrable_const _)
    (fun n ↦ ae_of_all _ fun ω ↦ f.norm_coe_le_norm _)
    (ae_of_all _ fun ω ↦ (f.continuous.tendsto _).comp (tendsto_pairBox hy K p q t ω))
  exact (f.continuous.stronglyMeasurable.comp_measurable
    ((measurable_pairBox K p q n t).comp measurable_prodMk_left)).aestronglyMeasurable

/-- The mean at the time `t` is a continuous function of the start. -/
theorem continuous_mean (K : ℕ) (p q : ℝ) (t : ℝ≥0) (f : (ℤ → ℕ) × (ℤ → ℕ) →ᵇ ℝ) :
    Continuous fun z ↦ ∫ ω, f (pairAfter K p q t (z, ω)) ∂law p q := by
  refine continuous_of_dominated (bound := fun _ ↦ ‖f‖) (fun z ↦ ?_)
    (fun z ↦ ae_of_all _ fun ω ↦ f.norm_coe_le_norm _) (integrable_const _)
    (ae_of_all _ fun ω ↦ f.continuous.comp (continuous_pairAfter K p q t ω))
  exact (f.continuous.stronglyMeasurable.comp_measurable
    ((measurable_pairAfter K p q t).comp measurable_prodMk_left)).aestronglyMeasurable

end GroupApproximation.KExclusion.Equilibrium.TwoWay
