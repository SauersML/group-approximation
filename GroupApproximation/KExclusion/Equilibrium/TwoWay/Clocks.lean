import GroupApproximation.KExclusion.Equilibrium.TwoWay.Line
import GroupApproximation.KExclusion.Equilibrium.TwoWay.Statement

/-!
# The process on the line is the limit of those with finitely many bonds

`Both.clocks` names a clock by a bond of a finite set and a direction, `rowRings` by an element of a
finite set of pairs.  For the bonds from `-n` to `n` these are the same clocks under two names, and
the means agree (`semi_rowRings`).

* `mean_rowBox`: the mean of a bounded function of the row in a box is the one of the process with
  finitely many clocks.
* `limitExists`: for each start with at most `K` particles at every place, the means of a function
  of finitely many places converge as the boxes grow.  The limit is the mean on the line.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped NNReal Topology

namespace GroupApproximation.KExclusion.Equilibrium.TwoWay

open Growth (Rings)

variable {K : ℕ} {p q : ℝ}

/-! ### Two names for the same clocks -/

/-- A clock in the box is a bond together with a direction. -/
def boxLabels (n : ℕ) : box n ≃ Finset.Icc (-(n : ℤ)) n × Bool where
  toFun c := (⟨c.1.1, Finset.mem_Icc.2 (mem_box.1 c.2)⟩, c.1.2)
  invFun c := ⟨(c.1.1, c.2), mem_box.2 (Finset.mem_Icc.1 c.1.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem run_boxLabels (K : ℕ) (p q : ℝ) (n : ℕ) (l : List (box n)) (x : ℤ → ℕ) :
    (Both.clocks K p q (Finset.Icc (-(n : ℤ)) n)).run x (l.map (boxLabels n)) =
      (rowRings K p q (box n)).run x l := by
  induction l generalizing x with
  | nil => rfl
  | cons c l ih => exact ih (hop K c x)

theorem weight_boxLabels (K : ℕ) (p q : ℝ) (n : ℕ) (t : ℝ) (l : List (box n)) :
    (Both.clocks K p q (Finset.Icc (-(n : ℤ)) n)).weight t (l.map (boxLabels n)) =
      (rowRings K p q (box n)).weight t l := by
  have h1 : (rowRings K p q (box n)).total =
      (Both.clocks K p q (Finset.Icc (-(n : ℤ)) n)).total :=
    Equiv.sum_comp (boxLabels n) (Both.clocks K p q (Finset.Icc (-(n : ℤ)) n)).rate
  have h2 : (l.map (boxLabels n)).map (Both.clocks K p q (Finset.Icc (-(n : ℤ)) n)).rate =
      l.map (rowRings K p q (box n)).rate := by
    rw [List.map_map]
    exact List.map_congr_left fun _ _ ↦ rfl
  rw [Rings.weight, Rings.weight, List.length_map, h1, h2]

/-- **The means don't depend on how the clocks are named.** -/
theorem semi_rowRings (K : ℕ) (p q : ℝ) (n : ℕ) (t : ℝ) (f : (ℤ → ℕ) → ℝ) (x : ℤ → ℕ) :
    (rowRings K p q (box n)).semi t f x =
      (Both.clocks K p q (Finset.Icc (-(n : ℤ)) n)).semi t f x := by
  have h1 := (Equiv.listEquivOfEquiv (boxLabels n)).tsum_eq fun l ↦
    (Both.clocks K p q (Finset.Icc (-(n : ℤ)) n)).weight t l *
      f ((Both.clocks K p q (Finset.Icc (-(n : ℤ)) n)).run x l)
  unfold Rings.semi
  rw [← h1]
  refine tsum_congr fun l ↦ ?_
  change _ = (Both.clocks K p q (Finset.Icc (-(n : ℤ)) n)).weight t (l.map (boxLabels n)) *
    f ((Both.clocks K p q (Finset.Icc (-(n : ℤ)) n)).run x (l.map (boxLabels n)))
  rw [run_boxLabels, weight_boxLabels]

/-! ### The limit -/

/-- The mean of a bounded function of the row in a box. -/
theorem mean_rowBox (hp : 0 ≤ p) (hq : 0 ≤ q) {f : (ℤ → ℕ) → ℝ} {C : ℝ} (hf : ∀ y, |f y| ≤ C)
    (n : ℕ) (t : ℝ≥0) (x : ℤ → ℕ) :
    ∫ ω, f (rowBox K p q n t (x, ω)) ∂law p q = (rowRings K p q (box n)).semi t f x := by
  have h : ∫ ω, f (rowBox K p q n t (x, ω)) ∂law p q =
      ∫ ω, f ((rowRings K p q (box n)).run x
        (heard (box n) ⌈(t : ℝ)⌉₊ ((t : ℝ), true) ω)) ∂law p q :=
    integral_congr_ae ((ae_good p q).mono fun ω hω ↦ congrArg f (rowBox_of_good hω n t x))
  have e := (isRecord_heard (box n) ⌈(t : ℝ)⌉₊).mean (R := rowRings K p q (box n)) (f := f)
    (rate_nonneg hp hq) t.coe_nonneg (Nat.le_ceil _) (fun _ ↦ rfl) (Rings.tame_of_bounded hf) x
  rw [h]
  exact e

/-- On the rows with at most `K` particles at every place, a function of finitely many places agrees
with one that is bounded and continuous on all rows. -/
theorem exists_bounded (K : ℕ) {a b : ℤ} {f : (ℤ → ℕ) → ℝ} (hf : LooksAt a b f) :
    ∃ (g : (ℤ → ℕ) → ℝ) (C : ℝ), Continuous g ∧ (∀ y, |g y| ≤ C) ∧
      ∀ y : ℤ → ℕ, (∀ i, y i ≤ K) → f y = g y := by
  let F : (Finset.Icc a b → Fin (K + 1)) → ℝ := fun u ↦
    f fun i ↦ if h : i ∈ Finset.Icc a b then (u ⟨i, h⟩ : ℕ) else 0
  let cut : ℕ → Fin (K + 1) := fun m ↦ ⟨min m K, by omega⟩
  obtain ⟨C, hC⟩ := (Set.finite_range fun u ↦ |F u|).bddAbove
  refine ⟨fun y ↦ F fun i ↦ cut (y i), C, ?_, fun y ↦ hC ⟨fun i ↦ cut (y i), rfl⟩,
    fun y hy ↦ ?_⟩
  · have hc : Continuous fun (y : ℤ → ℕ) (i : Finset.Icc a b) ↦ cut (y i) := by
      refine continuous_pi fun i ↦ ?_
      have h : Continuous fun y : ℤ → ℕ ↦ y i := continuous_apply (i : ℤ)
      exact (continuous_of_discreteTopology (f := cut)).comp h
    exact (continuous_of_discreteTopology (f := F)).comp hc
  · refine hf _ _ fun i hi ↦ ?_
    have hm : i ∈ Finset.Icc a b := Finset.mem_Icc.2 hi
    change y i = if h : i ∈ Finset.Icc a b then ((cut (y i) : Fin (K + 1)) : ℕ) else 0
    rw [dif_pos hm]
    exact (min_eq_left (hy i)).symm

/-- **The process on the line exists**, as the limit of those with finitely many bonds. -/
theorem limitExists : LimitExists := by
  intro K p q hp hq η hη t ht a b f hf
  obtain ⟨g, C, hg, hC, hfg⟩ := exists_bounded K hf
  lift t to ℝ≥0 using ht
  have h1 : ∀ n : ℕ, (Both.clocks K p q (Finset.Icc (-(n : ℤ)) n)).semi t f η =
      ∫ ω, g (rowBox K p q n t (η, ω)) ∂law p q := fun n ↦ by
    rw [mean_rowBox hp hq hC n t η, ← semi_rowRings]
    unfold Rings.semi
    refine tsum_congr fun l ↦ ?_
    rw [hfg _ (run_rowRings_le _ _ hη)]
  refine ⟨∫ ω, g (rowAfter K p q t (η, ω)) ∂law p q, ?_⟩
  simp only [h1]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun n ↦ ?_) (integrable_const _)
    (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · exact (hg.measurable.comp
      ((measurable_rowBox K p q n t).comp measurable_prodMk_left)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact hC _
  · exact (hg.tendsto _).comp (tendsto_rowBox tendsto_const_nhds K p q t ω)

end GroupApproximation.KExclusion.Equilibrium.TwoWay
