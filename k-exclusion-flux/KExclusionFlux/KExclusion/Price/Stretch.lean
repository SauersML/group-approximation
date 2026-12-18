/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.Clocks
public import KExclusionFlux.KExclusion.Price.Strand
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Tactic.FieldSimp

/-!
# Slow clocks give the way more time

Let all clocks have the rate one, and let `A` be a region of clocks.  Now take clocks that have the
rate `g u / D` in the unit of time number `u`, for whole numbers `g u` and `D`.  If a unit of the
old time corresponds to `D` small steps, then the unit `u` of the new time corresponds to `g u` of
them.  So the old time `n` and the new time `n'` are the same if `g 0 + ... + g (n' - 1) = n * D`.
Let `A'` be a region that has all places of `A` at the corresponding times.

`measure_cost_lt_le`: that a way in `A` from `x` to `y` in the time `n` costs less than `s` is at
most as likely as that a way in `A'` from `x` to `y` in the time `n'` costs less than `s`, if the
clocks are the slow ones.

*Proof.*  Cut each small step into `R` cells.  In both pictures the numbers of rings in the cells
are independent Poisson variables with the mean `1 / (D * R)` (`map_cells`), and the price of a
strand depends on these numbers and the order of the cells only.  For large `R` a way can be
replaced by a strand.
-/

@[expose] public section

set_option autoImplicit false

open Finset (range)
open MeasureTheory
open scoped ENNReal NNReal Nat

namespace KExclusionFlux.KExclusion.Price

open Growth.Line (Reading field measurableSet_rings)

/-! ### Which cell -/

open Classical in
/-- The number of the cell of the time `t`, if the unit of time is cut into `n` cells; all times
outside the unit have the number `m`. -/
noncomputable def colour (n m : ℕ) (t : ℝ) : Fin (m + 1) :=
  if t ∈ Set.Ioc (0 : ℝ) 1 then ⟨min (⌈t * n⌉₊ - 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩
  else Fin.last m

theorem measurable_colour (n m : ℕ) : Measurable (colour n m) := by
  have h1 : Measurable fun k : ℕ ↦
      (⟨min (k - 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m + 1)) :=
    measurable_from_top
  have h2 : Measurable fun t : ℝ ↦ ⌈t * n⌉₊ :=
    Nat.measurable_ceil.comp (measurable_id.mul_const _)
  exact Measurable.ite measurableSet_Ioc (h1.comp h2) measurable_const

theorem cell_subset {n j : ℕ} (hj : j < n) :
    Set.Ioc ((j : ℝ) / n) (((j : ℝ) + 1) / n) ⊆ Set.Ioc 0 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.zero_lt_of_lt hj)
  have h1 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  exact Set.Ioc_subset_Ioc (div_nonneg (Nat.cast_nonneg j) hn.le) ((div_le_one hn).2 h1)

theorem colour_eq_iff {n m j : ℕ} (hnm : n ≤ m) (hj : j < n) (t : ℝ) :
    colour n m t = ⟨j, Nat.lt_succ_of_lt (hj.trans_le hnm)⟩ ↔
      t ∈ Set.Ioc ((j : ℝ) / n) (((j : ℝ) + 1) / n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.zero_lt_of_lt hj)
  by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
  · have h1 : colour n m t = ⟨min (⌈t * n⌉₊ - 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ :=
      if_pos ht
    have h2 : 0 < ⌈t * n⌉₊ := Nat.ceil_pos.2 (mul_pos ht.1 hn)
    have h3 : min (⌈t * n⌉₊ - 1) m = j ↔ ⌈t * n⌉₊ = j + 1 := by omega
    rw [h1, Fin.mk.injEq, h3, Nat.ceil_eq_iff (Nat.add_one_ne_zero j), Nat.add_sub_cancel,
      Nat.cast_add_one, Set.mem_Ioc, div_lt_iff₀ hn, le_div_iff₀ hn]
  · have h1 : colour n m t = Fin.last m := if_neg ht
    rw [h1]
    refine ⟨fun h ↦ ?_, fun h ↦ absurd (cell_subset hj h) ht⟩
    have h2 : m = j := congrArg Fin.val h
    omega

theorem counts_colour {n m j : ℕ} (hnm : n ≤ m) (hj : j < n) (r : Reading) :
    counts (colour n m) r ⟨j, Nat.lt_succ_of_lt (hj.trans_le hnm)⟩ =
      rings r ((j : ℝ) / n) (((j : ℝ) + 1) / n) := by
  unfold counts rings
  congr 1
  ext i
  rw [Finset.mem_filter, Finset.mem_filter]
  exact and_congr_right fun _ ↦ colour_eq_iff hnm hj (r.2 i)

theorem measurable_number_rings (s t : ℝ) : Measurable fun r : Reading ↦ rings r s t := by
  intro B hB
  refine measurableSet_rings.2 fun k ↦ ?_
  have e : (fun g : Fin k → ℝ ↦ rings ⟨k, g⟩ s t) =
      fun g ↦ ∑ j : Fin k, if s < g j ∧ g j ≤ t then 1 else 0 :=
    funext fun g ↦ Finset.card_filter _ _
  have h : Measurable fun g : Fin k → ℝ ↦ rings ⟨k, g⟩ s t := by
    rw [e]
    refine Finset.measurable_fun_sum _ fun j _ ↦ Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt measurable_const (measurable_pi_apply j)).inter
      (measurableSet_le (measurable_pi_apply j) measurable_const)
  exact h hB

theorem measurable_cells (N : ℕ → ℕ) : Measurable (cells N) :=
  measurable_pi_iff.2 fun p ↦
    (measurable_number_rings _ _).comp (measurable_pi_apply (p.1, (locate N p.2).1))

/-! ### The law of the cells -/

/-- The intensities of clocks with the rate `g u / D` in the unit of time number `u`. -/
noncomputable def gear (g : ℕ → ℕ) (D : ℕ) (e : ℤ × ℕ) : Measure ℝ :=
  ((g e.2 : ℝ≥0) / D) • volume.restrict (Set.Ioc (0 : ℝ) 1)

instance isFiniteMeasure_gear (g : ℕ → ℕ) (D : ℕ) (e : ℤ × ℕ) : IsFiniteMeasure (gear g D e) := by
  unfold gear
  infer_instance

theorem gear_const {D : ℕ} (hD : 0 < D) :
    gear (fun _ ↦ D) D = fun _ ↦ volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  funext e
  unfold gear
  rw [div_self (Nat.cast_ne_zero.2 hD.ne'), one_smul]

/-- The mean number of rings in a cell. -/
theorem gear_colour {g : ℕ → ℕ} {D R m : ℕ} (e : ℤ × ℕ)
    (hm : g e.2 * R ≤ m) {j : ℕ} (hj : j < g e.2 * R) :
    (gear g D e (colour (g e.2 * R) m ⁻¹' {⟨j, Nat.lt_succ_of_lt (hj.trans_le hm)⟩})).toNNReal =
      1 / (D * R) := by
  have h1 : colour (g e.2 * R) m ⁻¹' {⟨j, Nat.lt_succ_of_lt (hj.trans_le hm)⟩} =
      Set.Ioc ((j : ℝ) / (g e.2 * R : ℕ)) (((j : ℝ) + 1) / (g e.2 * R : ℕ)) :=
    Set.ext fun t ↦ colour_eq_iff hm hj t
  have hg : g e.2 ≠ 0 := fun h ↦ by
    rw [h, Nat.zero_mul] at hj
    exact absurd hj (Nat.not_lt_zero j)
  have h2 : ((j : ℝ) + 1) / (g e.2 * R : ℕ) - (j : ℝ) / (g e.2 * R : ℕ) =
      ((1 / (g e.2 * R : ℕ) : ℝ≥0) : ℝ) := by
    rw [← sub_div, add_sub_cancel_left, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
  unfold gear
  rw [h1, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.2 (cell_subset hj), Real.volume_Ioc, h2, ENNReal.ofReal_coe_nnreal,
    ENNReal.smul_def, smul_eq_mul, ← ENNReal.coe_mul, ENNReal.toNNReal_coe, Nat.cast_mul]
  have hg' : (g e.2 : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hg
  rw [div_mul_div_comm, mul_one, mul_left_comm, ← mul_div_mul_left 1 ((D : ℝ≥0) * R) hg',
    mul_one]

/-- **The numbers of rings in the cells are independent, with the same Poisson law.** -/
theorem map_cells {g : ℕ → ℕ} {D R G : ℕ} (hg : ∀ u, 0 < g u) (hG : ∀ u, g u ≤ G) (hR : 0 < R) :
    (field (gear g D)).map (cells fun u ↦ g u * R) =
      Measure.infinitePi fun _ : ℤ × ℕ ↦ ProbabilityTheory.poissonMeasure (1 / (D * R)) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, N = fun u ↦ g u * R := ⟨_, rfl⟩
  have hN0 : ∀ u, 0 < N u := fun u ↦ by
    rw [hN]
    exact Nat.mul_pos (hg u) hR
  have hm : ∀ u, N u ≤ G * R := fun u ↦ by
    rw [hN]
    exact Nat.mul_le_mul_right R (hG u)
  have hc : ∀ e : ℤ × ℕ, Measurable (colour (N e.2) (G * R)) := fun e ↦ measurable_colour _ _
  have h1 := map_counts_field (gear g D) hc
  obtain ⟨ι, hι⟩ : ∃ ι : ℤ × ℕ → (ℤ × ℕ) × Fin (G * R + 1), ι = fun p ↦
      ((p.1, (locate N p.2).1),
        ⟨min (locate N p.2).2 (G * R), Nat.lt_succ_of_le (min_le_right _ _)⟩) := ⟨_, rfl⟩
  have hι1 : ∀ (i : ℤ) (u j : ℕ) (hj : j < N u), ι (i, start N u + j) =
      ((i, u), ⟨j, Nat.lt_succ_of_lt (hj.trans_le (hm u))⟩) := by
    intro i u j hj
    have h2 := locate_start_add hN0 u hj
    rw [hι]
    refine Prod.ext (Prod.ext rfl ?_) (Fin.ext ?_)
    · change (locate N (start N u + j)).1 = u
      rw [h2]
    · change min (locate N (start N u + j)).2 (G * R) = j
      rw [h2]
      exact min_eq_left (hj.le.trans (hm u))
  have hinj : Function.Injective ι := by
    rintro ⟨i, c⟩ ⟨i', c'⟩ h
    obtain ⟨u, j, hj, rfl⟩ := exists_eq_start_add hN0 c
    obtain ⟨u', j', hj', rfl⟩ := exists_eq_start_add hN0 c'
    rw [hι1 i u j hj, hι1 i' u' j' hj'] at h
    have h2 : i = i' := congrArg (fun q ↦ q.1.1) h
    have h3 : u = u' := congrArg (fun q ↦ q.1.2) h
    have h4 : j = j' := congrArg (fun q ↦ (q.2 : ℕ)) h
    rw [h2, h3, h4]
  have h2 : cells N = (fun (X : (ℤ × ℕ) × Fin (G * R + 1) → ℕ) p ↦ X (ι p)) ∘
      fun ω p ↦ counts (colour (N p.1.2) (G * R)) (ω p.1) p.2 := by
    funext ω p
    obtain ⟨i, c⟩ := p
    obtain ⟨u, j, hj, rfl⟩ := exists_eq_start_add hN0 c
    change cells N ω (i, start N u + j) = counts (colour (N (ι (i, start N u + j)).1.2) (G * R))
      (ω (ι (i, start N u + j)).1) (ι (i, start N u + j)).2
    rw [hι1 i u j hj, cells_start_add hN0 ω i u hj]
    exact (counts_colour (hm u) hj (ω (i, u))).symm
  have h3 : Measurable fun (ω : Blocks) (p : (ℤ × ℕ) × Fin (G * R + 1)) ↦
      counts (colour (N p.1.2) (G * R)) (ω p.1) p.2 :=
    measurable_pi_iff.2 fun p ↦ (measurable_pi_apply p.2).comp
      ((measurable_counts (hc p.1)).comp (measurable_pi_apply p.1))
  have h4 : Measurable fun (X : (ℤ × ℕ) × Fin (G * R + 1) → ℕ) p ↦ X (ι p) :=
    measurable_pi_iff.2 fun p ↦ measurable_pi_apply (ι p)
  rw [← hN, h2, ← Measure.map_map h4 h3, h1, Measure.map_infinitePi_infinitePi_of_inj hinj]
  refine congrArg Measure.infinitePi (funext fun p ↦ ?_)
  obtain ⟨i, c⟩ := p
  obtain ⟨u, j, hj, rfl⟩ := exists_eq_start_add hN0 c
  rw [hι1 i u j hj]
  subst hN
  exact congrArg ProbabilityTheory.poissonMeasure (gear_colour (i, u) (hm u) hj)

/-! ### Cheap strands -/

variable {a b : ℝ}

/-- The numbers of rings for which a strand in the region `B` from `x` to `y`, with `T` cells, costs
less than `s`. -/
def cheapStrands (a b : ℝ) (B : Set (ℤ × ℕ)) (T : ℕ) (x y : ℤ) (s : ℝ) : Set (ℤ × ℕ → ℕ) :=
  {X | ∃ P : ℕ → ℤ, (∀ c < T, (P c, c) ∈ B) ∧ P T = y ∧ strandPrice a b X x P T < s}

theorem measurable_strandPrice (a b : ℝ) (x : ℤ) (P : ℕ → ℤ) (T : ℕ) :
    Measurable fun X : ℤ × ℕ → ℕ ↦ strandPrice a b X x P T := by
  unfold strandPrice
  refine measurable_const.add (Finset.measurable_fun_sum _ fun c _ ↦ Measurable.add ?_
    measurable_const)
  exact (measurable_from_top (f := fun k : ℕ ↦ (k : ℝ))).comp (measurable_pi_apply (P c, c))

theorem measurableSet_cheapStrands (a b : ℝ) (B : Set (ℤ × ℕ)) (T : ℕ) (x y : ℤ) (s : ℝ) :
    MeasurableSet (cheapStrands a b B T x y s) := by
  obtain ⟨E, hE⟩ : ∃ E : (Fin (T + 1) → ℤ) → ℕ → ℤ, ∀ p c (hc : c < T + 1), E p c = p ⟨c, hc⟩ :=
    ⟨fun p c ↦ if hc : c < T + 1 then p ⟨c, hc⟩ else 0, fun p c hc ↦ dif_pos hc⟩
  have h1 : cheapStrands a b B T x y s = ⋃ p : Fin (T + 1) → ℤ, {X | (∀ c < T, (E p c, c) ∈ B) ∧
      E p T = y ∧ strandPrice a b X x (E p) T < s} := by
    ext X
    rw [Set.mem_iUnion]
    refine ⟨fun ⟨P, hP, hy, hs⟩ ↦ ⟨fun c ↦ P c, ?_⟩, fun ⟨p, hp⟩ ↦ ⟨E p, hp⟩⟩
    have h2 : ∀ c ≤ T, E (fun c ↦ P c) c = P c := fun c hc ↦ hE _ c (Nat.lt_succ_of_le hc)
    refine ⟨fun c hc ↦ ?_, (h2 T le_rfl).trans hy, ?_⟩
    · rw [h2 c hc.le]
      exact hP c hc
    · rw [strandPrice_congr a b X x h2]
      exact hs
  rw [h1]
  exact MeasurableSet.iUnion fun p ↦ (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (measurableSet_lt (measurable_strandPrice a b x (E p) T) measurable_const))

/-! ### The comparison -/

theorem start_mul (g : ℕ → ℕ) (R u : ℕ) : start (fun v ↦ g v * R) u = start g u * R :=
  (Finset.sum_mul _ _ _).symm

/-- **Slow clocks give the way more time.** -/
theorem measure_cost_lt_le (ha : 0 ≤ a) (hb : 0 ≤ b) {g : ℕ → ℕ} {D G n n' : ℕ} (hD : 0 < D)
    (hg : ∀ u, 0 < g u) (hG : ∀ u, g u ≤ G) (hn : start g n' = n * D) {A A' : Set (ℤ × ℕ)}
    (hA : ∀ u < n', ∀ c, start g u ≤ c → c < start g (u + 1) → ∀ i, (i, c / D) ∈ A → (i, u) ∈ A')
    (x y : ℤ) (s : ℝ) :
    blockLaw {ω | cost a b A ω 0 n x y < ENNReal.ofReal s} ≤
      field (gear g D) {ω | cost a b A' ω 0 n' x y < ENNReal.ofReal s} := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Set (ℤ × ℕ → ℕ), B = fun R ↦
    cheapStrands a b {p | (p.1, p.2 / (D * R)) ∈ A} (n * (D * R)) x y s := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ → Set Blocks, E = fun R ↦ cells (fun _ ↦ D * R) ⁻¹' B R := ⟨_, rfl⟩
  have hBm : ∀ R, MeasurableSet (B R) := fun R ↦ by
    rw [hB]
    exact measurableSet_cheapStrands _ _ _ _ _ _ _
  -- the same cells in both pictures
  have h1 : ∀ R, 0 < R → blockLaw (E R) ≤
      field (gear g D) {ω | cost a b A' ω 0 n' x y < ENNReal.ofReal s} := by
    intro R hR
    have h2 := map_cells (D := D) (fun _ : ℕ ↦ hD) (fun _ ↦ le_rfl) hR
    rw [gear_const hD] at h2
    have h3 := map_cells (D := D) hg hG hR
    have h4 : blockLaw (E R) = field (gear g D) (cells (fun u ↦ g u * R) ⁻¹' B R) := by
      rw [← Measure.map_apply (measurable_cells _) (hBm R), h3, ← h2,
        Measure.map_apply (measurable_cells _) (hBm R), hE]
      rfl
    rw [h4]
    refine measure_mono fun ω hω ↦ ?_
    rw [hB] at hω
    obtain ⟨P, hP, hy, hs⟩ := hω
    have hN : ∀ u, 0 < g u * R := fun u ↦ Nat.mul_pos (hg u) hR
    have h5 : start (fun v ↦ g v * R) n' = n * (D * R) := by
      rw [start_mul, hn, Nat.mul_assoc]
    have h6 := cost_le_strandPrice ha hb hN (A := A') ω x P n' fun c hc ↦ by
      obtain ⟨u, j, hj, rfl⟩ := exists_eq_start_add hN c
      have h7 := hP (start (fun v ↦ g v * R) u + j) (by rw [← h5]; exact hc)
      rw [locate_start_add hN u hj]
      have h8 : u < n' := by
        by_contra h9
        have h10 := monotone_start (fun v ↦ g v * R) (not_lt.1 h9)
        omega
      have h9 : (start (fun v ↦ g v * R) u + j) / R = start g u + j / R := by
        rw [start_mul, Nat.mul_comm, Nat.mul_add_div hR]
      have h10 : j / R < g u := (Nat.div_lt_iff_lt_mul hR).2 hj
      refine hA u h8 (start g u + j / R) (Nat.le_add_right _ _) ?_ _ ?_
      · rw [start_succ]
        omega
      · rw [← h9, Nat.div_div_eq_div_mul, Nat.mul_comm R D]
        exact h7
    rw [h5, hy] at h6
    exact h6.trans_lt (ENNReal.ofReal_lt_ofReal_iff'.2
      ⟨hs, (strandPrice_nonneg ha hb _ _ _ _).trans_lt hs⟩)
  -- small cells
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Set Blocks, F = fun K ↦ {ω | ∀ K', K ≤ K' → ω ∈ E K' !} := ⟨_, rfl⟩
  have hFm : Monotone F := fun K K' h ω hω ↦ by
    rw [hF] at hω ⊢
    exact fun K'' h' ↦ hω K'' (h.trans h')
  have h2 : {ω | cost a b A ω 0 n x y < ENNReal.ofReal s} ⊆ ⋃ K, F K := by
    intro ω hω
    obtain ⟨D₀, hD₀, h3⟩ := exists_strand A ω x n y s hω
    refine Set.mem_iUnion.2 ⟨D₀, ?_⟩
    rw [hF]
    intro K' hK'
    obtain ⟨P, hP, hy, hs⟩ := h3 (D * K' !) (Nat.mul_pos hD (Nat.factorial_pos K'))
      ((Nat.dvd_factorial hD₀ hK').trans (Dvd.intro_left D rfl))
    rw [hE, hB]
    exact ⟨P, hP, hy, hs⟩
  refine (measure_mono h2).trans ?_
  rw [hFm.measure_iUnion]
  refine iSup_le fun K ↦ (measure_mono fun ω hω ↦ ?_).trans (h1 K ! (Nat.factorial_pos K))
  rw [hF] at hω
  exact hω K le_rfl

/-- The same for prices. -/
theorem real_price_lt_le (ha : 0 ≤ a) (hb : 0 ≤ b) {g : ℕ → ℕ} {D G n n' : ℕ} (hD : 0 < D)
    (hg : ∀ u, 0 < g u) (hG : ∀ u, g u ≤ G) (hn : start g n' = n * D) {A A' : Set (ℤ × ℕ)}
    (hA0 : ∀ k, ∃ i, (i, k) ∈ A)
    (hA : ∀ u < n', ∀ c, start g u ≤ c → c < start g (u + 1) → ∀ i, (i, c / D) ∈ A → (i, u) ∈ A')
    (x y : ℤ) (s : ℝ) :
    blockLaw.real {ω | price a b A ω 0 n x y < s} ≤
      (field (gear g D)).real {ω | price a b A' ω 0 n' x y < s} := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  have h1 : {ω | price a b A ω 0 n x y < s} = {ω | cost a b A ω 0 n x y < ENNReal.ofReal s} :=
    Set.ext fun ω ↦ (ENNReal.lt_ofReal_iff_toReal_lt (cost_ne_top hA0 ω 0 n x y)).symm
  rw [h1]
  exact (measure_cost_lt_le ha hb hD hg hG hn hA x y s).trans
    (measure_mono fun ω hω ↦ ENNReal.toReal_lt_of_lt_ofReal hω)

end KExclusionFlux.KExclusion.Price
