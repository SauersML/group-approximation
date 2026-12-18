/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Boxes
public import KExclusionFlux.KExclusion.Line.Law
public import KExclusionFlux.KExclusion.Price.Moments
public import KExclusionFlux.KExclusion.Price.Near
public import KExclusionFlux.KExclusion.Price.Units
public import KExclusionFlux.KExclusion.Tails

/-!
# Prices of ways are heights of K-exclusion

Let `a` and `b` be the prices of a step to the right and to the left, and `K = a + b`.  The clocks
outside a box `s` are silent; then the prices of ways are the heights of K-exclusion with the
clocks in `s`, seen from a tilted frame: a price at the place `z` is a height at `z` minus `b * z`.

* `integral_best`: every place `x` has a price `A x` at the time zero, and `best` is the least price
  at the place `z` at the time `n`.  Its law is that of the height at `z` minus `b * z`, for the
  start `tilt b A`.  This is said for all functions `G` that grow at most exponentially, so for
  means, moments and exponential moments at once.
* `integral_price_hush`: the same for the price from `x` to `y`, where the start is
  `(a + b) * max (z - x) 0 + b * x` (`tilt_toll`).
* `eventually_price_hush`: with the clocks of a large box the price is already the price with all
  clocks.  So the means converge (`tendsto_semi_price`).
* `integral_price_eq`, `tendsto_meanHeight_price`: the mean price from `x` to `y` in the time `n`,
  plus `b * y`, is the limit of the mean heights in the boxes.
* `integral_exp_price_le`: the exponential moments of a price are at most those of a Poisson process
  with rate one at the time `n`, moved to the mean of the price.

That heights of growth rules of this kind are least prices of ways is due to T. Seppäläinen
(Ann. Probab. 27 (1999), 361-415).
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Topology
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

open Growth Growth.Rings
open Growth.Line (Reading lintegral_poissonClock measurableSet_rings measurable_mk poissonClock
  ringWeight)

variable {a b : ℝ} {A : ℤ → ℝ}

/-! ### Units of time are alike -/

theorem measurable_retime {τ : ℝ → ℝ} (hτ : Measurable τ) :
    Measurable fun r : Reading ↦ (⟨r.1, fun j ↦ τ (r.2 j)⟩ : Reading) := by
  intro B hB
  refine measurableSet_rings.2 fun k ↦ ?_
  have h1 : Measurable fun (g : Fin k → ℝ) (j : Fin k) ↦ τ (g j) :=
    measurable_pi_iff.2 fun j ↦ hτ.comp (measurable_pi_apply j)
  exact ((measurable_mk k).comp h1) hB

/-- If all times of a Poisson clock are moved by `τ`, then so is its intensity. -/
theorem map_poissonClock (ν : Measure ℝ) [IsFiniteMeasure ν] {τ : ℝ → ℝ} (hτ : Measurable τ) :
    (poissonClock ν).map (fun r : Reading ↦ (⟨r.1, fun j ↦ τ (r.2 j)⟩ : Reading)) =
      poissonClock (ν.map τ) := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf (measurable_retime hτ), lintegral_poissonClock, lintegral_poissonClock]
  refine tsum_congr fun k ↦ ?_
  have h0 : (ν.map τ) Set.univ = ν Set.univ := by
    rw [Measure.map_apply hτ MeasurableSet.univ, Set.preimage_univ]
  have h1 : ringWeight (ν.map τ) k = ringWeight ν k := by
    unfold ringWeight
    rw [measureReal_def, h0, measureReal_def]
  have h2 : Measurable fun (g : Fin k → ℝ) (j : Fin k) ↦ τ (g j) :=
    measurable_pi_iff.2 fun j ↦ hτ.comp (measurable_pi_apply j)
  have h3 : Measure.pi (fun _ : Fin k ↦ ν.map τ) =
      (Measure.pi fun _ : Fin k ↦ ν).map fun g j ↦ τ (g j) :=
    (Measure.pi_map_pi (μ := fun _ : Fin k ↦ ν) (f := fun _ ↦ τ) fun _ ↦ hτ.aemeasurable).symm
  have h4 : ∫⁻ g, f ⟨k, g⟩ ∂Measure.pi (fun _ : Fin k ↦ ν.map τ) =
      ∫⁻ g : Fin k → ℝ, f ⟨k, fun j ↦ τ (g j)⟩ ∂Measure.pi (fun _ : Fin k ↦ ν) := by
    rw [h3]
    exact lintegral_map (hf.comp (measurable_mk k)) h2
  exact congrArg₂ (· * ·) h1.symm h4.symm

theorem map_unit (n : ℕ) : (volume.restrict (Set.Ioc (n : ℝ) (n + 1))).map (fun v ↦ v - (n : ℝ)) =
    volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  have h1 := (measurePreserving_sub_right volume (n : ℝ)).restrict_preimage
    (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))
  have h2 : (fun v : ℝ ↦ v - (n : ℝ)) ⁻¹' Set.Ioc 0 1 = Set.Ioc (n : ℝ) (n + 1) := by
    ext v
    constructor
    · intro h
      have h3 : 0 < v - (n : ℝ) ∧ v - (n : ℝ) ≤ 1 := h
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    · intro h
      have h3 : 0 < v - (n : ℝ) ∧ v - (n : ℝ) ≤ 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
      exact h3
  rw [h2] at h1
  exact h1.map_eq

theorem measurable_sub_nat (n : ℕ) : Measurable fun v : ℝ ↦ v - (n : ℝ) :=
  measurable_id.sub_const _

theorem measurable_blocks : Measurable blocks :=
  measurable_pi_iff.2 fun e ↦
    (measurable_retime (measurable_sub_nat e.2)).comp (measurable_pi_apply e)

/-- Counted from the beginning of each unit of time, the clocks have the law `blockLaw`. -/
theorem map_blocks : law.map blocks = blockLaw := by
  have h1 : ∀ e : ℤ × ℕ, (poissonClock (volume.restrict (Set.Ioc (e.2 : ℝ) (e.2 + 1)))).map
      (fun r : Reading ↦ (⟨r.1, fun j ↦ r.2 j - (e.2 : ℝ)⟩ : Reading)) =
        poissonClock (volume.restrict (Set.Ioc (0 : ℝ) 1)) := fun e ↦
    (map_poissonClock _ (measurable_sub_nat e.2)).trans (congrArg poissonClock (map_unit e.2))
  have h2 : law = Measure.infinitePi fun e : ℤ × ℕ ↦
      poissonClock (volume.restrict (Set.Ioc (e.2 : ℝ) (e.2 + 1))) := rfl
  rw [h2]
  refine (Measure.infinitePi_map_pi _ (f := fun (e : ℤ × ℕ) (r : Reading) ↦
    (⟨r.1, fun j ↦ r.2 j - (e.2 : ℝ)⟩ : Reading)) fun e ↦
      measurable_retime (measurable_sub_nat e.2)).trans ?_
  exact congrArg Measure.infinitePi (funext h1)

theorem measurable_hush (B : Set (ℤ × ℕ)) : Measurable (hush B) := by
  refine measurable_pi_iff.2 fun e ↦ ?_
  by_cases he : e ∈ B
  · have h1 : (fun ω ↦ hush B ω e) = fun ω : Blocks ↦ ω e := funext (hush_of_mem he)
    rw [h1]
    exact measurable_pi_apply e
  · have h1 : (fun ω ↦ hush B ω e) = fun _ : Blocks ↦ (⟨0, fun i ↦ i.elim0⟩ : Reading) :=
      funext (hush_of_notMem he)
    rw [h1]
    exact measurable_const

/-! ### Functions of a height that grow at most exponentially -/

/-- A height grows at most linearly with the number of rings. -/
theorem exists_abs_run_le (K : ℝ) (s : Finset ℤ) (z : ℤ) (h : ℤ → ℝ) :
    ∃ M : ℝ, ∀ l : List s, |(box K s).run h l z| ≤ M + l.length * (1 + |K|) := by
  obtain ⟨N, hN⟩ : ∃ N : Finset ℤ, N = insert z (s ∪ s.image (· + 1) ∪ s.image (· - 1)) := ⟨_, rfl⟩
  have hzN : z ∈ N := by
    rw [hN]
    exact Finset.mem_insert_self _ _
  have hsN : ∀ i ∈ s, i ∈ (N : Set ℤ) ∧ i + 1 ∈ (N : Set ℤ) ∧ i - 1 ∈ (N : Set ℤ) := by
    intro i hi
    have h1 : i + 1 ∈ s.image (· + 1) := Finset.mem_image_of_mem _ hi
    have h2 : i - 1 ∈ s.image (· - 1) := Finset.mem_image_of_mem _ hi
    simp only [hN, Finset.mem_coe, Finset.mem_insert, Finset.mem_union, hi, h1, h2, true_or,
      or_true, and_self]
  have hm : ∀ x ∈ (N : Set ℤ), |h x| ≤ ∑ y ∈ N, |h y| := fun x hx ↦
    Finset.single_le_sum (f := fun y ↦ |h y|) (fun y _ ↦ abs_nonneg _) (Finset.mem_coe.1 hx)
  exact ⟨∑ y ∈ N, |h y|, fun l ↦ abs_run_box_le hsN l hm z (Finset.mem_coe.2 hzN)⟩

theorem growth_nonneg {G : ℝ → ℝ} {C c : ℝ} (hG : ∀ v, |G v| ≤ C * Real.exp (c * |v|)) : 0 ≤ C := by
  have h1 := (abs_nonneg _).trans (hG 0)
  rwa [abs_zero, mul_zero, Real.exp_zero, mul_one] at h1

/-- A function of a height is tame if it grows at most exponentially. -/
theorem tame_growth (K : ℝ) (s : Finset ℤ) (z : ℤ) (d : ℝ) {G : ℝ → ℝ} {C c : ℝ} (hc : 0 ≤ c)
    (hG : ∀ v, |G v| ≤ C * Real.exp (c * |v|)) : (box K s).Tame fun h ↦ G (h z - d) := by
  intro h
  have hC := growth_nonneg hG
  obtain ⟨M, hM⟩ := exists_abs_run_le K s z h
  refine ⟨C * Real.exp (c * (M + |d|)), Real.exp (c * (1 + |K|)),
    mul_nonneg hC (Real.exp_pos _).le, (Real.exp_pos _).le, fun l ↦ (hG _).trans ?_⟩
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  have h1 : |(box K s).run h l z - d| ≤ M + l.length * (1 + |K|) + |d| :=
    (Rings.abs_sub_le_add _ _).trans (add_le_add (hM l) le_rfl)
  refine (mul_le_mul_of_nonneg_left h1 hc).trans (le_of_eq ?_)
  ring

/-! ### The least price with the clocks of a box -/

/-- The least price at the place `z` at the time `n`, if a start at `x` has the price `A x`. -/
noncomputable def best (a b : ℝ) (A : ℤ → ℝ) (ω : Blocks) (n : ℕ) (z : ℤ) : ℝ :=
  (⨅ x, ENNReal.ofReal (A x) + cost a b Set.univ ω 0 n x z).toReal

theorem measurable_best (a b : ℝ) (A : ℤ → ℝ) (n : ℕ) (z : ℤ) :
    Measurable fun ω ↦ best a b A ω n z := by
  have h1 : Measurable fun ω : Blocks ↦
      ⨅ x, ENNReal.ofReal (A x) + cost a b Set.univ ω 0 n x z :=
    Measurable.iInf fun x ↦ measurable_const.add (measurable_cost a b Set.univ 0 n x z)
  exact h1.ennreal_toReal

/-- With the prices of the steps from `x` at the start, the least price is the price from `x`. -/
theorem best_toll (ha : 0 ≤ a) (hb : 0 ≤ b) (ω : Blocks) (n : ℕ) (x y : ℤ) :
    best a b (toll a b x) ω n y = price a b Set.univ ω 0 n x y := by
  refine congrArg ENNReal.toReal (le_antisymm (iInf_le_of_le x (le_of_eq ?_)) (le_iInf fun z ↦ ?_))
  · rw [toll_self, ENNReal.ofReal_zero, zero_add]
  · exact cost_le_toll_add ha hb Set.univ ω 0 n x z y

/-- **The least price at `z` at the time `n`, with the clocks in `s`, has the law of a height of
K-exclusion minus `b * z`.** -/
theorem integral_best (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : Fair a b A) (hA0 : ∀ z, 0 ≤ A z)
    (s : Finset ℤ) (n : ℕ) (z : ℤ) {G : ℝ → ℝ} (hGm : Measurable G) {C c : ℝ} (hc : 0 ≤ c)
    (hG : ∀ v, |G v| ≤ C * Real.exp (c * |v|)) :
    ∫ ω, G (best a b A (hush (columns s) ω) n z) ∂blockLaw =
      (box (a + b) s).semi n (fun h ↦ G (h z - b * (z : ℝ))) (tilt b A) := by
  have h1 : Measurable fun ω : Blocks ↦ G (best a b A (hush (columns s) ω) n z) :=
    hGm.comp ((measurable_best a b A n z).comp (measurable_hush (columns s)))
  have hq : ∀ _ : ℤ, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  obtain ⟨L, hL⟩ := Growth.Line.exists_record hq s n
  have hT0 := tame_growth (a + b) s z (b * (z : ℝ)) hc hG
  have e0 : (fun B : ℤ → ℝ ↦ G (tilt b B z - b * (z : ℝ))) = fun B ↦ G (B z) := by
    funext B
    have e1 : tilt b B z - b * (z : ℝ) = B z := add_sub_cancel_right _ _
    rw [e1]
  have hT : (prices a b s).Tame fun B ↦ G (B z) := by
    have h2 : (prices a b s).Tame fun B ↦ G (tilt b B z - b * (z : ℝ)) :=
      hT0.renumber (R := prices a b s) (σ := tilt b) (e := fun _ ↦ Equiv.refl s) (move_tilt a b s)
    rwa [e0] at h2
  have h2 : ∀ᵐ ω ∂law, G (best a b A (hush (columns s) (blocks ω)) n z) =
      G ((prices a b s).run A (L ((n : ℝ), true) ω) z) := by
    have g1 := Growth.Line.ae_simple_rates fun _ : ℤ ↦ (1 : ℝ)
    have g2 := Growth.Line.ae_rates_mem fun _ : ℤ ↦ (1 : ℝ)
    rw [← law_eq_field] at g1 g2
    filter_upwards [g1, g2] with ω g3 g4
    have g5 := ofReal_state ha hb (⟨hL, g3, g4⟩ : Recorded n L ω) hA hA0 n le_rfl z
    have g6 : best a b A (hush (columns s) (blocks ω)) n z = state a b A L ω ((n : ℝ), true) z := by
      unfold best
      rw [← g5]
      exact ENNReal.toReal_ofReal (state_nonneg hA hA0 L ω _ z)
    exact congrArg G g6
  have h3 : ∫ ω, G (best a b A (hush (columns s) ω) n z) ∂blockLaw =
      ∫ ω, G (best a b A (hush (columns s) (blocks ω)) n z) ∂law := by
    rw [← map_blocks]
    exact integral_map measurable_blocks.aemeasurable h1.aestronglyMeasurable
  have h4 : ∫ ω, G ((prices a b s).run A (L ((n : ℝ), true) ω) z) ∂law =
      (prices a b s).semi n (fun B ↦ G (B z)) A := by
    rw [law_eq_field]
    exact hL.mean hq (Nat.cast_nonneg n) le_rfl (R := prices a b s) (fun _ ↦ rfl) hT A
  have h5 : (prices a b s).semi n (fun B ↦ G (tilt b B z - b * (z : ℝ))) A =
      (box (a + b) s).semi n (fun h ↦ G (h z - b * (z : ℝ))) (tilt b A) :=
    semi_prices hT0 (n : ℝ) A
  rw [e0] at h5
  exact h3.trans ((integral_congr_ae h2).trans (h4.trans h5))

/-- **The price from `x` to `y` in the time `n`, with the clocks in `s`, has the law of a height of
K-exclusion minus `b * y`.** -/
theorem integral_price_hush (ha : 0 ≤ a) (hb : 0 ≤ b) (s : Finset ℤ) (n : ℕ) (x y : ℤ) {G : ℝ → ℝ}
    (hGm : Measurable G) {C c : ℝ} (hc : 0 ≤ c) (hG : ∀ v, |G v| ≤ C * Real.exp (c * |v|)) :
    ∫ ω, G (price a b Set.univ (hush (columns s) ω) 0 n x y) ∂blockLaw =
      (box (a + b) s).semi n (fun h ↦ G (h y - b * (y : ℝ))) (tilt b (toll a b x)) := by
  have h1 := integral_best ha hb (fair_toll ha hb x) (toll_nonneg ha hb x) s n y hGm hc hG
  simp only [best_toll ha hb] at h1
  exact h1

/-! ### The start -/

/-- The prices of the steps from `x`, as a height: flat on the left of `x`, and as steep as possible
on the right. -/
theorem tilt_toll (ha : 0 ≤ a) (hb : 0 ≤ b) (x z : ℤ) :
    tilt b (toll a b x) z = (a + b) * max ((z : ℝ) - x) 0 + b * (x : ℝ) := by
  unfold tilt toll
  rcases le_total (x : ℝ) z with h | h
  · have h1 : b * ((x : ℝ) - z) ≤ a * ((z : ℝ) - x) := by
      nlinarith [mul_nonneg ha (sub_nonneg.2 h), mul_nonneg hb (sub_nonneg.2 h)]
    rw [max_eq_left h1, max_eq_left (sub_nonneg.2 h)]
    ring
  · have h1 : a * ((z : ℝ) - x) ≤ b * ((x : ℝ) - z) := by
      nlinarith [mul_nonneg ha (sub_nonneg.2 h), mul_nonneg hb (sub_nonneg.2 h)]
    rw [max_eq_right h1, max_eq_right (sub_nonpos.2 h)]
    ring

/-- Fair prices are heights in the tilted frame. -/
theorem admissible_tilt (hA : Fair a b A) : Admissible (a + b) (tilt b A) := by
  constructor
  · refine monotone_int_of_le_succ fun z ↦ ?_
    have h1 : A z + b * (z : ℝ) ≤ A (z + 1) + b * ((z + 1 : ℤ) : ℝ) := by
      rw [Int.cast_add, Int.cast_one]
      linarith [hA.left z]
    exact h1
  · refine monotone_int_of_le_succ fun z ↦ ?_
    have h1 : (a + b) * (z : ℝ) - (A z + b * (z : ℝ)) ≤
        (a + b) * ((z + 1 : ℤ) : ℝ) - (A (z + 1) + b * ((z + 1 : ℤ) : ℝ)) := by
      rw [Int.cast_add, Int.cast_one]
      linarith [hA.succ z]
    exact h1

/-! ### Large boxes -/

theorem columns_wide (R : ℕ) : columns (wide R) = near R := by
  ext e
  have h1 : e.1 ∈ wide R ↔ |e.1| ≤ (R : ℤ) := mem_wide.trans abs_le.symm
  exact h1

theorem heard_hush_le (B : Set (ℤ × ℕ)) (ω : Blocks) (z : ℤ) (m n : ℕ) :
    heard (hush B ω) z m n ≤ heard ω z m n := by
  unfold heard
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hk : (z, m + k) ∈ B
  · exact le_of_eq (by rw [hush_of_mem hk])
  · have h1 : ((hush B ω (z, m + k)).1 : ℝ) = 0 := by
      rw [hush_of_notMem hk]
      exact Nat.cast_zero
    rw [h1]
    exact Nat.cast_nonneg _

/-- **With the clocks of a large box the price is the price with all clocks.** -/
theorem eventually_price_hush (ha : 0 < a) (hb : 0 < b) (ω : Blocks) (n : ℕ) (x y : ℤ) :
    ∀ᶠ R : ℕ in atTop, price a b Set.univ (hush (columns (wide R)) ω) 0 n x y =
      price a b Set.univ ω 0 n x y := by
  obtain ⟨M, hM⟩ : ∃ M, M = toll a b x x + heard ω x 0 n + toll a b x y := ⟨_, rfl⟩
  have hab : 0 < min a b := lt_min ha hb
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (|(x : ℝ)| + |M| / min a b)
  filter_upwards [eventually_ge_atTop R₀] with R hR
  have h1 : (R₀ : ℝ) ≤ R := Nat.cast_le.2 hR
  have h2 : 0 ≤ |M| / min a b := div_nonneg (abs_nonneg M) hab.le
  have h3 : |(x : ℝ)| ≤ R := by linarith
  have h4 : M < min a b * ((R : ℝ) - |(x : ℝ)|) := by
    have h5 : |M| / min a b < (R : ℝ) - |(x : ℝ)| := by linarith
    rw [div_lt_iff₀ hab, mul_comm] at h5
    exact (le_abs_self M).trans_lt h5
  have h5 : ∀ k < n, (x, 0 + k) ∈ near R := by
    intro k _
    have h6 : |x| ≤ (R : ℤ) := by exact_mod_cast h3
    exact h6
  have h6 : price a b (near R) ω 0 n x y < min a b * ((R : ℝ) - |(x : ℝ)|) := by
    refine (price_le_stay ha.le hb.le h5 ω x y).trans_lt ?_
    rw [← hM]
    exact h4
  have h7 : price a b (near R) (hush (near R) ω) 0 n x y = price a b (near R) ω 0 n x y :=
    price_congr (fun e he ↦ hush_of_mem he ω) 0 n x y
  have h8 := price_near_eq ha.le hb.le (Set.subset_univ (near R)) (h7.trans_lt h6)
  have h9 := price_near_eq ha.le hb.le (Set.subset_univ (near R)) h6
  rw [columns_wide]
  exact h8.trans (h7.trans h9.symm)

/-- **The means in the boxes converge to the mean over all clocks.** -/
theorem tendsto_semi_price (ha : 0 < a) (hb : 0 < b) (n : ℕ) (x y : ℤ) {G : ℝ → ℝ}
    (hGm : Measurable G) {C c : ℝ} (hc : 0 ≤ c) (hG : ∀ v, |G v| ≤ C * Real.exp (c * |v|)) :
    Tendsto (fun R : ℕ ↦ (box (a + b) (wide R)).semi n (fun h ↦ G (h y - b * (y : ℝ)))
      (tilt b (toll a b x))) atTop (𝓝 (∫ ω, G (price a b Set.univ ω 0 n x y) ∂blockLaw)) := by
  have hC := growth_nonneg hG
  have h1 : Tendsto (fun R : ℕ ↦ ∫ ω, G (price a b Set.univ (hush (columns (wide R)) ω) 0 n x y)
      ∂blockLaw) atTop (𝓝 (∫ ω, G (price a b Set.univ ω 0 n x y) ∂blockLaw)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ C * Real.exp (c * (toll a b x x + toll a b x y + heard ω x 0 n))) (fun R ↦ ?_)
      ((integrable_exp_stay x 0 n (toll a b x x + toll a b x y) c).const_mul C)
      (fun R ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · have h2 : Measurable fun ω : Blocks ↦
          G (price a b Set.univ (hush (columns (wide R)) ω) 0 n x y) :=
        hGm.comp ((measurable_price a b Set.univ 0 n x y).comp (measurable_hush _))
      exact h2.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      refine (hG _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
      refine mul_le_mul_of_nonneg_left ?_ hc
      rw [abs_of_nonneg (price_nonneg a b Set.univ _ 0 n x y)]
      have h2 := price_le_stay (A := Set.univ) (m := 0) (n := n) (z := x) ha.le hb.le
        (fun _ _ ↦ Set.mem_univ _) (hush (columns (wide R)) ω) x y
      linarith [heard_hush_le (columns (wide R)) ω x 0 n]
    · exact tendsto_const_nhds.congr' ((eventually_price_hush ha hb ω n x y).mono fun R hR ↦
        congrArg G hR.symm)
  exact h1.congr fun R ↦ integral_price_hush ha.le hb.le (wide R) n x y hGm hc hG

/-! ### Means -/

/-- A mean height in the tilted frame. -/
theorem semi_height_sub (a b : ℝ) (s : Finset ℤ) (t : ℝ) (z : ℤ) (h : ℤ → ℝ) :
    (box (a + b) s).semi t (fun g ↦ g z - b * (z : ℝ)) h =
      meanHeight (a + b) s t z h - b * (z : ℝ) := by
  have h1 := meanHeight_add_const (a + b) s t z h (-(b * (z : ℝ)))
  have h2 := semi_comm (R := box (a + b) s) (σ := fun g x ↦ g x + -(b * (z : ℝ)))
    (fun i g ↦ ringAt_add_const (a + b) i g _) t (fun g ↦ g z) h
  have h3 : (fun g : ℤ → ℝ ↦ g z - b * (z : ℝ)) = fun g ↦ g z + -(b * (z : ℝ)) :=
    funext fun g ↦ sub_eq_add_neg _ _
  rw [h3, sub_eq_add_neg]
  exact h2.symm.trans h1

/-- **The mean price from `x` to `y` in the time `n`, plus `b * y`, is the limit of the mean heights
in the boxes.** -/
theorem tendsto_meanHeight_price (ha : 0 < a) (hb : 0 < b) (n : ℕ) (x y : ℤ) :
    Tendsto (fun R : ℕ ↦ meanHeight (a + b) (wide R) n y
      fun z ↦ (a + b) * max ((z : ℝ) - x) 0 + b * (x : ℝ)) atTop
        (𝓝 (∫ ω, price a b Set.univ ω 0 n x y ∂blockLaw + b * (y : ℝ))) := by
  have h1 : ∀ v : ℝ, |v| ≤ 1 * Real.exp (1 * |v|) := by
    intro v
    rw [one_mul, one_mul]
    linarith [Real.add_one_le_exp (|v|)]
  have h2 := (tendsto_semi_price ha hb n x y (G := fun v ↦ v) measurable_id zero_le_one
    h1).add_const (b * (y : ℝ))
  have h3 : tilt b (toll a b x) = fun z : ℤ ↦ (a + b) * max ((z : ℝ) - x) 0 + b * (x : ℝ) :=
    funext (tilt_toll ha.le hb.le x)
  refine h2.congr fun R ↦ ?_
  rw [← h3]
  have h4 := semi_height_sub a b (wide R) n y (tilt b (toll a b x))
  exact (congrArg (· + b * (y : ℝ)) h4).trans (sub_add_cancel _ _)

/-- The mean price from `0` to `y` in the time `n`, plus `b * y`, is the limit of the mean heights
in the boxes, for the start `(a + b) * max z 0`. -/
theorem tendsto_meanHeight_price_zero (ha : 0 < a) (hb : 0 < b) (n : ℕ) (y : ℤ) :
    Tendsto (fun R : ℕ ↦ meanHeight (a + b) (wide R) n y fun z ↦ (a + b) * max (z : ℝ) 0) atTop
      (𝓝 (∫ ω, price a b Set.univ ω 0 n 0 y ∂blockLaw + b * (y : ℝ))) := by
  have h1 := tendsto_meanHeight_price ha hb n 0 y
  simp only [Int.cast_zero, sub_zero, mul_zero, add_zero] at h1
  exact h1

/-- **The mean price is a mean height on the whole line, seen from the tilted frame.** -/
theorem integral_price_eq (ha : 0 < a) (hb : 0 < b) (n : ℕ) (x y : ℤ) :
    ∫ ω, price a b Set.univ ω 0 n x y ∂blockLaw =
      lineHeight (a + b) n y (tilt b (toll a b x)) - b * (y : ℝ) := by
  have h1 := tendsto_meanHeight_price ha hb n x y
  have h2 := tendsto_lineHeight (admissible_tilt (fair_toll ha.le hb.le x)) (add_pos ha hb).le
    (Nat.cast_nonneg n) y
  have h3 : tilt b (toll a b x) = fun z : ℤ ↦ (a + b) * max ((z : ℝ) - x) 0 + b * (x : ℝ) :=
    funext (tilt_toll ha.le hb.le x)
  rw [← h3] at h1
  linarith [tendsto_nhds_unique h1 h2]

/-! ### Exponential moments -/

/-- **Exponential moments of a price.**  The bound holds with the mean of the price and doesn't
depend on `a` and `b`. -/
theorem integral_exp_price_le (ha : 0 < a) (hb : 0 < b) (n : ℕ) (x y : ℤ) (θ : ℝ) :
    ∫ ω, Real.exp (θ * price a b Set.univ ω 0 n x y) ∂blockLaw ≤
      Real.exp (θ * ∫ ω, price a b Set.univ ω 0 n x y ∂blockLaw +
        n * (Real.exp θ - 1 - θ)) := by
  obtain ⟨h₀, hh₀⟩ : ∃ h₀, h₀ = tilt b (toll a b x) := ⟨_, rfl⟩
  have hK : 0 ≤ a + b := (add_pos ha hb).le
  have hA : Admissible (a + b) h₀ := by
    rw [hh₀]
    exact admissible_tilt (fair_toll ha.le hb.le x)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : ∀ v : ℝ, |Real.exp (θ * v)| ≤ 1 * Real.exp (|θ| * |v|) := by
    intro v
    rw [Real.abs_exp, one_mul, ← abs_mul]
    exact Real.exp_le_exp.2 (le_abs_self _)
  have h2 := tendsto_semi_price ha hb n x y (G := fun v ↦ Real.exp (θ * v))
    (Real.measurable_exp.comp (measurable_id.const_mul θ)) (abs_nonneg θ) h1
  have h3 : Tendsto (fun R : ℕ ↦ Real.exp (θ * (meanHeight (a + b) (wide R) n y h₀ - b * (y : ℝ)) +
      n * (Real.exp θ - 1 - θ))) atTop
        (𝓝 (Real.exp (θ * ∫ ω, price a b Set.univ ω 0 n x y ∂blockLaw +
          n * (Real.exp θ - 1 - θ)))) := by
    have h4 := (tendsto_lineHeight hA hK hn y).sub_const (b * (y : ℝ))
    rw [hh₀, ← integral_price_eq ha hb n x y, ← hh₀] at h4
    exact (Real.continuous_exp.tendsto _).comp ((h4.const_mul θ).add_const _)
  refine le_of_tendsto_of_tendsto' h2 h3 fun R ↦ ?_
  rw [← hh₀]
  have h4 := semi_exp_height_le (hA.add_const (-(b * (y : ℝ)))) hK (wide R) y hn θ
  rw [meanHeight_add_const, ← sub_eq_add_neg] at h4
  have h5 := semi_comm (R := box (a + b) (wide R)) (σ := fun g x ↦ g x + -(b * (y : ℝ)))
    (fun i g ↦ ringAt_add_const (a + b) i g _) (n : ℝ) (fun g ↦ Real.exp (θ * g y)) h₀
  have h6 : (fun g : ℤ → ℝ ↦ Real.exp (θ * (g y - b * (y : ℝ)))) =
      fun g ↦ Real.exp (θ * (g y + -(b * (y : ℝ)))) :=
    funext fun g ↦ by rw [sub_eq_add_neg]
  have h7 : (box (a + b) (wide R)).semi n (fun g ↦ Real.exp (θ * (g y - b * (y : ℝ)))) h₀ ≤
      Real.exp (θ * (meanHeight (a + b) (wide R) n y h₀ - b * (y : ℝ)) +
        n * (Real.exp θ - 1 - θ)) := by
    rw [h6]
    exact h5.symm.trans_le h4
  exact h7

end KExclusionFlux.KExclusion.Price
