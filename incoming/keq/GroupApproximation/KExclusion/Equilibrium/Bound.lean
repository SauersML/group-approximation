import GroupApproximation.KExclusion.Equilibrium.Line
import GroupApproximation.KExclusion.Main
import GroupApproximation.KExclusion.Numbers.Moments

/-!
# The number of particles in `k` neighbouring places, uniformly in the time

If the start has `ρ * k` particles in any `k` neighbouring places, up to one, then at every time the
number of particles in `k` neighbouring places differs from `ρ * k` in the mean by at most
`C * √k + 2`.  The constant `C` depends on `K` only (`exists_spread_le`).

*Proof.*  `KExclusion/Numbers/Moments` has this for the heights of a system with finitely many
clocks and the start `ρ * i`, up to an error that gets small in large boxes.  The heights that
belong to the rows differ from these at the start by at most one, so they do at every time
(`abs_after_sub_le`).  The means in large boxes converge to the mean on the line.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction NNReal Topology

namespace GroupApproximation.KExclusion.Equilibrium

open Growth (Rings)
open Growth.Neighbours (asRings)

variable {K : ℕ}

/-! ### Rows and heights -/

/-- The number of particles in the `k` places from `a` on, less `ρ * k`. -/
noncomputable def spread (ρ : ℝ) (a : ℤ) (k : ℕ) (x : ℤ → ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, (x (a + i) : ℝ) - ρ * k

theorem measurable_spread (ρ : ℝ) (a : ℤ) (k : ℕ) : Measurable (spread ρ a k) := by
  have h : Measurable fun x : ℤ → ℕ ↦ ∑ i ∈ Finset.range k, (x (a + i) : ℝ) :=
    Finset.measurable_fun_sum _ fun i _ ↦ measurable_entry (a + i)
  exact h.sub_const (ρ * k)

theorem continuous_spread (ρ : ℝ) (a : ℤ) (k : ℕ) : Continuous (spread ρ a k) := by
  have h : ∀ i : ℤ, Continuous fun x : ℤ → ℕ ↦ (x i : ℝ) := fun i ↦
    continuous_of_discreteTopology.comp (continuous_apply i)
  have h1 : Continuous fun x : ℤ → ℕ ↦ ∑ i ∈ Finset.range k, (x (a + i) : ℝ) :=
    continuous_finsetSum _ fun i _ ↦ h (a + i)
  have h2 : Continuous fun _ : ℤ → ℕ ↦ ρ * (k : ℝ) := continuous_const
  exact h1.sub h2

theorem abs_spread_le {ρ : ℝ} (hρ : 0 ≤ ρ) {x : ℤ → ℕ} (hx : ∀ j, x j ≤ K) (a : ℤ) (k : ℕ) :
    |spread ρ a k x| ≤ (K + ρ) * k := by
  have h1 : 0 ≤ ∑ i ∈ Finset.range k, (x (a + i) : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  have h2 : ∑ i ∈ Finset.range k, (x (a + i) : ℝ) ≤ k * K := by
    have h := Finset.sum_le_card_nsmul (Finset.range k) (fun i : ℕ ↦ (x (a + i) : ℝ)) K
      fun i _ ↦ Nat.cast_le.2 (hx (a + i))
    rwa [Finset.card_range, nsmul_eq_mul] at h
  have h3 : 0 ≤ ρ * k := mul_nonneg hρ (Nat.cast_nonneg k)
  have h4 : (0 : ℝ) ≤ k * K := mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg K)
  unfold spread
  rw [abs_le]
  constructor <;> linarith

/-- The steps of a height function added up. -/
theorem sum_steps {η : ℤ → ℕ} {g : ℤ → ℝ} (hg : StepsOf η g) (z : ℤ) (k : ℕ) :
    ∑ i ∈ Finset.range k, (η (z + 1 + i) : ℝ) = g (z + k) - g z := by
  induction k with
  | zero => rw [Finset.sum_range_zero, Nat.cast_zero, add_zero, sub_self]
  | succ k ih =>
    have h := hg (z + 1 + k)
    have e1 : z + 1 + (k : ℤ) - 1 = z + k := by omega
    have e2 : z + 1 + (k : ℤ) = z + ((k + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e1] at h
    rw [Finset.sum_range_succ, ih, ← h, e2]
    ring

/-- **The heights after a list of rings belong to the row after these rings.** -/
theorem stepsOf_run {η : ℤ → ℕ} {h : ℤ → ℝ} (hη : ∀ i, η i ≤ K) (hh : StepsOf η h) (A : Finset ℤ)
    (l : List A) : StepsOf ((rowRings K A).run η l) ((box (K : ℝ) A).run h l) := by
  have h0 : ∀ j, load η (fun _ ↦ 0) j = η j := fun j ↦ by
    simp only [load, Nat.cast_zero, add_zero, sub_zero]
  have h1 : (box (K : ℝ) A).run h l =
      fun x ↦ h x + (((asRings (jump K η) A fun _ ↦ 1).run (fun _ ↦ 0) l x : ℕ) : ℝ) := by
    have h2 := run_box_add (K := K) hh A (fun _ ↦ 1) l (fun _ ↦ 0)
    simp only [Nat.cast_zero, add_zero] at h2
    exact h2 (hh.admissible hη)
  have h2 := load_run (K := K) A l h0
  intro j
  have h3 := h2 j
  unfold load at h3
  have h4 : ((η j : ℝ) + ((asRings (jump K η) A fun _ ↦ 1).run (fun _ ↦ 0) l j : ℕ) -
      ((asRings (jump K η) A fun _ ↦ 1).run (fun _ ↦ 0) l (j - 1) : ℕ)) =
        ((rowRings K A).run η l j : ℕ) := by exact_mod_cast h3
  have h5 := hh j
  have h6 : (box (K : ℝ) A).run h l j =
      h j + ((asRings (jump K η) A fun _ ↦ 1).run (fun _ ↦ 0) l j : ℕ) := congrFun h1 j
  have h7 : (box (K : ℝ) A).run h l (j - 1) =
      h (j - 1) + ((asRings (jump K η) A fun _ ↦ 1).run (fun _ ↦ 0) l (j - 1) : ℕ) :=
    congrFun h1 (j - 1)
  rw [h6, h7]
  linarith

/-- For an even start the number of particles is as close to `ρ * k` as the heights from the start
`ρ * i` are, up to two. -/
theorem abs_spread_run_le {ρ : ℝ} {x : ℤ → ℕ} (hx : ∀ j, x j ≤ K)
    (h : ∀ (a : ℤ) (k : ℕ), |∑ j ∈ Finset.range k, (x (a + j) : ℝ) - ρ * k| ≤ 1) (A : Finset ℤ)
    (l : List A) (z : ℤ) (k : ℕ) :
    |spread ρ (z + 1) k ((rowRings K A).run x l)| ≤
      |(box (K : ℝ) A).run (fun i ↦ ρ * i) l (z + k) - (box (K : ℝ) A).run (fun i ↦ ρ * i) l z -
        ρ * k| + 2 := by
  have h1 := sum_steps (stepsOf_run hx (stepsOf_heightOf x) A l) z k
  have h2 : ∀ i, |(box (K : ℝ) A).run (heightOf x) l i -
      (box (K : ℝ) A).run (fun i ↦ ρ * i) l i| ≤ 1 := by
    intro i
    rw [run_box, run_box]
    exact abs_after_sub_le _ (fun j ↦ abs_heightOf_sub_le h j) i
  unfold spread
  rw [h1]
  have h3 := abs_le.1 (h2 (z + k))
  have h4 := abs_le.1 (h2 z)
  have h5 := abs_le.1 (le_refl |(box (K : ℝ) A).run (fun i ↦ ρ * i) l (z + k) -
    (box (K : ℝ) A).run (fun i ↦ ρ * i) l z - ρ * k|)
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

/-! ### The bound -/

/-- **Long stretches have the right number of particles at all times.** -/
theorem exists_spread_le (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ K → ∀ x : ℤ → ℕ,
    (∀ j, x j ≤ K) → (∀ (a : ℤ) (k : ℕ), |∑ j ∈ Finset.range k, (x (a + j) : ℝ) - ρ * k| ≤ 1) →
      ∀ (t : ℝ≥0) (z : ℤ) {k : ℕ}, 1 ≤ k →
        ∫ ω, |spread ρ (z + 1) k (rowAfter K t (x, ω))| ∂law ≤ C * √(k : ℝ) + 2 := by
  obtain ⟨C, hC, H⟩ := Numbers.distance_moments K 1
  refine ⟨C, hC, fun {ρ} hρ hρK x hx hev t z {k} hk ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨m₀, hm⟩ := H hρ hρK t z hk hε
  let B : ℝ := (K + ρ) * k
  have hB : 0 ≤ B :=
    mul_nonneg (add_nonneg (Nat.cast_nonneg K) hρ) (Nat.cast_nonneg k)
  -- the distance of the heights, cut off where it is too large
  let G : (ℤ → ℝ) → ℝ := fun h ↦ |h (z + k) - h z - ρ * k| ^ 1
  let F : (ℤ → ℝ) → ℝ := fun h ↦ min (G h) B
  have hG : ∀ h, 0 ≤ G h := fun h ↦ pow_nonneg (abs_nonneg _) 1
  have hF : ∀ h, |F h| ≤ B := fun h ↦ by
    have h1 : 0 ≤ F h := le_min (hG h) hB
    rw [abs_of_nonneg h1]
    exact min_le_right _ _
  have hms : Measurable fun y ↦ |spread ρ (z + 1) k y| :=
    continuous_abs.measurable.comp (measurable_spread ρ (z + 1) k)
  -- the bound in large boxes
  have h1 : ∀ᶠ n : ℕ in atTop,
      ∫ ω, |spread ρ (z + 1) k (rowBox K n t (x, ω))| ∂law ≤ C * √(k : ℝ) + 2 + ε := by
    filter_upwards [eventually_ge_atTop m₀.toNat] with n hn
    have hn' : m₀ ≤ n := Int.toNat_le.1 hn
    have a1 : (box (K : ℝ) (bonds n)).semi t F (fun i ↦ ρ * i) ≤ C * √(k : ℝ) + ε := by
      have t0 : (box (K : ℝ) (bonds n)).Tame fun h : ℤ → ℝ ↦ h (z + k) - h z :=
        Rings.tame_sub (tame_height _ _ (z + k)) (tame_height _ _ z)
      have t1 : (box (K : ℝ) (bonds n)).Tame G :=
        Rings.tame_abs_pow (Rings.tame_sub_const t0 (ρ * k)) 1
      have a2 := hm n hn' t ⟨t.coe_nonneg, le_rfl⟩
      rw [pow_one] at a2
      exact (Rings.semi_le_semi (box_nonneg _ _) t.coe_nonneg (Rings.tame_of_bounded hF) t1
        (fun h ↦ min_le_left _ _) _).trans a2
    have a3 : ∫ ω, F ((box (K : ℝ) (bonds n)).run (fun i ↦ ρ * i) (heard n t ω)) ∂law =
        (box (K : ℝ) (bonds n)).semi t F (fun i ↦ ρ * i) :=
      mean_heard (R := box (K : ℝ) (bonds n)) (f := F) (fun _ ↦ rfl) (Rings.tame_of_bounded hF) t _
    have i1 : Integrable (fun ω ↦
        F ((box (K : ℝ) (bonds n)).run (fun i ↦ ρ * i) (heard n t ω))) law := by
      have m1 : Measurable fun ω ↦
          F ((box (K : ℝ) (bonds n)).run (fun i ↦ ρ * i) (heard n t ω)) :=
        measurable_of_list (L := heard n t)
          (F := fun l _ ↦ F ((box (K : ℝ) (bonds n)).run (fun i ↦ ρ * i) l))
          (measurableSet_heard n t) fun _ ↦ measurable_const
      exact integrable_of_abs_le m1.aestronglyMeasurable (ae_of_all _ fun ω ↦ hF _)
    have i2 : Integrable (fun ω ↦ |spread ρ (z + 1) k (rowBox K n t (x, ω))|) law :=
      integrable_of_abs_le (C := B)
        (hms.comp ((measurable_rowBox K n t).comp measurable_prodMk_left)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦
          (le_of_eq (abs_abs _)).trans (abs_spread_le hρ (rowBox_le hx n t ω) _ _))
    have a4 : ∀ᵐ ω ∂law, |spread ρ (z + 1) k (rowBox K n t (x, ω))| ≤
        F ((box (K : ℝ) (bonds n)).run (fun i ↦ ρ * i) (heard n t ω)) + 2 := by
      filter_upwards [ae_good] with ω hω
      have b1 := abs_spread_run_le hx hev (bonds n) (heard n t ω) z k
      have b2 := abs_spread_le hρ (rowBox_le hx n t ω) (z + 1) k
      rw [rowBox_of_good hω] at b2 ⊢
      have b1' : |spread ρ (z + 1) k ((rowRings K (bonds n)).run x (heard n t ω))| ≤
          G ((box (K : ℝ) (bonds n)).run (fun i ↦ ρ * i) (heard n t ω)) + 2 :=
        b1.trans_eq (congrArg (· + 2) (pow_one _).symm)
      have b2' : |spread ρ (z + 1) k ((rowRings K (bonds n)).run x (heard n t ω))| ≤ B := b2
      have b3 : |spread ρ (z + 1) k ((rowRings K (bonds n)).run x (heard n t ω))| - 2 ≤
          F ((box (K : ℝ) (bonds n)).run (fun i ↦ ρ * i) (heard n t ω)) :=
        le_min (sub_le_iff_le_add.2 b1') (by linarith)
      linarith
    have a5 : ∫ ω, |spread ρ (z + 1) k (rowBox K n t (x, ω))| ∂law ≤
        ∫ ω, (F ((box (K : ℝ) (bonds n)).run (fun i ↦ ρ * i) (heard n t ω)) + 2) ∂law :=
      integral_mono_ae i2 (i1.add (integrable_const 2)) a4
    have a6 : ∫ ω, (F ((box (K : ℝ) (bonds n)).run (fun i ↦ ρ * i) (heard n t ω)) + 2) ∂law =
        (box (K : ℝ) (bonds n)).semi t F (fun i ↦ ρ * i) + 2 := by
      rw [integral_add i1 (integrable_const 2), a3, integral_const, probReal_univ, one_smul]
    rw [a6] at a5
    linarith
  -- the limit
  have h2 : Tendsto (fun n : ℕ ↦ ∫ ω, |spread ρ (z + 1) k (rowBox K n t (x, ω))| ∂law) atTop
      (𝓝 (∫ ω, |spread ρ (z + 1) k (rowAfter K t (x, ω))| ∂law)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) (fun n ↦ ?_) (integrable_const _)
      (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · exact (hms.comp
        ((measurable_rowBox K n t).comp measurable_prodMk_left)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_abs]
      exact abs_spread_le hρ (rowBox_le hx n t ω) _ _
    · have h3 : Tendsto (fun n : ℕ ↦ rowBox K n t (x, ω)) atTop (𝓝 (rowAfter K t (x, ω))) :=
        tendsto_rowBox tendsto_const_nhds K t ω
      exact ((continuous_abs.comp (continuous_spread ρ (z + 1) k)).tendsto _).comp h3
  exact le_of_tendsto h2 h1

end GroupApproximation.KExclusion.Equilibrium
