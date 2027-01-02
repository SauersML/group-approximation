/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Donsker.TasepHeight
public import FiniteRangeExclusion.Growth.Rings.Order

/-!
# Independent sites are stationary for TASEP on the line, at every density

The product of one law `ν` on the sites is invariant (`map_state_product`), and the mean number of
particles which have jumped from `-1` to `0` by time `t` is at most `ρ (1 - ρ) t`, where `ρ` is the
density (`integral_flux_le`).

For the process in which only the clocks of a box ring, the generator integrated against the
product measure leaves two boundary terms. They vanish as the box grows, because the values near
`0` hardly depend on the sites far away.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Tasep

open FiniteRangeExclusion FiniteRangeExclusion.Bridge FiniteRangeExclusion.Donsker
  FiniteRangeExclusion.Growth

/-- Independent sites with the law `ν`. -/
noncomputable def productLaw (ν : Measure Bool) : Measure Config :=
  Measure.infinitePi fun _ : ℤ => ν

/-- The density. -/
noncomputable def density (ν : Measure Bool) : ℝ := ν.real {true}

instance isProbabilityMeasure_productLaw (ν : Measure Bool) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (productLaw ν) := by
  unfold productLaw
  infer_instance

variable (ν : Measure Bool) [IsProbabilityMeasure ν]

/-! ## Symmetries of the product measure -/

theorem measurePreserving_swap (a b : ℤ) :
    MeasurePreserving (fun η : Config => fun y => η (Equiv.swap a b y))
      (productLaw ν) (productLaw ν) := by
  have m : Measurable fun η : Config => fun y => η (Equiv.swap a b y) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  refine ⟨m, ?_⟩
  unfold productLaw
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply m (MeasurableSet.pi s.countable_toSet ht)]
  have e : (fun η : Config => fun y => η (Equiv.swap a b y)) ⁻¹' Set.pi (↑s) t =
      Set.pi (↑(s.image (Equiv.swap a b))) (fun y => t (Equiv.swap a b y)) := by
    ext η
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_image, Set.forall_mem_image,
      Equiv.swap_apply_self]
  rw [e, Measure.infinitePi_pi (fun _ : ℤ => ν)
    (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      rw [Equiv.swap_apply_self]
      exact ht z hz),
    Finset.prod_image (Equiv.swap a b).injective.injOn]
  exact Finset.prod_congr rfl fun y _ => by rw [Equiv.swap_apply_self]

theorem measurable_updateAt (e : ℤ) :
    Measurable fun q : Bool × Config => Function.update q.2 e q.1 := by
  refine Measurable.of_eval fun y => ?_
  by_cases h : y = e
  · subst h
    simp only [Function.update_self]
    exact measurable_fst
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply y).comp measurable_snd

theorem measurePreserving_updateAt (e : ℤ) :
    MeasurePreserving (fun q : Bool × Config => Function.update q.2 e q.1)
      (ν.prod (productLaw ν)) (productLaw ν) := by
  refine ⟨measurable_updateAt e, ?_⟩
  unfold productLaw
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (measurable_updateAt e) (MeasurableSet.pi s.countable_toSet ht)]
  have pre : (fun q : Bool × Config => Function.update q.2 e q.1) ⁻¹' Set.pi (↑s) t =
      (if e ∈ s then t e else univ) ×ˢ Set.pi (↑(s.erase e)) t := by
    ext ⟨b, η⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨?_, fun y hy => ?_⟩
      · split_ifs with he
        · simpa using h e he
        · exact mem_univ _
      · simpa [Function.update_of_ne hy.1] using h y hy.2
    · rintro ⟨h1, h2⟩ y hy
      by_cases c : y = e
      · subst c
        rw [if_pos hy] at h1
        simpa using h1
      · rw [Function.update_of_ne c]
        exact h2 y ⟨c, hy⟩
  rw [pre, Measure.prod_prod,
    Measure.infinitePi_pi (fun _ : ℤ => ν) (fun y hy => ht y (Finset.mem_of_mem_erase hy))]
  by_cases he : e ∈ s
  · rw [if_pos he]
    exact Finset.mul_prod_erase s (fun y => ν (t y)) he
  · rw [if_neg he, measure_univ, one_mul, Finset.erase_eq_of_notMem he]

/-- The indicator of a particle at `x`. -/
noncomputable def occ (x : ℤ) (η : Config) : ℝ := if η x = true then 1 else 0

theorem measurable_occ (x : ℤ) : Measurable (occ x) :=
  (measurable_of_finite (fun b : Bool => if b = true then (1 : ℝ) else 0)).comp
    (measurable_pi_apply x)

theorem abs_occ_le (x : ℤ) (η : Config) : |occ x η| ≤ 1 := by
  unfold occ
  split_ifs <;> simp

theorem integral_bool_centred :
    ∫ b, ((if b = true then (1 : ℝ) else 0) - density ν) ∂ν = 0 := by
  have e : (fun b : Bool => if b = true then (1 : ℝ) else 0) = ({true} : Set Bool).indicator 1 := by
    funext b
    cases b <;> simp
  rw [integral_sub Integrable.of_finite (integrable_const _), e,
    integral_indicator_one (measurableSet_singleton true), integral_const, probReal_univ,
    one_smul, density, sub_self]

theorem density_nonneg : 0 ≤ density ν := measureReal_nonneg

theorem density_le_one : density ν ≤ 1 := measureReal_le_one

/-- A function which hardly depends on the site `e` is almost uncorrelated with it. -/
theorem abs_integral_mul_occ_le (e : ℤ) {H : Config → ℝ} (hH : Measurable H) {B D : ℝ}
    (hB : ∀ η, |H η| ≤ B)
    (hD : ∀ η b, |H (Function.update η e b) - H (Function.update η e false)| ≤ D) :
    |∫ η, H η * (occ e η - density ν) ∂(productLaw ν)| ≤ D := by
  have mp := measurePreserving_updateAt ν e
  set F : Config → ℝ := fun η => H η * (occ e η - density ν) with hF
  have mF : Measurable F := hH.mul ((measurable_occ e).sub_const _)
  set c : Bool → ℝ := fun b => (if b = true then (1 : ℝ) else 0) - density ν with hc
  have bc : ∀ b, |c b| ≤ 1 := by
    intro b
    have h0 := density_nonneg ν
    have h1 := density_le_one ν
    rw [abs_le]
    cases b <;> simp only [hc, Bool.false_eq_true, if_false, if_true] <;> constructor <;> linarith
  have Fu : ∀ q : Bool × Config, F (Function.update q.2 e q.1)
      = H (Function.update q.2 e q.1) * c q.1 := by
    intro q
    simp [hF, hc, occ]
  have e1 : ∫ η, F η ∂(productLaw ν)
      = ∫ q, H (Function.update q.2 e q.1) * c q.1 ∂(ν.prod (productLaw ν)) := by
    conv_lhs => rw [← mp.map_eq]
    rw [integral_map mp.measurable.aemeasurable mF.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ Fu)
  have m0 : Measurable fun η : Config => H (Function.update η e false) :=
    hH.comp ((measurable_updateAt e).comp (measurable_const.prodMk measurable_id))
  have mc : Measurable fun q : Bool × Config => c q.1 :=
    (measurable_of_finite c).comp measurable_fst
  have i1 : Integrable (fun q : Bool × Config => H (Function.update q.2 e q.1) * c q.1)
      (ν.prod (productLaw ν)) := by
    refine Integrable.of_bound ((hH.comp (measurable_updateAt e)).mul mc).aestronglyMeasurable
      (B * 1) (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB _) (bc _) (abs_nonneg _) ((abs_nonneg _).trans (hB q.2))
  have i2 : Integrable (fun q : Bool × Config => c q.1 * H (Function.update q.2 e false))
      (ν.prod (productLaw ν)) := by
    refine Integrable.of_bound (mc.mul (m0.comp measurable_snd)).aestronglyMeasurable
      (1 * B) (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (bc _) (hB _) (abs_nonneg _) zero_le_one
  have zero : ∫ q, c q.1 * H (Function.update q.2 e false) ∂(ν.prod (productLaw ν)) = 0 := by
    rw [integral_prod_mul c fun η => H (Function.update η e false)]
    rw [show ∫ b, c b ∂ν = 0 from integral_bool_centred ν, zero_mul]
  rw [e1]
  have split : ∫ q, H (Function.update q.2 e q.1) * c q.1 ∂(ν.prod (productLaw ν))
      = ∫ q, (H (Function.update q.2 e q.1) * c q.1
          - c q.1 * H (Function.update q.2 e false)) ∂(ν.prod (productLaw ν)) := by
    rw [integral_sub i1 i2, zero, sub_zero]
  rw [split]
  have bnd : ∀ q : Bool × Config, ‖H (Function.update q.2 e q.1) * c q.1
      - c q.1 * H (Function.update q.2 e false)‖ ≤ D := by
    intro q
    rw [Real.norm_eq_abs, mul_comm (c q.1), ← sub_mul, abs_mul]
    have := mul_le_mul (hD q.2 q.1) (bc q.1) (abs_nonneg _) ((abs_nonneg _).trans (hD q.2 q.1))
    rwa [mul_one] at this
  have := norm_integral_le_of_norm_le_const (μ := ν.prod (productLaw ν)) (ae_of_all _ bnd)
  simpa using this

/-! ## The box processes as chains -/

section Box

variable (N : ℕ)

/-- The number of clocks of the box, less one. -/
noncomputable abbrev boxSize : ℕ := (boxSet jumpOne N).card - 1

/-- The clocks of the box. -/
noncomputable abbrev clk : Fin (boxSize N + 1) → ℤ × ℤ := boxClock jumpOne_nonempty N

theorem bound_jumpOne : (exclusion jumpOne).bound = 1 := by
  change ∑ v ∈ jumpOne.support, (jumpOne v : ℝ) = 1
  rw [jumpOne_support, Finset.sum_singleton]
  simp [jumpOne]

theorem range_jumpOne : Bridge.range jumpOne = 1 := by
  unfold Bridge.range
  rw [jumpOne_support]
  simp

theorem clk_snd (k : Fin (boxSize N + 1)) : (clk N k).2 = 1 := by
  have := ((isBox jumpOne_nonempty N).mem (clk N k)).1 ⟨k, rfl⟩
  have h2 := this.2
  rw [jumpOne_support, Finset.mem_singleton] at h2
  exact h2

theorem accept_clk (k : Fin (boxSize N + 1)) : accept (clk N) jumpOne k = 1 := by
  unfold accept
  rw [clk_snd, bound_jumpOne]
  simp [jumpOne]

/-- A sum over the clocks of the box is a sum over the places. -/
theorem sum_clk (F : ℤ → ℝ) :
    ∑ k, F (clk N k).1 = ∑ x ∈ Finset.Icc (-(N : ℤ)) N, F x := by
  have box := isBox jumpOne_nonempty N
  have inj : Function.Injective fun k => (clk N k).1 := by
    intro a b h
    exact box.injective (Prod.ext h (by rw [clk_snd, clk_snd]))
  have img : Finset.univ.image (fun k => (clk N k).1) = Finset.Icc (-(N : ℤ)) N := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨k, rfl⟩
      have := ((box.mem (clk N k)).1 ⟨k, rfl⟩).1
      change -(N : ℤ) ≤ (clk N k).1 ∧ (clk N k).1 ≤ N
      omega
    · intro h
      obtain ⟨k, hk⟩ := (box.mem (x, 1)).2 ⟨by
        change x.natAbs ≤ N
        omega, by rw [jumpOne_support]; exact Finset.mem_singleton_self _⟩
      exact ⟨k, by rw [show clk N k = (x, 1) from hk]⟩
  rw [← img, Finset.sum_image inj.injOn]

/-- The mean of `g` over the clocks of the box after time `s`, from the state `S`. -/
noncomputable def boxMean (g : Config × ℤ → ℝ) (s : ℝ) (S : Config × ℤ) : ℝ :=
  ∫ w, g (stateAt (accept (clk N) jumpOne) (jumpMove (clk N)) s S w) ∂(waitLaw (boxSize N))

/-- The chain of the box, on the countable space of changes of `η`. -/
noncomputable def boxRings (η : Config) : Rings (Finset ℤ × ℤ) (Fin (boxSize N + 1)) :=
  rulesOf (accept (clk N) jumpOne) (orbMove (clk N) η) 1

theorem boxRings_rate (η : Config) (k : Fin (boxSize N + 1)) : (boxRings N η).rate k = 1 := by
  change (1 : ℝ) * accept (clk N) jumpOne k = 1
  rw [accept_clk, one_mul]

theorem boxRings_nonneg (η : Config) : (boxRings N η).Nonneg := fun k => by
  rw [boxRings_rate]
  exact zero_le_one

/-- The mean over the clocks is the semigroup of the chain. -/
theorem semi_boxRings {g : Config × ℤ → ℝ} {B : ℝ} (hg : ∀ S, 0 ≤ g S ∧ g S ≤ B) (hB : 1 ≤ B)
    (η : Config) {s : ℝ} (hs : 0 ≤ s) (z : Finset ℤ × ℤ) :
    (boxRings N η).semi s (fun z => g (orbit η z)) z = boxMean N g s (orbit η z) := by
  set f : Finset ℤ × ℤ → ℝ := fun z => g (orbit η z) with hf
  have ha : ∀ k, 0 ≤ accept (clk N) jumpOne k ∧ accept (clk N) jumpOne k ≤ 1 := by
    intro k
    rw [accept_clk]
    exact ⟨zero_le_one, le_rfl⟩
  have hl : ∀ x ∈ [(s, f)], 0 ≤ x.1 ∧ ∀ y, 0 ≤ x.2 y ∧ x.2 y ≤ B := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨hs, fun y => hg _⟩
  have i := lintegral_walk (accept (clk N) jumpOne) (orbMove (clk N) η) ha zero_le_one hB
    (g := 1) (fun _ => ⟨zero_le_one, hB⟩) _ hl z
  have le := (later_bounds (accept (clk N) jumpOne) (orbMove (clk N) η) (fun k => (ha k).1)
    zero_le_one hB (g := 1) (fun _ => ⟨zero_le_one, hB⟩) _ hl z).1
  have e : (rulesOf (accept (clk N) jumpOne) (orbMove (clk N) η) 1).later [(s, f)] 1 =
      (boxRings N η).semi s f := by
    change (boxRings N η).semi s (fun x => f x * 1) = _
    simp only [mul_one]
  rw [e] at i le
  have m1 : Measurable fun w : Waits (boxSize N) =>
      f (stateAt (accept (clk N) jumpOne) (orbMove (clk N) η) (1 * s) z w) := by
    letI : MeasurableSpace (Finset ℤ × ℤ) := ⊤
    exact (measurable_from_top (f := f)).comp (measurable_stateAt _ _ _ _)
  have e3 : boxMean N g s (orbit η z) =
      ∫ w, f (stateAt (accept (clk N) jumpOne) (orbMove (clk N) η) (1 * s) z w)
        ∂(waitLaw (boxSize N)) := by
    unfold boxMean
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [hf, orbit_stateAt, one_mul]
  rw [e3, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => (hg _).1)
    m1.aestronglyMeasurable]
  have e2 : ∫⁻ w, ENNReal.ofReal
        (f (stateAt (accept (clk N) jumpOne) (orbMove (clk N) η) (1 * s) z w))
        ∂(waitLaw (boxSize N)) =
      ∫⁻ w, Bridge.walk (accept (clk N) jumpOne) (orbMove (clk N) η) 1 1 [(s, f)] z w
        ∂(waitLaw (boxSize N)) :=
    lintegral_congr fun w => by simp [Bridge.walk]
  rw [e2, i, ENNReal.toReal_ofReal le]

/-- The mean over the clocks of the box is the mean over all clocks of the box process. -/
theorem boxMean_eq_runFinite {g : Config × ℤ → ℝ} (hg : Measurable g) {s : ℝ} (hs : 0 ≤ s)
    (η : Config) :
    boxMean N g s (η, 0) = ∫ ω, g (runFinite (exclusion jumpOne) ω N s η) ∂(clockLaw ℤ) := by
  have box := isBox jumpOne_nonempty N
  have mp := Bridge.measurePreserving_pick (clk N) box.injective
  have m1 : Measurable fun w : Waits (boxSize N) =>
      g (stateAt (accept (clk N) jumpOne) (jumpMove (clk N)) s (η, 0) w) := by
    have key : ∀ w, stateAt (accept (clk N) jumpOne) (jumpMove (clk N)) s (η, 0) w
        = orbit η (stateAt (accept (clk N) jumpOne) (orbMove (clk N) η) s (∅, 0) w) := by
      intro w
      rw [orbit_stateAt]
      congr 2
      all_goals
        unfold orbit
        exact Prod.ext (funext fun y => by simp [flipSites]) rfl
    simp only [key]
    letI : MeasurableSpace (Finset ℤ × ℤ) := ⊤
    exact (measurable_from_top (f := fun z => g (orbit η z))).comp (measurable_stateAt _ _ _ _)
  unfold boxMean
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable m1.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_runFinite_eq jumpOne_nonempty N hs] with ω h
  rw [h.2 η, bound_jumpOne, one_mul]

end Box

/-! ## Convergence of the box processes -/

set_option maxHeartbeats 1000000 in
/-- The box process and the process on the line have almost the same mean. -/
theorem abs_boxMean_sub_le {g : Config × ℤ → ℝ} (hg : Measurable g) {B L : ℝ}
    (hB : ∀ S, |g S| ≤ B) (loc : ∀ S S' : Config × ℤ, AgreeOn L S S' → g S = g S') {s : ℝ}
    (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : Config) (N : ℕ),
      |boxMean N g s (η, 0) - ∫ ω, g (state (exclusion jumpOne) ω s η) ∂(clockLaw ℤ)|
        ≤ 2 * B * (C * Real.exp (-(N : ℝ))) := by
  have := isProbabilityMeasure_clockLaw ℤ
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB (fun _ => false, 0))
  obtain ⟨C, C0, h⟩ := Bridge.measure_state_ne jumpOne_nonempty hs L
  refine ⟨C, C0, fun η N => ?_⟩
  have m1 : Measurable fun ω : Marks ℤ => g (runFinite (exclusion jumpOne) ω N s η) :=
    hg.comp ((measurable_runFinite _ (measurable_rate_exclusion jumpOne) N s).comp
      (measurable_const.prodMk measurable_id))
  have m2 : Measurable fun ω : Marks ℤ => g (state (exclusion jumpOne) ω s η) :=
    hg.comp ((measurable_state _ (measurable_rate_exclusion jumpOne) s).comp
      (measurable_const.prodMk measurable_id))
  have i1 : Integrable (fun ω => g (runFinite (exclusion jumpOne) ω N s η)) (clockLaw ℤ) :=
    Integrable.of_bound m1.aestronglyMeasurable B (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hB _)
  have i2 : Integrable (fun ω => g (state (exclusion jumpOne) ω s η)) (clockLaw ℤ) :=
    Integrable.of_bound m2.aestronglyMeasurable B (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hB _)
  rw [boxMean_eq_runFinite N hg hs, ← integral_sub i1 i2]
  set E : Set (Marks ℤ) := toMeasurable (clockLaw ℤ)
    {ω | ¬ AgreeOn L (runFinite (exclusion jumpOne) ω N s η)
      (state (exclusion jumpOne) ω s η)} with hE
  have Em : MeasurableSet E := measurableSet_toMeasurable _ _
  have Ep : (clockLaw ℤ).real E ≤ C * Real.exp (-(N : ℝ)) := by
    unfold Measure.real
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [hE, measure_toMeasurable]
    exact h η N
  have pt : ∀ ω, ‖g (runFinite (exclusion jumpOne) ω N s η)
      - g (state (exclusion jumpOne) ω s η)‖ ≤ E.indicator (fun _ => 2 * B) ω := by
    intro ω
    by_cases c : ω ∈ E
    · rw [indicator_of_mem c, Real.norm_eq_abs, two_mul]
      exact (abs_sub _ _).trans (add_le_add (hB _) (hB _))
    · have a : AgreeOn L (runFinite (exclusion jumpOne) ω N s η)
          (state (exclusion jumpOne) ω s η) := by
        by_contra na
        exact c (subset_toMeasurable _ _ na)
      rw [indicator_of_notMem c, loc _ _ a, sub_self, norm_zero]
  refine (norm_integral_le_of_norm_le ((integrable_const _).indicator Em)
    (ae_of_all _ pt)).trans ?_
  rw [integral_indicator_const _ Em, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left Ep (by positivity)

theorem tendsto_exp_neg_nat_mul (B C : ℝ) :
    Tendsto (fun N : ℕ => 2 * B * (C * Real.exp (-(N : ℝ)))) atTop (𝓝 0) := by
  have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul
    (2 * B * C)
  rw [mul_zero] at this
  refine this.congr fun N => ?_
  simp only [Function.comp]
  ring

/-- Far away sites hardly matter for the box process. -/
theorem abs_boxMean_update_le {g : Config × ℤ → ℝ} (hg : Measurable g) {B L : ℝ}
    (hB : ∀ S, |g S| ≤ B) (loc : ∀ S S' : Config × ℤ, AgreeOn L S S' → g S = g S') {s : ℝ}
    (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → L ≤ (N : ℝ) - 1 →
      ∀ (e : ℤ), (N : ℤ) ≤ e.natAbs → ∀ (η : Config) (b : Bool),
      |boxMean N g s (Function.update η e b, 0) - boxMean N g s (Function.update η e false, 0)|
        ≤ 2 * (2 * B * (C * Real.exp (-(N : ℝ))))
          + 2 * (2 * B * (C * Real.exp (-((N - 2 : ℕ) : ℝ)))) := by
  have := isProbabilityMeasure_clockLaw ℤ
  obtain ⟨C, C0, h⟩ := abs_boxMean_sub_le hg hB loc hs
  refine ⟨C, C0, fun N hN hL e he η b => ?_⟩
  set η₁ := Function.update η e b with h1
  set η₂ := Function.update η e false with h2
  set K := N - 2 with hK
  have KN : ((K : ℕ) : ℝ) + (Bridge.range jumpOne : ℝ) = (N : ℝ) - 1 := by
    rw [range_jumpOne, hK, Nat.cast_sub hN]
    push_cast
    ring
  have same : boxMean K g s (η₁, 0) = boxMean K g s (η₂, 0) := by
    rw [boxMean_eq_runFinite K hg hs, boxMean_eq_runFinite K hg hs]
    refine integral_congr_ae ?_
    filter_upwards [ae_box_agree jumpOne_nonempty K hs (L := (N : ℝ) - 1) KN.le] with ω hω
    have agr : ∀ y : ℤ, |(y : ℝ)| ≤ (N : ℝ) - 1 → η₁ y = η₂ y := by
      intro y hy
      have ne : y ≠ e := by
        rintro rfl
        have : ((y.natAbs : ℕ) : ℝ) ≤ (N : ℝ) - 1 := by
          rwa [Nat.cast_natAbs, Int.cast_abs]
        have c : (N : ℝ) ≤ (y.natAbs : ℝ) := by exact_mod_cast he
        linarith
      rw [h1, h2, Function.update_of_ne ne, Function.update_of_ne ne]
    have a := hω η₁ η₂ agr
    exact loc _ _ ⟨fun y hy => a.1 y (hy.trans hL), a.2⟩
  have t1 := h η₁ N
  have t2 := h η₁ K
  have t3 := h η₂ K
  have t4 := h η₂ N
  have far : ∫ ω, g (state (exclusion jumpOne) ω s η₁) ∂(clockLaw ℤ)
      - ∫ ω, g (state (exclusion jumpOne) ω s η₂) ∂(clockLaw ℤ)
      ≤ 2 * (2 * B * (C * Real.exp (-(K : ℝ)))) ∧
      -(2 * (2 * B * (C * Real.exp (-(K : ℝ))))) ≤
        ∫ ω, g (state (exclusion jumpOne) ω s η₁) ∂(clockLaw ℤ)
        - ∫ ω, g (state (exclusion jumpOne) ω s η₂) ∂(clockLaw ℤ) := by
    rw [abs_le] at t2 t3
    constructor <;> linarith [t2.1, t2.2, t3.1, t3.2]
  rw [abs_le] at t1 t4 ⊢
  constructor <;> linarith [t1.1, t1.2, t4.1, t4.2, far.1, far.2]

/-! ## Invariance -/

section Invariance

variable {f : Config → ℝ} (hf : Measurable f) {B L : ℝ} (hB : ∀ η, 0 ≤ f η ∧ f η ≤ B)
  (hB1 : 1 ≤ B) (loc : ∀ η η' : Config, (∀ y : ℤ, |(y : ℝ)| ≤ L → η y = η' y) → f η = f η')

/-- The mean of `f` of the configuration of the box process. -/
noncomputable def configMean (f : Config → ℝ) (N : ℕ) (s : ℝ) (η : Config) : ℝ :=
  (boxRings N η).semi s (fun z => f (flipSites η z.1)) (∅, 0)

theorem configMean_eq (hB : ∀ η, 0 ≤ f η ∧ f η ≤ B) (hB1 : 1 ≤ B) (N : ℕ) {s : ℝ}
    (hs : 0 ≤ s) (η : Config) :
    configMean f N s η = boxMean N (fun S => f S.1) s (η, 0) := by
  have := semi_boxRings N (g := fun S => f S.1) (fun S => hB S.1) hB1 η hs (∅, 0)
  have e : orbit η (∅, 0) = (η, 0) := by
    unfold orbit
    refine Prod.ext (funext fun y => ?_) rfl
    simp [flipSites]
  rw [e] at this
  exact this

theorem tame_config (hB : ∀ η, 0 ≤ f η ∧ f η ≤ B) (N : ℕ) (η : Config) :
    (boxRings N η).Tame fun z => f (flipSites η z.1) :=
  Rings.tame_of_bounded (M := B) fun z => by
    rw [abs_of_nonneg (hB _).1]; exact (hB _).2

theorem abs_configMean_le (hB : ∀ η, 0 ≤ f η ∧ f η ≤ B) (N : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (η : Config) : |configMean f N s η| ≤ B :=
  Rings.abs_semi_le (boxRings_nonneg N η) hs (fun z => by
    rw [abs_of_nonneg (hB _).1]; exact (hB _).2) _

theorem measurable_configMean (hf : Measurable f) (hB : ∀ η, 0 ≤ f η ∧ f η ≤ B) (hB1 : 1 ≤ B)
    (N : ℕ) {s : ℝ} (hs : 0 ≤ s) : Measurable (configMean f N s) := by
  have := isProbabilityMeasure_clockLaw ℤ
  have e : configMean f N s = fun η =>
      ∫ ω, f (runFinite (exclusion jumpOne) ω N s η).1 ∂(clockLaw ℤ) := by
    funext η
    rw [configMean_eq hB hB1 N hs, boxMean_eq_runFinite N (g := fun S => f S.1)
      (hf.comp measurable_fst) hs]
  rw [e]
  have m : Measurable fun q : Config × Marks ℤ =>
      f (runFinite (exclusion jumpOne) q.2 N s q.1).1 :=
    hf.comp (measurable_fst.comp (measurable_runFinite _ (measurable_rate_exclusion jumpOne) N s))
  exact (m.stronglyMeasurable.integral_prod_right' (ν := clockLaw ℤ)).measurable

/-- The state after the ring of clock `k`, as a configuration. -/
theorem flipSites_orbMove (N : ℕ) (η : Config) (k : Fin (boxSize N + 1)) :
    flipSites η (orbMove (clk N) η k (∅, 0)).1 =
      if η (clk N k).1 = true ∧ η ((clk N k).1 + 1) = false then
        fun y => η (Equiv.swap (clk N k).1 ((clk N k).1 + 1) y)
      else η := by
  have e : (orbit η (orbMove (clk N) η k (∅, 0))).1 = (jumpMove (clk N) k (η, 0)).1 := by
    rw [orbit_orbMove]
    congr 2
    all_goals
      unfold orbit
      exact Prod.ext (funext fun y => by simp [flipSites]) rfl
  change flipSites η (orbMove (clk N) η k (∅, 0)).1 = _ at e
  rw [e]
  unfold jumpMove
  rw [clk_snd]
  dsimp only
  set x := (clk N k).1
  split_ifs with h
  · funext y
    unfold flipSites
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases c1 : y = x
    · subst c1
      rw [if_pos (Or.inl rfl), Equiv.swap_apply_left, h.1, h.2]
      rfl
    by_cases c2 : y = x + 1
    · subst c2
      rw [if_pos (Or.inr rfl), Equiv.swap_apply_right, h.1, h.2]
      rfl
    rw [if_neg (by tauto), Equiv.swap_apply_of_ne_of_ne c1 c2]
  · rfl

/-- The derivative of the mean of the box process. -/
theorem hasDerivAt_configMean (hf : Measurable f) (hB : ∀ η, 0 ≤ f η ∧ f η ≤ B)
    (hB1 : 1 ≤ B) (N : ℕ) (η : Config) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun u => configMean f N u η)
      (∑ x ∈ Finset.Icc (-(N : ℤ)) N,
        ((if η x = true ∧ η (x + 1) = false then
            configMean f N s (fun y => η (Equiv.swap x (x + 1) y)) else configMean f N s η)
          - configMean f N s η)) s := by
  have tm := tame_config hB N η
  have d := Rings.hasDerivAt_semi tm s ((∅, 0) : Finset ℤ × ℤ)
  rw [← Rings.gen_semi tm s, Rings.gen_apply] at d
  refine d.congr_deriv ?_
  have each : ∀ k : Fin (boxSize N + 1),
      (boxRings N η).semi s (fun z => f (flipSites η z.1)) ((boxRings N η).move k (∅, 0))
        = (if η (clk N k).1 = true ∧ η ((clk N k).1 + 1) = false then
            configMean f N s (fun y => η (Equiv.swap (clk N k).1 ((clk N k).1 + 1) y))
          else configMean f N s η) := by
    intro k
    have mv : (boxRings N η).move k (∅, 0) = orbMove (clk N) η k (∅, 0) := by
      rfl
    have := semi_boxRings N (g := fun S => f S.1) (fun S => hB S.1) hB1 η hs
      (orbMove (clk N) η k (∅, 0))
    rw [mv]
    refine this.trans ?_
    have shift : boxMean N (fun S => f S.1) s (orbit η (orbMove (clk N) η k (∅, 0)))
        = boxMean N (fun S => f S.1) s
          (flipSites η (orbMove (clk N) η k (∅, 0)).1, 0) := by
      have box := isBox jumpOne_nonempty N
      unfold boxMean
      refine integral_congr_ae ?_
      filter_upwards [ae_exists_hist (n := boxSize N) hs] with w ⟨l, hl⟩
      rw [stateAt_shiftFlux (clk N) hl]
      rfl
    rw [shift, ← configMean_eq hB hB1 N hs, flipSites_orbMove]
    split_ifs <;> rfl
  have base : (boxRings N η).semi s (fun z => f (flipSites η z.1)) (∅, 0)
      = configMean f N s η := rfl
  have key := sum_clk N fun x =>
    ((if η x = true ∧ η (x + 1) = false then
        configMean f N s (fun y => η (Equiv.swap x (x + 1) y)) else configMean f N s η)
      - configMean f N s η)
  rw [← key]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [boxRings_rate, one_mul, each k, base]

set_option maxHeartbeats 1600000 in
/-- The generator against the product measure leaves the two boundary terms. -/
theorem integral_generator {H : Config → ℝ} (hH : Measurable H) (hHB : ∀ η, |H η| ≤ B) (N : ℕ) :
    ∫ η, ∑ x ∈ Finset.Icc (-(N : ℤ)) N,
        ((if η x = true ∧ η (x + 1) = false then H (fun y => η (Equiv.swap x (x + 1) y))
          else H η) - H η) ∂(productLaw ν)
      = ∫ η, H η * (occ (N + 1) η - occ (-(N : ℤ)) η) ∂(productLaw ν) := by
  have integrableH : ∀ F : Config → ℝ, Measurable F → (∀ η, |F η| ≤ B) →
      Integrable F (productLaw ν) := fun F mF bF =>
    Integrable.of_bound mF.aestronglyMeasurable B (ae_of_all _ fun η => by
      rw [Real.norm_eq_abs]; exact bF η)
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hHB fun _ => false)
  have one : ∀ x : ℤ,
      Integrable (fun η => (if η x = true ∧ η (x + 1) = false then
          H (fun y => η (Equiv.swap x (x + 1) y)) else H η) - H η) (productLaw ν) ∧
      ∫ η, ((if η x = true ∧ η (x + 1) = false then H (fun y => η (Equiv.swap x (x + 1) y))
          else H η) - H η) ∂(productLaw ν)
        = ∫ η, H η * occ (x + 1) η ∂(productLaw ν) - ∫ η, H η * occ x η ∂(productLaw ν) := by
    intro x
    have mp := measurePreserving_swap ν x (x + 1)
    set A : Config → ℝ := fun η => occ x η * (1 - occ (x + 1) η) with hA
    set A' : Config → ℝ := fun η => occ (x + 1) η * (1 - occ x η) with hA'
    have mA : Measurable A := (measurable_occ x).mul (measurable_const.sub (measurable_occ _))
    have mA' : Measurable A' := (measurable_occ _).mul (measurable_const.sub (measurable_occ _))
    have A01 : ∀ η, |A η| ≤ 1 ∧ |A' η| ≤ 1 := by
      intro η
      constructor <;> simp only [hA, hA', occ] <;> split_ifs <;> norm_num
    have msw : Measurable fun η : Config => H (fun y => η (Equiv.swap x (x + 1) y)) :=
      hH.comp mp.measurable
    have bmul : ∀ F G : Config → ℝ, (∀ η, |F η| ≤ 1) → (∀ η, |G η| ≤ B) →
        ∀ η, |F η * G η| ≤ B := fun F G hF hG η => by
      rw [abs_mul]
      exact (mul_le_mul (hF η) (hG η) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
    have i1 : Integrable (fun η => A η * H (fun y => η (Equiv.swap x (x + 1) y)))
        (productLaw ν) :=
      integrableH _ (mA.mul msw) (bmul _ _ (fun η => (A01 η).1) fun η => hHB _)
    have i2 : Integrable (fun η => A η * H η) (productLaw ν) :=
      integrableH _ (mA.mul hH) (bmul _ _ (fun η => (A01 η).1) hHB)
    have i3 : Integrable (fun η => A' η * H η) (productLaw ν) :=
      integrableH _ (mA'.mul hH) (bmul _ _ (fun η => (A01 η).2) hHB)
    have pt : ∀ η, (if η x = true ∧ η (x + 1) = false then
          H (fun y => η (Equiv.swap x (x + 1) y)) else H η) - H η
        = A η * H (fun y => η (Equiv.swap x (x + 1) y)) - A η * H η := by
      intro η
      simp only [hA, occ]
      cases h1 : η x <;> cases h2 : η (x + 1) <;> simp
    have change : ∫ η, A η * H (fun y => η (Equiv.swap x (x + 1) y)) ∂(productLaw ν)
        = ∫ η, A' η * H η ∂(productLaw ν) := by
      have m : Measurable fun η => A' η * H η := mA'.mul hH
      conv_rhs => rw [← mp.map_eq]
      rw [integral_map mp.measurable.aemeasurable m.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun η => ?_)
      simp only [hA, hA', occ, Equiv.swap_apply_left, Equiv.swap_apply_right]
    refine ⟨(i1.sub i2).congr (ae_of_all _ fun η => (pt η).symm), ?_⟩
    rw [integral_congr_ae (ae_of_all _ pt), integral_sub i1 i2, change, ← integral_sub i3 i2]
    have j1 : Integrable (fun η => H η * occ (x + 1) η) (productLaw ν) :=
      integrableH _ (hH.mul (measurable_occ _)) (fun η => by
        rw [mul_comm]; exact bmul _ _ (abs_occ_le _) hHB η)
    have j2 : Integrable (fun η => H η * occ x η) (productLaw ν) :=
      integrableH _ (hH.mul (measurable_occ _)) (fun η => by
        rw [mul_comm]; exact bmul _ _ (abs_occ_le _) hHB η)
    rw [← integral_sub j1 j2]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    simp only [hA, hA']
    ring
  have jx : ∀ x : ℤ, Integrable (fun η => H η * occ x η) (productLaw ν) := fun x =>
    integrableH _ (hH.mul (measurable_occ _)) (fun η => by
      rw [abs_mul]
      exact (mul_le_mul (hHB η) (abs_occ_le x η) (abs_nonneg _) B0).trans_eq (mul_one B))
  rw [integral_finsetSum _ fun x _ => (one x).1,
    Finset.sum_congr rfl fun x _ => (one x).2]
  have tele : ∀ F : ℤ → ℝ, ∀ N : ℕ,
      ∑ x ∈ Finset.Icc (-(N : ℤ)) N, (F (x + 1) - F x) = F (N + 1) - F (-(N : ℤ)) := by
    intro F N
    induction N with
    | zero => simp
    | succ N ih =>
      have e : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ)
          = insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ)
              (Finset.Icc (-(N : ℤ)) N)) := by
        ext y
        simp only [Finset.mem_Icc, Finset.mem_insert]
        push_cast
        omega
      rw [e, Finset.sum_insert (by
          simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; push_cast; omega), ih]
      have e1 : -((N + 1 : ℕ) : ℤ) + 1 = -(N : ℤ) := by push_cast; ring
      have e2 : ((N + 1 : ℕ) : ℤ) = N + 1 := by push_cast; ring
      rw [e1, e2]
      ring
  rw [tele (fun x => ∫ η, H η * occ x η ∂(productLaw ν)) N, ← integral_sub (jx _) (jx _)]
  exact integral_congr_ae (ae_of_all _ fun η => by ring)

end Invariance

/-! ## The limit of large boxes -/

section Limit

variable {f : Config → ℝ} (hf : Measurable f) {B L : ℝ} (hB : ∀ η, 0 ≤ f η ∧ f η ≤ B)
  (hB1 : 1 ≤ B) (loc : ∀ η η' : Config, (∀ y : ℤ, |(y : ℝ)| ≤ L → η y = η' y) → f η = f η')

/-- The box mean, jointly measurable in the time and the start. -/
theorem stronglyMeasurable_configMean (hf : Measurable f) (hB : ∀ η, 0 ≤ f η ∧ f η ≤ B)
    (hB1 : 1 ≤ B) (N : ℕ) :
    StronglyMeasurable (Function.uncurry fun (s : ℝ) (η : Config) =>
      configMean f N (max s 0) η) := by
  refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (fun η => ?_)
    fun s => (measurable_configMean hf hB hB1 N (le_max_right _ _)).stronglyMeasurable
  have c : Continuous fun u => configMean f N u η :=
    continuous_iff_continuousAt.2 fun u =>
      (Rings.hasDerivAt_semi (tame_config hB N η) u _).continuousAt
  exact c.comp (continuous_id.max continuous_const)

set_option maxHeartbeats 1600000 in
/-- The box mean against the product measure hardly moves. -/
theorem tendsto_integral_configMean (hf : Measurable f) (hB : ∀ η, 0 ≤ f η ∧ f η ≤ B)
    (hB1 : 1 ≤ B)
    (loc : ∀ η η' : Config, (∀ y : ℤ, |(y : ℝ)| ≤ L → η y = η' y) → f η = f η')
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N => ∫ η, configMean f N t η ∂(productLaw ν)) atTop
      (𝓝 (∫ η, f η ∂(productLaw ν))) := by
  have B0 : 0 ≤ B := zero_le_one.trans hB1
  set g : Config × ℤ → ℝ := fun S => f S.1 with hg
  have gm : Measurable g := hf.comp measurable_fst
  have gB : ∀ S, |g S| ≤ B := fun S => by
    rw [abs_of_nonneg (hB _).1]; exact (hB _).2
  have gloc : ∀ S S' : Config × ℤ, AgreeOn L S S' → g S = g S' := fun S S' h =>
    loc _ _ h.1
  set G : ℕ → ℝ → Config → ℝ := fun N s η => configMean f N (max s 0) η with hG
  have GM : ∀ N, StronglyMeasurable (Function.uncurry (G N)) := fun N =>
    stronglyMeasurable_configMean hf hB hB1 N
  have Gm : ∀ N s, Measurable (G N s) := fun N s =>
    measurable_configMean hf hB hB1 N (le_max_right _ _)
  have GB : ∀ N s η, |G N s η| ≤ B := fun N s η =>
    abs_configMean_le hB N (le_max_right _ _) η
  set H' : ℕ → ℝ → Config → ℝ := fun N s η => ∑ x ∈ Finset.Icc (-(N : ℤ)) N,
    ((if η x = true ∧ η (x + 1) = false then G N s (fun y => η (Equiv.swap x (x + 1) y))
      else G N s η) - G N s η) with hH'
  have H'M : ∀ N, Measurable (Function.uncurry (H' N)) := by
    intro N
    refine Finset.measurable_fun_sum _ fun x _ => ?_
    have m0 : Measurable fun q : ℝ × Config => G N q.1 q.2 := (GM N).measurable
    have msw : Measurable fun q : ℝ × Config =>
        G N q.1 (fun y => q.2 (Equiv.swap x (x + 1) y)) :=
      m0.comp (measurable_fst.prodMk
        (Measurable.of_eval fun y => (measurable_pi_apply _).comp measurable_snd))
    have ms : MeasurableSet {q : ℝ × Config | q.2 x = true ∧ q.2 (x + 1) = false} := by
      have a : MeasurableSet {q : ℝ × Config | q.2 x = true} :=
        MeasurableSet.preimage (measurableSet_singleton true)
          ((measurable_pi_apply x).comp measurable_snd)
      have b : MeasurableSet {q : ℝ × Config | q.2 (x + 1) = false} :=
        MeasurableSet.preimage (measurableSet_singleton false)
          ((measurable_pi_apply (x + 1)).comp measurable_snd)
      exact a.inter b
    exact (Measurable.ite ms msw m0).sub m0
  have H'B : ∀ N s η, |H' N s η| ≤ (Finset.Icc (-(N : ℤ)) N).card * (2 * B) := by
    intro N s η
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun x _ => (abs_sub _ _).trans ?_
    rw [two_mul]
    refine add_le_add ?_ (GB _ _ _)
    split_ifs <;> exact GB _ _ _
  set E : ℕ → ℝ → ℝ := fun N s => ∫ η, G N s η * (occ (N + 1) η - occ (-(N : ℤ)) η)
    ∂(productLaw ν) with hE
  have step : ∀ N, ∫ η, configMean f N t η ∂(productLaw ν) - ∫ η, f η ∂(productLaw ν)
      = ∫ s in Ioc 0 t, E N s := by
    intro N
    have ftc : ∀ η, configMean f N t η - f η = ∫ s in Ioc 0 t, H' N s η := by
      intro η
      have d : ∀ s ∈ uIcc 0 t, HasDerivAt (fun u => configMean f N u η) (H' N s η) s := by
        intro s hs
        rw [uIcc_of_le ht] at hs
        have := hasDerivAt_configMean hf hB hB1 N η hs.1
        simpa only [hH', hG, max_eq_left hs.1] using this
      have ii : IntervalIntegrable (fun s => H' N s η) volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
        refine Integrable.of_bound ((H'M N).comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          ((Finset.Icc (-(N : ℤ)) N).card * (2 * B)) (ae_of_all _ fun s => ?_)
        rw [Real.norm_eq_abs]
        exact H'B N s η
      have key := intervalIntegral.integral_eq_sub_of_hasDerivAt d ii
      rw [intervalIntegral.integral_of_le ht] at key
      have z : configMean f N 0 η = f η := by
        unfold configMean
        rw [Rings.semi_zero (tame_config hB N η)]
        congr 1
        all_goals exact funext fun y => by simp [flipSites]
      rw [key, z]
    have i1 : Integrable (fun η => configMean f N t η) (productLaw ν) :=
      Integrable.of_bound (measurable_configMean hf hB hB1 N ht).aestronglyMeasurable B
        (ae_of_all _ fun η => by rw [Real.norm_eq_abs]; exact abs_configMean_le hB N ht η)
    have i2 : Integrable f (productLaw ν) :=
      Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun η => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hB _).1]; exact (hB _).2)
    rw [← integral_sub i1 i2, integral_congr_ae (ae_of_all _ ftc)]
    have i3 : Integrable (Function.uncurry fun (η : Config) (s : ℝ) => H' N s η)
        ((productLaw ν).prod (volume.restrict (Ioc 0 t))) := by
      refine Integrable.of_bound ((H'M N).comp measurable_swap).aestronglyMeasurable
        ((Finset.Icc (-(N : ℤ)) N).card * (2 * B)) (ae_of_all _ fun q => ?_)
      rw [Real.norm_eq_abs]
      exact H'B N q.2 q.1
    rw [integral_integral_swap i3]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    exact integral_generator ν (Gm N s) (GB N s) N
  have Em : ∀ N, AEStronglyMeasurable (E N) (volume.restrict (Ioc 0 t)) := by
    intro N
    have m : Measurable fun q : ℝ × Config =>
        G N q.1 q.2 * (occ (N + 1) q.2 - occ (-(N : ℤ)) q.2) :=
      (GM N).measurable.mul (((measurable_occ _).comp measurable_snd).sub
        ((measurable_occ _).comp measurable_snd))
    exact (m.stronglyMeasurable.integral_prod_right' (ν := productLaw ν)).aestronglyMeasurable
  have EB : ∀ N s, ‖E N s‖ ≤ B * 2 := by
    intro N s
    have bnd : ∀ η, ‖G N s η * (occ (N + 1) η - occ (-(N : ℤ)) η)‖ ≤ B * 2 := by
      intro η
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (GB _ _ _) ?_ (abs_nonneg _) B0
      exact (abs_sub _ _).trans ((add_le_add (abs_occ_le _ _) (abs_occ_le _ _)).trans_eq
        one_add_one_eq_two)
    have := norm_integral_le_of_norm_le_const (μ := productLaw ν) (ae_of_all _ bnd)
    simpa using this
  have Et : ∀ s, 0 ≤ s → Tendsto (fun N => E N s) atTop (𝓝 0) := by
    intro s hs
    obtain ⟨C, C0, h⟩ := abs_boxMean_update_le gm gB gloc hs
    set D : ℕ → ℝ := fun N => 2 * (2 * B * (C * Real.exp (-(N : ℝ))))
      + 2 * (2 * B * (C * Real.exp (-((N - 2 : ℕ) : ℝ)))) with hD
    have D0 : Tendsto D atTop (𝓝 0) := by
      have a := tendsto_exp_neg_nat_mul B C
      have b := a.comp (tendsto_sub_atTop_nat 2)
      have := (a.const_mul 2).add (b.const_mul 2)
      simpa only [mul_zero, add_zero, Function.comp_def] using this
    have D2 : Tendsto (fun N => D N + D N) atTop (𝓝 0) := by
      simpa only [add_zero] using D0.add D0
    refine squeeze_zero_norm' ?_ D2
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (L + 1)
    filter_upwards [eventually_ge_atTop (max N₀ 2)] with N hN
    have N2 : 2 ≤ N := (le_max_right _ _).trans hN
    have NL : L ≤ (N : ℝ) - 1 := by
      have : (N₀ : ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
      linarith
    have osc : ∀ e : ℤ, (N : ℤ) ≤ e.natAbs →
        |∫ η, G N s η * (occ e η - density ν) ∂(productLaw ν)| ≤ D N := by
      intro e he
      refine abs_integral_mul_occ_le ν e (Gm N s) (GB N s) fun η b => ?_
      have := h N N2 NL e he η b
      simp only [hG, max_eq_left hs]
      rwa [configMean_eq hB hB1 N hs, configMean_eq hB hB1 N hs]
    have integrable : ∀ e : ℤ,
        Integrable (fun η => G N s η * (occ e η - density ν)) (productLaw ν) := by
      intro e
      refine Integrable.of_bound ((Gm N s).mul
        ((measurable_occ e).sub_const _)).aestronglyMeasurable (B * 2) (ae_of_all _ fun η => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (GB _ _ _) ?_ (abs_nonneg _) B0
      have d1 := density_le_one ν
      have d0 := density_nonneg ν
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg d0, ← one_add_one_eq_two]
      exact add_le_add (abs_occ_le _ _) d1
    have split : E N s = ∫ η, G N s η * (occ (N + 1) η - density ν) ∂(productLaw ν)
        - ∫ η, G N s η * (occ (-(N : ℤ)) η - density ν) ∂(productLaw ν) := by
      rw [← integral_sub (integrable _) (integrable _)]
      exact integral_congr_ae (ae_of_all _ fun η => by ring)
    rw [split, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (osc _ (by omega)) (osc _ (by omega)))
  have lim : Tendsto (fun N => ∫ s in Ioc 0 t, E N s) atTop (𝓝 (∫ _s in Ioc 0 t, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B * 2) Em (integrable_const _)
      (fun N => ae_of_all _ fun s => EB N s) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => ?_)
    exact Et s hs.1.le
  rw [integral_zero] at lim
  have := lim.add_const (∫ η, f η ∂(productLaw ν))
  rw [zero_add] at this
  refine this.congr fun N => ?_
  rw [← step N, sub_add_cancel]

/-- The box mean against the product measure tends to the mean on the line. -/
theorem tendsto_integral_boxMean {g : Config × ℤ → ℝ} (hg : Measurable g) (gB : ∀ S, |g S| ≤ B)
    (gloc : ∀ S S' : Config × ℤ, AgreeOn L S S' → g S = g S') {t : ℝ} (ht : 0 ≤ t)
    (gm : ∀ N : ℕ, Measurable fun η => boxMean N g t (η, 0)) :
    Tendsto (fun N => ∫ η, boxMean N g t (η, 0) ∂(productLaw ν)) atTop
      (𝓝 (∫ η, ∫ ω, g (state (exclusion jumpOne) ω t η) ∂(clockLaw ℤ) ∂(productLaw ν))) := by
  have := isProbabilityMeasure_clockLaw ℤ
  obtain ⟨C, C0, h⟩ := abs_boxMean_sub_le hg gB gloc ht
  have mJ : Measurable fun q : Config × Marks ℤ => g (state (exclusion jumpOne) q.2 t q.1) :=
    hg.comp (measurable_state _ (measurable_rate_exclusion jumpOne) t)
  have mlim : Measurable fun η => ∫ ω, g (state (exclusion jumpOne) ω t η) ∂(clockLaw ℤ) :=
    (mJ.stronglyMeasurable.integral_prod_right' (ν := clockLaw ℤ)).measurable
  have ilim : Integrable (fun η => ∫ ω, g (state (exclusion jumpOne) ω t η) ∂(clockLaw ℤ))
      (productLaw ν) := by
    refine Integrable.of_bound mlim.aestronglyMeasurable B (ae_of_all _ fun η => ?_)
    have := norm_integral_le_of_norm_le_const (μ := clockLaw ℤ)
      (f := fun ω => g (state (exclusion jumpOne) ω t η)) (C := B)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact gB _)
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) (tendsto_exp_neg_nat_mul B C)
  have iN : Integrable (fun η => boxMean N g t (η, 0)) (productLaw ν) := by
    refine Integrable.of_bound (gm N).aestronglyMeasurable
      (B + 2 * B * (C * Real.exp (-(N : ℝ)))) (ae_of_all _ fun η => ?_)
    rw [Real.norm_eq_abs]
    have a := h η N
    have b : |∫ ω, g (state (exclusion jumpOne) ω t η) ∂(clockLaw ℤ)| ≤ B := by
      have := norm_integral_le_of_norm_le_const (μ := clockLaw ℤ)
        (f := fun ω => g (state (exclusion jumpOne) ω t η)) (C := B)
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact gB _)
      simpa using this
    have := abs_sub_abs_le_abs_sub (boxMean N g t (η, 0))
      (∫ ω, g (state (exclusion jumpOne) ω t η) ∂(clockLaw ℤ))
    linarith
  rw [← integral_sub iN ilim]
  have := norm_integral_le_of_norm_le_const (μ := productLaw ν)
    (f := fun η => boxMean N g t (η, 0)
      - ∫ ω, g (state (exclusion jumpOne) ω t η) ∂(clockLaw ℤ))
    (C := 2 * B * (C * Real.exp (-(N : ℝ))))
    (ae_of_all _ fun η => by rw [Real.norm_eq_abs]; exact h η N)
  simpa using this

/-- The mean of a local function of the configuration does not change. -/
theorem integral_state_product (hf : Measurable f) (hB : ∀ η, 0 ≤ f η ∧ f η ≤ B)
    (hB1 : 1 ≤ B)
    (loc : ∀ η η' : Config, (∀ y : ℤ, |(y : ℝ)| ≤ L → η y = η' y) → f η = f η')
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ η, ∫ ω, f (state (exclusion jumpOne) ω t η).1 ∂(clockLaw ℤ) ∂(productLaw ν)
      = ∫ η, f η ∂(productLaw ν) := by
  have e : ∀ N, (fun η => boxMean N (fun S => f S.1) t (η, 0)) = configMean f N t := by
    intro N
    funext η
    rw [configMean_eq hB hB1 N ht]
  have a := tendsto_integral_boxMean ν (g := fun S => f S.1) (B := B) (L := L)
    (hf.comp measurable_fst)
    (fun S => by rw [abs_of_nonneg (hB _).1]; exact (hB _).2)
    (fun S S' h => loc _ _ h.1) ht
    (fun N => by rw [e N]; exact measurable_configMean hf hB hB1 N ht)
  simp only [e] at a
  exact tendsto_nhds_unique a (tendsto_integral_configMean ν hf hB hB1 loc ht)

end Limit

/-- **Independent sites are stationary.** -/
theorem map_state_product {t : ℝ} (ht : 0 ≤ t) :
    ((productLaw ν).prod (clockLaw ℤ)).map
      (fun x => (state (exclusion jumpOne) x.2 t x.1).1) = productLaw ν := by
  have := isProbabilityMeasure_clockLaw ℤ
  have m : Measurable fun x : Config × Marks ℤ => (state (exclusion jumpOne) x.2 t x.1).1 :=
    measurable_fst.comp (measurable_state _ (measurable_rate_exclusion jumpOne) _)
  have prob : IsProbabilityMeasure (((productLaw ν).prod (clockLaw ℤ)).map
      (fun x => (state (exclusion jumpOne) x.2 t x.1).1)) :=
    (Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 inferInstance
  have cyl : ∀ (W : Finset ℤ) (a : ℤ → Set Bool),
      ((productLaw ν).prod (clockLaw ℤ)).map
          (fun x => (state (exclusion jumpOne) x.2 t x.1).1) (Set.pi (W : Set ℤ) a)
        = productLaw ν (Set.pi (W : Set ℤ) a) := by
    intro W a
    set S : Set Config := Set.pi (W : Set ℤ) a with hS
    have Sm : MeasurableSet S :=
      MeasurableSet.pi W.countable_toSet fun _ _ => MeasurableSet.of_discrete
    set L : ℝ := ∑ y ∈ W, |(y : ℝ)| with hL
    have loc : ∀ η η' : Config, (∀ y : ℤ, |(y : ℝ)| ≤ L → η y = η' y) →
        S.indicator (1 : Config → ℝ) η = S.indicator 1 η' := by
      intro η η' h
      have agr : ∀ y ∈ W, η y = η' y := fun y hy =>
        h y (Finset.single_le_sum (f := fun y : ℤ => |(y : ℝ)|) (fun _ _ => abs_nonneg _) hy)
      have : η ∈ S ↔ η' ∈ S := by
        simp only [hS, Set.mem_pi, Finset.mem_coe]
        exact forall₂_congr fun y hy => by rw [agr y hy]
      by_cases c : η ∈ S
      · rw [indicator_of_mem c, indicator_of_mem (this.1 c)]
        rfl
      · rw [indicator_of_notMem c, indicator_of_notMem (mt this.2 c)]
    have bnd : ∀ η : Config, 0 ≤ S.indicator (1 : Config → ℝ) η
        ∧ S.indicator (1 : Config → ℝ) η ≤ 1 := by
      intro η
      by_cases c : η ∈ S <;> simp [c]
    have h := integral_state_product ν (f := S.indicator 1) (B := 1) (L := L)
      (measurable_const.indicator Sm) bnd le_rfl loc ht
    have ms : Measurable fun x : Config × Marks ℤ =>
        S.indicator (1 : Config → ℝ) (state (exclusion jumpOne) x.2 t x.1).1 :=
      (measurable_const.indicator Sm).comp m
    have i : Integrable (fun x : Config × Marks ℤ =>
        S.indicator (1 : Config → ℝ) (state (exclusion jumpOne) x.2 t x.1).1)
        ((productLaw ν).prod (clockLaw ℤ)) :=
      Integrable.of_bound ms.aestronglyMeasurable 1 (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (bnd _).1]; exact (bnd _).2)
    rw [← integral_prod _ i] at h
    have im := integral_map (μ := (productLaw ν).prod (clockLaw ℤ)) m.aemeasurable
      (f := S.indicator (1 : Config → ℝ))
      (measurable_const.indicator Sm).aestronglyMeasurable
    rw [← im, integral_indicator_one Sm, integral_indicator_one Sm] at h
    exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 h
  have key : ((productLaw ν).prod (clockLaw ℤ)).map
      (fun x => (state (exclusion jumpOne) x.2 t x.1).1)
        = Measure.infinitePi fun _ : ℤ => ν := by
    refine Measure.eq_infinitePi _ fun W a _ => ?_
    rw [cyl W a]
    exact Measure.infinitePi_pi (fun _ : ℤ => ν) fun _ _ => MeasurableSet.of_discrete
  exact key

/-! ## The flux -/

/-- A particle at `-1` and none at `0`. -/
noncomputable def atBond (η : Config) : ℝ :=
  if η (-1) = true ∧ η 0 = false then 1 else 0

theorem measurableSet_atBond : MeasurableSet {η : Config | η (-1) = true ∧ η 0 = false} := by
  have a : MeasurableSet {η : Config | η (-1) = true} :=
    MeasurableSet.preimage (measurableSet_singleton true) (measurable_pi_apply (-1))
  have b : MeasurableSet {η : Config | η 0 = false} :=
    MeasurableSet.preimage (measurableSet_singleton false) (measurable_pi_apply 0)
  exact a.inter b

theorem integral_atBond : ∫ η, atBond η ∂(productLaw ν) = density ν * (1 - density ν) := by
  have e : atBond = {η : Config | η (-1) = true ∧ η 0 = false}.indicator 1 := by
    funext η
    unfold atBond
    rw [indicator_apply]
    rfl
  have c : {η : Config | η (-1) = true ∧ η 0 = false}
      = Set.pi (↑({-1, 0} : Finset ℤ)) (fun y => if y = -1 then {true} else {false}) := by
    ext η
    simp
  have f : ν.real {false} = 1 - density ν := by
    have : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by
      ext b
      cases b <;> simp
    rw [this, probReal_compl_eq_one_sub (measurableSet_singleton _)]
    rfl
  rw [e, integral_indicator_one measurableSet_atBond, c]
  unfold productLaw Measure.real
  rw [Measure.infinitePi_pi (fun _ : ℤ => ν) (fun _ _ => MeasurableSet.of_discrete),
    Finset.prod_pair (by decide)]
  simp only [if_true, show (0 : ℤ) ≠ -1 by decide, if_false]
  rw [ENNReal.toReal_mul]
  change density ν * ν.real {false} = _
  rw [f]

/-- The flux, cut at `0` and at `K`. -/
noncomputable def cutFlux (K : ℕ) (S : Config × ℤ) : ℝ := max 0 (min (S.2 : ℝ) K)

theorem measurable_cutFlux (K : ℕ) : Measurable (cutFlux K) :=
  measurable_const.max
    (((measurable_of_countable (Int.cast : ℤ → ℝ)).comp measurable_snd).min measurable_const)

theorem cutFlux_mem (K : ℕ) (S : Config × ℤ) : 0 ≤ cutFlux K S ∧ cutFlux K S ≤ K + 1 :=
  ⟨le_max_left _ _, max_le (by positivity) ((min_le_right _ _).trans (by linarith))⟩

/-- One ring changes the cut flux only at the bond `(-1, 0)`. -/
theorem cutFlux_orbMove_le (K N : ℕ) (η : Config) (z : Finset ℤ × ℤ)
    (k : Fin (boxSize N + 1)) :
    cutFlux K (orbit η (orbMove (clk N) η k z)) - cutFlux K (orbit η z)
      ≤ if (clk N k).1 = -1 then atBond (flipSites η z.1) else 0 := by
  have nn : (0 : ℝ) ≤ if (clk N k).1 = -1 then atBond (flipSites η z.1) else 0 := by
    unfold atBond
    split_ifs <;> norm_num
  rw [orbit_orbMove]
  unfold jumpMove
  split_ifs at nn ⊢ with h hx hx
  · have h' : atBond (flipSites η z.1) = 1 := by
      unfold atBond
      have a := h
      rw [clk_snd, hx] at a
      exact if_pos a
    have g1 : cutFlux K (orbit η z) ≤ cutFlux K (orbit η z) := le_rfl
    have g : ∀ a b : ℤ, b ≤ a + 1 → max 0 (min (b : ℝ) K) - max 0 (min (a : ℝ) K) ≤ 1 := by
      intro a b hab
      have c : (b : ℝ) ≤ a + 1 := by exact_mod_cast hab
      have d : max 0 (min (b : ℝ) K) ≤ max 0 (min (a : ℝ) K) + 1 := by
        refine max_le (by have := le_max_left (0 : ℝ) (min (a : ℝ) K); linarith) ?_
        refine le_trans ?_ (add_le_add (le_max_right 0 _) le_rfl)
        rw [min_add]
        exact min_le_min c (by linarith)
      linarith
    rw [h']
    refine g _ _ ?_
    have : gain (orbit η z).1 {(clk N k).1, (clk N k).1 + (clk N k).2} ≤ 1 := by
      unfold gain
      rw [clk_snd, hx]
      have : ({-1, -1 + 1} : Finset ℤ).filter (fun y => 0 ≤ y) = {0} := by decide
      rw [this, Finset.sum_singleton]
      split_ifs <;> norm_num
    change (orbit η z).2 + _ ≤ _
    omega
  · have z0 : gain (orbit η z).1 {(clk N k).1, (clk N k).1 + (clk N k).2} = 0 := by
      have a := h
      rw [clk_snd] at a ⊢
      set x := (clk N k).1 with hxx
      unfold gain
      rcases le_or_gt 0 x with c | c
      · have : ({x, x + 1} : Finset ℤ).filter (fun y => 0 ≤ y) = {x, x + 1} := by
          refine Finset.filter_true_of_mem fun y hy => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          omega
        rw [this, Finset.sum_pair (by omega), a.1, a.2]
        rfl
      · have : ({x, x + 1} : Finset ℤ).filter (fun y => 0 ≤ y) = ∅ := by
          refine Finset.filter_false_of_mem fun y hy => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          omega
        rw [this, Finset.sum_empty]
    have : cutFlux K (flipSites (orbit η z).1 {(clk N k).1, (clk N k).1 + (clk N k).2},
        (orbit η z).2 + gain (orbit η z).1 {(clk N k).1, (clk N k).1 + (clk N k).2})
        = cutFlux K (orbit η z) := by
      unfold cutFlux
      rw [z0, add_zero]
    rw [this, sub_self]
  · rw [sub_self]
    try exact nn
  · rw [sub_self]
    try exact nn

/-- The mean cut flux of the box process is at most the time integral of the mean number of
particles ready to cross. -/
theorem boxMean_cutFlux_le (K N : ℕ) {t : ℝ} (ht : 0 ≤ t) (η : Config) :
    boxMean N (cutFlux K) t (η, 0) ≤ ∫ s in Ioc 0 t, configMean atBond N (max s 0) η := by
  set G : Finset ℤ × ℤ → ℝ := fun z => cutFlux K (orbit η z) with hG
  have B1 : (1 : ℝ) ≤ K + 1 := le_add_of_nonneg_left (Nat.cast_nonneg K)
  have tm : (boxRings N η).Tame G := Rings.tame_of_bounded (M := K + 1) fun z => by
    rw [abs_of_nonneg (cutFlux_mem _ _).1]; exact (cutFlux_mem _ _).2
  have b01 : ∀ ξ : Config, 0 ≤ atBond ξ ∧ atBond ξ ≤ 1 := by
    intro ξ
    unfold atBond
    split_ifs <;> norm_num
  have tb := tame_config (f := atBond) b01 N η
  have o : orbit η (∅, 0) = (η, 0) := by
    unfold orbit
    refine Prod.ext (funext fun y => ?_) rfl
    simp [flipSites]
  have val : ∀ s : ℝ, 0 ≤ s → (boxRings N η).semi s G (∅, 0) = boxMean N (cutFlux K) s (η, 0) := by
    intro s hs
    have := semi_boxRings N (cutFlux_mem K) B1 η hs (∅, 0)
    rwa [o] at this
  have z0 : (boxRings N η).semi 0 G (∅, 0) = 0 := by
    rw [Rings.semi_zero tm]
    change cutFlux K (orbit η (∅, 0)) = 0
    rw [o]
    unfold cutFlux
    rw [Int.cast_zero, min_eq_left (Nat.cast_nonneg K), max_self]
  have gen_le : ∀ z, (boxRings N η).gen G z ≤ atBond (flipSites η z.1) := by
    intro z
    rw [Rings.gen_apply]
    have each : ∀ k : Fin (boxSize N + 1),
        (boxRings N η).rate k * (G ((boxRings N η).move k z) - G z)
          ≤ if (clk N k).1 = -1 then atBond (flipSites η z.1) else 0 := by
      intro k
      have mv : (boxRings N η).move k z = orbMove (clk N) η k z := by
        rfl
      rw [boxRings_rate, one_mul, mv]
      exact cutFlux_orbMove_le K N η z k
    refine (Finset.sum_le_sum fun k _ => each k).trans ?_
    rw [sum_clk N fun x => if x = -1 then atBond (flipSites η z.1) else 0,
      Finset.sum_ite_eq']
    split_ifs
    exacts [le_rfl, (b01 _).1]
  have d : ∀ s ∈ uIcc 0 t, HasDerivAt (fun u => (boxRings N η).semi u G (∅, 0))
      ((boxRings N η).semi s ((boxRings N η).gen G) (∅, 0)) s := fun s _ =>
    Rings.hasDerivAt_semi tm s _
  have cont : ∀ F : Finset ℤ × ℤ → ℝ, (boxRings N η).Tame F →
      Continuous fun s => (boxRings N η).semi s F (∅, 0) := fun F hF =>
    continuous_iff_continuousAt.2 fun u => (Rings.hasDerivAt_semi hF u _).continuousAt
  have ii : IntervalIntegrable
      (fun s => (boxRings N η).semi s ((boxRings N η).gen G) (∅, 0)) volume 0 t :=
    (cont _ tm.gen).intervalIntegrable _ _
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt d ii
  rw [intervalIntegral.integral_of_le ht, z0, sub_zero, val t ht] at key
  rw [← key]
  have c2 : Continuous fun s => configMean atBond N (max s 0) η :=
    (cont _ tb).comp (continuous_id.max continuous_const)
  refine setIntegral_mono_on ((cont _ tm.gen).integrableOn_Ioc) c2.integrableOn_Ioc
    measurableSet_Ioc fun s hs => ?_
  rw [max_eq_left hs.1.le]
  exact Rings.semi_le_semi (boxRings_nonneg N η) hs.1.le tm.gen tb gen_le _

/-- **The mean flux** is at most `ρ (1 - ρ) t`. -/
theorem integral_flux_le (K : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ η, ∫ ω, cutFlux K (state (exclusion jumpOne) ω t η) ∂(clockLaw ℤ) ∂(productLaw ν)
      ≤ density ν * (1 - density ν) * t := by
  have := isProbabilityMeasure_clockLaw ℤ
  have b01 : ∀ ξ : Config, 0 ≤ atBond ξ ∧ atBond ξ ≤ 1 := by
    intro ξ
    unfold atBond
    split_ifs <;> norm_num
  have am : Measurable atBond := Measurable.ite measurableSet_atBond measurable_const
    measurable_const
  have aloc : ∀ η η' : Config, (∀ y : ℤ, |(y : ℝ)| ≤ 1 → η y = η' y) →
      atBond η = atBond η' := by
    intro η η' h
    unfold atBond
    rw [h (-1) (by simp), h 0 (by simp)]
  have cB : ∀ S, |cutFlux K S| ≤ (K : ℝ) + 1 := fun S => by
    rw [abs_of_nonneg (cutFlux_mem _ _).1]; exact (cutFlux_mem _ _).2
  have cloc : ∀ S S' : Config × ℤ, AgreeOn 0 S S' → cutFlux K S = cutFlux K S' := by
    intro S S' h
    unfold cutFlux
    rw [h.2]
  have bm : ∀ N : ℕ, Measurable fun η => boxMean N (cutFlux K) t (η, 0) := by
    intro N
    have e : (fun η => boxMean N (cutFlux K) t (η, 0))
        = fun η => ∫ ω, cutFlux K (runFinite (exclusion jumpOne) ω N t η) ∂(clockLaw ℤ) := by
      funext η
      exact boxMean_eq_runFinite N (measurable_cutFlux K) ht η
    rw [e]
    have m : Measurable fun q : Config × Marks ℤ =>
        cutFlux K (runFinite (exclusion jumpOne) q.2 N t q.1) :=
      (measurable_cutFlux K).comp
        (measurable_runFinite _ (measurable_rate_exclusion jumpOne) N t)
    exact (m.stronglyMeasurable.integral_prod_right' (ν := clockLaw ℤ)).measurable
  have a := tendsto_integral_boxMean ν (measurable_cutFlux K) cB cloc ht bm
  set F : ℕ → ℝ → ℝ := fun N s => ∫ η, configMean atBond N (max s 0) η ∂(productLaw ν) with hF
  have GM := fun N => stronglyMeasurable_configMean (f := atBond) am b01 le_rfl N
  have GB : ∀ (N : ℕ) (s : ℝ) (η : Config), ‖configMean atBond N (max s 0) η‖ ≤ 1 :=
    fun N s η => by
      rw [Real.norm_eq_abs]
      exact abs_configMean_le b01 N (le_max_right _ _) η
  have FB : ∀ N s, ‖F N s‖ ≤ 1 := by
    intro N s
    have := norm_integral_le_of_norm_le_const (μ := productLaw ν) (ae_of_all _ (GB N s))
    simpa using this
  have Fm : ∀ N, AEStronglyMeasurable (F N) (volume.restrict (Ioc 0 t)) := fun N =>
    ((GM N).integral_prod_right' (ν := productLaw ν)).aestronglyMeasurable
  have Ft : Tendsto (fun N => ∫ s in Ioc 0 t, F N s) atTop
      (𝓝 (∫ _s in Ioc 0 t, density ν * (1 - density ν))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) Fm (integrable_const _)
      (fun N => ae_of_all _ fun s => FB N s) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => ?_)
    rw [← integral_atBond ν]
    simp only [hF, max_eq_left hs.1.le]
    exact tendsto_integral_configMean ν am b01 le_rfl aloc hs.1.le
  rw [setIntegral_const, Real.volume_real_Ioc_of_le ht, sub_zero, smul_eq_mul, mul_comm] at Ft
  refine le_of_tendsto_of_tendsto' a Ft fun N => ?_
  have i3 : Integrable (Function.uncurry fun (η : Config) (s : ℝ) =>
      configMean atBond N (max s 0) η) ((productLaw ν).prod (volume.restrict (Ioc 0 t))) :=
    Integrable.of_bound ((GM N).measurable.comp measurable_swap).aestronglyMeasurable 1
      (ae_of_all _ fun q => GB N q.2 q.1)
  rw [← integral_integral_swap i3]
  have il : Integrable (fun η => boxMean N (cutFlux K) t (η, 0)) (productLaw ν) := by
    refine Integrable.of_bound (bm N).aestronglyMeasurable (K + 1) (ae_of_all _ fun η => ?_)
    rw [boxMean_eq_runFinite N (measurable_cutFlux K) ht]
    have := norm_integral_le_of_norm_le_const (μ := clockLaw ℤ)
      (f := fun ω => cutFlux K (runFinite (exclusion jumpOne) ω N t η)) (C := (K : ℝ) + 1)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact cB _)
    simpa using this
  exact integral_mono il i3.integral_prod_left fun η => boxMean_cutFlux_le K N ht η

/-- The flux of the box process never becomes negative, and one ring at the bond `(-1, 0)`
raises the cut flux by one while it is below `K`. -/
theorem flux_run_nonneg (N : ℕ) (η : Config) (l : List (Fin (boxSize N + 1))) :
    0 ≤ ((boxRings N η).run (∅, 0) l).2 := by
  have step : ∀ (k : Fin (boxSize N + 1)) (z : Finset ℤ × ℤ), z.2 ≤ (orbMove (clk N) η k z).2 := by
    intro k z
    unfold orbMove
    split_ifs with h
    swap
    · exact le_rfl
    refine le_add_of_nonneg_right ?_
    rw [clk_snd] at h ⊢
    set x := (clk N k).1
    unfold gain
    rcases le_or_gt 0 x with c | c
    · have : ({x, x + 1} : Finset ℤ).filter (fun y => 0 ≤ y) = {x, x + 1} := by
        refine Finset.filter_true_of_mem fun y hy => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        omega
      rw [this, Finset.sum_pair (by omega), h.1, h.2]
      decide
    · refine Finset.sum_nonneg fun y hy => ?_
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hy
      have e : y = x + 1 := by omega
      rw [e, h.2]
      decide
  have run : ∀ (l : List (Fin (boxSize N + 1))) (z : Finset ℤ × ℤ),
      z.2 ≤ ((boxRings N η).run z l).2 := by
    intro l
    induction l with
    | nil => exact fun z => le_rfl
    | cons k l ih =>
      intro z
      have mv : (boxRings N η).move k z = orbMove (clk N) η k z := by
        rfl
      change z.2 ≤ ((boxRings N η).run ((boxRings N η).move k z) l).2
      rw [mv]
      exact (step k z).trans (ih _)
  exact run l (∅, 0)

theorem le_gen_cutFlux (K N : ℕ) (hK0 : 0 < K) (hN : 1 ≤ N) (η : Config) (z : Finset ℤ × ℤ) (h0 : 0 ≤ z.2) :
    atBond (flipSites η z.1) - cutFlux K (orbit η z) / K
      ≤ (boxRings N η).gen (fun z => cutFlux K (orbit η z)) z := by
  have b0 : 0 ≤ cutFlux K (orbit η z) / K := div_nonneg (cutFlux_mem _ _).1 (Nat.cast_nonneg K)
  have mono : ∀ k : Fin (boxSize N + 1),
      cutFlux K (orbit η z) ≤ cutFlux K (orbit η (orbMove (clk N) η k z)) := by
    intro k
    have le : z.2 ≤ (orbMove (clk N) η k z).2 := by
      unfold orbMove
      split_ifs with h
      swap
      · exact le_rfl
      refine le_add_of_nonneg_right ?_
      rw [clk_snd] at h ⊢
      set x := (clk N k).1
      unfold gain
      rcases le_or_gt 0 x with c | c
      · have : ({x, x + 1} : Finset ℤ).filter (fun y => 0 ≤ y) = {x, x + 1} := by
          refine Finset.filter_true_of_mem fun y hy => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          omega
        rw [this, Finset.sum_pair (by omega), h.1, h.2]
        decide
      · refine Finset.sum_nonneg fun y hy => ?_
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hy
        have e : y = x + 1 := by omega
        rw [e, h.2]
        decide
    unfold cutFlux orbit
    have c : (z.2 : ℝ) ≤ ((orbMove (clk N) η k z).2 : ℝ) := by exact_mod_cast le
    exact max_le_max le_rfl (min_le_min c le_rfl)
  have mv : ∀ k : Fin (boxSize N + 1), (boxRings N η).move k z = orbMove (clk N) η k z := by
    intro k
    rfl
  rw [Rings.gen_apply]
  simp only [boxRings_rate, one_mul, mv]
  have terms : ∀ k ∈ (Finset.univ : Finset (Fin (boxSize N + 1))),
      0 ≤ cutFlux K (orbit η (orbMove (clk N) η k z)) - cutFlux K (orbit η z) := fun k _ =>
    sub_nonneg.2 (mono k)
  by_cases hb : atBond (flipSites η z.1) = 1
  swap
  · have z0 : atBond (flipSites η z.1) = 0 := by
      unfold atBond at hb ⊢
      split_ifs at hb ⊢
      exacts [absurd rfl hb, rfl]
    rw [z0]
    exact le_trans (by linarith) (Finset.sum_nonneg terms)
  by_cases hK : (K : ℤ) ≤ z.2
  · have one : cutFlux K (orbit η z) = K := by
      unfold cutFlux orbit
      have : (K : ℝ) ≤ (z.2 : ℝ) := by exact_mod_cast hK
      rw [min_eq_right this, max_eq_right (Nat.cast_nonneg K)]
    have le1 : atBond (flipSites η z.1) - cutFlux K (orbit η z) / K ≤ 0 := by
      rw [hb, one]
      rw [div_self (Nat.cast_ne_zero.2 hK0.ne'), sub_self]
    exact le1.trans (Finset.sum_nonneg terms)
  · obtain ⟨k, hk⟩ := ((isBox jumpOne_nonempty N).mem (-1, 1)).2 ⟨by
      change (-1 : ℤ).natAbs ≤ N
      simpa using hN, by rw [jumpOne_support]; exact Finset.mem_singleton_self _⟩
    have k1 : (clk N k).1 = -1 := by rw [show clk N k = (-1, 1) from hk]
    have one : cutFlux K (orbit η (orbMove (clk N) η k z)) - cutFlux K (orbit η z) = 1 := by
      have cond : flipSites η z.1 (-1) = true ∧ flipSites η z.1 0 = false := by
        unfold atBond at hb
        split_ifs at hb with h
        exacts [h, absurd hb zero_ne_one]
      have g : (orbMove (clk N) η k z).2 = z.2 + 1 := by
        unfold orbMove
        rw [clk_snd, k1]
        have a : flipSites η z.1 (-1) = true ∧ flipSites η z.1 (-1 + 1) = false := cond
        rw [if_pos a]
        change z.2 + gain (flipSites η z.1) {-1, -1 + 1} = z.2 + 1
        unfold gain
        have : ({-1, -1 + 1} : Finset ℤ).filter (fun y => 0 ≤ y) = {0} := by decide
        rw [this, Finset.sum_singleton, cond.2]
        rfl
      unfold cutFlux orbit
      have c0 : (0 : ℝ) ≤ (z.2 : ℝ) := by exact_mod_cast h0
      have c1 : (z.2 : ℝ) + 1 ≤ K := by exact_mod_cast (show z.2 + 1 ≤ (K : ℤ) by omega)
      change max 0 (min (((orbMove (clk N) η k z).2 : ℤ) : ℝ) K) - max 0 (min (z.2 : ℝ) K) = 1
      rw [g, Int.cast_add, Int.cast_one, min_eq_left c1, min_eq_left (by linarith),
        max_eq_right (by linarith), max_eq_right c0]
      ring
    refine le_trans ?_ (Finset.single_le_sum terms (Finset.mem_univ k))
    rw [one, hb]
    linarith

set_option maxHeartbeats 1600000 in
theorem le_boxMean_cutFlux (K N : ℕ) (hK : 0 < K) (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t)
    (η : Config) :
    (∫ s in Ioc 0 t, configMean atBond N (max s 0) η) - t ^ 2 / K
      ≤ boxMean N (cutFlux K) t (η, 0) := by
  set G : Finset ℤ × ℤ → ℝ := fun z => cutFlux K (orbit η z) with hG
  have B1 : (1 : ℝ) ≤ K + 1 := le_add_of_nonneg_left (Nat.cast_nonneg K)
  have tm : (boxRings N η).Tame G := Rings.tame_of_bounded (M := K + 1) fun z => by
    rw [abs_of_nonneg (cutFlux_mem _ _).1]; exact (cutFlux_mem _ _).2
  have b01 : ∀ ξ : Config, 0 ≤ atBond ξ ∧ atBond ξ ≤ 1 := by
    intro ξ
    unfold atBond
    split_ifs <;> norm_num
  have tb := tame_config (f := atBond) b01 N η
  have o : orbit η (∅, 0) = (η, 0) := by
    unfold orbit
    refine Prod.ext (funext fun y => ?_) rfl
    simp [flipSites]
  have val : ∀ s : ℝ, 0 ≤ s → (boxRings N η).semi s G (∅, 0) = boxMean N (cutFlux K) s (η, 0) := by
    intro s hs
    have := semi_boxRings N (cutFlux_mem K) B1 η hs (∅, 0)
    rwa [o] at this
  have z0 : (boxRings N η).semi 0 G (∅, 0) = 0 := by
    rw [Rings.semi_zero tm]
    change cutFlux K (orbit η (∅, 0)) = 0
    rw [o]
    unfold cutFlux
    rw [Int.cast_zero, min_eq_left (Nat.cast_nonneg K), max_self]
  have d : ∀ s ∈ uIcc 0 t, HasDerivAt (fun u => (boxRings N η).semi u G (∅, 0))
      ((boxRings N η).semi s ((boxRings N η).gen G) (∅, 0)) s := fun s _ =>
    Rings.hasDerivAt_semi tm s _
  have cont : ∀ F : Finset ℤ × ℤ → ℝ, (boxRings N η).Tame F →
      Continuous fun s => (boxRings N η).semi s F (∅, 0) := fun F hF =>
    continuous_iff_continuousAt.2 fun u => (Rings.hasDerivAt_semi hF u _).continuousAt
  have ii : IntervalIntegrable
      (fun s => (boxRings N η).semi s ((boxRings N η).gen G) (∅, 0)) volume 0 t :=
    (cont _ tm.gen).intervalIntegrable _ _
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt d ii
  rw [intervalIntegral.integral_of_le ht, z0, sub_zero, val t ht] at key
  rw [← key]
  have c2 : Continuous fun s => configMean atBond N (max s 0) η :=
    (cont _ tb).comp (continuous_id.max continuous_const)
  -- the mean cut flux at time `s` is at most `s`
  have le_s : ∀ s : ℝ, 0 ≤ s → boxMean N (cutFlux K) s (η, 0) ≤ s := by
    intro s hs
    refine (boxMean_cutFlux_le K N hs η).trans ?_
    have : ∫ u in Ioc 0 s, configMean atBond N (max u 0) η ≤ ∫ _u in Ioc 0 s, (1 : ℝ) := by
      have c3 : Continuous fun u => configMean atBond N (max u 0) η :=
        (cont _ tb).comp (continuous_id.max continuous_const)
      refine setIntegral_mono_on c3.integrableOn_Ioc (integrableOn_const (by simp))
        measurableSet_Ioc fun u _ => ?_
      exact (le_abs_self _).trans (abs_configMean_le b01 N (le_max_right _ _) η)
    rwa [setIntegral_const, Real.volume_real_Ioc_of_le hs, sub_zero, smul_eq_mul, mul_one] at this
  have main : ∀ s ∈ Ioc 0 t, configMean atBond N (max s 0) η - t / K
      ≤ (boxRings N η).semi s ((boxRings N η).gen G) (∅, 0) := by
    intro s hs
    have s0 := hs.1.le
    rw [max_eq_left s0]
    set H : Finset ℤ × ℤ → ℝ := fun z => atBond (flipSites η z.1) + (-(1 / K : ℝ)) * G z with hH
    have th : (boxRings N η).Tame H := by
      refine Rings.tame_of_bounded (M := 1 + 1 / K * (K + 1)) fun z => ?_
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (b01 _).1]; exact (b01 _).2
      · rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / K),
          abs_of_nonneg (cutFlux_mem _ _).1]
        exact mul_le_mul_of_nonneg_left (cutFlux_mem _ _).2 (by positivity)
    have le := Rings.semi_le_semi_of_run (boxRings_nonneg N η) s0 th tm.gen
      (x := (∅, 0)) (y := (∅, 0)) fun l => by
        have := le_gen_cutFlux K N hK hN η _ (flux_run_nonneg N η l)
        refine le_trans (le_of_eq ?_) this
        simp only [hH, hG]
        ring
    refine le_trans ?_ le
    have lin : (boxRings N η).semi s H (∅, 0)
        = configMean atBond N s η + (-(1 / K : ℝ)) * boxMean N (cutFlux K) s (η, 0) := by
      have h1 := (tb.summable s (∅, 0)).hasSum
      have h2 := (tm.summable s (∅, 0)).hasSum
      have h3 := h1.add (h2.mul_left (-(1 / K : ℝ)))
      rw [← val s s0]
      unfold configMean Rings.semi
      refine HasSum.tsum_eq (h3.congr_fun fun l => ?_)
      simp only [hH]
      ring
    rw [lin]
    have k0 : (0 : ℝ) ≤ 1 / K := by positivity
    have := mul_le_mul_of_nonneg_left ((le_s s s0).trans hs.2) k0
    have e : t / K = 1 / K * t := by ring
    rw [e]
    linarith
  have i1 : IntegrableOn (fun s => configMean atBond N (max s 0) η - t / K) (Ioc 0 t) :=
    (c2.sub continuous_const).integrableOn_Ioc
  have := setIntegral_mono_on i1 (cont _ tm.gen).integrableOn_Ioc measurableSet_Ioc main
  rw [integral_sub c2.integrableOn_Ioc (integrableOn_const (by simp)), setIntegral_const,
    Real.volume_real_Ioc_of_le ht, sub_zero, smul_eq_mul] at this
  have e : t * (t / K) = t ^ 2 / K := by ring
  rwa [e] at this

/-- **The mean flux** is at least `ρ (1 - ρ) t`, up to the cut. -/
theorem le_integral_flux (K : ℕ) (hK : 0 < K) {t : ℝ} (ht : 0 ≤ t) :
    density ν * (1 - density ν) * t - t ^ 2 / K
      ≤ ∫ η, ∫ ω, cutFlux K (state (exclusion jumpOne) ω t η) ∂(clockLaw ℤ) ∂(productLaw ν) := by
  have := isProbabilityMeasure_clockLaw ℤ
  have b01 : ∀ ξ : Config, 0 ≤ atBond ξ ∧ atBond ξ ≤ 1 := by
    intro ξ
    unfold atBond
    split_ifs <;> norm_num
  have am : Measurable atBond := Measurable.ite measurableSet_atBond measurable_const
    measurable_const
  have aloc : ∀ η η' : Config, (∀ y : ℤ, |(y : ℝ)| ≤ 1 → η y = η' y) →
      atBond η = atBond η' := by
    intro η η' h
    unfold atBond
    rw [h (-1) (by simp), h 0 (by simp)]
  have cB : ∀ S, |cutFlux K S| ≤ (K : ℝ) + 1 := fun S => by
    rw [abs_of_nonneg (cutFlux_mem _ _).1]; exact (cutFlux_mem _ _).2
  have cloc : ∀ S S' : Config × ℤ, AgreeOn 0 S S' → cutFlux K S = cutFlux K S' := by
    intro S S' h
    unfold cutFlux
    rw [h.2]
  have bm : ∀ N : ℕ, Measurable fun η => boxMean N (cutFlux K) t (η, 0) := by
    intro N
    have e : (fun η => boxMean N (cutFlux K) t (η, 0))
        = fun η => ∫ ω, cutFlux K (runFinite (exclusion jumpOne) ω N t η) ∂(clockLaw ℤ) := by
      funext η
      exact boxMean_eq_runFinite N (measurable_cutFlux K) ht η
    rw [e]
    have m : Measurable fun q : Config × Marks ℤ =>
        cutFlux K (runFinite (exclusion jumpOne) q.2 N t q.1) :=
      (measurable_cutFlux K).comp
        (measurable_runFinite _ (measurable_rate_exclusion jumpOne) N t)
    exact (m.stronglyMeasurable.integral_prod_right' (ν := clockLaw ℤ)).measurable
  have a := tendsto_integral_boxMean ν (measurable_cutFlux K) cB cloc ht bm
  set F : ℕ → ℝ → ℝ := fun N s => ∫ η, configMean atBond N (max s 0) η ∂(productLaw ν) with hF
  have GM := fun N => stronglyMeasurable_configMean (f := atBond) am b01 le_rfl N
  have GB : ∀ (N : ℕ) (s : ℝ) (η : Config), ‖configMean atBond N (max s 0) η‖ ≤ 1 :=
    fun N s η => by
      rw [Real.norm_eq_abs]
      exact abs_configMean_le b01 N (le_max_right _ _) η
  have FB : ∀ N s, ‖F N s‖ ≤ 1 := by
    intro N s
    have := norm_integral_le_of_norm_le_const (μ := productLaw ν) (ae_of_all _ (GB N s))
    simpa using this
  have Fm : ∀ N, AEStronglyMeasurable (F N) (volume.restrict (Ioc 0 t)) := fun N =>
    ((GM N).integral_prod_right' (ν := productLaw ν)).aestronglyMeasurable
  have Ft : Tendsto (fun N => (∫ s in Ioc 0 t, F N s) - t ^ 2 / K) atTop
      (𝓝 ((∫ _s in Ioc 0 t, density ν * (1 - density ν)) - t ^ 2 / K)) := by
    refine Tendsto.sub_const ?_ _
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) Fm (integrable_const _)
      (fun N => ae_of_all _ fun s => FB N s) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => ?_)
    rw [← integral_atBond ν]
    simp only [hF, max_eq_left hs.1.le]
    exact tendsto_integral_configMean ν am b01 le_rfl aloc hs.1.le
  rw [setIntegral_const, Real.volume_real_Ioc_of_le ht, sub_zero, smul_eq_mul, mul_comm] at Ft
  refine le_of_tendsto_of_tendsto Ft a ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have i3 : Integrable (Function.uncurry fun (η : Config) (s : ℝ) =>
      configMean atBond N (max s 0) η) ((productLaw ν).prod (volume.restrict (Ioc 0 t))) :=
    Integrable.of_bound ((GM N).measurable.comp measurable_swap).aestronglyMeasurable 1
      (ae_of_all _ fun q => GB N q.2 q.1)
  have il : Integrable (fun η => boxMean N (cutFlux K) t (η, 0)) (productLaw ν) := by
    refine Integrable.of_bound (bm N).aestronglyMeasurable (K + 1) (ae_of_all _ fun η => ?_)
    rw [boxMean_eq_runFinite N (measurable_cutFlux K) ht]
    have := norm_integral_le_of_norm_le_const (μ := clockLaw ℤ)
      (f := fun ω => cutFlux K (runFinite (exclusion jumpOne) ω N t η)) (C := (K : ℝ) + 1)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact cB _)
    simpa using this
  have i3' : Integrable (fun η => ∫ s in Ioc 0 t, configMean atBond N (max s 0) η)
      (productLaw ν) := i3.integral_prod_left
  have i4 : Integrable (fun η => (∫ s in Ioc 0 t, configMean atBond N (max s 0) η) - t ^ 2 / K)
      (productLaw ν) := i3'.sub (integrable_const _)
  have pt : ∀ η, (∫ s in Ioc 0 t, configMean atBond N (max s 0) η) - t ^ 2 / K
      ≤ boxMean N (cutFlux K) t (η, 0) := fun η => le_boxMean_cutFlux K N hK hN ht η
  have := integral_mono i4 il pt
  rwa [integral_sub i3' (integrable_const _), integral_const, probReal_univ,
    one_smul, integral_integral_swap i3] at this

end FiniteRangeExclusion.Tasep
