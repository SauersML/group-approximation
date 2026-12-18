/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Line.Law
public import KExclusionFlux.KExclusion.Price.Starts
public import KExclusionFlux.KExclusion.Whole.Conjugate

/-!
# The processes `ξ^k` of Seppäläinen's paper are heights of K-exclusion

The processes `ξ^k` are defined in `KExclusion/Whole/Conjugate`, as in the paper by T. Seppäläinen
that is quoted there.

* `wedgesExist`: almost surely the clocks determine all of them.
* `WedgeRuns.eq_height`: if one reads the places from right to left and renames the bonds, `ξ^k` is
  the height function `height` of K-exclusion that starts flat on the left of `0` and with the slope
  `K` on the right of `0`.  Renaming the bonds does not change the law of the clocks
  (`measurePreserving_turn`).
* `integral_height`: after `n` units of time such a height at one place has the law of a least
  price, `heightAt`.  This is the description of heights by least prices, which is due to
  T. Seppäläinen (Ann. Probab. 27 (1999), 361-415), in the form of `KExclusion/Price/Starts`.
* `height_mono`: heights never go down.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace KExclusionFlux.KExclusion.Whole

open Growth.Neighbours (Follows Sparse Observable course move only follows_course
  existsUnique_follows asRings course_only_eq integral_course_only eventually_course_only
  aemeasurable_course)
open Price (blockLaw heightAt steep admissible_steep heightsArePrices)

variable {K : ℕ} {k : ℤ} {ω : Clocks} {R : ℤ → ℝ≥0 → Prop}

/-! ### The clocks -/

instance isProbabilityMeasure_law : IsProbabilityMeasure law :=
  KExclusion.isProbabilityMeasure_law

theorem ae_sparse : ∀ᵐ ω ∂law, Sparse (RingsAt ω) :=
  KExclusion.ae_sparse

theorem observable_ringsAt : Observable (RingsAt : Clocks → ℤ → ℝ≥0 → Prop) :=
  KExclusion.observable_ringsAt

/-- Sparse rings stay sparse if the places are renamed by a shift. -/
theorem sparse_shift (hR : Sparse R) (k : ℤ) : Sparse fun i r ↦ R (i + k) r where
  pos i r h := hR.pos (i + k) r h
  finite i t := hR.finite (i + k) t
  left i t := by
    obtain ⟨a, ha, h⟩ := hR.left (i + k) t
    refine ⟨a - k, by omega, fun r hr hr' ↦ h r hr ?_⟩
    have h1 : R (a - k + k) r := hr'
    rwa [sub_add_cancel] at h1
  right i t := by
    obtain ⟨b, hb, h⟩ := hR.right (i + k) t
    refine ⟨b - k, by omega, fun r hr hr' ↦ h r hr ?_⟩
    have h1 : R (b - k + k) r := hr'
    rwa [sub_add_cancel] at h1

/-- The clocks after a mirror image and a shift: the bond `i` shows what the bond `-i + k`
showed. -/
def turn (k : ℤ) (ω : Clocks) : Clocks :=
  fun e ↦ ω (-e.1 + k, e.2)

/-- **The law of the clocks stays the same when the bonds are renamed.** -/
theorem measurePreserving_turn (k : ℤ) : MeasurePreserving (turn k) law law := by
  refine ⟨measurable_pi_lambda _ fun e ↦ measurable_pi_apply (-e.1 + k, e.2), ?_⟩
  have inj : Function.Injective fun e : ℤ × ℕ ↦ (-e.1 + k, e.2) := fun e e' h ↦ by
    have h1 : -e.1 + k = -e'.1 + k := (Prod.mk.inj h).1
    have h2 : e.2 = e'.2 := (Prod.mk.inj h).2
    exact Prod.ext (by omega) h2
  exact Measure.map_infinitePi_infinitePi_of_inj (Ω := fun _ : ℤ × ℕ ↦ Reading)
    (P := fun e : ℤ × ℕ ↦
      Growth.Line.poissonClock (volume.restrict (Ioc (e.2 : ℝ) (e.2 + 1)))) inj

/-! ### Existence -/

/-- The rule of the processes `ξ^k`. -/
def least (K : ℕ) (_ : ℤ) (a b c : ℤ) : ℤ :=
  min (b + 1) (min a (c + K))

theorem wedgeRuns_iff {ξ : ℝ≥0 → ℤ → ℤ} :
    WedgeRuns K k ω ξ ↔ Follows (least K) (wedge K) (fun i r ↦ RingsAt ω (i + k) r) ξ :=
  ⟨fun h ↦ ⟨h.start, h.still, h.ring⟩, fun h ↦ ⟨h.start, h.still, h.ring⟩⟩

/-- **Almost surely the clocks determine all processes `ξ^k`.** -/
theorem wedgesExist (K : ℕ) : WedgesExist K :=
  ae_sparse.mono fun _ h k ↦ (existsUnique_congr fun _ ↦ wedgeRuns_iff).2
    (existsUnique_follows (least K) (wedge K) (sparse_shift h k))

/-! ### Heights -/

/-- The rule for the heights of K-exclusion, for whole numbers. -/
def rule (K : ℕ) (_ : ℤ) (a b c : ℤ) : ℤ :=
  min (b + 1) (min c (a + K))

/-- The start of the processes `ξ^k`, read from right to left. -/
def ramp (K : ℕ) (j : ℤ) : ℤ :=
  wedge K (-j)

/-- The height at the place `j` at the time `t`, for the start `ramp`. -/
noncomputable def height (K : ℕ) (t : ℝ≥0) (j : ℤ) (ω : Clocks) : ℤ :=
  course (rule K) (ramp K) (RingsAt ω) t j

theorem follows_height (hω : Sparse (RingsAt ω)) :
    Follows (rule K) (ramp K) (RingsAt ω) fun t j ↦ height K t j ω :=
  follows_course hω

/-- The process `ξ^k`, read from right to left, follows the rule for heights. -/
theorem WedgeRuns.follows {ξ : ℝ≥0 → ℤ → ℤ} (h : WedgeRuns K k ω ξ) :
    Follows (rule K) (ramp K) (RingsAt (turn k ω)) fun t j ↦ ξ t (-j) where
  start j := h.start (-j)
  still j s t hst hr := h.still (-j) s t hst hr
  ring j t hr := (h.ring (-j) t hr).mono fun s hs ↦ by
    have h1 : -(j + 1) = -j - 1 := by ring
    have h2 : -(j - 1) = -j + 1 := by ring
    change ξ t (-j) = min (ξ s (-j) + 1) (min (ξ s (-(j + 1))) (ξ s (-(j - 1)) + K))
    rw [h1, h2]
    exact hs

/-- **The process `ξ^k` is a height, read from right to left.** -/
theorem WedgeRuns.eq_height {ξ : ℝ≥0 → ℤ → ℤ} (h : WedgeRuns K k ω ξ)
    (hω : Sparse (RingsAt (turn k ω))) (t : ℝ≥0) (i : ℤ) : ξ t i = height K t (-i) (turn k ω) := by
  have h1 : ξ t (- -i) = height K t (-i) (turn k ω) := h.follows.eq_course hω t (-i)
  rwa [neg_neg] at h1

/-! ### The same heights as real numbers -/

/-- The rule for the heights of K-exclusion, for real numbers. -/
noncomputable def realRule (K : ℕ) (_ : ℤ) (a b c : ℝ) : ℝ :=
  min (b + 1) (min c (a + K))

theorem cast_ramp (K : ℕ) (j : ℤ) : ((ramp K j : ℤ) : ℝ) = steep K 0 j := by
  unfold ramp wedge steep
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  by_cases h : 0 ≤ -j
  · have h1 : (j : ℝ) ≤ 0 := by exact_mod_cast (by omega : j ≤ 0)
    have h2 : (K : ℝ) * ((j : ℝ) - ((0 : ℤ) : ℝ)) ≤ 0 := by
      rw [Int.cast_zero, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hK h1
    rw [if_pos h, max_eq_right h2, Int.cast_zero]
  · have h1 : (0 : ℝ) ≤ j := by exact_mod_cast (by omega : 0 ≤ j)
    have h2 : 0 ≤ (K : ℝ) * ((j : ℝ) - ((0 : ℤ) : ℝ)) := by
      rw [Int.cast_zero, sub_zero]
      exact mul_nonneg hK h1
    rw [if_neg h, max_eq_left h2]
    push_cast
    ring

theorem cast_move (K : ℕ) (x : ℤ → ℤ) (i : ℤ) :
    ((move (rule K) x i : ℤ) : ℝ) = move (realRule K) (fun j ↦ (x j : ℝ)) i := by
  change ((min (x i + 1) (min (x (i + 1)) (x (i - 1) + K)) : ℤ) : ℝ) =
    min ((x i : ℝ) + 1) (min (x (i + 1) : ℝ) ((x (i - 1) : ℝ) + K))
  rw [Int.cast_min, Int.cast_min, Int.cast_add, Int.cast_add, Int.cast_one, Int.cast_natCast]

/-- The rule for whole numbers and the rule for real numbers give the same heights. -/
theorem cast_course (hR : Sparse R) (t : ℝ≥0) (j : ℤ) :
    course (realRule K) (steep K 0) R t j = ((course (rule K) (ramp K) R t j : ℤ) : ℝ) := by
  have h := follows_course (u := rule K) (x₀ := ramp K) hR
  have h1 : Follows (realRule K) (steep K 0) R
      fun t j ↦ ((course (rule K) (ramp K) R t j : ℤ) : ℝ) := by
    refine ⟨fun i ↦ ?_, fun i s t hst hr ↦ ?_, fun i t hr ↦ (h.ring i t hr).mono fun s hs ↦ ?_⟩
    · exact (congrArg (Int.cast : ℤ → ℝ) (h.start i)).trans (cast_ramp K i)
    · exact congrArg (Int.cast : ℤ → ℝ) (h.still i s t hst hr)
    · exact (congrArg (Int.cast : ℤ → ℝ) hs).trans (cast_move K _ i)
  exact (h1.eq_course hR t j).symm

/-- One ring for real numbers is a ring of `KExclusion/Means`. -/
theorem asRings_realRule (K : ℕ) (A : Finset ℤ) :
    asRings (realRule K) A (fun _ ↦ 1) = box (K : ℝ) A :=
  rfl

theorem coe_wide (m : ℕ) : ((wide m : Finset ℤ) : Set ℤ) = Icc (-(m : ℤ)) m :=
  Finset.coe_Icc _ _

/-! ### The law of a height -/

theorem aemeasurable_rule (K : ℕ) (Λ : Set ℤ) (t : ℝ≥0) (j : ℤ) :
    AEMeasurable (fun ω : Clocks ↦ course (rule K) (ramp K) (only Λ (RingsAt ω)) t j) law :=
  aemeasurable_course (observable_ringsAt.only Λ) (ae_sparse.mono fun _ h ↦ h.only Λ) t j

theorem aemeasurable_height (K : ℕ) (t : ℝ≥0) (j : ℤ) : AEMeasurable (height K t j) law :=
  aemeasurable_course observable_ringsAt ae_sparse t j

/-- **After `n` units of time the height at one place has the law of a least price.** -/
theorem integral_height {G : ℝ → ℝ} (hG : Continuous G) {M : ℝ} (hM : ∀ r, |G r| ≤ M) {p : ℝ}
    (hp : 0 ≤ p) (hpK : p ≤ K) (n : ℕ) (j : ℤ) :
    ∫ ω, G (height K n j ω) ∂law = ∫ ω, G (heightAt K p (steep K 0) ω n j) ∂blockLaw := by
  have h1 : Tendsto (fun m : ℕ ↦ (box (K : ℝ) (wide m)).semi n (fun h ↦ G (h j)) (steep K 0)) atTop
      (𝓝 (∫ ω, G (heightAt K p (steep K 0) ω n j) ∂blockLaw)) :=
    heightsArePrices hp hpK (steep K 0) (admissible_steep K.cast_nonneg 0) n j G hG
      ⟨0, M, fun r ↦ by
        rw [zero_mul, Real.exp_zero, mul_one]
        exact hM r⟩
  have h2 : ∀ m : ℕ, ∫ ω : Clocks, G ((course (rule K) (ramp K)
      (only (Icc (-(m : ℤ)) m) (RingsAt ω)) n j : ℤ) : ℝ) ∂law =
        (box (K : ℝ) (wide m)).semi n (fun h ↦ G (h j)) (steep K 0) := by
    intro m
    have hS : ∀ᵐ ω ∂Growth.Line.field (Growth.Line.rates fun _ : ℤ ↦ (1 : ℝ)),
        Sparse (KExclusion.RingsAt ω) := by
      rw [← law_eq_field]
      exact KExclusion.ae_sparse
    have e1 := integral_course_only (u := realRule K) (x₀ := steep K 0)
      (R := (KExclusion.RingsAt : Clocks → ℤ → ℝ≥0 → Prop)) (fun _ _ _ ↦ Iff.rfl)
      (q := fun _ ↦ 1) (fun _ ↦ zero_le_one) hS (wide m) (n : ℝ≥0) (f := fun h ↦ G (h j))
      (Growth.Rings.tame_of_bounded fun h ↦ hM (h j))
    rw [← law_eq_field, asRings_realRule, NNReal.coe_natCast] at e1
    refine Eq.trans (integral_congr_ae ?_) e1
    filter_upwards [ae_sparse] with ω hω
    have e2 : course (realRule K) (steep K 0) (only ((wide m : Finset ℤ) : Set ℤ) (RingsAt ω)) n j =
        ((course (rule K) (ramp K) (only (Icc (-(m : ℤ)) m) (RingsAt ω)) n j : ℤ) : ℝ) := by
      rw [coe_wide]
      exact cast_course (hω.only _) _ _
    exact congrArg G e2.symm
  have hc : Measurable fun z : ℤ ↦ G (z : ℝ) := measurable_of_countable _
  have h3 : Tendsto (fun m : ℕ ↦ ∫ ω : Clocks, G ((course (rule K) (ramp K)
      (only (Icc (-(m : ℤ)) m) (RingsAt ω)) n j : ℤ) : ℝ) ∂law) atTop
        (𝓝 (∫ ω, G (height K n j ω) ∂law)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun m ↦ (hc.comp_aemeasurable (aemeasurable_rule K _ _ _)).aestronglyMeasurable)
      (integrable_const M) (fun m ↦ ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hM _)) ?_
    filter_upwards [ae_sparse] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_course_only (u := rule K) (x₀ := ramp K) hω n j] with m hm
    exact congrArg (fun z : ℤ ↦ G (z : ℝ)) hm.symm
  exact tendsto_nhds_unique (h3.congr h2) h1

/-! ### Heights never go down -/

/-- Almost surely the steps of the heights lie between `0` and `K`, at all times. -/
theorem ae_admissible (K : ℕ) :
    ∀ᵐ ω ∂law, ∀ t, Admissible (K : ℝ) fun j ↦ (height K t j ω : ℝ) := by
  have h1 : ∀ᵐ ω : Clocks ∂law, ∀ (N m : ℕ) (t : ℝ≥0), t ≤ N → Admissible (K : ℝ) fun j ↦
      ((course (rule K) (ramp K) (only (Icc (-(m : ℤ)) m) (RingsAt ω)) t j : ℤ) : ℝ) := by
    refine ae_all_iff.2 fun N ↦ ae_all_iff.2 fun m ↦ ?_
    have hq : ∀ _ : ℤ, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
    obtain ⟨L, hL⟩ := Growth.Line.exists_record hq (wide m) N
    have e1 := Growth.Line.ae_simple_rates fun _ : ℤ ↦ (1 : ℝ)
    have e2 := Growth.Line.ae_rates_mem fun _ : ℤ ↦ (1 : ℝ)
    rw [← law_eq_field] at e1 e2
    filter_upwards [e1, e2, ae_sparse] with ω g1 g2 g3 t ht
    have g4 := course_only_eq (u := realRule K) (x₀ := steep K 0) hL g1 g2 g3 (fun _ _ ↦ Iff.rfl)
      (fun _ ↦ 1) ht
    have g5 := (admissible_steep (K := (K : ℝ)) K.cast_nonneg 0).run_box K.cast_nonneg
      (L ((t : ℝ), true) ω)
    have e : (fun j ↦ ((course (rule K) (ramp K) (only (Icc (-(m : ℤ)) m) (RingsAt ω)) t j : ℤ) :
        ℝ)) = (box (K : ℝ) (wide m)).run (steep K 0) (L ((t : ℝ), true) ω) := by
      refine funext fun j ↦ (cast_course (g3.only _) t j).symm.trans ?_
      rw [← coe_wide]
      exact g4 j
    rw [e]
    exact g5
  filter_upwards [h1, ae_sparse] with ω h1 h2 t
  obtain ⟨N, hN⟩ := exists_nat_ge t
  have two : ∀ j, ∃ m : ℕ, course (rule K) (ramp K) (only (Icc (-(m : ℤ)) m) (RingsAt ω)) t j =
      height K t j ω ∧ course (rule K) (ramp K) (only (Icc (-(m : ℤ)) m) (RingsAt ω)) t (j + 1) =
        height K t (j + 1) ω := fun j ↦
    ((eventually_course_only (u := rule K) (x₀ := ramp K) h2 t j).and
      (eventually_course_only (u := rule K) (x₀ := ramp K) h2 t (j + 1))).exists
  constructor
  · refine monotone_int_of_le_succ fun j ↦ ?_
    obtain ⟨m, e1, e2⟩ := two j
    have h3 : ((course (rule K) (ramp K) (only (Icc (-(m : ℤ)) m) (RingsAt ω)) t j : ℤ) : ℝ) ≤
        ((course (rule K) (ramp K) (only (Icc (-(m : ℤ)) m) (RingsAt ω)) t (j + 1) : ℤ) : ℝ) :=
      (h1 N m t hN).up (by omega : j ≤ j + 1)
    rwa [e1, e2] at h3
  · refine monotone_int_of_le_succ fun j ↦ ?_
    obtain ⟨m, e1, e2⟩ := two j
    have h3 : (K : ℝ) * (j : ℝ) -
        ((course (rule K) (ramp K) (only (Icc (-(m : ℤ)) m) (RingsAt ω)) t j : ℤ) : ℝ) ≤
          (K : ℝ) * ((j + 1 : ℤ) : ℝ) -
        ((course (rule K) (ramp K) (only (Icc (-(m : ℤ)) m) (RingsAt ω)) t (j + 1) : ℤ) : ℝ) :=
      (h1 N m t hN).room (by omega : j ≤ j + 1)
    rwa [e1, e2] at h3

/-- **Heights never go down.** -/
theorem height_mono (hω : Sparse (RingsAt ω))
    (hA : ∀ t, Admissible (K : ℝ) fun j ↦ (height K t j ω : ℝ)) (j : ℤ) {s t : ℝ≥0}
    (hst : s ≤ t) : height K s j ω ≤ height K t j ω := by
  have hx := follows_height (K := K) hω
  -- a ring lowers no height
  have step : ∀ v, height K v j ω ≤ move (rule K) (fun j ↦ height K v j ω) j := by
    intro v
    have h1 : (height K v j ω : ℝ) ≤ height K v (j + 1) ω := (hA v).up (by omega : j ≤ j + 1)
    have h2 : (K : ℝ) * ((j - 1 : ℤ) : ℝ) - height K v (j - 1) ω ≤
        (K : ℝ) * (j : ℝ) - height K v j ω := (hA v).room (by omega : j - 1 ≤ j)
    have h3 : (height K v j ω : ℝ) ≤ height K v (j - 1) ω + K := by
      rw [Int.cast_sub, Int.cast_one] at h2
      linarith
    have h4 : height K v j ω ≤ height K v (j - 1) ω + K := by exact_mod_cast h3
    have h5 : height K v j ω ≤ height K v (j + 1) ω := by exact_mod_cast h1
    have h6 : height K v j ω ≤ min (height K v j ω + 1)
        (min (height K v (j + 1) ω) (height K v (j - 1) ω + K)) :=
      le_min (by omega) (le_min h5 h4)
    exact h6
  have key : ∀ n : ℕ, ∀ t, {r | r ≤ t ∧ RingsAt ω j r}.ncard = n → ∀ s, s ≤ t →
      height K s j ω ≤ height K t j ω := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t hn s hs
      rcases hω.empty_or_last (Subset.refl {r | r ≤ t ∧ RingsAt ω j r}) with h | ⟨r, hr, h₀⟩
      · have h1 : height K t j ω = height K s j ω := hx.still j s t hs fun r _ hr hr' ↦ by
          have h2 : r ∈ {r | r ≤ t ∧ RingsAt ω j r} := ⟨hr, hr'⟩
          rw [h] at h2
          exact notMem_empty r h2
        exact h1.ge
      · have hrt : r ≤ t := hr.1.1
        rcases lt_or_ge s r with h2 | h2
        · have h1 : height K t j ω = height K r j ω := hx.still j r t hrt fun v hv hv' hv'' ↦
            absurd (hr.2 ⟨hv', hv''⟩) (not_le.2 hv)
          have hne : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h₀⟩
          have hlt : ∀ᶠ v in 𝓝[<] r, v < r := self_mem_nhdsWithin
          have hgt : ∀ᶠ v in 𝓝[<] r, s < v :=
            (eventually_gt_nhds h2).filter_mono nhdsWithin_le_nhds
          obtain ⟨v, ⟨h3, h4⟩, h5⟩ := (((hx.ring j r hr.1.2).and hlt).and hgt).exists
          have hsub : {q | q ≤ v ∧ RingsAt ω j q} ⊆ {q | q ≤ t ∧ RingsAt ω j q} := fun q hq ↦
            ⟨hq.1.trans (h4.le.trans hrt), hq.2⟩
          have h6 : {q | q ≤ v ∧ RingsAt ω j q}.ncard < {q | q ≤ t ∧ RingsAt ω j q}.ncard :=
            ncard_lt_ncard ((ssubset_iff_of_subset hsub).2
              ⟨r, hr.1, fun h' ↦ absurd h'.1 (not_le.2 h4)⟩) (hω.finite j t)
          have h7 := ih _ (h6.trans_eq hn) v rfl s h5.le
          rw [h1]
          exact h7.trans ((step v).trans h3.ge)
        · have h1 : height K t j ω = height K s j ω := hx.still j s t hs fun v hv hv' hv'' ↦
            absurd (hr.2 ⟨hv', hv''⟩) (not_le.2 (h2.trans_lt hv))
          exact h1.ge
  exact key _ t rfl s hst

end KExclusionFlux.KExclusion.Whole
