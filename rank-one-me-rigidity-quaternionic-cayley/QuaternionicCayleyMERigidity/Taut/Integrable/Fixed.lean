/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Integrable.FixedQuadratic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Compactness.Compact

/-!
# Almost fixed convex combinations for seminorms near the quadratic ones

The proof of `FixedStatement`. Suppose that it fails for exponents `r_n → 2` and constants
`2 (n + 1)`. In each counterexample take a convex combination `c_n` that cannot be replaced by one
that is moved half as much and lies within `n + 1` times the displacement `d_n` of `c_n`. In the
scale `d_n`, seen from `c_n`, the seminorms have a limit along an ultrafilter. The limit satisfies
the parallelogram law, so it has almost fixed convex combinations. One of them, put back into the
counterexample with a large number `n`, is moved less than half as much as `c_n`: a contradiction.

This is the argument of D. Fisher and G. Margulis, in the form of U. Bader, A. Furman, T. Gelander
and N. Monod, *Property (T) and rigidity for actions on Banach spaces*, Acta Math. 198 (2007).
-/

set_option autoImplicit false

@[expose] public section

open Filter Topology
open QuaternionicCayleyMERigidity.Lib.WordMetric

namespace QuaternionicCayleyMERigidity.Lib.Taut.Integrable

universe u

variable {G : Type u} [Group G]

/-- Multiplication by `c` from the right: the point mass at `g` goes to the translate of `c`. -/
noncomputable def rightMul (c : G →₀ ℝ) : (G →₀ ℝ) →ₗ[ℝ] (G →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun g => translate g c

theorem rightMul_single (c : G →₀ ℝ) (g : G) (t : ℝ) :
    rightMul c (Finsupp.single g t) = t • translate g c := by
  rw [rightMul, Finsupp.linearCombination_single]

theorem rightMul_one (c : G →₀ ℝ) : rightMul c (Finsupp.single 1 1) = c := by
  rw [rightMul_single, one_smul, translate_one]

theorem rightMul_translate (c : G →₀ ℝ) (s : G) (a : G →₀ ℝ) :
    rightMul c (translate s a) = translate s (rightMul c a) := by
  have h : rightMul c ∘ₗ translate s = translate s ∘ₗ rightMul c := by
    refine Finsupp.lhom_ext fun x t => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, translate_single, rightMul_single,
      rightMul_single, map_smul, translate_mul]
  exact LinearMap.congr_fun h a

theorem total_rightMul (c a : G →₀ ℝ) : total (rightMul c a) = total a * total c := by
  have h : total ∘ₗ rightMul c = total c • (total : (G →₀ ℝ) →ₗ[ℝ] ℝ) := by
    refine Finsupp.lhom_ext fun x t => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, rightMul_single, map_smul, total_translate,
      total_single, smul_eq_mul, smul_eq_mul, mul_comm]
  have h1 := LinearMap.congr_fun h a
  rw [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm] at h1
  exact h1

theorem total_rightMul_eq_zero (c : G →₀ ℝ) {a : G →₀ ℝ} (ha : total a = 0) :
    total (rightMul c a) = 0 := by
  rw [total_rightMul, ha, zero_mul]

theorem IsConvexComb.rightMul {c y : G →₀ ℝ} (hc : IsConvexComb c) (hy : IsConvexComb y) :
    IsConvexComb (rightMul c y) where
  nonneg g := by
    rw [Integrable.rightMul, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (hy.nonneg k) ((hc.translate k).nonneg g)
  total_eq := by rw [total_rightMul, hy.total_eq, hc.total_eq, one_mul]

theorem IsClarksonSeminorm.invariant {r : ℝ} {N : (G →₀ ℝ) → ℝ} (h : IsClarksonSeminorm r N) :
    IsInvariantSeminorm N where
  nonneg a _ := h.nonneg a
  smul := h.smul
  add_le := h.add_le
  map_translate := h.translate

/-- The displacement of `c`, summed over `S`. -/
noncomputable def move (S : Finset G) (N : (G →₀ ℝ) → ℝ) (c : G →₀ ℝ) : ℝ :=
  ∑ s ∈ S, N (translate s c - c)

namespace IsInvariantSeminorm

variable {N : (G →₀ ℝ) → ℝ}

theorem move_nonneg (h : IsInvariantSeminorm N) (S : Finset G) (c : G →₀ ℝ) : 0 ≤ move S N c :=
  Finset.sum_nonneg fun s _ => h.nonneg _ (total_translate_sub s c)

theorem le_move (h : IsInvariantSeminorm N) {S : Finset G} {s : G} (hs : s ∈ S) (c : G →₀ ℝ) :
    N (translate s c - c) ≤ move S N c :=
  Finset.single_le_sum (f := fun s => N (translate s c - c))
    (fun s _ => h.nonneg _ (total_translate_sub s c)) hs

/-- An unsuccessful search for an almost fixed convex combination stops at some `c`: nothing within
distance `A * move c` of `c` is moved half as much. -/
theorem exists_stuck (h : IsInvariantSeminorm N) (S : Finset G) {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η)
    (hfail : ∀ c, IsConvexComb c → (∀ s ∈ S, N (translate s c - c) ≤ η) →
      2 * A * move S N (Finsupp.single 1 1) < N (c - Finsupp.single 1 1)) :
    ∃ c, IsConvexComb c ∧ 0 < move S N c ∧
      ∀ y, IsConvexComb y → N (y - c) ≤ A * move S N c → move S N c / 2 < move S N y := by
  by_contra hno
  have hstep : ∀ c, IsConvexComb c → 0 < move S N c →
      ∃ y, IsConvexComb y ∧ N (y - c) ≤ A * move S N c ∧ move S N y ≤ move S N c / 2 := by
    intro c hc hpos
    by_contra hy
    refine hno ⟨c, hc, hpos, fun y h1 h2 => ?_⟩
    by_contra h3
    exact hy ⟨y, h1, h2, not_lt.1 h3⟩
  have hD := h.move_nonneg S (Finsupp.single 1 1)
  have claim : ∀ k : ℕ, ∃ c, IsConvexComb c ∧
      N (c - Finsupp.single 1 1) + 2 * A * move S N c ≤ 2 * A * move S N (Finsupp.single 1 1) ∧
      move S N c ≤ move S N (Finsupp.single 1 1) / 2 ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨Finsupp.single 1 1, isConvexComb_single 1, ?_, ?_⟩
      · rw [sub_self, h.zero, zero_add]
      · rw [pow_zero, div_one]
    | succ k ih =>
      obtain ⟨c, hc, h1, h2⟩ := ih
      rcases (h.move_nonneg S c).eq_or_lt with h0 | h0
      · refine ⟨c, hc, h1, ?_⟩
        rw [← h0]
        exact div_nonneg hD (pow_nonneg zero_le_two _)
      · obtain ⟨y, hy, h3, h4⟩ := hstep c hc h0
        refine ⟨y, hy, ?_, ?_⟩
        · have h5 := h.sub_le (hy.total_sub hc) (hc.total_sub (isConvexComb_single 1))
          have h6 := mul_le_mul_of_nonneg_left h4 hA
          linarith
        · refine h4.trans ?_
          rw [pow_succ, ← div_div]
          exact div_le_div_of_nonneg_right h2 zero_le_two
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (move S N (Finsupp.single 1 1) / η) one_lt_two
  obtain ⟨c, hc, h1, h2⟩ := claim k
  have h3 : move S N (Finsupp.single 1 1) / 2 ^ k ≤ η := by
    rw [div_le_iff₀ (pow_pos zero_lt_two k), mul_comm]
    exact ((div_lt_iff₀ hη).1 hk).le
  have h4 := hfail c hc fun s hs => (h.le_move hs c).trans (h2.trans h3)
  have h5 := mul_nonneg (mul_nonneg zero_le_two hA) (h.move_nonneg S c)
  linarith

end IsInvariantSeminorm

/-- The displacement by `g` is at most a multiple of the displacement by the generators. The factor
depends on `g` only, not on the seminorm. -/
theorem exists_factor {S : Finset G} (hS : IsSymmetricGeneratingSet (S : Set G)) (g : G) :
    ∃ K : ℝ, ∀ N : (G →₀ ℝ) → ℝ, IsInvariantSeminorm N → ∀ c,
      N (translate g c - c) ≤ K * move S N c := by
  have hg : g ∈ Subgroup.closure (S : Set G) := by
    rw [hS.closure_eq]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    refine ⟨1, fun N h c => ?_⟩
    rw [one_mul]
    exact h.le_move (Finset.mem_coe.1 hx) c
  | one =>
    refine ⟨0, fun N h c => ?_⟩
    rw [translate_one, sub_self, h.zero, zero_mul]
  | mul x y _ _ hx hy =>
    obtain ⟨K, hK⟩ := hx
    obtain ⟨L, hL⟩ := hy
    refine ⟨K + L, fun N h c => ?_⟩
    have e : translate (x * y) c - c = translate x (translate y c - c) + (translate x c - c) := by
      rw [translate_mul, map_sub, sub_add_sub_cancel]
    have h1 := h.add_le (translate x (translate y c - c)) (translate x c - c)
      (by rw [total_translate, total_translate_sub]) (total_translate_sub x c)
    rw [h.map_translate x _ (total_translate_sub y c)] at h1
    rw [e, add_mul]
    linarith [hK N h c, hL N h c]
  | inv x _ hx =>
    obtain ⟨K, hK⟩ := hx
    refine ⟨K, fun N h c => ?_⟩
    have e : translate x⁻¹ c - c = -translate x⁻¹ (translate x c - c) := by
      rw [map_sub, ← translate_mul, inv_mul_cancel, translate_one, neg_sub]
    rw [e, h.neg (by rw [total_translate, total_translate_sub]),
      h.map_translate _ _ (total_translate_sub x c)]
    exact hK N h c

/-- Seen from `c`, in the scale of its displacement, every function with sum `0` has bounded size.
The bound does not depend on the seminorm. -/
theorem exists_size_bound {S : Finset G} (hS : IsSymmetricGeneratingSet (S : Set G))
    (a : G →₀ ℝ) : ∃ K : ℝ, ∀ N : (G →₀ ℝ) → ℝ, IsInvariantSeminorm N → ∀ c, total c = 1 →
      N (rightMul c a - total a • c) ≤ K * move S N c := by
  have tot : ∀ b c : G →₀ ℝ, total c = 1 → total (rightMul c b - total b • c) = 0 := by
    intro b c hc
    rw [map_sub, total_rightMul, map_smul, hc, smul_eq_mul, sub_self]
  induction a using Finsupp.induction_linear with
  | zero =>
    refine ⟨0, fun N h c _ => ?_⟩
    rw [map_zero, map_zero, zero_smul, sub_self, h.zero, zero_mul]
  | add a b ha hb =>
    obtain ⟨K, hK⟩ := ha
    obtain ⟨L, hL⟩ := hb
    refine ⟨K + L, fun N h c hc => ?_⟩
    have e : rightMul c (a + b) - total (a + b) • c =
        (rightMul c a - total a • c) + (rightMul c b - total b • c) := by
      rw [map_add, map_add, add_smul, add_sub_add_comm]
    rw [e, add_mul]
    exact (h.add_le _ _ (tot a c hc) (tot b c hc)).trans (add_le_add (hK N h c hc) (hL N h c hc))
  | single g t =>
    obtain ⟨K, hK⟩ := exists_factor hS g
    refine ⟨|t| * K, fun N h c _ => ?_⟩
    rw [rightMul_single, total_single, ← smul_sub, h.smul _ _ (total_translate_sub g c), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK N h c) (abs_nonneg t)

/-- A bounded sequence of nonnegative numbers has a limit along an ultrafilter. -/
theorem exists_tendsto_ultrafilter (ω : Ultrafilter ℕ) {x : ℕ → ℝ} {K : ℝ} (h0 : ∀ n, 0 ≤ x n)
    (h1 : ∀ n, x n ≤ K) : ∃ L, Tendsto x ω (𝓝 L) := by
  obtain ⟨L, _, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := K)).ultrafilter_le_nhds (ω.map x) (by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
    exact Filter.univ_mem' fun n => ⟨h0 n, h1 n⟩)
  exact ⟨L, hL⟩

/-- **Limits of seminorms.** If the exponents tend to `2`, then the limit of the seminorms, each seen
from `c n` in the scale `d n`, is an invariant seminorm with the parallelogram law. -/
theorem exists_limit {S : Finset G} (hS : IsSymmetricGeneratingSet (S : Set G)) (ω : Ultrafilter ℕ)
    {r : ℕ → ℝ} {N : ℕ → (G →₀ ℝ) → ℝ} {c : ℕ → G →₀ ℝ} (hr : Tendsto r ω (𝓝 2))
    (hN : ∀ n, IsClarksonSeminorm (r n) (N n)) (hc : ∀ n, total (c n) = 1)
    (hd : ∀ n, 0 < move S (N n) (c n)) :
    ∃ L : (G →₀ ℝ) → ℝ, IsInvariantSeminorm L ∧
      (∀ a b, total a = 0 → total b = 0 →
        L (a + b) ^ 2 + L (a - b) ^ 2 ≤ 2 * (L a ^ 2 + L b ^ 2)) ∧
      ∀ a, total a = 0 →
        Tendsto (fun n => N n (rightMul (c n) a) / move S (N n) (c n)) ω (𝓝 (L a)) := by
  have hlim : ∀ a : G →₀ ℝ, ∃ l : ℝ, total a = 0 →
      Tendsto (fun n => N n (rightMul (c n) a) / move S (N n) (c n)) ω (𝓝 l) := by
    intro a
    by_cases ha : total a = 0
    · obtain ⟨K, hK⟩ := exists_size_bound hS a
      obtain ⟨l, hl⟩ := exists_tendsto_ultrafilter ω
        (x := fun n => N n (rightMul (c n) a) / move S (N n) (c n)) (K := K)
        (fun n => div_nonneg ((hN n).nonneg _) (hd n).le) fun n => by
          have h1 := hK (N n) (hN n).invariant (c n) (hc n)
          rw [ha, zero_smul, sub_zero] at h1
          exact (div_le_iff₀ (hd n)).2 h1
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose L hL using hlim
  have t0 : ∀ (n : ℕ) {a : G →₀ ℝ}, total a = 0 → total (rightMul (c n) a) = 0 :=
    fun n _ ha => total_rightMul_eq_zero (c n) ha
  have tadd : ∀ {a b : G →₀ ℝ}, total a = 0 → total b = 0 → total (a + b) = 0 :=
    fun ha hb => by rw [map_add, ha, hb, add_zero]
  have tsub : ∀ {a b : G →₀ ℝ}, total a = 0 → total b = 0 → total (a - b) = 0 :=
    fun ha hb => by rw [map_sub, ha, hb, sub_zero]
  refine ⟨L, ⟨fun a ha => ?_, fun t a ha => ?_, fun a b ha hb => ?_, fun s a ha => ?_⟩,
    fun a b ha hb => ?_, hL⟩
  · exact ge_of_tendsto' (hL a ha) fun n => div_nonneg ((hN n).nonneg _) (hd n).le
  · have ht : total (t • a) = 0 := by rw [map_smul, ha, smul_zero]
    refine tendsto_nhds_unique (hL (t • a) ht) (((hL a ha).const_mul |t|).congr fun n => ?_)
    rw [map_smul, (hN n).smul _ _ (t0 n ha), mul_div_assoc]
  · refine le_of_tendsto_of_tendsto' (hL (a + b) (tadd ha hb)) ((hL a ha).add (hL b hb))
      fun n => ?_
    rw [map_add, ← add_div]
    exact div_le_div_of_nonneg_right ((hN n).add_le _ _ (t0 n ha) (t0 n hb)) (hd n).le
  · have hs : total (translate s a) = 0 := by rw [total_translate, ha]
    refine tendsto_nhds_unique (hL (translate s a) hs) ((hL a ha).congr fun n => ?_)
    rw [rightMul_translate, (hN n).translate _ _ (t0 n ha)]
  · have hpow : ∀ a, total a = 0 → Tendsto
        (fun n => (N n (rightMul (c n) a) / move S (N n) (c n)) ^ r n) ω (𝓝 (L a ^ (2 : ℝ))) :=
      fun a ha => (hL a ha).rpow hr (Or.inr zero_lt_two)
    have h2 : Tendsto (fun n => (2 : ℝ) ^ (r n - 1)) ω (𝓝 (2 ^ ((2 : ℝ) - 1))) :=
      tendsto_const_nhds.rpow (hr.sub_const 1) (Or.inl two_ne_zero)
    have h3 := le_of_tendsto_of_tendsto' ((hpow (a + b) (tadd ha hb)).add
      (hpow (a - b) (tsub ha hb))) (h2.mul ((hpow a ha).add (hpow b hb))) fun n => by
        have e : ∀ x : G →₀ ℝ, (N n x / move S (N n) (c n)) ^ r n =
            N n x ^ r n / move S (N n) (c n) ^ r n :=
          fun x => Real.div_rpow ((hN n).nonneg x) (hd n).le _
        rw [e, e, e, e, map_add, map_sub, ← add_div, ← add_div, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right ((hN n).clarkson _ _ (t0 n ha) (t0 n hb))
          (Real.rpow_nonneg (hd n).le _)
    have e1 : (2 : ℝ) ^ ((2 : ℝ) - 1) = 2 := by norm_num
    rw [e1, Real.rpow_two, Real.rpow_two, Real.rpow_two, Real.rpow_two] at h3
    exact h3

/-- **Almost fixed convex combinations.** -/
theorem fixedStatement : FixedStatement.{u} := by
  intro G _ S hS hT
  by_contra hno
  have hone : ∀ N : (G →₀ ℝ) → ℝ, move S N (Finsupp.single 1 1) =
      ∑ s ∈ S, N (Finsupp.single s 1 - Finsupp.single 1 1) := by
    intro N
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [translate_single, mul_one]
  have step : ∀ n : ℕ, ∃ (r : ℝ) (N : (G →₀ ℝ) → ℝ) (c : G →₀ ℝ),
      2 ≤ r ∧ r ≤ 2 + 1 / ((n : ℝ) + 1) ∧ IsClarksonSeminorm r N ∧ IsConvexComb c ∧
      0 < move S N c ∧ ∀ y, IsConvexComb y → N (y - c) ≤ ((n : ℝ) + 1) * move S N c →
        move S N c / 2 < move S N y := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    by_contra hstep
    refine hno ⟨2 + 1 / ((n : ℝ) + 1), lt_add_of_pos_right _ (div_pos one_pos hn),
      2 * ((n : ℝ) + 1), fun r h2 hr N hN η hη => ?_⟩
    by_contra hbad
    obtain ⟨c, hc, h1, h3⟩ := hN.invariant.exists_stuck S hn.le hη fun c hc hs => by
      by_contra h4
      refine hbad ⟨c, hc, hs, ?_⟩
      rw [← hone N]
      exact not_lt.1 h4
    exact hstep ⟨r, N, c, h2, hr, hN, hc, h1, h3⟩
  choose r N c hr2 hr hN hc hd hmin using step
  let ω : Ultrafilter ℕ := hyperfilter ℕ
  have hω : (ω : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hrlim : Tendsto r ω (𝓝 2) := by
    have h1 : Tendsto (fun n : ℕ => (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 2) := by
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 2
      rwa [add_zero] at h2
    exact (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 hr2 hr).mono_left hω
  obtain ⟨L, hL, hq, hlim⟩ := exists_limit hS ω hrlim hN (fun n => (hc n).total_eq) hd
  have hcard : (0 : ℝ) < 4 * ((S.card : ℝ) + 1) := by positivity
  obtain ⟨y, hy, hfix⟩ := hL.exists_almost_fixed hq hT (inv_pos.2 hcard)
  have hsum : ∑ s ∈ S, L (translate s y - y) < 1 / 2 := by
    have h1 : ∑ s ∈ S, L (translate s y - y) ≤ S.card • (4 * ((S.card : ℝ) + 1))⁻¹ :=
      Finset.sum_le_card_nsmul _ _ _ fun s _ => hfix s
    refine h1.trans_lt ?_
    rw [nsmul_eq_mul, ← div_eq_mul_inv, div_lt_div_iff₀ hcard two_pos]
    have h2 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    linarith
  have t1 : total (y - Finsupp.single 1 1) = 0 := hy.total_sub (isConvexComb_single 1)
  have ev1 : ∀ᶠ n in (ω : Filter ℕ),
      ∑ s ∈ S, N n (rightMul (c n) (translate s y - y)) / move S (N n) (c n) < 1 / 2 :=
    (tendsto_finsetSum S fun s _ => hlim _ (total_translate_sub s y)).eventually_lt_const hsum
  have ev2 : ∀ᶠ n in (ω : Filter ℕ),
      N n (rightMul (c n) (y - Finsupp.single 1 1)) / move S (N n) (c n) <
        L (y - Finsupp.single 1 1) + 1 :=
    (hlim _ t1).eventually_lt_const (lt_add_one _)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ev3 : ∀ᶠ n : ℕ in (ω : Filter ℕ), L (y - Finsupp.single 1 1) + 1 ≤ (n : ℝ) :=
    (hcast.eventually_ge_atTop _).filter_mono hω
  obtain ⟨n, h1, h2, h3⟩ := (ev1.and (ev2.and ev3)).exists
  have hz := (hc n).rightMul hy
  have e1 : rightMul (c n) y - c n = rightMul (c n) (y - Finsupp.single 1 1) := by
    rw [map_sub, rightMul_one]
  have hnear : N n (rightMul (c n) y - c n) ≤ ((n : ℝ) + 1) * move S (N n) (c n) := by
    rw [e1]
    refine (div_le_iff₀ (hd n)).1 ?_
    linarith
  have h4 := hmin n _ hz hnear
  have e2 : move S (N n) (rightMul (c n) y) =
      ∑ s ∈ S, N n (rightMul (c n) (translate s y - y)) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_sub, rightMul_translate]
  rw [← Finset.sum_div, div_lt_iff₀ (hd n), ← e2] at h1
  linarith

end QuaternionicCayleyMERigidity.Lib.Taut.Integrable
