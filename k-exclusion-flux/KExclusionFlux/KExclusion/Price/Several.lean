/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Starts
public import KExclusionFlux.KExclusion.Price.Turn

/-!
# Several heights at once, and heights as prices of ways into the past

`KExclusion/Price/Starts` says that the height of K-exclusion at one place has the law of a least
price, `heightAt`.  Here the same is said of the heights at finitely many places together.

* `integral_heights_hush`: with the clocks of a box the heights at the places `x i` have jointly the
  law of `heightAt` at these places.  This is an equation in every box, for places in the box and
  all measurable functions `G` of the heights that grow at most exponentially.
* `tendsto_semi_heights`: in the limit of large boxes the same holds with all clocks.

In `heightAt` the ways run from the start of the heights to the place `x`.  With the time turned
around (`KExclusion/Price/Turn`) they run from `x` to an end `y`, where the price `φ y` is paid.
The least price is then `toEnds a b φ ω n x`, and `a` is the price of a step to the right.

* `heightAt_turn`: for every admissible start `g` and every `p` from `0` to `K` the height at `x`
  is `p * x` plus the least price from `x`, with the prices `g y - p * y` of the ends and the clocks
  heard backwards.  Here a step to the right costs `p` and a step to the left `K - p`, the
  other way round than in `heightAt`.
* `integral_heights_eq_toEnds`, `semi_eq_toEnds`: so the heights at the places `x i` have jointly
  the law of these least prices, with all clocks and with those of a box.

That heights of growth rules of this kind are least prices of ways is due to T. Seppäläinen
(Ann. Probab. 27 (1999), 361-415).
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Topology
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

open Growth Growth.Rings

variable {κ : Type*} [Fintype κ] {a b K p : ℝ} {g : ℤ → ℝ}

/-! ### Functions of several heights that grow at most exponentially -/

section Several

variable {G : (κ → ℝ) → ℝ} {C c : ℝ}

theorem growth_nonneg_several (hG : ∀ r, |G r| ≤ C * Real.exp (c * ∑ i, |r i|)) : 0 ≤ C := by
  have h1 := (abs_nonneg _).trans (hG fun _ ↦ 0)
  by_contra h
  exact absurd h1 (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 h) (Real.exp_pos _)))

theorem growth_shift (hc : 0 ≤ c) (hG : ∀ r, |G r| ≤ C * Real.exp (c * ∑ i, |r i|)) (d : κ → ℝ)
    (r : κ → ℝ) : |G fun i ↦ r i + d i| ≤
      C * Real.exp (c * ∑ i, |d i|) * Real.exp (c * ∑ i, |r i|) := by
  refine (hG _).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (growth_nonneg_several hG)
  have h1 : ∑ i, |r i + d i| ≤ ∑ i, (|d i| + |r i|) := Finset.sum_le_sum fun i _ ↦
    (abs_add_le (r i) (d i)).trans (add_comm |r i| |d i|).le
  rw [Finset.sum_add_distrib] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hc
  rw [mul_add] at h2
  exact h2

/-- A function of several heights is tame if it grows at most exponentially. -/
theorem tame_several (K : ℝ) (s : Finset ℤ) (x : κ → ℤ) (hc : 0 ≤ c)
    (hG : ∀ r, |G r| ≤ C * Real.exp (c * ∑ i, |r i|)) :
    (box K s).Tame fun h ↦ G fun i ↦ h (x i) := by
  intro h
  have hC := growth_nonneg_several hG
  choose M hM using fun i ↦ exists_abs_run_le K s (x i) h
  refine ⟨C * Real.exp (c * ∑ i, M i), Real.exp (c * (Fintype.card κ * (1 + |K|))),
    mul_nonneg hC (Real.exp_pos _).le, (Real.exp_pos _).le, fun l ↦ (hG _).trans ?_⟩
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  have h1 : ∑ i, |(box K s).run h l (x i)| ≤ ∑ i, (M i + l.length * (1 + |K|)) :=
    Finset.sum_le_sum fun i _ ↦ hM i l
  have h2 : ∑ i, (M i + l.length * (1 + |K|)) =
      ∑ i, M i + Fintype.card κ * (l.length * (1 + |K|)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [h2] at h1
  refine (mul_le_mul_of_nonneg_left h1 hc).trans (le_of_eq ?_)
  ring

theorem exp_mul_sum_le (hc : 0 ≤ c) (u : κ → ℝ) :
    Real.exp (c * ∑ i, u i) ≤ 1 + ∑ i, Real.exp (c * (Fintype.card κ * u i)) := by
  rcases isEmpty_or_nonempty κ with h | h
  · simp
  · obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
    have h1 : ∑ i, u i ≤ Fintype.card κ * u j := by
      have h2 := Finset.sum_le_card_nsmul Finset.univ u (u j) hj
      rwa [Finset.card_univ, nsmul_eq_mul] at h2
    have h3 : Real.exp (c * (Fintype.card κ * u j)) ≤
        ∑ i, Real.exp (c * (Fintype.card κ * u i)) :=
      Finset.single_le_sum (f := fun i ↦ Real.exp (c * (Fintype.card κ * u i)))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j)
    have h4 := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hc)
    linarith

/-- The least price at a place is at most the start there and the rings at this place. -/
theorem abs_heightAt_hush_le (hg : Admissible K g) (hp : 0 ≤ p) (hpK : p ≤ K) (m n : ℕ)
    (ω : Blocks) (x : ℤ) :
    |heightAt K p g (hush (columns (wide m)) ω) n x| ≤ |g x| + heard ω x 0 n := by
  obtain ⟨η, hη⟩ : ∃ η, η = hush (columns (wide m)) ω := ⟨_, rfl⟩
  have h2 := le_heightAt hg hp hpK η n x
  have h3 := heightAt_le hg hp hpK η n x x
  have h4 := price_le_stay (A := Set.univ) (m := 0) (n := n) (z := x) (sub_nonneg.2 hpK) hp
    (fun _ _ ↦ Set.mem_univ _) η x x
  have h5 : heard η x 0 n ≤ heard ω x 0 n := by
    rw [hη]
    exact heard_hush_le _ ω x 0 n
  rw [sub_self, mul_zero, add_zero] at h3
  rw [toll_self, zero_add, add_zero] at h4
  rw [← hη]
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [neg_abs_le (g x), heard_nonneg ω x 0 n]
  · linarith [le_abs_self (g x)]

theorem integrable_exp_stays (x : κ → ℤ) (n : ℕ) (d : κ → ℝ) (c : ℝ) :
    Integrable (fun ω ↦ 1 + ∑ i, Real.exp (c * (Fintype.card κ * (d i + heard ω (x i) 0 n))))
      blockLaw := by
  refine (integrable_const 1).add (integrable_finsetSum _ fun i _ ↦ ?_)
  refine (integrable_exp_stay (x i) 0 n (d i) (c * Fintype.card κ)).congr (ae_of_all _ fun ω ↦ ?_)
  exact congrArg Real.exp (mul_assoc _ _ _)

/-! ### The heights in a box -/

omit [Fintype κ] in
/-- **The least prices at several places, with the clocks in `s`, have jointly the law of the prices
that are changed ring by ring.** -/
theorem integral_bests {A : ℤ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : Fair a b A)
    (hA0 : ∀ z, 0 ≤ A z) (s : Finset ℤ) (n : ℕ) (z : κ → ℤ) (hGm : Measurable G)
    (hT : (prices a b s).Tame fun B ↦ G fun i ↦ B (z i)) :
    ∫ ω, G (fun i ↦ best a b A (hush (columns s) ω) n (z i)) ∂blockLaw =
      (prices a b s).semi n (fun B ↦ G fun i ↦ B (z i)) A := by
  have h1 : Measurable fun ω : Blocks ↦ G fun i ↦ best a b A (hush (columns s) ω) n (z i) :=
    hGm.comp (measurable_pi_iff.2 fun i ↦
      (measurable_best a b A n (z i)).comp (measurable_hush (columns s)))
  have hq : ∀ _ : ℤ, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  obtain ⟨L, hL⟩ := Growth.Line.exists_record hq s n
  have h2 : ∀ᵐ ω ∂law, (G fun i ↦ best a b A (hush (columns s) (blocks ω)) n (z i)) =
      G fun i ↦ (prices a b s).run A (L ((n : ℝ), true) ω) (z i) := by
    have g1 := Growth.Line.ae_simple_rates fun _ : ℤ ↦ (1 : ℝ)
    have g2 := Growth.Line.ae_rates_mem fun _ : ℤ ↦ (1 : ℝ)
    rw [← law_eq_field] at g1 g2
    filter_upwards [g1, g2] with ω g3 g4
    refine congrArg G (funext fun i ↦ ?_)
    have g5 := ofReal_state ha hb (⟨hL, g3, g4⟩ : Recorded n L ω) hA hA0 n le_rfl (z i)
    have g6 : best a b A (hush (columns s) (blocks ω)) n (z i) =
        state a b A L ω ((n : ℝ), true) (z i) := by
      unfold best
      rw [← g5]
      exact ENNReal.toReal_ofReal (state_nonneg hA hA0 L ω _ (z i))
    exact g6
  have h3 : ∫ ω, G (fun i ↦ best a b A (hush (columns s) ω) n (z i)) ∂blockLaw =
      ∫ ω, G (fun i ↦ best a b A (hush (columns s) (blocks ω)) n (z i)) ∂law := by
    rw [← map_blocks]
    exact integral_map measurable_blocks.aemeasurable h1.aestronglyMeasurable
  have h4 : ∫ ω, G (fun i ↦ (prices a b s).run A (L ((n : ℝ), true) ω) (z i)) ∂law =
      (prices a b s).semi n (fun B ↦ G fun i ↦ B (z i)) A := by
    rw [law_eq_field]
    exact hL.mean hq (Nat.cast_nonneg n) le_rfl (R := prices a b s) (fun _ ↦ rfl) hT A
  exact h3.trans ((integral_congr_ae h2).trans h4)

/-- Near a box every start is a constant below prices that are fair and not negative. -/
theorem exists_start (hg : Admissible K g) (hp : 0 ≤ p) (hpK : p ≤ K) (m : ℕ) :
    ∃ (A : ℤ → ℝ) (M : ℝ), Fair (K - p) p A ∧ (∀ z, 0 ≤ A z) ∧
      ∀ z : ℤ, -(m : ℤ) - 1 ≤ z → z ≤ (m : ℤ) + 1 → g z = tilt p A z + -M := by
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ z ∈ Finset.Icc (-(m : ℤ) - 1) (m + 1), |g z - p * (z : ℝ)| :=
    ⟨_, rfl⟩
  refine ⟨fun z ↦ max (g z - p * (z : ℝ)) (-M) + M, M,
    (fair_max (fair_of_admissible hg p) (sub_nonneg.2 hpK) hp (-M)).add_const M,
      fun z ↦ ?_, fun z h1 h2 ↦ ?_⟩
  · have h1 : -M ≤ max (g z - p * (z : ℝ)) (-M) := le_max_right _ _
    change 0 ≤ max (g z - p * (z : ℝ)) (-M) + M
    linarith
  · have h3 : |g z - p * (z : ℝ)| ≤ M := by
      rw [hM]
      exact Finset.single_le_sum (f := fun y : ℤ ↦ |g y - p * (y : ℝ)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_Icc.2 ⟨h1, h2⟩)
    change g z = max (g z - p * (z : ℝ)) (-M) + M + p * (z : ℝ) + -M
    rw [max_eq_left (neg_le_of_abs_le h3)]
    ring

/-- The places next to the box are silent, so the start matters only near the box. -/
theorem heightAt_hush_eq (hg : Admissible K g) (hp : 0 ≤ p) (hpK : p ≤ K) {m : ℕ} {A : ℤ → ℝ}
    {M : ℝ} (hA : Fair (K - p) p A) (hA0 : ∀ z, 0 ≤ A z)
    (hs : ∀ z : ℤ, -(m : ℤ) - 1 ≤ z → z ≤ (m : ℤ) + 1 → g z = tilt p A z + -M) (ω : Blocks)
    (n : ℕ) {x : ℤ} (hx : -(m : ℤ) ≤ x) (hx' : x ≤ m) :
    heightAt K p g (hush (columns (wide m)) ω) n x =
      best (K - p) p A (hush (columns (wide m)) ω) n x + (p * (x : ℝ) + -M) := by
  have hgA : Admissible K fun z ↦ tilt p A z + -M := by
    have h1 := (admissible_tilt hA).add_const (-M)
    rwa [sub_add_cancel] at h1
  have hq : ∀ z : ℤ, z ∉ wide m → ∀ k < n, (hush (columns (wide m)) ω (z, k)).1 = 0 := by
    intro z hz k _
    have h1 : (z, k) ∉ columns (wide m) := hz
    exact congrArg Sigma.fst (hush_of_notMem h1 ω)
  have hu : -(m : ℤ) - 1 ∉ wide m := fun h ↦ by
    have h1 := mem_wide.1 h
    omega
  have hv : (m : ℤ) + 1 ∉ wide m := fun h ↦ by
    have h1 := mem_wide.1 h
    omega
  rw [heightAt_eq_of_start hg hgA hp hpK (by omega : -(m : ℤ) - 1 ≤ x)
    (by omega : x ≤ (m : ℤ) + 1) (hq _ hu) (hq _ hv) hs, best_eq hA0, ← iInf_add_right]
  · refine iInf_congr fun y ↦ ?_
    change A y + p * (y : ℝ) + -M + p * ((x : ℝ) - y) +
      price (K - p) p Set.univ (hush (columns (wide m)) ω) 0 n y x =
        A y + price (K - p) p Set.univ (hush (columns (wide m)) ω) 0 n y x + (p * (x : ℝ) + -M)
    ring
  · refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact add_nonneg (hA0 y) (price_nonneg _ _ _ _ _ _ _ _)

/-- **With the clocks of a box the least prices at several places have jointly the law of the
heights at these places.** -/
theorem integral_heights_hush (hg : Admissible K g) (hp : 0 ≤ p) (hpK : p ≤ K) (m n : ℕ)
    {x : κ → ℤ} (hx : ∀ i, |x i| ≤ (m : ℤ)) (hGm : Measurable G) (hc : 0 ≤ c)
    (hG : ∀ r, |G r| ≤ C * Real.exp (c * ∑ i, |r i|)) :
    ∫ ω, G (fun i ↦ heightAt K p g (hush (columns (wide m)) ω) n (x i)) ∂blockLaw =
      (box K (wide m)).semi n (fun h ↦ G fun i ↦ h (x i)) g := by
  have ha : 0 ≤ K - p := sub_nonneg.2 hpK
  have hK : K - p + p = K := sub_add_cancel K p
  obtain ⟨A, M, hAf, hA0, hs⟩ := exists_start hg hp hpK m
  have hF : (box (K - p + p) (wide m)).Tame fun h ↦ G fun i ↦ h (x i) + -M :=
    tame_several (K - p + p) (wide m) x hc (G := fun r ↦ G fun i ↦ r i + -M)
      (growth_shift hc hG fun _ ↦ -M)
  have hT : (prices (K - p) p (wide m)).Tame fun B ↦ G fun i ↦ tilt p B (x i) + -M :=
    hF.renumber (R := prices (K - p) p (wide m)) (σ := tilt p) (e := fun _ ↦ Equiv.refl _)
      (move_tilt (K - p) p (wide m))
  have e1 : ∫ ω, G (fun i ↦ heightAt K p g (hush (columns (wide m)) ω) n (x i)) ∂blockLaw =
      ∫ ω, G (fun i ↦ best (K - p) p A (hush (columns (wide m)) ω) n (x i) +
        p * (x i : ℝ) + -M) ∂blockLaw := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ congrArg G (funext fun i ↦ ?_))
    have h1 := abs_le.1 (hx i)
    exact (heightAt_hush_eq hg hp hpK hAf hA0 hs ω n h1.1 h1.2).trans (add_assoc _ _ _).symm
  have e2 := integral_bests ha hp hAf hA0 (wide m) n x
    (G := fun r ↦ G fun i ↦ r i + p * (x i : ℝ) + -M)
    (hGm.comp (measurable_pi_iff.2 fun i ↦
      ((measurable_pi_apply i).add_const _).add_const _)) hT
  have e3 : (prices (K - p) p (wide m)).semi n (fun B ↦ G fun i ↦ tilt p B (x i) + -M) A =
      (box K (wide m)).semi n (fun h ↦ G fun i ↦ h (x i) + -M) (tilt p A) := by
    have h1 := semi_prices hF (n : ℝ) A
    rwa [hK] at h1
  have e4 := semi_comm (R := box K (wide m)) (σ := fun h z ↦ h z + -M)
    (fun i h ↦ ringAt_add_const K i h (-M)) (n : ℝ) (fun h ↦ G fun i ↦ h (x i)) (tilt p A)
  have e5 : (box K (wide m)).semi n (fun h ↦ G fun i ↦ h (x i)) g =
      (box K (wide m)).semi n (fun h ↦ G fun i ↦ h (x i)) fun z ↦ tilt p A z + -M := by
    unfold semi
    refine tsum_congr fun l ↦ ?_
    refine congrArg (fun r ↦ (box K (wide m)).weight n l * G r) (funext fun i ↦ ?_)
    have h1 := abs_le.1 (hx i)
    exact run_congr_start K (s := wide m) (S := Set.Icc (-(m : ℤ) - 1) (m + 1))
      (fun j hj ↦ by
        have h2 := mem_wide.1 hj
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩) l g _
      (fun z hz ↦ hs z hz.1 hz.2) (x i) ⟨by omega, by omega⟩
  exact e1.trans (e2.trans (e3.trans (e4.symm.trans e5.symm)))

/-! ### All clocks -/

/-- **In large boxes the heights at several places have jointly nearly the law of the least
prices.** -/
theorem tendsto_semi_heights (hg : Admissible K g) (hp : 0 ≤ p) (hpK : p ≤ K) (n : ℕ)
    (x : κ → ℤ) (hGm : Measurable G) (hc : 0 ≤ c)
    (hG : ∀ r, |G r| ≤ C * Real.exp (c * ∑ i, |r i|)) :
    Tendsto (fun m : ℕ ↦ (box K (wide m)).semi n (fun h ↦ G fun i ↦ h (x i)) g) atTop
      (𝓝 (∫ ω, G (fun i ↦ heightAt K p g ω n (x i)) ∂blockLaw)) := by
  have hC := growth_nonneg_several hG
  have h1 : Tendsto (fun m : ℕ ↦ ∫ ω, G (fun i ↦ heightAt K p g (hush (columns (wide m)) ω) n
      (x i)) ∂blockLaw) atTop (𝓝 (∫ ω, G (fun i ↦ heightAt K p g ω n (x i)) ∂blockLaw)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ C * (1 + ∑ i, Real.exp (c * (Fintype.card κ * (|g (x i)| + heard ω (x i) 0 n)))))
      (fun m ↦ ?_) ((integrable_exp_stays x n (fun i ↦ |g (x i)|) c).const_mul C)
      (fun m ↦ ae_of_all _ fun ω ↦ ?_) ?_
    · have h2 : Measurable fun ω : Blocks ↦
          G fun i ↦ heightAt K p g (hush (columns (wide m)) ω) n (x i) :=
        hGm.comp (measurable_pi_iff.2 fun i ↦
          (measurable_heightAt K p g n (x i)).comp (measurable_hush _))
      exact h2.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      refine (hG _).trans (mul_le_mul_of_nonneg_left ?_ hC)
      have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        abs_heightAt_hush_le hg hp hpK m n ω (x i)
      exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 hc)).trans (exp_mul_sum_le hc _)
    · filter_upwards [ae_all_iff.2 fun i ↦ ae_eventually_heightAt_hush hg hp hpK n (x i)] with ω hω
      exact tendsto_const_nhds.congr' ((eventually_all.2 hω).mono fun m hm ↦
        congrArg G (funext fun i ↦ (hm i).symm))
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (∑ i, (x i).natAbs)] with m hm
  refine integral_heights_hush hg hp hpK m n (fun i ↦ ?_) hGm hc hG
  have h2 : (x i).natAbs ≤ ∑ j, (x j).natAbs :=
    Finset.single_le_sum (f := fun j ↦ (x j).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact abs_le.2 ⟨by omega, by omega⟩

end Several

/-! ### Ways into the past -/

/-- The least price from the place `x` through `n` units of time, if an end at `y` costs `φ y`.
This is meant for `φ` that keep these prices bounded below; for others the infimum is `0` in
Lean. -/
noncomputable def toEnds (a b : ℝ) (φ : ℤ → ℝ) (ω : Blocks) (n : ℕ) (x : ℤ) : ℝ :=
  ⨅ y : ℤ, price a b Set.univ ω 0 n x y + φ y

theorem measurable_toEnds (a b : ℝ) (φ : ℤ → ℝ) (n : ℕ) (x : ℤ) :
    Measurable fun ω : Blocks ↦ toEnds a b φ ω n x := by
  unfold toEnds
  exact Measurable.iInf fun y ↦ (measurable_price a b Set.univ 0 n x y).add_const _

/-- **A height is the least price of a way into the past.**  The way begins at the place `x` where
one looks, and at its end `y` it pays what the start of the heights has there. -/
theorem heightAt_turn (hg : Admissible K g) (hp : 0 ≤ p) (hpK : p ≤ K) {ω : Blocks}
    (hω : Between ω) (n : ℕ) (x : ℤ) : heightAt K p g ω n x =
      p * (x : ℝ) + toEnds p (K - p) (fun y ↦ g y - p * (y : ℝ)) (turn n ω) n x := by
  have h1 : ∀ y : ℤ, g y + p * ((x : ℝ) - y) + price (K - p) p Set.univ ω 0 n y x =
      price p (K - p) Set.univ (turn n ω) 0 n x y + (g y - p * (y : ℝ)) + p * (x : ℝ) := by
    intro y
    rw [price_turn_univ (sub_nonneg.2 hpK) hp hω n y x]
    ring
  have h2 : BddBelow (Set.range fun y : ℤ ↦
      price p (K - p) Set.univ (turn n ω) 0 n x y + (g y - p * (y : ℝ))) := by
    refine ⟨g x - p * (x : ℝ), ?_⟩
    rintro _ ⟨y, rfl⟩
    have h3 := le_term hg hp hpK ω n x y
    rw [h1 y] at h3
    exact sub_le_iff_le_add.2 h3
  exact (iInf_congr h1).trans ((iInf_add_right h2 (p * (x : ℝ))).trans (add_comm _ _))

omit [Fintype κ] in
/-- **The heights at several places have jointly the law of the least prices from these places into
the past.**  This is an equation of means for every measurable `G`.  For the indicator function of a
measurable set it says that both laws give this set the same probability.  If `G` is not integrable,
both sides are `0` in Lean, and the equation says nothing. -/
theorem integral_heights_eq_toEnds (hg : Admissible K g) (hp : 0 ≤ p) (hpK : p ≤ K) (n : ℕ)
    (x : κ → ℤ) {G : (κ → ℝ) → ℝ} (hGm : Measurable G) :
    ∫ ω, G (fun i ↦ heightAt K p g ω n (x i)) ∂blockLaw =
      ∫ ω, G (fun i ↦ p * (x i : ℝ) +
        toEnds p (K - p) (fun y ↦ g y - p * (y : ℝ)) ω n (x i)) ∂blockLaw := by
  have h1 : Measurable fun ω : Blocks ↦ G fun i ↦ p * (x i : ℝ) +
      toEnds p (K - p) (fun y ↦ g y - p * (y : ℝ)) ω n (x i) :=
    hGm.comp (measurable_pi_iff.2 fun i ↦ (measurable_toEnds _ _ _ n (x i)).const_add _)
  refine Eq.trans (integral_congr_ae ?_) (integral_turn h1 n)
  exact ae_between.mono fun ω hω ↦
    congrArg G (funext fun i ↦ heightAt_turn hg hp hpK hω n (x i))

/-- The same in a box: the heights there have jointly the law of the least prices into the past,
with the clocks of the box. -/
theorem semi_eq_toEnds (hg : Admissible K g) (hp : 0 ≤ p) (hpK : p ≤ K) (m n : ℕ) {x : κ → ℤ}
    (hx : ∀ i, |x i| ≤ (m : ℤ)) {G : (κ → ℝ) → ℝ} (hGm : Measurable G) {C c : ℝ} (hc : 0 ≤ c)
    (hG : ∀ r, |G r| ≤ C * Real.exp (c * ∑ i, |r i|)) :
    (box K (wide m)).semi n (fun h ↦ G fun i ↦ h (x i)) g =
      ∫ ω, G (fun i ↦ p * (x i : ℝ) + toEnds p (K - p) (fun y ↦ g y - p * (y : ℝ))
        (hush (columns (wide m)) ω) n (x i)) ∂blockLaw := by
  have h1 : Measurable fun ω : Blocks ↦ G fun i ↦ p * (x i : ℝ) + toEnds p (K - p)
      (fun y ↦ g y - p * (y : ℝ)) (hush (columns (wide m)) ω) n (x i) :=
    hGm.comp (measurable_pi_iff.2 fun i ↦
      ((measurable_toEnds _ _ _ n (x i)).comp (measurable_hush _)).const_add _)
  refine (integral_heights_hush hg hp hpK m n hx hGm hc hG).symm.trans
    (Eq.trans (integral_congr_ae ?_) (integral_turn h1 n))
  refine ae_between.mono fun ω hω ↦ congrArg G (funext fun i ↦ ?_)
  have h2 := heightAt_turn hg hp hpK (hω.hush (columns (wide m))) n (x i)
  rw [← hush_columns_turn] at h2
  exact h2

end KExclusionFlux.KExclusion.Price
