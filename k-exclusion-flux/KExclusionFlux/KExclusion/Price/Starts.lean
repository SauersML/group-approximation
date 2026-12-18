/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Boxes
public import KExclusionFlux.KExclusion.Price.Heights

/-!
# Heights are least prices, for every admissible start

`heightAt K p g ω n x` is the least price of all ways to the place `x` through `n` units of time, if
a way that begins at `y` pays `g y + p * (x - y)` first.  This file proves that these are the
heights of K-exclusion with the start `g` (`heightsArePrices`): in the box from `-m` to `m` the mean
of a function of the height at `x` tends to the mean of this function of `heightAt K p g ω n x`.

*Silent places.*  Let the clocks at two places `u ≤ v` be silent for `n` units of time.  If a way
leaves the places from `u` to `v`, let it wait at `u` or `v` instead.  This costs nothing, and all
steps outside are saved (`cost_clamp_le`).  So for `x` between `u` and `v` the clocks beyond `u` and
`v`, and the start beyond them, don't matter (`heightAt_eq_of_silent`, `heightAt_eq_of_start`).

* In the box from `-m` to `m` the places `-m - 1` and `m + 1` are silent.  So the start may be
  changed outside, and then `integral_best` applies (`integral_heightAt_hush`).
* With probability one there are silent places on both sides of `x` (`ae_exists_silent`).  So for
  almost all readings of the clocks the least price is the same in all large boxes.

That heights of growth rules of this kind are least prices of ways is due to T. Seppäläinen
(Ann. Probab. 27 (1999), 361-415).
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

open Growth Growth.Rings
open Growth.Line (Reading lintegral_poissonClock poissonClock ringWeight)

variable {a b K p : ℝ} {u v x : ℤ} {ω ω' : Blocks} {g g' : ℤ → ℝ}

/-! ### The nearest place between two places -/

/-- The place between `u` and `v` that is nearest to `z`. -/
def clamp (u v z : ℤ) : ℤ :=
  max u (min z v)

theorem clamp_of_mem {z : ℤ} (h : u ≤ z) (h' : z ≤ v) : clamp u v z = z := by
  unfold clamp
  rw [min_eq_left h', max_eq_right h]

theorem clamp_of_lt {z : ℤ} (h : z < u) (huv : u ≤ v) : clamp u v z = u := by
  unfold clamp
  rw [min_eq_left (h.le.trans huv), max_eq_left h.le]

theorem clamp_of_gt {z : ℤ} (h : v < z) (huv : u ≤ v) : clamp u v z = v := by
  unfold clamp
  rw [min_eq_right h.le, max_eq_right huv]

theorem le_clamp (u v z : ℤ) : u ≤ clamp u v z :=
  le_max_left _ _

theorem clamp_le (huv : u ≤ v) (z : ℤ) : clamp u v z ≤ v :=
  max_le huv (min_le_right _ _)

theorem toll_of_le (ha : 0 ≤ a) (hb : 0 ≤ b) {y z : ℤ} (h : y ≤ z) :
    toll a b y z = a * ((z : ℝ) - y) := by
  have h1 : (y : ℝ) ≤ z := Int.cast_le.2 h
  have h2 : b * ((y : ℝ) - z) ≤ a * ((z : ℝ) - y) := by
    nlinarith [mul_nonneg ha (sub_nonneg.2 h1), mul_nonneg hb (sub_nonneg.2 h1)]
  unfold toll
  exact max_eq_left h2

theorem toll_of_ge (ha : 0 ≤ a) (hb : 0 ≤ b) {y z : ℤ} (h : z ≤ y) :
    toll a b y z = b * ((y : ℝ) - z) := by
  have h1 : (z : ℝ) ≤ y := Int.cast_le.2 h
  have h2 : a * ((z : ℝ) - y) ≤ b * ((y : ℝ) - z) := by
    nlinarith [mul_nonneg ha (sub_nonneg.2 h1), mul_nonneg hb (sub_nonneg.2 h1)]
  unfold toll
  exact max_eq_right h2

/-- Every way to a place between `u` and `v` goes over the nearest place between them. -/
theorem toll_clamp_add (ha : 0 ≤ a) (hb : 0 ≤ b) (huv : u ≤ v) (y : ℤ) {z : ℤ} (h : u ≤ z)
    (h' : z ≤ v) : toll a b y (clamp u v y) + toll a b (clamp u v y) z = toll a b y z := by
  rcases lt_or_ge y u with h1 | h1
  · rw [clamp_of_lt h1 huv, toll_of_le ha hb h1.le, toll_of_le ha hb h,
      toll_of_le ha hb (h1.le.trans h)]
    ring
  · rcases lt_or_ge v y with h2 | h2
    · rw [clamp_of_gt h2 huv, toll_of_ge ha hb h2.le, toll_of_ge ha hb h',
        toll_of_ge ha hb (h'.trans h2.le)]
      ring
    · rw [clamp_of_mem h1 h2, toll_self, zero_add]

theorem toll_clamp_le (ha : 0 ≤ a) (hb : 0 ≤ b) (huv : u ≤ v) (y z : ℤ) :
    toll a b y (clamp u v y) + toll a b (clamp u v y) (clamp u v z) ≤
      toll a b y z + toll a b z (clamp u v z) := by
  rw [toll_clamp_add ha hb huv y (le_clamp u v z) (clamp_le huv z)]
  exact toll_triangle a b y z _

theorem sum_clamp_le (ha : 0 ≤ a) (hb : 0 ≤ b) (huv : u ≤ v) (k : ℕ) : ∀ q : Fin (k + 1) → ℤ,
    toll a b (q 0) (clamp u v (q 0)) +
        ∑ j : Fin k, toll a b (clamp u v (q j.castSucc)) (clamp u v (q j.succ)) ≤
      ∑ j : Fin k, toll a b (q j.castSucc) (q j.succ) +
        toll a b (q (Fin.last k)) (clamp u v (q (Fin.last k))) := by
  induction k with
  | zero =>
    intro q
    have e : q (Fin.last 0) = q 0 := rfl
    have e1 : ∑ j : Fin 0, toll a b (clamp u v (q j.castSucc)) (clamp u v (q j.succ)) = 0 :=
      Fin.sum_univ_zero _
    have e2 : ∑ j : Fin 0, toll a b (q j.castSucc) (q j.succ) = 0 := Fin.sum_univ_zero _
    rw [e]
    linarith
  | succ k ih =>
    intro q
    have h1 : toll a b (q 0) (clamp u v (q 0)) + ∑ j : Fin k,
        toll a b (clamp u v (q j.castSucc.castSucc)) (clamp u v (q j.castSucc.succ)) ≤
          ∑ j : Fin k, toll a b (q j.castSucc.castSucc) (q j.castSucc.succ) +
            toll a b (q (Fin.last k).castSucc) (clamp u v (q (Fin.last k).castSucc)) :=
      ih fun j ↦ q j.castSucc
    have h2 := toll_clamp_le ha hb huv (q (Fin.last k).castSucc) (q (Fin.last k).succ)
    have h3 : q (Fin.last (k + 1)) = q (Fin.last k).succ := rfl
    have e1 : ∑ j : Fin (k + 1), toll a b (clamp u v (q j.castSucc)) (clamp u v (q j.succ)) =
        ∑ j : Fin k, toll a b (clamp u v (q j.castSucc.castSucc)) (clamp u v (q j.castSucc.succ)) +
          toll a b (clamp u v (q (Fin.last k).castSucc)) (clamp u v (q (Fin.last k).succ)) :=
      Fin.sum_univ_castSucc _
    have e2 : ∑ j : Fin (k + 1), toll a b (q j.castSucc) (q j.succ) =
        ∑ j : Fin k, toll a b (q j.castSucc.castSucc) (q j.castSucc.succ) +
          toll a b (q (Fin.last k).castSucc) (q (Fin.last k).succ) := Fin.sum_univ_castSucc _
    rw [h3, e1, e2]
    linarith

/-! ### Ways may wait at silent places -/

/-- A way that waits at `u` or `v` instead of leaving the places between them is not dearer. -/
theorem wayPrice_clamp_le (ha : 0 ≤ a) (hb : 0 ≤ b) (huv : u ≤ v) {r r' : ℤ → Reading}
    (hr : ∀ i s t, rings (r (clamp u v i)) s t ≤ rings (r' i) s t) (y z : ℤ) (w : Way) :
    toll a b y (clamp u v y) +
        wayPrice a b r (clamp u v y) (clamp u v z) ⟨w.1, fun j ↦ clamp u v (w.2 j)⟩ ≤
      wayPrice a b r' y z w + toll a b z (clamp u v z) := by
  obtain ⟨k, q⟩ := w
  have h1 := toll_clamp_le ha hb huv y (q 0)
  have h2 := sum_clamp_le ha hb huv k q
  have h3 := toll_clamp_le ha hb huv (q (Fin.last k)) z
  have h4 : (∑ j : Fin (k + 1),
      (rings (r (clamp u v (q j))) (j / (k + 1)) ((j + 1) / (k + 1)) : ℝ)) ≤
        ∑ j : Fin (k + 1), (rings (r' (q j)) (j / (k + 1)) ((j + 1) / (k + 1)) : ℝ) :=
    Finset.sum_le_sum fun j _ ↦ Nat.cast_le.2 (hr _ _ _)
  have e1 := wayPrice_mk a b r (clamp u v y) (clamp u v z) k fun j ↦ clamp u v (q j)
  have e2 := wayPrice_mk a b r' y z k q
  have h5 : toll a b y (clamp u v y) +
      wayPrice a b r (clamp u v y) (clamp u v z) ⟨k, fun j ↦ clamp u v (q j)⟩ ≤
        wayPrice a b r' y z ⟨k, q⟩ + toll a b z (clamp u v z) := by
    rw [e1, e2]
    linarith
  exact h5

theorem unitCost_clamp_le (ha : 0 ≤ a) (hb : 0 ≤ b) (huv : u ≤ v) {B : Set ℤ} (hB : ∀ i, i ∈ B)
    {r r' : ℤ → Reading} (hr : ∀ i s t, rings (r (clamp u v i)) s t ≤ rings (r' i) s t)
    (y z : ℤ) :
    ENNReal.ofReal (toll a b y (clamp u v y)) +
        unitCost a b B r (clamp u v y) (clamp u v z) ≤
      unitCost a b B r' y z + ENNReal.ofReal (toll a b z (clamp u v z)) := by
  have h : ∀ w : {w : Way // ∀ j, w.2 j ∈ B},
      ENNReal.ofReal (toll a b y (clamp u v y)) + unitCost a b B r (clamp u v y) (clamp u v z) ≤
        ENNReal.ofReal (wayPrice a b r' y z w) +
          ENNReal.ofReal (toll a b z (clamp u v z)) := by
    intro w
    have h1 : unitCost a b B r (clamp u v y) (clamp u v z) ≤ ENNReal.ofReal
        (wayPrice a b r (clamp u v y) (clamp u v z) ⟨w.1.1, fun j ↦ clamp u v (w.1.2 j)⟩) :=
      iInf_le_of_le (⟨⟨w.1.1, fun j ↦ clamp u v (w.1.2 j)⟩, fun _ ↦ hB _⟩ :
        {w : Way // ∀ j, w.2 j ∈ B}) le_rfl
    refine (add_le_add le_rfl h1).trans ?_
    rw [← ENNReal.ofReal_add (toll_nonneg ha hb _ _)
      ((toll_nonneg ha hb _ _).trans (toll_le_wayPrice a b r _ _ _)),
      ← ENNReal.ofReal_add ((toll_nonneg ha hb _ _).trans (toll_le_wayPrice a b r' _ _ _))
        (toll_nonneg ha hb _ _)]
    exact ENNReal.ofReal_le_ofReal (wayPrice_clamp_le ha hb huv hr y z w.1)
  refine (le_iInf h).trans (le_of_eq ?_)
  unfold unitCost
  exact ENNReal.iInf_add.symm

theorem add_chain {c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℝ≥0∞} (h : c₁ + c₂ ≤ c₃ + c₄) (h' : c₄ + c₅ ≤ c₆ + c₇) :
    c₁ + (c₂ + c₅) ≤ c₃ + c₆ + c₇ :=
  calc c₁ + (c₂ + c₅) = c₁ + c₂ + c₅ := (add_assoc _ _ _).symm
    _ ≤ c₃ + c₄ + c₅ := add_le_add h le_rfl
    _ = c₃ + (c₄ + c₅) := add_assoc _ _ _
    _ ≤ c₃ + (c₆ + c₇) := add_le_add le_rfl h'
    _ = c₃ + c₆ + c₇ := (add_assoc _ _ _).symm

theorem cost_clamp_le (ha : 0 ≤ a) (hb : 0 ≤ b) (huv : u ≤ v) (m : ℕ) (y : ℤ) {n : ℕ}
    (hω : ∀ k < n, ∀ i s t, rings (ω (clamp u v i, m + k)) s t ≤ rings (ω' (i, m + k)) s t) :
    ∀ z, ENNReal.ofReal (toll a b y (clamp u v y)) +
        cost a b Set.univ ω m n (clamp u v y) (clamp u v z) ≤
      cost a b Set.univ ω' m n y z + ENNReal.ofReal (toll a b z (clamp u v z)) := by
  induction n with
  | zero =>
    intro z
    rw [cost_zero, cost_zero, ← ENNReal.ofReal_add (toll_nonneg ha hb _ _) (toll_nonneg ha hb _ _),
      ← ENNReal.ofReal_add (toll_nonneg ha hb _ _) (toll_nonneg ha hb _ _)]
    exact ENNReal.ofReal_le_ofReal (toll_clamp_le ha hb huv y z)
  | succ n ih =>
    intro z
    rw [cost_succ a b Set.univ ω', ENNReal.iInf_add]
    refine le_iInf fun q ↦ ?_
    have h1 : cost a b Set.univ ω m (n + 1) (clamp u v y) (clamp u v z) ≤
        cost a b Set.univ ω m n (clamp u v y) (clamp u v q) +
          unitCost a b {i | (i, m + n) ∈ (Set.univ : Set (ℤ × ℕ))} (fun i ↦ ω (i, m + n))
            (clamp u v q) (clamp u v z) := by
      rw [cost_succ]
      exact iInf_le_of_le (clamp u v q) le_rfl
    have h2 := ih (fun k hk ↦ hω k (Nat.lt_succ_of_lt hk)) q
    have h3 := unitCost_clamp_le ha hb huv
      (B := {i | (i, m + n) ∈ (Set.univ : Set (ℤ × ℕ))}) (fun _ ↦ Set.mem_univ _)
      (r := fun i ↦ ω (i, m + n)) (r' := fun i ↦ ω' (i, m + n)) (hω n (Nat.lt_succ_self n)) q z
    exact (add_le_add le_rfl h1).trans (add_chain h2 h3)

theorem price_clamp_le (ha : 0 ≤ a) (hb : 0 ≤ b) (huv : u ≤ v) {m n : ℕ}
    (hω : ∀ k < n, ∀ i s t, rings (ω (clamp u v i, m + k)) s t ≤ rings (ω' (i, m + k)) s t)
    (y : ℤ) {z : ℤ} (h : u ≤ z) (h' : z ≤ v) :
    toll a b y (clamp u v y) + price a b Set.univ ω m n (clamp u v y) z ≤
      price a b Set.univ ω' m n y z := by
  have hA : ∀ k, ∃ i, (i, k) ∈ (Set.univ : Set (ℤ × ℕ)) := fun _ ↦ ⟨0, Set.mem_univ _⟩
  have h1 := cost_clamp_le ha hb huv m y hω z
  rw [clamp_of_mem h h', toll_self, ENNReal.ofReal_zero, add_zero] at h1
  have h2 := ENNReal.toReal_mono (cost_ne_top hA ω' m n y z) h1
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (cost_ne_top hA ω m n _ z),
    ENNReal.toReal_ofReal (toll_nonneg ha hb _ _)] at h2
  exact h2

/-- If `u` and `v` are silent and nothing else changes between them, the hypothesis of the
statements above is true. -/
theorem rings_clamp_le (huv : u ≤ v) {n : ℕ} (hu : ∀ k < n, (ω (u, k)).1 = 0)
    (hv : ∀ k < n, (ω (v, k)).1 = 0)
    (h : ∀ k < n, ∀ i, u ≤ i → i ≤ v → ω (i, k) = ω' (i, k)) :
    ∀ k < n, ∀ i s t, rings (ω (clamp u v i, 0 + k)) s t ≤ rings (ω' (i, 0 + k)) s t := by
  intro k hk i s t
  rw [Nat.zero_add]
  have h0 : ∀ r : Reading, r.1 = 0 → rings r s t = 0 := fun r hr ↦ by
    have h1 : rings r s t ≤ r.1 := by exact_mod_cast rings_le r s t
    exact Nat.le_zero.1 (h1.trans hr.le)
  rcases lt_or_ge i u with h1 | h1
  · rw [clamp_of_lt h1 huv, h0 _ (hu k hk)]
    exact Nat.zero_le _
  · rcases lt_or_ge v i with h2 | h2
    · rw [clamp_of_gt h2 huv, h0 _ (hv k hk)]
      exact Nat.zero_le _
    · rw [clamp_of_mem h1 h2, h k hk i h1 h2]

/-! ### Least prices for a start -/

theorem admissible_le_toll (hg : Admissible K g) (y z : ℤ) :
    g z - p * (z : ℝ) ≤ g y - p * (y : ℝ) + toll (K - p) p y z := by
  rcases le_total y z with h | h
  · have h2 : K * (y : ℝ) - g y ≤ K * (z : ℝ) - g z := hg.room h
    have h3 : (K - p) * ((z : ℝ) - y) ≤ toll (K - p) p y z := le_max_left _ _
    linarith
  · have h2 : g z ≤ g y := hg.up h
    have h3 : p * ((y : ℝ) - z) ≤ toll (K - p) p y z := le_max_right _ _
    linarith

theorem term_clamp_le (hg : Admissible K g) (hp : 0 ≤ p) (hpK : p ≤ K) (hu : u ≤ x) (hv : x ≤ v)
    {n : ℕ}
    (hω : ∀ k < n, ∀ i s t, rings (ω (clamp u v i, 0 + k)) s t ≤ rings (ω' (i, 0 + k)) s t)
    (y : ℤ) :
    g (clamp u v y) + p * ((x : ℝ) - (clamp u v y : ℤ)) +
        price (K - p) p Set.univ ω 0 n (clamp u v y) x ≤
      g y + p * ((x : ℝ) - y) + price (K - p) p Set.univ ω' 0 n y x := by
  have h1 := price_clamp_le (sub_nonneg.2 hpK) hp (hu.trans hv) hω y hu hv
  have h2 := admissible_le_toll (p := p) hg y (clamp u v y)
  linarith

theorem heightAt_le_of_rings (hg : Admissible K g) (hp : 0 ≤ p) (hpK : p ≤ K) (hu : u ≤ x)
    (hv : x ≤ v) {n : ℕ}
    (hω : ∀ k < n, ∀ i s t,
      rings (ω (clamp u v i, 0 + k)) s t ≤ rings (ω' (i, 0 + k)) s t) :
    heightAt K p g ω n x ≤ heightAt K p g ω' n x :=
  le_ciInf fun y ↦ (heightAt_le hg hp hpK ω n x (clamp u v y)).trans
    (term_clamp_le hg hp hpK hu hv hω y)

/-- **Clocks beyond silent places don't matter.** -/
theorem heightAt_eq_of_silent (hg : Admissible K g) (hp : 0 ≤ p) (hpK : p ≤ K) (hu : u ≤ x)
    (hv : x ≤ v) {n : ℕ} (h1 : ∀ k < n, (ω (u, k)).1 = 0) (h2 : ∀ k < n, (ω (v, k)).1 = 0)
    (h : ∀ k < n, ∀ i, u ≤ i → i ≤ v → ω (i, k) = ω' (i, k)) :
    heightAt K p g ω n x = heightAt K p g ω' n x := by
  have huv := hu.trans hv
  refine le_antisymm (heightAt_le_of_rings hg hp hpK hu hv (rings_clamp_le huv h1 h2 h))
    (heightAt_le_of_rings hg hp hpK hu hv (rings_clamp_le huv (fun k hk ↦ ?_) (fun k hk ↦ ?_)
      fun k hk i hi hi' ↦ (h k hk i hi hi').symm))
  · rw [← h k hk u le_rfl huv]
    exact h1 k hk
  · rw [← h k hk v huv le_rfl]
    exact h2 k hk

/-- **The start beyond silent places doesn't matter.** -/
theorem heightAt_eq_of_start (hg : Admissible K g) (hg' : Admissible K g') (hp : 0 ≤ p)
    (hpK : p ≤ K) (hu : u ≤ x) (hv : x ≤ v) {n : ℕ} (h1 : ∀ k < n, (ω (u, k)).1 = 0)
    (h2 : ∀ k < n, (ω (v, k)).1 = 0) (h : ∀ i, u ≤ i → i ≤ v → g i = g' i) :
    heightAt K p g ω n x = heightAt K p g' ω n x := by
  have huv := hu.trans hv
  have hω := rings_clamp_le (ω' := ω) huv h1 h2 fun _ _ _ _ _ ↦ rfl
  have key : ∀ f f' : ℤ → ℝ, Admissible K f → Admissible K f' →
      (∀ i, u ≤ i → i ≤ v → f i = f' i) → heightAt K p f ω n x ≤ heightAt K p f' ω n x := by
    intro f f' hf hf' he
    refine le_ciInf fun y ↦ (heightAt_le hf hp hpK ω n x (clamp u v y)).trans ?_
    rw [he _ (le_clamp u v y) (clamp_le huv y)]
    exact term_clamp_le hf' hp hpK hu hv hω y
  exact le_antisymm (key g g' hg hg' h) (key g' g hg' hg fun i hi hi' ↦ (h i hi hi').symm)

/-! ### Heights in a box -/

/-- In a box the heights near it depend only on the start near it. -/
theorem run_congr_start (K : ℝ) {s : Finset ℤ} {S : Set ℤ}
    (hS : ∀ i ∈ s, i ∈ S ∧ i + 1 ∈ S ∧ i - 1 ∈ S) (l : List s) :
    ∀ g g' : ℤ → ℝ, (∀ z ∈ S, g z = g' z) →
      ∀ z ∈ S, (box K s).run g l z = (box K s).run g' l z := by
  induction l with
  | nil => exact fun g g' h z hz ↦ h z hz
  | cons i l ih =>
    intro g g' h
    refine ih (ringAt K i g) (ringAt K i g') fun z hz ↦ ?_
    obtain ⟨h1, h2, h3⟩ := hS i i.2
    rcases eq_or_ne z (i : ℤ) with hzi | hzi
    · rw [hzi, ringAt_same, ringAt_same]
      unfold raised
      rw [h _ h1, h _ h2, h _ h3]
    · rw [ringAt_of_ne K hzi, ringAt_of_ne K hzi]
      exact h z hz

theorem iInf_add_right {f : ℤ → ℝ} (hf : BddBelow (Set.range f)) (c : ℝ) :
    ⨅ y, (f y + c) = (⨅ y, f y) + c := by
  have hf' : BddBelow (Set.range fun y ↦ f y + c) := by
    obtain ⟨B, hB⟩ := hf
    refine ⟨B + c, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact add_le_add (hB ⟨y, rfl⟩) le_rfl
  refine le_antisymm (sub_le_iff_le_add.1 (le_ciInf fun y ↦ ?_))
    (le_ciInf fun y ↦ add_le_add (ciInf_le hf y) le_rfl)
  exact sub_le_iff_le_add.2 (ciInf_le hf' y)

/-- For prices that are not negative, `best` is an infimum of real numbers. -/
theorem best_eq {A : ℤ → ℝ} (hA0 : ∀ z, 0 ≤ A z) (a b : ℝ) (ω : Blocks) (n : ℕ) (x : ℤ) :
    best a b A ω n x = ⨅ y, (A y + price a b Set.univ ω 0 n y x) := by
  have h1 : ∀ y, cost a b Set.univ ω 0 n y x ≠ ∞ := fun y ↦
    cost_ne_top (fun _ ↦ ⟨0, Set.mem_univ _⟩) ω 0 n y x
  unfold best
  rw [ENNReal.toReal_iInf fun y ↦ ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, h1 y⟩]
  exact iInf_congr fun y ↦ (ENNReal.toReal_add ENNReal.ofReal_ne_top (h1 y)).trans
    (congrArg₂ (· + ·) (ENNReal.toReal_ofReal (hA0 y)) rfl)

/-- Fair prices stay fair if they are raised to a lower bound. -/
theorem fair_max {A : ℤ → ℝ} (hA : Fair a b A) (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ) :
    Fair a b fun z ↦ max (A z) c := by
  constructor
  · intro z
    have h1 : max (A z) c ≤ max (A (z - 1)) c + a :=
      max_le ((hA.right z).trans (add_le_add (le_max_left _ _) le_rfl))
        ((le_max_right _ _).trans (le_add_of_nonneg_right ha))
    exact h1
  · intro z
    have h1 : max (A z) c ≤ max (A (z + 1)) c + b :=
      max_le ((hA.left z).trans (add_le_add (le_max_left _ _) le_rfl))
        ((le_max_right _ _).trans (le_add_of_nonneg_right hb))
    exact h1

theorem fair_of_admissible (hg : Admissible K g) (p : ℝ) :
    Fair (K - p) p fun z ↦ g z - p * (z : ℝ) := by
  constructor
  · intro z
    have h1 : K * ((z - 1 : ℤ) : ℝ) - g (z - 1) ≤ K * (z : ℝ) - g z := hg.room (by omega)
    have h2 : g z - p * (z : ℝ) ≤ g (z - 1) - p * ((z - 1 : ℤ) : ℝ) + (K - p) := by
      rw [Int.cast_sub, Int.cast_one] at h1 ⊢
      linarith
    exact h2
  · intro z
    have h1 : g z ≤ g (z + 1) := hg.up (by omega)
    have h2 : g z - p * (z : ℝ) ≤ g (z + 1) - p * ((z + 1 : ℤ) : ℝ) + p := by
      rw [Int.cast_add, Int.cast_one]
      linarith
    exact h2

/-- **With the clocks of a box the least price has the law of the height in this box.** -/
theorem integral_heightAt_hush (hg : Admissible K g) (hp : 0 ≤ p) (hpK : p ≤ K) (m n : ℕ)
    (hx : -(m : ℤ) ≤ x) (hx' : x ≤ m) {G : ℝ → ℝ} (hGm : Measurable G) {C c : ℝ} (hc : 0 ≤ c)
    (hG : ∀ r, |G r| ≤ C * Real.exp (c * |r|)) :
    ∫ ω, G (heightAt K p g (hush (columns (wide m)) ω) n x) ∂blockLaw =
      (box K (wide m)).semi n (fun h ↦ G (h x)) g := by
  have ha : 0 ≤ K - p := sub_nonneg.2 hpK
  have hC := growth_nonneg hG
  -- the start is cut off far below, and raised so that it is not negative
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ z ∈ Finset.Icc (-(m : ℤ) - 1) (m + 1), |g z - p * (z : ℝ)| :=
    ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℤ → ℝ, A = fun z ↦ max (g z - p * (z : ℝ)) (-M) := ⟨_, rfl⟩
  have hAf : Fair (K - p) p A := by
    rw [hA]
    exact fair_max (fair_of_admissible hg p) ha hp (-M)
  have hA0 : ∀ z, 0 ≤ A z + M := fun z ↦ by
    have h1 : -M ≤ A z := by
      rw [hA]
      exact le_max_right _ _
    linarith
  obtain ⟨g', hg'⟩ : ∃ g' : ℤ → ℝ, g' = tilt p A := ⟨_, rfl⟩
  have hgA : Admissible K g' := by
    have h1 := admissible_tilt hAf
    rwa [sub_add_cancel, ← hg'] at h1
  have hsame : ∀ z, -(m : ℤ) - 1 ≤ z → z ≤ (m : ℤ) + 1 → g z = g' z := by
    intro z h1 h2
    have h3 : |g z - p * (z : ℝ)| ≤ M := by
      rw [hM]
      exact Finset.single_le_sum (f := fun y : ℤ ↦ |g y - p * (y : ℝ)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_Icc.2 ⟨h1, h2⟩)
    have h4 : A z = g z - p * (z : ℝ) := by
      rw [hA]
      exact max_eq_left (neg_le_of_abs_le h3)
    have h5 : g' z = A z + p * (z : ℝ) := by
      rw [hg']
      rfl
    rw [h5, h4, sub_add_cancel]
  -- the places next to the box are silent
  have hq : ∀ ω : Blocks, ∀ z : ℤ, z ∉ wide m → ∀ k < n,
      (hush (columns (wide m)) ω (z, k)).1 = 0 := by
    intro ω z hz k _
    have h1 : (z, k) ∉ columns (wide m) := hz
    exact congrArg Sigma.fst (hush_of_notMem h1 ω)
  have hu : -(m : ℤ) - 1 ∉ wide m := fun h ↦ by
    have h1 := mem_wide.1 h
    omega
  have hv : (m : ℤ) + 1 ∉ wide m := fun h ↦ by
    have h1 := mem_wide.1 h
    omega
  have e1 : ∀ ω : Blocks, heightAt K p g (hush (columns (wide m)) ω) n x =
      best (K - p) p (fun z ↦ A z + M) (hush (columns (wide m)) ω) n x + (p * (x : ℝ) - M) := by
    intro ω
    rw [heightAt_eq_of_start hg hgA hp hpK (by omega : -(m : ℤ) - 1 ≤ x)
      (by omega : x ≤ (m : ℤ) + 1) (hq ω _ hu) (hq ω _ hv) hsame, best_eq hA0, ← iInf_add_right]
    · refine iInf_congr fun y ↦ ?_
      have h5 : g' y = A y + p * (y : ℝ) := by
        rw [hg']
        rfl
      rw [h5]
      ring
    · refine ⟨0, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact add_nonneg (hA0 y) (price_nonneg _ _ _ _ _ _ _ _)
  -- the statement for prices that are not negative
  obtain ⟨d, hd⟩ : ∃ d, d = p * (x : ℝ) - M := ⟨_, rfl⟩
  have hG' : ∀ r, |G (r + d)| ≤ C * Real.exp (c * |d|) * Real.exp (c * |r|) := by
    intro r
    refine (hG _).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    have h1 := mul_le_mul_of_nonneg_left (abs_add_le r d) hc
    linarith
  have e2 := integral_best ha hp (hAf.add_const M) hA0 (wide m) n x
    (G := fun r ↦ G (r + d)) (hGm.comp (measurable_id.add_const d)) hc hG'
  rw [sub_add_cancel] at e2
  have e3 : tilt p (fun z ↦ A z + M) = fun z ↦ g' z + M := by
    funext z
    have h1 : A z + M + p * (z : ℝ) = A z + p * (z : ℝ) + M := by ring
    rw [hg']
    exact h1
  have e4 := semi_comm (R := box K (wide m)) (σ := fun h z ↦ h z + M)
    (fun i h ↦ ringAt_add_const K i h M) (n : ℝ) (fun h ↦ G (h x - p * (x : ℝ) + d)) g'
  have e5 : (fun h : ℤ → ℝ ↦ G (h x + M - p * (x : ℝ) + d)) = fun h ↦ G (h x) := by
    funext h
    have h1 : h x + M - p * (x : ℝ) + d = h x := by
      rw [hd]
      ring
    rw [h1]
  have e6 : (box K (wide m)).semi n (fun h ↦ G (h x)) g' =
      (box K (wide m)).semi n (fun h ↦ G (h x)) g := by
    unfold semi
    refine tsum_congr fun l ↦ ?_
    have h1 := run_congr_start K (s := wide m) (S := Set.Icc (-(m : ℤ) - 1) (m + 1))
      (fun i hi ↦ by
        have h2 := mem_wide.1 hi
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩) l g' g
      (fun z hz ↦ (hsame z hz.1 hz.2).symm) x ⟨by omega, by omega⟩
    exact congrArg (fun r ↦ (box K (wide m)).weight n l * G r) h1
  have e7 : ∫ ω, G (heightAt K p g (hush (columns (wide m)) ω) n x) ∂blockLaw =
      ∫ ω, G (best (K - p) p (fun z ↦ A z + M) (hush (columns (wide m)) ω) n x + d)
        ∂blockLaw := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    rw [hd]
    exact congrArg G (e1 ω)
  rw [e3] at e2
  have e8 : (box K (wide m)).semi n (fun h ↦ G (h x + M - p * (x : ℝ) + d)) g' =
      (box K (wide m)).semi n (fun h ↦ G (h x)) g' :=
    congrArg (fun f ↦ (box K (wide m)).semi n f g') e5
  exact e7.trans (e2.trans (e4.trans (e8.trans e6)))

/-! ### Silent places -/

theorem clock_silent_pos : 0 < clock {r : Reading | (r.1 : ℝ) = 0} := by
  obtain ⟨S, hS⟩ : ∃ S : Set Reading, S = {r : Reading | (r.1 : ℝ) = 0} := ⟨_, rfl⟩
  have hm : MeasurableSet S := by
    rw [hS]
    exact measurable_number (measurableSet_singleton 0)
  obtain ⟨ν, hν⟩ : ∃ ν : Measure ℝ, ν = volume.restrict (Set.Ioc (0 : ℝ) 1) := ⟨_, rfl⟩
  have hf : IsFiniteMeasure ν := by
    rw [hν]
    infer_instance
  have h1 : clock S = ∑' k, ringWeight ν k *
      ∫⁻ q : Fin k → ℝ, S.indicator 1 (⟨k, q⟩ : Reading) ∂Measure.pi fun _ ↦ ν := by
    have e : clock = poissonClock ν := (congrArg poissonClock hν).symm
    rw [e, ← lintegral_indicator_one hm]
    exact lintegral_poissonClock ν (S.indicator 1)
  have h2 : ∫⁻ q : Fin 0 → ℝ, S.indicator 1 (⟨0, q⟩ : Reading) ∂Measure.pi (fun _ ↦ ν) = 1 := by
    have h3 : ∀ q : Fin 0 → ℝ, S.indicator (1 : Reading → ℝ≥0∞) (⟨0, q⟩ : Reading) = 1 := by
      intro q
      refine Set.indicator_of_mem ?_ _
      rw [hS]
      exact Nat.cast_zero
    rw [lintegral_congr h3, lintegral_one, Measure.pi_univ]
    exact Fin.prod_univ_zero _
  have h4 : ringWeight ν 0 ≤ clock S := by
    have h6 := ENNReal.le_tsum (f := fun k ↦ ringWeight ν k *
      ∫⁻ q : Fin k → ℝ, S.indicator 1 (⟨k, q⟩ : Reading) ∂Measure.pi fun _ ↦ ν) 0
    have h7 : ringWeight ν 0 *
        ∫⁻ q : Fin 0 → ℝ, S.indicator 1 (⟨0, q⟩ : Reading) ∂Measure.pi (fun _ ↦ ν) =
          ringWeight ν 0 := by
      rw [h2, mul_one]
    rw [h1]
    exact h7.symm.trans_le h6
  have h5 : 0 < ringWeight ν 0 :=
    ENNReal.div_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' (ENNReal.natCast_ne_top _)
  rw [← hS]
  exact h5.trans_le h4

theorem measurable_heard (z : ℤ) (m n : ℕ) : Measurable fun ω : Blocks ↦ heard ω z m n := by
  unfold heard
  exact Finset.measurable_fun_sum _ fun k _ ↦ measurable_number_at (z, m + k)

theorem heard_eq_zero {z : ℤ} {m n : ℕ} :
    heard ω z m n = 0 ↔ ∀ k ∈ Finset.range n, ((ω (z, m + k)).1 : ℝ) = 0 :=
  Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- The probability that a place is silent for `n` units of time. -/
theorem blockLaw_silent (z : ℤ) (n : ℕ) :
    blockLaw ((fun ω ↦ heard ω z 0 n) ⁻¹' {0}) = clock {r : Reading | (r.1 : ℝ) = 0} ^ n := by
  have h1 : iIndepFun (fun (k : ℕ) (ω : Blocks) ↦ ((ω (z, 0 + k)).1 : ℝ)) blockLaw := by
    refine iIndepFun_of_disjoint (A := fun k ↦ {(z, 0 + k)}) (fun i j hij ↦ ?_)
      (fun k ↦ measurable_number_at (z, 0 + k)) fun k ω ω' h ↦ ?_
    · refine Set.disjoint_singleton.2 fun h ↦ hij ?_
      exact Nat.add_left_cancel (congrArg Prod.snd h)
    · exact congrArg (fun r : Reading ↦ (r.1 : ℝ)) (h (z, 0 + k) (Set.mem_singleton _))
  have h2 : blockLaw (⋂ k ∈ Finset.range n,
      (fun ω : Blocks ↦ ((ω (z, 0 + k)).1 : ℝ)) ⁻¹' {0}) =
        ∏ k ∈ Finset.range n, blockLaw ((fun ω : Blocks ↦ ((ω (z, 0 + k)).1 : ℝ)) ⁻¹' {0}) :=
    iIndepFun_iff_measure_inter_preimage_eq_mul.1 h1 (Finset.range n)
      (sets := fun _ ↦ {0}) fun _ _ ↦ measurableSet_singleton 0
  have h3 : (fun ω : Blocks ↦ heard ω z 0 n) ⁻¹' {0} =
      ⋂ k ∈ Finset.range n, (fun ω : Blocks ↦ ((ω (z, 0 + k)).1 : ℝ)) ⁻¹' {0} := by
    ext ω
    rw [Set.mem_iInter₂]
    exact heard_eq_zero
  have h4 : ∀ k ∈ Finset.range n, blockLaw ((fun ω : Blocks ↦ ((ω (z, 0 + k)).1 : ℝ)) ⁻¹' {0}) =
      clock {r : Reading | (r.1 : ℝ) = 0} := by
    intro k _
    have hm : MeasurableSet {r : Reading | (r.1 : ℝ) = 0} :=
      measurable_number (measurableSet_singleton 0)
    have h5 : clock {r : Reading | (r.1 : ℝ) = 0} =
        blockLaw ((fun ω : Blocks ↦ ω (z, 0 + k)) ⁻¹' {r : Reading | (r.1 : ℝ) = 0}) := by
      rw [← map_clock (z, 0 + k)]
      exact Measure.map_apply (measurable_pi_apply _) hm
    exact h5.symm
  rw [h3, h2, Finset.prod_congr rfl h4, Finset.prod_const, Finset.card_range]

/-- **Among infinitely many places there is a silent one,** with probability one. -/
theorem ae_exists_silent {σ : ℕ → ℤ} (hσ : Function.Injective σ) (n : ℕ) :
    ∀ᵐ ω ∂blockLaw, ∃ j, heard ω (σ j) 0 n = 0 := by
  have h1 : iIndepFun (fun (j : ℕ) (ω : Blocks) ↦ heard ω (σ j) 0 n) blockLaw := by
    refine iIndepFun_of_disjoint (A := fun j ↦ {e : ℤ × ℕ | e.1 = σ j}) (fun i j hij ↦ ?_)
      (fun j ↦ measurable_heard (σ j) 0 n) fun j ω ω' h ↦ ?_
    · refine Set.disjoint_left.2 fun e h2 h3 ↦ hij (hσ ?_)
      have h4 : e.1 = σ i := h2
      have h5 : e.1 = σ j := h3
      exact h4.symm.trans h5
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h2 : ω (σ j, 0 + k) = ω' (σ j, 0 + k) := h _ rfl
      rw [h2]
  obtain ⟨q, hq⟩ : ∃ q, q = clock {r : Reading | (r.1 : ℝ) = 0} ^ n := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    exact ENNReal.pow_pos clock_silent_pos n
  have h2 : ∀ j, blockLaw ((fun ω ↦ heard ω (σ j) 0 n) ⁻¹' {0}ᶜ) = 1 - q := by
    intro j
    rw [Set.preimage_compl, prob_compl_eq_one_sub
      (measurable_heard (σ j) 0 n (measurableSet_singleton 0)), blockLaw_silent, hq]
  have h3 : ∀ M : ℕ, blockLaw {ω | ¬ ∃ j, heard ω (σ j) 0 n = 0} ≤ (1 - q) ^ M := by
    intro M
    have h4 : blockLaw (⋂ j ∈ Finset.range M, (fun ω ↦ heard ω (σ j) 0 n) ⁻¹' {0}ᶜ) =
        ∏ j ∈ Finset.range M, blockLaw ((fun ω ↦ heard ω (σ j) 0 n) ⁻¹' {0}ᶜ) :=
      iIndepFun_iff_measure_inter_preimage_eq_mul.1 h1 (Finset.range M)
        (sets := fun _ ↦ {0}ᶜ) fun _ _ ↦ (measurableSet_singleton 0).compl
    rw [Finset.prod_congr rfl fun j _ ↦ h2 j, Finset.prod_const, Finset.card_range] at h4
    rw [← h4]
    refine measure_mono fun ω hω ↦ Set.mem_iInter₂.2 fun j _ h5 ↦ ?_
    have h6 : ¬ ∃ j, heard ω (σ j) 0 n = 0 := hω
    exact h6 ⟨j, h5⟩
  have h5 : (1 : ℝ≥0∞) - q < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hq0.ne'
  rw [ae_iff]
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h5) h3) bot_le

/-- With probability one the least price at `x` is the same with the clocks of any large box. -/
theorem ae_eventually_heightAt_hush (hg : Admissible K g) (hp : 0 ≤ p) (hpK : p ≤ K) (n : ℕ)
    (x : ℤ) : ∀ᵐ ω ∂blockLaw, ∀ᶠ m : ℕ in atTop,
      heightAt K p g (hush (columns (wide m)) ω) n x = heightAt K p g ω n x := by
  have h1 := ae_exists_silent (σ := fun j : ℕ ↦ x - j) (fun i j h ↦ by
    have h2 : x - (i : ℤ) = x - (j : ℤ) := h
    omega) n
  have h2 := ae_exists_silent (σ := fun j : ℕ ↦ x + j) (fun i j h ↦ by
    have h2 : x + (i : ℤ) = x + (j : ℤ) := h
    omega) n
  filter_upwards [h1, h2] with ω ⟨i, hi⟩ ⟨j, hj⟩
  have h3 : ∀ z : ℤ, heard ω z 0 n = 0 → ∀ k < n, (ω (z, k)).1 = 0 := by
    intro z hz k hk
    have h4 := heard_eq_zero.1 hz k (Finset.mem_range.2 hk)
    rw [Nat.zero_add] at h4
    exact Nat.cast_eq_zero.1 h4
  filter_upwards [eventually_ge_atTop (x.natAbs + i + j)] with m hm
  refine (heightAt_eq_of_silent hg hp hpK (by omega : x - (i : ℤ) ≤ x) (by omega : x ≤ x + (j : ℤ))
    (h3 _ hi) (h3 _ hj) fun k _ z hz hz' ↦ ?_).symm
  have h4 : (z, k) ∈ columns (wide m) := by
    have h5 : z ∈ wide m := mem_wide.2 ⟨by omega, by omega⟩
    exact h5
  exact (hush_of_mem h4 ω).symm

/-- **Heights are least prices.** -/
theorem heightsArePrices (hp : 0 ≤ p) (hpK : p ≤ K) : HeightsArePrices K p := by
  intro g hg n x G hG hGr
  obtain ⟨c, C, hC⟩ := hGr
  have hC0 : 0 ≤ C := growth_nonneg hC
  have hG' : ∀ r, |G r| ≤ C * Real.exp (|c| * |r|) := fun r ↦ (hC r).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg r))) hC0)
  have h1 : Tendsto (fun m : ℕ ↦ ∫ ω, G (heightAt K p g (hush (columns (wide m)) ω) n x) ∂blockLaw)
      atTop (𝓝 (∫ ω, G (heightAt K p g ω n x) ∂blockLaw)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ C * Real.exp (|c| * (|g x| + heard ω x 0 n))) (fun m ↦ ?_)
      ((integrable_exp_stay x 0 n (|g x|) (|c|)).const_mul C)
      (fun m ↦ ae_of_all _ fun ω ↦ ?_) ?_
    · have h2 : Measurable fun ω : Blocks ↦ G (heightAt K p g (hush (columns (wide m)) ω) n x) :=
        hG.measurable.comp ((measurable_heightAt K p g n x).comp (measurable_hush _))
      exact h2.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      refine (hG' _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0)
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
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
    · filter_upwards [ae_eventually_heightAt_hush hg hp hpK n x] with ω hω
      exact tendsto_const_nhds.congr' (hω.mono fun m hm ↦ congrArg G hm.symm)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop x.natAbs] with m hm
  exact integral_heightAt_hush hg hp hpK m n (by omega) (by omega) hG.measurable (abs_nonneg c) hG'

end KExclusionFlux.KExclusion.Price
