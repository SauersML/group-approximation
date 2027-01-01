/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Rings.Moves
public import FiniteRangeExclusion.Growth.Sign.Classes
public import Mathlib.Logic.Equiv.Fintype

/-!
# Windows of a front as classes in a lattice

* The fronts form a distributive lattice under the minimum and the maximum site by site.
* `windowClasses m x`: two fronts are in the same class if they agree outside the window
  `{x + 1, ..., x + m}`.  The classes are finite and closed under minimum and maximum.
* `windowMean_eq_avg`: drawing the window anew with a uniform permutation of its steps gives the
  uniform mean over the class.
* `windowForm_eq`: the form of the window moves is the sum of the covariances in the classes.
  So it is not negative on increasing functions (`windowForm_nonneg`), by the inequality of Fortuin,
  Kasteleyn and Ginibre, and it is symmetric (`windowForm_comm`).
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Nat
open FiniteRangeExclusion.Growth.Front

namespace FiniteRangeExclusion.Growth.Sign

namespace Front

/-! ### The lattice of fronts -/

/-- The maximum of two fronts, site by site. -/
def upper (h g : Front) : Front :=
  ⟨fun x ↦ max (h x) (g x), by
    have h0 := Int.even_iff.1 h.2.1
    have g0 := Int.even_iff.1 g.2.1
    refine ⟨Int.even_iff.2 ?_, fun x ↦ ?_⟩
    · dsimp only
      omega
    · have h1 := h.step x
      have g1 := g.step x
      have h2 := h.two_dvd_sub x
      have g2 := g.two_dvd_sub x
      dsimp only
      omega⟩

/-- The minimum of two fronts, site by site. -/
def lower (h g : Front) : Front :=
  ⟨fun x ↦ min (h x) (g x), by
    have h0 := Int.even_iff.1 h.2.1
    have g0 := Int.even_iff.1 g.2.1
    refine ⟨Int.even_iff.2 ?_, fun x ↦ ?_⟩
    · dsimp only
      omega
    · have h1 := h.step x
      have g1 := g.step x
      have h2 := h.two_dvd_sub x
      have g2 := g.two_dvd_sub x
      dsimp only
      omega⟩

theorem upper_apply (h g : Front) (x : ℤ) : upper h g x = max (h x) (g x) :=
  rfl

theorem lower_apply (h g : Front) (x : ℤ) : lower h g x = min (h x) (g x) :=
  rfl

theorem upper_lower_le (h g k : Front) :
    lower (upper h g) (upper h k) ≤ upper h (lower g k) := by
  refine le_iff.2 fun z ↦ ?_
  rw [lower_apply, upper_apply, upper_apply, upper_apply, lower_apply]
  omega

/-- The order is the one of the fronts, site by site; there is no second one. -/
noncomputable instance : DistribLattice Front where
  __ := (inferInstance : PartialOrder Front)
  sup := upper
  inf := lower
  le_sup_left h g := le_iff.2 fun z ↦ le_max_left (h z) (g z)
  le_sup_right h g := le_iff.2 fun z ↦ le_max_right (h z) (g z)
  sup_le _ _ _ h1 h2 := le_iff.2 fun z ↦ max_le (le_iff.1 h1 z) (le_iff.1 h2 z)
  inf_le_left h g := le_iff.2 fun z ↦ min_le_left (h z) (g z)
  inf_le_right h g := le_iff.2 fun z ↦ min_le_right (h z) (g z)
  le_inf _ _ _ h1 h2 := le_iff.2 fun z ↦ le_min (le_iff.1 h1 z) (le_iff.1 h2 z)
  le_sup_inf := upper_lower_le

theorem sup_apply (h g : Front) (x : ℤ) : (h ⊔ g) x = max (h x) (g x) :=
  rfl

theorem inf_apply (h g : Front) (x : ℤ) : (h ⊓ g) x = min (h x) (g x) :=
  rfl

/-! ### The fronts that agree with a given one outside a window -/

/-- Some permutation puts the places with the property `P` first. -/
theorem exists_perm (n b : ℕ) (P : ℕ → Prop) [DecidablePred P] (hb : #{i ∈ range n | P i} = b) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, ((σ i : Fin n) : ℕ) < b ↔ P (i : ℕ) := by
  have hbn : b ≤ n := by
    rw [← hb]
    exact (card_filter_le _ _).trans (card_range n).le
  have h1 : Fintype.card {i : Fin n // P (i : ℕ)} = b := by
    rw [Fintype.card_subtype, ← hb, card_filter, card_filter]
    exact (sum_range fun i : ℕ ↦ if P i then 1 else 0).symm
  have h2 : Fintype.card {i : Fin n // (i : ℕ) < b} = b := by
    have h3 : {i ∈ range n | i < b} = range b := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    have h4 : ∑ i : Fin n, (if (i : ℕ) < b then 1 else 0) =
        ∑ i ∈ range n, if i < b then 1 else 0 :=
      (sum_range fun i : ℕ ↦ if i < b then 1 else 0).symm
    rw [Fintype.card_subtype, card_filter, h4, ← card_filter, h3, card_range]
  let e : {i : Fin n // P (i : ℕ)} ≃ {i : Fin n // (i : ℕ) < b} :=
    Fintype.equivOfCardEq (h1.trans h2.symm)
  refine ⟨e.extendSubtype, fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ e.extendSubtype_mem i hi⟩⟩
  by_contra h5
  exact e.extendSubtype_not_mem i h5 hi

/-- Every front that agrees with `h` outside the window comes from `h` by drawing the window anew. -/
theorem exists_redraw {m : ℕ} {x : ℤ} {h g : Front}
    (hg : ∀ z, ¬ (x < z ∧ z ≤ x + m) → g z = h z) :
    ∃ σ : Equiv.Perm (Fin (m + 1)), h.redraw x σ = g := by
  have hx : g x = h x := hg x (by omega)
  have hb : g.ups m x = h.ups m x := by
    have e1 := eq_add_sum g x (m + 1)
    have e2 := eq_add_sum h x (m + 1)
    have e3 := hg (x + ((m + 1 : ℕ) : ℤ)) (by omega)
    rw [sum_step] at e1 e2
    omega
  obtain ⟨σ, hσ⟩ := exists_perm (m + 1) (h.ups m x)
    (fun i : ℕ ↦ g (x + (i : ℕ) + 1) = g (x + (i : ℕ)) + 1) hb
  refine ⟨σ, ext_iff'.2 fun z ↦ ?_⟩
  by_cases hz : x < z ∧ z ≤ x + m
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, z = x + r := ⟨(z - x).toNat, by omega⟩
    have hr : r ≤ m + 1 := by omega
    rw [redraw_apply, redrawn_inside x σ h hr, eq_add_sum g x r, hx]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    have h1 := mem_range.1 hi
    have hi' : i < m + 1 := by omega
    have h2 : Fin.ofNat (m + 1) i = (⟨i, hi'⟩ : Fin (m + 1)) := Fin.ext (Nat.mod_eq_of_lt hi')
    have h3 : ((σ ⟨i, hi'⟩ : Fin (m + 1)) : ℕ) < h.ups m x ↔
        g (x + (i : ℕ) + 1) = g (x + (i : ℕ)) + 1 := hσ ⟨i, hi'⟩
    have h4 := g.step (x + (i : ℕ))
    rw [newStep, h2]
    by_cases h5 : g (x + (i : ℕ) + 1) = g (x + (i : ℕ)) + 1
    · rw [if_pos (h3.2 h5)]
      omega
    · rw [if_neg fun h6 ↦ h5 (h3.1 h6)]
      omega
  · rw [redraw_outside x σ h hz, hg z hz]

/-- Two permutations give the same front if they send the same places below the number of steps up. -/
theorem redraw_eq_iff {m : ℕ} (x : ℤ) (h : Front) (σ ρ : Equiv.Perm (Fin (m + 1))) :
    h.redraw x σ = h.redraw x ρ ↔ ∀ i : Fin (m + 1),
      (((σ i : Fin (m + 1)) : ℕ) < h.ups m x ↔ ((ρ i : Fin (m + 1)) : ℕ) < h.ups m x) := by
  constructor
  · intro e i
    have hi : (i : ℕ) + 1 ≤ m + 1 := i.isLt
    have hi' : (i : ℕ) ≤ m + 1 := by omega
    have h1 := ext_iff'.1 e (x + (((i : ℕ) + 1 : ℕ) : ℤ))
    have h2 := ext_iff'.1 e (x + ((i : ℕ) : ℤ))
    rw [redraw_apply, redraw_apply, redrawn_inside x σ h hi, redrawn_inside x ρ h hi,
      sum_range_succ, sum_range_succ] at h1
    rw [redraw_apply, redraw_apply, redrawn_inside x σ h hi', redrawn_inside x ρ h hi'] at h2
    have h3 : newStep σ (h.ups m x) i = newStep ρ (h.ups m x) i := by linarith
    have h4 : Fin.ofNat (m + 1) (i : ℕ) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [newStep, newStep, h4] at h3
    by_cases h5 : ((σ i : Fin (m + 1)) : ℕ) < h.ups m x
    · by_cases h6 : ((ρ i : Fin (m + 1)) : ℕ) < h.ups m x
      · exact iff_of_true h5 h6
      · rw [if_pos h5, if_neg h6] at h3
        exact absurd h3 (by norm_num)
    · by_cases h6 : ((ρ i : Fin (m + 1)) : ℕ) < h.ups m x
      · rw [if_neg h5, if_pos h6] at h3
        exact absurd h3 (by norm_num)
      · exact iff_of_false h5 h6
  · intro e
    refine ext_iff'.2 fun z ↦ ?_
    by_cases hz : x < z ∧ z ≤ x + m
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, z = x + r := ⟨(z - x).toNat, by omega⟩
      have hr : r ≤ m + 1 := by omega
      rw [redraw_apply, redraw_apply, redrawn_inside x σ h hr, redrawn_inside x ρ h hr]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      rw [newStep, newStep]
      exact if_congr (e _) rfl rfl
    · rw [redraw_outside x σ h hz, redraw_outside x ρ h hz]

open Classical in
/-- All fronts that agree with `h` outside the window `{x + 1, ..., x + m}`. -/
noncomputable def windowClass (m : ℕ) (x : ℤ) (h : Front) : Finset Front :=
  univ.image fun σ : Equiv.Perm (Fin (m + 1)) ↦ h.redraw x σ

theorem mem_windowClass {m : ℕ} {x : ℤ} {h g : Front} :
    g ∈ windowClass m x h ↔ ∀ z, ¬ (x < z ∧ z ≤ x + m) → g z = h z := by
  classical
  unfold windowClass
  rw [mem_image]
  constructor
  · rintro ⟨σ, -, rfl⟩ z hz
    exact redraw_outside x σ h hz
  · intro hg
    obtain ⟨σ, hσ⟩ := exists_redraw hg
    exact ⟨σ, mem_univ σ, hσ⟩

/-- The classes of the fronts that agree outside the window. -/
noncomputable def windowClasses (m : ℕ) (x : ℤ) : Sign.Classes Front where
  cls := windowClass m x
  self_mem _ := mem_windowClass.2 fun _ _ ↦ rfl
  eq_of_mem h g hg := by
    have h1 := mem_windowClass.1 hg
    ext k
    rw [mem_windowClass, mem_windowClass]
    exact ⟨fun h2 z hz ↦ (h2 z hz).trans (h1 z hz), fun h2 z hz ↦ (h2 z hz).trans (h1 z hz).symm⟩
  inf_mem h u v hu hv := mem_windowClass.2 fun z hz ↦ by
    rw [inf_apply, mem_windowClass.1 hu z hz, mem_windowClass.1 hv z hz, min_self]
  sup_mem h u v hu hv := mem_windowClass.2 fun z hz ↦ by
    rw [sup_apply, mem_windowClass.1 hu z hz, mem_windowClass.1 hv z hz, max_self]

open Classical in
/-- Every front of the class comes from the same number of permutations. -/
theorem card_fiber {m : ℕ} (x : ℤ) (h : Front) (ρ : Equiv.Perm (Fin (m + 1))) :
    #{σ : Equiv.Perm (Fin (m + 1)) | h.redraw x σ = h.redraw x ρ} =
      #{σ : Equiv.Perm (Fin (m + 1)) |
        h.redraw x σ = h.redraw x (1 : Equiv.Perm (Fin (m + 1)))} := by
  refine (card_equiv (Equiv.mulRight ρ) fun π ↦ ?_).symm
  rw [mem_filter, mem_filter, redraw_eq_iff, redraw_eq_iff]
  refine and_congr (iff_of_true (mem_univ _) (mem_univ _)) ⟨fun e i ↦ e (ρ i), fun e i ↦ ?_⟩
  have h1 : ((π (ρ (ρ.symm i)) : Fin (m + 1)) : ℕ) < h.ups m x ↔
      ((ρ (ρ.symm i) : Fin (m + 1)) : ℕ) < h.ups m x := e (ρ.symm i)
  rw [Equiv.apply_symm_apply] at h1
  exact h1

/-- **Drawing the window anew gives the uniform mean over the class.** -/
theorem windowMean_eq_avg (m : ℕ) (x : ℤ) (F : Front → ℝ) (h : Front) :
    windowMean m x F h = (windowClasses m x).avg F h := by
  classical
  have h1 : ∀ F : Front → ℝ, ∑ σ : Equiv.Perm (Fin (m + 1)), F (h.redraw x σ) =
      (#{σ : Equiv.Perm (Fin (m + 1)) |
        h.redraw x σ = h.redraw x (1 : Equiv.Perm (Fin (m + 1)))} : ℝ) *
        ∑ g ∈ windowClass m x h, F g := by
    intro F
    rw [sum_comp F fun σ : Equiv.Perm (Fin (m + 1)) ↦ h.redraw x σ, mul_sum]
    refine sum_congr rfl fun g hg ↦ ?_
    obtain ⟨ρ, -, rfl⟩ := mem_image.1 hg
    rw [nsmul_eq_mul]
    exact congrArg (fun n : ℕ ↦ (n : ℝ) * F (h.redraw x ρ)) (card_fiber x h ρ)
  have h2 : (((m + 1)! : ℕ) : ℝ) =
      (#{σ : Equiv.Perm (Fin (m + 1)) |
        h.redraw x σ = h.redraw x (1 : Equiv.Perm (Fin (m + 1)))} : ℝ) *
        ((windowClass m x h).card : ℝ) := by
    have h3 := h1 fun _ ↦ 1
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, card_univ,
      Fintype.card_perm, Fintype.card_fin] at h3
    exact h3
  have hc : (#{σ : Equiv.Perm (Fin (m + 1)) |
      h.redraw x σ = h.redraw x (1 : Equiv.Perm (Fin (m + 1)))} : ℝ) ≠ 0 := by
    refine Nat.cast_ne_zero.2 (card_pos.2 ⟨1, ?_⟩).ne'
    exact mem_filter.2 ⟨mem_univ _, rfl⟩
  have h4 : windowMean m x F h =
      (∑ σ : Equiv.Perm (Fin (m + 1)), F (h.redraw x σ)) / (((m + 1)! : ℕ) : ℝ) := rfl
  have h5 : (windowClasses m x).avg F h =
      (∑ g ∈ windowClass m x h, F g) / ((windowClass m x h).card : ℝ) := rfl
  rw [h4, h5, h1 F, h2]
  exact mul_div_mul_left _ _ hc

end Front

/-! ### The weights of the box -/

/-- The weight depends on the front outside the open box only. -/
theorem boxWeight_congr {N : ℕ} (a b : ℝ) {g h : Front}
    (hgh : ∀ z : ℤ, z ≤ -N ∨ (N : ℤ) ≤ z → g z = h z) : boxWeight N a b g = boxWeight N a b h := by
  have e : Tidy N g ↔ Tidy N h := by
    refine forall_congr' fun x ↦ forall_congr' fun hx ↦ ?_
    rw [hgh x (by omega), hgh (x + 1) (by omega)]
  unfold boxWeight
  rw [hgh N (Or.inr le_rfl), hgh (-N) (Or.inl le_rfl)]
  by_cases h1 : Tidy N h
  · rw [if_pos h1, if_pos (e.2 h1)]
  · rw [if_neg h1, if_neg fun h2 ↦ h1 (e.1 h2)]

theorem fits_windowClasses {N m : ℕ} (a b : ℝ) (x : Place N m) :
    (Front.windowClasses m x).Fits (boxWeight N a b) := by
  intro h g hg
  have hx := mem_Icc.1 x.2
  have h1 := Front.mem_windowClass.1 hg
  exact boxWeight_congr a b fun z hz ↦ h1 z (by omega)

theorem boxWeight_nonneg (N : ℕ) (a b : ℝ) (h : Front) : 0 ≤ boxWeight N a b h := by
  unfold boxWeight
  by_cases h1 : Tidy N h
  · rw [if_pos h1]
    exact div_nonneg (Real.exp_pos _).le (mul_nonneg
      (pow_nonneg (mul_nonneg zero_le_two (Real.cosh_pos a).le) N)
      (pow_nonneg (mul_nonneg zero_le_two (Real.cosh_pos b).le) N))
  · rw [if_neg h1]

/-! ### The form of the windows -/

/-- **The form of the windows is a sum of covariances.** -/
theorem windowForm_eq {N m : ℕ} {a b : ℝ} {F G : Front → ℝ} (hF : Sign.Bdd F)
    (hG : ∀ x : Place N m, Summable fun h ↦
      boxWeight N a b h * (Front.windowClasses m x).move G h) :
    windowForm N m a b F G =
      ∑ x : Place N m, ∑' h, boxWeight N a b h * (Front.windowClasses m x).cov F G h := by
  refine sum_congr rfl fun x _ ↦ ?_
  rw [((Front.windowClasses m x).hasSum_mul_move (fits_windowClasses a b x) hF (hG x)).tsum_eq,
    ← tsum_neg]
  refine tsum_congr fun h ↦ ?_
  rw [Front.windowMean_eq_avg, Sign.Classes.move_apply]
  ring

/-- The form of the windows is not negative on increasing functions. -/
theorem windowForm_nonneg {N m : ℕ} {a b : ℝ} {F G : Front → ℝ} (hF : Sign.Bdd F)
    (hG : ∀ x : Place N m, Summable fun h ↦
      boxWeight N a b h * (Front.windowClasses m x).move G h) (mF : Monotone F) (mG : Monotone G) :
    0 ≤ windowForm N m a b F G := by
  rw [windowForm_eq hF hG]
  exact sum_nonneg fun x _ ↦ tsum_nonneg fun h ↦ mul_nonneg (boxWeight_nonneg N a b h)
    ((Front.windowClasses m x).cov_nonneg mF mG h)

/-- The form of the windows is symmetric. -/
theorem windowForm_comm {N m : ℕ} {a b : ℝ} {F G : Front → ℝ} (hF : Sign.Bdd F) (hG : Sign.Bdd G)
    (hF' : ∀ x : Place N m, Summable fun h ↦
      boxWeight N a b h * (Front.windowClasses m x).move F h)
    (hG' : ∀ x : Place N m, Summable fun h ↦
      boxWeight N a b h * (Front.windowClasses m x).move G h) :
    windowForm N m a b F G = windowForm N m a b G F := by
  rw [windowForm_eq hF hG', windowForm_eq hG hF']
  refine sum_congr rfl fun x _ ↦ tsum_congr fun h ↦ ?_
  have e : (fun g ↦ F g * G g) = fun g ↦ G g * F g := funext fun g ↦ mul_comm (F g) (G g)
  unfold Sign.Classes.cov
  rw [e, mul_comm ((Front.windowClasses m x).avg F h)]

end FiniteRangeExclusion.Growth.Sign
