/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.TasepLPP
public import FiniteRangeExclusion.Bridge.Finite

/-!
# TASEP with the front particles removed

`cutRings N J` is TASEP on `N` particles in which the particles before `J` are ignored. Removing
them only speeds the others up, and for the event that several particles have passed given sites
the difference is at most the sum of the differences for one particle at a time.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteRangeExclusion.Growth
open scoped Nat

namespace FiniteRangeExclusion.Tasep

variable {N : ℕ}

/-- TASEP in which the particles before `J` neither move nor block. -/
noncomputable def cutRings (N J : ℕ) : Rings (Fin N → ℤ) (Fin N) where
  rate _ := 1
  move i x :=
    if J ≤ (i : ℕ) ∧ ∀ h : Fin N, (h : ℕ) + 1 = i → J ≤ (h : ℕ) → x i + 1 < x h then
      Function.update x i (x i + 1) else x

theorem cutRings_nonneg (N J : ℕ) : (cutRings N J).Nonneg := fun _ => zero_le_one

theorem strictAnti_update_iff {x : Fin N → ℤ} (hx : StrictAnti x) (i : Fin N) :
    StrictAnti (Function.update x i (x i + 1))
      ↔ ∀ h : Fin N, (h : ℕ) + 1 = i → x i + 1 < x h := by
  constructor
  · intro hu h hh
    have hlt : h < i := Fin.lt_def.2 (by omega)
    have := hu hlt
    rwa [Function.update_self, Function.update_of_ne hlt.ne] at this
  · intro hc a b hab
    have hab' : (a : ℕ) < b := hab
    by_cases ha : a = i
    · subst ha
      rw [Function.update_self, Function.update_of_ne hab.ne']
      have := hx hab
      omega
    rw [Function.update_of_ne ha]
    by_cases hb : b = i
    · subst hb
      rw [Function.update_self]
      have hi : (b : ℕ) - 1 < N := by omega
      have h1 := hc ⟨b - 1, hi⟩ (by simp only; omega)
      have h2 : x ⟨b - 1, hi⟩ ≤ x a := hx.antitone (Fin.le_def.2 (by simp only; omega))
      omega
    · rw [Function.update_of_ne hb]
      exact hx hab

theorem tasep_move_eq_cut {x : Fin N → ℤ} (hx : StrictAnti x) (i : Fin N) :
    (tasepRings N).move i x = (cutRings N 0).move i x := by
  have e : StrictAnti (Function.update x i (x i + 1))
      ↔ (0 ≤ (i : ℕ) ∧ ∀ h : Fin N, (h : ℕ) + 1 = i → 0 ≤ (h : ℕ) → x i + 1 < x h) := by
    rw [strictAnti_update_iff hx]
    simp only [zero_le, true_and, true_implies]
  simp only [tasepRings, cutRings]
  exact if_congr e rfl rfl

theorem tasep_run_eq_cut (l : List (Fin N)) :
    ∀ {x : Fin N → ℤ}, StrictAnti x → (tasepRings N).run x l = (cutRings N 0).run x l := by
  induction l with
  | nil => exact fun _ => rfl
  | cons i l ih =>
    intro x hx
    change (tasepRings N).run ((tasepRings N).move i x) l
      = (cutRings N 0).run ((cutRings N 0).move i x) l
    rw [← tasep_move_eq_cut hx]
    exact ih (tasep_move_strictAnti i hx)

theorem semi_tasep_eq_cut {x : Fin N → ℤ} (hx : StrictAnti x) (t : ℝ) (f : (Fin N → ℤ) → ℝ) :
    (tasepRings N).semi t f x = (cutRings N 0).semi t f x := by
  unfold Rings.semi
  refine tsum_congr fun l => ?_
  rw [tasep_run_eq_cut l hx]
  rfl

/-- The particles `J, …, J + M - 1`. -/
def window (J M : ℕ) (h : J + M ≤ N) (x : Fin N → ℤ) : Fin M → ℤ :=
  fun i => x ⟨i + J, by omega⟩

theorem strictAnti_window {J M : ℕ} (h : J + M ≤ N) {x : Fin N → ℤ} (hx : StrictAnti x) :
    StrictAnti (window J M h x) := fun a b hab =>
  hx (Fin.lt_def.2 (Nat.add_lt_add_right (Fin.lt_def.1 hab) J))

theorem gen_window {J M : ℕ} (h : J + M ≤ N) (g : (Fin M → ℤ) → ℝ) :
    (cutRings N J).gen (fun x => g (window J M h x))
      = fun x => (cutRings M 0).gen g (window J M h x) := by
  funext x
  set ι : Fin M → Fin N := fun i => ⟨i + J, by omega⟩ with hι
  have hιi : Function.Injective ι := by
    intro a c hac
    simp only [hι, Fin.mk.injEq] at hac
    exact Fin.ext (by omega)
  change ∑ i, (1 : ℝ) * (g (window J M h ((cutRings N J).move i x)) - g (window J M h x))
    = ∑ k, (1 : ℝ) * (g ((cutRings M 0).move k (window J M h x)) - g (window J M h x))
  symm
  refine Fintype.sum_of_injective ι hιi _ _ (fun i hi => ?_) (fun k => ?_)
  · have e : window J M h ((cutRings N J).move i x) = window J M h x := by
      simp only [cutRings]
      split_ifs with hc
      swap
      · rfl
      funext k
      unfold window
      refine Function.update_of_ne (fun e => hi ⟨k, ?_⟩) _ _
      exact e
    rw [e, sub_self, mul_zero]
  · have e : window J M h ((cutRings N J).move (ι k) x)
        = (cutRings M 0).move k (window J M h x) := by
      have hc : (J ≤ (ι k : ℕ) ∧ ∀ h' : Fin N, (h' : ℕ) + 1 = ι k → J ≤ (h' : ℕ) →
            x (ι k) + 1 < x h')
          ↔ (0 ≤ (k : ℕ) ∧ ∀ h' : Fin M, (h' : ℕ) + 1 = k → 0 ≤ (h' : ℕ) →
            window J M h x k + 1 < window J M h x h') := by
        have hk : (ι k : ℕ) = k + J := rfl
        constructor
        · rintro ⟨_, H⟩
          refine ⟨Nat.zero_le _, fun h' hh' _ => ?_⟩
          exact H (ι h') (show (h' : ℕ) + J + 1 = k + J by omega) (Nat.le_add_left J h')
        · rintro ⟨_, H⟩
          refine ⟨by omega, fun h' hh' hJ => ?_⟩
          have hlt : (h' : ℕ) - J < M := by omega
          have e1 : ι ⟨h' - J, hlt⟩ = h' := Fin.ext (show (h' : ℕ) - J + J = h' by omega)
          have := H ⟨h' - J, hlt⟩ (show (h' : ℕ) - J + 1 = k by omega) (Nat.zero_le _)
          change x (ι k) + 1 < x (ι ⟨h' - J, hlt⟩) at this
          rwa [e1] at this
      simp only [cutRings]
      by_cases hP : J ≤ (ι k : ℕ) ∧ ∀ h' : Fin N, (h' : ℕ) + 1 = ι k → J ≤ (h' : ℕ) →
          x (ι k) + 1 < x h'
      · rw [if_pos hP, if_pos (hc.1 hP)]
        funext k'
        unfold window
        change Function.update x (ι k) (x (ι k) + 1) (ι k')
          = Function.update (fun i => x (ι i)) k (x (ι k) + 1) k'
        by_cases hk : k' = k
        · subst hk
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun e => hk (hιi e)), Function.update_of_ne hk]
      · rw [if_neg hP, if_neg (fun a => hP (hc.2 a))]
    rw [e]

theorem gen_pow_window {J M : ℕ} (h : J + M ≤ N) (n : ℕ) :
    ∀ g : (Fin M → ℤ) → ℝ, ((cutRings N J).gen ^ n) (fun x => g (window J M h x))
      = fun x => ((cutRings M 0).gen ^ n) g (window J M h x) := by
  induction n with
  | zero => intro g; rfl
  | succ n ih =>
    intro g
    rw [pow_succ, pow_succ, Module.End.mul_apply, gen_window]
    exact ih _

/-- A function of the particles from `J` on evolves by the smaller system. -/
theorem semi_window {J M : ℕ} (h : J + M ≤ N) {g : (Fin M → ℤ) → ℝ} {C : ℝ}
    (hg : ∀ x, |g x| ≤ C) (t : ℝ) (x : Fin N → ℤ) :
    (cutRings N J).semi t (fun x => g (window J M h x)) x
      = (cutRings M 0).semi t g (window J M h x) := by
  have a := Bridge.hasSum_semi_gen (cutRings N J) (f := fun x => g (window J M h x))
    (fun x => hg _) t x
  simp only [gen_pow_window] at a
  exact a.unique (Bridge.hasSum_semi_gen (cutRings M 0) hg t _)

/-- Removing the front particles moves the others further. -/
theorem run_cut_le (J : ℕ) (l : List (Fin N)) :
    ∀ {x y : Fin N → ℤ}, (∀ j : Fin N, J ≤ (j : ℕ) → x j ≤ y j) →
      ∀ j : Fin N, J ≤ (j : ℕ) → (cutRings N 0).run x l j ≤ (cutRings N J).run y l j := by
  induction l with
  | nil => exact fun h => h
  | cons i l ih =>
    intro x y h
    refine ih (x := (cutRings N 0).move i x) (y := (cutRings N J).move i y) (fun j hj => ?_)
    have mono : ∀ j, y j ≤ (cutRings N J).move i y j := by
      intro j
      simp only [cutRings]
      split_ifs
      · rw [Function.update_apply]
        split_ifs with e
        · rw [e]; omega
        · exact le_rfl
      · exact le_rfl
    simp only [cutRings] at mono ⊢
    split_ifs with hx hy hy
    · rw [Function.update_apply, Function.update_apply]
      split_ifs with e
      · subst e; have := h j hj; omega
      · exact h j hj
    · rw [Function.update_apply]
      split_ifs with e
      swap
      · exact h j hj
      subst e
      rcases (h j hj).lt_or_eq with hlt | heq
      · omega
      refine absurd ⟨hj, fun p hp hJp => ?_⟩ hy
      have h1 := hx.2 p hp (Nat.zero_le _)
      have h2 := h p hJp
      omega
    · refine (h j hj).trans ?_
      have := mono j
      rwa [if_pos hy] at this
    · exact h j hj

variable {k : ℕ}

/-- The indicator that the particles `m p` have reached the sites `c p`. -/
noncomputable def passed (m : Fin k → Fin N) (c : Fin k → ℤ) (x : Fin N → ℤ) : ℝ :=
  if ∀ p, c p ≤ x (m p) then 1 else 0

theorem abs_passed_le (m : Fin k → Fin N) (c : Fin k → ℤ) (x : Fin N → ℤ) :
    |passed m c x| ≤ 1 := by
  unfold passed
  split_ifs <;> norm_num

/-- **Removing the front**: the probability goes up, by at most the sum of the changes for the
single particles. -/
theorem semi_cut_bounds {J : ℕ} (m : Fin k → Fin N) (c : Fin k → ℤ)
    (hm : ∀ p, J ≤ (m p : ℕ)) {t : ℝ} (ht : 0 ≤ t) (y : Fin N → ℤ) :
    (cutRings N 0).semi t (passed m c) y ≤ (cutRings N J).semi t (passed m c) y ∧
      (cutRings N J).semi t (passed m c) y ≤ (cutRings N 0).semi t (passed m c) y
        + ∑ p, ((cutRings N J).semi t (passed (fun _ : Fin 1 => m p) fun _ => c p) y
          - (cutRings N 0).semi t (passed (fun _ : Fin 1 => m p) fun _ => c p) y) := by
  have hs : ∀ (J' : ℕ) (k' : ℕ) (m' : Fin k' → Fin N) (c' : Fin k' → ℤ),
      HasSum (fun l => (cutRings N 0).weight t l * passed m' c' ((cutRings N J').run y l))
        ((cutRings N J').semi t (passed m' c') y) := by
    intro J' k' m' c'
    have tame : (cutRings N J').Tame (passed m' c') :=
      Rings.tame_of_bounded (abs_passed_le m' c')
    exact (tame.summable t y).hasSum
  have hw : ∀ l, 0 ≤ (cutRings N 0).weight t l := fun l =>
    Rings.weight_nonneg (cutRings_nonneg N 0) ht l
  have le := fun l => run_cut_le J l (x := y) (y := y) (fun _ _ => le_rfl)
  have mono : ∀ (k' : ℕ) (m' : Fin k' → Fin N) (c' : Fin k' → ℤ), (∀ p, J ≤ (m' p : ℕ)) →
      ∀ l, passed m' c' ((cutRings N 0).run y l) ≤ passed m' c' ((cutRings N J).run y l) := by
    intro k' m' c' hm' l
    unfold passed
    split_ifs with a b
    · exact le_rfl
    · exact absurd (fun p => (a p).trans (le l _ (hm' p))) b
    · exact zero_le_one
    · exact le_rfl
  refine ⟨hasSum_le (fun l => mul_le_mul_of_nonneg_left (mono _ m c hm l) (hw l))
    (hs 0 k m c) (hs J k m c), ?_⟩
  refine hasSum_le (fun l => ?_) (hs J k m c) ((hs 0 k m c).add (hasSum_sum (s := univ)
    fun p _ => (hs J 1 (fun _ => m p) fun _ => c p).sub (hs 0 1 (fun _ => m p) fun _ => c p)))
  rw [← sum_congr rfl fun p _ => mul_sub _ _ _, ← mul_sum, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hw l)
  set u := (cutRings N 0).run y l with hu
  set v := (cutRings N J).run y l with hv
  have nn : ∀ p, 0 ≤ passed (fun _ : Fin 1 => m p) (fun _ => c p) v
      - passed (fun _ : Fin 1 => m p) (fun _ => c p) u := fun p =>
    sub_nonneg.2 (mono 1 _ _ (fun _ => hm p) l)
  by_cases h1 : ∀ p, c p ≤ v (m p)
  swap
  · have e : passed m c v = 0 := if_neg h1
    rw [e]
    refine add_nonneg ?_ (sum_nonneg fun p _ => nn p)
    unfold passed
    split_ifs <;> norm_num
  have e : passed m c v = 1 := if_pos h1
  by_cases h0 : ∀ p, c p ≤ u (m p)
  · have e0 : passed m c u = 1 := if_pos h0
    rw [e, e0]
    exact le_add_of_nonneg_right (sum_nonneg fun p _ => nn p)
  have e0 : passed m c u = 0 := if_neg h0
  rw [e, e0, zero_add]
  obtain ⟨p, hp⟩ := not_forall.1 h0
  refine le_trans (le_of_eq ?_) (single_le_sum (fun p _ => nn p) (mem_univ p))
  have a : passed (fun _ : Fin 1 => m p) (fun _ => c p) v = 1 := if_pos fun _ => h1 p
  have b : passed (fun _ : Fin 1 => m p) (fun _ => c p) u = 0 := if_neg fun f => hp (f 0)
  rw [a, b, sub_zero]

end FiniteRangeExclusion.Tasep
