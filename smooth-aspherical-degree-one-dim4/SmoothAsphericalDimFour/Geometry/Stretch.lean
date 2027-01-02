/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Domain

/-!
# The smooth neighbourhood retracts onto the complex

Stretching every coordinate away from the middle of its unit interval, until a neighbourhood of each
integer is sent to that integer, moves the neighbourhood `N = {F >= 1/2}` inside itself and into `|K|`,
and keeps `|K|` inside itself.  So the inclusion `|K| -> N` is a homotopy equivalence
(`homotopyEquiv_domain`).
-/

@[expose] public section

open Set Topology Real
open scoped ContinuousMap unitInterval BigOperators

noncomputable section

namespace SmoothAsphericalDimFour.Thicken

variable {d : ℕ} {ε : ℝ} {K : Finset (Cell d)}

/-! ## Moving one coordinate towards the nearest integer -/

/-- The part of `F` with the coordinate `i` replaced by the choice `c`. -/
def part (ε : ℝ) (K : Finset (Cell d)) (a : Fin d → ℝ) (i : Fin d) (c : ℤ × Bool) : ℝ :=
  ∑ S ∈ (Finset.univ.erase i).powerset,
    ((∏ j ∈ S, prob ε (a j)) * ∏ j ∈ Sᶜ.erase i, (1 - prob ε (a j))) *
      chi K (Function.update (cellAt a S) i c)

theorem F_update (h0 : 0 < ε) (h1 : ε < 1 / 8) (a : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    F ε K (Function.update a i s) =
      (1 - prob ε s) * part ε K a i (round s, false) + prob ε s * part ε K a i (⌊s⌋, true) := by
  classical
  rw [F_eq h0 h1]
  have split : (Finset.univ : Finset (Finset (Fin d)))
      = (Finset.univ.erase i).powerset ∪ (Finset.univ.erase i).powerset.image (insert i) := by
    rw [← Finset.powerset_insert, Finset.insert_erase (Finset.mem_univ i), Finset.powerset_univ]
  have notMem : ∀ S ∈ (Finset.univ.erase i).powerset, i ∉ S := fun S hS h =>
    Finset.notMem_erase i _ (Finset.mem_powerset.1 hS h)
  have disj : Disjoint (Finset.univ.erase i).powerset
      ((Finset.univ.erase i).powerset.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro S hS hS'
    obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hS'
    exact notMem _ hS (Finset.mem_insert_self _ _)
  have inj : Set.InjOn (insert i) ((Finset.univ.erase i).powerset : Set (Finset (Fin d))) := by
    intro S hS T hT h
    have := congrArg (fun U => Finset.erase U i) h
    simpa only [Finset.erase_insert (notMem S hS), Finset.erase_insert (notMem T hT)] using this
  have prodU : ∀ (T : Finset (Fin d)) (g : ℝ → ℝ), i ∉ T →
      ∏ j ∈ T, g (Function.update a i s j) = ∏ j ∈ T, g (a j) := fun T g hT =>
    Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (fun h : j = i => hT (by rw [← h]; exact hj))]
  have c0 : ∀ S ∈ (Finset.univ.erase i).powerset,
      cellAt (Function.update a i s) S = Function.update (cellAt a S) i (round s, false) := by
    intro S hS
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [cellAt, if_neg (notMem S hS), Function.update_self]
    · simp only [cellAt, Function.update_of_ne hj]
  have c1 : ∀ S : Finset (Fin d),
      cellAt (Function.update a i s) (insert i S)
        = Function.update (cellAt a S) i (⌊s⌋, true) := by
    intro S
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [cellAt, if_pos (Finset.mem_insert_self _ _), Function.update_self]
    · simp only [cellAt, Function.update_of_ne hj, Finset.mem_insert, hj, false_or]
  have m0 : ∀ S ∈ (Finset.univ.erase i).powerset, mass ε (Function.update a i s) S
      = (1 - prob ε s) *
        ((∏ j ∈ S, prob ε (a j)) * ∏ j ∈ Sᶜ.erase i, (1 - prob ε (a j))) := by
    intro S hS
    have hiS := notMem S hS
    have hic : i ∈ Sᶜ := Finset.mem_compl.2 hiS
    rw [mass, prodU S (prob ε) hiS, ← Finset.mul_prod_erase Sᶜ _ hic, Function.update_self,
      prodU (Sᶜ.erase i) (fun y => 1 - prob ε y) (Finset.notMem_erase _ _)]
    ring
  have m1 : ∀ S ∈ (Finset.univ.erase i).powerset, mass ε (Function.update a i s) (insert i S)
      = prob ε s *
        ((∏ j ∈ S, prob ε (a j)) * ∏ j ∈ Sᶜ.erase i, (1 - prob ε (a j))) := by
    intro S hS
    have hiS := notMem S hS
    have e : (insert i S)ᶜ = Sᶜ.erase i := Finset.compl_insert
    rw [mass, Finset.prod_insert hiS, Function.update_self, prodU S (prob ε) hiS, e,
      prodU (Sᶜ.erase i) (fun y => 1 - prob ε y) (Finset.notMem_erase _ _)]
    ring
  rw [split, Finset.sum_union disj, Finset.sum_image inj, part, part, Finset.mul_sum,
    Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun S hS => by rw [m0 S hS, c0 S hS, mul_assoc]
  · exact Finset.sum_congr rfl fun S hS => by rw [m1 S hS, c1, mul_assoc]

/-- The interval that contains `s` has `round s` on its boundary. -/
theorem part_mono (hK : IsComplex K) (a : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    part ε K a i (⌊s⌋, true) ≤ part ε K a i (round s, false) := by
  refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ ?_
  swap
  · exact mul_nonneg (Finset.prod_nonneg fun _ _ => prob_nonneg _)
      (Finset.prod_nonneg fun _ _ => sub_nonneg.2 (prob_le_one _))
  unfold chi
  split_ifs with h h'
  · exact le_rfl
  · exfalso
    have h2 : (Function.update (cellAt a S) i (⌊s⌋, true) i).2 = true := by
      rw [Function.update_self]
    have h3 := hK.face _ h i h2
    simp only [Function.update_self, Function.update_idem] at h3
    have h5 : round s = ⌊s⌋ ∨ round s = ⌊s⌋ + 1 := by
      have h6 := Int.floor_le s
      have h7 := Int.lt_floor_add_one s
      have h8 : ⌊s⌋ ≤ round s := by
        rw [round_eq]
        exact Int.floor_mono (by linarith)
      have h9 : round s ≤ ⌊s⌋ + 1 := by
        rw [round_eq, ← Int.floor_add_one]
        exact Int.floor_mono (by linarith)
      omega
    rcases h5 with h5 | h5
    · exact h' (h5 ▸ h3.1)
    · exact h' (h5 ▸ h3.2)
  · exact zero_le_one
  · exact le_rfl

theorem prob_mono (h0 : 0 < ε) (h1 : ε < 1 / 8) {x y : ℝ} (h : |x - round x| ≤ |y - round y|) :
    prob ε x ≤ prob ε y := by
  have hp := pi_pos
  refine Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right ?_ (den_pos h0 (by linarith)).le)
  refine sub_le_sub_left ?_ _
  rw [cos_two_pi_round x, cos_two_pi_round y]
  refine cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · have := abs_sub_round y
    nlinarith
  · exact mul_le_mul_of_nonneg_left h (by positivity)

/-- `F` does not decrease if one coordinate moves towards its nearest integer. -/
theorem F_le_update (h0 : 0 < ε) (h1 : ε < 1 / 8) (hK : IsComplex K) (a : Fin d → ℝ) (i : Fin d)
    {s : ℝ} (hr : round s = round (a i)) (hd : |s - round (a i)| ≤ |a i - round (a i)|)
    (hf : ⌊s⌋ = ⌊a i⌋ ∨ s = round (a i)) : F ε K a ≤ F ε K (Function.update a i s) := by
  have e : F ε K a = F ε K (Function.update a i (a i)) := by rw [Function.update_eq_self]
  rw [e, F_update h0 h1, F_update h0 h1]
  have hp : prob ε s ≤ prob ε (a i) := prob_mono h0 h1 (by rwa [hr])
  have hm := part_mono (ε := ε) hK a i (a i)
  rcases hf with hf | hf
  · rw [hr, hf]
    have := mul_le_mul_of_nonneg_right hp (sub_nonneg.2 hm)
    nlinarith
  · have hz : prob ε s = 0 := by
      refine prob_int h0 (by linarith) (k := round (a i)) ?_
      rw [← hf, sub_self, abs_zero]
      exact h0.le
    rw [hz, hr]
    have := mul_nonneg (prob_nonneg (ε := ε) (a i)) (sub_nonneg.2 hm)
    nlinarith

/-! ## The stretching map -/

/-- Stretch `[k + 2ε, k + 1 - 2ε]` to `[k, k + 1]`. -/
def squash (ε x : ℝ) : ℝ :=
  ⌊x⌋ + max 0 (min 1 ((x - ⌊x⌋ - 2 * ε) / (1 - 4 * ε)))

theorem continuous_squash (h0 : 0 < ε) (h1 : ε < 1 / 8) : Continuous (squash ε) := by
  set g : ℝ → ℝ := fun t => max 0 (min 1 ((t - 2 * ε) / (1 - 4 * ε))) with hg
  have hgc : Continuous g :=
    continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))
  have hd : (0 : ℝ) < 1 - 4 * ε := by linarith
  have g0 : g 0 = 0 := by
    have : (0 - 2 * ε) / (1 - 4 * ε) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    simp only [hg]
    rw [min_eq_right (this.trans zero_le_one), max_eq_left this]
  have g1 : g 1 = 1 := by
    have : 1 ≤ (1 - 2 * ε) / (1 - 4 * ε) := (one_le_div hd).2 (by linarith)
    simp only [hg]
    rw [min_eq_left this, max_eq_right zero_le_one]
  have e : squash ε = fun x => x - Int.fract x + g (Int.fract x) := by
    funext x
    have : x - Int.fract x = ⌊x⌋ := by rw [Int.fract]; ring
    rw [this]
    rfl
  rw [e]
  have key : Continuous fun x : ℝ => g (Int.fract x) - Int.fract x := by
    refine ContinuousOn.comp_fract'' (f := fun t => g t - t)
      (hgc.sub continuous_id).continuousOn ?_
    rw [g0, g1]
    ring
  have : (fun x => x - Int.fract x + g (Int.fract x))
      = fun x => x + (g (Int.fract x) - Int.fract x) := by
    funext x
    ring
  rw [this]
  exact continuous_id.add key

/-- The point `x` moved the fraction `l` of the way. -/
def move (ε l x : ℝ) : ℝ := (1 - l) * x + l * squash ε x

/-- The movement goes towards the nearest integer and does not leave the unit interval. -/
theorem move_spec (h0 : 0 < ε) (h1 : ε < 1 / 8) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    (x ≤ ⌊x⌋ + 1 / 2 → (⌊x⌋ : ℝ) ≤ move ε l x ∧ move ε l x ≤ x) ∧
      (⌊x⌋ + 1 / 2 ≤ x → x ≤ move ε l x ∧ move ε l x ≤ ⌊x⌋ + 1) := by
  have hd : (0 : ℝ) < 1 - 4 * ε := by linarith
  have h2 := Int.floor_le x
  have h3 := Int.lt_floor_add_one x
  set t := x - ⌊x⌋ with ht
  have e : move ε l x = ⌊x⌋ + ((1 - l) * t + l * max 0 (min 1 ((t - 2 * ε) / (1 - 4 * ε)))) := by
    simp only [move, squash, ← ht]
    have : x = ⌊x⌋ + t := by rw [ht]; ring
    linear_combination (1 - l) * this
  set m := max 0 (min 1 ((t - 2 * ε) / (1 - 4 * ε))) with hm
  have t0 : 0 ≤ t := by rw [ht]; linarith
  have t1 : t ≤ 1 := by rw [ht]; linarith
  have m0 : 0 ≤ m := le_max_left _ _
  have m1 : m ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have lo : t ≤ 1 / 2 → m ≤ t := fun h => by
    refine max_le t0 ((min_le_right _ _).trans ?_)
    rw [div_le_iff₀ hd]
    nlinarith
  have hi : 1 / 2 ≤ t → t ≤ m := fun h => by
    refine le_trans (le_min t1 ?_) (le_max_right _ _)
    rw [le_div_iff₀ hd]
    nlinarith
  constructor
  · intro h
    have ht2 : t ≤ 1 / 2 := by rw [ht]; linarith
    have := lo ht2
    have e2 : x = ⌊x⌋ + t := by rw [ht]; ring
    rw [e]
    constructor
    · nlinarith [hl.1, hl.2]
    · nlinarith [hl.1]
  · intro h
    have ht2 : 1 / 2 ≤ t := by rw [ht]; linarith
    have := hi ht2
    have e2 : x = ⌊x⌋ + t := by rw [ht]; ring
    rw [e]
    constructor
    · nlinarith [hl.1]
    · nlinarith [hl.1, hl.2]

/-- The conditions of `F_le_update`. -/
theorem move_towards (h0 : 0 < ε) (h1 : ε < 1 / 8) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    round (move ε l x) = round x ∧ |move ε l x - round x| ≤ |x - round x| ∧
      (⌊move ε l x⌋ = ⌊x⌋ ∨ move ε l x = round x) := by
  have h2 := Int.floor_le x
  have h3 := Int.lt_floor_add_one x
  obtain ⟨A, B⟩ := move_spec h0 h1 hl x
  set y := move ε l x with hy
  rcases lt_or_ge x (⌊x⌋ + 1 / 2) with h | h
  · obtain ⟨y0, y1⟩ := A h.le
    have rx : round x = ⌊x⌋ := by
      rw [round_eq, Int.floor_eq_iff]
      constructor <;> linarith
    have ry : round y = ⌊x⌋ := by
      rw [round_eq, Int.floor_eq_iff]
      constructor <;> linarith
    have fy : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.2 ⟨y0, by linarith⟩
    refine ⟨ry.trans rx.symm, ?_, Or.inl fy⟩
    rw [rx, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · obtain ⟨y0, y1⟩ := B h
    have rx : round x = ⌊x⌋ + 1 := by
      rw [round_eq, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have ry : round y = ⌊x⌋ + 1 := by
      rw [round_eq, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    refine ⟨ry.trans rx.symm, ?_, ?_⟩
    · rw [rx]
      push_cast
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rcases y1.lt_or_eq with h' | h'
      · exact Or.inl (Int.floor_eq_iff.2 ⟨by linarith, h'⟩)
      · refine Or.inr ?_
        rw [h', rx]
        push_cast
        ring

/-- All coordinates moved. -/
def moveAll (ε l : ℝ) (a : Fin d → ℝ) : Fin d → ℝ := fun i => move ε l (a i)

theorem F_le_moveAll (h0 : 0 < ε) (h1 : ε < 1 / 8) (hK : IsComplex K) {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) (a : Fin d → ℝ) : F ε K a ≤ F ε K (moveAll ε l a) := by
  classical
  have key : ∀ T : Finset (Fin d),
      F ε K a ≤ F ε K (fun i => if i ∈ T then move ε l (a i) else a i) := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | @insert j T hj ih =>
      refine ih.trans ?_
      set b : Fin d → ℝ := fun i => if i ∈ T then move ε l (a i) else a i with hb
      have e : (fun i => if i ∈ insert j T then move ε l (a i) else a i)
          = Function.update b j (move ε l (a j)) := by
        funext i
        by_cases hi : i = j
        · rw [hi, Function.update_self, if_pos (Finset.mem_insert_self _ _)]
        · rw [Function.update_of_ne hi]
          simp only [hb, Finset.mem_insert, hi, false_or]
      rw [e]
      have bj : b j = a j := by simp only [hb, if_neg hj]
      obtain ⟨m1, m2, m3⟩ := move_towards h0 h1 hl (a j)
      refine F_le_update h0 h1 hK b j ?_ ?_ ?_ <;> rw [bj]
      · exact m1
      · exact m2
      · exact m3
  have e : moveAll ε l a = fun i => move ε l (a i) := rfl
  rw [e]
  simpa using key Finset.univ

/-- The polyhedron of the complex. -/
def space (K : Finset (Cell d)) : Set (Fin d → ℝ) := {a | ∃ c ∈ K, InCell a c}

theorem moveAll_mem_space (h0 : 0 < ε) (h1 : ε < 1 / 8) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    {a : Fin d → ℝ} (ha : a ∈ space K) : moveAll ε l a ∈ space K := by
  obtain ⟨c, hc, h⟩ := ha
  refine ⟨c, hc, fun i => ?_⟩
  have hi := h i
  obtain ⟨A, B⟩ := move_spec h0 h1 hl (a i)
  have h2 := Int.floor_le (a i)
  have h3 := Int.lt_floor_add_one (a i)
  rcases hc : c i with ⟨k, b⟩
  rw [hc] at hi
  have fix : ∀ m : ℤ, a i = m → moveAll ε l a i = m := by
    intro m hm
    have fl : ⌊a i⌋ = m := by rw [hm, Int.floor_intCast]
    obtain ⟨y0, y1⟩ := A (by rw [fl, hm]; linarith)
    rw [fl] at y0
    change move ε l (a i) = m
    linarith
  cases b
  · simp only [Bool.false_eq_true, if_false] at hi ⊢
    exact fix k hi
  · simp only [if_true] at hi ⊢
    rcases hi.2.lt_or_eq with hlt | heq
    · have fl : ⌊a i⌋ = k := Int.floor_eq_iff.2 ⟨hi.1, hlt⟩
      rw [fl] at A B h2 h3
      change (k : ℝ) ≤ move ε l (a i) ∧ move ε l (a i) ≤ k + 1
      rcases le_total (a i) (k + 1 / 2) with h4 | h4
      · obtain ⟨y0, y1⟩ := A h4
        exact ⟨y0, by linarith⟩
      · obtain ⟨y0, y1⟩ := B h4
        exact ⟨by linarith, y1⟩
    · have := fix (k + 1) (by push_cast; exact heq)
      rw [this]
      push_cast
      constructor <;> linarith

/-- At the end of the movement the neighbourhood is in the complex. -/
theorem moveAll_one_mem (h0 : 0 < ε) (h1 : ε < 1 / 8) (hK : IsComplex K) {a : Fin d → ℝ}
    (ha : F ε K a ≠ 0) : moveAll ε 1 a ∈ space K := by
  obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have hd : (0 : ℝ) < 1 - 4 * ε := by linarith
  have hw : ∀ i, weight ε (c i) (a i) ≠ 0 := fun i h =>
    hne (Finset.prod_eq_zero (Finset.mem_univ i) h)
  -- the face of `c` that contains the image
  set τ : Cell d := fun i =>
    if squash ε (a i) = ⌊squash ε (a i)⌋ then (⌊squash ε (a i)⌋, false) else c i with hτ
  have main : ∀ i, (τ i = c i ∨ ((c i).2 = true ∧
      (τ i = ((c i).1, false) ∨ τ i = ((c i).1 + 1, false)))) ∧
      (if (τ i).2 then ((τ i).1 : ℝ) ≤ squash ε (a i) ∧ squash ε (a i) ≤ (τ i).1 + 1
        else squash ε (a i) = (τ i).1) := by
    intro i
    have hi := hw i
    have h2 := Int.floor_le (a i)
    have h3 := Int.lt_floor_add_one (a i)
    have m0 : (⌊a i⌋ : ℝ) ≤ squash ε (a i) := le_add_of_nonneg_right (le_max_left _ _)
    have m1 : squash ε (a i) ≤ ⌊a i⌋ + 1 :=
      add_le_add_right (max_le zero_le_one (min_le_left _ _)) _
    rcases hc : c i with ⟨k, b⟩
    rw [hc] at hi
    cases b
    · -- a point: `a i` is within `2ε` of it and is sent to it
      have hnear : |a i - k| < 2 * ε := by
        simp only [weight, Bool.false_eq_true, if_false, ne_eq, ite_eq_right_iff,
          Classical.not_imp] at hi
        have hr : round (a i) = k := round_eq_of_abs_lt hi.1
        by_contra h
        exact hi.2 (by rw [prob_eq_one h0 (by linarith) (by rw [hr]; exact not_lt.1 h), sub_self])
      have hsq : squash ε (a i) = k := by
        have h4 := abs_lt.1 hnear
        rcases le_or_gt (k : ℝ) (a i) with h | h
        · have fl : ⌊a i⌋ = k := Int.floor_eq_iff.2 ⟨h, by linarith⟩
          have : (a i - k - 2 * ε) / (1 - 4 * ε) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
          unfold squash
          rw [fl, min_eq_right (this.trans zero_le_one), max_eq_left this, add_zero]
        · have fl : ⌊a i⌋ = k - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by
            push_cast; linarith⟩
          have : 1 ≤ (a i - ((k - 1 : ℤ) : ℝ) - 2 * ε) / (1 - 4 * ε) := by
            rw [one_le_div hd]
            push_cast
            linarith
          unfold squash
          rw [fl, min_eq_left this, max_eq_right zero_le_one]
          push_cast
          ring
      have e : τ i = (k, false) := by
        simp only [hτ, hsq, Int.floor_intCast, if_true]
      rw [e]
      exact ⟨Or.inl rfl, by simpa using hsq⟩
    · simp only [weight, if_true, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi
      have fl : ⌊a i⌋ = k := Int.floor_eq_iff.2 ⟨hi.1.1.le, hi.1.2⟩
      rw [fl] at m0 m1
      by_cases hz : squash ε (a i) = ⌊squash ε (a i)⌋
      · have e : τ i = (⌊squash ε (a i)⌋, false) := by simp only [hτ, if_pos hz]
        have h5 : k ≤ ⌊squash ε (a i)⌋ := Int.le_floor.2 m0
        have h6 : ⌊squash ε (a i)⌋ ≤ k + 1 := by
          have : (⌊squash ε (a i)⌋ : ℝ) ≤ k + 1 := hz ▸ m1
          exact_mod_cast this
        have h7 : ⌊squash ε (a i)⌋ = k ∨ ⌊squash ε (a i)⌋ = k + 1 := by omega
        rw [e]
        refine ⟨Or.inr ⟨rfl, ?_⟩, by simpa using hz⟩
        rcases h7 with h7 | h7
        · exact Or.inl (by rw [h7])
        · exact Or.inr (by rw [h7])
      · have e : τ i = (k, true) := by simp only [hτ, if_neg hz, hc]
        rw [e]
        exact ⟨Or.inl rfl, by simpa using And.intro m0 m1⟩
  refine ⟨τ, mem_of_faces hK hc fun i => (main i).1, fun i => ?_⟩
  have e : moveAll ε 1 a i = squash ε (a i) := by
    simp only [moveAll, move, sub_self, zero_mul, one_mul, zero_add]
  rw [e]
  exact (main i).2

theorem continuous_moveAll (h0 : 0 < ε) (h1 : ε < 1 / 8) :
    Continuous fun p : ℝ × (Fin d → ℝ) => moveAll ε p.1 p.2 :=
  continuous_pi fun i => by
    have h := (continuous_apply i).comp (continuous_snd (X := ℝ) (Y := Fin d → ℝ))
    exact ((continuous_const.sub continuous_fst).mul h).add
      (continuous_fst.mul ((continuous_squash h0 h1).comp h))

/-- **The neighbourhood is equivalent to the complex.** -/
theorem homotopyEquiv_domain (h0 : 0 < ε) (h1 : ε < 1 / 8) (hK : IsComplex K) :
    Nonempty (space K ≃ₕ {a : Fin d → ℝ | 1 / 2 ≤ F ε K a}) := by
  have incl : ∀ a ∈ space K, a ∈ {a : Fin d → ℝ | 1 / 2 ≤ F ε K a} := by
    rintro a ⟨c, hc, h⟩
    change 1 / 2 ≤ F ε K a
    rw [F_eq_one h0 h1 hK hc h]
    norm_num
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have back : ∀ a : {a : Fin d → ℝ | 1 / 2 ≤ F ε K a}, moveAll ε 1 a.1 ∈ space K := fun a => by
    refine moveAll_one_mem h0 h1 hK ?_
    have h : 1 / 2 ≤ F ε K a.1 := a.2
    exact (lt_of_lt_of_le (by norm_num) h).ne'
  have zero : ∀ a : Fin d → ℝ, moveAll ε 0 a = a := fun a => by
    funext i
    simp only [moveAll, move, sub_zero, one_mul, zero_mul, add_zero]
  let f : C(space K, {a : Fin d → ℝ | 1 / 2 ≤ F ε K a}) :=
    ⟨fun a => ⟨a.1, incl a.1 a.2⟩, continuous_subtypeVal.subtype_mk _⟩
  have hm := continuous_moveAll (d := d) h0 h1
  let g : C({a : Fin d → ℝ | 1 / 2 ≤ F ε K a}, space K) :=
    ⟨fun a => ⟨moveAll ε 1 a.1, back a⟩,
      (hm.comp (continuous_const.prodMk continuous_subtypeVal)).subtype_mk _⟩
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · refine (ContinuousMap.Homotopic.symm ⟨?_⟩)
    refine
      { toFun := fun q => ⟨moveAll ε q.1 q.2.1, moveAll_mem_space h0 h1 q.1.2 q.2.2⟩
        continuous_toFun := (hm.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
          (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
        map_zero_left := fun a => Subtype.ext (zero a.1)
        map_one_left := fun a => rfl }
  · refine (ContinuousMap.Homotopic.symm ⟨?_⟩)
    refine
      { toFun := fun q => ⟨moveAll ε q.1 q.2.1,
          le_trans (show 1 / 2 ≤ F ε K q.2.1 from q.2.2) (F_le_moveAll h0 h1 hK q.1.2 q.2.1)⟩
        continuous_toFun := (hm.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
          (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
        map_zero_left := fun a => Subtype.ext (zero a.1)
        map_one_left := fun a => rfl }

end SmoothAsphericalDimFour.Thicken
