/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The numbers `aa k` and the positions

`aa 0 = 1`, `aa (k + 1) = 4 (k + 2) aa k`. Level `k` has modulus `aa (k + 1)`, the positions
`(i + 1) aa j + i` with `i ≤ j ≤ k`, and the extra position `rr k = (k + 2) aa k`, a quarter of the
modulus. `bb k` and `th k` are the indicator functions of these residues.
-/

@[expose] public section

set_option autoImplicit false

namespace BltQuestion86

/-- The numbers `1, 8, 96, …`. -/
def aa : ℕ → ℕ
  | 0 => 1
  | k + 1 => 4 * (k + 2) * aa k

theorem aa_succ (k : ℕ) : aa (k + 1) = 4 * (k + 2) * aa k := rfl

theorem aa_pos (k : ℕ) : 0 < aa k := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k ih => rw [aa_succ]; positivity

instance (k : ℕ) : NeZero (aa k) := ⟨(aa_pos k).ne'⟩

theorem two_mul_lt_aa (k : ℕ) : 2 * k < aa k := by
  cases k with
  | zero => exact Nat.one_pos
  | succ k =>
    have h : 4 * (k + 2) ≤ 4 * (k + 2) * aa k := Nat.le_mul_of_pos_right _ (aa_pos k)
    rw [aa_succ]; omega

theorem aa_dvd {k l : ℕ} (h : k ≤ l) : aa k ∣ aa l := by
  induction h with
  | refl => exact dvd_refl _
  | step _ ih => exact ih.trans (Dvd.intro_left _ rfl)

theorem aa_mono {k l : ℕ} (h : k ≤ l) : aa k ≤ aa l := Nat.le_of_dvd (aa_pos l) (aa_dvd h)

theorem dvd_aa {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : m ≤ k) : m ∣ aa k := by
  match m, hm, hk with
  | 0, h, _ => exact absurd h (lt_irrefl _)
  | 1, _, _ => exact one_dvd _
  | j + 2, _, hk =>
    have h : j + 2 ∣ aa (j + 1) := ⟨4 * aa j, by rw [aa_succ]; ring⟩
    exact h.trans (aa_dvd (by omega))

/-- A quarter of the modulus of level `k`. -/
def rr (k : ℕ) : ℕ := (k + 2) * aa k

theorem four_rr (k : ℕ) : 4 * rr k = aa (k + 1) := by rw [rr, aa_succ]; ring

theorem rr_mono {k l : ℕ} (h : k ≤ l) : rr k ≤ rr l := by
  have := aa_mono (Nat.succ_le_succ h)
  have h1 := four_rr k
  have h2 := four_rr l
  simp only [Nat.succ_eq_add_one] at this
  omega

theorem aa_le_rr (k : ℕ) : aa k ≤ rr k := Nat.le_mul_of_pos_left _ (by omega)

theorem rr_pos (k : ℕ) : 0 < rr k := Nat.mul_pos (by omega) (aa_pos k)

theorem rr_lt {k l : ℕ} (h : k < l) : rr k < rr l := by
  have h1 := four_rr k
  have h2 := aa_mono (Nat.succ_le_of_lt h)
  have h3 := rr_pos k
  have h4 := aa_le_rr l
  simp only [Nat.succ_eq_add_one] at h2
  omega

/-- `y` is one of the positions `(i + 1) aa j + i`, `i ≤ j ≤ k`. -/
def IsPos (k : ℕ) (y : ℤ) : Prop := ∃ j ≤ k, ∃ i ≤ j, y = (((i + 1) * aa j + i : ℕ) : ℤ)

theorem pos_bound {i j : ℕ} (hij : i ≤ j) : (i + 1) * aa j + i < rr j := by
  have h1 := two_mul_lt_aa j
  have h2 : (i + 1) * aa j ≤ (j + 1) * aa j := Nat.mul_le_mul_right _ (by omega)
  have h3 : rr j = (j + 1) * aa j + aa j := by rw [rr]; ring
  omega

theorem IsPos.bound {k : ℕ} {y : ℤ} (h : IsPos k y) : 0 < y ∧ 4 * y < aa (k + 1) := by
  obtain ⟨j, hj, i, hi, rfl⟩ := h
  have h1 := pos_bound hi
  have h2 := rr_mono hj
  have h3 := four_rr k
  have h4 : 0 < (i + 1) * aa j := Nat.mul_pos (by omega) (aa_pos j)
  constructor <;> omega

open scoped Classical in
/-- The indicator function of the positions modulo `aa (k + 1)`. -/
noncomputable def bb (k : ℕ) (n : ℤ) : ZMod 2 := if IsPos k (n % (aa (k + 1) : ℤ)) then 1 else 0

open scoped Classical in
/-- The indicator function of `rr k` modulo `aa (k + 1)`. -/
noncomputable def th (k : ℕ) (n : ℤ) : ZMod 2 :=
  if n % (aa (k + 1) : ℤ) = (rr k : ℤ) then 1 else 0

theorem emod_congr {N n n' : ℤ} (h : N ∣ n - n') : n % N = n' % N :=
  (Int.modEq_iff_dvd.2 h : n' ≡ n [ZMOD N]).symm

theorem bb_congr {k : ℕ} {n n' : ℤ} (h : (aa (k + 1) : ℤ) ∣ n - n') : bb k n = bb k n' := by
  unfold bb; rw [emod_congr h]

theorem th_congr {k : ℕ} {n n' : ℤ} (h : (aa (k + 1) : ℤ) ∣ n - n') : th k n = th k n' := by
  unfold th; rw [emod_congr h]

theorem neg_emod {N y : ℤ} (h0 : 0 < y) (h1 : y < N) : (-y) % N = N - y := by
  have h : (-y) % N = (N - y) % N := emod_congr ⟨-1, by ring⟩
  rw [h, Int.emod_eq_of_lt (by omega) (by omega)]

theorem neg_zero_of_small {k : ℕ} {y : ℤ} (h0 : 0 ≤ y) (h1 : 4 * y < 3 * aa (k + 1)) :
    bb k (-y) = 0 ∧ th k (-y) = 0 := by
  have hr := four_rr k
  have hp := rr_pos k
  rcases h0.eq_or_lt with rfl | h0
  · constructor
    · refine if_neg fun h => ?_
      rw [neg_zero, Int.zero_emod] at h
      exact lt_irrefl _ h.bound.1
    · refine if_neg fun h => ?_
      rw [neg_zero, Int.zero_emod] at h
      omega
  · have hy : y < aa (k + 1) := by omega
    constructor
    · refine if_neg fun h => ?_
      rw [neg_emod h0 hy] at h
      have := h.bound.2
      omega
    · refine if_neg fun h => ?_
      rw [neg_emod h0 hy] at h
      omega

theorem bb_of_small {k : ℕ} {y : ℤ} (h0 : 0 ≤ y) (h1 : y < aa (k + 1)) [Decidable (IsPos k y)] :
    bb k y = if IsPos k y then 1 else 0 := by
  unfold bb
  rw [Int.emod_eq_of_lt h0 h1]
  split_ifs <;> rfl

theorem th_of_ne {k : ℕ} {y : ℤ} (h0 : 0 ≤ y) (h1 : y < aa (k + 1)) (h : y ≠ rr k) :
    th k y = 0 := by
  unfold th
  rw [Int.emod_eq_of_lt h0 h1]
  exact if_neg h

theorem th_rr (l k : ℕ) : th l (rr k : ℤ) = if l = k then 1 else 0 := by
  rcases lt_trichotomy l k with h | rfl | h
  · rw [if_neg h.ne]
    refine if_neg fun h' => ?_
    have hd : (aa (l + 1) : ℤ) ∣ (rr k : ℤ) :=
      Int.natCast_dvd_natCast.2
        ((aa_dvd (Nat.succ_le_of_lt h) : aa (l + 1) ∣ aa k).trans (Dvd.intro_left (k + 2) rfl))
    rw [Int.emod_eq_zero_of_dvd hd] at h'
    have := rr_pos l
    omega
  · rw [if_pos rfl]
    refine if_pos (Int.emod_eq_of_lt (by omega) ?_)
    have := four_rr l
    have := rr_pos l
    omega
  · rw [if_neg h.ne']
    have h1 := rr_lt h
    have h2 := four_rr l
    exact th_of_ne (by omega) (by omega) (by omega)

/-- For a fixed integer the values of `th` vanish from some level on. -/
theorem th_eventually (n : ℤ) {k : ℕ} (hk : n.natAbs ≤ k) : th k n = 0 := by
  have h1 := two_mul_lt_aa k
  have h2 := aa_le_rr k
  have h3 := four_rr k
  rcases le_or_gt 0 n with h | h
  · exact th_of_ne h (by omega) (by omega)
  · have := (neg_zero_of_small (k := k) (y := -n) (by omega) (by omega)).2
    rwa [neg_neg] at this

/-- For a fixed integer the values of `bb` are constant from some level on. -/
theorem bb_eventually (n : ℤ) : ∃ c, ∀ k, n.natAbs ≤ k → bb k n = c := by
  classical
  rcases le_or_gt 0 n with h | h
  · refine ⟨if IsPos n.natAbs n then 1 else 0, fun k hk => ?_⟩
    have h1 := two_mul_lt_aa k
    have h2 := aa_le_rr k
    have h3 := four_rr k
    rw [bb_of_small h (by omega)]
    have hiff : IsPos k n ↔ IsPos n.natAbs n := by
      constructor
      · rintro ⟨j, -, i, hi, hn⟩
        refine ⟨j, ?_, i, hi, hn⟩
        have h4 := two_mul_lt_aa j
        have h5 : aa j ≤ (i + 1) * aa j := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · rintro ⟨j, hj, i, hi, hn⟩
        exact ⟨j, hj.trans hk, i, hi, hn⟩
    exact if_congr hiff rfl rfl
  · refine ⟨0, fun k hk => ?_⟩
    have h1 := two_mul_lt_aa k
    have h2 := aa_le_rr k
    have h3 := four_rr k
    have := (neg_zero_of_small (k := k) (y := -n) (by omega) (by omega)).1
    rwa [neg_neg] at this

section Key

variable {k l D : ℕ} {δ : ℤ}

theorem key_range (hD : D ≤ k) (h1 : 2 * δ < aa k) (h2 : -(aa k : ℤ) < 2 * δ) :
    0 < (((D + 1) * aa k : ℕ) : ℤ) + δ ∧ (((D + 1) * aa k : ℕ) : ℤ) + δ < rr k := by
  have h3 : (D + 1) * aa k ≤ (k + 1) * aa k := Nat.mul_le_mul_right _ (by omega)
  have h4 : aa k ≤ (D + 1) * aa k := Nat.le_mul_of_pos_left _ (by omega)
  have h5 : rr k = (k + 1) * aa k + aa k := by rw [rr]; ring
  constructor <;> omega

theorem key_zero (hkl : k ≤ l) (hD : D ≤ k) (h1 : 2 * δ < aa k) (h2 : -(aa k : ℤ) < 2 * δ) :
    th l ((((D + 1) * aa k : ℕ) : ℤ) + δ) = 0 ∧ bb l (-((((D + 1) * aa k : ℕ) : ℤ) + δ)) = 0 ∧
      th l (-((((D + 1) * aa k : ℕ) : ℤ) + δ)) = 0 := by
  obtain ⟨h3, h4⟩ := key_range hD h1 h2
  have h5 := rr_mono hkl
  have h6 := four_rr l
  have h7 := neg_zero_of_small (k := l) h3.le (by omega)
  exact ⟨th_of_ne h3.le (by omega) (by omega), h7.1, h7.2⟩

theorem key_one (hkl : k ≤ l) (hD : D ≤ k) (h1 : δ ≤ D) (h2 : -(D : ℤ) ≤ δ) :
    bb l ((((D + 1) * aa k : ℕ) : ℤ) + δ) = if δ = D then 1 else 0 := by
  classical
  have ha := two_mul_lt_aa k
  obtain ⟨h3, h4⟩ := key_range (δ := δ) hD (by omega) (by omega)
  have h5 := rr_mono hkl
  have h6 := four_rr l
  rw [bb_of_small h3.le (by omega)]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨j, -, i, hi, hy⟩
    have hb := pos_bound hi
    have h8 : aa k ≤ (D + 1) * aa k := Nat.le_mul_of_pos_left _ (by omega)
    rcases lt_trichotomy j k with h | rfl | h
    · exfalso
      have h9 := aa_mono (Nat.succ_le_of_lt h)
      have h10 := four_rr j
      simp only [Nat.succ_eq_add_one] at h9
      omega
    · rcases lt_trichotomy i D with h | rfl | h
      · exfalso
        have h9 : (i + 1) * aa j + aa j ≤ (D + 1) * aa j := by
          calc (i + 1) * aa j + aa j = (i + 1 + 1) * aa j := by ring
            _ ≤ (D + 1) * aa j := Nat.mul_le_mul_right _ (by omega)
        omega
      · omega
      · exfalso
        have h9 : (D + 1) * aa j + aa j ≤ (i + 1) * aa j := by
          calc (D + 1) * aa j + aa j = (D + 1 + 1) * aa j := by ring
            _ ≤ (i + 1) * aa j := Nat.mul_le_mul_right _ (by omega)
        omega
    · exfalso
      have h9 := aa_mono (Nat.succ_le_of_lt h)
      have h10 := four_rr k
      have h11 : aa j ≤ (i + 1) * aa j := Nat.le_mul_of_pos_left _ (by omega)
      simp only [Nat.succ_eq_add_one] at h9
      omega
  · rintro rfl
    exact ⟨k, hkl, D, hD, by push_cast; ring⟩

end Key

end BltQuestion86
