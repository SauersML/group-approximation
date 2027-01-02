/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Cover

/-!
# The allowed decorations carry most of the weight (P7 L13)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

variable {s j k t y z : ℤ} {σ σ' : ℤ → ℤ} {a : Cell 2 → Col} {r rm N₀ ℓ E D₀ : ℕ} {c : ℝ}
  {R : Finset (Cell 2)} {S D : Finset (Finset (Cell 2))}

theorem clear_mono {u : ℤ} (cl : Clear D₀ N₀ s a ∅ u) (le : r ≤ D₀) : Clear r N₀ s a ∅ u :=
  ⟨fun v lo hi ↦ cl.straight v (by omega) (by omega),
    fun x w load hw ↦ cl.quiet x w load (hw.trans (by exact_mod_cast le)),
    fun R hR ↦ absurd hR (notMem_empty R)⟩

/-- The times of a window which are clear with the radius `D₀`. -/
noncomputable def deepTimes (D₀ N₀ ℓ : ℕ) (s : ℤ) (a : Cell 2 → Col) (t : ℤ) : Finset ℤ :=
  (Ioo t (t + ℓ)).filter (Clear D₀ N₀ s a ∅)

theorem mem_deepTimes {u : ℤ} :
    u ∈ deepTimes D₀ N₀ ℓ s a t ↔ (t < u ∧ u < t + ℓ) ∧ Clear D₀ N₀ s a ∅ u := by
  unfold deepTimes
  rw [mem_filter, mem_Ioo]

/-- The size of `R` if it reaches one of the times `C`, else zero. -/
noncomputable def cov (r : ℕ) (s : ℤ) (C : Finset ℤ) (R : Finset (Cell 2)) : ℝ :=
  if ∃ u ∈ C, ∃ w ∈ R, |tm s w - u| ≤ r then R.card else 0

theorem cov_nonneg (C : Finset ℤ) (R : Finset (Cell 2)) : 0 ≤ cov r s C R := by
  unfold cov
  split_ifs
  exacts [Nat.cast_nonneg _, le_rfl]

/-- Sparse decorations leave one of the clear times clear. -/
theorem exists_clear_of_cov (C : Finset ℤ) (clear : ∀ u ∈ C, Clear r N₀ s a ∅ u)
    (sparse : (∑ R ∈ D, cov r s C R) * (2 * r + 1) < C.card) :
    ∃ u ∈ C, Clear r N₀ s a D u := by
  by_contra none
  obtain ⟨N, hN⟩ : ∃ N, N = D.filter fun R ↦ ∃ u ∈ C, ∃ w ∈ R, |tm s w - u| ≤ r := ⟨_, rfl⟩
  have size : ∑ R ∈ D, cov r s C R = ((∑ R ∈ N, R.card : ℕ) : ℝ) := by
    rw [hN, Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun R _ ↦ ?_
    unfold cov
    split_ifs <;> rfl
  have cover : C ⊆ N.biUnion fun R ↦ R.biUnion fun w ↦ Icc (tm s w - r) (tm s w + r) := by
    intro u hu
    have no : ¬Clear r N₀ s a D u := fun cl ↦ none ⟨u, hu, cl⟩
    rw [clear_iff_apart] at no
    have : ¬∀ R ∈ D, ∀ w ∈ R, (r : ℤ) < |tm s w - u| := fun h ↦ no ⟨clear u hu, h⟩
    push Not at this
    obtain ⟨R, hR, w, hw, close⟩ := this
    have c := abs_le.1 close
    refine mem_biUnion.2 ⟨R, ?_, mem_biUnion.2 ⟨w, hw, mem_Icc.2 ⟨by omega, by omega⟩⟩⟩
    rw [hN]
    exact mem_filter.2 ⟨hR, u, hu, w, hw, close⟩
  have one : ∀ w : Cell 2, (Icc (tm s w - r) (tm s w + r)).card = 2 * r + 1 := by
    intro w
    rw [Int.card_Icc]
    omega
  have count : C.card ≤ (∑ R ∈ N, R.card) * (2 * r + 1) := by
    refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
    rw [sum_mul]
    refine sum_le_sum fun R _ ↦ card_biUnion_le.trans (le_of_eq ?_)
    rw [sum_congr rfl fun w _ ↦ one w, sum_const, smul_eq_mul]
  rw [size] at sparse
  have : (C.card : ℝ) ≤ ((∑ R ∈ N, R.card : ℕ) : ℝ) * (2 * r + 1) := by
    exact_mod_cast count
  linarith

/-- **The tilted weight of the sets which reach a deep clear time** is linear in the window. -/
theorem sum_tilt_deep (h : NearPath s σ a) (hc : 20 ≤ c) (window : ∀ t, wexc s a t ℓ ≤ E)
    (len : 7 ≤ ℓ) (small : D₀ ≤ ℓ) (fewE : E ≤ ℓ) (deep : r + 2 * N₀ + 2 * rm + 4 ≤ D₀)
    {q : Finset (Cell 2) → ℝ} (hS : ∀ R ∈ S, FootLinked R ∧ R.card ≤ N₀)
    (hqx : ∀ R ∈ S, q R ≤ 2 * (Real.exp (-(c / 2) * R.card) * nR rm N₀ a R) *
      Real.exp (2 * (Real.exp (-(c / 2) * R.card) * nR rm N₀ a R)))
    (hq : ∀ R ∈ S, 0 ≤ q R) :
    ∑ R ∈ S, q R * (Real.exp (c / 4 * cov r s (deepTimes D₀ N₀ ℓ s a t) R) - 1) ≤
      48 * Real.exp (8 * D₀) * Real.exp (-(c / 4)) * (2 * rm + 5) ^ 2 * ℓ := by
  obtain ⟨St, hSt⟩ : ∃ St, St = S.filter fun R ↦
      ∃ u ∈ deepTimes D₀ N₀ ℓ s a t, ∃ w ∈ R, |tm s w - u| ≤ r := ⟨_, rfl⟩
  have memSt : ∀ R ∈ St, R ∈ S ∧ ∃ u ∈ deepTimes D₀ N₀ ℓ s a t, ∃ w ∈ R,
      |tm s w - u| ≤ r := by
    intro R hR
    rw [hSt] at hR
    exact mem_filter.1 hR
  have first : ∑ R ∈ S, q R * (Real.exp (c / 4 * cov r s (deepTimes D₀ N₀ ℓ s a t) R) - 1) ≤
      ∑ R ∈ St, q R * Real.exp (c / 4 * R.card) := by
    rw [hSt, sum_filter]
    refine sum_le_sum fun R hR ↦ ?_
    unfold cov
    split_ifs
    · exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (hq R hR)
    · rw [mul_zero, Real.exp_zero, sub_self, mul_zero]
  have second : ∑ R ∈ St, q R * Real.exp (c / 4 * R.card) ≤
      2 * Real.exp (8 * D₀) * ∑ R ∈ St, Real.exp (-(c / 4) * R.card) * nR rm N₀ a R := by
    rw [mul_sum]
    refine sum_le_sum fun R hR ↦ ?_
    obtain ⟨mem, u, hu, w, hw, close⟩ := memSt R hR
    have cl := (mem_deepTimes.1 hu).2
    have bounded := nR_straight h cl deep (hS R mem).1 (hS R mem).2 hw close
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.exp (-(c / 2) * R.card) * nR rm N₀ a R := ⟨_, rfl⟩
    have x0 : 0 ≤ x := by
      rw [hx]
      positivity
    have xle : x ≤ 4 * D₀ := by
      have one : Real.exp (-(c / 2) * R.card) ≤ 1 := by
        refine Real.exp_le_one_iff.2 ?_
        have : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
        nlinarith
      have two : (nR rm N₀ a R : ℝ) ≤ 4 * D₀ := by exact_mod_cast bounded
      rw [hx]
      exact (mul_le_of_le_one_left (Nat.cast_nonneg _) one).trans two
    have bound := hqx R mem
    rw [← hx] at bound
    have up : q R ≤ 2 * x * Real.exp (8 * D₀) :=
      bound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity))
    refine (mul_le_mul_of_nonneg_right up (Real.exp_pos _).le).trans (le_of_eq ?_)
    have e : Real.exp (-(c / 4) * R.card) =
        Real.exp (-(c / 2) * R.card) * Real.exp (c / 4 * R.card) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e, hx]
    ring
  obtain ⟨V, hV⟩ : ∃ V : Finset ℤ, V = Ico (t - D₀) (t + ℓ + D₀) := ⟨_, rfl⟩
  obtain ⟨Pl, memPl, countPl⟩ := exists_plaq h V
  have Pl_le : (Pl.card : ℤ) ≤ 12 * ℓ := by
    refine countPl.trans ?_
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    have one := sum_texc_le_three h window (t - D₀) V fun v hv ↦ by
      rw [hV, Finset.mem_Ico] at hv
      omega
    have two : V.card ≤ 3 * ℓ := by
      rw [hV, Int.card_Ico]
      omega
    have two' : (V.card : ℤ) ≤ 3 * ℓ := by exact_mod_cast two
    omega
  have hP : ∀ R ∈ St, ∀ p ∈ relPlaq rm R a, p ∈ Pl := by
    intro R hR p hp
    obtain ⟨mem, u, hu, w, hw, close⟩ := memSt R hR
    obtain ⟨sf, b, near⟩ := ptime_relPlaq (s := s) (hS R mem).1 (hS R mem).2 hw hp
    have n := abs_le.1 near
    have cl := abs_le.1 close
    have win := (mem_deepTimes.1 hu).1
    refine memPl p sf b ?_
    rw [hV, Finset.mem_Ico]
    omega
  have hU : ∀ R ∈ St, ∀ p ∈ relBig N₀ R (Groups.plaqs a), p.1 ∈ (∅ : Finset (Cell 2)) := by
    intro R hR p hp
    obtain ⟨mem, u, hu, w, hw, close⟩ := memSt R hR
    obtain ⟨m, load, g⟩ := hp
    have cl := (mem_deepTimes.1 hu).2
    have one := abs_le.1 (abs_tm_linked (s := s) (hS R mem).1 (hS R mem).2 hw m)
    have two := abs_le.1 close
    exact absurd g (cl.quiet p.1 p.2 load (abs_le.2 (by omega)))
  have reach := sum_relevance_reach (rm := rm) (N₀ := N₀) (b := a) (S := St) hc
    h.column (fun R hR ↦ (hS R (memSt R hR).1).1) Pl hP (B := max 108 (2 * E))
    (fun u ↦ by
      rcases le_or_gt (Groups.plaqs a u) 108 with c | c
      · exact c.trans (le_max_left _ _)
      · exact (load_le h window len c).trans (le_max_right _ _)) ∅ hU
  rw [sum_empty, mul_zero, add_zero] at reach
  have third : ∑ R ∈ St, Real.exp (-(c / 4) * R.card) * nR rm N₀ a R ≤
      Real.exp (-(c / 4)) * (2 * (2 * rm + 5) ^ 2 * (12 * ℓ)) := by
    refine reach.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Pl_le) (by positivity)
  refine (first.trans second).trans ((mul_le_mul_of_nonneg_left third (by positivity)).trans
    (le_of_eq ?_))
  ring

variable (room : 7 ≤ r) (load : 27 ≤ N₀) (big : 4 * Real.sqrt N₀ + 10 < r)
include room load big

/-- **Most of the weight sits on decorations whose blocks are short and small**, if the field has
little excess in every window.  The loss is exponentially small in the window. -/
theorem exists_allowed_cuts {q : Finset (Cell 2) → ℝ} {X : ℕ} (hN : 108 ≤ N₀) (hc : 20 ≤ c)
    (hj : Front r N₀ s j y σ a) (hk : Front r N₀ s k z σ' a) (le : j + ℓ ≤ k)
    (hS : ∀ R ∈ S, FootLinked R ∧ R.Nonempty ∧ R.card ≤ N₀ ∧
      ∀ w ∈ R, j + r < tm s w ∧ tm s w < k - r)
    (hn : ∀ R ∈ S, 0 < nR rm N₀ a R) (hq : ∀ R ∈ S, 0 ≤ q R)
    (hqx : ∀ R ∈ S, q R ≤ 2 * (Real.exp (-(c / 2) * R.card) * nR rm N₀ a R) *
      Real.exp (2 * (Real.exp (-(c / 2) * R.card) * nR rm N₀ a R)))
    (window : ∀ t, wexc s a t ℓ ≤ E) (hD₀ : D₀ = r + 2 * N₀ + 2 * rm + 4)
    (hX : X = (2 * D₀ + 1) * (3 * E) + (2 * D₀ + 10) * (72 * E))
    (reach : D₀ + 8 * E + 4 ≤ ℓ) (len : 2 * (X + 1) ≤ ℓ) (seven : 7 ≤ ℓ)
    (cold : 48 * Real.exp (8 * D₀) * Real.exp (-(c / 4)) * (2 * rm + 5) ^ 2 + 1 ≤
      c / (8 * (2 * r + 1))) :
    ∃ G ⊆ S.powerset,
      (1 - (k - j : ℤ) * Real.exp (-ℓ)) * ∏ R ∈ S, (1 + q R) ≤ ∑ D ∈ G, ∏ R ∈ D, q R ∧
        ∀ D ∈ G, ∃ l, IsCut r N₀ s j k y z a D l ∧ ∀ p ∈ l, p.1.n ≤ ℓ ∧ p.1.exc ≤ E ∧
          ((∑ R ∈ p.2, R.card : ℕ) : ℝ) ≤ ℓ / (2 * (2 * r + 1)) + N₀ * (Real.exp (5 * N₀) *
            (2 * (2 * rm + 5) ^ 2 * (2 * (3 * E + X * (4 * N₀ + 4 * rm + 7))) +
              98 * (72 * E))) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ℓ / (2 * (2 * r + 1)) := ⟨_, rfl⟩
  have near := hk.toGood.near
  have rD : r ≤ D₀ := by omega
  have many : ∀ t, ℓ ≤ (deepTimes D₀ N₀ ℓ s a t).card + 1 + X := by
    intro t
    obtain ⟨C, inC, clC, card⟩ := card_clear_window (r := D₀) near hN t window reach seven
    have sub : C ⊆ deepTimes D₀ N₀ ℓ s a t := fun u hu ↦
      mem_deepTimes.2 ⟨inC u hu, clC u hu⟩
    have le' := card_le_card sub
    have card' : ℓ ≤ C.card + 1 + X := by
      have e : ((C.card + 1 + X : ℕ) : ℤ) =
          C.card + 1 + (2 * D₀ + 1) * (3 * E) + (2 * D₀ + 10) * (72 * E) := by
        rw [hX]
        push_cast
        ring
      rw [← e] at card
      exact_mod_cast card
    omega
  have half : ∀ t, m * (2 * r + 1) ≤ (deepTimes D₀ N₀ ℓ s a t).card := by
    intro t
    have := many t
    have h2 : ℓ ≤ 2 * (deepTimes D₀ N₀ ℓ s a t).card := by omega
    have h2' : (ℓ : ℝ) ≤ 2 * (deepTimes D₀ N₀ ℓ s a t).card := by exact_mod_cast h2
    have e : m * (2 * r + 1) = ℓ / 2 := by
      rw [hm]
      have : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    linarith
  refine ⟨S.powerset.filter fun D ↦ ∀ t ∈ Icc j (k - ℓ),
    ∑ R ∈ D, cov r s (deepTimes D₀ N₀ ℓ s a t) R < m, filter_subset _ _, ?_, fun D hD ↦ ?_⟩
  · have union := le_sum_forall_small (Icc j (k - ℓ))
      (fun t ↦ cov r s (deepTimes D₀ N₀ ℓ s a t)) (fun _ ↦ m) hq
      (fun t _ R _ ↦ cov_nonneg _ R) (show (0 : ℝ) ≤ c / 4 by linarith)
    refine le_trans (mul_le_mul_of_nonneg_right ?_
      (prod_nonneg fun R hR ↦ add_nonneg zero_le_one (hq R hR))) union
    refine sub_le_sub_left ?_ 1
    have each : ∀ t ∈ Icc j (k - ℓ), Real.exp (∑ R ∈ S,
        q R * (Real.exp (c / 4 * cov r s (deepTimes D₀ N₀ ℓ s a t) R) - 1) - c / 4 * m) ≤
          Real.exp (-ℓ) := by
      intro t _
      refine Real.exp_le_exp.2 ?_
      have tilt := sum_tilt_deep (t := t) (r := r) (rm := rm) (N₀ := N₀) (D₀ := D₀)
        (E := E) (ℓ := ℓ) (S := S) (q := q) near hc window seven (by omega) (by omega)
        (by omega) (fun R hR ↦ ⟨(hS R hR).1, (hS R hR).2.2.1⟩) hqx hq
      have e : c / 4 * m = c / (8 * (2 * r + 1)) * ℓ := by
        rw [hm]
        have : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
        field_simp
        ring
      have scaled := mul_le_mul_of_nonneg_right cold (Nat.cast_nonneg (α := ℝ) ℓ)
      rw [add_mul, one_mul] at scaled
      linarith
    refine (sum_le_sum each).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have : (Icc j (k - ℓ)).card ≤ (k - j).toNat := by
      rw [Int.card_Icc]
      omega
    have e : (((k - j).toNat : ℤ) : ℝ) = ((k - j : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    rw [← e]
    exact_mod_cast this
  obtain ⟨sub, sparse⟩ := mem_filter.1 hD
  rw [mem_powerset] at sub
  obtain ⟨l, cut⟩ := exists_cut room load big hk (k - j).toNat j y σ D hj (by omega)
    fun R hR ↦ hS R (sub hR)
  have short : ∀ p ∈ l, p.1.n ≤ ℓ := by
    refine cut.short ℓ fun t t1 t2 ↦ ?_
    have mem : t ∈ Icc j (k - ℓ) := Finset.mem_Icc.2 ⟨t1, by omega⟩
    obtain ⟨u, hu, cl⟩ := exists_clear_of_cov (D := D) (deepTimes D₀ N₀ ℓ s a t)
      (fun u hu ↦ clear_mono (mem_deepTimes.1 hu).2 rD)
      (lt_of_lt_of_le (mul_lt_mul_of_pos_right (sparse t mem) (by positivity)) (half t))
    have := (mem_deepTimes.1 hu).1
    exact ⟨u, this.1, this.2, cl⟩
  refine ⟨l, cut, fun p hp ↦ ?_⟩
  obtain ⟨τ', f⟩ := front_cutL hj room load big
  obtain ⟨t, t1, t2, exc, w, tw, sets⟩ := block_in_word room load big l j y τ' _ f p hp
  have n := short p hp
  have time := cut.time
  refine ⟨n, ?_, ?_⟩
  · rw [exc, cut.field]
    refine (wexc_cutL_le hk room load t p.1.n).trans (le_trans ?_ (window t))
    unfold wexc
    exact sum_le_sum_of_subset_of_nonneg (range_mono n) fun i _ _ ↦ texc_nonneg near _
  obtain ⟨t', ht'⟩ : ∃ t' : ℤ, t' = min t (k - ℓ) := ⟨_, rfl⟩
  have mem' : t' ∈ Icc j (k - ℓ) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  obtain ⟨I, hI⟩ : ∃ I : Finset (Finset (Cell 2)), I = p.2.image fun R ↦ R.image fun x ↦ x + w :=
    ⟨_, rfl⟩
  have ID : I ⊆ D := by
    intro R hR
    rw [hI] at hR
    obtain ⟨R₀, m₀, rfl⟩ := mem_image.1 hR
    rw [← cut.deco]
    exact sets R₀ m₀
  have inside : ∀ R ∈ I, ∀ v ∈ R, t' < tm s v ∧ tm s v < t' + ℓ := by
    intro R hR v hv
    rw [hI] at hR
    obtain ⟨R₀, m₀, rfl⟩ := mem_image.1 hR
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    have := (cut.fine p hp R₀ m₀).2.2 x hx
    rw [tw]
    omega
  have total : ∑ R ∈ p.2, R.card = ∑ R ∈ I, R.card := by
    have inj : Function.Injective fun R : Finset (Cell 2) ↦ R.image fun x ↦ x + w :=
      image_injective (add_left_injective w)
    rw [hI, sum_image (inj.injOn (s := ↑p.2))]
    exact sum_congr rfl fun R _ ↦ (card_image_of_injective _ (add_left_injective w)).symm
  rw [total, ← hm]
  obtain ⟨C, hC⟩ : ∃ C, C = deepTimes D₀ N₀ ℓ s a t' := ⟨_, rfl⟩
  have split := sum_filter_add_sum_filter_not I
    (fun R ↦ ∃ u ∈ C, ∃ v ∈ R, |tm s v - u| ≤ r) fun R ↦ ((R.card : ℕ) : ℝ)
  rw [Nat.cast_sum, ← split]
  have reached : ∑ R ∈ I.filter (fun R ↦ ∃ u ∈ C, ∃ v ∈ R, |tm s v - u| ≤ r), (R.card : ℝ) ≤
      m := by
    have e : ∑ R ∈ I.filter (fun R ↦ ∃ u ∈ C, ∃ v ∈ R, |tm s v - u| ≤ r), (R.card : ℝ) =
        ∑ R ∈ I, cov r s C R := by
      rw [sum_filter]
      refine sum_congr rfl fun R _ ↦ ?_
      unfold cov
      split_ifs <;> rfl
    rw [e, hC]
    exact (sum_le_sum_of_subset_of_nonneg ID fun R _ _ ↦ cov_nonneg _ R).trans
      (sparse t' mem').le
  refine add_le_add reached ?_
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Ioo t' (t' + ℓ) \ C := ⟨_, rfl⟩
  have Zcard : Z.card ≤ X := by
    have sub' : C ⊆ Ioo t' (t' + ℓ) := by
      rw [hC]
      exact filter_subset _ _
    have := many t'
    rw [← hC] at this
    rw [hZ, card_sdiff_of_subset sub', Int.card_Ioo]
    omega
  obtain ⟨F, hF⟩ : ∃ F, F = I.filter (fun R ↦ ¬∃ u ∈ C, ∃ v ∈ R, |tm s v - u| ≤ r) :=
    ⟨_, rfl⟩
  rw [← hF]
  have few := card_reach (rm := rm) (N₀ := N₀) (S := F) (E := E) (ℓ := ℓ) near hN t' window
    seven (by omega) (by omega) Z (fun v hv ↦ by
      rw [hZ, mem_sdiff, mem_Ioo] at hv
      exact hv.1) fun R hR ↦ by
    rw [hF, mem_filter] at hR
    obtain ⟨mI, no⟩ := hR
    have mS := sub (ID mI)
    obtain ⟨linked, ⟨v, hv⟩, card, -⟩ := hS R mS
    refine ⟨linked, card, hn R mS, v, hv, ?_⟩
    rw [hZ, mem_sdiff, mem_Ioo]
    refine ⟨inside R mI v hv, fun h ↦ no ⟨_, h, v, hv, ?_⟩⟩
    rw [sub_self, abs_zero]
    exact Nat.cast_nonneg _
  have sizes : ∑ R ∈ F, (R.card : ℝ) ≤ N₀ * F.card := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun R hR ↦ ?_
    rw [hF, mem_filter] at hR
    exact_mod_cast (hS R (sub (ID hR.1))).2.2.1
  refine sizes.trans (mul_le_mul_of_nonneg_left (few.trans ?_) (Nat.cast_nonneg _))
  have Zr : (Z.card : ℝ) ≤ X := by exact_mod_cast Zcard
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    le_rfl) (Real.exp_pos _).le
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right Zr (by positivity))) zero_le_two

end ColdIsing.Stepped
