/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Excess

/-!
# The displacement over a stretch of times

The position of the field at a time is measured by the total height of the columns of that time.
It changes from one time to the next by at most the number of plaquettes over the faces between
them.  So between two straight times the path moves by at most twice the excess plus three times
the duration (lemma L7 of `DESIGN-P7.md`).
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose

variable {s : ℤ} {σ : ℤ → ℤ} {a : Cell 2 → Col}

/-- The cell of the time `t` with the second coordinate `m`. -/
def tcell (s t m : ℤ) : Cell 2 := ![t + s + m, m]

theorem tm_tcell (t m : ℤ) : tm s (tcell s t m) = t := by
  simp only [tcell, tm, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem sm_tcell (t m : ℤ) : sm (tcell s t m) = t + s + 2 * m + 1 := by
  simp only [sm, tcell, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem tcell_injective (t : ℤ) : Function.Injective (tcell s t) := fun p q e ↦ by
  have := congrFun e 1
  simpa [tcell] using this

theorem tcell_succ (t m : ℤ) : tcell s t m + dir 0 = tcell s (t + 1) m := by
  unfold tcell
  rw [add_dir_zero]
  congr 1
  ring

/-- The term of the position of the time `t` at `m`. -/
noncomputable def hterm (s : ℤ) (a : Cell 2 → Col) (t m : ℤ) : ℤ :=
  height (a (tcell s t m)) - if m < 0 then 1 else 0

/-- The position of the field at the time `t`. -/
noncomputable def pos (s : ℤ) (a : Cell 2 → Col) (t : ℤ) : ℤ := ∑ᶠ m, hterm s a t m

theorem finite_hterm (h : NearPath s σ a) (t : ℤ) : (Function.support (hterm s a t)).Finite := by
  have f : (tcell s t ⁻¹' {x | a x ≠ diag s σ x}).Finite :=
    h.finite.preimage (tcell_injective t).injOn
  refine (f.union (Set.finite_Icc (-(|σ t| + |t| + |s| + 2))
    (|σ t| + |t| + |s| + 2))).subset fun m hm ↦ ?_
  by_contra out
  rw [Set.mem_union, not_or] at out
  obtain ⟨o1, o2⟩ := out
  have e : a (tcell s t m) = diag s σ (tcell s t m) := not_not.1 o1
  refine hm ?_
  have b₁ := abs_le.1 (le_refl |σ t|)
  have b₂ := abs_le.1 (le_refl |t|)
  have b₃ := abs_le.1 (le_refl |s|)
  have n₁ := abs_nonneg (σ t)
  have n₂ := abs_nonneg t
  have n₃ := abs_nonneg s
  rw [Set.mem_Icc] at o2
  unfold hterm
  rw [e]
  change height (flat (diagH s σ (tcell s t m))) - _ = 0
  rw [height_flat]
  unfold diagH
  rw [tm_tcell, sm_tcell]
  split_ifs <;> omega

/-- The heights of two columns differ by at most the number of heights where they differ. -/
theorem abs_height_sub_le {b c : Col} (hb : IsColumn b) (hc : IsColumn c) :
    |height b - height c| ≤ ({z | b z ≠ c z}.ncard : ℤ) := by
  have fb := finite_support hb
  have fc := finite_support hc
  have fg := finite_gaps hb hc
  have e : height b - height c = ∑ z ∈ fg.toFinset, (b z - c z) := by
    unfold height mass
    rw [← finsum_sub_distrib fb fc]
    rw [← finsum_mem_eq_finite_toFinset_sum _ fg, finsum_mem_def]
    refine finsum_congr fun z ↦ ?_
    by_cases hz : b z = c z
    · rw [Set.indicator_of_notMem (show z ∉ {z | b z ≠ c z} from not_not.2 hz)]
      simp only [Pi.sub_apply]
      omega
    · rw [Set.indicator_of_mem (show z ∈ {z | b z ≠ c z} from hz)]
      simp only [Pi.sub_apply]
      omega
  rw [e, Set.ncard_eq_toFinset_card _ fg, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
  rw [Nat.cast_one, abs_le]
  rcases hb.zero_or_one z with e | e <;> rcases hc.zero_or_one z with f | f <;>
    rw [e, f] <;> omega

/-- **The position changes by at most the excess plus one.** -/
theorem abs_pos_succ_sub_le (h : NearPath s σ a) (t : ℤ) :
    |pos s a (t + 1) - pos s a t| ≤ texc s a t + 1 := by
  have f0 := finite_hterm h t
  have f1 := finite_hterm h (t + 1)
  obtain ⟨S, hS⟩ : ∃ S : Finset ℤ, S = f0.toFinset ∪ f1.toFinset ∪
      (f0.toFinset ∪ f1.toFinset) := ⟨_, rfl⟩
  have e0 : pos s a t = ∑ m ∈ S, hterm s a t m := by
    refine finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_
    rw [hS, Finset.mem_coe]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (f0.mem_toFinset.2 hm))
  have e1 : pos s a (t + 1) = ∑ m ∈ S, hterm s a (t + 1) m := by
    refine finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_
    rw [hS, Finset.mem_coe]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (f1.mem_toFinset.2 hm))
  have one : ∀ m, |hterm s a (t + 1) m - hterm s a t m| ≤
      pexc a (.face (tcell s t m) 0) := by
    intro m
    unfold hterm
    rw [sub_sub_sub_cancel_right, abs_sub_comm, pexc_face, over_face, tcell_succ]
    exact abs_height_sub_le (h.column _) (h.column _)
  obtain ⟨T, hT⟩ : ∃ T : Finset ℤ, T = S.filter fun m ↦ Piece.face (tcell s t m) 0 ∈ bad a :=
    ⟨_, rfl⟩
  have zero : ∀ m ∈ S, m ∉ T → pexc a (.face (tcell s t m) 0) = 0 := by
    intro m hm nm
    have nb : Piece.face (tcell s t m) 0 ∉ bad a := fun c ↦
      nm (hT ▸ Finset.mem_filter.2 ⟨hm, c⟩)
    rw [pexc, over_of_notMem nb, sub_self]
  have inj : Set.InjOn (fun m ↦ Piece.face (tcell s t m) 0) ↑T := by
    intro p _ q _ e
    exact tcell_injective t (Piece.face.inj e).1
  have bound := sum_le_texc h t (T := T.image fun m ↦ Piece.face (tcell s t m) 0) fun p hp ↦ by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hp
    rw [hT, Finset.mem_filter] at hm
    exact ⟨hm.2, by rw [ptime_zero, tm_tcell]⟩
  rw [Finset.sum_image inj] at bound
  rw [e0, e1, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ ↦ one m).trans ?_)
  rwa [← Finset.sum_subset (hT ▸ Finset.filter_subset _ _) zero]

/-- At a straight time the position is that of the path. -/
theorem pos_of_atTime {t u : ℤ} (hu : AtTime s a t u) : 2 * pos s a t = u - t - s := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, u - t - s = 2 * k := by
    have := hu.1
    exact ⟨(u - t - s) / 2, by omega⟩
  have val : ∀ m, hterm s a t m = (if m < k then 1 else 0) - if m < 0 then 1 else 0 := by
    intro m
    unfold hterm
    rw [hu.2 _ (tm_tcell t m), height_flat, sm_tcell]
    congr 1
    split_ifs <;> omega
  have main : pos s a t = k := by
    unfold pos
    rw [finsum_congr val]
    rcases le_total 0 k with k0 | k0
    · have e : (fun m : ℤ ↦ (if m < k then (1 : ℤ) else 0) - if m < 0 then 1 else 0) =
          fun m ↦ if m ∈ Finset.Ico 0 k then 1 else 0 := by
        funext m
        simp only [Finset.mem_Ico]
        split_ifs <;> omega
      rw [e, finsum_eq_sum_of_support_subset (s := Finset.Ico 0 k) _ fun m hm ↦ by
        by_contra c
        exact hm (if_neg (by simpa using c)),
        Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, Int.card_Ico, nsmul_eq_mul,
        mul_one]
      omega
    · have e : (fun m : ℤ ↦ (if m < k then (1 : ℤ) else 0) - if m < 0 then 1 else 0) =
          fun m ↦ if m ∈ Finset.Ico k 0 then -1 else 0 := by
        funext m
        simp only [Finset.mem_Ico]
        split_ifs <;> omega
      rw [e, finsum_eq_sum_of_support_subset (s := Finset.Ico k 0) _ fun m hm ↦ by
        by_contra c
        exact hm (if_neg (by simpa using c)),
        Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
      omega
  omega

/-- The excess of the `n` times from `j` on. -/
noncomputable def wexc (s : ℤ) (a : Cell 2 → Col) (j : ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, texc s a (j + i)

theorem wexc_nonneg (h : NearPath s σ a) (j : ℤ) (n : ℕ) : 0 ≤ wexc s a j n :=
  Finset.sum_nonneg fun _ _ ↦ texc_nonneg h _

theorem wexc_succ (j : ℤ) (n : ℕ) : wexc s a j (n + 1) = wexc s a j n + texc s a (j + n) :=
  Finset.sum_range_succ _ _

theorem abs_pos_sub_le (h : NearPath s σ a) (j : ℤ) (n : ℕ) :
    |pos s a (j + n) - pos s a j| ≤ wexc s a j n + n := by
  induction n with
  | zero => simp [wexc]
  | succ n ih =>
    have st := abs_pos_succ_sub_le h (j + n)
    rw [show j + (n : ℤ) + 1 = j + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at st
    rw [wexc_succ]
    rw [abs_le] at ih st ⊢
    push_cast at st ⊢
    omega

/-- **L7, the displacement.** -/
theorem abs_sub_le_wexc (h : NearPath s σ a) {j u v : ℤ} {n : ℕ} (hu : AtTime s a j u)
    (hv : AtTime s a (j + n) v) : |v - u| ≤ 2 * wexc s a j n + 3 * n := by
  have pu := pos_of_atTime hu
  have pv := pos_of_atTime hv
  have := abs_pos_sub_le h j n
  rw [abs_le] at this ⊢
  omega

end ColdIsing.Stepped
