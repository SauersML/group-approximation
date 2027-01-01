/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Windows

/-!
# The blocks of the good cuts are small (P7 L13)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

variable {s j k y z : ℤ} {σ σ' : ℤ → ℤ} {a : Cell 2 → Col} {r N₀ ℓ E : ℕ}
  {S : Finset (Finset (Cell 2))}

variable (room : 7 ≤ r) (load : 27 ≤ N₀) (big : 4 * Real.sqrt N₀ + 10 < r)
include room load big

/-- Every block of a word sits in it at some time, with its excess and its decorations. -/
theorem block_in_word (l : List (Block r N₀ s × Finset (Finset (Cell 2)))) :
    ∀ (T Y : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col), Front r N₀ s T Y σ a → ∀ p ∈ l,
      ∃ t : ℤ, T ≤ t ∧ t + p.1.n ≤ T + chainTime (l.map Prod.fst) ∧
        p.1.exc = wexc s (chain T Y a (l.map Prod.fst)) t p.1.n ∧
        ∃ w : Cell 2, (∀ x : Cell 2, tm s (x + w) = tm s x + t) ∧
          ∀ R ∈ p.2, R.image (fun x ↦ x + w) ∈ wordSet T Y l := by
  induction l with
  | nil => exact fun _ _ _ _ _ p hp ↦ absurd hp List.not_mem_nil
  | cons q l ih =>
    intro T Y σ a h p hp
    obtain ⟨σ', f⟩ := front_attach room load big h q.1
    have n0 : (0 : ℤ) ≤ q.1.n := Nat.cast_nonneg _
    have nonneg : 0 ≤ chainTime (l.map Prod.fst) :=
      List.sum_nonneg fun v hv ↦ by
        obtain ⟨B, -, rfl⟩ := List.mem_map.1 hv
        exact Nat.cast_nonneg _
    have time : chainTime ((q :: l).map Prod.fst) = q.1.n + chainTime (l.map Prod.fst) := by
      rw [List.map_cons, chainTime_cons]
    have step : chain T Y a ((q :: l).map Prod.fst) =
        chain (T + q.1.n) (Y - q.1.u + q.1.v) (attach T Y a q.1) (l.map Prod.fst) := rfl
    rcases List.mem_cons.1 hp with rfl | hp
    · obtain ⟨e1, -⟩ := place_spec h.at_time.1 p.1.at_start.1
      refine ⟨T, le_rfl, by omega, ?_, place T Y p.1.u, fun x ↦ ?_, fun R hR ↦ ?_⟩
      · unfold Block.exc wexc
        refine sum_congr rfl fun i hi ↦ ?_
        rw [mem_range] at hi
        rw [step, texc_chain_lt room load big _ _ _ _ _ f _ (by omega),
          texc_attach room load h p.1, if_neg (by omega), add_sub_cancel_left]
      · unfold tm
        simp only [Pi.add_apply]
        omega
      · exact mem_union_left _ (mem_image_of_mem _ hR)
    · obtain ⟨t, t1, t2, exc, w, tw, sets⟩ := ih _ _ _ _ f p hp
      exact ⟨t, by omega, by omega, by rw [step]; exact exc, w, tw,
        fun R hR ↦ mem_union_right _ (sets R hR)⟩

omit room load big in
/-- Cutting a field does not increase the excess of a window. -/
theorem wexc_cutL_le (hk : Front r N₀ s k z σ a) (room : 7 ≤ r) (load : 27 ≤ N₀) (t : ℤ)
    (n : ℕ) : wexc s (cutL s k z a) t n ≤ wexc s a t n := by
  unfold wexc
  refine sum_le_sum fun i _ ↦ ?_
  rw [texc_cutL hk room load]
  split_ifs
  exacts [le_rfl, texc_nonneg hk.toGood.near _]

/-- **Most of the weight sits on decorations whose blocks are short and small**, if the field has
little excess in every window. -/
theorem exists_small_cuts {q : Finset (Cell 2) → ℝ} {τ : ℝ} (hN : 108 ≤ N₀)
    (hj : Front r N₀ s j y σ a) (hk : Front r N₀ s k z σ' a) (le : j + ℓ ≤ k)
    (hS : ∀ R ∈ S, FootLinked R ∧ R.Nonempty ∧ R.card ≤ N₀ ∧
      ∀ w ∈ R, j + r < tm s w ∧ tm s w < k - r)
    (hq : ∀ R ∈ S, 0 ≤ q R) (hτ : 0 ≤ τ) (window : ∀ t, wexc s a t ℓ ≤ E)
    (reach : r + 8 * E + 4 ≤ ℓ) (len : 2 * ((2 * r + 1) * (3 * E) + (2 * r + 10) * (72 * E) + 1) ≤ ℓ)
    (seven : 7 ≤ ℓ) :
    ∃ G ⊆ S.powerset,
      (1 - ∑ t ∈ Icc j (k - ℓ), Real.exp (∑ R ∈ S,
            q R * (Real.exp (τ * near_size r ℓ s t R) - 1) -
              τ * (ℓ / (2 * (2 * r + 1))))) * ∏ R ∈ S, (1 + q R) ≤
          ∑ D ∈ G, ∏ R ∈ D, q R ∧
        ∀ D ∈ G, ∃ l, IsCut r N₀ s j k y z a D l ∧ ∀ p ∈ l, p.1.n ≤ ℓ ∧ p.1.exc ≤ E ∧
          ((∑ R ∈ p.2, R.card : ℕ) : ℝ) < ℓ / (2 * (2 * r + 1)) := by
  have typical : ∀ t ∈ Icc j (k - ℓ), ∃ C : Finset ℤ, (∀ u ∈ C, t < u ∧ u < t + ℓ) ∧
      (∀ u ∈ C, Clear r N₀ s a ∅ u) ∧
        (ℓ : ℝ) / (2 * (2 * r + 1)) * (2 * r + 1) ≤ C.card := by
    intro t _
    obtain ⟨C, inC, clC, many⟩ := card_clear_window hk.toGood.near hN t window reach seven
    refine ⟨C, inC, clC, ?_⟩
    have half : ℓ ≤ 2 * C.card := by
      have l2 : (2 : ℤ) * ((2 * r + 1) * (3 * E) + (2 * r + 10) * (72 * E) + 1) ≤ ℓ := by
        exact_mod_cast len
      omega
    have half' : (ℓ : ℝ) ≤ 2 * C.card := by exact_mod_cast half
    have pos : (0 : ℝ) < 2 * r + 1 := by positivity
    have e : (ℓ : ℝ) / (2 * (2 * r + 1)) * (2 * r + 1) = ℓ / 2 := by
      field_simp
    linarith
  obtain ⟨G, sub, weight, cuts⟩ := exists_good_cuts (ℓ := ℓ) (m := ℓ / (2 * (2 * r + 1)))
    room load big hj hk (by omega) hS hq hτ typical
  refine ⟨G, sub, weight, fun D hD ↦ ?_⟩
  · obtain ⟨sparse, l, cut, short⟩ := cuts D hD
    refine ⟨l, cut, fun p hp ↦ ?_⟩
    obtain ⟨τ', f⟩ := front_cutL hj room load big
    obtain ⟨t, t1, t2, exc, w, tw, sets⟩ := block_in_word room load big l j y τ' _ f p hp
    have n := short p hp
    have time := cut.time
    refine ⟨n, ?_, ?_⟩
    · rw [exc, cut.field]
      refine (wexc_cutL_le hk room load t p.1.n).trans (le_trans ?_ (window t))
      unfold wexc
      exact sum_le_sum_of_subset_of_nonneg (range_mono n) fun i _ _ ↦ texc_nonneg hk.toGood.near _
    · obtain ⟨t', ht'⟩ : ∃ t' : ℤ, t' = min t (k - ℓ) := ⟨_, rfl⟩
      have mem' : t' ∈ Icc j (k - ℓ) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      refine lt_of_le_of_lt ?_ (sparse t' mem')
      have inj : Function.Injective fun R : Finset (Cell 2) ↦ R.image fun x ↦ x + w :=
        image_injective (add_left_injective w)
      have size : ∀ R ∈ p.2, ((R.card : ℕ) : ℝ) =
          near_size r ℓ s t' (R.image fun x ↦ x + w) := by
        intro R hR
        obtain ⟨⟨v, hv⟩, -, ins⟩ := cut.fine p hp R hR
        have iv := ins v hv
        have near : ∃ u ∈ R.image (fun x ↦ x + w), t' - r ≤ tm s u ∧ tm s u ≤ t' + ℓ + r := by
          refine ⟨v + w, mem_image_of_mem _ hv, ?_⟩
          rw [tw]
          omega
        unfold near_size
        rw [if_pos near, card_image_of_injective _ (add_left_injective w)]
      rw [Nat.cast_sum, sum_congr rfl size,
        ← sum_image (f := fun R ↦ near_size r ℓ s t' R) (inj.injOn (s := ↑p.2))]
      refine sum_le_sum_of_subset_of_nonneg (fun R hR ↦ ?_) fun R _ _ ↦ near_size_nonneg R
      obtain ⟨R₀, m, rfl⟩ := mem_image.1 hR
      rw [← cut.deco]
      exact sets R₀ m

end ColdIsing.Stepped
