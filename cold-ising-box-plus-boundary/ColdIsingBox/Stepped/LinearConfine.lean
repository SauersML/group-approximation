/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Box
public import ColdIsingBox.Stepped.ShortPath
public import ColdIsingBox.Stepped.BlockCounts

/-!
# A block is confined, linearly in its excess
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s : ℤ} {r N₀ : ℕ} {B : Block r N₀ s}

theorem Block.sum_texc_wide (B : Block r N₀ s) (k : ℕ) :
    ∑ t ∈ Ico (-(k : ℤ)) (B.n + k), (texc s B.b t + 1) = B.exc + B.n + 2 * k := by
  have e : B.exc = ∑ t ∈ Ico (0 : ℤ) B.n, texc s B.b t := by
    unfold Block.exc
    refine sum_bij (fun (i : ℕ) _ ↦ (i : ℤ)) (fun i hi ↦ ?_) (fun i _ j _ e ↦ ?_)
      (fun t ht ↦ ?_) fun i _ ↦ rfl
    · rw [mem_range] at hi
      rw [mem_Ico]
      omega
    · omega
    · rw [mem_Ico] at ht
      exact ⟨t.toNat, mem_range.2 (by omega), by omega⟩
  have wide : ∑ t ∈ Ico (-(k : ℤ)) (B.n + k), texc s B.b t = B.exc := by
    rw [e]
    refine (sum_subset (fun t ht ↦ ?_) fun t _ out ↦ B.straight t ?_).symm
    · rw [mem_Ico] at ht ⊢
      omega
    · rw [mem_Ico] at out
      omega
  rw [sum_add_distrib, wide, sum_const, Int.card_Ico, nsmul_eq_mul, mul_one]
  omega

/-- **A block is confined**, linearly. -/
theorem block_confined_linear (B : Block r N₀ s) (E : ℕ) (hE : B.exc + B.n ≤ E) :
    ∀ c ∈ family B.b, ∀ x, Groups.plaqs c x ≠ 0 → ∃ u₀, Groups.plaqs (rest B.b) u₀ ≠ 0 ∧
      Groups.gap x u₀ ≤ 80 * E + 900 := by
  intro c hc x hx
  have P : Facts 2 := facts_of_two_le le_rfl
  have fw := B.good.few
  have h := B.good.near
  have ha : IsConfig (diagH s B.σ) B.b := ⟨B.good.near.column, B.good.near.finite⟩
  have small : ∑ w ∈ finWalls B.b, w.ncard ≤ E := by
    have := (card_finite_walls_le B).trans hE
    exact_mod_cast this
  have one : ∀ w ∈ finWalls B.b, 1 ≤ w.ncard := by
    intro w hw
    rw [P.mem_finWalls fw] at hw
    exact (Set.ncard_pos hw.2).2 (P.nonempty hw.1)
  have walls : (finWalls B.b).card ≤ E := by
    rw [card_eq_sum_ones]
    exact (sum_le_sum one).trans small
  have card : (family B.b).card ≤ E := by
    unfold family
    exact card_image_le.trans walls
  have part : ∀ d ∈ family B.b, ∃ w ∈ finWalls B.b, d = single B.b w ∧ bad d = w ∧
      w.Finite ∧ w ⊆ bad B.b := by
    intro d hd
    unfold family at hd
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hd
    have hw' := (P.mem_finWalls fw).1 hw
    exact ⟨w, hw, rfl, P.bad_single ha hw'.1 hw'.2, hw'.2, P.subset hw'.1⟩
  have sizes : ∑ d ∈ family B.b, ((bad d).ncard + 2) ≤ 3 * E := by
    rw [sum_add_distrib, sum_const, smul_eq_mul]
    have le : ∑ d ∈ family B.b, (bad d).ncard ≤ E := by
      have e : family B.b = (finWalls B.b).image (single B.b) := rfl
      rw [e]
      refine (sum_image_le_of_nonneg fun _ _ ↦ Nat.zero_le _).trans (le_trans ?_ small)
      refine sum_le_sum fun w hw ↦ ?_
      have hw' := (P.mem_finWalls fw).1 hw
      rw [P.bad_single ha hw'.1 hw'.2]
    omega
  have n₀ : rest B.b ∈ insert (rest B.b) (family B.b) := mem_insert_self _ _
  have sub : (insert (rest B.b) (family B.b)).erase (rest B.b) ⊆ family B.b := by
    intro d hd
    obtain ⟨ne, hd⟩ := mem_erase.1 hd
    exact (mem_insert.1 hd).resolve_left ne
  have load : ∀ u, Groups.load Groups.plaqs (insert (rest B.b) (family B.b)) u =
      Groups.plaqs B.b u := fun u ↦ load_config ha fw u
  by_cases same : c = rest B.b
  · exact ⟨x, same ▸ hx, by rw [Groups.gap_self]; exact Nat.zero_le _⟩
  obtain ⟨u₀, n0, Q, subQ, f, g, loaded, tf, tg, bound⟩ := near_along (n := Groups.plaqs)
    (B := insert (rest B.b) (family B.b)) (b₀ := rest B.b)
    (fun d ↦ (bad d).ncard + 2) (fun d hd ne u u' hu hu' ↦ by
      have hd' := (mem_insert.1 hd).resolve_left ne
      obtain ⟨w, -, -, e, fin, -⟩ := part d hd'
      exact gap_le_of_standard ((isFamily_family P ha fw).standard d hd') (e.symm ▸ fin) hu hu')
    (mem_insert_of_mem hc) same (reach_of_isStd B.good.group n₀ (mem_insert_of_mem hc)) hx
  -- the cells of finite walls are near the times of the block
  have times : ∀ d ∈ Q, ∀ u, Groups.plaqs d u ≠ 0 → -3 ≤ tm s u ∧ tm s u ≤ B.n + 3 := by
    intro d hd u hu
    obtain ⟨w, hw, -, e, -, -⟩ := part d (sub (subQ hd))
    obtain ⟨q, -, qb, near'⟩ := Set.nonempty_of_ncard_ne_zero hu
    have qw : q.under ∈ w := e ▸ qb
    have hw' := (P.mem_finWalls fw).1 hw
    have qa : q.under ∈ bad B.b := P.subset hw'.1 qw
    have t0 : 0 ≤ ptime s q.under ∧ ptime s q.under < B.n := by
      by_contra out
      refine infinite_of_straight fw h hw'.1 qw (B.straight _ ?_) hw'.2
      omega
    have t := ptime_near (s := s) near'
    omega
  have cells : ∀ φ : (Cell 2 → Col) → Cell 2, (∀ d ∈ Q, Groups.plaqs d (φ d) ≠ 0) →
      (∀ u, (Q.filter fun d ↦ φ d = u).card ≤ 2) →
      ∑ d ∈ Q, Groups.plaqs B.b (φ d) ≤ 36 * (E + 12) := by
    intro φ hφ two
    have fib : ∑ d ∈ Q, Groups.plaqs B.b (φ d) ≤ 2 * ∑ u ∈ Q.image φ, Groups.plaqs B.b u := by
      rw [← sum_fiberwise_of_maps_to (fun d hd ↦ mem_image_of_mem φ hd), mul_sum]
      refine sum_le_sum fun u _ ↦ ?_
      rw [sum_congr rfl (g := fun _ ↦ Groups.plaqs B.b u)
        (fun d hd ↦ by rw [(mem_filter.1 hd).2]), sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (two u)
    have window := sum_plaqs_window (A := -6) (B := B.n + 6) h (U := Q.image φ) fun u hu ↦ by
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hu
      have := times d hd _ (hφ d hd)
      omega
    have total := B.sum_texc_wide 6
    push_cast at total
    rw [total] at window
    have cast : ((∑ u ∈ Q.image φ, Groups.plaqs B.b u : ℕ) : ℤ) ≤ 18 * (E + 12) := by
      push_cast
      omega
    have : ∑ u ∈ Q.image φ, Groups.plaqs B.b u ≤ 18 * (E + 12) := by exact_mod_cast cast
    omega
  have cf := cells f (fun d hd ↦ (loaded d hd).1) tf
  have cg := cells g (fun d hd ↦ (loaded d hd).2) tg
  have Ds : ∑ d ∈ Q, ((bad d).ncard + 2) ≤ 3 * E :=
    (sum_le_sum_of_subset (subQ.trans sub)).trans sizes
  have u0 : Groups.plaqs B.b u₀ ≤ E + 33 := by
    have := plaqs_block_le B u₀
    omega
  refine ⟨u₀, n0, bound.trans ?_⟩
  rw [sum_add_distrib, sum_add_distrib]
  simp only [load]
  omega

/-- **All bad pieces between the ends** of a normal block are near the start, linearly. -/
theorem near_bad_linear (h : B.Normal) {E : ℕ} (hE : B.exc + B.n ≤ E) {p : Piece 2} (hp : p ∈ bad B.b)
    (t0 : 0 ≤ ptime s p) (tn : ptime s p < B.n) :
    |sm (Walls.base p) - B.u| ≤ 330 * E + 3700 := by
  have P : Facts 2 := facts_of_two_le le_rfl
  obtain ⟨D, hD⟩ : ∃ D, D = 80 * E + 900 := ⟨_, rfl⟩
  have fw := B.good.few
  have ha : IsConfig (diagH s B.σ) B.b := ⟨B.good.near.column, B.good.near.finite⟩
  obtain ⟨w, hw, pw⟩ := P.exists_wall hp
  by_cases fin : w.Finite
  swap
  · have := near_infinite h hE hw fin pw t0 tn
    omega
  have wm : w ∈ finWalls B.b := (P.mem_finWalls fw).2 ⟨hw, fin⟩
  have cm : single B.b w ∈ family B.b := by
    unfold family
    exact mem_image_of_mem _ wm
  have ew : bad (single B.b w) = w := P.bad_single ha hw fin
  have column : ∀ x, IsColumn (single B.b w x) :=
    ((isFamily_family P ha fw).standard _ cm).config.column
  have loaded : Groups.plaqs (single B.b w) (Walls.base p) ≠ 0 :=
    plaqs_base column (ew.symm ▸ pw)
  obtain ⟨u₀, n0, g⟩ := block_confined_linear B E hE _ cm _ loaded
  rw [← hD] at g
  obtain ⟨p₀, p0b, cl⟩ := near_rest_cell n0
  obtain ⟨w₀, hw₀, pw₀⟩ := P.exists_wall p0b
  obtain ⟨hw₀', inf⟩ := (P.wall_rest ha fw).1 hw₀
  have p0 : p₀ ∈ bad B.b := P.subset hw₀' pw₀
  have dist : ∀ i, |Walls.base p i - Walls.base p₀ i| ≤ (D : ℤ) + 1 := by
    intro i
    have a1 := (Groups.natAbs_le_gap (Walls.base p) u₀ i).trans g
    have a2 := abs_le.1 (cl i)
    rw [abs_le]
    omega
  have near := abs_base_coords (s := s) dist
  have tp := abs_le.1 (abs_ptime_base (s := s) p)
  have tp0 := abs_le.1 (abs_ptime_base (s := s) p₀)
  have n1 := abs_le.1 near.1
  have n2 := abs_le.1 near.2
  have disp := abs_le.1 (abs_disp_le B)
  have e0 := B.exc_nonneg
  by_cases c : 0 ≤ ptime s p₀ ∧ ptime s p₀ < B.n
  · have := abs_le.1 (near_infinite h hE hw₀' inf pw₀ c.1 c.2)
    rw [abs_le]
    omega
  · have out : ptime s p₀ < 0 ∨ (B.n : ℤ) ≤ ptime s p₀ := by omega
    rw [abs_le]
    rcases sm_tail h p0 out with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rw [abs_le] at c2 <;> omega

end ColdIsing.Stepped
