/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Normal

/-!
# The bad pieces of a normal block are in a box

Both for the infinite walls and for the finite walls, the bad pieces between the ends of a normal
block are within a distance of the start which depends only on the excess and the duration.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s : ℤ} {r N₀ : ℕ} {B : Block r N₀ s}

theorem Block.exc_nonneg (B : Block r N₀ s) : 0 ≤ B.exc :=
  sum_nonneg fun t _ ↦ texc_nonneg B.good.near t

/-- The displacement of a block is bounded by its excess and duration. -/
theorem abs_disp_le (B : Block r N₀ s) : |B.v - B.u| ≤ 2 * B.exc + 3 * B.n := by
  have h := abs_sub_le_wexc B.good.near (j := 0) (n := B.n) B.at_start
    (by rw [zero_add]; exact B.at_end)
  have e : wexc s B.b 0 B.n = B.exc := by
    unfold wexc Block.exc
    exact sum_congr rfl fun i _ ↦ by rw [zero_add]
  rwa [e] at h

/-- The bad pieces between the ends are few. -/
theorem card_winPieces_le (B : Block r N₀ s) :
    ((winPieces B.good.near B.n).card : ℤ) ≤ B.exc + B.n := by
  have le : (winPieces B.good.near B.n).card ≤
      ∑ t ∈ range B.n, (finite_tpieces B.good.near (t : ℤ)).toFinset.card := card_biUnion_le
  have cast : ((winPieces B.good.near B.n).card : ℤ) ≤
      ∑ t ∈ range B.n, ((finite_tpieces B.good.near (t : ℤ)).toFinset.card : ℤ) := by
    exact_mod_cast le
  have each : ∀ t ∈ range B.n,
      ((finite_tpieces B.good.near (t : ℤ)).toFinset.card : ℤ) ≤ texc s B.b (t : ℤ) + 1 :=
    fun t _ ↦ card_tpieces_le B.good.near (t : ℤ)
  have sum : ∑ t ∈ range B.n, (texc s B.b (t : ℤ) + 1) = B.exc + B.n := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    rfl
  exact cast.trans ((sum_le_sum each).trans_eq sum)

theorem abs_ptime_base (p : Piece 2) : |tm s (Walls.base p) - ptime s p| ≤ 1 := by
  cases p with
  | cell x =>
    change |tm s x - tm s x| ≤ 1
    simp
  | face x i =>
    change |tm s x - (tm s x - (if i = 0 then 0 else 1))| ≤ 1
    rw [sub_sub_cancel]
    split_ifs <;> simp

theorem abs_base_coords {p q : Piece 2} {D : ℤ}
    (h : ∀ i, |Walls.base p i - Walls.base q i| ≤ D) :
    |sm (Walls.base p) - sm (Walls.base q)| ≤ 2 * D ∧
      |tm s (Walls.base p) - tm s (Walls.base q)| ≤ 2 * D := by
  have h0 := abs_le.1 (h 0)
  have h1 := abs_le.1 (h 1)
  unfold sm tm
  rw [abs_le, abs_le]
  omega

/-- **The pieces of an infinite wall between the ends** of a normal block are near the start. -/
theorem near_infinite (h : B.Normal) {E : ℕ} (hE : B.exc + B.n ≤ E) {w : Set (Piece 2)}
    (hw : IsWall (bad B.b) w) (inf : w.Infinite) {p : Piece 2} (hp : p ∈ w)
    (t0 : 0 ≤ ptime s p) (tn : ptime s p < B.n) :
    |sm (Walls.base p) - B.u| ≤ 6 * E + 20 := by
  have P : Facts 2 := facts_of_two_le le_rfl
  obtain ⟨W, hW⟩ : ∃ W, W = winPieces B.good.near B.n := ⟨_, rfl⟩
  have inW : ∀ q ∈ bad B.b, 0 ≤ ptime s q → ptime s q < B.n → q ∈ W := fun q a b c ↦ by
    rw [hW]
    exact (mem_winPieces B.good.near).2 ⟨a, b, c⟩
  have card : W.card ≤ E := by
    have := (card_winPieces_le B).trans hE
    rw [hW]
    exact_mod_cast this
  -- a piece of the wall outside the ends
  obtain ⟨z, hz, zW⟩ := inf.exists_notMem_finset W
  have symm : ∀ x y : Piece 2, Walls.Linked (bad B.b) x y → Walls.Linked (bad B.b) y x := by
    rintro x y ⟨hx, hy, v, vx, vy⟩
    exact ⟨hy, hx, v, vy, vx⟩
  obtain ⟨p₀, -, hw0⟩ := hw
  have from₀ : ∀ q ∈ w, Relation.ReflTransGen (Walls.Linked (bad B.b)) p₀ q := by
    intro q hq
    rw [hw0] at hq
    exact hq
  have path : Relation.ReflTransGen (Walls.Linked (bad B.b)) p z := by
    refine Relation.ReflTransGen.trans ?_ (from₀ z hz)
    have a := from₀ p hp
    clear hp t0 tn
    induction a with
    | refl => exact .refl
    | tail _ l ih => exact .head (symm _ _ l) ih
  have exit : ∀ a, Relation.ReflTransGen (Walls.Linked (bad B.b)) a z → a ∈ W →
      ∃ q, q ∈ bad B.b ∧ q ∉ W ∧ (∃ c ∈ W, Walls.Linked (bad B.b) c q) ∧
        Relation.ReflTransGen (fun x y ↦ Walls.Linked (bad B.b) x y ∧ y ∈ insert q W) a q := by
    intro a path
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun m ↦ absurd m zW
    | @head a c l _ ih =>
      intro aW
      by_cases cW : c ∈ W
      · obtain ⟨q, q1, q2, q3, q4⟩ := ih cW
        exact ⟨q, q1, q2, q3, .head ⟨l, mem_insert_of_mem cW⟩ q4⟩
      · exact ⟨c, l.2.1, cW, ⟨a, aW, l⟩, .single ⟨l, mem_insert_self _ _⟩⟩
  obtain ⟨q, qb, qW, ⟨c, cW, cq⟩, qpath⟩ := exit p path (inW p (P.subset
    (⟨p₀, by assumption, hw0⟩ : IsWall (bad B.b) w) hp) t0 tn)
  have out : ptime s q < 0 ∨ (B.n : ℤ) ≤ ptime s q := by
    by_contra c
    exact qW (inW q qb (by omega) (by omega))
  have d : ∀ i, |Walls.base p i - Walls.base q i| ≤ (E : ℤ) := by
    intro i
    have := abs_sub_lt_card (insert q W) (Walls.Linked (bad B.b)) (fun y ↦ Walls.base y i)
      (fun _ _ l ↦ abs_base_sub_le l i) (p := p) (q := q)
      (mem_insert_of_mem (inW p (P.subset (⟨p₀, by assumption, hw0⟩ : IsWall (bad B.b) w) hp)
        t0 tn)) qpath
    have := card_insert_le q W
    omega
  have near := (abs_base_coords (s := s) d).1
  have ct : c ∈ winPieces B.good.near B.n := hW ▸ cW
  rw [mem_winPieces] at ct
  have tq : -3 ≤ ptime s q ∧ ptime s q ≤ B.n + 3 := by
    have a1 := (abs_base_coords (s := s) (p := c) (q := q) (D := 1)
      fun i ↦ abs_base_sub_le cq i).2
    have a2 := abs_le.1 (abs_ptime_base (s := s) c)
    have a3 := abs_le.1 (abs_ptime_base (s := s) q)
    rw [abs_le] at a1
    omega
  have disp := abs_le.1 (abs_disp_le B)
  have e0 := B.exc_nonneg
  have qs := sm_tail h qb out
  rw [abs_le] at near ⊢
  rcases qs with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rw [abs_le] at c2 <;> omega

/-- The base of a bad piece of the base of the field is near it. -/
theorem near_rest_cell {u : Cell 2} (hu : Groups.plaqs (rest B.b) u ≠ 0) :
    ∃ p ∈ bad (rest B.b), ∀ i, |u i - Walls.base p i| ≤ 1 := by
  obtain ⟨q, -, hb, hn⟩ := Set.nonempty_of_ncard_ne_zero hu
  obtain ⟨z, ⟨p, hp, hz⟩, hzv⟩ := hn
  rw [Set.mem_singleton_iff.1 hp] at hz
  refine ⟨q.under, hb, fun i ↦ ?_⟩
  have a1 := Walls.base_le hz i
  have a2 : u i ≤ z i ∧ z i ≤ u i + 1 := hzv i
  rw [abs_le]
  omega

/-- **All bad pieces between the ends** of a normal block are in a box. -/
theorem near_bad (h : B.Normal) {E : ℕ} (hE : B.exc + B.n ≤ E) {p : Piece 2} (hp : p ∈ bad B.b)
    (t0 : 0 ≤ ptime s p) (tn : ptime s p < B.n) :
    |sm (Walls.base p) - B.u| ≤ 4 * ((E * (E + 2 + 2 * (E + 33)) : ℕ) : ℤ) + 9 * E + 80 := by
  have P : Facts 2 := facts_of_two_le le_rfl
  obtain ⟨D, hD⟩ : ∃ D, D = E * (E + 2 + 2 * (E + 33)) := ⟨_, rfl⟩
  rw [← hD]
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
  have loaded : Groups.plaqs (single B.b w) (Walls.base p) ≠ 0 := by
    have pb : p ∈ bad (single B.b w) := ew.symm ▸ pw
    have nb : Walls.base p ∈ Walls.near {p} := by
      obtain ⟨v, hv⟩ : ∃ v, v ∈ p.verts := by
        cases p with
        | cell x => exact ⟨x, fun j ↦ ⟨le_rfl, by omega⟩⟩
        | face x i =>
          refine ⟨x + dir i, by simp [dir], fun j ↦ ?_⟩
          simp only [Pi.add_apply, dir, Pi.single_apply]
          split_ifs <;> omega
      refine ⟨v, ⟨p, rfl, hv⟩, ?_⟩
      intro j
      exact Walls.base_le hv j
    have some : ∃ q ∈ surface (single B.b w), q.under = p := by
      cases p with
      | cell x =>
        have irr : ¬Regular (single B.b w x) := pb
        have := three_le_jumps (column x) irr
        obtain ⟨z, hz⟩ : (jumps (single B.b w x)).Nonempty :=
          Set.nonempty_of_ncard_ne_zero (by omega)
        exact ⟨.hor x z, hz, rfl⟩
      | face x i =>
        have ne : single B.b w x ≠ single B.b w (x + dir i) := pb
        obtain ⟨z, hz⟩ := Function.ne_iff.1 ne
        exact ⟨.ver x i z, hz, rfl⟩
    obtain ⟨q, hq, e⟩ := some
    have mem : q ∈ {q ∈ surface (single B.b w) | q.under ∈ bad (single B.b w) ∧
        Walls.base p ∈ Walls.near {q.under}} := ⟨hq, e.symm ▸ pb, e.symm ▸ nb⟩
    have fin' : {q ∈ surface (single B.b w) | q.under ∈ bad (single B.b w) ∧
        Walls.base p ∈ Walls.near {q.under}}.Finite := by
      have sub : {q ∈ surface (single B.b w) | q.under ∈ bad (single B.b w) ∧
          Walls.base p ∈ Walls.near {q.under}} ⊆
          {q ∈ surface (single B.b w) | q.under ∈ around (Walls.base p)} :=
        fun q hq ↦ ⟨hq.1, mem_around hq.2.2⟩
      exact (finite_surface_over column (around (Walls.base p))).subset sub
    exact (Set.ncard_pos fin').2 ⟨q, mem⟩ |>.ne'
  obtain ⟨u₀, n0, g⟩ := block_confined' B E hE _ cm _ loaded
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
