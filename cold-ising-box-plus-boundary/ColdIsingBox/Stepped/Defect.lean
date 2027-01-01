/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.BlockWeight
public import ColdIsingBox.Stepped.Normal
public import ColdIsingBox.Stepped.DecoCount
public import ColdIsingBox.Stepped.Box

/-!
# The defect blocks

A defect block has straight tails which continue its first step, so that the set of defect
blocks is invariant under the mirror image.  Its path is the canonical one, so that it is
determined by its duration, end and field.  There are at most `exp (c E)` of them with excess,
duration and size of decorations at most `E`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s : ℤ} {r rm N₀ ρ₀ H L M : ℕ} {β c : ℝ} {Q₀ : Finset (Contours.Site 2)}

/-- The first step of a block goes up or down. -/
theorem Block.first_step (B : Block r N₀ s) (room : 1 ≤ r) :
    AtTime s B.b 1 (B.u + 1) ∨ AtTime s B.b 1 (B.u - 1) := by
  have z : texc s B.b 0 = 0 := B.clear_start.straight 0 (by omega) (by omega)
  obtain ⟨u, v, step, a, b⟩ := straight_of_texc B.good.near z
  have e : u = B.u := a.unique B.at_start
  rw [zero_add] at b
  rcases step with h | h
  · rw [h, e] at b
    exact Or.inl b
  · rw [h, e] at b
    exact Or.inr b

theorem Block.e_cases (B : Block r N₀ s) : B.e = 1 ∨ B.e = -1 := by
  unfold Block.e
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem Block.e_mirror (B : Block r N₀ s) (room : 1 ≤ r) : B.mirror.e = -B.e := by
  have iff : AtTime s B.mirror.b 1 (B.mirror.u + 1) ↔ AtTime s B.b 1 (B.u - 1) := by
    change AtTime s (mir.map B.b) 1 (-B.u + 1) ↔ _
    constructor
    · intro h
      have a := atTime_mir h
      rw [mir_mir] at a
      rwa [show -(-B.u + 1) = B.u - 1 by ring] at a
    · intro h
      have a := atTime_mir h
      rwa [show -(B.u - 1) = -B.u + 1 by ring] at a
  have not : AtTime s B.b 1 (B.u + 1) → ¬AtTime s B.b 1 (B.u - 1) := fun a b ↦ by
    have := a.unique b
    omega
  unfold Block.e
  rcases B.first_step room with h | h
  · rw [if_pos h, if_neg fun q ↦ not h (iff.1 q)]
  · rw [if_neg fun q ↦ not q h, if_pos (iff.2 h), neg_neg]

/-- The tails of the block continue its first step. -/
def Block.SymNormal (B : Block r N₀ s) : Prop :=
  (B.e = 1 ∧ B.Normal) ∨ (B.e = -1 ∧ B.mirror.Normal)

theorem Block.SymNormal.mirror {B : Block r N₀ s} (h : B.SymNormal) (room : 1 ≤ r) :
    B.mirror.SymNormal := by
  have e := B.e_mirror room
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · refine Or.inr ⟨by rw [e, a], ?_⟩
    rwa [B.mirror_mirror]
  · exact Or.inl ⟨by rw [e, a, neg_neg], b⟩

theorem Block.Normal.atTime_left {B : Block r N₀ s} (h : B.Normal) {t : ℤ} (ht : t ≤ 0) :
    AtTime s B.b t (B.u + t) := by
  have a := atTime_line (s := s) (t := 0) (y := B.u) B.at_start.1 t
  have e : lineP 0 B.u t = B.u + t := by
    unfold lineP
    ring
  rw [e] at a
  exact ⟨a.1, fun x hx ↦ (h.left x (hx.le.trans ht)).trans (a.2 x hx)⟩

theorem Block.Normal.atTime_right {B : Block r N₀ s} (h : B.Normal) {t : ℤ}
    (ht : (B.n : ℤ) ≤ t) : AtTime s B.b t (B.v + (t - B.n)) := by
  have a := atTime_line (s := s) (t := B.n) (y := B.v) B.at_end.1 t
  exact ⟨a.1, fun x hx ↦ (h.right x (ht.trans hx.ge)).trans (a.2 x hx)⟩

theorem Block.SymNormal.atTime_left {B : Block r N₀ s} (h : B.SymNormal) {t : ℤ} (ht : t ≤ 0) :
    AtTime s B.b t (B.u + B.e * t) := by
  rcases h with ⟨e, h⟩ | ⟨e, h⟩
  · rw [e, one_mul]
    exact h.atTime_left ht
  · have a := atTime_mir (h.atTime_left ht)
    have m : mir.map B.mirror.b = B.b := mir_mir B.b
    have v : -(B.mirror.u + t) = B.u + B.e * t := by
      change -(-B.u + t) = _
      rw [e]
      ring
    rwa [m, v] at a

theorem Block.SymNormal.atTime_right {B : Block r N₀ s} (h : B.SymNormal) {t : ℤ}
    (ht : (B.n : ℤ) ≤ t) : AtTime s B.b t (B.v + B.e * (t - B.n)) := by
  rcases h with ⟨e, h⟩ | ⟨e, h⟩
  · rw [e, one_mul]
    exact h.atTime_right ht
  · have a := atTime_mir (h.atTime_right (t := t) ht)
    have m : mir.map B.mirror.b = B.b := mir_mir B.b
    have v : -(B.mirror.v + (t - B.mirror.n)) = B.v + B.e * (t - B.n) := by
      change -(-B.v + (t - B.n)) = _
      rw [e]
      ring
    rwa [m, v] at a

/-- The canonical path is that of an environment of the block. -/
theorem Block.good_canon {B : Block r N₀ s} (h : B.SymNormal) : Good s B.canon B.b := by
  have tails : ∀ x : Cell 2, tm s x ≤ 0 ∨ (B.n : ℤ) ≤ tm s x →
      B.b x = flat (diagH s B.canon x) := by
    intro x hx
    unfold diagH Block.canon canonPath
    by_cases a : tm s x ≤ 0
    · rw [if_pos a]
      exact (h.atTime_left a).2 x rfl
    · have b : (B.n : ℤ) ≤ tm s x := hx.resolve_left a
      rw [if_neg a, if_pos b]
      exact (h.atTime_right b).2 x rfl
  have finite : {x | B.b x ≠ flat (diagH s B.canon x)}.Finite := by
    have diff : ∀ t : ℤ, {x : Cell 2 | tm s x = t ∧
        diagH s B.σ x ≠ diagH s B.canon x}.Finite := by
      intro t
      refine ((Finset.Ioc (min (B.σ t) (B.canon t)) (max (B.σ t) (B.canon t))).image
        fun k ↦ tcell s t ((k - t - s - 1) / 2)).finite_toSet.subset fun x hx ↦ ?_
      obtain ⟨e, ne⟩ := hx
      refine mem_coe.2 (mem_image.2 ⟨sm x, Finset.mem_Ioc.2 ?_, ?_⟩)
      · unfold diagH at ne
        rw [e] at ne
        split_ifs at ne with p q q
        · exact absurd rfl ne
        · exact ⟨min_lt_iff.2 (Or.inl p), le_max_of_le_right (not_lt.1 q)⟩
        · exact ⟨min_lt_iff.2 (Or.inr q), le_max_of_le_left (not_lt.1 p)⟩
        · exact absurd rfl ne
      · have k : (sm x - t - s - 1) / 2 = x 1 := by
          have : sm x - t - s - 1 = 2 * x 1 := by
            rw [← e]
            unfold sm tm
            ring
          omega
        rw [k, ← e, ← eq_tcell]
    refine (B.good.near.finite.union ((Finset.Ioo (0 : ℤ) B.n).finite_toSet.biUnion
      fun t _ ↦ diff t)).subset fun x hx ↦ ?_
    by_cases a : B.b x = flat (diagH s B.σ x)
    swap
    · exact Or.inl a
    refine Or.inr (Set.mem_iUnion₂.2 ⟨tm s x, mem_coe.2 (Finset.mem_Ioo.2 ?_), rfl,
      fun e ↦ hx (by rw [← e]; exact a)⟩)
    by_contra out
    exact hx (tails x (by omega))
  refine ⟨⟨B.good.near.column, finite⟩, B.good.tail, B.good.interface, B.good.group, fun t ↦ ?_⟩
  have a := B.at_start.1
  have b := B.at_end.1
  unfold Block.canon canonPath
  rcases B.e_cases with e | e <;> rw [e] <;> split_ifs <;> omega

/-- A defect block with its decorations. -/
structure Block.IsDefect (B : Block r N₀ s) (D : Finset (Finset (Cell 2)))
    (Q₀ : Finset (Contours.Site 2)) (H L M rm ρ₀ : ℕ) (β c : ℝ) : Prop where
  sym : B.SymNormal
  u0 : B.u = 0
  path : B.σ = B.canon
  long : 2 ≤ B.n
  dec : ∀ R ∈ D, B.IsDec Q₀ H L M rm ρ₀ β c R
  nc : ∀ j : ℤ, 0 < j → j < B.n → ¬Clear r N₀ s B.b D j

/-- The excess of a decorated block. -/
noncomputable def Block.ex (B : Block r N₀ s) (D : Finset (Finset (Cell 2))) : ℤ :=
  B.exc + ((∑ R ∈ D, R.card : ℕ) : ℤ)

variable {B : Block r N₀ s} {D : Finset (Finset (Cell 2))}

theorem Block.wexc_eq (B : Block r N₀ s) : wexc s B.b 0 B.n = B.exc := by
  unfold wexc Block.exc
  exact sum_congr rfl fun i _ ↦ by rw [zero_add]

/-- **L7.**  A block without a clear time inside is short. -/
theorem Block.dur_le (B : Block r N₀ s) (load : 108 ≤ N₀)
    (nc : ∀ j : ℤ, 0 < j → j < B.n → ¬Clear r N₀ s B.b D j) :
    (B.n : ℤ) ≤ 1 + (38 * r + 200) * B.exc + (2 * r + 1) * ∑ R ∈ D, (R.card : ℤ) := by
  have a := duration_le B.good.near B.straight load nc
  rwa [B.wexc_eq] at a

theorem Block.one_le_ex (B : Block r N₀ s) (load : 108 ≤ N₀) (long : 2 ≤ B.n)
    (nc : ∀ j : ℤ, 0 < j → j < B.n → ¬Clear r N₀ s B.b D j) : 1 ≤ B.ex D := by
  have a := B.dur_le load nc
  have b := B.exc_nonneg
  unfold Block.ex
  by_contra h
  have e : B.exc = 0 := by omega
  have z : ∑ R ∈ D, (R.card : ℤ) = 0 := by
    rw [← Nat.cast_sum]
    omega
  rw [e, z, mul_zero, mul_zero] at a
  omega

theorem Block.dur_le_ex (B : Block r N₀ s) (load : 108 ≤ N₀) (long : 2 ≤ B.n)
    (nc : ∀ j : ℤ, 0 < j → j < B.n → ¬Clear r N₀ s B.b D j) :
    (B.n : ℤ) ≤ (38 * r + 201) * B.ex D := by
  have a := B.dur_le load nc
  have b := B.exc_nonneg
  have o := B.one_le_ex load long nc
  have c0 : (0 : ℤ) ≤ ∑ R ∈ D, (R.card : ℤ) := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have e : B.ex D = B.exc + ∑ R ∈ D, (R.card : ℤ) := by
    unfold Block.ex
    rw [Nat.cast_sum]
  rw [e] at o ⊢
  have r0 : (0 : ℤ) ≤ r := Nat.cast_nonneg _
  nlinarith

/-- A block is determined by its data. -/
theorem Block.ext' {B B' : Block r N₀ s} (n : B.n = B'.n) (u : B.u = B'.u) (v : B.v = B'.v)
    (σ : B.σ = B'.σ) (b : B.b = B'.b) : B = B' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := B
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := B'
  subst n u v σ b
  rfl

theorem Block.IsDefect.ext {B B' : Block r N₀ s} {D D' : Finset (Finset (Cell 2))}
    (h : B.IsDefect D Q₀ H L M rm ρ₀ β c) (h' : B'.IsDefect D' Q₀ H L M rm ρ₀ β c)
    (n : B.n = B'.n) (v : B.v = B'.v) (b : B.b = B'.b) : B = B' := by
  have u : B.u = B'.u := by rw [h.u0, h'.u0]
  have e : B.e = B'.e := by
    unfold Block.e
    rw [u, b]
  have σ : B.σ = B'.σ := by
    rw [h.path, h'.path]
    unfold Block.canon
    rw [n, u, v, e]
  exact Block.ext' n u v σ b

/-- **The count of defect blocks.**  The constant depends on `rm` only. -/
theorem exists_card_defects (rm : ℕ) : ∃ c₁ : ℝ, 0 ≤ c₁ ∧
    ∀ (r N₀ : ℕ) (s : ℤ) (Q₀ : Finset (Contours.Site 2)) (H L M ρ₀ : ℕ) (β c : ℝ) (E : ℕ)
      (𝔅 : Finset (Block r N₀ s × Finset (Finset (Cell 2)))),
      (∀ p ∈ 𝔅, p.1.IsDefect p.2 Q₀ H L M rm ρ₀ β c ∧
        p.1.exc + p.1.n + ((∑ R ∈ p.2, R.card : ℕ) : ℤ) ≤ E) →
          (𝔅.card : ℝ) ≤ 2 * Real.exp (c₁ * (E + 1)) := by
  obtain ⟨c₁, c0, count⟩ := exists_card_decorated rm
  refine ⟨c₁, c0, fun r N₀ s Q₀ H L M ρ₀ β c E 𝔅 h ↦ ?_⟩
  have one : ((𝔅.filter fun p ↦ p.1.Normal).card : ℝ) ≤ Real.exp (c₁ * (E + 1)) := by
    refine count r N₀ s 0 E _ (fun p hp ↦ ?_) fun p hp q hq e ↦ ?_
    · obtain ⟨hp, nm⟩ := mem_filter.1 hp
      obtain ⟨d, le⟩ := h p hp
      refine ⟨nm, d.u0, le, fun R hR ↦ ?_⟩
      have x := d.dec R hR
      refine ⟨x.linked, x.relevant, fun w hw ↦ ?_⟩
      have := x.inside w hw
      omega
    · rw [mem_coe] at hp hq
      simp only [Prod.mk.injEq] at e
      have a := (h p (mem_filter.1 hp).1).1
      have b := (h q (mem_filter.1 hq).1).1
      exact Prod.ext (a.ext b e.1 e.2.1 e.2.2.1) e.2.2.2
  have two : ((𝔅.filter fun p ↦ ¬p.1.Normal).card : ℝ) ≤ Real.exp (c₁ * (E + 1)) := by
    have inj : Function.Injective (image (mirrorCell (k := 2))) :=
      image_injective mirrorCell.injective
    obtain ⟨f, hf⟩ : ∃ f : Block r N₀ s × Finset (Finset (Cell 2)) →
        Block r N₀ s × Finset (Finset (Cell 2)),
        ∀ p, f p = (p.1.mirror, p.2.image (image mirrorCell)) := ⟨_, fun _ ↦ rfl⟩
    have back : ∀ p ∈ 𝔅, ∀ q ∈ 𝔅, p.1.mirror.n = q.1.mirror.n → p.1.mirror.v = q.1.mirror.v →
        p.1.mirror.b = q.1.mirror.b → p.1 = q.1 := by
      intro p hp q hq n v b
      refine (h p hp).1.ext (h q hq).1 n ?_ ?_
      · exact neg_injective v
      · exact mir.map.injective b
    have e : ((𝔅.filter fun p ↦ ¬p.1.Normal).image f).card =
        (𝔅.filter fun p ↦ ¬p.1.Normal).card := by
      refine card_image_of_injOn fun p hp q hq e ↦ ?_
      rw [mem_coe] at hp hq
      rw [hf, hf] at e
      simp only [Prod.mk.injEq] at e
      refine Prod.ext (back p (mem_filter.1 hp).1 q (mem_filter.1 hq).1 ?_ ?_ ?_)
        (image_injective inj e.2) <;> rw [e.1]
    rw [← e]
    refine count r N₀ s 0 E _ (fun p hp ↦ ?_) fun p hp q hq eq ↦ ?_
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      obtain ⟨hq, nn⟩ := mem_filter.1 hq
      obtain ⟨d, le⟩ := h q hq
      rw [hf]
      have nm : q.1.mirror.Normal := by
        rcases d.sym with ⟨-, x⟩ | ⟨-, x⟩
        · exact absurd x nn
        · exact x
      have u0 : q.1.mirror.u = 0 := by
        change -q.1.u = 0
        rw [d.u0, neg_zero]
      have size : ∑ R ∈ q.2.image (image mirrorCell), R.card = ∑ R ∈ q.2, R.card := by
        rw [sum_image inj.injOn]
        exact sum_congr rfl fun R _ ↦ card_mirrorSet R
      refine ⟨nm, u0, ?_, fun R hR ↦ ?_⟩
      · change q.1.mirror.exc + q.1.n + ((∑ R ∈ q.2.image (image mirrorCell), R.card : ℕ) : ℤ) ≤ E
        rw [q.1.exc_mirror, size]
        exact le
      · obtain ⟨A, hA, rfl⟩ := mem_image.1 hR
        have x := d.dec A hA
        refine ⟨footLinked_map mir x.linked, ?_, fun w hw ↦ ?_⟩
        · rw [nR_mirror q.1]
          exact x.relevant
        · obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
          have := x.inside z hz
          rw [tm_mirrorCell]
          change 0 ≤ tm s z ∧ tm s z ≤ q.1.n
          omega
    · rw [mem_coe] at hp hq
      obtain ⟨p', hp', rfl⟩ := mem_image.1 hp
      obtain ⟨q', hq', rfl⟩ := mem_image.1 hq
      rw [hf, hf] at eq ⊢
      simp only [Prod.mk.injEq] at eq ⊢
      have x := back p' (mem_filter.1 hp').1 q' (mem_filter.1 hq').1 eq.1 eq.2.1 eq.2.2.1
      exact ⟨by rw [x], eq.2.2.2⟩
  have split := card_filter_add_card_filter_not (s := 𝔅) (p := fun p ↦ p.1.Normal)
  rw [← split, Nat.cast_add, two_mul]
  exact add_le_add one two

end ColdIsing.Stepped
