/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.ChainDeco
public import ColdIsingBox.Stepped.Extract
public import ColdIsingBox.Stepped.Normal
public import ColdIsingBox.Stepped.Split
public import ColdIsingBox.Stepped.ThetaBounds

/-!
# Cutting a decorated field at all its clear times (P7 L8, L12)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s j k y z : ℤ} {σ σ' : ℤ → ℤ} {a : Cell 2 → Col} {r N₀ : ℕ}
  {D : Finset (Finset (Cell 2))}

/-- A clear time of a field of the class has a position. -/
theorem exists_front (g : Good s σ a) (cl : Clear r N₀ s a ∅ k) (room : 7 ≤ r) :
    ∃ z, Front r N₀ s k z σ a := by
  obtain ⟨u, -, -, at_, -⟩ := straight_of_texc g.near (cl.straight k (by omega) (by omega))
  exact ⟨u, g, cl, at_⟩

/-- A linked set which stays away from a time is on one side of it. -/
theorem side_of_apart {R : Finset (Cell 2)} (linked : FootLinked R) (room : 7 ≤ r)
    (apart : ∀ w ∈ R, (r : ℤ) < |tm s w - k|) :
    (∀ w ∈ R, tm s w < k) ∨ ∀ w ∈ R, k < tm s w := by
  by_contra c
  rw [not_or] at c
  obtain ⟨c1, c2⟩ := c
  push Not at c1 c2
  obtain ⟨x, hx, xk⟩ := c1
  obtain ⟨z, hz, zk⟩ := c2
  have hz' : tm s z < k := by
    have := apart z hz
    rcases lt_abs.1 this with h | h <;> omega
  obtain ⟨a', ha, b, hb, hab⟩ := linked (R.filter fun w ↦ tm s w < k) (filter_subset _ _)
    ⟨z, mem_filter.2 ⟨hz, hz'⟩⟩ ⟨x, mem_sdiff.2 ⟨hx, fun h ↦ by
      have := (mem_filter.1 h).2
      omega⟩⟩
  obtain ⟨ha, na⟩ := mem_sdiff.1 ha
  obtain ⟨hb, lb⟩ := mem_filter.1 hb
  have far := apart a' ha
  have near := apart b hb
  have an : ¬tm s a' < k := fun h ↦ na (mem_filter.2 ⟨ha, h⟩)
  have d := abs_le.1 (abs_tm_sub_le (s := s) a' b)
  have g := Groups.mem_cube.1 hab
  rcases lt_abs.1 far with h | h <;> rcases lt_abs.1 near with h' | h' <;> omega

/-- A list of decorated blocks which is the cut of `(a, D)` between two fronts. -/
structure IsCut (r N₀ : ℕ) (s j k y z : ℤ) (a : Cell 2 → Col) (D : Finset (Finset (Cell 2)))
    (l : List (Block r N₀ s × Finset (Finset (Cell 2)))) : Prop where
  time : chainTime (l.map Prod.fst) = k - j
  field : chain j y (cutL s j y a) (l.map Prod.fst) = cutL s k z a
  deco : wordSet j y l = D
  fine : ∀ p ∈ l, Fine p
  linked : ∀ p ∈ l, ∀ R ∈ p.2, FootLinked R
  normal : ∀ p ∈ l, p.1.Normal
  nc : ∀ p ∈ l, 0 < p.1.n ∧ ∀ t : ℤ, 0 < t → t < p.1.n → ¬Clear r N₀ s p.1.b p.2 t
  short : ∀ ℓ : ℕ, (∀ t : ℤ, j ≤ t → t + ℓ ≤ k → ∃ u, t < u ∧ u < t + ℓ ∧ Clear r N₀ s a D u) →
    ∀ p ∈ l, p.1.n ≤ ℓ

variable (room : 7 ≤ r) (load : 27 ≤ N₀) (big : 4 * Real.sqrt N₀ + 10 < r)
include room load big

/-- **Every decorated field is the chain of its blocks.** -/
theorem exists_cut (hk : Front r N₀ s k z σ' a) : ∀ (n : ℕ) (j y : ℤ) (σ : ℤ → ℤ)
    (D : Finset (Finset (Cell 2))), Front r N₀ s j y σ a → k - j = n →
    (∀ R ∈ D, FootLinked R ∧ R.Nonempty ∧ R.card ≤ N₀ ∧
      ∀ w ∈ R, j + r < tm s w ∧ tm s w < k - r) →
    ∃ l, IsCut r N₀ s j k y z a D l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j y σ D hj len hD
    rcases eq_or_ne n 0 with n0 | n0
    · have jk : j = k := by omega
      have yz : y = z := by
        rw [jk] at hj
        exact hj.at_time.unique hk.at_time
      have De : D = ∅ := by
        refine eq_empty_of_forall_notMem fun R hR ↦ ?_
        obtain ⟨-, ⟨w, hw⟩, -, ins⟩ := hD R hR
        have := ins w hw
        omega
      refine ⟨[], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      rotate_right
      · exact fun _ _ p hp ↦ absurd hp List.not_mem_nil
      · simp [chainTime, jk]
      · change cutL s j y a = cutL s k z a
        rw [jk, yz]
      · simp [wordSet, De]
      all_goals exact fun p hp ↦ absurd hp List.not_mem_nil
    have atk : Clear r N₀ s a D k := by
      refine clear_iff_apart.2 ⟨hk.clear, fun R hR w hw ↦ ?_⟩
      have := ((hD R hR).2.2.2 w hw).2
      rw [abs_sub_comm]
      exact lt_of_lt_of_le (by omega) (le_abs_self _)
    have ex : ∃ m : ℕ, Clear r N₀ s a D (j + (m + 1 : ℕ)) := by
      refine ⟨n - 1, ?_⟩
      have e : j + ((n - 1 + 1 : ℕ) : ℤ) = k := by omega
      rw [e]
      exact atk
    obtain ⟨m, hm⟩ : ∃ m, m = Nat.find ex := ⟨_, rfl⟩
    have cl : Clear r N₀ s a D (j + (m + 1 : ℕ)) := hm ▸ Nat.find_spec ex
    have mn : m ≤ n - 1 := by
      rw [hm]
      refine Nat.find_le ?_
      have e : j + ((n - 1 + 1 : ℕ) : ℤ) = k := by omega
      rw [e]
      exact atk
    obtain ⟨k', hk'⟩ : ∃ k' : ℤ, k' = j + (m + 1 : ℕ) := ⟨_, rfl⟩
    rw [← hk'] at cl
    have jk' : j < k' := by omega
    have k'k : k' ≤ k := by omega
    obtain ⟨cl0, apart⟩ := clear_iff_apart.1 cl
    obtain ⟨z', f'⟩ := exists_front hk.toGood cl0 room
    obtain ⟨B, Bnormal, Bn, Bat, -, Bv⟩ := exists_block_normal hj f' jk'.le room load big
    obtain ⟨τ, fj⟩ := front_cutL hj room load big
    have J := junction_attach room load fj B
    obtain ⟨e1, e2⟩ := place_spec fj.at_time.1 B.at_start.1
    obtain ⟨w, hw⟩ : ∃ w, w = place j y B.u := ⟨_, rfl⟩
    rw [← hw] at e1 e2 J
    have tmw : ∀ x : Cell 2, tm s (x - w) = tm s x - j := fun x ↦ by rw [tm_sub, e1]
    have tmw' : ∀ x : Cell 2, tm s (x + w) = tm s x + j := fun x ↦ by
      have := tmw (x + w)
      rw [add_sub_cancel_right] at this
      omega
    have sides : ∀ R ∈ D, (∀ x ∈ R, tm s x < k') ∨ ∀ x ∈ R, k' < tm s x := fun R hR ↦
      side_of_apart (hD R hR).1 room (apart R hR)
    obtain ⟨D₁, h₁⟩ : ∃ D₁, D₁ = D.filter fun R ↦ ∀ x ∈ R, tm s x < k' := ⟨_, rfl⟩
    obtain ⟨D₂, h₂⟩ : ∃ D₂, D₂ = D.filter fun R ↦ ∀ x ∈ R, k' < tm s x := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E, E = D₁.image fun R ↦ R.image fun x ↦ x - w := ⟨_, rfl⟩
    have back : ∀ R : Finset (Cell 2), ((R.image fun x ↦ x - w).image fun x ↦ x + w) = R := by
      intro R
      rw [image_image]
      refine (image_congr fun x _ ↦ ?_).trans image_id
      exact sub_add_cancel x w
    have inside₂ : ∀ R ∈ D₂, FootLinked R ∧ R.Nonempty ∧ R.card ≤ N₀ ∧
        ∀ x ∈ R, k' + r < tm s x ∧ tm s x < k - r := by
      intro R hR
      rw [h₂] at hR
      obtain ⟨hR, right⟩ := mem_filter.1 hR
      obtain ⟨li, ne, card, ins⟩ := hD R hR
      refine ⟨li, ne, card, fun x hx ↦ ⟨?_, (ins x hx).2⟩⟩
      have a1 := apart R hR x hx
      have a2 := right x hx
      rcases lt_abs.1 a1 with h | h <;> omega
    have lt : (k - k').toNat < n := by omega
    obtain ⟨l, cut⟩ := ih _ lt k' z' σ' D₂ f' (by omega) inside₂
    have first : Fine (B, E) ∧ ∀ R ∈ E, FootLinked R := by
      have each : ∀ R ∈ E, ∃ R₀ ∈ D, (∀ x ∈ R₀, tm s x < k') ∧
          R = R₀.image fun x ↦ x - w := by
        intro R hR
        rw [hE] at hR
        obtain ⟨R₀, m₀, rfl⟩ := mem_image.1 hR
        rw [h₁] at m₀
        obtain ⟨m₀, left⟩ := mem_filter.1 m₀
        exact ⟨R₀, m₀, left, rfl⟩
      refine ⟨fun R hR ↦ ?_, fun R hR ↦ ?_⟩
      · obtain ⟨R₀, m₀, left, rfl⟩ := each R hR
        obtain ⟨-, ne, card, ins⟩ := hD R₀ m₀
        refine ⟨ne.image _, card_image_le.trans card, fun x hx ↦ ?_⟩
        obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hx
        have i := (ins x₀ hx₀).1
        have a1 := apart R₀ m₀ x₀ hx₀
        have a2 := left x₀ hx₀
        change _ < _ ∧ _ < (B.n : ℤ) - r
        rw [tmw]
        rcases lt_abs.1 a1 with h | h <;> omega
      · obtain ⟨R₀, m₀, -, rfl⟩ := each R hR
        have li : FootLinked R₀ := (hD R₀ m₀).1
        intro A sub ne rest
        obtain ⟨A₀, hA⟩ : ∃ A₀, A₀ = R₀.filter fun x ↦ x - w ∈ A := ⟨_, rfl⟩
        have ne₀ : A₀.Nonempty := by
          obtain ⟨x, hx⟩ := ne
          obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 (sub hx)
          refine ⟨x₀, ?_⟩
          rw [hA]
          exact mem_filter.2 ⟨hx₀, hx⟩
        have rest₀ : (R₀ \ A₀).Nonempty := by
          obtain ⟨x, hx⟩ := rest
          obtain ⟨hx, nx⟩ := mem_sdiff.1 hx
          obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hx
          refine ⟨x₀, mem_sdiff.2 ⟨hx₀, fun h ↦ nx ?_⟩⟩
          rw [hA] at h
          exact (mem_filter.1 h).2
        obtain ⟨u, hu, v, hv, uv⟩ := li A₀ (by rw [hA]; exact filter_subset _ _) ne₀ rest₀
        obtain ⟨hu, nu⟩ := mem_sdiff.1 hu
        rw [hA] at hv
        obtain ⟨-, hv⟩ := mem_filter.1 hv
        refine ⟨u - w, mem_sdiff.2 ⟨mem_image_of_mem (fun x ↦ x - w) hu, fun h ↦ nu ?_⟩,
          v - w, hv, ?_⟩
        · rw [hA]
          exact mem_filter.2 ⟨hu, h⟩
        rw [Groups.mem_cube] at uv ⊢
        refine Groups.gap_le_iff.2 fun i ↦ ?_
        have := Groups.gap_le_iff.1 uv i
        simp only [Pi.sub_apply]
        omega
    have Dsplit : E.image (fun R ↦ R.image fun x ↦ x + w) = D₁ := by
      rw [hE, image_image]
      exact (image_congr fun R _ ↦ back R).trans image_id
    have union : D₁ ∪ D₂ = D := by
      rw [h₁, h₂]
      ext R
      rw [mem_union, mem_filter, mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hR
        exact (sides R hR).imp (fun h ↦ ⟨hR, h⟩) fun h ↦ ⟨hR, h⟩
    have noclear : ∀ t : ℤ, 0 < t → t < B.n → ¬Clear r N₀ s B.b E t := by
      intro t t0 tn ct
      obtain ⟨c0, ca⟩ := clear_iff_apart.1 ct
      have moved := clear_tr (w := w) c0
      rw [e1] at moved
      have glued := (J.clear_iff_right (D := ∅) (k := t + j) (by omega)).2 moved
      have whole : Clear r N₀ s (attach j y (cutL s j y a) B) ∅ (t + j) := by
        unfold attach
        rw [← hw]
        exact glued
      rw [Bat] at whole
      have cA := (clear_cutL f' room load (by omega)).1 whole
      have full : Clear r N₀ s a D (t + j) := by
        refine clear_iff_apart.2 ⟨cA, fun R hR x hx ↦ ?_⟩
        rcases sides R hR with left | right
        · have mem : (R.image fun x ↦ x - w) ∈ E := by
            rw [hE]
            exact mem_image_of_mem (fun R : Finset (Cell 2) ↦ R.image fun x ↦ x - w)
              (h₁ ▸ mem_filter.2 ⟨hR, left⟩)
          have := ca _ mem (x - w) (mem_image_of_mem (fun x ↦ x - w) hx)
          rw [tmw] at this
          rwa [show tm s x - j - t = tm s x - (t + j) by ring] at this
        · have a1 := apart R hR x hx
          have a2 := right x hx
          refine lt_of_lt_of_le ?_ (le_abs_self _)
          rcases lt_abs.1 a1 with h | h <;> omega
      obtain ⟨t', ht'⟩ : ∃ t' : ℕ, (t' : ℤ) + 1 = t :=
        ⟨(t - 1).toNat, by omega⟩
      have e : j + ((t' + 1 : ℕ) : ℤ) = t + j := by
        push_cast
        omega
      have le : Nat.find ex ≤ t' := Nat.find_le (e ▸ full)
      omega
    have short : ∀ ℓ : ℕ,
        (∀ t : ℤ, j ≤ t → t + ℓ ≤ k → ∃ u, t < u ∧ u < t + ℓ ∧ Clear r N₀ s a D u) →
        ∀ p ∈ (B, E) :: l, p.1.n ≤ ℓ := by
      intro ℓ often p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · change B.n ≤ ℓ
        by_contra long
        obtain ⟨u, u1, u2, cu⟩ := often j le_rfl (by omega)
        obtain ⟨t', ht'⟩ : ∃ t' : ℕ, (t' : ℤ) + 1 = u - j := ⟨(u - j - 1).toNat, by omega⟩
        have e : j + ((t' + 1 : ℕ) : ℤ) = u := by
          push_cast
          omega
        have le : Nat.find ex ≤ t' := Nat.find_le (e.symm ▸ cu)
        omega
      · refine cut.short ℓ (fun t t1 t2 ↦ ?_) p hp
        obtain ⟨u, u1, u2, cu⟩ := often t (by omega) t2
        refine ⟨u, u1, u2, clear_iff_apart.2 ⟨(clear_iff_apart.1 cu).1, fun R hR ↦ ?_⟩⟩
        rw [h₂] at hR
        exact (clear_iff_apart.1 cu).2 R (mem_filter.1 hR).1
    refine ⟨(B, E) :: l, ?_, ?_, ?_, ?_, ?_, ?_, ?_, short⟩
    · rw [List.map_cons, chainTime_cons, cut.time, Bn]
      ring
    · rw [List.map_cons]
      change chain (j + B.n) (y - B.u + B.v) (attach j y (cutL s j y a) B) _ = _
      have t : j + (B.n : ℤ) = k' := by omega
      have p : y - B.u + B.v = z' := by omega
      rw [t, p, Bat]
      exact cut.field
    · have unfold_ : wordSet j y ((B, E) :: l) =
          (E.image fun R ↦ R.image fun x ↦ x + place j y B.u) ∪
            wordSet (j + B.n) (y - B.u + B.v) l := rfl
      have t : j + (B.n : ℤ) = k' := by omega
      have p : y - B.u + B.v = z' := by omega
      rw [unfold_, ← hw, Dsplit, t, p, cut.deco, union]
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact first.1
      · exact cut.fine p hp
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact first.2
      · exact cut.linked p hp
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact Bnormal
      · exact cut.normal p hp
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · refine ⟨?_, noclear⟩
        change 0 < B.n
        omega
      · exact cut.nc p hp

end ColdIsing.Stepped
