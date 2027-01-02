/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Confine

/-!
# The distance along a shortest chain of close walls

In a group every wall is within a distance of the first one which is linear in the sizes of the
walls and in the loads of the cells at which consecutive walls of a shortest chain are close.
Along a shortest chain a cell occurs for at most two walls.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Finset

variable {ι : Type*} {n : ι → Walls.Cell 2 → ℕ} {B : Finset ι} {b₀ : ι}

/-- The walls which are reached from `b₀` in `k` steps. -/
def Reach (n : ι → Walls.Cell 2 → ℕ) (B : Finset ι) (b₀ : ι) : ℕ → ι → Prop
  | 0, c => c = b₀
  | k + 1, c => ∃ b, Reach n B b₀ k b ∧ Groups.Link n (Groups.root 2) B b c

theorem exists_reach {c : ι}
    (h : Relation.ReflTransGen (Groups.Link n (Groups.root 2) B) b₀ c) :
    ∃ k, Reach n B b₀ k c := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ l ih =>
    obtain ⟨k, h⟩ := ih
    exact ⟨k + 1, _, h, l⟩

theorem root_le_self (m : ℕ) : Groups.root 2 m ≤ m := by
  rw [root_two, Real.sqrt_le_left (Nat.cast_nonneg _)]
  exact_mod_cast Nat.le_self_pow two_ne_zero m

/-- Walls with a common cell are close. -/
theorem link_of_common {b c : ι} (hb : b ∈ B) (hc : c ∈ B) {u : Walls.Cell 2} (nb : n b u ≠ 0)
    (nc : n c u ≠ 0) : Groups.Link n (Groups.root 2) B b c := by
  refine ⟨hb, hc, u, u, nb, nc, ?_⟩
  rw [dist_self, root_two]
  positivity

/-- **The walls of a group are near the first one**, linearly. -/
theorem near_along (D : ι → ℕ)
    (diam : ∀ c ∈ B, c ≠ b₀ → ∀ u u', n c u ≠ 0 → n c u' ≠ 0 → Groups.gap u u' ≤ D c)
    {c : ι} (cB : c ∈ B) (ne : c ≠ b₀)
    (chain : Relation.ReflTransGen (Groups.Link n (Groups.root 2) B) b₀ c) {x : Walls.Cell 2}
    (hx : n c x ≠ 0) :
    ∃ u₀, n b₀ u₀ ≠ 0 ∧ ∃ P ⊆ B.erase b₀, ∃ f g : ι → Walls.Cell 2,
      (∀ e ∈ P, n e (f e) ≠ 0 ∧ n e (g e) ≠ 0) ∧
      (∀ u, (P.filter fun e ↦ f e = u).card ≤ 2) ∧ (∀ u, (P.filter fun e ↦ g e = u).card ≤ 2) ∧
      Groups.gap x u₀ ≤
        ∑ e ∈ P, (D e + Groups.load n B (f e) + Groups.load n B (g e)) + Groups.load n B u₀ := by
  have ex := exists_reach chain
  have lev_spec : ∀ e, (∃ k, Reach n B b₀ k e) →
      ∃ k, Reach n B b₀ k e ∧ ∀ j, Reach n B b₀ j e → k ≤ j := by
    intro e h
    exact ⟨Nat.find h, Nat.find_spec h, fun j hj ↦ Nat.find_min' h hj⟩
  obtain ⟨lev, hlev⟩ : ∃ lev : ι → ℕ, ∀ e, (∃ k, Reach n B b₀ k e) →
      Reach n B b₀ (lev e) e ∧ ∀ j, Reach n B b₀ j e → lev e ≤ j := by
    have : ∀ e, ∃ k, (∃ k, Reach n B b₀ k e) →
        Reach n B b₀ k e ∧ ∀ j, Reach n B b₀ j e → k ≤ j := by
      intro e
      by_cases h : ∃ k, Reach n B b₀ k e
      · obtain ⟨k, hk⟩ := lev_spec e h
        exact ⟨k, fun _ ↦ hk⟩
      · exact ⟨0, fun h' ↦ absurd h' h⟩
    choose lev hlev using this
    exact ⟨lev, hlev⟩
  -- the chain to the walls of level `k`
  have main : ∀ k : ℕ, ∀ c ∈ B, (∃ j, Reach n B b₀ j c) → lev c = k → c ≠ b₀ →
      ∃ u₀, n b₀ u₀ ≠ 0 ∧ ∃ P ⊆ B.erase b₀, ∃ f g : ι → Walls.Cell 2, c ∈ P ∧
        (∀ e ∈ P, (∃ j, Reach n B b₀ j e) ∧ lev e ≤ k ∧ n e (f e) ≠ 0) ∧
        (∀ e ∈ P, e ≠ c → n e (g e) ≠ 0) ∧ Set.InjOn lev P ∧
        ∀ x, n c x ≠ 0 → Groups.gap x u₀ ≤
          D c + ∑ e ∈ P.erase c, (D e + Groups.load n B (f e) + Groups.load n B (g e)) +
            Groups.load n B (f c) + Groups.load n B u₀ := by
    intro k
    induction k with
    | zero =>
      intro c _ h z ne
      have := (hlev c h).1
      rw [z] at this
      exact absurd this ne
    | succ k ih =>
      intro c cB h lk ne
      have reach := (hlev c h).1
      rw [lk] at reach
      obtain ⟨b, rb, link⟩ := reach
      obtain ⟨bB, -, u, u', nu, nu', d⟩ := link
      have du : Groups.gap u' u ≤ Groups.load n B u + Groups.load n B u' := by
        have a := root_le_self (Groups.load n B u)
        have a' := root_le_self (Groups.load n B u')
        have le : dist u u' ≤ ((Groups.load n B u + Groups.load n B u' : ℕ) : ℝ) := by
          push_cast
          linarith
        rw [dist_comm, Groups.dist_eq_gap] at le
        exact_mod_cast le
      have hb : ∃ j, Reach n B b₀ j b := ⟨k, rb⟩
      have lb : lev b ≤ k := (hlev b hb).2 k rb
      have lb' : lev b = k := by
        refine le_antisymm lb ?_
        have : Reach n B b₀ (lev b + 1) c :=
          ⟨b, (hlev b hb).1, bB, cB, u, u', nu, nu', d⟩
        have := (hlev c h).2 _ this
        omega
      by_cases zero : b = b₀
      · refine ⟨u, zero ▸ nu, {c}, singleton_subset_iff.2 (mem_erase.2 ⟨ne, cB⟩),
          fun _ ↦ u', fun _ ↦ u', mem_singleton_self _, fun e he ↦ ?_,
          fun e he q ↦ absurd (mem_singleton.1 he) q, ?_, fun y hy ↦ ?_⟩
        · rw [mem_singleton.1 he]
          exact ⟨h, lk.le, nu'⟩
        · rw [coe_singleton]
          exact Set.injOn_singleton _ _
        have one := diam c cB ne y u' hy nu'
        have tri : Groups.gap y u ≤ Groups.gap y u' + Groups.gap u' u := by
          have := dist_triangle y u' u
          simp only [Groups.dist_eq_gap] at this
          exact_mod_cast this
        rw [erase_singleton, sum_empty, add_zero]
        dsimp only
        omega
      obtain ⟨u₀, n0, P, sub, f, g, bP, prop, gs, inj, bound⟩ := ih b bB hb lb' zero
      have cP : c ∉ P := fun m ↦ by
        have := (prop c m).2.1
        omega
      have fresh : ∀ e ∈ P, e ≠ c := fun e m q ↦ cP (q ▸ m)
      refine ⟨u₀, n0, insert c P, insert_subset (mem_erase.2 ⟨ne, cB⟩) sub,
        Function.update f c u', Function.update (Function.update g b u) c u',
        mem_insert_self _ _, fun e he ↦ ?_, fun e he q ↦ ?_, ?_, fun y hy ↦ ?_⟩
      · rcases mem_insert.1 he with q | q
        · rw [q, Function.update_self]
          exact ⟨h, lk.le, nu'⟩
        · rw [Function.update_of_ne (fresh e q)]
          obtain ⟨a₁, a₂, a₃⟩ := prop e q
          exact ⟨a₁, by omega, a₃⟩
      · have m := (mem_insert.1 he).resolve_left q
        rw [Function.update_of_ne q]
        by_cases eb : e = b
        · rw [eb, Function.update_self]
          exact nu
        · rw [Function.update_of_ne eb]
          exact gs e m eb
      · rw [coe_insert, Set.injOn_insert (by simpa using cP)]
        refine ⟨inj, ?_⟩
        rintro ⟨e, m, q⟩
        have := (prop e m).2.1
        omega
      have one := diam c cB ne y u' hy nu'
      have two := bound u nu
      have tri : Groups.gap y u₀ ≤ Groups.gap y u' + Groups.gap u' u + Groups.gap u u₀ := by
        have := dist_triangle4 y u' u u₀
        simp only [Groups.dist_eq_gap] at this
        exact_mod_cast this
      have bc : b ≠ c := fresh b bP
      have split : ∑ e ∈ P, (D e + Groups.load n B (Function.update f c u' e) +
            Groups.load n B (Function.update (Function.update g b u) c u' e)) =
          (D b + Groups.load n B (f b) + Groups.load n B u) +
            ∑ e ∈ P.erase b, (D e + Groups.load n B (f e) + Groups.load n B (g e)) := by
        rw [← add_sum_erase _ _ bP]
        congr 1
        · rw [Function.update_of_ne bc, Function.update_of_ne bc, Function.update_self]
        · refine sum_congr rfl fun e he ↦ ?_
          obtain ⟨eb, m⟩ := mem_erase.1 he
          rw [Function.update_of_ne (fresh e m), Function.update_of_ne (fresh e m),
            Function.update_of_ne eb]
      rw [erase_insert cP, split, Function.update_self]
      omega
  obtain ⟨u₀, n0, P, sub, f, g, cP, prop, gs, inj, bound⟩ := main (lev c) c cB ex rfl ne
  obtain ⟨g', hg'⟩ : ∃ g' : ι → Walls.Cell 2, g' = Function.update g c (f c) := ⟨_, rfl⟩
  have gn : ∀ e ∈ P, n e (g' e) ≠ 0 := by
    intro e he
    by_cases q : e = c
    · rw [hg', q, Function.update_self]
      exact (prop c cP).2.2
    · rw [hg', Function.update_of_ne q]
      exact gs e he q
  -- along a shortest chain a cell occurs for at most two walls
  have two : ∀ φ : ι → Walls.Cell 2, (∀ e ∈ P, n e (φ e) ≠ 0) →
      ∀ u, (P.filter fun e ↦ φ e = u).card ≤ 2 := by
    intro φ hφ u
    by_contra many
    rw [not_le, two_lt_card] at many
    obtain ⟨e₁, m₁, e₂, m₂, e₃, m₃, n12, n13, n23⟩ := many
    have close : ∀ e ∈ P.filter (fun e ↦ φ e = u), ∀ e' ∈ P.filter (fun e ↦ φ e = u),
        lev e' ≤ lev e + 1 := by
      intro e he e' he'
      obtain ⟨he, q⟩ := mem_filter.1 he
      obtain ⟨he', q'⟩ := mem_filter.1 he'
      have nu := hφ e he
      have nu' := hφ e' he'
      rw [q] at nu
      rw [q'] at nu'
      have r := (hlev e (prop e he).1).1
      have step : Reach n B b₀ (lev e + 1) e' :=
        ⟨e, r, link_of_common (mem_erase.1 (sub he)).2 (mem_erase.1 (sub he')).2 nu nu'⟩
      exact (hlev e' (prop e' he').1).2 _ step
    have ne : ∀ e ∈ P.filter (fun e ↦ φ e = u), ∀ e' ∈ P.filter (fun e ↦ φ e = u),
        e ≠ e' → lev e ≠ lev e' := fun e he e' he' q l ↦
      q (inj (mem_filter.1 he).1 (mem_filter.1 he').1 l)
    have a := close e₁ m₁ e₂ m₂
    have b := close e₂ m₂ e₁ m₁
    have c := close e₁ m₁ e₃ m₃
    have d := close e₃ m₃ e₁ m₁
    have e := close e₂ m₂ e₃ m₃
    have f' := close e₃ m₃ e₂ m₂
    have x := ne e₁ m₁ e₂ m₂ n12
    have y := ne e₁ m₁ e₃ m₃ n13
    have z := ne e₂ m₂ e₃ m₃ n23
    omega
  refine ⟨u₀, n0, P, sub, f, g', fun e he ↦ ⟨(prop e he).2.2, gn e he⟩,
    two f (fun e he ↦ (prop e he).2.2), two g' gn, ?_⟩
  refine (bound x hx).trans ?_
  have split : ∑ e ∈ P, (D e + Groups.load n B (f e) + Groups.load n B (g' e)) =
      (D c + Groups.load n B (f c) + Groups.load n B (f c)) +
        ∑ e ∈ P.erase c, (D e + Groups.load n B (f e) + Groups.load n B (g e)) := by
    rw [← add_sum_erase _ _ cP]
    congr 1
    · rw [hg', Function.update_self]
    · refine sum_congr rfl fun e he ↦ ?_
      rw [hg', Function.update_of_ne (mem_erase.1 he).1]
  rw [split]
  omega

end ColdIsing.Stepped
