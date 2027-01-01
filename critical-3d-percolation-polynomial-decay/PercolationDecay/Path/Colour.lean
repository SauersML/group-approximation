/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercolationDecay.Path.Assoc
public import PercolationDecay.Path.Scalar

/-!
# Colourings of open clusters

Colour the vertices of `S` red or blue so that no open path joins a blue vertex
to a red one or to `A`. Weighting configurations by the number of such
colourings, the probability that `T` misses `S` is at most the cube root of
the unweighted probability. After Yu Feng, arXiv:2612.24674.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators Classical

namespace PercolationDecay.Net

variable {V E : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
variable {ends : E → V × V} {ω : E → Bool} {S A T : Set V} {σ : V → Bool}

/-- `σ` marks the blue vertices. -/
def Legal (ends : E → V × V) (S A : Set V) (ω : E → Bool) (σ : V → Bool) : Prop :=
  (∀ v, σ v = true → v ∈ S) ∧
  (∀ v u, σ v = true → Conn ends ω u v → u ∉ A) ∧
  (∀ v u, σ v = true → Conn ends ω u v → u ∈ S → σ u = true)

/-- `y` is joined to a blue vertex. -/
def Blue (ends : E → V × V) (ω : E → Bool) (σ : V → Bool) (y : V) : Prop :=
  ∃ v, σ v = true ∧ Conn ends ω y v

/-- The number of legal colourings. -/
noncomputable def count (ends : E → V × V) (S A : Set V) (ω : E → Bool) : ℝ :=
  ∑ σ : V → Bool, ind (Legal ends S A ω σ)

theorem one_le_count : 1 ≤ count ends S A ω := by
  have h : Legal ends S A ω (fun _ => false) :=
    ⟨fun v h => by simp at h, fun v u h => by simp at h, fun v u h => by simp at h⟩
  have := single_le_sum (f := fun σ => ind (Legal ends S A ω σ))
    (fun σ _ => ind_nonneg _) (mem_univ (fun _ => false))
  simpa [count, ind_true h] using this

theorem count_union_le : count ends S (A ∪ T) ω ≤ count ends S A ω :=
  sum_le_sum fun σ _ => ind_mono fun h =>
    ⟨h.1, fun v u hv c hu => h.2.1 v u hv c (Or.inl hu), h.2.2⟩

theorem count_union_eq (h : Sep ends T S ω) : count ends S (A ∪ T) ω = count ends S A ω := by
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  refine propext ⟨fun hl => ⟨hl.1, fun v u hv c hu => hl.2.1 v u hv c (Or.inl hu), hl.2.2⟩,
    fun hl => ⟨hl.1, fun v u hv c hu => ?_, hl.2.2⟩⟩
  rcases hu with hu | hu
  · exact hl.2.1 v u hv c hu
  · exact h v (hl.1 v hv) ⟨u, hu, c⟩

/-- Among the legal colourings, `y` is blue in exactly half, if it can be. -/
theorem count_blue (y : V) :
    2 * ∑ σ : V → Bool, ind (Legal ends S A ω σ ∧ Blue ends ω σ y)
      = count ends S A ω * ind (Reach ends {y} ω ∈ {P : V → Prop | (∃ s ∈ S, P s) ∧
          ∀ a ∈ A, ¬ P a}) := by
  have hR : ∀ v, Reach ends {y} ω v ↔ Conn ends ω y v := fun v => by
    simp [Reach]
  by_cases h : (∃ s ∈ S, Conn ends ω y s) ∧ ∀ a ∈ A, ¬ Conn ends ω y a
  swap
  · rw [ind_false, mul_zero]
    · rw [sum_eq_zero, mul_zero]
      intro σ _
      refine ind_false fun ⟨hl, v, hv, c⟩ => h ⟨⟨v, hl.1 v hv, c⟩, fun a ha ca => ?_⟩
      exact hl.2.1 v a hv (ca.symm.trans c) ha
    · simpa only [Set.mem_setOf_eq, hR] using h
  have h' : Reach ends {y} ω ∈ {P : V → Prop | (∃ s ∈ S, P s) ∧ ∀ a ∈ A, ¬ P a} := by
    simpa only [Set.mem_setOf_eq, hR] using h
  rw [ind_true h', mul_one]
  obtain ⟨⟨s, hs, cs⟩, hA⟩ := h
  let flip : (V → Bool) → (V → Bool) := fun σ v =>
    if v ∈ S ∧ Conn ends ω y v then !σ v else σ v
  have hflip : Function.Involutive flip := by
    intro σ
    funext v
    by_cases hv : v ∈ S ∧ Conn ends ω y v <;> simp [flip, hv]
  -- all vertices of `S` in the cluster of `y` have one colour
  have same : ∀ σ, Legal ends S A ω σ → ∀ u v, u ∈ S → v ∈ S → Conn ends ω y u →
      Conn ends ω y v → σ u = σ v := by
    intro σ hl u v hu hv cu cv
    rcases hb : σ u with - | -
    · rcases hb' : σ v with - | -
      · rfl
      · have := hl.2.2 v u hb' (cu.symm.trans cv) hu
        rw [hb] at this
        exact this
    · exact (hl.2.2 u v hb (cv.symm.trans cu) hv).symm
  have legal : ∀ σ, Legal ends S A ω σ → Legal ends S A ω (flip σ) := by
    intro σ hl
    have inC : ∀ v u, flip σ v = true → Conn ends ω u v →
        (Conn ends ω y v → v ∈ S ∧ u ∉ A ∧ (u ∈ S → flip σ u = true)) ∧
        (¬ Conn ends ω y v → v ∈ S ∧ u ∉ A ∧ (u ∈ S → flip σ u = true)) := by
      intro v u hv c
      constructor
      · intro cy
        have cu : Conn ends ω y u := cy.trans c.symm
        have hvS : v ∈ S := by
          by_contra hvS
          rw [show flip σ v = σ v by simp [flip, hvS]] at hv
          exact hvS (hl.1 v hv)
        refine ⟨hvS, fun hu => hA u hu cu, fun hu => ?_⟩
        rw [show flip σ v = !σ v by simp [flip, hvS, cy]] at hv
        rw [show flip σ u = !σ u by simp [flip, hu, cu], same σ hl u v hu hvS cu cy]
        exact hv
      · intro cy
        have cu : ¬ Conn ends ω y u := fun cu => cy (cu.trans c)
        rw [show flip σ v = σ v by simp [flip, cy]] at hv
        refine ⟨hl.1 v hv, hl.2.1 v u hv c, fun hu => ?_⟩
        rw [show flip σ u = σ u by simp [flip, cu]]
        exact hl.2.2 v u hv c hu
    have all : ∀ v u, flip σ v = true → Conn ends ω u v →
        v ∈ S ∧ u ∉ A ∧ (u ∈ S → flip σ u = true) := by
      intro v u hv c
      by_cases cy : Conn ends ω y v
      · exact (inC v u hv c).1 cy
      · exact (inC v u hv c).2 cy
    exact ⟨fun v hv => (all v v hv (.refl _ _ _)).1, fun v u hv c => (all v u hv c).2.1,
      fun v u hv c => (all v u hv c).2.2⟩
  have blue : ∀ σ, Legal ends S A ω σ → (Blue ends ω (flip σ) y ↔ ¬ Blue ends ω σ y) := by
    intro σ hl
    have key : ∀ τ, Legal ends S A ω τ → (Blue ends ω τ y ↔ τ s = true) := by
      intro τ hτ
      constructor
      · rintro ⟨v, hv, c⟩
        rw [same τ hτ s v hs (hτ.1 v hv) cs c]
        exact hv
      · exact fun h => ⟨s, h, cs⟩
    rw [key _ (legal σ hl), key σ hl]
    simp [flip, hs, cs]
  have swap : ∑ σ : V → Bool, ind (Legal ends S A ω σ ∧ Blue ends ω σ y)
      = ∑ σ : V → Bool, ind (Legal ends S A ω σ ∧ ¬ Blue ends ω σ y) := by
    rw [← Equiv.sum_comp hflip.toPerm]
    refine sum_congr rfl fun σ _ => ?_
    congr 1
    show (Legal ends S A ω (flip σ) ∧ Blue ends ω (flip σ) y) = _
    refine propext ⟨fun ⟨hl, hb⟩ => ?_, fun ⟨hl, hb⟩ => ⟨legal σ hl, (blue σ hl).2 hb⟩⟩
    have hl' : Legal ends S A ω σ := by
      have := legal _ hl
      rwa [hflip σ] at this
    exact ⟨hl', (blue σ hl').1 hb⟩
  rw [two_mul]
  nth_rewrite 2 [swap]
  rw [count, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  by_cases hl : Legal ends S A ω σ <;> by_cases hb : Blue ends ω σ y <;>
    simp [ind, hl, hb]

end PercolationDecay.Net
