/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NeverBoundedRetreatDepth.Defs

/-!
# Word length

The distance in the Cayley graph is the length of a shortest word in the generators and their
inverses. Also: a criterion for a component to be finite, and the fact that the set in the
definition of the retreat depth is not empty.
-/

@[expose] public section

set_option autoImplicit false

namespace NeverBoundedRetreatDepth

open SimpleGraph

variable {G : Type*} [Group G] {S : Set G}

/-- `s` is a generator or the inverse of one. -/
def IsLetter (S : Set G) (s : G) : Prop := s ∈ S ∨ s⁻¹ ∈ S

lemma IsLetter.inv {s : G} (h : IsLetter S s) : IsLetter S s⁻¹ := by
  rcases h with h | h
  · exact Or.inr (by rwa [inv_inv])
  · exact Or.inl h

lemma isLetter_of_adj {u v : G} (h : (mulCayley S).Adj u v) : IsLetter S (u⁻¹ * v) := by
  rw [mulCayley_adj] at h
  rcases h.2 with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    rwa [mul_inv_rev, inv_inv]

lemma adj_mul {u s : G} (h : IsLetter S s) (hs : s ≠ 1) : (mulCayley S).Adj u (u * s) := by
  rw [mulCayley_adj]
  refine ⟨fun e => hs (left_eq_mul.1 e), ?_⟩
  rcases h with h | h
  · refine Or.inl ?_
    rwa [inv_mul_cancel_left]
  · refine Or.inr ?_
    rwa [mul_inv_rev, inv_mul_cancel_right]

/-- A walk gives a word. -/
lemma exists_word_of_walk {u v : G} (p : (mulCayley S).Walk u v) :
    ∃ l : List G, (∀ s ∈ l, IsLetter S s) ∧ u * l.prod = v ∧ l.length = p.length := by
  induction p with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | @cons a b c h p ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih
    refine ⟨(a⁻¹ * b) :: l, ?_, ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact isLetter_of_adj h
      · exact h1 s hs
    · rw [List.prod_cons, ← mul_assoc, mul_inv_cancel_left, h2]
    · rw [List.length_cons, h3, Walk.length_cons]

/-- A word gives a walk that is not longer. -/
lemma exists_walk_of_word : ∀ l : List G, (∀ s ∈ l, IsLetter S s) → ∀ u v : G, u * l.prod = v →
    ∃ p : (mulCayley S).Walk u v, p.length ≤ l.length
  | [], _, u, v, h => by
    have e : u = v := by simpa using h
    subst e
    exact ⟨Walk.nil, le_rfl⟩
  | s :: l, hl, u, v, h => by
    have hl' : ∀ s ∈ l, IsLetter S s := fun t ht => hl t (List.mem_cons_of_mem s ht)
    rw [List.prod_cons, ← mul_assoc] at h
    by_cases hs : s = 1
    · rw [hs, mul_one] at h
      obtain ⟨p, hp⟩ := exists_walk_of_word l hl' u v h
      exact ⟨p, hp.trans (Nat.le_succ _)⟩
    · obtain ⟨p, hp⟩ := exists_walk_of_word l hl' (u * s) v h
      exact ⟨Walk.cons (adj_mul (hl s List.mem_cons_self) hs) p, Nat.succ_le_succ hp⟩

lemma wordLength_prod_le {l : List G} (hl : ∀ s ∈ l, IsLetter S s) :
    wordLength S l.prod ≤ l.length := by
  obtain ⟨p, hp⟩ := exists_walk_of_word l hl 1 l.prod (one_mul _)
  exact (dist_le p).trans hp

lemma exists_word (hS : Subgroup.closure S = ⊤) (g : G) :
    ∃ l : List G, (∀ s ∈ l, IsLetter S s) ∧ l.prod = g := by
  have hg : g ∈ Subgroup.closure S := by
    rw [hS]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    refine ⟨[x], fun s hs => ?_, by simp⟩
    rw [List.mem_singleton.1 hs]
    exact Or.inl hx
  | one => exact ⟨[], by simp, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, h1, h2⟩ := hx
    obtain ⟨m, h3, h4⟩ := hy
    refine ⟨l ++ m, fun s hs => ?_, by rw [List.prod_append, h2, h4]⟩
    rcases List.mem_append.1 hs with hs | hs
    · exact h1 s hs
    · exact h3 s hs
  | inv x _ hx =>
    obtain ⟨l, h1, h2⟩ := hx
    refine ⟨(l.map fun x => x⁻¹).reverse, fun s hs => ?_, by rw [← List.prod_inv_reverse, h2]⟩
    rw [List.mem_reverse, List.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact (h1 t ht).inv

lemma reachable_mulCayley (hS : Subgroup.closure S = ⊤) (u v : G) :
    (mulCayley S).Reachable u v := by
  obtain ⟨l, h1, h2⟩ := exists_word hS (u⁻¹ * v)
  obtain ⟨p, -⟩ := exists_walk_of_word l h1 u v (by rw [h2, mul_inv_cancel_left])
  exact ⟨p⟩

/-- Each element is the product of a word of length `|g|`. -/
lemma exists_geodesic (hS : Subgroup.closure S = ⊤) (g : G) :
    ∃ l : List G, (∀ s ∈ l, IsLetter S s) ∧ l.prod = g ∧ l.length = wordLength S g := by
  obtain ⟨p, hp⟩ := (reachable_mulCayley hS 1 g).exists_walk_length_eq_dist
  obtain ⟨l, h1, h2, h3⟩ := exists_word_of_walk p
  exact ⟨l, h1, by rwa [one_mul] at h2, h3.trans hp⟩

lemma wordLength_one : wordLength S (1 : G) = 0 := SimpleGraph.dist_self

lemma wordLength_letter_le {s : G} (h : IsLetter S s) : wordLength S s ≤ 1 := by
  have h1 := wordLength_prod_le (S := S) (l := [s]) (by simpa using h)
  simpa using h1

lemma wordLength_mul_le (hS : Subgroup.closure S = ⊤) (g h : G) :
    wordLength S (g * h) ≤ wordLength S g + wordLength S h := by
  obtain ⟨l, h1, h2, h3⟩ := exists_geodesic hS g
  obtain ⟨m, h4, h5, h6⟩ := exists_geodesic hS h
  have h7 : ∀ s ∈ l ++ m, IsLetter S s := by
    intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · exact h1 s hs
    · exact h4 s hs
  have h8 := wordLength_prod_le h7
  rwa [List.prod_append, h2, h5, List.length_append, h3, h6] at h8

lemma wordLength_inv_le (hS : Subgroup.closure S = ⊤) (g : G) :
    wordLength S g⁻¹ ≤ wordLength S g := by
  obtain ⟨l, h1, h2, h3⟩ := exists_geodesic hS g
  have h4 : ∀ s ∈ (l.map fun x => x⁻¹).reverse, IsLetter S s := by
    intro s hs
    rw [List.mem_reverse, List.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact (h1 t ht).inv
  have h5 := wordLength_prod_le h4
  rwa [← List.prod_inv_reverse, h2, List.length_reverse, List.length_map, h3] at h5

/-! ## Components -/

/-- If all edges that leave the finite set `X` end outside `A`, then the component in `A` of an
element of `X` is finite. -/
lemma not_inInfiniteComponent {A X : Set G} (hX : X.Finite) {x : G} (hx : x ∈ X)
    (h : ∀ y ∈ X, ∀ s, IsLetter S s → y * s ∉ X → y * s ∉ A) : ¬ InInfiniteComponent S A x := by
  rintro ⟨hxA, hinf⟩
  have hwalk : ∀ (a b : A), ((mulCayley S).induce A).Walk a b → a.1 ∈ X → b.1 ∈ X := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a b c hab p ih =>
      intro ha
      apply ih
      by_contra hb
      have h1 : (mulCayley S).Adj a.1 b.1 := induce_adj.1 hab
      have h2 := h a.1 ha (a.1⁻¹ * b.1) (isLetter_of_adj h1)
      rw [mul_inv_cancel_left] at h2
      exact h2 hb b.2
  refine hinf ((Set.Finite.preimage (f := fun a : A => a.1)
    Subtype.val_injective.injOn hX).subset ?_)
  intro b hb
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hb
  obtain ⟨p⟩ := hb.symm
  exact hwalk _ _ p hx

/-- The set in the definition of the retreat depth contains `|g|`. -/
lemma inInfiniteComponent_wordLength [Infinite G] (hS : Subgroup.closure S = ⊤) (g : G) :
    InInfiniteComponent S (ball S ((wordLength S g : ℤ) - (wordLength S g : ℕ) - 1))ᶜ g := by
  have hA : ∀ y : G, y ∈ (ball S ((wordLength S g : ℤ) - (wordLength S g : ℕ) - 1))ᶜ := by
    refine fun y => (Set.mem_compl_iff _ _).2 fun hy => ?_
    have h1 : (wordLength S y : ℤ) ≤ (wordLength S g : ℤ) - (wordLength S g : ℕ) - 1 := hy
    omega
  generalize (ball S ((wordLength S g : ℤ) - (wordLength S g : ℕ) - 1))ᶜ = A at hA ⊢
  have hwalk : ∀ u v : G, (mulCayley S).Walk u v →
      ((mulCayley S).induce A).Reachable ⟨u, hA u⟩ ⟨v, hA v⟩ := by
    intro u v p
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b c hab p ih =>
      have h1 : ((mulCayley S).induce A).Adj ⟨a, hA a⟩ ⟨b, hA b⟩ := induce_adj.2 hab
      exact h1.reachable.trans ih
  refine ⟨hA g, Set.infinite_of_injective_forall_mem (f := fun y : G => (⟨y, hA y⟩ : A)) ?_ ?_⟩
  · intro y z hyz
    exact congrArg Subtype.val hyz
  · intro y
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    obtain ⟨p⟩ := reachable_mulCayley hS y g
    exact hwalk y g p

/-- The retreat depth is attained. -/
lemma inInfiniteComponent_retreatDepth [Infinite G] (hS : Subgroup.closure S = ⊤) (g : G) :
    InInfiniteComponent S (ball S ((wordLength S g : ℤ) - (retreatDepth S g : ℕ) - 1))ᶜ g :=
  Nat.sInf_mem
    (s := {d : ℕ | InInfiniteComponent S (ball S ((wordLength S g : ℤ) - d - 1))ᶜ g})
    ⟨wordLength S g, inInfiniteComponent_wordLength hS g⟩

end NeverBoundedRetreatDepth
