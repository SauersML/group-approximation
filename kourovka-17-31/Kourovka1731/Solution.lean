/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Solvable
public import Kourovka1731.Conjugates

/-!
# Kourovka Notebook, Problem 17.31: the proof

The statement is the one of `Kourovka1731/Challenge.lean`. The two parts of the proof are in
`Kourovka1731/Conjugates.lean` and `Kourovka1731/Preorder.lean`.

Suppose that `G` is nontrivial, soluble and right-orderable, and that `G` has finite abelianization.
By the first part some finitely generated nontrivial subgroup of `G` has no nonzero additive map to
the real numbers. This subgroup is soluble and right-orderable, so by the second part it has one.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `Kourovka1731/Challenge.lean` and `Kourovka1731/Solution.lean`)

set_option autoImplicit false

namespace Kourovka1731

/-- The group `G` is right-orderable: there is a strict total order `lt` on `G` that is invariant
under multiplication from the right. The four conditions say that `lt` is irreflexive, that it is
transitive, that any two different elements are comparable, and that `a < b` implies
`a * c < b * c`. -/
def RightOrderable (G : Type*) [Group G] : Prop :=
  ∃ lt : G → G → Prop,
    (∀ a : G, ¬ lt a a) ∧
    (∀ a b c : G, lt a b → lt b c → lt a c) ∧
    (∀ a b : G, a ≠ b → lt a b ∨ lt b a) ∧
    (∀ a b c : G, lt a b → lt (a * c) (b * c))

-- END SHARED BLOCK

open scoped commutatorElement

/-- Taking inverses turns a right order on `G` into a left order on each subgroup. -/
theorem leftPreorder_of_lt {G : Type*} [Group G] {lt : G → G → Prop}
    (htrans : ∀ a b c : G, lt a b → lt b c → lt a c)
    (htotal : ∀ a b : G, a ≠ b → lt a b ∨ lt b a)
    (hmul : ∀ a b c : G, lt a b → lt (a * c) (b * c)) (K : Subgroup G) :
    LeftPreorder (fun a b : K => a = b ∨ lt (a : G)⁻¹ (b : G)⁻¹) where
  refl _ := Or.inl rfl
  trans a b c := by
    rintro (rfl | h1) (rfl | h2)
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · exact Or.inr (htrans _ _ _ h1 h2)
  total a b := by
    by_cases h : a = b
    · exact Or.inl (Or.inl h)
    · have h1 : (a : G)⁻¹ ≠ (b : G)⁻¹ := fun h2 => h (Subtype.ext (inv_injective h2))
      rcases htotal _ _ h1 with h2 | h2
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inr h2)
  mul g a b := by
    rintro (rfl | h)
    · exact Or.inl rfl
    · right
      change lt ((g : G) * (a : G))⁻¹ ((g : G) * (b : G))⁻¹
      rw [mul_inv_rev, mul_inv_rev]
      exact hmul _ _ _ h

/-- The derived series of a subgroup lies in the derived series of the group. -/
theorem coe_mem_der {G : Type*} [Group G] (K : Subgroup G) (n : ℕ) :
    ∀ k ∈ der K n, (k : G) ∈ der G n := by
  induction n with
  | zero => exact fun k _ => Subgroup.mem_top (k : G)
  | succ n ih =>
    have h : der K (n + 1) ≤ (der G (n + 1)).comap K.subtype := by
      change (⁅der K n, der K n⁆ : Subgroup K) ≤ _
      rw [Subgroup.commutator_le]
      intro a ha b hb
      have e : ((⁅a, b⁆ : K) : G) = ⁅(a : G), (b : G)⁆ := rfl
      rw [Subgroup.mem_comap]
      change ((⁅a, b⁆ : K) : G) ∈ ⁅der G n, der G n⁆
      rw [e]
      exact Subgroup.commutator_mem_commutator (ih a ha) (ih b hb)
    exact fun _ hk => h hk

theorem der_eq_derivedSeries (G : Type*) [Group G] (n : ℕ) :
    der G n = Subgroup.derivedSeries G n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ⁅der G n, der G n⁆ = ⁅Subgroup.derivedSeries G n, Subgroup.derivedSeries G n⁆
    rw [ih]

/-- **Kourovka Notebook, Problem 17.31.** A nontrivial soluble right-orderable group has infinite
quotient by its derived subgroup. So the answer to the printed question is no. -/
theorem kourovka_17_31 {G : Type*} [Group G] (nontrivial : Nontrivial G)
    (soluble : Group.IsSolvable G) (orderable : RightOrderable G) :
    Infinite (G ⧸ commutator G) := by
  by_contra hinf
  have hfin : Finite (G ⧸ commutator G) := not_infinite_iff_finite.1 hinf
  have hder : der G 1 = commutator G := rfl
  obtain ⟨n, hn⟩ := soluble.solvable
  rw [← der_eq_derivedSeries] at hn
  obtain ⟨lt, irrefl, trans, total, mul⟩ := orderable
  obtain ⟨S, hS, ⟨s, hs, hs1⟩, hno⟩ := exists_finite_no_hom hn (by rw [hder]; exact hfin)
  -- the finitely generated subgroup and its left order
  have hP := leftPreorder_of_lt trans total mul (Subgroup.closure S)
  have triv : ∀ k : Subgroup.closure S,
      Triv (fun a b : Subgroup.closure S => a = b ∨ lt (a : G)⁻¹ (b : G)⁻¹) k → k = 1 := by
    rintro k ⟨h1 | h1, h2⟩
    · exact h1
    · rcases h2 with h2 | h2
      · exact h2.symm
      · exact absurd (trans _ _ _ h1 h2) (irrefl _)
  have hnt : ∃ k : Subgroup.closure S,
      ¬ Triv (fun a b : Subgroup.closure S => a = b ∨ lt (a : G)⁻¹ (b : G)⁻¹) k := by
    refine ⟨⟨s, Subgroup.subset_closure hs⟩, fun h => hs1 ?_⟩
    exact congrArg Subtype.val (triv _ h)
  have hder1 : ∀ k ∈ der (Subgroup.closure S) n,
      Triv (fun a b : Subgroup.closure S => a = b ∨ lt (a : G)⁻¹ (b : G)⁻¹) k := by
    intro k hk
    have h1 := coe_mem_der _ n k hk
    rw [hn, Subgroup.mem_bot] at h1
    have h2 : k = 1 := Subtype.ext h1
    exact ⟨Or.inl h2, Or.inl h2.symm⟩
  have hfg : (((↑) : Subgroup.closure S → G) ⁻¹' S).Finite :=
    hS.preimage Subtype.val_injective.injOn
  obtain ⟨φ, hφ, k, hk⟩ :=
    hasHom_of_preorder hfg Subgroup.closure_closure_coe_preimage n _ hP hnt hder1
  -- the additive map, extended by zero to all of `G`
  have hext : ∀ x : Subgroup.closure S,
      Function.extend (Subtype.val : Subgroup.closure S → G) φ 0 (x : G) = φ x :=
    fun x => Subtype.val_injective.extend_apply φ 0 x
  have h0 := hno (Function.extend (Subtype.val : Subgroup.closure S → G) φ 0)
    (fun b hb c hc => by
      have h1 := hext ((⟨b, hb⟩ : Subgroup.closure S) * (⟨c, hc⟩ : Subgroup.closure S))
      have h2 := hext ⟨b, hb⟩
      have h3 := hext ⟨c, hc⟩
      rw [hφ, ← h2, ← h3] at h1
      exact h1) k k.2
  exact hk ((hext k).symm.trans h0)

end Kourovka1731
