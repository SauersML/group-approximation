/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Solvable
public import Kourovka1731.Conjugates

/-!
# Kourovka Notebook, Problem 17.31: the proofs

The two statements are those of `Kourovka1731/Challenge.lean`. The two parts of the proof are in
`Kourovka1731/Conjugates.lean` and `Kourovka1731/Preorder.lean`.

Suppose that `G` is nontrivial, soluble and right-orderable, and that `G` has finite abelianization.
By the general theorem, with `K = G` and `X = {x}` for some `x ≠ 1`, a nontrivial finitely generated
subgroup of `G` has finite abelianization, so it has no nonzero additive map to the real numbers.
But this subgroup is soluble and right-orderable, so by the second part it has one.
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

/-- Some term of the derived series of a soluble subgroup is trivial. -/
theorem exists_der_eq_bot {G : Type*} [Group G] (K : Subgroup G) [hK : Group.IsSolvable K] :
    ∃ n : ℕ, der K n = ⊥ := by
  have h : ∀ n : ℕ, der K n = (Subgroup.derivedSeries K n).map K.subtype := by
    intro n
    induction n with
    | zero =>
      change K = (Subgroup.derivedSeries K 0).map K.subtype
      rw [Subgroup.derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    | succ n ih =>
      change ⁅der K n, der K n⁆ = (Subgroup.derivedSeries K (n + 1)).map K.subtype
      rw [Subgroup.derivedSeries_succ, Subgroup.map_commutator, ← ih]
  obtain ⟨n, hn⟩ := hK.solvable
  exact ⟨n, by rw [h n, hn, Subgroup.map_bot]⟩

/-- **The general form of the new step.** Let `G` be a group with finite abelianization, and let `K`
be a soluble normal subgroup of `G` such that `G ⧸ K` is finitely generated. Then every finite
subset `X` of `G` lies in a finitely generated subgroup `H` of `G` whose abelianization is finite
and has the same exponent as the abelianization of `G`. -/
theorem exists_fg_subgroup_finite_abelianization {G : Type*} [Group G] (K : Subgroup G) [K.Normal]
    (soluble : Group.IsSolvable K) (fg : Group.FG (G ⧸ K)) (finite : Finite (G ⧸ commutator G))
    {X : Set G} (hX : X.Finite) :
    ∃ H : Subgroup G, X ⊆ (H : Set G) ∧ H.FG ∧ Finite (H ⧸ commutator H) ∧
      Monoid.exponent (H ⧸ commutator H) = Monoid.exponent (G ⧸ commutator G) := by
  obtain ⟨n, hn⟩ := exists_der_eq_bot K
  exact exists_fg_of_der K hn fg finite hX

/-- **Kourovka Notebook, Problem 17.31.** A nontrivial soluble right-orderable group has infinite
quotient by its derived subgroup. So the answer to the printed question is no. -/
theorem kourovka_17_31 {G : Type*} [Group G] (nontrivial : Nontrivial G)
    (soluble : Group.IsSolvable G) (orderable : RightOrderable G) :
    Infinite (G ⧸ commutator G) := by
  by_contra hinf
  have hfin : Finite (G ⧸ commutator G) := not_infinite_iff_finite.1 hinf
  have hsub : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  have hfg : Group.FG (G ⧸ (⊤ : Subgroup G)) := Group.fg_iff_monoid_fg.2 Monoid.fg_of_finite
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  obtain ⟨H, hxH, hH, hab, -⟩ := exists_fg_subgroup_finite_abelianization (⊤ : Subgroup G)
    inferInstance hfg hfin (Set.finite_singleton x)
  obtain ⟨S, hcl, hS⟩ := Group.fg_iff.1 ((Group.fg_iff_subgroup_fg H).2 hH)
  obtain ⟨n, hn⟩ := exists_der_eq_bot (⊤ : Subgroup H)
  obtain ⟨lt, irrefl, trans, total, mul⟩ := orderable
  -- the left order on the finitely generated subgroup
  have hP := leftPreorder_of_lt trans total mul H
  have triv : ∀ k : H, Triv (fun a b : H => a = b ∨ lt (a : G)⁻¹ (b : G)⁻¹) k → k = 1 := by
    rintro k ⟨h1 | h1, h2⟩
    · exact h1
    · rcases h2 with h2 | h2
      · exact h2.symm
      · exact absurd (trans _ _ _ h1 h2) (irrefl _)
  have hnt : ∃ k : H, ¬ Triv (fun a b : H => a = b ∨ lt (a : G)⁻¹ (b : G)⁻¹) k :=
    ⟨⟨x, hxH (Set.mem_singleton x)⟩, fun h => hx (congrArg Subtype.val (triv _ h))⟩
  have hder : ∀ k ∈ der (⊤ : Subgroup H) n,
      Triv (fun a b : H => a = b ∨ lt (a : G)⁻¹ (b : G)⁻¹) k := by
    intro k hk
    rw [hn, Subgroup.mem_bot] at hk
    exact ⟨Or.inl hk, Or.inl hk.symm⟩
  exact not_hasHom hab (hasHom_of_preorder hS hcl n _ hP hnt hder)

end Kourovka1731
