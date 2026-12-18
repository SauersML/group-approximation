/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Sub

/-!
# Closed parts of a complex, one element after the other

If `L` is a closed part of the good complex `K` and not all of `K`, then there is a closed part of
`K` with exactly one element more than `L` (`DirCx.Incl.exists_step`): add an element of the
smallest dimension that is missing. If nothing is missing, the inclusion has an inverse
(`DirCx.Incl.exists_inverse`).

The notions are R. Steiner's, *Omega-categories and chain complexes*, arXiv:math/0403237, sections 2
and 3.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

namespace DirCx

variable {L K : DirCx} (i : Incl L K)

/-- An inclusion that reaches every element has an inverse. -/
theorem Incl.exists_inverse (h : Function.Surjective i.toFun) :
    ∃ j : Incl K L, i.trans j = Incl.refl L ∧ j.trans i = Incl.refl K := by
  choose j hj using h
  have hj' : ∀ a, j (i.toFun a) = a := fun a => i.inj (hj _)
  exact ⟨{ toFun := j
           inj := fun c c' e => by rw [← hj c, e, hj]
           dim_eq := fun c => by rw [← i.dim_eq, hj]
           bd_eq := fun e c c' => by rw [← i.bd_eq, hj, hj]
           closed := fun _ _ a _ => ⟨i.toFun a, hj' a⟩ },
    Incl.ext' hj', Incl.ext' hj⟩

/-- If something is missing, there is a closed part with exactly one element more. -/
theorem Incl.exists_step (hK : K.Good) (h : ¬Function.Surjective i.toFun) :
    ∃ (M : DirCx) (_ : M.Good) (i' : Incl L M) (j : Incl M K) (b : M.B),
      (∀ a, a ∈ Set.range i'.toFun ↔ a ≠ b) ∧ i'.trans j = i ∧
        Fintype.card M.B = Fintype.card L.B + 1 := by
  classical
  obtain ⟨b₀, hb₀⟩ := not_forall.1 h
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun c => c ∉ Set.range i.toFun) K.dim
    ⟨b₀, Finset.mem_filter.2 ⟨Finset.mem_univ b₀, hb₀⟩⟩
  have hbi : b ∉ Set.range i.toFun := (Finset.mem_filter.1 hb).2
  obtain ⟨S, hmem, hcard⟩ : ∃ S : Finset K.B, (∀ c, c ∈ S ↔ c = b ∨ c ∈ Set.range i.toFun) ∧
      S.card = Fintype.card L.B + 1 := by
    have hmap : ∀ c : K.B, c ∈ Finset.univ.map ⟨i.toFun, i.inj⟩ ↔ c ∈ Set.range i.toFun := by
      intro c
      constructor
      · intro hc
        obtain ⟨a, -, ha⟩ := Finset.mem_map.1 hc
        exact ⟨a, ha⟩
      · rintro ⟨a, ha⟩
        exact Finset.mem_map.2 ⟨a, Finset.mem_univ a, ha⟩
    refine ⟨insert b (Finset.univ.map ⟨i.toFun, i.inj⟩), fun c => ?_, ?_⟩
    · rw [Finset.mem_insert, hmap]
    · rw [Finset.card_insert_of_notMem fun hc => hbi ((hmap b).1 hc), Finset.card_map,
        Finset.card_univ]
  have hS : K.Closed (fun c => c ∈ S) := by
    refine fun e c a (hc : c ∈ S) hca => ?_
    by_contra haS
    have ha : a ∉ Set.range i.toFun := fun ha => haS ((hmem a).2 (Or.inr ha))
    rcases (hmem c).1 hc with rfl | ⟨a', rfl⟩
    · have h1 := K.bd_dim e _ _ hca
      have h2 := hmin a (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩)
      omega
    · exact ha (i.closed e a' a hca)
  have hcS : Fintype.card (K.sub (fun c => c ∈ S) hS).B = S.card :=
    (Fintype.card_congr (α := (K.sub (fun c => c ∈ S) hS).B) (β := {c // c ∈ S})
      (Equiv.refl _)).trans (Fintype.card_coe S)
  have hi : ∀ a, i.toFun a ∈ S := fun a => (hmem _).2 (Or.inr ⟨a, rfl⟩)
  refine ⟨K.sub (fun c => c ∈ S) hS, sub_good hS hK, i.toSub hS hi, subIncl hS,
    ⟨b, (hmem b).2 (Or.inl rfl)⟩, fun a => ⟨?_, fun hab => ?_⟩, i.toSub_trans hS hi,
    hcS.trans hcard⟩
  · rintro ⟨a', rfl⟩ hab
    exact hbi ⟨a', congrArg Subtype.val hab⟩
  · rcases (hmem a.1).1 a.2 with h1 | ⟨a', ha'⟩
    · exact absurd (Subtype.ext h1) hab
    · exact ⟨a', Subtype.ext ha'⟩

end DirCx

end HenryConjecture641.Lib
