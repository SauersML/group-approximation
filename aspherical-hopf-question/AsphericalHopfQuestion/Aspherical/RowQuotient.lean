/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Bridge
public import AsphericalHopfQuestion.Aspherical.RowStep

/-!
# The quotient of a row

`exists_rowQuotient`: let `A` be a subgroup of `Γ`, embedded in `C` by `f`, and let `χ : C → ℤ` and
the image of `A` form a row.  Let `N` be the kernel of `χ`, and kill the commutators of `A` in `N`.
This is a homomorphism `φ` from `N` onto a group `Q` with an acyclic kernel.  An element of `A` dies
exactly if the map `c` from `A` onto `ℤ` is trivial on it, and the conjugates of `A` by the elements
of height one die.  This is the form in which the geometry uses a row.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

/-- **The quotient of a row**, in the form for the geometry. -/
theorem exists_rowQuotient {Γ C : Type} [Group Γ] [Group C] {f : Γ →* C}
    (hf : Function.Injective f) {A : Subgroup Γ} {χ : C →* Multiplicative ℤ}
    (h : IsRow χ (A.map f)) :
    ∃ (Q : Type) (_ : Group Q) (φ : χ.ker →* Q) (α : A →* χ.ker) (c : A →* Multiplicative ℤ),
      (∀ a, (α a : C) = f a) ∧ Function.Surjective φ ∧ IsAcyclicRep (Rep.trivial ℤ φ.ker ℤ) ∧
        Function.Surjective c ∧ IsAcyclicRep (Rep.trivial ℤ c.ker ℤ) ∧
          (∀ a, φ (α a) = 1 ↔ c a = 1) ∧ φ.ker = Subgroup.normalClosure (α '' {a | c a = 1}) ∧
            (∀ n, φ n = 1 → n ∈ closureIn χ.ker ⁅A.map f, A.map f⁆) ∧
              ∀ t, χ t = Multiplicative.ofAdd 1 → ∀ (a : A) (n : χ.ker),
                (n : C) = t * f a * t⁻¹ → φ n = 1 := by
  obtain ⟨B, hB⟩ : ∃ B, B = A.map f := ⟨_, rfl⟩
  rw [← hB] at h ⊢
  obtain ⟨c₀, hc₀, hc₁⟩ := h.cyclic
  -- `A` and its image
  let i₀ : A →* B := (f.comp A.subtype).codRestrict B fun a ↦ by
    rw [hB]
    exact ⟨a, a.2, rfl⟩
  have hsurj : Function.Surjective i₀ := by
    rintro ⟨b, hb⟩
    have hb' := hb
    rw [hB] at hb'
    obtain ⟨a, ha, e⟩ := hb'
    exact ⟨⟨a, ha⟩, Subtype.ext e⟩
  have hBB : ⁅B, B⁆ ≤ B := Subgroup.commutator_le_self B
  let K : Subgroup χ.ker := closureIn χ.ker ⁅B, B⁆
  haveI : K.Normal := Subgroup.normalClosure_normal
  let α : A →* χ.ker := (Subgroup.inclusion h.le).comp i₀
  have hα : ∀ a, (α a : C) = f a := fun _ ↦ rfl
  let c : A →* Multiplicative ℤ := c₀.comp i₀
  have hc : ∀ a, c a = 1 ↔ f a ∈ ⁅B, B⁆ := fun a ↦ hc₁ (i₀ a)
  have hφ : ∀ n : χ.ker, QuotientGroup.mk' K n = 1 ↔ n ∈ K := fun n ↦ QuotientGroup.eq_one_iff n
  refine ⟨χ.ker ⧸ K, inferInstance, QuotientGroup.mk' K, α, c, hα, QuotientGroup.mk'_surjective K,
    ?_, hc₀.comp hsurj, ?_, fun a ↦ ?_, ?_, fun n hn ↦ (hφ n).1 hn, fun t ht a n hn ↦ (hφ n).2 ?_⟩
  · have h1 : ∀ H : Subgroup χ.ker, H = K → IsAcyclicRep (Rep.trivial ℤ H ℤ) := by
      rintro _ rfl
      exact h.dead
    exact h1 _ (QuotientGroup.ker_mk' K)
  · -- the kernel of `c` is the commutator subgroup
    let g : c.ker →* (⁅B, B⁆ : Subgroup C) :=
      ((f.comp A.subtype).comp c.ker.subtype).codRestrict _ fun a ↦
        (hc a.1).1 (MonoidHom.mem_ker.1 a.2)
    have hg : Function.Bijective g := by
      constructor
      · intro a b hab
        exact Subtype.ext (Subtype.ext (hf (congrArg Subtype.val hab)))
      · rintro ⟨b, hb⟩
        obtain ⟨a, ha⟩ := hsurj ⟨b, hBB hb⟩
        have hab : f a = b := congrArg Subtype.val ha
        refine ⟨⟨a, MonoidHom.mem_ker.2 ((hc a).2 ?_)⟩, Subtype.ext hab⟩
        rw [hab]
        exact hb
    exact RowStep.acyclic_of_mulEquiv (MulEquiv.ofBijective g hg).symm h.derived
  · rw [hφ, hc]
    refine ⟨fun h1 ↦ h.meet (α a) h1 (i₀ a).2, fun h1 ↦ Subgroup.subset_normalClosure ?_⟩
    exact h1
  · rw [QuotientGroup.ker_mk']
    change Subgroup.normalClosure {n : χ.ker | (n : C) ∈ (⁅B, B⁆ : Subgroup C)} = _
    refine congrArg Subgroup.normalClosure (Set.ext fun n ↦ ⟨fun hn ↦ ?_, ?_⟩)
    · obtain ⟨a, ha⟩ := hsurj ⟨n, hBB hn⟩
      have hab : f a = n := congrArg Subtype.val ha
      refine ⟨a, (hc a).2 ?_, Subtype.ext hab⟩
      rw [hab]
      exact hn
    · rintro ⟨a, ha, rfl⟩
      exact (hc a).1 ha
  · have h1 : f a ∈ B := (i₀ a).2
    exact h.next t ht (f a) h1 n hn

end AsphericalHopfQuestion.Aspherical
