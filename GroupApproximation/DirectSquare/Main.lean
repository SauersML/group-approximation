import GroupApproximation.BooneHigman.Metabelian.ElemFPKMIso
import GroupApproximation.DirectSquare.Model
import GroupApproximation.DirectSquare.Split
import GroupApproximation.DirectSquare.Statement
import GroupApproximation.DirectSquare.SteinbergProduct
import GroupApproximation.Steinberg.QuotientExactness

/-!
# A finitely presented group that is isomorphic to its own direct square

The two statements of the file `Statement`, proved without further hypotheses.

* The ring `R` (file `PresentedRing`) has finitely many generators and relations.  It is isomorphic
  to `R × R` (file `Split`) and not zero (file `Model`).
* The group is the Steinberg group `St_5(R)`.  It is finitely presented because `R` is; this is
  the theorem of Krstić and McCool, in Lean in the files on Steinberg groups of this repository.
  `St_5(R × R)` is isomorphic to `St_5(R) × St_5(R)` (file `SteinbergProduct`), and `St_5(R)` is
  not trivial because `x 0 1 a` determines `a`.
-/

namespace GroupApproximation.DirectSquare

/-- There is a finitely presented ring, not zero, that is isomorphic to its own square. -/
theorem exists_ring_iso_square : RingIsoSquare :=
  ⟨R, (inferInstance : Ring R),
    ⟨Letter, inferInstance, relators, mk, relators_finite, mk_surjective, ker_mk⟩,
    nontrivial_R, ⟨squareEquiv⟩⟩

/-- `St_5` of a finitely presented ring is finitely presented. -/
theorem steinberg_isFinitelyPresented {A : Type} [Ring A] (h : IsFinitelyPresentedRing A) :
    Group.IsFinitelyPresented (SteinbergGroup (Fin 5) A) := by
  obtain ⟨X, _, K, f, hK, hf, hker⟩ := h
  have : Group.IsFinitelyPresented (SteinbergGroup (Fin 5) (FreeAlgebra ℤ X)) :=
    BooneHigman.Metabelian.ElemFP.steinbergFreeAlgebra_isFinitelyPresented X 0
  exact Group.IsFinitelyPresented.of_surjective (SteinbergGroup.ringMap (I := Fin 5) f)
    (SteinbergGroup.ringMap_surjective_of_surjective f hf)
    (SteinbergGroup.ringMap_ker_isFinitelyNormallyGenerated_of_ker_eq_span f hf
      (by rw [Fintype.card_fin]; decide) K hK hker)

/-- If a finitely presented ring `A`, not zero, is isomorphic to `A × A`, then the Steinberg group
`St_5(A)` is finitely presented, not trivial and isomorphic to its own direct square. -/
theorem steinberg_iso_square {A : Type} [Ring A] [Nontrivial A] (h : IsFinitelyPresentedRing A)
    (e : A ≃+* A × A) :
    Group.IsFinitelyPresented (SteinbergGroup (Fin 5) A) ∧ Nontrivial (SteinbergGroup (Fin 5) A) ∧
      Nonempty
        (SteinbergGroup (Fin 5) A ≃* SteinbergGroup (Fin 5) A × SteinbergGroup (Fin 5) A) := by
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  refine ⟨steinberg_isFinitelyPresented h, ?_,
    ⟨(SteinbergGroup.coefficientEquiv (I := Fin 5) e).trans (productEquiv A A (by decide))⟩⟩
  exact ⟨SteinbergGroup.x 0 1 h01 (1 : A), SteinbergGroup.x 0 1 h01 (0 : A),
    fun k ↦ one_ne_zero (SteinbergGroup.x_injective 0 1 h01 k)⟩

/-- There is a finitely presented group, not trivial, that is isomorphic to its own direct
square: the group `St_5(R)`. -/
theorem exists_group_iso_square : GroupIsoSquare := by
  obtain ⟨A, _, hA, _, ⟨e⟩⟩ := exists_ring_iso_square
  exact ⟨SteinbergGroup (Fin 5) A, inferInstance, steinberg_iso_square hA e⟩

end GroupApproximation.DirectSquare
