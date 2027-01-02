module

public import SmoothAsphericalDimFour.Aspherical.Interface

/-!
# Only the elements on the edges matter
-/

@[expose] public section

namespace SmoothAsphericalDimFour.Aspherical

variable {V : Type} {G : SimpleGraph V} {Γ : Type} [Group Γ]

theorem transport_congr [Fintype V] (γ γ' : Voltage G Γ)
    (h : ∀ a b, G.Adj a b → γ.g a b = γ'.g a b) : γ.transport = γ'.transport := by
  have c : ∀ a b, Close G a b → γ.g a b = γ'.g a b := by
    rintro a b (rfl | k)
    · rw [γ.self, γ'.self]
    · exact h _ _ k
  refine γ'.exists_transport.unique (fun v ↦ ?_) γ'.exists_transport.choose_spec.1
  refine (γ.exists_transport.choose_spec.1 v).trans (Transport.ext ?_)
  funext x y p
  change γ.g (base x.1) v * γ.g v (base y.1) = γ'.g (base x.1) v * γ'.g v (base y.1)
  rw [c _ _ (close_base x.2), c _ _ (close_base y.2).symm]

theorem isUniversal_congr [Fintype V] {γ γ' : Voltage G Γ}
    (h : ∀ a b, G.Adj a b → γ.g a b = γ'.g a b) (u : γ.IsUniversal) : γ'.IsUniversal := by
  have e := transport_congr γ γ' h
  exact ⟨e ▸ u.full, e ▸ u.faithful, u.asph⟩

end SmoothAsphericalDimFour.Aspherical
