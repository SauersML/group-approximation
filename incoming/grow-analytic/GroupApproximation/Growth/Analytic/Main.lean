import GroupApproximation.Growth.Analytic.Chains
import GroupApproximation.Growth.Analytic.Energy
import GroupApproximation.Growth.Analytic.Strip

/-!
# From small perturbations to all perturbations: proofs of the statements

Each theorem proves the assertion of the same name in `Statement.lean`.
-/

set_option autoImplicit false

namespace GroupApproximation.Growth.Analytic

universe u v w

/-- Vitali's theorem. -/
theorem vitali : Vitali.{u} := by
  intro ι l _ U F C z₀ hU hc hF hz₀ h
  exact exists_limit hU hc hF hz₀ h

/-- Operators with nonpositive real part generate contractions. -/
theorem contracts : Contracts.{v} := by
  intro H _ _ _ A hA t ht
  exact norm_exp_smul_le_one hA ht

/-- The neighbourhood of `[0, 1]` is a domain. -/
theorem stripIsDomain : StripIsDomain :=
  fun δ hδ ↦ ⟨isOpen_strip δ, isPreconnected_strip δ, fun _ hk ↦ ofReal_mem_strip hδ hk⟩

/-- The real part is nonpositive in the neighbourhood of `[0, 1]`. -/
theorem nonpositiveInStrip : NonpositiveInStrip.{v} := by
  intro H _ _ A B D ε C hC h k hk G
  exact re_inner_mix_nonpos hC h hk G

/-- The operator of a balanced kernel, and its energy. -/
theorem energyOfKernel : EnergyOfKernel.{u} := by
  intro Ω q c h
  exact h.exists_operator

/-- Comparison of energies along chains. -/
theorem chainComparison : ChainComparison.{u, w} := by
  intro Ω E r ε n m γ G hr hε hγ hm hG
  exact chain_comparison hr hε hγ hm hG

/-- A limit for small `k` is the limit for all `k` in `[0, 1]`. -/
theorem fromSmallToAll : FromSmallToAll.{u, v, w} := by
  intro τ ν lT lN _ _ H _ _ _ A B D ε C K k₁ c f g s φ a hε hC h hs hK hφ hk₁ ha
  exact tendsto_of_energyBounds (c := fun T _ ↦ c T) hε hC h hs hK hφ hk₁ ha

end GroupApproximation.Growth.Analytic
