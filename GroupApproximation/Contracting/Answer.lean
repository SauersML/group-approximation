import GroupApproximation.Analysis.PropertyTNonamenable
import GroupApproximation.Contracting.Calm
import GroupApproximation.Contracting.Sections

/-!
# Contracting self-similar groups: not all of them are amenable

The group `grp A` of `Tree.lean` and `Sections.lean` is finitely generated and contracting, for every finite set `A`. If
`A` has at least 18432 elements, it is not amenable (`not_isAmenable_grp`). This answers the question in both forms of
`Statement.lean`: `not_everyContractingGroupIsAmenable` and `existsNonamenableContractingGroup`.

*Proof that the group is not amenable.* In an amenable group there are finite sets `F` that every generator almost
keeps (Følner sets; the step from an invariant mean to such sets is `AmenableActionSofic.exists_folner`). The
normalized indicator function `v` of `F` is a unit vector of the space of square summable functions on the permutations
of the words, and every generator moves it very little. By `Calm.lean` there are then elements `g`, different from `1`,
that fix all words of length less than `k` and move `v` by at most `1`, for every `k`. But `F` is finite. So for large
`k` the sets `g F` and `F` have no common element, and `g` moves `v` by the square root of `2`.

The theorem is proved here in full, without assumptions. The group is a variant of the one on the page
`contracting-group-that-is-not-amenable` of this repository, where the proof is written on paper: the alphabet here has
`5 * 18432` letters, more than on the page, and the group does not act transitively on the letters, because no element
changes the second coordinate of the first letter of a word.
-/

set_option autoImplicit false

open Equiv
open scoped InnerProductSpace
open GroupApproximation GroupApproximation.Amenability GroupApproximation.PropertyTNonamenable
  GroupApproximation.KazhdanFiniteGeneration

namespace ContractingGroup

/-! ### Almost kept finite sets give calm vectors -/

section Sets

variable {P : Type} [Group P] [DecidableEq P]

/-- If `s` moves few elements out of `F`, and `s⁻¹` too, then `s` moves the indicator function of `F` by little. -/
theorem norm_move_le {F : Finset P} (hF : F.Nonempty) {s : P} {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : ((AmenableActionSofic.boundary F s).card : ℝ) ≤ ε ^ 2 / 2 * F.card)
    (h2 : ((AmenableActionSofic.boundary F s⁻¹).card : ℝ) ≤ ε ^ 2 / 2 * F.card) :
    ‖permutationRepresentation P P s (folnerVec F) - folnerVec F‖ ≤ ε := by
  have hc : (0 : ℝ) < F.card := Nat.cast_pos.2 (Finset.card_pos.2 hF)
  have h3 := norm_folner_sub_sq_le F s
  rw [folnerCoeff_sq] at h3
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hε two_ne_zero).1 (h3.trans ?_)
  rw [← div_eq_mul_inv, div_le_iff₀ hc]
  linarith

/-- If `g F` and `F` have no common element, then `g` moves the indicator function of `F` by the square root of `2`. -/
theorem norm_move_eq {F : Finset P} (hF : F.Nonempty) {g : P} (hg : ∀ x ∈ F, g⁻¹ * x ∉ F) :
    ‖permutationRepresentation P P g (folnerVec F) - folnerVec F‖ ^ 2 = 2 := by
  have h1 : ⟪permutationRepresentation P P g (folnerVec F), folnerVec F⟫_ℝ = 0 := by
    rw [lp.inner_eq_tsum]
    have h2 : ∀ x : P, ⟪permutationRepresentation P P g (folnerVec F) x, folnerVec F x⟫_ℝ = 0 := by
      intro x
      by_cases hx : x ∈ F
      · have h3 : permutationRepresentation P P g (folnerVec F) x = 0 := by
          rw [permutationRepresentation_apply, folnerVec_apply]
          exact if_neg (hg x hx)
        rw [h3, inner_zero_left]
      · have h3 : folnerVec F x = 0 := by
          rw [folnerVec_apply]
          exact if_neg hx
        rw [h3, inner_zero_right]
    rw [tsum_congr h2, tsum_zero]
  rw [norm_sub_sq_real, h1, LinearIsometryEquiv.norm_map, norm_folnerVec F hF]
  norm_num

end Sets

/-! ### The group is not amenable -/

section Main

variable {A : Type} [Fintype A] [DecidableEq A]

omit [Fintype A] [DecidableEq A] in
/-- An element that is not `1` moves some word. So finitely many of them can be told from `1` by short words. -/
theorem exists_length (D : Finset (Perm (List (Fin 5 × A)))) :
    ∃ k : ℕ, ∀ g ∈ D, g ≠ 1 → ∃ w : List (Fin 5 × A), w.length < k ∧ g w ≠ w := by
  have h : ∀ g : Perm (List (Fin 5 × A)), ∃ n : ℕ, g ≠ 1 → ∃ w : List (Fin 5 × A), w.length < n ∧ g w ≠ w := by
    intro g
    by_cases hg : g = 1
    · exact ⟨0, fun h => absurd hg h⟩
    · obtain ⟨w, hw⟩ : ∃ w, g w ≠ w := by
        by_contra hcon
        exact hg (Equiv.ext fun w => by_contra fun hw => hcon ⟨w, hw⟩)
      exact ⟨w.length + 1, fun _ => ⟨w, Nat.lt_succ_self _, hw⟩⟩
  choose n hn using h
  refine ⟨D.sup n, fun g hg h1 => ?_⟩
  obtain ⟨w, h2, h3⟩ := hn g h1
  exact ⟨w, lt_of_lt_of_le h2 (Finset.le_sup hg), h3⟩

omit [Fintype A] [DecidableEq A] in
theorem rt_turn_ne_one [Nonempty A] : rt (fun _ : A => turnTwo) ≠ 1 := by
  intro h
  obtain ⟨t⟩ := ‹Nonempty A›
  have h1 : ((turnTwo : Perm (Fin 5)) 1, t) :: ([] : List (Fin 5 × A)) = (1, t) :: [] :=
    congrArg (fun g : Perm (List (Fin 5 × A)) => g [(1, t)]) h
  have h2 : (turnTwo : Perm (Fin 5)) 1 = 1 := congrArg Prod.fst (List.cons.inj h1).1
  exact absurd h2 (by decide +kernel)

/-- **The group is not amenable** if there are at least 18432 places. -/
theorem not_isAmenable_grp (hA : 18432 ≤ Fintype.card A) : ¬IsAmenable (grp A) := by
  classical
  intro hG
  have hA' : (18432 : ℝ) ≤ Fintype.card A := by exact_mod_cast hA
  haveI : Nonempty A := Fintype.card_pos_iff.1 (lt_of_lt_of_le (by norm_num) hA)
  obtain ⟨C, hC0, hC⟩ := exists_calm_copy (A := A) (lp (fun _ : Perm (List (Fin 5 × A)) => ℝ) 2) hA'
  obtain ⟨ε, hε, hCε⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 + 4 * C) * ε = 1 :=
    ⟨(1 + 4 * C)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  -- a finite set that the generators almost keep
  have hfin : ((↑) ⁻¹' gens A : Set (grp A)).Finite := finite_gens.preimage Subtype.val_injective.injOn
  obtain ⟨F, hF, hsmall⟩ := AmenableActionSofic.exists_folner hG hfin.toFinset (δ := ε ^ 2 / 2) (by positivity)
  obtain ⟨E, hE⟩ : ∃ E : Finset (Perm (List (Fin 5 × A))), E = F.image Subtype.val := ⟨_, rfl⟩
  have hEne : E.Nonempty := by
    rw [hE]
    exact hF.image _
  have hcard : E.card = F.card := by
    rw [hE]
    exact Finset.card_image_of_injective _ Subtype.val_injective
  have hbd : ∀ s ∈ gens A, ((AmenableActionSofic.boundary E s).card : ℝ) ≤ ε ^ 2 / 2 * E.card := by
    intro s hs
    have h1 : s ∈ grp A := Subgroup.subset_closure hs
    have h2 : AmenableActionSofic.boundary E s ⊆ (AmenableActionSofic.boundary F ⟨s, h1⟩).image Subtype.val := by
      intro a ha
      obtain ⟨h3, h4⟩ := AmenableActionSofic.mem_boundary.1 ha
      rw [hE] at h3 h4
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h3
      exact Finset.mem_image.2 ⟨b, AmenableActionSofic.mem_boundary.2
        ⟨hb, fun h5 => h4 (Finset.mem_image.2 ⟨_, h5, rfl⟩)⟩, rfl⟩
    have h3 : (AmenableActionSofic.boundary E s).card ≤ (AmenableActionSofic.boundary F ⟨s, h1⟩).card :=
      (Finset.card_le_card h2).trans Finset.card_image_le
    have h4 : ((AmenableActionSofic.boundary E s).card : ℝ) ≤ (AmenableActionSofic.boundary F ⟨s, h1⟩).card :=
      Nat.cast_le.2 h3
    have h5 : (⟨s, h1⟩ : grp A) ∈ hfin.toFinset := hfin.mem_toFinset.2 hs
    rw [hcard]
    exact h4.trans (hsmall ⟨s, h1⟩ h5).le
  -- its indicator function is calm
  have hcalm : Calm (permutationRepresentation (Perm (List (Fin 5 × A))) (Perm (List (Fin 5 × A)))) (folnerVec E) ε :=
    fun q => ⟨norm_move_le hEne hε.le (hbd _ (rt_mem q)) (hbd _ (inv_mem_gens (rt_mem q))),
      norm_move_le hEne hε.le (hbd _ (mark_mem q)) (hbd _ (inv_mem_gens (mark_mem q)))⟩
  -- an element deep in the tree, which moves the finite set off itself
  obtain ⟨k, hk⟩ := exists_length ((E ×ˢ E).image fun x => x.1 * x.2⁻¹)
  obtain ⟨ψ, ⟨hψ1, hψ2⟩, hψ3⟩ := exists_deep_move hC0 hC hcalm k
  have hne : ψ (rt fun _ => turnTwo) ≠ 1 := fun h => rt_turn_ne_one (hψ1 (h.trans (map_one ψ).symm))
  have hoff : ∀ x ∈ E, (ψ (rt fun _ => turnTwo))⁻¹ * x ∉ E := by
    intro x hx hx'
    have h1 : ψ (rt fun _ => turnTwo) ∈ (E ×ˢ E).image fun x => x.1 * x.2⁻¹ :=
      Finset.mem_image.2 ⟨(x, (ψ (rt fun _ => turnTwo))⁻¹ * x), Finset.mk_mem_product hx hx', by
        show x * ((ψ (rt fun _ => turnTwo))⁻¹ * x)⁻¹ = ψ (rt fun _ => turnTwo)
        rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]⟩
    obtain ⟨w, h2, h3⟩ := hk _ h1 hne
    exact h3 (hψ2 _ w h2)
  have h1 := norm_move_eq hEne hoff
  have h2 := hψ3 fun _ => turnTwo
  rw [hCε] at h2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [h1] at h3
  norm_num at h3

end Main

/-! ### The answer -/

/-- **There is a finitely generated group over a finite alphabet that is contracting in both senses and not amenable.**
The alphabet is `Fin 5 × Fin 18432`. -/
theorem exists_contracting_not_isAmenable : ∃ (X : Type) (_ : Finite X) (S : Set (Perm (List X))), S.Finite ∧
    IsContracting (Subgroup.closure S) ∧ IsLengthContracting S ∧ ¬IsAmenable (Subgroup.closure S) :=
  ⟨Fin 5 × Fin 18432, inferInstance, gens (Fin 18432), finite_gens, isContracting_grp, isLengthContracting_gens,
    not_isAmenable_grp (le_of_eq (Fintype.card_fin 18432).symm)⟩

/-- **Not every contracting group is amenable.** This answers the question in arXiv:0802.2554. -/
theorem not_everyContractingGroupIsAmenable : ¬EveryContractingGroupIsAmenable := by
  intro h
  obtain ⟨X, _, S, _, h1, _, h2⟩ := exists_contracting_not_isAmenable
  exact h2 (h X _ h1)

/-- **There is a contracting group that is not amenable.** This answers Question 16.73 b) of the Kourovka Notebook. -/
theorem existsNonamenableContractingGroup : ExistsNonamenableContractingGroup := by
  obtain ⟨X, hX, S, hS, _, h1, h2⟩ := exists_contracting_not_isAmenable
  exact ⟨X, hX, S, hS, h1, h2⟩

end ContractingGroup
