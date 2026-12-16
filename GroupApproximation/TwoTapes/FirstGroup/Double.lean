import GroupApproximation.Sofic.Hyperlinear
import GroupApproximation.TwoTapes.FirstGroup.Main
import GroupApproximation.TwoTapes.Orders.Rat
import GroupApproximation.TwoTapes.Perfect.Doubling
import Mathlib.Data.Fin.Tuple.Basic

/-!
# A left-orderable, locally indicable group that is neither hyperlinear nor MF

**Theorem** (`exists_nine_generators`).  There is a group with nine generators that is left-orderable and locally indicable, but
neither hyperlinear nor MF.

We take the construction of `Main.lean` with the rational numbers in place of the integers in the last step: `G` is the semidirect
product of the group of all functions from `Γ` to `ℚ` with `Γ`, and the constant function `1` is the central element `c`.
Multiplication of all functions by `2` is an automorphism of `G` that sends `c` to `c ^ 2`.  So `G` lies in a left-orderable, locally
indicable group with an element `t` that conjugates `c` to `c ^ 2`.  The nine generators are the eight of `Main.lean` and `t`; this is
the group in the first remark of the page `locally-indicable-not-hyperlinear-from-a-free-group-proof`.  The group is not MF by
`Perfect/Doubling.lean`: the eight generators send `c` to `1` in the average norm, and then `t` sends it to `1` in the operator norm.
-/

namespace GroupApproximation.TwoTapes.FirstGroup

open Orders Orders.Tower Perfect

/-- **There is a group with nine generators that is left-orderable and locally indicable, but neither hyperlinear nor MF.** -/
theorem exists_nine_generators : ∃ (G : Type) (_ : Group G) (s : Fin 9 → G), Subgroup.closure (Set.range s) = ⊤ ∧
    LeftOrderable G ∧ LocallyIndicable G ∧ ¬ IsHyperlinear G ∧ ¬ IsOperatorMF G := by
  obtain ⟨Q, _, ρ, q, G, _, D, k, hq, hG, hk, hθ, hc⟩ := exists_parts_over tame_rat (Multiplicative.ofAdd (1 : ℚ))
  have hc1 : D.c ≠ 1 := fun h => by
    have h1 : (1 : ℚ) = 0 := congrArg Multiplicative.toAdd (hk ((hc.symm.trans h).trans (map_one k).symm))
    exact one_ne_zero h1
  -- an automorphism that doubles all functions
  let dbl : Multiplicative ℚ →* Multiplicative ℚ := powMonoidHom 2
  have hdi : Function.Injective dbl := fun a b h => by
    have h1 : 2 • Multiplicative.toAdd a = 2 • Multiplicative.toAdd b := congrArg Multiplicative.toAdd h
    rw [two_nsmul, two_nsmul] at h1
    exact Multiplicative.toAdd.injective (by linarith)
  have hds : Function.Surjective dbl := fun a => ⟨Multiplicative.ofAdd (Multiplicative.toAdd a / 2), by
    refine Multiplicative.toAdd.injective ?_
    show 2 • (Multiplicative.toAdd a / 2) = Multiplicative.toAdd a
    rw [two_nsmul, add_halves]⟩
  obtain ⟨Θ, hΘ⟩ := hθ (MulEquiv.ofBijective dbl ⟨hdi, hds⟩)
  have htop : ∀ g : G →* G, Function.Surjective g → RelTame g.range := fun g hg => by
    rw [MonoidHom.range_eq_top_of_surjective g hg]
    exact relTame_top
  obtain ⟨L, _, f, t, hf, hL, _, ht⟩ := exists_letter hG (i := MonoidHom.id G) (j := Θ.toMonoidHom) Function.injective_id
    Θ.injective (htop _ Function.surjective_id) (htop _ Θ.surjective)
  have ht' : t * f D.c = f D.c * f D.c * t := by
    have h1 : t * f D.c * t⁻¹ = f (Θ D.c) := ht D.c
    have h2 : Θ D.c = D.c * D.c := by
      rw [hc, hΘ, ← map_mul k]
      exact congrArg k (sq (Multiplicative.ofAdd (1 : ℚ)))
    rwa [h2, map_mul, mul_inv_eq_iff_eq_mul] at h1
  -- the nine generators
  let s : Fin 9 → L := Fin.cons t fun i => f (D.gens i)
  have hle : ∀ a : D.eight, f a ∈ Subgroup.closure (Set.range s) := fun a => by
    have h1 : D.eight ≤ (Subgroup.closure (Set.range s)).comap f := by
      refine (Subgroup.closure_le _).2 ?_
      rintro _ ⟨i, rfl⟩
      show f (D.gens i) ∈ Subgroup.closure (Set.range s)
      exact Subgroup.subset_closure ⟨i.succ, Fin.cons_succ _ _ _⟩
    exact h1 a.2
  let ι : D.eight →* Subgroup.closure (Set.range s) := (f.comp D.eight.subtype).codRestrict _ hle
  have hι : Function.Injective ι := fun a b h => Subtype.ext (hf (congrArg Subtype.val h))
  have hT : Tame (Subgroup.closure (Set.range s)) := hL.of_injective (Subgroup.closure (Set.range s)).subtype_injective
  refine ⟨Subgroup.closure (Set.range s), inferInstance, _, closure_gens s, hT.1, hT.2, fun h => ?_, ?_⟩
  · exact D.eight_not_isHyperlinear hq hc1 (isHyperlinear_of_injective ι hι h)
  · refine not_isOperatorMF_of_doubling ι (c := (D.eightCopies hq).central) (fun g => ((D.eightCopies hq).central_comm g).eq)
      (fun ε hε => (D.eightCopies hq).central_to_one hε) (t := ⟨t, Subgroup.subset_closure ⟨0, Fin.cons_zero _ _⟩⟩)
      (Subtype.ext ht') fun h => ?_
    have h1 : f D.c = 1 := congrArg Subtype.val h
    exact hc1 (hf (h1.trans (map_one f).symm))

end GroupApproximation.TwoTapes.FirstGroup
