import GroupApproximation.TwoTapes.FirstGroup.Data
import GroupApproximation.TwoTapes.Orders.Local
import GroupApproximation.TwoTapes.Orders.Switch

/-!
# A left-orderable, locally indicable group that is not hyperlinear

**Theorem** (`exists_locallyIndicable_not_isHyperlinear`).  There is a finitely generated group that is left-orderable and locally
indicable, but not hyperlinear.  In particular it is not sofic.

The construction is the one of the page `locally-indicable-not-hyperlinear-from-a-free-group-proof`.  In five steps, each of which
keeps both properties (`Tame` means left-orderable and locally indicable):

1. `Q` with six letters, which act on the rooms by the permutations `letters` (`exists_letters`);
2. `W = Tower ρ`, the families of labels in `Q` (`tame_tower`), with the finitely generated subgroup `prog`;
3. `W × W` with a swap and a carrier (`exists_swap_carry`);
4. a switch that commutes with the first factor `W`; conjugation by one element of the second factor multiplies it by a central
   element (`exists_switch`);
5. a finitely generated subgroup of this group (`exists_fg_not_isHyperlinear`).

The group after step 4 is the group `G` of the page.  It satisfies the hypotheses of the criterion (`Parts.freeCopies`), with a
central element that is not `1`.  Step 5 takes some finitely generated subgroup of it, not the group `G₀` of the page, which has
eight generators.
-/

namespace GroupApproximation.TwoTapes.FirstGroup

open Orders Orders.Tower

/-- **There is a finitely generated group that is left-orderable and locally indicable, but not hyperlinear.** -/
theorem exists_locallyIndicable_not_isHyperlinear :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ LeftOrderable G ∧ LocallyIndicable G ∧ ¬ IsHyperlinear G := by
  obtain ⟨Q, _, ρ, q, hQ, hq⟩ := exists_letters letters 6
  obtain ⟨L, _, f, σ, p, hf, hL, hσ, hp⟩ := exists_swap_carry (ρ := ρ) hQ (room 0)
  let w : Tower ρ →* L := f.comp (MonoidHom.inl _ _)
  have hcomm : ∀ a, Commute (w a) (f (1, top (move q 2))) := fun a => by
    show f (a, 1) * f (1, top (move q 2)) = f (1, top (move q 2)) * f (a, 1)
    rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, one_mul, mul_one, one_mul]
  have hfree : ∀ (a : Tower ρ) (n : ℤ), w a = f (1, top (move q 2)) ^ n → n = 0 := by
    intro a n h
    rw [← map_zpow] at h
    have h1 : (1 : Tower ρ) = top (move q 2) ^ n := congrArg Prod.snd (hf h)
    have h2 := congrArg (head : Tower ρ →* Q) h1
    rw [map_one, map_zpow] at h2
    exact move_zpow_eq_one q hq h2.symm
  obtain ⟨G, _, i, x, c, hi, hG, hc, hcen, hx, hzx⟩ := exists_switch hL w (f (1, top (move q 2))) hcomm hfree
  let D : Parts ρ q G := {
    f := i.comp f
    inj := hi.comp hf
    σ := i σ
    p := i p
    x := x
    c := c
    swap := fun a b => by
      have h := congrArg i (hσ a b)
      rwa [map_mul, map_mul, map_inv] at h
    carry := fun m => by
      have h := congrArg i (hp m)
      rwa [map_mul, map_mul, map_inv] at h
    central := hcen
    hidden := hx
    check := hzx }
  obtain ⟨H, hH, hn⟩ := exists_fg_not_isHyperlinear ((D.freeCopies hq).not_isHyperlinear hc)
  have hT : Tame H := hG.of_injective H.subtype_injective
  exact ⟨H, inferInstance, (Group.fg_iff_subgroup_fg H).2 hH, hT.1, hT.2, hn⟩

/-- **There is a finitely generated left-orderable group that is not hyperlinear.** -/
theorem exists_leftOrderable_not_isHyperlinear :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ LeftOrderable G ∧ ¬ IsHyperlinear G := by
  obtain ⟨G, _, h1, h2, _, h3⟩ := exists_locallyIndicable_not_isHyperlinear
  exact ⟨G, inferInstance, h1, h2, h3⟩

/-- There is a finitely generated left-orderable group that is not sofic. -/
theorem exists_leftOrderable_not_isSofic :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ LeftOrderable G ∧ ¬ IsSofic G := by
  obtain ⟨G, _, h1, h2, h3⟩ := exists_leftOrderable_not_isHyperlinear
  exact ⟨G, inferInstance, h1, h2, not_isSofic_of_not_isHyperlinear h3⟩

end GroupApproximation.TwoTapes.FirstGroup
