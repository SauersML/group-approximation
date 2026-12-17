/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BieriCentre.AwayRing
public import BieriCentre.CubeFP
public import BieriCentre.RowFP
public import BieriCentre.ThompsonMarks
public import BieriCentre.ThompsonNice

/-!
# The answer to Bieri's question

R. Bieri wrote in 1980 (Math. Z. 170, p. 264): "It would be highly interesting to know whether in
fact every group of type (FP)_∞ has finitely generated centre." The answer is no: for every prime
number `p` there is a group of type (FP)_∞ whose centre is isomorphic to the additive group of
`ℤ[1/p]`. The group consists of products `A * perm b`, where `b` is in Thompson's
group `F` and `A` is a triangular matrix over `ℤ[1/p]` with powers of `p` on the diagonal; one
column and one row are trivial.
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

/-- For every prime number `p` there is a group of type (FP)_∞ whose centre is `ℤ[1/p]`. -/
theorem exists_group {p : ℕ} (hp : p.Prime) : ∃ (G : Type) (_ : Group G),
    IsFPInfinity G ∧
    Nonempty (Subgroup.center G ≃* Multiplicative (Localization.Away (p : ℤ))) ∧
    ¬ (Subgroup.center G).FG := by
  obtain ⟨_, _, π, hπ, hR⟩ := away_props hp
  obtain ⟨c, hc⟩ := omega_infinite.nonempty
  obtain ⟨a, ha, hac, _⟩ := omega_left hc ∅ (by simp)
  have hinj := pow_unit_inj hp hπ
  have hT : ∀ (T : Finset ℚ) (n : ℕ),
      GroupFP n (Tri (Pow π) T : Subgroup (Amb ℚ (Localization.Away (p : ℤ)))) :=
    fun T n => tri_fp p π hπ hinj hR T n
  have hcs : ∀ x ∈ ({c} : Finset ℚ), x ∈ omegaSet := fun _ hx => by
    rw [Finset.mem_singleton.1 hx]
    exact hc
  have has : ∀ x ∈ ({a} : Finset ℚ), x ∈ omegaSet := fun _ hx => by
    rw [Finset.mem_singleton.1 hx]
    exact ha
  have hFP : ∀ n, GroupFP n (Gam (Pow π) thompson omegaSet thompsonNice.inv {c} {a} :
      Subgroup (Amb ℚ (Localization.Away (p : ℤ)))) := fun n =>
    gam_fp thompsonNice thompsonMirror
      (fun _ hS n => gam_diag_fp partitionMarks hT hS n) n {c} {a} hcs has
  have h1 : (π : Localization.Away (p : ℤ)) ≠ 1 := by
    intro h
    have h2 := hinj 1 (by rw [zpow_one]; exact Units.ext (h.trans Units.val_one.symm))
    exact one_ne_zero h2
  have hcen := exists_centre_equiv (hΩ := thompsonNice.inv) (P := Pow π) hac ha hc
    (d := π) (mem_pow_iff.2 ⟨1, zpow_one π⟩) h1 omega_infinite
    fun _ hb h => thompson_eq_one hb h
  refine ⟨↥(Gam (Pow π) thompson omegaSet thompsonNice.inv {c} {a} :
    Subgroup (Amb ℚ (Localization.Away (p : ℤ)))), Subgroup.toGroup _,
    isFPInfinity_of_forall hFP, hcen, fun hfg => ?_⟩
  obtain ⟨φ⟩ := hcen
  exact not_fg_of_mulEquiv hp hπ φ ((Group.fg_iff_subgroup_fg _).2 hfg)

/-- **Answer to Bieri's question of 1980: no.** It is not true that every group
of type (FP)_∞ has a finitely generated centre. More exactly, for every prime
number `p` there is a group of type (FP)_∞ whose centre is isomorphic to the
additive group of the ring `ℤ[1/p]`, and this centre is not finitely
generated. -/
theorem main_result :
    (¬ ∀ (G : Type) [Group G], IsFPInfinity G → (Subgroup.center G).FG) ∧
    ∀ p : ℕ, p.Prime → ∃ (G : Type) (_ : Group G),
      IsFPInfinity G ∧
      Nonempty (Subgroup.center G ≃* Multiplicative (Localization.Away (p : ℤ))) ∧
      ¬ (Subgroup.center G).FG := by
  refine ⟨fun h => ?_, fun _ hp => exists_group hp⟩
  obtain ⟨G, _, h1, _, h2⟩ := exists_group Nat.prime_two
  exact h2 (h G h1)

end BieriCentre
