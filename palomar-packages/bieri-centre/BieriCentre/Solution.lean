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
fact every group of type (FP)_∞ has finitely generated centre." The answer is no: for every
integer `n ≥ 2` there is a group of type (FP)_∞ whose centre is isomorphic to the additive group of
`ℤ[1/n]`. The group consists of products `A * perm b`, where `b` is in Thompson's
group `F` and `A` is a triangular matrix over `ℤ[1/n]` with powers of `n` on the diagonal; one
column and one row are trivial.
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

/-- For every integer `n ≥ 2` there is a group of type (FP)_∞ whose centre is `ℤ[1/n]`. -/
theorem exists_group {n : ℕ} (hn : 2 ≤ n) : ∃ (G : Type) (_ : Group G),
    IsFPInfinity G ∧
    Nonempty (Subgroup.center G ≃* Multiplicative (Localization.Away (n : ℤ))) ∧
    ¬ (Subgroup.center G).FG := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : 1 < n := by omega
  obtain ⟨_, _, π, hπ, hR⟩ := away_props hn0
  obtain ⟨c, hc⟩ := omega_infinite.nonempty
  obtain ⟨a, ha, hac, _⟩ := omega_left hc ∅ (by simp)
  have hinj := pow_unit_inj hn1 hπ
  have hT : ∀ (T : Finset ℚ) (k : ℕ),
      GroupFP k (Tri (Pow π) T : Subgroup (Amb ℚ (Localization.Away (n : ℤ)))) :=
    fun T k => tri_fp n π hπ hinj hR T k
  have hcs : ∀ x ∈ ({c} : Finset ℚ), x ∈ omegaSet := fun _ hx => by
    rw [Finset.mem_singleton.1 hx]
    exact hc
  have has : ∀ x ∈ ({a} : Finset ℚ), x ∈ omegaSet := fun _ hx => by
    rw [Finset.mem_singleton.1 hx]
    exact ha
  have hFP : ∀ k, GroupFP k (Gam (Pow π) thompson omegaSet thompsonNice.inv {c} {a} :
      Subgroup (Amb ℚ (Localization.Away (n : ℤ)))) := fun k =>
    gam_fp thompsonNice thompsonMirror
      (fun _ hS k => gam_diag_fp partitionMarks hT hS k) k {c} {a} hcs has
  have h1 : (π : Localization.Away (n : ℤ)) ≠ 1 := by
    intro h
    have h2 := hinj 1 (by rw [zpow_one]; exact Units.ext (h.trans Units.val_one.symm))
    exact one_ne_zero h2
  have hcen := exists_centre_equiv (hΩ := thompsonNice.inv) (P := Pow π) hac ha hc
    (d := π) (mem_pow_iff.2 ⟨1, zpow_one π⟩) h1 omega_infinite
    fun _ hb h => thompson_eq_one hb h
  refine ⟨↥(Gam (Pow π) thompson omegaSet thompsonNice.inv {c} {a} :
    Subgroup (Amb ℚ (Localization.Away (n : ℤ)))), Subgroup.toGroup _,
    isFPInfinity_of_forall hFP, hcen, fun hfg => ?_⟩
  obtain ⟨φ⟩ := hcen
  exact not_fg_of_mulEquiv hn1 hπ φ ((Group.fg_iff_subgroup_fg _).2 hfg)

/-- **Answer to Bieri's question of 1980: no.** It is not true that every group
of type (FP)_∞ has a finitely generated centre. More exactly, for every integer
`n ≥ 2` there is a group of type (FP)_∞ whose centre is isomorphic to the
additive group of the ring `ℤ[1/n]`, and this centre is not finitely
generated. -/
theorem main_result :
    (¬ ∀ (G : Type) [Group G], IsFPInfinity G → (Subgroup.center G).FG) ∧
    ∀ n : ℕ, 2 ≤ n → ∃ (G : Type) (_ : Group G),
      IsFPInfinity G ∧
      Nonempty (Subgroup.center G ≃* Multiplicative (Localization.Away (n : ℤ))) ∧
      ¬ (Subgroup.center G).FG := by
  refine ⟨fun h => ?_, fun _ hn => exists_group hn⟩
  obtain ⟨G, _, h1, _, h2⟩ := exists_group (n := 2) le_rfl
  exact h2 (h G h1)

end BieriCentre
