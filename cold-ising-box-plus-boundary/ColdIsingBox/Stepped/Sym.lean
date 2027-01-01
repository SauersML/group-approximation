/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Bound
public import ColdIsingBox.Stepped.Flip
public import ColdIsingBox.Stepped.Shift
public import ColdIsingBox.Stepped.TwoBox

/-!
# The symmetric `Θ`

`Θsym_R` is the average of `Θ_R` of a class and `Θ` of the mirror image of the class.  It is exactly
invariant under the mirror, it obeys the bound L4, and its sum over `R` differs from the sum of
`Θ_R` by a constant which does not depend on the class.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset PolymerGas PolymerGas.Interaction
open Contours (Site Bond bd spins cost contours)
open ColdIsing.Columns (ground spinsOf)
open ColdIsing.Frame (cylinder InSlab Sizes IsAllowed groupExcess)

variable {k H L M Rm : ℕ} {g : Cell k → ℤ} {Q : Finset (Site k)} {b₀ : Cell k → Col}
  {S : Finset (Cell k → Col)} {β : ℝ}

/-- `Θ` of the mirror image. -/
noncomputable def ThetaF (g : Cell k → ℤ) (Q : Finset (Site k)) (H L M : ℕ) (β : ℝ)
    (b₀ : Cell k → Col) (S : Finset (Cell k → Col)) (R : Finset (Site k)) : ℝ :=
  Theta (flipG ((L : ℤ) + 2) g) (Q.image (flipB ((L : ℤ) + 2)).σ.ρ) H M β
    ((flipB ((L : ℤ) + 2)).τ.map b₀) (S.image (flipB ((L : ℤ) + 2)).σ.map)
    (R.image (flipB ((L : ℤ) + 2)).σ.ρ)

/-- The symmetric `Θ`. -/
noncomputable def Thetas (g : Cell k → ℤ) (Q : Finset (Site k)) (H L M : ℕ) (β : ℝ)
    (b₀ : Cell k → Col) (S : Finset (Cell k → Col)) (R : Finset (Site k)) : ℝ :=
  (Theta g Q H M β b₀ S R + ThetaF g Q H L M β b₀ S R) / 2

theorem flipG_flipG (c : ℤ) (g : Cell k → ℤ) : flipG c (flipG c g) = g := by
  funext x
  unfold flipG
  rw [flip_rho_rho, sub_sub_cancel]

theorem thetaF_flip (R : Finset (Site k)) :
    ThetaF (flipG ((L : ℤ) + 2) g) (Q.image (flipB ((L : ℤ) + 2)).σ.ρ) H L M β
        ((flipB ((L : ℤ) + 2)).τ.map b₀) (S.image (flipB ((L : ℤ) + 2)).σ.map)
        (R.image (flipB ((L : ℤ) + 2)).σ.ρ) = Theta g Q H M β b₀ S R := by
  unfold ThetaF
  rw [flipG_flipG, flip_image_image, flip_base_map_map, flip_walls_walls, flip_image_image]

/-- **L5 (ii).**  `Θsym` is invariant under the mirror. -/
theorem thetas_flip (R : Finset (Site k)) :
    Thetas (flipG ((L : ℤ) + 2) g) (Q.image (flipB ((L : ℤ) + 2)).σ.ρ) H L M β
        ((flipB ((L : ℤ) + 2)).τ.map b₀) (S.image (flipB ((L : ℤ) + 2)).σ.map)
        (R.image (flipB ((L : ℤ) + 2)).σ.ρ) = Thetas g Q H L M β b₀ S R := by
  unfold Thetas
  rw [thetaF_flip, add_comm]
  rfl

/-! ## The relevance weight is invariant -/

theorem relPlaq_map (σ : CellSym k) (r : ℕ) (R : Finset (Cell k)) (a : Cell k → Col) :
    relPlaq r (R.image σ.ρ) (σ.map a) = σ.μ '' relPlaq r R a := by
  ext q
  obtain ⟨p, rfl⟩ := σ.μ.surjective q
  rw [σ.μ.injective.mem_set_image]
  have near' : near {(σ.μ p).under} = σ.ρ '' near {p.under} := by
    rw [σ.under, ← Set.image_singleton, σ.near_image]
  have iff : (∃ u ∈ near {(σ.μ p).under}, ∃ w ∈ R.image σ.ρ, Groups.gap u w ≤ r) ↔
      ∃ u ∈ near {p.under}, ∃ w ∈ R, Groups.gap u w ≤ r := by
    rw [near']
    constructor
    · rintro ⟨u, ⟨v, hv, rfl⟩, w, hw, h⟩
      obtain ⟨w', hw', rfl⟩ := mem_image.1 hw
      rw [σ.gap] at h
      exact ⟨v, hv, w', hw', h⟩
    · rintro ⟨u, hu, w, hw, h⟩
      exact ⟨σ.ρ u, Set.mem_image_of_mem _ hu, σ.ρ w, mem_image_of_mem _ hw,
        (σ.gap u w).symm ▸ h⟩
  have s : σ.μ p ∈ surface (σ.map a) ↔ p ∈ surface a := by
    rw [σ.surface_map, σ.μ.injective.mem_set_image]
  have b : (σ.μ p).under ∈ bad (σ.map a) ↔ p.under ∈ bad a := by
    rw [σ.bad_map, σ.under, σ.π.injective.mem_set_image]
  exact and_congr s (and_congr b iff)

variable (c : ℤ)

theorem sload_flip (hk : 2 ≤ k) (h : IsFamily g b₀ S) (u : Cell k) :
    sload ((flipB c).τ.map b₀) (S.image (flipB c).σ.map) ((flipB c).σ.ρ u) = sload b₀ S u := by
  obtain ⟨e, inj, p⟩ := flipF_spec c hk h
  change Groups.load Groups.plaqs (insert _ _) _ = Groups.load Groups.plaqs (insert b₀ S) u
  rw [e, load_image_of inj p]

theorem relevance_flip (hk : 2 ≤ k) (h : IsFamily g b₀ S) (r N₀ : ℕ) (R : Finset (Cell k)) :
    relevance r N₀ ((flipB c).τ.map b₀) (S.image (flipB c).σ.map) (R.image (flipB c).σ.ρ) =
      relevance r N₀ b₀ S R := by
  obtain ⟨e, inj, -⟩ := flipF_spec c hk h
  have one : ∀ a ∈ insert b₀ S,
      (relPlaq r (R.image (flipB c).σ.ρ) (flipF c b₀ a)).ncard = (relPlaq r R a).ncard := by
    intro a _
    unfold flipF
    rw [Function.update_apply]
    split_ifs with ha
    · have f := relPlaq_map (flipB c).τ r R b₀
      have eρ : R.image (flipB c).τ.ρ = R.image (flipB c).σ.ρ := by
        rw [(flipB (k := k) c).ρ_eq]
      rw [eρ] at f
      rw [f, Set.ncard_image_of_injective _ (flipB (k := k) c).τ.μ.injective, ha]
    · rw [relPlaq_map, Set.ncard_image_of_injective _ (flipB (k := k) c).σ.μ.injective]
  have two : relBig N₀ (R.image (flipB c).σ.ρ)
        (sload ((flipB c).τ.map b₀) (S.image (flipB c).σ.map)) =
      Prod.map (flipB c).σ.ρ (flipB c).σ.ρ '' relBig N₀ R (sload b₀ S) := by
    ext ⟨u, w⟩
    obtain ⟨u, rfl⟩ := (flipB (k := k) c).σ.ρ.surjective u
    obtain ⟨w, rfl⟩ := (flipB (k := k) c).σ.ρ.surjective w
    have i : Function.Injective (Prod.map (flipB (k := k) c).σ.ρ (flipB (k := k) c).σ.ρ) :=
      (flipB (k := k) c).σ.ρ.injective.prodMap (flipB (k := k) c).σ.ρ.injective
    have m : ((flipB c).σ.ρ u, (flipB c).σ.ρ w) =
        Prod.map (flipB c).σ.ρ (flipB c).σ.ρ (u, w) := rfl
    rw [m, i.mem_set_image, ← m]
    unfold relBig
    simp only [Set.mem_setOf_eq]
    rw [sload_flip c hk h, (flipB c).σ.gap, (flipB (k := k) c).σ.ρ.injective.mem_finset_image]
  unfold relevance
  rw [e, sum_image inj, sum_congr rfl one, two,
    Set.ncard_image_of_injective _ ((flipB (k := k) c).σ.ρ.injective.prodMap
      (flipB (k := k) c).σ.ρ.injective)]

/-! ## The bound -/

/-- **L4** for the symmetric `Θ`. -/
theorem abs_thetas_le {c : ℝ} (hc : 24 ≤ c) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (g : Cell 2 → ℤ) (Q : Finset (Site 2)) (H L M Rm : ℕ) (b₀ : Cell 2 → Col)
      (S : Finset (Cell 2 → Col)), Env g Q H L M Rm b₀ S → Room H (Rm + 1) →
      ∀ (r N₀ : ℕ), Nat.sqrt N₀ + 1 ≤ r → ∀ R : Finset (Site 2),
        |Thetas g Q H L M β b₀ S R| ≤
          Real.exp (-(c / 2) * R.card) * relevance r N₀ b₀ S R := by
  obtain ⟨β₀, hθ⟩ := abs_theta_le hc
  refine ⟨β₀, fun β hβ g Q H L M Rm b₀ S h room r N₀ hr R ↦ ?_⟩
  have a := hθ β hβ g Q H L M Rm b₀ S h r N₀ hr R
  have b := hθ β hβ _ _ H L M (Rm + 1) _ _ (flip_env le_rfl h room) r N₀ hr
    (R.image (flipB ((L : ℤ) + 2)).σ.ρ)
  rw [relevance_flip _ le_rfl h.special.family,
    card_image_of_injective _ (flipB (k := 2) ((L : ℤ) + 2)).σ.ρ.injective] at b
  unfold Thetas ThetaF
  rw [abs_div, abs_two, div_le_iff₀ two_pos]
  refine (abs_add_le _ _).trans ((add_le_add a b).trans (le_of_eq ?_))
  ring

/-! ## The sum over `R` -/

theorem sum_theta_of_subset (𝓡 : Finset (Finset (Site k))) (h : rangeC g Q H M b₀ S ⊆ 𝓡) :
    ∑ R ∈ 𝓡, Theta g Q H M β b₀ S R = ∑ R ∈ rangeC g Q H M b₀ S, Theta g Q H M β b₀ S R :=
  (sum_subset h fun R _ hR ↦ theta_eq_zero_of_notMem g Q H M β b₀ S R hR).symm

/-- **The sum of `Θsym` is the sum of `Θ` up to a constant.** -/
theorem exists_sum_thetas (hk : 2 ≤ k) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (g : Cell k → ℤ) (Q : Finset (Site k)) (H L M Rm : ℕ) (b₀ : Cell k → Col)
      (S : Finset (Cell k → Col)), Env g Q H L M Rm b₀ S → Room H (Rm + 1) → 16 ≤ H →
      ∀ 𝓡 : Finset (Finset (Site k)), rangeC g Q H M b₀ S ⊆ 𝓡 →
      (rangeC (flipG ((L : ℤ) + 2) g) (Q.image (flipB ((L : ℤ) + 2)).σ.ρ) H M
          ((flipB ((L : ℤ) + 2)).τ.map b₀) (S.image (flipB ((L : ℤ) + 2)).σ.map)) ⊆
        𝓡.image (image (flipB ((L : ℤ) + 2)).σ.ρ) →
      ∑ R ∈ 𝓡, Thetas g Q H L M β b₀ S R =
        (∑ R ∈ rangeC g Q H M b₀ S, Theta g Q H M β b₀ S R) +
          (Real.log (constC (k := k) Q H M β) -
            Real.log (constC (k := k) (Q.image (flipB ((L : ℤ) + 2)).σ.ρ) H M β)) / 2 := by
  obtain ⟨β₀, hθ⟩ := exists_theta (k := k) hk (c := 0) le_rfl
  refine ⟨β₀, fun β hβ g Q H L M Rm b₀ S h room hH 𝓡 h₁ h₂ ↦ ?_⟩
  have h' := flip_env hk h room
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (L : ℤ) + 2 := ⟨_, rfl⟩
  unfold Thetas ThetaF
  rw [← hc] at h' h₂ ⊢
  have e₁ := sum_stepWeight_flip hk h room hH β
  rw [← hc] at e₁
  obtain ⟨V, hV, hs, -, -, hsp, -, -⟩ := exists_interface hk h (admissible_empty b₀ S)
  obtain ⟨V', hV', hs', -, -, hsp', -, -⟩ := exists_interface hk h'
    (admissible_empty (Q := Q.image (flipB c).σ.ρ) (M := M) ((flipB c).τ.map b₀)
      (S.image (flipB c).σ.map))
  obtain ⟨pos, sum, -⟩ := hθ β hβ g Q H L M Rm b₀ S h
  obtain ⟨pos', sum', -⟩ := hθ β hβ _ _ H L M (Rm + 1) _ _ h'
  rw [sum V hV hs, sum' V' hV' hs'] at e₁
  have f := isFamily_of_admissible hk h (admissible_empty (Q := Q) (M := M) b₀ S)
  have low := spinC_low hk h'
    (admissible_empty (Q := Q.image (flipB c).σ.ρ) (M := M) ((flipB c).τ.map b₀)
      (S.image (flipB c).σ.map))
  have rel := flip_spinC c hk (T := ∅) f
  rw [image_empty] at rel
  have glow : ∀ b, bd (ground (flipG c g)) b ≠ 0 →
      -(((H / 2 : ℕ) : ℤ) + 1 + 1) ≤ b.1 0 ∧ b.1 0 + 1 ≤ ((H / 2 : ℕ) : ℤ) + 1 + 1 := by
    intro b hb
    rw [← spins_empty_eq (flipG c g)] at hb
    have := bd_low h'.data.zero_or_one (R := 0) le_rfl (U := ∅)
      (fun y hy ↦ absurd hy (notMem_empty y)) hb
    omega
  have cost_eq : ((cost (ground (flipG c g)) (cylinder (Q.image (flipB c).σ.ρ) H H) V' : ℝ) -
      cost (ground (flipG c g)) (cylinder (Q.image (flipB c).σ.ρ) H H) ∅) =
      (cost (ground g) (cylinder Q H H) V : ℝ) - cost (ground g) (cylinder Q H H) ∅ := by
    have a : ∀ (g₀ : Cell k → ℤ) (P : Finset (Site k)) (W : Finset (Site (k + 1))),
        cost (ground g₀) (cylinder P H H) W = cnt H P (spins (ground g₀) W) := fun _ _ _ ↦ rfl
    rw [a, a, a, a, spins_empty_eq, spins_empty_eq, hsp, hsp', cnt_flip rel low hH,
      cnt_flip (flip_ground c) glow hH]
  rw [cost_eq] at e₁
  have logs := congrArg Real.log e₁
  rw [Real.log_mul pos'.ne' (Real.exp_pos _).ne', Real.log_mul pos.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp] at logs
  have img : ∑ R ∈ 𝓡, Theta (flipG c g) (Q.image (flipB c).σ.ρ) H M β ((flipB c).τ.map b₀)
        (S.image (flipB c).σ.map) (R.image (flipB c).σ.ρ) =
      ∑ R ∈ rangeC (flipG c g) (Q.image (flipB c).σ.ρ) H M ((flipB c).τ.map b₀)
        (S.image (flipB c).σ.map), Theta (flipG c g) (Q.image (flipB c).σ.ρ) H M β
          ((flipB c).τ.map b₀) (S.image (flipB c).σ.map) R := by
    rw [← sum_theta_of_subset _ h₂,
      sum_image (image_injective (flipB (k := k) c).σ.ρ.injective).injOn]
  rw [← sum_div, sum_add_distrib, sum_theta_of_subset _ h₁, img]
  linarith

/-! ## Translations -/

/-- The translation seen in the mirror. -/
def flipW (w : Cell k) : Cell k := fun i ↦ -w i.rev

theorem flip_rho_shift (c : ℤ) (w x : Cell k) :
    (flipB c).σ.ρ (x + w) = (flipB c).σ.ρ x + flipW w := by
  funext i
  rw [Pi.add_apply, flip_rho_apply, flip_rho_apply, Pi.add_apply]
  unfold flipW
  ring

theorem flip_rho_unshift (c : ℤ) (w x : Cell k) :
    (flipB c).σ.ρ (x + -flipW w) = (flipB c).σ.ρ x + -w := by
  funext i
  rw [Pi.add_apply, flip_rho_apply, flip_rho_apply, Pi.add_apply, Pi.neg_apply, Pi.neg_apply]
  unfold flipW
  rw [Fin.rev_rev]
  ring

theorem flip_image_shift (c : ℤ) (w : Cell k) (A : Finset (Cell k)) :
    (A.image fun x ↦ x + w).image (flipB c).σ.ρ =
      (A.image (flipB c).σ.ρ).image fun x ↦ x + flipW w := by
  rw [image_image, image_image]
  exact image_congr fun x _ ↦ flip_rho_shift c w x

theorem flip_map_shift (c : ℤ) (w : Cell k) (a : Cell k → Col) :
    (flipB c).σ.map ((CellSym.shiftBy w).map a) =
      (CellSym.shiftBy (flipW w)).map ((flipB c).σ.map a) := by
  funext x
  change mirrorCol 0 (a ((flipB c).σ.ρ.symm x + -w)) =
    mirrorCol 0 (a ((flipB c).σ.ρ.symm (x + -flipW w)))
  rw [flip_rho_symm, flip_rho_symm, flip_rho_unshift]

theorem flip_base_map_shift (c : ℤ) (w : Cell k) (a : Cell k → Col) :
    (flipB c).τ.map ((CellSym.shiftBy w).map a) =
      (CellSym.shiftBy (flipW w)).map ((flipB c).τ.map a) := by
  funext x
  have e : ∀ y : Cell k, (flipB c).τ.ρ.symm y = (flipB c).σ.ρ y := fun y ↦ by
    rw [(flipB (k := k) c).ρ_eq, flip_rho_symm]
  change mirrorCol 1 (a ((flipB c).τ.ρ.symm x + -w)) =
    mirrorCol 1 (a ((flipB c).τ.ρ.symm (x + -flipW w)))
  rw [e, e, flip_rho_unshift]

/-- **L5 (i).**  `Θsym` is invariant under translations. -/
theorem thetas_shift (w : Cell k) (hk : 2 ≤ k) {g' : Cell k → ℤ} (h : Env g Q H L M Rm b₀ S)
    (h' : Env g' (Q.image fun x ↦ x + w) H L M Rm ((CellSym.shiftBy w).map b₀)
      (S.image (CellSym.shiftBy w).map)) (room : Room H (Rm + 1)) (R : Finset (Site k)) :
    Thetas g' (Q.image fun x ↦ x + w) H L M β ((CellSym.shiftBy w).map b₀)
        (S.image (CellSym.shiftBy w).map) (R.image fun x ↦ x + w) =
      Thetas g Q H L M β b₀ S R := by
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (L : ℤ) + 2 := ⟨_, rfl⟩
  have f := flip_env hk h room
  have f' := flip_env hk h' room
  rw [← hc] at f f'
  have walls : (S.image (CellSym.shiftBy w).map).image (flipB c).σ.map =
      (S.image (flipB c).σ.map).image (CellSym.shiftBy (flipW w)).map := by
    rw [image_image, image_image]
    exact image_congr fun a _ ↦ flip_map_shift c w a
  rw [flip_image_shift, flip_base_map_shift, walls] at f'
  have two := theta_shift (β := β) (flipW w) hk f f' (R.image (flipB c).σ.ρ)
  unfold Thetas ThetaF
  rw [← hc, theta_shift w hk h h', flip_image_shift, flip_image_shift, flip_base_map_shift,
    walls, two]

/-! ## Two boxes -/

/-- **L9** for the symmetric `Θ`. -/
theorem abs_thetas_two_le {c : ℝ} (hc : 24 ≤ c) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (g : Cell 2 → ℤ) (Q Q' : Finset (Site 2)) (H L M Rm Rm' : ℕ) (b₀ : Cell 2 → Col)
      (S : Finset (Cell 2 → Col)), Env g Q H L M Rm b₀ S → Env g Q' H L M Rm' b₀ S → Q ⊆ Q' →
      Room H (Rm + 1) → Room H (Rm' + 1) →
      ∀ (r N₀ : ℕ), Nat.sqrt N₀ + 1 ≤ r → ∀ (R : Finset (Site 2)) (d : ℕ), 1 ≤ d →
      (∀ y ∈ R, ∀ z ∉ Q, d ≤ Groups.gap y z) →
      |Thetas g Q H L M β b₀ S R - Thetas g Q' H L M β b₀ S R| ≤
        Real.exp (-(c / 8) * R.card) * relevance r N₀ b₀ S R * Real.exp (-(β * d / 32)) := by
  obtain ⟨β₀, hθ⟩ := abs_theta_two_le hc
  refine ⟨β₀, fun β hβ g Q Q' H L M Rm Rm' b₀ S h h' hQ room room' r N₀ hr R d hd1 hd ↦ ?_⟩
  have a := hθ β hβ g Q Q' H L L M Rm Rm' b₀ S h h' hQ r N₀ hr R d hd1 hd
  have far : ∀ y ∈ R.image (flipB ((L : ℤ) + 2)).σ.ρ,
      ∀ z ∉ Q.image (flipB ((L : ℤ) + 2)).σ.ρ, d ≤ Groups.gap y z := by
    intro y hy z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    obtain ⟨w, rfl⟩ := (flipB (k := 2) ((L : ℤ) + 2)).σ.ρ.surjective z
    rw [(flipB (k := 2) ((L : ℤ) + 2)).σ.gap]
    exact hd x hx w fun m ↦ hz (mem_image_of_mem _ m)
  have b := hθ β hβ _ _ _ H L L M (Rm + 1) (Rm' + 1) _ _ (flip_env le_rfl h room)
    (flip_env le_rfl h' room') (image_subset_image hQ) r N₀ hr _ d hd1 far
  rw [relevance_flip _ le_rfl h.special.family,
    card_image_of_injective _ (flipB (k := 2) ((L : ℤ) + 2)).σ.ρ.injective] at b
  unfold Thetas ThetaF
  have e : ∀ x y z w : ℝ, (x + y) / 2 - (z + w) / 2 = ((x - z) + (y - w)) / 2 :=
    fun _ _ _ _ ↦ by ring
  rw [e, abs_div, abs_two, div_le_iff₀ two_pos]
  refine (abs_add_le _ _).trans ((add_le_add a b).trans (le_of_eq ?_))
  ring

end ColdIsing.Stepped
