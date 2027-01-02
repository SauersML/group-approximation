/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Translate
public import ColdIsingBox.Stepped.NearWeight
public import ColdIsingBox.Stepped.Sym

/-!
# The weight of a decoration on a field (`Θ♭`)

The set `R` of cells is moved so that its lower corner is the origin, the field with it, and
the symmetric `Θ` is evaluated in a fixed reference box.  The result does not change when the
field and `R` are translated together, and it is bounded by `exp (-(c/2) |R|) n_R`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s : ℤ} {σ : ℤ → ℤ} {a : Cell 2 → Col} {rm N₀ H L M : ℕ} {β : ℝ}
  {Q₀ : Finset (Contours.Site 2)} {R : Finset (Cell 2)} {w : Cell 2}

/-- The relevance weight moves with the field. -/
theorem nR_map (σ : CellSym 2) (rm N₀ : ℕ) (a : Cell 2 → Col) (R : Finset (Cell 2)) :
    nR rm N₀ (σ.map a) (R.image σ.ρ) = nR rm N₀ a R := by
  have big : relBig N₀ (R.image σ.ρ) (Groups.plaqs (σ.map a)) =
      Prod.map σ.ρ σ.ρ '' relBig N₀ R (Groups.plaqs a) := by
    ext ⟨x, y⟩
    obtain ⟨u, rfl⟩ := σ.ρ.surjective x
    obtain ⟨z, rfl⟩ := σ.ρ.surjective y
    have e : (σ.ρ u, σ.ρ z) = Prod.map σ.ρ σ.ρ (u, z) := rfl
    rw [e, (σ.ρ.injective.prodMap σ.ρ.injective).mem_set_image]
    simp only [relBig, Set.mem_setOf_eq, Prod.map_apply, σ.ρ.injective.mem_finset_image,
      σ.plaqs_map, σ.gap]
  unfold nR
  rw [relPlaq_map, big, Set.ncard_image_of_injective _ σ.μ.injective,
    Set.ncard_image_of_injective _ (σ.ρ.injective.prodMap σ.ρ.injective)]

/-- The lower corner of a set of cells. -/
noncomputable def corner (R : Finset (Cell 2)) : Cell 2 := fun i ↦
  if h : R.Nonempty then (R.image fun x ↦ x i).min' (h.image _) else 0

theorem corner_shift (h : R.Nonempty) (w : Cell 2) :
    corner (R.image fun x ↦ x + w) = corner R + w := by
  funext i
  have h' : (R.image fun x ↦ x + w).Nonempty := h.image _
  rw [Pi.add_apply]
  unfold corner
  rw [dif_pos h, dif_pos h']
  refine le_antisymm ?_ (le_min' _ _ _ fun y hy ↦ ?_)
  · obtain ⟨x, hx, e⟩ := mem_image.1 (min'_mem _ (h.image fun x : Cell 2 ↦ x i))
    refine min'_le _ _ (mem_image.2 ⟨x + w, mem_image_of_mem (fun y : Cell 2 ↦ y + w) hx, ?_⟩)
    rw [Pi.add_apply, e]
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    rw [Pi.add_apply]
    have := min'_le (R.image fun x ↦ x i) (x i) (mem_image_of_mem _ hx)
    omega

/-- The centre of the reference box. -/
noncomputable def mid (Q₀ : Finset (Contours.Site 2)) : Cell 2 := fun i ↦
  if h : Q₀.Nonempty then
    ((Q₀.image fun x ↦ x i).min' (h.image _) + (Q₀.image fun x ↦ x i).max' (h.image _)) / 2
  else 0

/-- The vector which moves the lower corner of `R` to the centre of the reference box. -/
noncomputable def pin (Q₀ : Finset (Contours.Site 2)) (R : Finset (Cell 2)) : Cell 2 :=
  corner R - mid Q₀

theorem pin_shift {Q₀ : Finset (Contours.Site 2)} {R : Finset (Cell 2)} (h : R.Nonempty)
    (w : Cell 2) : pin Q₀ (R.image fun x ↦ x + w) = pin Q₀ R + w := by
  unfold pin
  rw [corner_shift h w]
  abel

/-- The symmetric `Θ` of the field `a` in the reference box, over some heights for which this is
an environment (`Θ` near `R` does not depend on the choice), and `0` if there are none. -/
noncomputable def thAt (Q₀ : Finset (Contours.Site 2)) (H L M : ℕ) (β : ℝ) (a : Cell 2 → Col)
    (R : Finset (Cell 2)) : ℝ :=
  if h : ∃ g : Cell 2 → ℤ, ∃ Rm, Env g Q₀ H L M Rm (rest a) (family a) ∧ Room H (Rm + 1) then
    Thetas h.choose Q₀ H L M β (rest a) (family a) R else 0

/-- **`Θ♭`**: the value on the field moved to the corner of `R`. -/
noncomputable def thRaw (Q₀ : Finset (Contours.Site 2)) (H L M : ℕ) (β : ℝ) (a : Cell 2 → Col)
    (R : Finset (Cell 2)) : ℝ :=
  thAt Q₀ H L M β (fun x ↦ a (x + pin Q₀ R)) (R.image fun x ↦ x - pin Q₀ R)

/-- `Θ♭` does not change when the field and the set are translated together. -/
theorem thRaw_shift (h : R.Nonempty) (w : Cell 2) :
    thRaw Q₀ H L M β ((tr w).map a) (R.image fun x ↦ x + w) = thRaw Q₀ H L M β a R := by
  have c := pin_shift (Q₀ := Q₀) h w
  have e : ∀ x : Cell 2, x + (pin Q₀ R + w) - w = x + pin Q₀ R := fun x ↦ by abel
  unfold thRaw
  rw [c, image_image]
  congr 1
  · funext x
    rw [tr_apply, e]
  · exact image_congr fun x _ ↦ by
      change x + w - (pin Q₀ R + w) = x - pin Q₀ R
      abel

/-- **L4** for `Θ♭`. -/
theorem abs_thRaw_le {c : ℝ} (hc : 24 ≤ c) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (Q₀ : Finset (Contours.Site 2)) (H L M : ℕ) (s : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col),
      Good s σ a → ∀ (rm N₀ : ℕ), Nat.sqrt N₀ + 1 ≤ rm → ∀ R : Finset (Cell 2),
        |thRaw Q₀ H L M β a R| ≤ Real.exp (-(c / 2) * R.card) * nR rm N₀ a R := by
  obtain ⟨β₀, hθ⟩ := abs_thetas_le hc
  refine ⟨β₀, fun β hβ Q₀ H L M s σ a good rm N₀ hr R ↦ ?_⟩
  unfold thRaw thAt
  split_ifs with env
  swap
  · rw [abs_zero]
    positivity
  obtain ⟨Rm, env', room⟩ := env.choose_spec
  have e : (fun x ↦ a (x + pin Q₀ R)) = (tr (-pin Q₀ R)).map a := by
    funext x
    rw [tr_apply, sub_neg_eq_add]
  have im : (R.image fun x ↦ x - pin Q₀ R) = R.image (tr (-pin Q₀ R)).ρ :=
    image_congr fun x _ ↦ sub_eq_add_neg x (pin Q₀ R)
  have good' := good.tr (-pin Q₀ R)
  have count : relevance rm N₀ (rest fun x ↦ a (x + pin Q₀ R))
      (family fun x ↦ a (x + pin Q₀ R)) (R.image fun x ↦ x - pin Q₀ R) = nR rm N₀ a R := by
    rw [e, im, relevance_eq_nR ⟨good'.near.column, good'.near.finite⟩ good'.few]
    exact nR_map _ _ _ _ _
  have card : (R.image fun x ↦ x - pin Q₀ R).card = R.card :=
    card_image_of_injective _ sub_left_injective
  have t := hθ β hβ _ Q₀ H L M Rm _ _ env' room rm N₀ hr (R.image fun x ↦ x - pin Q₀ R)
  rwa [count, card] at t

end ColdIsing.Stepped
