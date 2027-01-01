/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.BlockDeco
public import ColdIsingBox.Stepped.Local
public import ColdIsingBox.Stepped.BlockData
public import ColdIsingBox.Stepped.Chain

/-!
# The weight of a block (P7 S4, definitions)

`X B` is the local form (L6) of `∑_R x_R` restricted to the wall plaquettes and the large cells
of the block.  The weight of a decorated block is
`exp (-β exc B - X B + ψ̄ n) ∏_{R ∈ D} q_R`, and it does not change under the mirror image.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s : ℤ} {r rm N₀ ρ₀ H L M : ℕ} {β c : ℝ} {Q₀ : Finset (Contours.Site 2)}

/-- `ψ_R`. -/
noncomputable def psiR (c : ℝ) (R : Finset (Cell 2)) : ℝ := Real.exp (-(c / 2) * R.card)

theorem psiR_image (c : ℝ) (e : Cell 2 ≃ Cell 2) (R : Finset (Cell 2)) :
    psiR c (R.image e) = psiR c R := by
  unfold psiR
  rw [card_image_of_injective _ e.injective]

theorem footLinked_map (σ : CellSym 2) {F : Finset (Cell 2)} (h : FootLinked F) :
    FootLinked (F.image σ.ρ) := by
  intro B hB hne hne'
  have back : B.image σ.ρ.symm ⊆ F := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (hB hy)
    rwa [σ.ρ.symm_apply_apply]
  have rest : (F \ B.image σ.ρ.symm).Nonempty := by
    obtain ⟨y, hy⟩ := hne'
    obtain ⟨hy, ny⟩ := mem_sdiff.1 hy
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    refine ⟨z, mem_sdiff.2 ⟨hz, fun m ↦ ny ?_⟩⟩
    obtain ⟨w, hw, e⟩ := mem_image.1 m
    rw [← e, σ.ρ.apply_symm_apply]
    exact hw
  obtain ⟨a, ha, b, hb, hab⟩ := h _ back (hne.image _) rest
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
  obtain ⟨ha, na⟩ := mem_sdiff.1 ha
  refine ⟨σ.ρ a, mem_sdiff.2 ⟨mem_image_of_mem _ ha, fun m ↦ na ?_⟩, y, hy, ?_⟩
  · exact mem_image.2 ⟨σ.ρ a, m, σ.ρ.symm_apply_apply a⟩
  · have g := Groups.mem_cube.1 hab
    refine Groups.mem_cube.2 ?_
    have e := σ.gap a (σ.ρ.symm y)
    rw [σ.ρ.apply_symm_apply] at e
    rw [e]
    exact g

theorem nearSets_map_mem (σ : CellSym 2) {r ρ₀ : ℕ} {U R : Finset (Cell 2)}
    (h : R ∈ nearSets r ρ₀ U) : R.image σ.ρ ∈ nearSets r ρ₀ (U.image σ.ρ) := by
  obtain ⟨hl, hc, u, hu, w, hw, hg⟩ := mem_nearSets.1 h
  refine mem_nearSets.2 ⟨footLinked_map σ hl, card_image_le.trans hc, σ.ρ u,
    mem_image_of_mem _ hu, σ.ρ w, mem_image_of_mem _ hw, ?_⟩
  rw [σ.gap]
  exact hg

/-- A sum over the linked sets near `U` may be taken over those near the image of `U`. -/
theorem sum_nearSets_map (σ : CellSym 2) (r ρ₀ : ℕ) (U : Finset (Cell 2))
    (f g : Finset (Cell 2) → ℝ) (e : ∀ R, g (R.image σ.ρ) = f R) :
    ∑ R ∈ nearSets r ρ₀ (U.image σ.ρ), g R = ∑ R ∈ nearSets r ρ₀ U, f R := by
  have img : nearSets r ρ₀ (U.image σ.ρ) = (nearSets r ρ₀ U).image (image σ.ρ) := by
    ext R
    rw [mem_image]
    constructor
    · intro h
      have back : ∀ A : Finset (Cell 2), (A.image σ.ρ.symm).image σ.ρ = A := fun A ↦ by
        rw [image_image, σ.ρ.self_comp_symm, image_id]
      refine ⟨R.image σ.ρ.symm, ?_, back R⟩
      obtain ⟨hl, hc, u, hu, w, hw, hg⟩ := mem_nearSets.1 h
      obtain ⟨u₀, hu₀, rfl⟩ := mem_image.1 hu
      have hlink : FootLinked (R.image σ.ρ.symm) := by
        intro B hB hne hne'
        have back' : B.image σ.ρ ⊆ R := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
          obtain ⟨z, hz, rfl⟩ := mem_image.1 (hB hy)
          rwa [σ.ρ.apply_symm_apply]
        have rest : (R \ B.image σ.ρ).Nonempty := by
          obtain ⟨y, hy⟩ := hne'
          obtain ⟨hy, ny⟩ := mem_sdiff.1 hy
          obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
          refine ⟨z, mem_sdiff.2 ⟨hz, fun m ↦ ny ?_⟩⟩
          obtain ⟨v, hv, ev⟩ := mem_image.1 m
          rw [← ev, σ.ρ.symm_apply_apply]
          exact hv
        obtain ⟨a, ha, b, hb, hab⟩ := hl _ back' (hne.image _) rest
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
        obtain ⟨ha, na⟩ := mem_sdiff.1 ha
        refine ⟨σ.ρ.symm a, mem_sdiff.2 ⟨mem_image_of_mem _ ha, fun m ↦ na ?_⟩, y, hy, ?_⟩
        · exact mem_image.2 ⟨σ.ρ.symm a, m, σ.ρ.apply_symm_apply a⟩
        · have g' := Groups.mem_cube.1 hab
          refine Groups.mem_cube.2 ?_
          have e' := σ.gap (σ.ρ.symm a) y
          rw [σ.ρ.apply_symm_apply] at e'
          rw [← e']
          exact g'
      refine mem_nearSets.2 ⟨hlink, card_image_le.trans hc, u₀, hu₀, σ.ρ.symm w,
        mem_image_of_mem _ hw, ?_⟩
      have e' := σ.gap u₀ (σ.ρ.symm w)
      rw [σ.ρ.apply_symm_apply] at e'
      rw [← e']
      exact hg
    · rintro ⟨A, hA, rfl⟩
      exact nearSets_map_mem σ hA
  rw [img, sum_image (image_injective σ.ρ.injective).injOn]
  exact sum_congr rfl fun R _ ↦ e R

/-- `ψ̄` is invariant under the symmetries. -/
theorem psiBar_map (σ : CellSym 2) (c : ℝ) (rm ρ₀ : ℕ) (p : Piece 2) :
    psiBar (psiR c) rm ρ₀ (σ.π p) = psiBar (psiR c) rm ρ₀ p := by
  unfold psiBar
  rw [pcells_image]
  exact sum_nearSets_map σ _ _ _ _ _ fun R ↦ psiR_image c σ.ρ R

/-- `χ` is invariant under the symmetries. -/
theorem chi_map (σ : CellSym 2) (c : ℝ) (ρ₀ : ℕ) (u : Cell 2) (n : ℕ) :
    chi (psiR c) ρ₀ (σ.ρ u) n = chi (psiR c) ρ₀ u n := by
  unfold chi
  rw [show ({σ.ρ u} : Finset (Cell 2)) = ({u} : Finset (Cell 2)).image σ.ρ from
    (image_singleton _ _).symm]
  refine sum_nearSets_map σ _ _ _ _ _ fun R ↦ ?_
  rw [psiR_image]
  have e : ((R.image σ.ρ).filter fun w ↦ (Groups.gap (σ.ρ u) w : ℝ) ≤ 2 * Real.sqrt n) =
      (R.filter fun w ↦ (Groups.gap u w : ℝ) ≤ 2 * Real.sqrt n).image σ.ρ := by
    rw [filter_image]
    simp only [σ.gap]
  rw [e, card_image_of_injective _ σ.ρ.injective]

/-- The large cells of a block. -/
noncomputable def Block.large (B : Block r N₀ s) : Finset (Cell 2) :=
  ((winP B (-3) (B.n + 3)).biUnion pcells).filter fun u ↦
    N₀ < Groups.plaqs B.b u ∧ 0 ≤ tm s u ∧ tm s u < B.n

/-- **`X B`**: the x-part of the block. -/
noncomputable def Block.xB (B : Block r N₀ s) (rm ρ₀ : ℕ) (c : ℝ) : ℝ :=
  (∑ p ∈ winP B 0 B.n, (platesOver B.b p : ℝ) * psiBar (psiR c) rm ρ₀ p) +
    ∑ u ∈ B.large, chi (psiR c) ρ₀ u (Groups.plaqs B.b u)

theorem Block.winP_mirror (B : Block r N₀ s) (a b : ℤ) :
    winP B.mirror a b = (winP B a b).image mirrorPiece := by
  ext q
  obtain ⟨p, rfl⟩ := (mirrorPiece (k := 2)).surjective q
  rw [(mirrorPiece (k := 2)).injective.mem_finset_image, mem_winP, mem_winP, ptime_mirror]
  have e : B.mirror.b = mir.map B.b := rfl
  rw [e, mir.bad_map]
  change (mir.π p ∈ mir.π '' bad B.b ∧ _) ↔ _
  rw [mir.π.injective.mem_set_image]

theorem Block.large_mirror (B : Block r N₀ s) : B.mirror.large = B.large.image mirrorCell := by
  have pc : ∀ p : Piece 2, pcells (mirrorPiece p) = (pcells p).image mirrorCell :=
    fun p ↦ pcells_image mir p
  have n : B.mirror.n = B.n := rfl
  ext v
  obtain ⟨u, rfl⟩ := (mirrorCell (k := 2)).surjective v
  have load : Groups.plaqs B.mirror.b (mirrorCell u) = Groups.plaqs B.b u := mir.plaqs_map B.b u
  rw [(mirrorCell (k := 2)).injective.mem_finset_image]
  unfold Block.large
  rw [mem_filter, mem_filter, load, tm_mirrorCell, n, B.winP_mirror, image_biUnion]
  refine and_congr_left' ?_
  have e : ((winP B (-3) (B.n + 3)).biUnion fun p ↦ pcells (mirrorPiece p)) =
      ((winP B (-3) (B.n + 3)).biUnion pcells).image mirrorCell := by
    rw [biUnion_image]
    exact biUnion_congr rfl fun p _ ↦ pc p
  rw [e, (mirrorCell (k := 2)).injective.mem_finset_image]

theorem Block.xB_mirror (B : Block r N₀ s) : B.mirror.xB rm ρ₀ c = B.xB rm ρ₀ c := by
  unfold Block.xB
  have n : B.mirror.n = B.n := rfl
  rw [n, B.winP_mirror, B.large_mirror, sum_image (mirrorPiece (k := 2)).injective.injOn,
    sum_image (mirrorCell (k := 2)).injective.injOn]
  refine congrArg₂ _ (sum_congr rfl fun p _ ↦ ?_) (sum_congr rfl fun u _ ↦ ?_)
  · have a : platesOver B.mirror.b (mirrorPiece p) = platesOver B.b p := plates_mir p
    have b : psiBar (psiR c) rm ρ₀ (mirrorPiece p) = psiBar (psiR c) rm ρ₀ p :=
      psiBar_map mir c rm ρ₀ p
    rw [a, b]
  · have load : Groups.plaqs B.mirror.b (mirrorCell u) = Groups.plaqs B.b u := mir.plaqs_map B.b u
    have e : chi (psiR c) ρ₀ (mirrorCell u) (Groups.plaqs B.b u) =
        chi (psiR c) ρ₀ u (Groups.plaqs B.b u) := chi_map mir c ρ₀ u _
    rw [load, e]

theorem Block.exc_mirror (B : Block r N₀ s) : B.mirror.exc = B.exc := by
  unfold Block.exc
  exact sum_congr rfl fun t _ ↦ texc_mir _

/-- `ψ̄` of a vertical plaquette. -/
noncomputable def psiV (c : ℝ) (rm ρ₀ : ℕ) : ℝ := psiBar (psiR c) rm ρ₀ (.face 0 0)

/-- **The weight of a decorated block.** -/
noncomputable def Block.wt (B : Block r N₀ s) (D : Finset (Finset (Cell 2)))
    (Q₀ : Finset (Contours.Site 2)) (H L M rm ρ₀ : ℕ) (β c : ℝ) : ℝ :=
  Real.exp (-(β * B.exc) - B.xB rm ρ₀ c + psiV c rm ρ₀ * B.n) *
    ∏ R ∈ D, B.qR Q₀ H L M rm β c R

theorem Block.wt_mirror (B : Block r N₀ s) (D : Finset (Finset (Cell 2))) :
    B.mirror.wt (D.image (image mirrorCell)) Q₀ H L M rm ρ₀ β c =
      B.wt D Q₀ H L M rm ρ₀ β c := by
  have n : B.mirror.n = B.n := rfl
  unfold Block.wt
  rw [B.exc_mirror, B.xB_mirror, n,
    prod_image (image_injective (mirrorCell (k := 2)).injective).injOn]
  exact congrArg _ (prod_congr rfl fun R _ ↦ B.qR_mirror R)

theorem Block.wt_pos (B : Block r N₀ s) {D : Finset (Finset (Cell 2))}
    (h : ∀ R ∈ D, 0 < B.qR Q₀ H L M rm β c R) : 0 < B.wt D Q₀ H L M rm ρ₀ β c :=
  mul_pos (Real.exp_pos _) (prod_pos h)

end ColdIsing.Stepped
