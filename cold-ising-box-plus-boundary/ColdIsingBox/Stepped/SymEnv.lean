/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.CellSym

/-!
# A symmetry applied to a base and standard walls

The standard walls are moved by `σ`, the base by `τ`, which is `σ` followed by a vertical shift by
`d`.  Composing and then moving gives the same as moving and then composing, and families stay
families.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset
open ColdIsing.Frame (IsAllowed groupExcess)

variable {k : ℕ}

/-- A symmetry `σ` of the standard walls with its companion `τ` for the base. -/
structure BaseSym (k : ℕ) where
  σ : CellSym k
  τ : CellSym k
  ε : ℤ →+ ℤ
  d : ℤ
  ρ_eq : τ.ρ = σ.ρ
  π_eq : τ.π = σ.π
  ν_eq : τ.ν = σ.ν
  flat_eq : ∀ h, σ.κ (flat h) = flat (ε h)
  shift_eq : ∀ t a, σ.κ (shift t a) = shift (ε t) (σ.κ a)
  height_eq : ∀ a, IsColumn a → Walls.height (σ.κ a) = ε (Walls.height a)
  base_eq : ∀ a, τ.κ a = shift d (σ.κ a)

namespace BaseSym

variable (Ψ : BaseSym k)

theorem level_zero : Ψ.σ.κ (flat 0) = flat 0 := by
  rw [Ψ.flat_eq, map_zero]

theorem base_flat (h : ℤ) : Ψ.τ.κ (flat h) = flat (Ψ.ε h + Ψ.d) := by
  rw [Ψ.base_eq, Ψ.flat_eq]
  funext z
  change (if z - Ψ.d < Ψ.ε h then (1 : ℤ) else 0) = if z < Ψ.ε h + Ψ.d then 1 else 0
  exact if_congr (by omega) rfl rfl

theorem base_map_apply (a : Cell k → Col) (x : Cell k) :
    Ψ.τ.map a (Ψ.σ.ρ x) = Ψ.τ.κ (a x) := by
  rw [← Ψ.ρ_eq, Ψ.τ.map_apply]

theorem base_bad (a : Cell k → Col) : bad (Ψ.τ.map a) = Ψ.σ.π '' bad a := by
  rw [Ψ.τ.bad_map, Ψ.π_eq]

theorem shift_shift (s t : ℤ) (a : Col) : shift s (shift t a) = shift (t + s) a := by
  funext z
  unfold Walls.shift
  congr 1
  ring

variable {g g' : Cell k → ℤ} {b₀ : Cell k → Col} {F : Finset (Cell k → Col)}

/-- The image of the base is not among the images of the walls. -/
theorem base_notMem (h : IsFamily g b₀ F) : Ψ.τ.map b₀ ∉ F.image Ψ.σ.map := by
  intro hm
  obtain ⟨c, hc, e⟩ := mem_image.1 hm
  obtain ⟨p, hp, hw⟩ := (h.standard c hc).wall
  have hb : bad c = bad b₀ := by
    have := congrArg bad e
    rw [Ψ.σ.bad_map, Ψ.base_bad] at this
    exact Ψ.σ.π.injective.image_injective this
  have hv : ∃ v, v ∈ p.verts := by
    cases p with
    | cell x => exact ⟨x, fun j ↦ ⟨le_rfl, by omega⟩⟩
    | face x i =>
      refine ⟨x + dir i, by simp [dir], fun j ↦ ?_⟩
      simp only [Pi.add_apply, dir, Pi.single_apply]
      split_ifs <;> omega
  obtain ⟨v, hv⟩ := hv
  have h₁ : v ∈ vset (bad c) := ⟨p, hp, hv⟩
  exact Set.disjoint_left.1 (h.apart_base c hc) (hb ▸ h₁) h₁

theorem isFamily_map (hg : ∀ x, Ψ.τ.κ (flat (g x)) = flat (g' (Ψ.σ.ρ x)))
    (h : IsFamily g b₀ F) : IsFamily g' (Ψ.τ.map b₀) (F.image Ψ.σ.map) where
  config := Ψ.τ.isConfig_map (fun x ↦ by rw [Ψ.ρ_eq]; exact hg x) h.config
  infinite w hw := by
    obtain ⟨q, hq, rfl⟩ := hw
    rw [Ψ.base_bad] at hq ⊢
    obtain ⟨p, hp, rfl⟩ := hq
    have e : {r | Relation.ReflTransGen (Walls.Linked (Ψ.σ.π '' bad b₀)) (Ψ.σ.π p) r} =
        Ψ.σ.π '' {r | Relation.ReflTransGen (Walls.Linked (bad b₀)) p r} := by
      ext y
      obtain ⟨r, rfl⟩ := Ψ.σ.π.surjective y
      rw [Ψ.σ.π.injective.mem_set_image]
      exact CellSym.rtg_image Ψ.σ.π (Ψ.σ.linked_image (bad b₀)) p r
    rw [e]
    exact (h.infinite _ ⟨p, hp, rfl⟩).image Ψ.σ.π.injective.injOn
  standard := by
    rw [forall_mem_image]
    exact fun b hb ↦ Ψ.σ.isStandard_map Ψ.level_zero (h.standard b hb)
  apart_base := by
    rw [forall_mem_image]
    intro b hb
    rw [Ψ.base_bad, Ψ.σ.bad_map, Ψ.σ.vset_image, Ψ.σ.vset_image]
    exact (Set.disjoint_image_iff Ψ.σ.ν.injective).2 (h.apart_base b hb)
  apart := by
    rw [forall_mem_image]
    intro b hb
    rw [forall_mem_image]
    intro b' hb' hne
    rw [Ψ.σ.bad_map, Ψ.σ.bad_map, Ψ.σ.vset_image, Ψ.σ.vset_image]
    exact (Set.disjoint_image_iff Ψ.σ.ν.injective).2
      (h.apart b hb b' hb' fun e ↦ hne (e ▸ rfl))

/-- **Composing commutes with the symmetry.** -/
theorem compose_map (hk : 2 ≤ k) (h : IsFamily g b₀ F) (x : Cell k) :
    compose (Ψ.τ.map b₀) (F.image Ψ.σ.map) (Ψ.σ.ρ x) = Ψ.τ.κ (compose b₀ F x) := by
  have P := facts_of_two_le hk
  have n₀ : b₀ ∉ F := notMem_base P h
  have n₀' := Ψ.base_notMem h
  set f : (Cell k → Col) → (Cell k → Col) := Function.update Ψ.σ.map b₀ (Ψ.τ.map b₀) with hf
  have f₀ : f b₀ = Ψ.τ.map b₀ := by rw [hf, Function.update_self]
  have f₁ : ∀ c ∈ F, f c = Ψ.σ.map c := fun c hc ↦ by
    rw [hf, Function.update_of_ne]
    exact fun e ↦ n₀ (e ▸ hc)
  have img : insert (Ψ.τ.map b₀) (F.image Ψ.σ.map) = (insert b₀ F).image f := by
    rw [image_insert, f₀]
    exact congrArg _ (image_congr fun c hc ↦ (f₁ c hc).symm)
  have inj : Set.InjOn f ↑(insert b₀ F) := by
    intro a ha c hc e
    rcases mem_insert.1 (mem_coe.1 ha) with ha | ha <;>
      rcases mem_insert.1 (mem_coe.1 hc) with hc | hc
    · rw [ha, hc]
    · rw [ha, f₀, f₁ c hc] at e
      exact absurd (mem_image_of_mem Ψ.σ.map hc) (e ▸ n₀')
    · rw [hc, f₀, f₁ a ha] at e
      exact absurd (mem_image_of_mem Ψ.σ.map ha) (e.symm ▸ n₀')
    · rw [f₁ a ha, f₁ c hc] at e
      exact Ψ.σ.map.injective e
  have col : ∀ c ∈ insert b₀ F, IsColumn (c x) := by
    intro c hc
    rcases mem_insert.1 hc with rfl | hc
    · exact h.config.column x
    · exact (h.standard c hc).config.column x
  have val : ∀ c ∈ insert b₀ F,
      f c (Ψ.σ.ρ x) = if c = b₀ then Ψ.τ.κ (c x) else Ψ.σ.κ (c x) := by
    intro c hc
    split_ifs with e
    · rw [e, f₀, Ψ.base_map_apply]
    · rw [f₁ c ((mem_insert.1 hc).resolve_left e), Ψ.σ.map_apply]
  have reg : ∀ c ∈ insert b₀ F, (Regular (f c (Ψ.σ.ρ x)) ↔ Regular (c x)) := by
    intro c hc
    rw [val c hc]
    split_ifs
    · exact Ψ.τ.regular _
    · exact Ψ.σ.regular _
  have ht : ∀ c ∈ insert b₀ F, Walls.height (f c (Ψ.σ.ρ x)) =
      Ψ.ε (Walls.height (c x)) + if c = b₀ then Ψ.d else 0 := by
    intro c hc
    rw [val c hc]
    split_ifs
    · rw [Ψ.base_eq, height_shift (Ψ.σ.column _ (col c hc)), Ψ.height_eq _ (col c hc)]
    · rw [Ψ.height_eq _ (col c hc), add_zero]
  have total : ∀ s ⊆ insert b₀ F, ∑ c ∈ s.image f, Walls.height (c (Ψ.σ.ρ x)) =
      Ψ.ε (∑ c ∈ s, Walls.height (c x)) + if b₀ ∈ s then Ψ.d else 0 := by
    intro s hs
    rw [sum_image (inj.mono (coe_subset.2 hs)), sum_congr rfl fun c hc ↦ ht c (hs hc),
      sum_add_distrib, map_sum, sum_ite_eq']
  by_cases hirr : ∃ b ∈ insert b₀ F, ¬ Regular (b x)
  · obtain ⟨b, hb, hbx⟩ := hirr
    have others : ∀ c ∈ insert b₀ F, c ≠ b → Regular (c x) := by
      intro c hc hne
      by_contra hcx
      have mem : ∀ a : Cell k → Col, ¬ Regular (a x) → x ∈ vset (bad a) := fun a ha ↦
        ⟨Piece.cell x, ha, fun j ↦ ⟨le_rfl, by omega⟩⟩
      have dis : Disjoint (vset (bad c)) (vset (bad b)) := by
        rcases mem_insert.1 hc with rfl | hc'
        · exact h.apart_base b ((mem_insert.1 hb).resolve_left (Ne.symm hne))
        · rcases mem_insert.1 hb with rfl | hb'
          · exact (h.apart_base c hc').symm
          · exact h.apart c hc' b hb' hne
      exact Set.disjoint_left.1 dis (mem c hcx) (mem b hbx)
    have mem' : f b ∈ insert (Ψ.τ.map b₀) (F.image Ψ.σ.map) := img ▸ mem_image_of_mem _ hb
    have others' : ∀ c ∈ insert (Ψ.τ.map b₀) (F.image Ψ.σ.map), c ≠ f b →
        Regular (c (Ψ.σ.ρ x)) := by
      rw [img, forall_mem_image]
      intro c hc hne
      exact (reg c hc).2 (others c hc fun e ↦ hne (e ▸ rfl))
    have er : ((insert b₀ F).image f).erase (f b) = ((insert b₀ F).erase b).image f := by
      ext y
      rw [mem_erase, mem_image, mem_image]
      constructor
      · rintro ⟨hne, c, hc, rfl⟩
        exact ⟨c, mem_erase.2 ⟨fun e ↦ hne (e ▸ rfl), hc⟩, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        obtain ⟨hne, hc⟩ := mem_erase.1 hc
        exact ⟨fun e ↦ hne (inj hc hb e), c, hc, rfl⟩
    rw [compose_of_mem P mem' others', compose_of_mem P hb others, img, er,
      total _ (erase_subset _ _), val b hb, Ψ.base_eq (shift _ _), Ψ.shift_eq,
      shift_shift]
    by_cases e : b = b₀
    · rw [if_pos e, if_neg (by rw [e]; exact notMem_erase _ _), add_zero, Ψ.base_eq,
        shift_shift, add_comm]
    · rw [if_neg e, if_pos (mem_erase.2 ⟨Ne.symm e, mem_insert_self _ _⟩)]
  · push Not at hirr
    have hirr' : ∀ c ∈ insert (Ψ.τ.map b₀) (F.image Ψ.σ.map), Regular (c (Ψ.σ.ρ x)) := by
      rw [img, forall_mem_image]
      exact fun c hc ↦ (reg c hc).2 (hirr c hc)
    rw [compose_of_regular hirr', compose_of_regular hirr, img, total _ Subset.rfl,
      if_pos (mem_insert_self _ _), Ψ.base_flat]

end BaseSym

end ColdIsing.Stepped
