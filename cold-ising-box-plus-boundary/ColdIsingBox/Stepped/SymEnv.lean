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

variable (Σ₀ : BaseSym k)

theorem level_zero : Σ₀.σ.κ (flat 0) = flat 0 := by
  rw [Σ₀.flat_eq, map_zero]

theorem base_flat (h : ℤ) : Σ₀.τ.κ (flat h) = flat (Σ₀.ε h + Σ₀.d) := by
  rw [Σ₀.base_eq, Σ₀.flat_eq, shift_flat]

theorem base_map_apply (a : Cell k → Col) (x : Cell k) :
    Σ₀.τ.map a (Σ₀.σ.ρ x) = Σ₀.τ.κ (a x) := by
  rw [← Σ₀.ρ_eq, Σ₀.τ.map_apply]

theorem base_bad (a : Cell k → Col) : bad (Σ₀.τ.map a) = Σ₀.σ.π '' bad a := by
  rw [Σ₀.τ.bad_map, Σ₀.π_eq]

theorem shift_shift (s t : ℤ) (a : Col) : shift s (shift t a) = shift (t + s) a := by
  funext z
  unfold Walls.shift
  congr 1
  ring

variable {g g' : Cell k → ℤ} {b₀ : Cell k → Col} {F : Finset (Cell k → Col)}

/-- The image of the base is not among the images of the walls. -/
theorem base_notMem (h : IsFamily g b₀ F) : Σ₀.τ.map b₀ ∉ F.image Σ₀.σ.map := by
  intro hm
  obtain ⟨c, hc, e⟩ := mem_image.1 hm
  obtain ⟨p, hp, hw⟩ := (h.standard c hc).wall
  have hb : bad c = bad b₀ := by
    have := congrArg bad e
    rw [Σ₀.σ.bad_map, Σ₀.base_bad] at this
    exact Σ₀.σ.π.injective.image_injective this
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

theorem isFamily_map (hg : ∀ x, Σ₀.τ.κ (flat (g x)) = flat (g' (Σ₀.σ.ρ x)))
    (h : IsFamily g b₀ F) : IsFamily g' (Σ₀.τ.map b₀) (F.image Σ₀.σ.map) where
  config := Σ₀.τ.isConfig_map (fun x ↦ by rw [Σ₀.ρ_eq]; exact hg x) h.config
  infinite w hw := by
    obtain ⟨q, hq, rfl⟩ := hw
    rw [Σ₀.base_bad] at hq ⊢
    obtain ⟨p, hp, rfl⟩ := hq
    have e : {r | Relation.ReflTransGen (Walls.Linked (Σ₀.σ.π '' bad b₀)) (Σ₀.σ.π p) r} =
        Σ₀.σ.π '' {r | Relation.ReflTransGen (Walls.Linked (bad b₀)) p r} := by
      ext y
      obtain ⟨r, rfl⟩ := Σ₀.σ.π.surjective y
      rw [Σ₀.σ.π.injective.mem_set_image]
      exact CellSym.rtg_image Σ₀.σ.π (Σ₀.σ.linked_image (bad b₀)) p r
    rw [e]
    exact (h.infinite _ ⟨p, hp, rfl⟩).image Σ₀.σ.π.injective.injOn
  standard := by
    rw [forall_mem_image]
    exact fun b hb ↦ Σ₀.σ.isStandard_map Σ₀.level_zero (h.standard b hb)
  apart_base := by
    rw [forall_mem_image]
    intro b hb
    rw [Σ₀.base_bad, Σ₀.σ.bad_map, Σ₀.σ.vset_image, Σ₀.σ.vset_image]
    exact (Set.disjoint_image_iff Σ₀.σ.ν.injective).2 (h.apart_base b hb)
  apart := by
    rw [forall_mem_image]
    intro b hb
    rw [forall_mem_image]
    intro b' hb' hne
    rw [Σ₀.σ.bad_map, Σ₀.σ.bad_map, Σ₀.σ.vset_image, Σ₀.σ.vset_image]
    exact (Set.disjoint_image_iff Σ₀.σ.ν.injective).2
      (h.apart b hb b' hb' fun e ↦ hne (e ▸ rfl))

/-- **Composing commutes with the symmetry.** -/
theorem compose_map (hk : 2 ≤ k) (h : IsFamily g b₀ F) (x : Cell k) :
    compose (Σ₀.τ.map b₀) (F.image Σ₀.σ.map) (Σ₀.σ.ρ x) = Σ₀.τ.κ (compose b₀ F x) := by
  have P := facts_of_two_le hk
  have n₀ : b₀ ∉ F := notMem_base P h
  have n₀' := Σ₀.base_notMem h
  set f : (Cell k → Col) → (Cell k → Col) := Function.update Σ₀.σ.map b₀ (Σ₀.τ.map b₀) with hf
  have f₀ : f b₀ = Σ₀.τ.map b₀ := by rw [hf, Function.update_self]
  have f₁ : ∀ c ∈ F, f c = Σ₀.σ.map c := fun c hc ↦ by
    rw [hf, Function.update_of_ne]
    exact fun e ↦ n₀ (e ▸ hc)
  have img : insert (Σ₀.τ.map b₀) (F.image Σ₀.σ.map) = (insert b₀ F).image f := by
    rw [image_insert, f₀]
    exact congrArg _ (image_congr fun c hc ↦ (f₁ c hc).symm)
  have inj : Set.InjOn f ↑(insert b₀ F) := by
    intro a ha c hc e
    rcases mem_insert.1 (mem_coe.1 ha) with ha | ha <;>
      rcases mem_insert.1 (mem_coe.1 hc) with hc | hc
    · rw [ha, hc]
    · rw [ha, f₀, f₁ c hc] at e
      exact absurd (mem_image_of_mem Σ₀.σ.map hc) (e ▸ n₀')
    · rw [hc, f₀, f₁ a ha] at e
      exact absurd (mem_image_of_mem Σ₀.σ.map ha) (e.symm ▸ n₀')
    · rw [f₁ a ha, f₁ c hc] at e
      exact Σ₀.σ.map.injective e
  have col : ∀ c ∈ insert b₀ F, IsColumn (c x) := by
    intro c hc
    rcases mem_insert.1 hc with rfl | hc
    · exact h.config.column x
    · exact (h.standard c hc).config.column x
  have val : ∀ c ∈ insert b₀ F,
      f c (Σ₀.σ.ρ x) = if c = b₀ then Σ₀.τ.κ (c x) else Σ₀.σ.κ (c x) := by
    intro c hc
    split_ifs with e
    · rw [e, f₀, Σ₀.base_map_apply]
    · rw [f₁ c ((mem_insert.1 hc).resolve_left e), Σ₀.σ.map_apply]
  have reg : ∀ c ∈ insert b₀ F, (Regular (f c (Σ₀.σ.ρ x)) ↔ Regular (c x)) := by
    intro c hc
    rw [val c hc]
    split_ifs
    · exact Σ₀.τ.regular _
    · exact Σ₀.σ.regular _
  have ht : ∀ c ∈ insert b₀ F, Walls.height (f c (Σ₀.σ.ρ x)) =
      Σ₀.ε (Walls.height (c x)) + if c = b₀ then Σ₀.d else 0 := by
    intro c hc
    rw [val c hc]
    split_ifs
    · rw [Σ₀.base_eq, height_shift (Σ₀.σ.column _ (col c hc)), Σ₀.height_eq _ (col c hc)]
    · rw [Σ₀.height_eq _ (col c hc), add_zero]
  have total : ∀ s ⊆ insert b₀ F, ∑ c ∈ s.image f, Walls.height (c (Σ₀.σ.ρ x)) =
      Σ₀.ε (∑ c ∈ s, Walls.height (c x)) + if b₀ ∈ s then Σ₀.d else 0 := by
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
    have mem' : f b ∈ insert (Σ₀.τ.map b₀) (F.image Σ₀.σ.map) := img ▸ mem_image_of_mem _ hb
    have others' : ∀ c ∈ insert (Σ₀.τ.map b₀) (F.image Σ₀.σ.map), c ≠ f b →
        Regular (c (Σ₀.σ.ρ x)) := by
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
      total _ (erase_subset _ _), val b hb, Σ₀.base_eq (shift _ _), Σ₀.shift_eq,
      shift_shift]
    by_cases e : b = b₀
    · rw [if_pos e, if_neg (by rw [e]; exact notMem_erase _ _), add_zero, Σ₀.base_eq,
        shift_shift, add_comm]
    · rw [if_neg e, if_pos (mem_erase.2 ⟨Ne.symm e, mem_insert_self _ _⟩)]
  · push Not at hirr
    have hirr' : ∀ c ∈ insert (Σ₀.τ.map b₀) (F.image Σ₀.σ.map), Regular (c (Σ₀.σ.ρ x)) := by
      rw [img, forall_mem_image]
      exact fun c hc ↦ (reg c hc).2 (hirr c hc)
    rw [compose_of_regular hirr', compose_of_regular hirr, img, total _ Subset.rfl,
      if_pos (mem_insert_self _ _), Σ₀.base_flat]

end BaseSym

end ColdIsing.Stepped
