/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Ising.Gain
public import ColdIsingBox.Ising.GroupCount
public import ColdIsingBox.Ising.GroupFamilies

/-!
# Removing a group of walls, and the influence of two groups on each other

Here the statements `SlabRemoval`, `Removal` and `Influence` of `Ising/Frame/Surface` are proved,
for a base of dimension `k ≥ 2`.

The energy of an interface is `β` times its number of additional plaquettes, plus a sum over the
clusters of contours that touch it.  The first part is a sum over the groups (`Ising/Gain`).  For
the second part one compares the interface with the one in which a group `G` is missing.

* `shifted_remove`: at the cells that are not near `G` the two interfaces differ by a vertical
  shift.
* `stays_cylinder`: both are far from the ends of the cylinder, so the shift does not move small
  clusters out of it.
* `exists_over_le`, `exists_both_le`: so only clusters over `G` make a difference, and for two
  groups only clusters over both.  Their sum is bounded with the counts in `Ising/GroupCount`.
* `Frame.slabRemoval`, `Frame.removal`, `Frame.influence`: the three statements.  The first one is
  for groups of any size; it only needs that both interfaces are in the slab of height
  `H / 2 + 1`.
* `Frame.groupsRelax_of_two_le`, `Frame.rareGroups_of_two_le`: what follows with
  `Ising/GroupFamilies` and `Ising/InterfacesRelax`.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.GroupGas

variable {k : ℕ}

/-! ## 1. Without a group, the rest is shifted -/

section Shift

open Walls Walls.Compose
open Contours (Site)

variable {F G : Finset (Cell k → Col)}

/-- The cells at distance at most one from the cells of `G`. -/
noncomputable def fat (G : Finset (Cell k → Col)) : Finset (Site k) :=
  (cells G).biUnion fun s ↦ Groups.cube s 1

theorem exists_of_fat {q : Site k} (hq : q ∈ fat G) : ∃ s ∈ cells G, dist q s ≤ 1 := by
  unfold fat at hq
  obtain ⟨s, hs, h⟩ := Finset.mem_biUnion.1 hq
  refine ⟨s, hs, ?_⟩
  have h' := Groups.mem_cube.1 h
  rw [dist_comm, Groups.dist_eq_gap]
  exact_mod_cast h'

theorem notMem_cells {u v : Site k} (hu : u ∉ fat G) (hv : ∀ j, |v j - u j| ≤ 1) :
    v ∉ cells G := by
  intro h
  refine hu ?_
  unfold fat
  refine Finset.mem_biUnion.2 ⟨v, h, Groups.mem_cube.2 (Groups.gap_le_iff.2 fun j ↦ ?_)⟩
  have h₁ := abs_le.1 (hv j)
  omega

open scoped Classical in
/-- **Removing the walls in `G` shifts the interface vertically**, at each cell that is not near
them.  The shift is the height of the walls in `G` at this cell. -/
theorem shifted_remove (hk : 2 ≤ k) (hF : Groups.Separate F) (hG : G ⊆ F) :
    Compare.Shifted (↑(fat G) : Set (Site k)) (fun v ↦ height (Groups.conf G v))
      (Columns.spinsOf (Groups.conf (F \ G))) (Columns.spinsOf (Groups.conf F)) := by
  have P : Facts k := facts_of_two_le hk
  have hnear : ∀ v, v ∉ cells G → ∀ b ∈ G, v ∉ near (bad b) := by
    intro v hv b hb h
    refine hv ?_
    unfold cells
    exact Finset.mem_biUnion.2 ⟨b, hb, (Groups.mem_support (hF.1 b (hG hb)).config).2 h⟩
  have key : ∀ u, u ∉ fat G → ∀ v : Site k, (∀ j, |v j - u j| ≤ 1) →
      Groups.conf G v = Groups.conf G u := by
    intro u hu v hv
    -- a common vertex of the two cells
    obtain ⟨w, hw⟩ : ∃ w : Site k, ∀ j, w j = max (v j) (u j) := ⟨_, fun _ ↦ rfl⟩
    have hwv : w ∈ (Piece.cell v).verts := fun j ↦ by
      have h₁ := hw j
      have h₂ := abs_le.1 (hv j)
      have h₃ : v j ≤ w j ∧ w j ≤ v j + 1 := by omega
      exact h₃
    have hwu : w ∈ (Piece.cell u).verts := fun j ↦ by
      have h₁ := hw j
      have h₂ := abs_le.1 (hv j)
      have h₃ : u j ≤ w j ∧ w j ≤ u j + 1 := by omega
      exact h₃
    have hww : w ∈ (Piece.cell w).verts := fun j ↦ ⟨le_rfl, by omega⟩
    have hwG : w ∉ cells G := notMem_cells hu fun j ↦ by
      have h₁ := hw j
      have h₂ := abs_le.1 (hv j)
      rw [abs_le]
      omega
    refine compose_congr P (hF.subset hG).isFamily fun b hb ↦ ?_
    rcases Finset.mem_insert.1 hb with e | hb
    · subst e
      rfl
    · exact (eq_of_common_vertex (fun h ↦ hnear w hwG b hb ⟨w, h, hww⟩) hwv hwu).2
  constructor
  · intro u hu v hv
    exact congrArg height (key u (fun h ↦ hu (Finset.mem_coe.2 h)) v hv)
  · intro u hu x hx
    have hu' : u ∉ fat G := fun h ↦ hu (Finset.mem_coe.2 h)
    have hx' : ∀ j, |(Fin.tail x : Site k) j - u j| ≤ 1 := hx
    have h₁ := (Groups.outside_group P hF hG
      fun b hb ↦ hnear _ (notMem_cells hu' hx') b hb).2
    rw [key u hu' _ hx'] at h₁
    obtain ⟨t, ht⟩ : ∃ t : ℤ, t = height (Groups.conf G u) := ⟨_, rfl⟩
    rw [← ht] at h₁
    have h₂ : Fin.tail (x + (Pi.single 0 t : Site (k + 1))) = Fin.tail x := Compare.tail_vert x t
    have h₃ : (x + (Pi.single 0 t : Site (k + 1))) 0 = x 0 + t := by
      rw [Pi.add_apply, Pi.single_eq_same]
    have h₄ : Groups.conf F (Fin.tail (x + (Pi.single 0 t : Site (k + 1))))
        ((x + (Pi.single 0 t : Site (k + 1))) 0) =
          Groups.conf (F \ G) (Fin.tail x) (x 0) := by
      rw [h₂, h₃, h₁]
      have h₅ : Groups.conf (F \ G) (Fin.tail x) (x 0 + t - t) =
          Groups.conf (F \ G) (Fin.tail x) (x 0) := by rw [add_sub_cancel_right]
      exact h₅
    have h₅ : Columns.spinsOf (Groups.conf F)
        (x + (Pi.single 0 (height (Groups.conf G u)) : Site (k + 1))) =
          Columns.spinsOf (Groups.conf (F \ G)) x := by
      rw [← ht]
      exact congrArg (fun z : ℤ ↦ (z : ZMod 2)) h₄
    exact h₅

end Shift

/-! ## 2. Small clusters stay in the cylinder -/

section Cylinder

open Contours LinkedSets TrueLaw Compare
open Frame (cylinder ground mem_cylinder)

/-- If the changed sites are within `R` of the level, the plaquettes are within `R + 1`. -/
theorem bd_low {U : Finset (Site (k + 1))} {R : ℤ} (hR : 0 ≤ R)
    (hU : ∀ y ∈ U, -R ≤ y 0 ∧ y 0 + 1 ≤ R) {b : Bond (k + 1)}
    (hb : bd (spins (ground k) U) b ≠ 0) : -(R + 1) ≤ b.1 0 ∧ b.1 0 + 1 ≤ R + 1 := by
  by_contra hcon
  have h₁ := single_bounds b.2 (0 : Fin (k + 1))
  have h₂ : (b.1 + (Pi.single b.2 1 : Site (k + 1))) 0 =
      b.1 0 + (Pi.single b.2 1 : Site (k + 1)) 0 := rfl
  have h₃ : b.1 ∉ U := fun h ↦ by
    have h' := hU _ h
    omega
  have h₄ : b.1 + (Pi.single b.2 1 : Site (k + 1)) ∉ U := fun h ↦ by
    have h' := hU _ h
    omega
  have hout : ∀ y : Site (k + 1), y ∉ U →
      spins (ground k) U y = if y 0 < 0 then (1 : ZMod 2) else 0 := by
    intro y hy
    unfold spins
    rw [ind_of_notMem hy, add_zero]
    rfl
  have h₅ : bd (spins (ground k) U) b = spins (ground k) U b.1 +
      spins (ground k) U (b.1 + (Pi.single b.2 1 : Site (k + 1))) := rfl
  rw [h₅, hout _ h₃, hout _ h₄] at hb
  by_cases h₀ : b.1 0 < 0
  · have h₆ : (b.1 + (Pi.single b.2 1 : Site (k + 1))) 0 < 0 := by omega
    rw [ite_eq_left h₀, ite_eq_left h₆] at hb
    exact hb (by decide)
  · have h₆ : ¬ (b.1 + (Pi.single b.2 1 : Site (k + 1))) 0 < 0 := by omega
    rw [ite_eq_right h₀, ite_eq_right h₆, add_zero] at hb
    exact hb rfl

/-- **Small clusters stay in the cylinder.**  A cluster away from `Q` that touches `τ₀` touches `τ`
after the shift.  If the plaquettes of `τ` are within `R` of the level, a cluster with at most `n`
plaquettes is within `R + n` of it. -/
theorem stays_cylinder (hk : 1 ≤ k) {B : Finset (Site k)} {H n : ℕ} {Q : Set (Site k)}
    {g : Site k → ℤ} {τ₀ τ : Site (k + 1) → ZMod 2} (h : Shifted Q g τ₀ τ) {R : ℤ}
    (hlow : ∀ b, bd τ b ≠ 0 → -R ≤ b.1 0 ∧ b.1 0 + 1 ≤ R) (hn : R + n ≤ H) :
    Stays Q g (contours (cylinder B H H)) n τ₀ := by
  intro K hKS hlink hsize hsee hover Γ' hΓ'
  have hΓ₁ : Γ' ∈ K.image (slideSet g) := hΓ'
  obtain ⟨Γ, hΓ, e⟩ := Finset.mem_image.1 hΓ₁
  rw [← e]
  obtain ⟨Γ₀, hΓ₀, a, ha, b, hb, hne⟩ := hsee
  have haK : a ∈ K.biUnion id := Finset.mem_biUnion.2 ⟨Γ₀, hΓ₀, ha⟩
  have hQ : ∀ c ∈ K.biUnion id, Fin.tail c.1 ∉ Q := fun c hc hcQ ↦ hover ⟨c, hc, hcQ⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = g (Fin.tail a.1) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Site (k + 1), w = Pi.single 0 t := ⟨_, rfl⟩
  have hw₀ : ∀ y : Site (k + 1), (y + w) 0 = y 0 + t := fun y ↦ by
    rw [hw, Pi.add_apply, Pi.single_eq_same]
  have hslide : ∀ c ∈ K.biUnion id, slide g c = Compare.translate w c := fun c hc ↦ by
    rw [hw, ht]
    exact h.slide_eq hlink hQ haK hc
  -- the shifted cluster touches `τ`
  have h₁ : -R ≤ b.1 0 + t ∧ b.1 0 + t + 1 ≤ R := by
    have h₂ := h.bd_eq (hQ a haK) hb
    rw [← ht, ← hw] at h₂
    have h₃ : -R ≤ (b.1 + w) 0 ∧ (b.1 + w) 0 + 1 ≤ R :=
      hlow (Compare.translate w b) (by rw [h₂]; exact hne)
    rwa [hw₀] at h₃
  have h₂ : ∀ c ∈ K.biUnion id, -(R + n) ≤ c.1 0 + t ∧ c.1 0 + t + 1 ≤ R + n := by
    intro c hc
    have h₃ := abs_le.1 (le_card_of_near hlink haK hc hb 0)
    have h₄ : (K.biUnion id).card ≤ size K := Finset.card_biUnion_le
    have h₅ : ((K.biUnion id).card : ℤ) ≤ n := Nat.cast_le.2 (h₄.trans hsize)
    omega
  -- one contour of the cluster
  obtain ⟨⟨V, hV, hVΓ⟩, ⟨a₁, ha₁⟩, hlinkΓ⟩ := mem_contours.1 (hKS hΓ)
  have hsub : ∀ c ∈ Γ, c ∈ K.biUnion id := fun c hc ↦ Finset.mem_biUnion.2 ⟨Γ, hΓ, hc⟩
  have hset : slideSet g Γ = Γ.image (Compare.translate w) :=
    Finset.image_congr fun c hc ↦ hslide c (hsub c (Finset.mem_coe.1 hc))
  rw [hset]
  refine mem_contours.2 ⟨⟨V.image fun x ↦ x + w, fun y hy ↦ ?_, ?_⟩,
    ⟨_, Finset.mem_image_of_mem _ ha₁⟩, linked_image (fun _ _ hab ↦ translate_near w hab) hlinkΓ⟩
  · obtain ⟨x, hx, e₀⟩ := Finset.mem_image.1 hy
    have e' : x + w = y := e₀
    obtain ⟨c, hc, hcx, _⟩ := exists_side (by omega : 2 ≤ k + 1) 0 hx
    rw [hVΓ] at hc
    have h₃ := h₂ c (hsub c hc)
    rw [hcx] at h₃
    have h₄ := (mem_cylinder.1 (hV hx)).2
    have h₅ := hw₀ x
    rw [← e']
    refine mem_cylinder.2 ⟨by omega, ?_⟩
    rw [hw, tail_vert]
    exact h₄
  · rw [bdry_translate, hVΓ]

end Cylinder

/-! ## 3. The clusters over one group and over two groups -/

section Bounds

open Walls
open Contours (Site contours)
open Compare (visible)

/-- The clusters over a group, from a bound for the pull of the group on the plaquettes of any
surface `τ`. -/
theorem over_le_of_sum (hk : 2 ≤ k) {β C X : ℝ} (hβ : 64 * ((k + 1 : ℕ) : ℝ) ≤ β)
    {G : Finset (Cell k → Col)} {Λ : Finset (Site (k + 1))} {n : ℕ} {τ : Site (k + 1) → ZMod 2}
    (h : ∀ α : ℝ, 2 ≤ α → ∑ b ∈ visible Λ τ, pull α (cells G) (Fin.tail b.1) ≤ C * X) :
    cutAbs β (contours Λ) n τ (Over (↑(fat G) : Set (Site k))) ≤
      16 * ((k + 1 : ℕ) : ℝ) * 3 ^ k * C * Real.exp (-(β / 8)) * X := by
  have hk' : (3 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    have h : 3 ≤ k + 1 := by omega
    exact_mod_cast h
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = β / 16 := ⟨_, rfl⟩
  have hα₂ : 2 ≤ α := by linarith
  have h₁ := cutAbs_over_le (Λ := Λ) (n := n) (τ := τ)
    (by omega : 1 ≤ k) hβ (α := α) (by linarith) (by linarith) (fat G)
  have h₂ : ∑ b ∈ visible Λ τ, pull α (fat G) (Fin.tail b.1) ≤
      3 ^ k * Real.exp α * (C * X) := by
    calc ∑ b ∈ visible Λ τ, pull α (fat G) (Fin.tail b.1)
        ≤ ∑ b ∈ visible Λ τ, 3 ^ k * Real.exp α * pull α (cells G) (Fin.tail b.1) :=
          Finset.sum_le_sum fun b _ ↦ pull_fat_le (by linarith) (fun q hq ↦ exists_of_fat hq) _
      _ = 3 ^ k * Real.exp α * ∑ b ∈ visible Λ τ, pull α (cells G) (Fin.tail b.1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 3 ^ k * Real.exp α * (C * X) := mul_le_mul_of_nonneg_left (h α hα₂) (by positivity)
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (le_of_eq ?_))
  have h₃ : Real.exp (-(β / 8)) = Real.exp (-(β / 4 - α)) * Real.exp α := by
    rw [← Real.exp_add, hα]
    refine congrArg Real.exp ?_
    ring
  rw [h₃]
  ring

/-- The clusters over two groups, from a bound for the pull of both on the plaquettes of any
surface `τ`. -/
theorem both_le_of_sum (hk : 2 ≤ k) {β C N : ℝ} (hβ : 64 * ((k + 1 : ℕ) : ℝ) ≤ β)
    {G G' : Finset (Cell k → Col)} {Λ : Finset (Site (k + 1))} {n : ℕ}
    {τ : Site (k + 1) → ZMod 2}
    (h : ∀ α : ℝ, 4 ≤ α → α / 2 = β / 64 → ∑ b ∈ visible Λ τ,
      pull α (cells G) (Fin.tail b.1) * pull α (cells G') (Fin.tail b.1) ≤ C * N) :
    cutAbs β (contours Λ) n τ
        (fun K ↦ Over (↑(fat G) : Set (Site k)) K ∧ Over (↑(fat G') : Set (Site k)) K) ≤
      16 * ((k + 1 : ℕ) : ℝ) * (3 ^ k * 3 ^ k) * C * Real.exp (-(β / 8)) * N := by
  have hk' : (3 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    have h : 3 ≤ k + 1 := by omega
    exact_mod_cast h
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = β / 32 := ⟨_, rfl⟩
  have hα₄ : 4 ≤ α := by linarith
  have hα₀ : 0 ≤ α := by linarith
  have hhalf : α / 2 = β / 64 := by
    rw [hα]
    ring
  have htwo' := h α hα₄ hhalf
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 3 ^ k * Real.exp α := ⟨_, rfl⟩
  have hm₀ : 0 ≤ m := by
    rw [hm]
    positivity
  have hfat : ∀ (A : Finset (Cell k → Col)) (v : Site k),
      pull α (fat A) v ≤ m * pull α (cells A) v := by
    intro A v
    rw [hm]
    exact pull_fat_le hα₀ (fun q hq ↦ exists_of_fat hq) v
  have h₁ := cutAbs_both_le (Λ := Λ) (n := n) (τ := τ)
    (by omega : 1 ≤ k) hβ (α := α) hα₀ (by linarith) (fat G) (fat G')
  have h₂ : ∑ b ∈ visible Λ τ,
      pull α (fat G) (Fin.tail b.1) * pull α (fat G') (Fin.tail b.1) ≤ m * m * (C * N) := by
    calc ∑ b ∈ visible Λ τ, pull α (fat G) (Fin.tail b.1) * pull α (fat G') (Fin.tail b.1)
        ≤ ∑ b ∈ visible Λ τ,
            m * m * (pull α (cells G) (Fin.tail b.1) * pull α (cells G') (Fin.tail b.1)) := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          have h := mul_le_mul (hfat G (Fin.tail b.1)) (hfat G' (Fin.tail b.1)) (pull_nonneg _ _ _)
            (mul_nonneg hm₀ (pull_nonneg _ _ _))
          rwa [mul_mul_mul_comm] at h
      _ = m * m * ∑ b ∈ visible Λ τ,
            pull α (cells G) (Fin.tail b.1) * pull α (cells G') (Fin.tail b.1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ m * m * (C * N) := mul_le_mul_of_nonneg_left htwo' (mul_nonneg hm₀ hm₀)
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (le_of_eq ?_))
  have h₃ : Real.exp (-(β / 8)) =
      Real.exp (-(β / 4 - 2 * α)) * (Real.exp α * Real.exp α) := by
    rw [← Real.exp_add, ← Real.exp_add, hα]
    refine congrArg Real.exp ?_
    ring
  rw [h₃, hm]
  ring

/-- **The clusters over a group** have together at most a small multiple of its excess. -/
theorem exists_over_le (hk : 2 ≤ k) : ∃ D : ℝ, 0 < D ∧ ∀ β : ℝ, 64 * ((k + 1 : ℕ) : ℝ) ≤ β →
    ∀ (F F' G : Finset (Cell k → Col)) (Λ : Finset (Site (k + 1))) (n : ℕ), Groups.Separate F →
      F' ⊆ F → Groups.IsGroup Groups.plaqs (Groups.root k) F G →
        cutAbs β (contours Λ) n (Columns.spinsOf (Groups.conf F'))
            (Over (↑(fat G) : Set (Site k))) ≤
          D * Real.exp (-(β / 8)) * ((∑ b ∈ G, excess b : ℤ) : ℝ) := by
  obtain ⟨C, hC, hone⟩ := exists_one_group hk
  refine ⟨16 * ((k + 1 : ℕ) : ℝ) * 3 ^ k * C, by positivity, fun β hβ F F' G Λ n hF hF' hG ↦ ?_⟩
  exact over_le_of_sum hk hβ fun α hα ↦ hone α hα F F' G Λ hF hF' hG

/-- **The clusters over two groups** have together at most a small multiple of the sum of
`exp (-(β / 64) * dist u u')` over the cells of the two groups. -/
theorem exists_both_le (hk : 2 ≤ k) : ∃ D : ℝ, 0 < D ∧ ∀ β : ℝ, 64 * ((k + 1 : ℕ) : ℝ) ≤ β →
    ∀ (F F' G G' : Finset (Cell k → Col)) (Λ : Finset (Site (k + 1))) (n : ℕ), Groups.Separate F →
      F' ⊆ F → Groups.IsGroup Groups.plaqs (Groups.root k) F G →
        Groups.IsGroup Groups.plaqs (Groups.root k) F G' → G ≠ G' →
          cutAbs β (contours Λ) n (Columns.spinsOf (Groups.conf F'))
              (fun K ↦ Over (↑(fat G) : Set (Site k)) K ∧ Over (↑(fat G') : Set (Site k)) K) ≤
            D * Real.exp (-(β / 8)) *
              ∑ u ∈ cells G, ∑ u' ∈ cells G', Real.exp (-(β / 64 * dist u u')) := by
  obtain ⟨C, hC, htwo⟩ := exists_two_groups hk
  refine ⟨16 * ((k + 1 : ℕ) : ℝ) * (3 ^ k * 3 ^ k) * C, by positivity,
    fun β hβ F F' G G' Λ n hF hF' hG hG' hne ↦ ?_⟩
  refine both_le_of_sum hk hβ fun α hα hhalf ↦ ?_
  have h := htwo α hα F F' G G' Λ hF hF' hG hG' hne
  rwa [hhalf] at h

theorem mul_exp_neg_le_one {D x : ℝ} (h : D ≤ x) : D * Real.exp (-x) ≤ 1 := by
  have h₁ : D ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (-x)).le
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h₂

end Bounds

end ColdIsing.GroupGas

/-! ## 4. The statements -/

namespace ColdIsing.Frame

open GroupGas
open Contours (Site bd spins contours mem_contours)

variable {k L H M : ℕ} {Q : Finset (Site k)} {U : Finset (Site (k + 1))}
  {G G' : Finset (Walls.Cell k → Walls.Col)}

open scoped Classical in
/-- The sum over the clusters in the energy is the sum in `Ising/GroupGas`. -/
theorem clusterSum_eq_cutSum (β : ℝ) (Λ : Finset (Site (k + 1))) (n : ℕ)
    (U : Finset (Site (k + 1))) :
    clusterSum β Λ n U = cutSum β (contours Λ) n (spins (ground k) U) fun _ ↦ True := by
  unfold clusterSum cutSum
  refine Finset.sum_congr (Finset.ext fun K ↦ ?_) fun _ _ ↦ rfl
  rw [Finset.mem_filter, mem_cut]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  have h := Compare.not_sees_iff (τ := spins (ground k) U) (K := K)
  constructor
  · rintro ⟨Γ, hΓ, hfar⟩
    refine ⟨?_, trivial⟩
    by_contra hcon
    exact hfar (h.1 hcon Γ hΓ)
  · rintro ⟨hs, -⟩
    by_contra hcon
    refine h.2 (fun Γ hΓ ↦ ?_) hs
    by_contra hf
    exact hcon ⟨Γ, hΓ, hf⟩

/-- The spins of an interface, from its walls. -/
theorem spins_eq (hk : 2 ≤ k) {Λ : Finset (Site (k + 1))} (hU : U ∈ flatInterfaces Λ) :
    spins (ground k) U = Columns.spinsOf (Groups.conf (wallsOf U)) := by
  rw [(walls_of_interface hk hU).2.1]
  exact (Columns.spinsOf_columns (spins (ground k) U)).symm

/-- The plaquettes of an interface in the slab. -/
theorem low_of_slab (hk : 2 ≤ k) {Λ : Finset (Site (k + 1))} (hU : U ∈ flatInterfaces Λ)
    (hs : InSlab ((H : ℝ) / 2 + 1) U) (b : Contours.Bond (k + 1))
    (hb : bd (Columns.spinsOf (Groups.conf (wallsOf U))) b ≠ 0) :
    -(((H / 2 : ℕ) : ℤ) + 1 + 1) ≤ b.1 0 ∧ b.1 0 + 1 ≤ ((H / 2 : ℕ) : ℤ) + 1 + 1 := by
  rw [← spins_eq hk hU] at hb
  refine bd_low (by omega) (fun y hy ↦ ?_) hb
  obtain ⟨h₁, h₂⟩ := hs y hy
  have h₃ : -(H : ℝ) - 2 ≤ 2 * ((y 0 : ℤ) : ℝ) := by linarith
  have h₄ : 2 * ((y 0 : ℤ) : ℝ) ≤ (H : ℝ) := by linarith
  have h₅ : -(H : ℤ) - 2 ≤ 2 * y 0 := by exact_mod_cast h₃
  have h₆ : 2 * y 0 ≤ (H : ℤ) := by exact_mod_cast h₄
  omega

theorem room_le (hQ : Sizes k L H M Q) :
    ((H / 2 : ℕ) : ℤ) + 1 + 1 + ((H / 4 : ℕ) : ℤ) ≤ (H : ℤ) := by
  have h := eight_le hQ
  omega

/-- Without a group, the interface has fewer plaquettes: the excess of the group. -/
theorem gain_remove (hk : 2 ≤ k) (hQ : Sizes k L H M Q) (hU : U ∈ flatInterfaces (cylinder Q H H))
    (hG : G ∈ groupsOf U) (hs : InSlab ((H : ℝ) / 2 + 1) (remove U G)) :
    gain (cylinder Q H H) U = gain (cylinder Q H H) (remove U G) + groupExcess G := by
  classical
  have hV := remove_mem_flatInterfaces hk hQ hU G hs
  rw [gain_eq hk ((mem_flatInterfaces hk).1 hU).1, gain_eq hk ((mem_flatInterfaces hk).1 hV).1,
    wallsOf_remove hk hU G]
  exact (Finset.sum_sdiff (mem_groupsOf.1 hG).subset).symm

/-- The two interfaces, with and without a group, as shifts of each other. -/
theorem change_of_remove (hk : 2 ≤ k) (hQ : Sizes k L H M Q)
    (hU : U ∈ flatInterfaces (cylinder Q H H)) (hG : G ∈ groupsOf U)
    (hs : InSlab ((H : ℝ) / 2 + 1) U) (hs' : InSlab ((H : ℝ) / 2 + 1) (remove U G)) :
    ∃ g : Site k → ℤ,
      Compare.Shifted (↑(fat G) : Set (Site k)) g
          (Columns.spinsOf (Groups.conf (wallsOf (remove U G))))
          (Columns.spinsOf (Groups.conf (wallsOf U))) ∧
        Stays (↑(fat G) : Set (Site k)) g (contours (cylinder Q H H)) (H / 4)
          (Columns.spinsOf (Groups.conf (wallsOf (remove U G)))) ∧
        Stays (↑(fat G) : Set (Site k)) (-g) (contours (cylinder Q H H)) (H / 4)
          (Columns.spinsOf (Groups.conf (wallsOf U))) := by
  classical
  have h := shifted_remove hk (walls_of_interface hk hU).1 (mem_groupsOf.1 hG).subset
  rw [← wallsOf_remove hk hU G] at h
  exact ⟨_, h, stays_cylinder (by omega) h (low_of_slab hk hU hs) (room_le hQ),
    stays_cylinder (by omega) h.symm
      (low_of_slab hk (remove_mem_flatInterfaces hk hQ hU G hs') hs') (room_le hQ)⟩

theorem linked_of_mem {Λ : Finset (Site (k + 1))} :
    ∀ Γ ∈ contours Λ, LinkedSets.Linked Contours.near Γ :=
  fun _ hΓ ↦ (mem_contours.1 hΓ).2.2

/-- **Removing a group of any size** multiplies the weight of an interface by nearly `exp (β * m)`,
where `m` is the excess of the group. -/
theorem slabRemoval (hk : 2 ≤ k) : SlabRemoval k := by
  classical
  obtain ⟨D, hD, hover⟩ := exists_over_le hk
  refine ⟨max (64 * ((k + 1 : ℕ) : ℝ)) (8 * (2 * D)), fun β hβ L H M Q hQ U hU G hG hs hs' ↦ ?_⟩
  have hβ₁ : 64 * ((k + 1 : ℕ) : ℝ) ≤ β := (le_max_left _ _).trans hβ
  have hβ₂ : 8 * (2 * D) ≤ β := (le_max_right _ _).trans hβ
  have hone := one_le_groupExcess hk hU hG
  have hV := remove_mem_flatInterfaces hk hQ hU G hs'
  have hsep := (walls_of_interface hk hU).1
  have hwalls := wallsOf_remove hk hU G
  obtain ⟨g, hshift, hstay, hstay'⟩ := change_of_remove hk hQ hU hG hs hs'
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (groupExcess G : ℝ) := ⟨_, rfl⟩
  have hm₀ : 0 ≤ m := by
    rw [hm]
    exact Int.cast_nonneg (zero_le_one.trans hone)
  -- the sums over the clusters
  have hcl : |clusterSum β (cylinder Q H H) (H / 4) U -
      clusterSum β (cylinder Q H H) (H / 4) (remove U G)| ≤ m := by
    rw [clusterSum_eq_cutSum, clusterSum_eq_cutSum, spins_eq hk hU, spins_eq hk hV]
    have h := abs_cutSum_sub_le (β := β) hshift linked_of_mem hstay hstay'
    have a₁ : cutAbs β (contours (cylinder Q H H)) (H / 4)
        (Columns.spinsOf (Groups.conf (wallsOf U))) (Over (↑(fat G) : Set (Site k))) ≤
          D * Real.exp (-(β / 8)) * m := by
      rw [hm]
      exact hover β hβ₁ _ _ G _ _ hsep (Finset.Subset.refl _) (mem_groupsOf.1 hG)
    have a₂ : cutAbs β (contours (cylinder Q H H)) (H / 4)
        (Columns.spinsOf (Groups.conf (wallsOf (remove U G)))) (Over (↑(fat G) : Set (Site k))) ≤
          D * Real.exp (-(β / 8)) * m := by
      rw [hm, hwalls]
      exact hover β hβ₁ _ _ G _ _ hsep Finset.sdiff_subset (mem_groupsOf.1 hG)
    have a₃ : 2 * D * Real.exp (-(β / 8)) ≤ 1 := mul_exp_neg_le_one (by linarith)
    have a₄ := mul_le_mul_of_nonneg_right a₃ hm₀
    linarith
  have hgain : (gain (cylinder Q H H) U : ℝ) =
      (gain (cylinder Q H H) (remove U G) : ℝ) + m := by
    rw [gain_remove hk hQ hU hG hs', Int.cast_add, hm]
  have hcl' := abs_le.1 hcl
  constructor
  · unfold surfaceWeight surfaceEnergy
    rw [← Real.exp_add, ← hm, hgain]
    exact Real.exp_le_exp.2 (by linarith [hcl'.2])
  · unfold surfaceWeight surfaceEnergy
    rw [← Real.exp_add, ← hm, hgain]
    exact Real.exp_le_exp.2 (by linarith [hcl'.1])

/-- **Removing a group** from an interface in `capped M`. -/
theorem removal (hk : 2 ≤ k) : Removal k := by
  classical
  obtain ⟨β₀, h⟩ := slabRemoval hk
  refine ⟨β₀, fun β hβ L H M Q hQ U hU ↦ ⟨inSlab_of_mem hk hQ hU, fun G hG ↦ ?_⟩⟩
  have hflat := flat_of_mem_capped hU
  have hV := capped_remove hk hQ hU hG
  refine ⟨one_le_groupExcess hk hflat hG, hV, fun A ↦ ?_,
    h β hβ L H M Q hQ U hflat G hG (inSlab_of_mem hk hQ hU) (inSlab_of_mem hk hQ hV)⟩
  rw [groupsOf_remove hk hflat hG, Finset.mem_erase]
  exact and_comm

/-- **Two groups hardly influence each other.** -/
theorem influence (hk : 2 ≤ k) : Influence k := by
  classical
  obtain ⟨D, hD, hboth⟩ := exists_both_le hk
  refine ⟨64, by norm_num, max (64 * ((k + 1 : ℕ) : ℝ)) (8 * (4 * D)),
    fun β hβ L H M Q hQ U hU G hG G' hG' hne ↦ ?_⟩
  have hβ₁ : 64 * ((k + 1 : ℕ) : ℝ) ≤ β := (le_max_left _ _).trans hβ
  have hβ₂ : 8 * (4 * D) ≤ β := (le_max_right _ _).trans hβ
  have hflat := flat_of_mem_capped hU
  have hsep := (walls_of_interface hk hflat).1
  have hGF := mem_groupsOf.1 hG
  have hGF' := mem_groupsOf.1 hG'
  -- the four interfaces
  have hV₁ := capped_remove hk hQ hU hG
  have hV₂ := capped_remove hk hQ hU hG'
  have hG₁ : G' ∈ groupsOf (remove U G) := by
    rw [groupsOf_remove hk hflat hG]
    exact Finset.mem_erase.2 ⟨hne.symm, hG'⟩
  have hG₂ : G ∈ groupsOf (remove U G') := by
    rw [groupsOf_remove hk hflat hG']
    exact Finset.mem_erase.2 ⟨hne, hG⟩
  have e₁ : remove (remove U G) G' = remove U (G ∪ G') := remove_remove hk hflat G G'
  have e₂ : remove (remove U G') G = remove U (G ∪ G') :=
    (remove_remove hk hflat G' G).trans (congrArg (remove U) (Finset.union_comm G' G))
  have hV₁₂ := capped_remove hk hQ hV₁ hG₁
  have hV₂₁ := capped_remove hk hQ hV₂ hG₂
  -- the four changes
  obtain ⟨g₁, s₁, t₁⟩ := change_of_remove hk hQ hflat hG (inSlab_of_mem hk hQ hU)
    (inSlab_of_mem hk hQ hV₁)
  obtain ⟨g₂, s₂, t₂⟩ := change_of_remove hk hQ hflat hG' (inSlab_of_mem hk hQ hU)
    (inSlab_of_mem hk hQ hV₂)
  obtain ⟨g₂', s₂', t₂'⟩ := change_of_remove hk hQ (flat_of_mem_capped hV₁) hG₁
    (inSlab_of_mem hk hQ hV₁) (inSlab_of_mem hk hQ hV₁₂)
  obtain ⟨g₁', s₁', t₁'⟩ := change_of_remove hk hQ (flat_of_mem_capped hV₂) hG₂
    (inSlab_of_mem hk hQ hV₂) (inSlab_of_mem hk hQ hV₂₁)
  -- the energies of the plaquettes cancel
  have n₁ := gain_remove hk hQ hflat hG (inSlab_of_mem hk hQ hV₁)
  have n₂ := gain_remove hk hQ hflat hG' (inSlab_of_mem hk hQ hV₂)
  have n₃ := gain_remove hk hQ (flat_of_mem_capped hV₁) hG₁ (inSlab_of_mem hk hQ hV₁₂)
  rw [e₁] at s₂' t₂' hV₁₂ n₃
  rw [e₂] at s₁' t₁'
  have hgain : (gain (cylinder Q H H) U : ℝ) - gain (cylinder Q H H) (remove U G) -
      gain (cylinder Q H H) (remove U G') + gain (cylinder Q H H) (remove U (G ∪ G')) = 0 := by
    have h : gain (cylinder Q H H) U - gain (cylinder Q H H) (remove U G) -
        gain (cylinder Q H H) (remove U G') + gain (cylinder Q H H) (remove U (G ∪ G')) = 0 := by
      omega
    exact_mod_cast h
  -- the clusters over both groups
  have hnear : nearness (β / 64) G G' =
      ∑ u ∈ cells G, ∑ u' ∈ cells G', Real.exp (-(β / 64 * dist u u')) :=
    nearness_eq (fun b hb ↦ hsep.1 b (hGF.subset hb)) (fun b hb ↦ hsep.1 b (hGF'.subset hb)) _
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = nearness (β / 64) G G' := ⟨_, rfl⟩
  have hN₀ : 0 ≤ N := by
    rw [hN, hnear]
    exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun u' _ ↦ (Real.exp_pos _).le
  have hbound : ∀ A : Finset (Walls.Cell k → Walls.Col),
      cutAbs β (contours (cylinder Q H H)) (H / 4)
        (Columns.spinsOf (Groups.conf (wallsOf (remove U A))))
        (fun K ↦ Over (↑(fat G) : Set (Site k)) K ∧ Over (↑(fat G') : Set (Site k)) K) ≤
          D * Real.exp (-(β / 8)) * N := by
    intro A
    rw [hN, hnear, wallsOf_remove hk hflat A]
    exact hboth β hβ₁ _ _ G G' _ _ hsep Finset.sdiff_subset hGF hGF' hne
  have b₀ : cutAbs β (contours (cylinder Q H H)) (H / 4)
      (Columns.spinsOf (Groups.conf (wallsOf U)))
        (fun K ↦ Over (↑(fat G) : Set (Site k)) K ∧ Over (↑(fat G') : Set (Site k)) K) ≤
          D * Real.exp (-(β / 8)) * N := by
    rw [hN, hnear]
    exact hboth β hβ₁ _ _ G G' _ _ hsep (Finset.Subset.refl _) hGF hGF' hne
  have b₁ := hbound G
  have b₂ := hbound G'
  have b₁₂ := hbound (G ∪ G')
  have h := abs_cutSum_double_le (β := β) linked_of_mem s₁ s₁' s₂ s₂' t₁ t₁' t₂ t₂'
  have a₃ : 4 * D * Real.exp (-(β / 8)) ≤ 1 := mul_exp_neg_le_one (by linarith)
  have a₄ := mul_le_mul_of_nonneg_right a₃ hN₀
  have hcl : |clusterSum β (cylinder Q H H) (H / 4) U -
      clusterSum β (cylinder Q H H) (H / 4) (remove U G) -
      clusterSum β (cylinder Q H H) (H / 4) (remove U G') +
      clusterSum β (cylinder Q H H) (H / 4) (remove U (G ∪ G'))| ≤ N := by
    rw [clusterSum_eq_cutSum, clusterSum_eq_cutSum, clusterSum_eq_cutSum, clusterSum_eq_cutSum,
      spins_eq hk hflat, spins_eq hk (flat_of_mem_capped hV₁), spins_eq hk (flat_of_mem_capped hV₂),
      spins_eq hk (flat_of_mem_capped hV₁₂)]
    linarith
  rw [← hN]
  unfold surfaceEnergy
  refine le_trans (le_of_eq (congrArg (fun r : ℝ ↦ |r|) ?_)) hcl
  linear_combination β * hgain

/-- The groups relax, over every base of dimension at least two. -/
theorem groupsRelax_of_two_le (hk : 2 ≤ k) : GroupsRelax k :=
  groupsRelax_of_removal hk (removal hk) (influence hk)

/-- Given groups are rare, over every base of dimension at least two. -/
theorem rareGroups_of_two_le (hk : 2 ≤ k) : RareGroups k :=
  rareGroups hk (removal hk)

end ColdIsing.Frame
