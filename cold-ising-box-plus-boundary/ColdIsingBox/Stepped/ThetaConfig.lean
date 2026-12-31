/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Slab
public import ColdIsingBox.Stepped.Law

/-!
# The clusters of a stepped interface, sorted by their feet

The *foot* of a cluster of contours is the set of the cells below its plaquettes.  The sum of the
clusters that touch an interface is the sum over the feet (`nearSum_eq_sum_foot`).  The interface is
given by its columns, a base and standard walls.  The sum for one foot does not change

* when a group of walls is removed whose cells the foot does not come near (`fval_remove`),
* when the base and the special group are removed, if the foot does not come near them
  (`fval_flat`).
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset
open Contours (Site Bond bd spins cost contours mem_contours)
open Compare (Shifted slide slideSet slideAll)
open ColdIsing.Columns (ground spinsOf)
open ColdIsing.Frame (cylinder InSlab)
open ColdIsing.InterfaceWeight (nearSum)

variable {k : ℕ}

/-- The cells below the plaquettes of a cluster. -/
def foot (K : Finset (Finset (Bond (k + 1)))) : Finset (Site k) :=
  (K.biUnion id).image fun b ↦ Fin.tail b.1

theorem over_iff_foot (Q : Set (Site k)) (K : Finset (Finset (Bond (k + 1)))) :
    GroupGas.Over Q K ↔ ∃ x ∈ foot K, x ∈ Q := by
  unfold GroupGas.Over foot
  constructor
  · rintro ⟨b, hb, hQ⟩
    exact ⟨_, mem_image_of_mem _ hb, hQ⟩
  · rintro ⟨x, hx, hQ⟩
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
    exact ⟨b, hb, hQ⟩

/-- A vertical shift keeps the foot. -/
theorem foot_slideAll (h : Site k → ℤ) (K : Finset (Finset (Bond (k + 1)))) :
    foot (slideAll h K) = foot K := by
  ext x
  unfold foot
  rw [mem_image, mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨c, hc, rfl⟩ := mem_slideAll.1 hb
    exact ⟨c, hc, (tail_slide h c).symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨slide h c, mem_slideAll.2 ⟨c, hc, rfl⟩, tail_slide h c⟩

/-- The sum of the clusters with the foot `F` that touch the spins `τ`. -/
noncomputable def fval (β : ℝ) (Λ : Finset (Site (k + 1))) (n : ℕ) (τ : Site (k + 1) → ZMod 2)
    (F : Finset (Site k)) : ℝ :=
  cutSum β (contours Λ) n τ fun K ↦ foot K = F

/-- The feet of the clusters of contours in `Λ`. -/
noncomputable def feet (Λ : Finset (Site (k + 1))) : Finset (Finset (Site k)) :=
  (contours Λ).powerset.image foot

theorem nearSum_eq_sum_foot (β : ℝ) (Λ : Finset (Site (k + 1))) (n : ℕ)
    (τ : Site (k + 1) → ZMod 2) :
    nearSum β Λ n (bd τ) = ∑ F ∈ feet Λ, fval β Λ n τ F := by
  rw [nearSum_eq_cutSum]
  unfold fval cutSum feet
  refine (sum_fiberwise_of_maps_to (g := foot) (t := (contours Λ).powerset.image foot)
    (fun K hK ↦ mem_image_of_mem _ (mem_filter.1 hK).1) _).symm.trans
    (sum_congr rfl fun F _ ↦ sum_congr (Finset.ext fun K ↦ ?_) fun _ _ ↦ rfl)
  rw [mem_filter, mem_cut, mem_cut]
  simp only [and_true, and_assoc]

/-- A foot that does not come near the changed cells does not notice the change. -/
theorem fval_shift {β : ℝ} {B : Finset (Site k)} {H n : ℕ} (hk : 1 ≤ k) {Q : Set (Site k)}
    {h : Site k → ℤ} {τ₀ τ : Site (k + 1) → ZMod 2} (hs : Shifted Q h τ₀ τ) {R : ℤ}
    (hlow₀ : ∀ b, bd τ₀ b ≠ 0 → -R ≤ b.1 0 ∧ b.1 0 + 1 ≤ R)
    (hlow : ∀ b, bd τ b ≠ 0 → -R ≤ b.1 0 ∧ b.1 0 + 1 ≤ R) (hn : R + n ≤ H)
    {F : Finset (Site k)} (hF : ∀ x ∈ F, x ∉ Q) :
    fval β (cylinder B H H) n τ₀ F = fval β (cylinder B H H) n τ F := by
  have e : ∀ σ : Site (k + 1) → ZMod 2, fval β (cylinder B H H) n σ F =
      cutSum β (contours (cylinder B H H)) n σ (fun K ↦ ¬ GroupGas.Over Q K ∧ foot K = F) := by
    intro σ
    unfold fval cutSum
    refine sum_congr (Finset.ext fun K ↦ ?_) fun _ _ ↦ rfl
    rw [mem_cut, mem_cut]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    refine ⟨fun hK ↦ ⟨fun ho ↦ ?_, hK⟩, fun h ↦ h.2⟩
    obtain ⟨x, hx, hQ⟩ := (over_iff_foot Q K).1 ho
    rw [hK] at hx
    exact hF x hx hQ
  rw [e, e]
  refine cutSum_away_eq (p := fun K ↦ foot K = F) hs linked_of_mem
    (stays_cylinder hk hs hlow hn) (stays_cylinder hk hs.symm hlow₀ hn) fun K ↦ ?_
  rw [foot_slideAll]

/-! ## Columns that are shifts of each other -/

/-- The cell `u` is at distance at most one from a cell near a wall of `X`. -/
def Near (X : Finset (Cell k → Col)) (u : Cell k) : Prop :=
  ∃ c ∈ X, ∃ w, w ∈ near (bad c) ∧ Groups.gap u w ≤ 1

theorem gap_le_of_abs {u v : Site k} (h : ∀ j, |v j - u j| ≤ 1) : Groups.gap u v ≤ 1 := by
  refine Groups.gap_le_iff.2 fun j ↦ ?_
  have h₁ := abs_le.1 (h j)
  omega

theorem notMem_near_of_far {X : Finset (Cell k → Col)} {u v : Site k} (hu : ¬ Near X u)
    (hv : ∀ j, |v j - u j| ≤ 1) {c : Cell k → Col} (hc : c ∈ X) : v ∉ near (bad c) :=
  fun h ↦ hu ⟨c, hc, v, h, gap_le_of_abs hv⟩

/-- Away from the walls the columns of neighbouring cells are equal. -/
theorem eq_of_far (P : Facts k) {X : Finset (Cell k → Col)} {u v : Site k} (hu : ¬ Near X u)
    (hv : ∀ j, |v j - u j| ≤ 1) {c : Cell k → Col} (hc : c ∈ X) : c v = c u := by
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
  have hwX : w ∉ near (bad c) := notMem_near_of_far hu (fun j ↦ by
    have h₁ := hw j
    have h₂ := abs_le.1 (hv j)
    rw [abs_le]
    omega) hc
  exact (eq_of_common_vertex (fun h ↦ hwX ⟨w, h, hww⟩) hwv hwu).2

/-- Columns that are shifts of each other away from `Q` give shifted spins. -/
theorem shifted_spinsOf {Q : Set (Site k)} {h : Site k → ℤ} {a a' : Cell k → Col}
    (hc : ∀ u ∉ Q, ∀ v : Site k, (∀ j, |v j - u j| ≤ 1) → h v = h u)
    (hs : ∀ u ∉ Q, ∀ x : Site k, (∀ j, |x j - u j| ≤ 1) → a' x = shift (h u) (a x)) :
    Shifted Q h (spinsOf a) (spinsOf a') where
  const := hc
  spin u hu y hy := by
    have h₁ := hs u hu (Fin.tail y) hy
    have h₃ : Fin.tail (y + (Pi.single 0 (h u) : Site (k + 1))) = Fin.tail y :=
      Compare.tail_vert y (h u)
    have h₄ : (y + (Pi.single 0 (h u) : Site (k + 1))) 0 = y 0 + h u := by
      rw [Pi.add_apply, Pi.single_eq_same]
    unfold spinsOf
    rw [h₃, h₄, h₁]
    change ((a (Fin.tail y) (y 0 + h u - h u) : ℤ) : ZMod 2) = _
    rw [add_sub_cancel_right]

/-! ## Removing a group, and removing the special group -/

/-- The cells near the walls of a group, thickened by one. -/
noncomputable def thick (G : Finset (Cell k → Col)) : Finset (Site k) :=
  (cells G).biUnion fun u ↦ Groups.cube u 1

theorem near_iff_mem_thick {G : Finset (Cell k → Col)} (hG : ∀ b ∈ G, IsConfig 0 b) {u : Site k} :
    Near G u ↔ u ∈ thick G := by
  unfold Near thick
  rw [mem_biUnion]
  constructor
  · rintro ⟨c, hc, w, hw, hg⟩
    refine ⟨w, mem_biUnion.2 ⟨c, hc, (Groups.mem_support (hG c hc)).2 hw⟩,
      Groups.mem_cube.2 ?_⟩
    rwa [Groups.gap_comm]
  · rintro ⟨w, hw, hg⟩
    obtain ⟨c, hc, hw⟩ := mem_biUnion.1 hw
    refine ⟨c, hc, w, (Groups.mem_support (hG c hc)).1 hw, ?_⟩
    rw [Groups.gap_comm]
    exact Groups.mem_cube.1 hg

variable {g : Cell k → ℤ} {b₀ : Cell k → Col} {W G S T : Finset (Cell k → Col)}

/-- Removing the walls of `G` shifts the spins away from them. -/
theorem shifted_group (P : Facts k) (hF : IsFamily g b₀ W) (hG : G ⊆ W) :
    Shifted (↑(thick G) : Set (Site k)) (fun v ↦ ∑ c ∈ G, height (c v))
      (spinsOf (compose b₀ (W \ G))) (spinsOf (compose b₀ W)) := by
  have hcfg : ∀ c ∈ G, IsConfig 0 c := fun c hc ↦ (hF.standard c (hG hc)).config
  have hfar : ∀ u : Site k, u ∉ (↑(thick G) : Set (Site k)) → ¬ Near G u := fun u hu h ↦
    hu (mem_coe.2 ((near_iff_mem_thick hcfg).1 h))
  have hc : ∀ u ∉ (↑(thick G) : Set (Site k)), ∀ v : Site k, (∀ j, |v j - u j| ≤ 1) →
      ∑ c ∈ G, height (c v) = ∑ c ∈ G, height (c u) := by
    intro u hu v hv
    exact sum_congr rfl fun c hc ↦ congrArg height (eq_of_far P (hfar u hu) hv hc)
  refine shifted_spinsOf hc fun u hu x hx ↦ ?_
  have hreg : ∀ c ∈ G, Regular (c x) := fun c hc ↦
    Groups.regular_of_notMem P (notMem_near_of_far (hfar u hu) hx hc)
  rw [compose_of_regular_part P hF hG hreg, hc u hu x hx]

/-- Away from the base and the special walls the columns are those of the other walls on flat
ground, shifted. -/
theorem compose_eq_shift_conf (P : Facts k) (hF : IsFamily g b₀ (S ∪ T)) (hT : Groups.Separate T)
    (hdis : Disjoint (insert b₀ S) T) {x : Cell k} (hr : ∀ c ∈ insert b₀ S, Regular (c x)) :
    compose b₀ (S ∪ T) x = shift (∑ c ∈ insert b₀ S, height (c x)) (Groups.conf T x) := by
  have h₀' : (fun _ : Cell k ↦ flat 0) ∉ T := notMem_base P hT.isFamily
  have hsplit : insert b₀ (S ∪ T) = insert b₀ S ∪ T := (insert_union _ _ _).symm
  by_cases hreg : ∀ c ∈ T, Regular (c x)
  · have hall : ∀ c ∈ insert b₀ (S ∪ T), Regular (c x) := by
      intro c hc
      rw [hsplit] at hc
      rcases mem_union.1 hc with h | h
      · exact hr c h
      · exact hreg c h
    rw [compose_of_regular hall, Groups.conf_of_regular P hT hreg, P.shift_flat, hsplit,
      sum_union hdis, add_comm]
  · obtain ⟨c, hcT, hirr⟩ : ∃ c ∈ T, ¬ Regular (c x) := by
      by_contra h
      exact hreg fun c hc ↦ by
        by_contra hc'
        exact h ⟨c, hc, hc'⟩
    have hnear := near_of_irregular P hirr
    have hcF : c ∈ insert b₀ (S ∪ T) := mem_insert_of_mem (mem_union_right _ hcT)
    have h₂ : Groups.conf T x = shift (∑ c' ∈ T.erase c, height (c' x)) (c x) := by
      change compose (fun _ ↦ flat 0) T x = _
      rw [compose_near_bad P hT.isFamily (mem_insert_of_mem hcT) hnear,
        erase_insert_of_ne (fun e ↦ h₀' (by rw [e]; exact hcT)),
        sum_insert (fun h ↦ h₀' (mem_erase.1 h).2), height_flat, zero_add]
    have hcS : c ∉ insert b₀ S := fun h ↦ disjoint_left.1 hdis h hcT
    have he : (insert b₀ (S ∪ T)).erase c = insert b₀ S ∪ T.erase c := by
      rw [hsplit, erase_union_distrib, erase_eq_of_notMem hcS]
    have hd : Disjoint (insert b₀ S) (T.erase c) := hdis.mono_right (erase_subset _ _)
    rw [compose_near_bad P hF hcF hnear, h₂, shift_shift, he, sum_union hd, add_comm]

/-- Removing the base and the special group shifts the spins away from them. -/
theorem shifted_special (P : Facts k) (hF : IsFamily g b₀ (S ∪ T)) (hT : Groups.Separate T)
    (hdis : Disjoint (insert b₀ S) T) :
    Shifted {u : Site k | Near (insert b₀ S) u} (fun v ↦ ∑ c ∈ insert b₀ S, height (c v))
      (spinsOf (Groups.conf T)) (spinsOf (compose b₀ (S ∪ T))) := by
  have hc : ∀ u ∉ {u : Site k | Near (insert b₀ S) u}, ∀ v : Site k, (∀ j, |v j - u j| ≤ 1) →
      ∑ c ∈ insert b₀ S, height (c v) = ∑ c ∈ insert b₀ S, height (c u) := by
    intro u hu v hv
    exact sum_congr rfl fun c hc ↦ congrArg height (eq_of_far P hu hv hc)
  refine shifted_spinsOf hc fun u hu x hx ↦ ?_
  have hreg : ∀ c ∈ insert b₀ S, Regular (c x) := fun c hc ↦
    Groups.regular_of_notMem P (notMem_near_of_far hu hx hc)
  rw [compose_eq_shift_conf P hF hT hdis hreg, hc u hu x hx]

end ColdIsing.Stepped
