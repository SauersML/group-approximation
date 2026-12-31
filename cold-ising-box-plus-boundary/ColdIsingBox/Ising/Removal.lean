/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Ising.Frame.Paths
public import ColdIsingBox.Ising.GroupLoad
public import ColdIsingBox.Ising.GroupRemoval
public import ColdIsingBox.Ising.PathLoss
public import ColdIsingBox.Ising.RearrangePaths
public import ColdIsingBox.Ising.SweepMass
public import ColdIsingBox.Ising.Trace

/-!
# Typical interfaces over the plane, and the paths that remove a group of walls

Here `Frame.TypicalPaths 2` is proved.  Let `U` be a typical interface over a base in the box of
side `L`, and `G` one of its groups of walls.  The path from `U` to `remove U G` has two parts.
First the columns over the group are made regular (`Ising/RearrangePaths`).  Then the group is
lowered to the height zero (`Ising/SweepPaths`), one slice of the base after the other.

* `abs_rise_le`, `card_nearCells_le`, `card_le_of_diam`: the height of a group and the numbers of
  its cells, in terms of its excess.
* `exists_card_keys_le`: how many groups, standing on how many floors, change a given cell.
* `spins_rearranged`: the second part of the path begins where the first one ends.
* `shifted_path`, `loss_le`: what is needed for the loss of probability in the first part.
* `Small`: what the paths need to know of the interfaces; `small_typical`: typical ones have it.
* `exists_first`, `exists_second`, `labelledPaths_of_parts`: the two parts of the path, and both
  together.
* `exists_paths`: **the paths, with a number `K` that is a power of `L`**, over a base of any
  dimension.  A hypothesis says that each slice of a group lies in one of the sets for which the
  interfaces are typical.
* `typicalPaths`: over the plane the parts of rows are such sets, and there are few of them.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Removal

open Walls (Cell Col Piece IsColumn IsConfig IsInterface IsStandard Regular bad near shift height
  facts_of_two_le)
open Walls.Compose (platesOver height_flat isColumn_flat compose_eq_ground isConfig_compose
  near_of_irregular exists_near)
open Groups (Separate GroupAround IsStd plaqs root)
open Contours (Site spins bd ind cost)
open Frame (ground columns wallsOf groupsOf groupExcess remove flatInterfaces capped cylinder InSlab
  Sizes IsRegion IsAllowed Pairs LabelledPaths TypicalPaths AtScales RareGroups columns_remove
  mem_groupsOf walls_of_interface flat_of_mem_capped isAllowed_of_mem)
open GroupSetting (signs rise nearCells covered irregular key)
open Stack (stack)
open Slide (raised)
open TypicalInterfaces (IsTypical typicalInterfaces seenBound mem_typicalInterfaces)
open Compare (Shifted loss visible)
open Bubbles (Labelled massOf joined)

/-! ## 1. The size of a group -/

section Size

variable {k M : ℕ} {G : Finset (Cell k → Col)} {Q : Finset (Site k)}

/-- A group differs from the ground state only at heights that are at most its excess. -/
theorem bounds_of_ne (hk : 2 ≤ k) (hG : Separate G) (hi : ∀ b ∈ G, IsInterface b) {u : Cell k}
    {z : ℤ} (hz : Groups.conf G u z ≠ Walls.flat 0 z) :
    -groupExcess G ≤ z ∧ z + 1 ≤ groupExcess G := by
  have P : Walls.Facts k := facts_of_two_le hk
  have hc : IsColumn (Groups.conf G u) := (isConfig_compose P hG.isFamily).column u
  obtain ⟨e, he⟩ : ∃ e, e = groupExcess G := ⟨_, rfl⟩
  have h₁ : ∀ w : ℤ, Groups.conf G u (w - 1) ≠ Groups.conf G u w → |w| ≤ e := by
    intro w hw
    rw [he]
    exact (Heights.abs_jump_compose_le P (one_le_two.trans hk) hG.isFamily hi hw).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (@Finset.filter_subset _ _ (_) _) fun b hb _ ↦
        Heights.excess_nonneg (hG.1 b hb).config)
  rw [← he]
  rcases lt_or_ge z 0 with h₀ | h₀
  · have h₂ : Groups.conf G u z = 0 := (hc.zero_or_one z).resolve_right fun h ↦
      hz (by rw [h, Walls.Compose.flat_of_lt h₀])
    obtain ⟨w, hw, hj⟩ := Heights.exists_jump_below hc h₂
    have h₃ := abs_le.1 (h₁ w hj)
    constructor <;> omega
  · have h₂ : Groups.conf G u z = 1 := (hc.zero_or_one z).resolve_left fun h ↦
      hz (by rw [h, Walls.Compose.flat_of_le h₀])
    obtain ⟨w, hw, hj⟩ := Heights.exists_jump_above hc h₂
    have h₃ := abs_le.1 (h₁ w hj)
    constructor <;> omega

/-- **The height of a group is at most its excess.** -/
theorem abs_rise_le (hk : 2 ≤ k) (hG : Separate G) (hi : ∀ b ∈ G, IsInterface b) (u : Cell k) :
    |rise G u| ≤ groupExcess G := by
  have P : Walls.Facts k := facts_of_two_le hk
  have hc : IsColumn (Groups.conf G u) := (isConfig_compose P hG.isFamily).column u
  have h : ∀ z, Groups.conf G u z ≠ Walls.flat 0 z →
      -groupExcess G ≤ z ∧ z + 1 ≤ groupExcess G := fun z hz ↦ bounds_of_ne hk hG hi hz
  have h₀ : 0 ≤ groupExcess G :=
    Finset.sum_nonneg fun b hb ↦ Heights.excess_nonneg (hG.1 b hb).config
  obtain ⟨e, he⟩ : ∃ e, e = groupExcess G := ⟨_, rfl⟩
  rw [← he] at h h₀ ⊢
  have h₁ : height (Groups.conf G u) ≤ height (Walls.flat e) := by
    refine RearrangePaths.height_mono hc (isColumn_flat e) fun z ↦ ?_
    rcases lt_or_ge z e with hz | hz
    · rw [Walls.Compose.flat_of_lt hz]
      rcases hc.zero_or_one z with h' | h' <;> omega
    · have h' : Groups.conf G u z = Walls.flat 0 z := by
        by_contra hne
        have h₂ := (h z hne).2
        omega
      exact le_of_eq (by
        rw [h', Walls.Compose.flat_of_le hz, Walls.Compose.flat_of_le (h₀.trans hz)])
  have h₂ : height (Walls.flat (-e)) ≤ height (Groups.conf G u) := by
    refine RearrangePaths.height_mono (isColumn_flat (-e)) hc fun z ↦ ?_
    rcases lt_or_ge z (-e) with hz | hz
    · have h' : Groups.conf G u z = Walls.flat 0 z := by
        by_contra hne
        have h₃ := (h z hne).1
        omega
      have hz' : z < 0 := by omega
      exact le_of_eq (by rw [h', Walls.Compose.flat_of_lt hz, Walls.Compose.flat_of_lt hz'])
    · rw [Walls.Compose.flat_of_le hz]
      rcases hc.zero_or_one z with h' | h' <;> omega
  rw [height_flat] at h₁ h₂
  exact abs_le.2 ⟨h₂, h₁⟩

/-- The number of the cells near a group. -/
theorem card_nearCells_le (hG : ∀ b ∈ G, IsConfig 0 b) :
    ((nearCells G).card : ℝ) ≤ 3 / 2 * 3 ^ k * (groupExcess G : ℝ) := by
  have h : ∀ v ∈ nearCells G, (1 : ℝ) ≤ (Groups.load plaqs G v : ℝ) := by
    intro v hv
    obtain ⟨b, hb, hv'⟩ := Finset.mem_biUnion.1 hv
    have h₁ : Groups.load plaqs G v ≠ 0 :=
      (GroupGas.mem_cells hG).1 (Finset.mem_biUnion.2 ⟨b, hb, hv'⟩)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 h₁
  calc ((nearCells G).card : ℝ) = ∑ v ∈ nearCells G, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ v ∈ nearCells G, (Groups.load plaqs G v : ℝ) := Finset.sum_le_sum h
    _ ≤ 3 / 2 * 3 ^ k * (groupExcess G : ℝ) := GroupGas.sum_load_le hG (nearCells G)

theorem covered_subset (hk : 2 ≤ k) (hG : IsAllowed Q M G) : covered G ⊆ Q := by
  intro x hx
  by_contra h
  exact (GroupSetting.mem_covered hk hG.separate).1 hx
    (compose_eq_ground (facts_of_two_le hk) hG.separate.isFamily rfl fun b hb ↦
      hG.outside b hb x h)

theorem card_le_of_diam {J : Finset (Site k)} {r : ℕ}
    (h : ∀ v ∈ J, ∀ w ∈ J, ∀ i, v i - w i ≤ (r : ℤ)) : J.card ≤ (2 * r + 1) ^ k := by
  rcases J.eq_empty_or_nonempty with e | ⟨w, hw⟩
  · rw [e, Finset.card_empty]
    exact Nat.zero_le _
  · have h₁ : J ⊆ Fintype.piFinset fun i ↦ Finset.Icc (w i - (r : ℤ)) (w i + r) := by
      intro v hv
      refine Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 ?_
      have h₂ := h v hv w hw i
      have h₃ := h w hw v hv i
      constructor <;> omega
    have h₂ : ∀ i, (Finset.Icc (w i - (r : ℤ)) (w i + r)).card = 2 * r + 1 := by
      intro i
      rw [Int.card_Icc]
      omega
    refine (Finset.card_le_card h₁).trans (le_of_eq ?_)
    rw [Fintype.card_piFinset, Finset.prod_congr rfl fun i _ ↦ h₂ i, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]

/-- **The number of the groups, with their floors, that change a given cell.** -/
theorem exists_card_keys_le (hk : 2 ≤ k) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : ℝ) (B : ℕ) (u : Cell k)
    (A : Finset (Finset (Cell k → Col) × ℤ)), (∀ q ∈ A, IsStd plaqs (root k) q.1 ∧
      (∀ b ∈ q.1, IsStandard b ∧ IsInterface b) ∧ GroupAround q.1 u ∧
        (groupExcess q.1 : ℝ) ≤ x ∧ -(B : ℤ) ≤ q.2 ∧ q.2 ≤ B) →
      (A.card : ℝ) ≤ Real.exp (c * x) * (2 * B + 1) := by
  classical
  obtain ⟨c₀, h₀⟩ := Groups.exists_sum_around_le hk
  refine ⟨max c₀ 0, le_max_right _ _, fun x B u A hA ↦ ?_⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = max c₀ 0 := ⟨_, rfl⟩
  have hμ₀ : 0 ≤ μ := by
    rw [hμ]
    exact le_max_right _ _
  have hμc : c₀ ≤ μ := by
    rw [hμ]
    exact le_max_left _ _
  rw [← hμ]
  obtain ⟨𝒢, h𝒢⟩ : ∃ 𝒢, 𝒢 = A.image Prod.fst := ⟨_, rfl⟩
  have h₁ : ∀ G ∈ 𝒢, IsStd plaqs (root k) G ∧ (∀ b ∈ G, IsStandard b ∧ IsInterface b) ∧
      GroupAround G u ∧ (groupExcess G : ℝ) ≤ x := by
    intro G hG
    rw [h𝒢] at hG
    obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hG
    have h := hA q hq
    rw [← e]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have h₂ := h₀ μ hμc u 𝒢 fun G hG ↦ ⟨(h₁ G hG).1, (h₁ G hG).2.1, (h₁ G hG).2.2.1⟩
  have h₃ : (𝒢.card : ℝ) * Real.exp (-(μ * x)) ≤ 1 := by
    have h := Finset.card_nsmul_le_sum 𝒢
      (fun G ↦ Real.exp (-(μ * ((∑ b ∈ G, Walls.excess b : ℤ) : ℝ)))) (Real.exp (-(μ * x)))
      fun G hG ↦ Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (h₁ G hG).2.2.2 hμ₀))
    rw [nsmul_eq_mul] at h
    exact h.trans (h₂.trans (Real.exp_le_one_iff.2 (by linarith)))
  have h₄ : (𝒢.card : ℝ) ≤ Real.exp (μ * x) := by
    have h := mul_le_mul_of_nonneg_right h₃ (Real.exp_pos (μ * x)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at h
  have h₅ : A ⊆ 𝒢 ×ˢ Finset.Icc (-(B : ℤ)) B := by
    intro q hq
    have h := (hA q hq).2.2.2.2
    rw [h𝒢]
    exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem Prod.fst hq, Finset.mem_Icc.2 h⟩
  have h₆ : (Finset.Icc (-(B : ℤ)) B).card = 2 * B + 1 := by
    rw [Int.card_Icc]
    omega
  have h₇ : (A.card : ℝ) ≤ 𝒢.card * (2 * B + 1) := by
    have h := Finset.card_le_card h₅
    rw [Finset.card_product, h₆] at h
    exact_mod_cast h
  exact h₇.trans (mul_le_mul_of_nonneg_right h₄ (by positivity))

end Size

/-! ## 2. The end of the first part of the path -/

section Middle

variable {k : ℕ} {Λ U : Finset (Site (k + 1))} {G : Finset (Cell k → Col)}

open scoped Classical in
/-- Making the columns over the group regular gives the columns of `remove U G`, shifted by the
height of the group. -/
theorem straighten_eq (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U) :
    Rearrange.straighten (Groups.conf G) (columns U) =
      fun x ↦ shift (rise G x) (Groups.conf (wallsOf U \ G) x) := by
  have P : Walls.Facts k := facts_of_two_le hk
  obtain ⟨hF, hconf, -⟩ := walls_of_interface hk hU
  have hg := mem_groupsOf.1 hG
  have hs := hF.subset hg.subset
  have hfl := (RearrangePaths.floorOf_spec hk hU hG).1
  refine Rearrange.straighten_eq_shift P (RearrangePaths.isConfig_conf P hs)
    (T := RearrangePaths.floorOf U G) (fun x hx ↦ RearrangePaths.columns_near hk hU hG hx)
    (fun x hx ↦ ?_) fun x hx ↦ hfl x (near_of_irregular P (b := Groups.conf G) (x := x) hx)
  have h₁ : x ∉ irregular G := by
    rintro ⟨b, hb, hr⟩
    exact (RearrangePaths.mem_bad_conf P hs (p := Piece.cell x)).2 ⟨b, hb, hr⟩ hx
  have h₂ := GroupSetting.conf_eq_shift hk hF hg.subset h₁
  rw [hconf] at h₂
  exact h₂

open scoped Classical in
/-- Making the columns over the group regular adds no plaquette over any piece of the base. -/
theorem over_le (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U) (p : Piece k) :
    platesOver (fun x ↦ shift (rise G x) (Groups.conf (wallsOf U \ G) x)) p ≤
      platesOver (Groups.conf (wallsOf U)) p := by
  have P : Walls.Facts k := facts_of_two_le hk
  rw [← straighten_eq hk hU hG, (walls_of_interface hk hU).2.1]
  exact Rearrange.over_straighten_le P (Frame.isConfig_columns U).column
    (fun x hx ↦ RearrangePaths.columns_near hk hU hG hx) p

/-- **The second part of the path begins where the first one ends.** -/
theorem spins_rearranged (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U) :
    spins (ground k) (RearrangePaths.path ⟨U, G⟩ (RearrangePaths.steps ⟨U, G⟩)) =
      stack (raised (signs (columns (remove U G))) (rise G)) := by
  have P : Walls.Facts k := facts_of_two_le hk
  have hs := RearrangePaths.separate_of_mem hk hU hG
  have e₁ : RearrangePaths.path ⟨U, G⟩ (RearrangePaths.steps ⟨U, G⟩) =
      symmDiff U (Rearrange.changed (RearrangePaths.floorOf U G) (Groups.conf G)) :=
    congrArg (symmDiff U) (Rearrange.beginning_card _)
  rw [e₁, ← Contours.spins_spins, RearrangePaths.spins_ground,
    Rearrange.spins_changed P (RearrangePaths.isConfig_conf P hs)
      (Frame.isConfig_columns U).column fun x hx ↦ RearrangePaths.columns_near hk hU hG hx,
    straighten_eq hk hU hG, ← columns_remove hk hU G]
  rfl

/-- On the first part of the path the surface stays in the slab. -/
theorem inSlab_path (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U) {r : ℝ}
    (hr : InSlab r U) {j : ℕ} (hj : j ≤ RearrangePaths.steps ⟨U, G⟩) :
    InSlab r (RearrangePaths.path ⟨U, G⟩ j) := by
  intro x hx
  rcases Finset.mem_symmDiff.1 hx with h | h
  · exact hr x h.1
  · have h₁ := Rearrange.beginning_subset hj h.1
    obtain ⟨u, z, e⟩ := Columns.exists_site x
    rw [e] at h₁ ⊢
    exact RearrangePaths.slab_of_mem_flips hk hU hG hr h₁

/-- **The loss for a typical interface**, seen from the cells near a group and near a set `J`. -/
theorem loss_le (hk : 2 ≤ k) {β : ℝ} (hβ : 4 ≤ β) (hU : U ∈ flatInterfaces Λ)
    (hG : G ∈ groupsOf U) {m r s : ℝ} {𝒥 : Finset (Finset (Cell k))} (hT : IsTypical m r s 𝒥 U)
    {J I : Finset (Cell k)} (hI : I ∈ 𝒥) (hJI : J ⊆ I) (D : Finset (Site (k + 1))) (n : ℕ) :
    loss β (SweepPaths.nearby (nearCells G ∪ J) 1) n (visible D (spins (ground k) U)) ≤
      3 ^ k * Real.exp 1 *
          (seenBound k * ((nearCells G).card + s) + seenBound k * (I.card + s)) +
        (visible D (spins (ground k) U)).card * Real.exp (-β / 4 * n) := by
  obtain ⟨W, hW⟩ :=
    PathLoss.loss_le_seen hk hβ hU D (SweepPaths.nearby (nearCells G ∪ J) 1) n
  have h₁ := GroupLoad.seen_nearby_le (U := U) (nearCells G ∪ J) W
  have h₂ := GroupLoad.seen_near_le hG hT hI hJI W
  have h₃ : (0 : ℝ) ≤ 3 ^ k * Real.exp 1 := by positivity
  linarith [mul_le_mul_of_nonneg_left h₂ h₃]

end Middle

/-! ## 3. The slab and the region -/

section Slab

variable {m H₀ : ℕ} {Q : Finset (Site (m + 1))} {D U V Λ : Finset (Site (m + 1 + 1))}
  {G : Finset (Cell (m + 1) → Col)} {ρ R : ℝ} {B : ℕ}

theorem abs_le_of_inSlab (h : InSlab ρ V) (hB : ρ ≤ B) : ∀ x ∈ V, |x 0| ≤ (B : ℤ) := by
  intro x hx
  obtain ⟨h₁, h₂⟩ := h x hx
  have h₃ : -(B : ℝ) ≤ ((x 0 : ℤ) : ℝ) := by linarith
  have h₄ : ((x 0 : ℤ) : ℝ) ≤ (B : ℝ) := by linarith
  exact abs_le.2 ⟨by exact_mod_cast h₃, by exact_mod_cast h₄⟩

theorem window_of_inSlab (h : InSlab ρ V) (hB : ρ ≤ B) : Slide.Window B (signs (columns V)) := by
  intro v y
  have h₁ : (Fin.cons y v : Site (m + 1 + 1)) ∉ V →
      signs (columns V) v y = ((Walls.flat 0 y : ℤ) : ZMod 2) := fun hy ↦
    congrArg (fun z : ℤ ↦ (z : ZMod 2)) (Frame.columns_iff.2 hy)
  constructor
  · intro hy
    have h₂ : (Fin.cons y v : Site (m + 1 + 1)) ∉ V := by
      intro h'
      have h₃ : -ρ ≤ ((y : ℤ) : ℝ) := (h _ h').1
      have h₄ : ((y : ℤ) : ℝ) < -(B : ℝ) := by exact_mod_cast hy
      linarith
    have h₅ : y < 0 := by omega
    rw [h₁ h₂, Walls.Compose.flat_of_lt h₅, Int.cast_one]
  · intro hy
    have h₂ : (Fin.cons y v : Site (m + 1 + 1)) ∉ V := by
      intro h'
      have h₃ : ((y : ℤ) : ℝ) + 1 ≤ ρ := (h _ h').2
      have h₄ : (B : ℝ) ≤ ((y : ℤ) : ℝ) := by exact_mod_cast hy
      linarith
    have h₅ : 0 ≤ y := by omega
    rw [h₁ h₂, Walls.Compose.flat_of_le h₅, Int.cast_zero]

/-- The floor of a group lies in the slab. -/
theorem floorOf_bounds (hk : 2 ≤ m + 1) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U)
    (hB : Slide.Window B (signs (columns (remove U G)))) :
    -(B : ℤ) ≤ GroupSetting.floorOf (wallsOf U) G ∧ GroupSetting.floorOf (wallsOf U) G ≤ B := by
  have P : Walls.Facts (m + 1) := facts_of_two_le hk
  have hF := (walls_of_interface hk hU).1
  have hg := mem_groupsOf.1 hG
  obtain ⟨b, hb⟩ := hg.nonempty
  obtain ⟨p, hp⟩ := P.nonempty ((hF.subset hg.subset).1 b hb).wall
  obtain ⟨x, hx⟩ := exists_near P hp
  have h := GroupSetting.floorOf_spec hk hF hg b hb x hx
  rw [← columns_remove hk hU G] at h
  obtain ⟨T, hT⟩ : ∃ T, T = GroupSetting.floorOf (wallsOf U) G := ⟨_, rfl⟩
  rw [← hT] at h ⊢
  have h' := GroupSetting.signs_of_flat h
  have h₁ : (if -(B : ℤ) - 1 < T then (1 : ZMod 2) else 0) = 1 :=
    (congrFun h' (-(B : ℤ) - 1)).symm.trans ((hB x (-(B : ℤ) - 1)).1 (by omega))
  have h₂ : (if (B : ℤ) < T then (1 : ZMod 2) else 0) = 0 :=
    (congrFun h' (B : ℤ)).symm.trans ((hB x (B : ℤ)).2 le_rfl)
  constructor
  · by_contra hcon
    rw [ite_eq_right (by omega)] at h₁
    exact absurd h₁ (by decide)
  · by_contra hcon
    rw [ite_eq_left (by omega)] at h₂
    exact absurd h₂ (by decide)

theorem mem_region (hD : IsRegion Q H₀ R D) (hR : R ≤ H₀) {x : Site (m + 1 + 1)}
    (hx : (Fin.tail x : Site (m + 1)) ∈ Q) {N : ℤ} (h : |x 0| ≤ N) (hN : (N : ℝ) + 1 ≤ R) :
    x ∈ D := by
  have h₁ := abs_le.1 h
  have h₂ : -(N : ℝ) ≤ ((x 0 : ℤ) : ℝ) := by exact_mod_cast h₁.1
  have h₃ : ((x 0 : ℤ) : ℝ) ≤ N := by exact_mod_cast h₁.2
  refine hD.free x (Frame.mem_cylinder.2 ⟨⟨?_, ?_⟩, hx⟩) (by linarith) (by linarith)
  · have h₄ : -(H₀ : ℝ) ≤ ((x 0 : ℤ) : ℝ) := by linarith
    exact_mod_cast h₄
  · have h₄ : ((x 0 : ℤ) : ℝ) < H₀ := by linarith
    exact_mod_cast h₄

end Slab

/-! ## 4. The numbers -/

section Numbers

/-- The clusters that a shift may lead out of the region contribute nearly nothing. -/
theorem far_term_le {k d n v : ℕ} {β l : ℝ} (hl : 1 ≤ l) (hn : l ≤ n)
    (hd : (d : ℝ) ≤ Real.exp (((k : ℝ) + 2) * l)) (hv : v ≤ 2 * (k + 1) * d * (8 * (k + 1)))
    (hβ : 4 * (16 * ((k : ℝ) + 1) ^ 2 + k + 2) ≤ β) : (v : ℝ) * Real.exp (-β / 4 * n) ≤ 1 := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 16 * ((k : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := by
    rw [hq]
    positivity
  have hl₀ : 0 ≤ l := by linarith
  have h₁ : (v : ℝ) ≤ q * d := by
    have h : (v : ℝ) ≤ 2 * ((k : ℝ) + 1) * d * (8 * ((k : ℝ) + 1)) := by exact_mod_cast hv
    rw [hq]
    exact h.trans (le_of_eq (by ring))
  rw [← hq] at hβ
  have h₂ : q ≤ Real.exp (q * l) := by
    have h := le_mul_of_one_le_right hq₀ hl
    linarith [Real.add_one_le_exp (q * l)]
  have h₃ : Real.exp (-β / 4 * n) ≤ Real.exp (-((q + k + 2) * l)) := by
    refine Real.exp_le_exp.2 ?_
    have h₄ : (q + k + 2) * l ≤ β / 4 * n :=
      mul_le_mul (by linarith) hn hl₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  calc (v : ℝ) * Real.exp (-β / 4 * n)
      ≤ Real.exp (q * l) * Real.exp (((k : ℝ) + 2) * l) * Real.exp (-((q + k + 2) * l)) :=
        mul_le_mul (h₁.trans (mul_le_mul h₂ hd (Nat.cast_nonneg d) (Real.exp_pos _).le)) h₃
          (Real.exp_pos _).le (by positivity)
    _ = 1 := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
        exact congrArg Real.exp (by ring)

theorem ceil_exp_le {t : ℝ} (ht : 0 ≤ t) : (⌈Real.exp t⌉₊ : ℝ) + 1 ≤ Real.exp (t + 2) := by
  have h₁ := Nat.ceil_lt_add_one (Real.exp_pos t).le
  have h₂ : 1 ≤ Real.exp t := Real.one_le_exp ht
  have h₃ : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (Real.exp_pos t).le
  rw [Real.exp_add]
  linarith

theorem le_ceil_exp {x : ℕ} {t t' : ℝ} (h : (x : ℝ) ≤ Real.exp t) (ht : t ≤ t') :
    x ≤ ⌈Real.exp t'⌉₊ :=
  (Nat.cast_le (α := ℝ)).1 ((h.trans (Real.exp_le_exp.2 ht)).trans (Nat.le_ceil _))

/-- The numbers of steps, labels and states. -/
theorem numbers_le {k H r B N M p q : ℕ} {y c a e : ℝ} (hy : 1 ≤ y) (hB : (B : ℝ) + H + 1 ≤ y)
    (hr : (r : ℝ) ≤ c * y) (hN : (N : ℝ) ≤ a * y)
    (hM : (M : ℝ) ≤ Real.exp (e * y) * (2 * B + 1)) :
    ((2 * H * ((2 * r + 1) ^ k * (2 * (B + H + 1))) : ℕ) : ℝ) ≤
        Real.exp ((4 + k * (2 * c + 1)) * y) ∧
      ((M * (2 * H) : ℕ) : ℝ) ≤ Real.exp ((e + 4) * y) ∧
      (((2 ^ p) ^ (q * N) : ℕ) : ℝ) ≤ Real.exp (p * q * a * y) := by
  have hB₀ : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hH₀ : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have h₂ : 2 * y ≤ Real.exp (2 * y) := by linarith [Real.add_one_le_exp (2 * y)]
  have hH' : 2 * (H : ℝ) ≤ Real.exp (2 * y) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h₁ : 2 * (r : ℝ) + 1 ≤ Real.exp ((2 * c + 1) * y) := by
      have h := Real.add_one_le_exp ((2 * c + 1) * y)
      have h' : (2 * c + 1) * y = 2 * (c * y) + y := by ring
      rw [h'] at h ⊢
      linarith
    have h₃ : (2 * (r : ℝ) + 1) ^ k ≤ Real.exp (k * ((2 * c + 1) * y)) := by
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by positivity) h₁ k
    have h₄ : 2 * ((B : ℝ) + H + 1) ≤ Real.exp (2 * y) := by linarith
    push_cast
    calc 2 * (H : ℝ) * ((2 * (r : ℝ) + 1) ^ k * (2 * ((B : ℝ) + H + 1)))
        ≤ Real.exp (2 * y) * (Real.exp (k * ((2 * c + 1) * y)) * Real.exp (2 * y)) :=
          mul_le_mul hH' (mul_le_mul h₃ h₄ (by positivity) (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
      _ = Real.exp ((4 + k * (2 * c + 1)) * y) := by
          rw [← Real.exp_add, ← Real.exp_add]
          exact congrArg Real.exp (by ring)
  · have h₅ : (M : ℝ) ≤ Real.exp (e * y) * Real.exp (2 * y) :=
      hM.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
    push_cast
    calc (M : ℝ) * (2 * (H : ℝ)) ≤ Real.exp (e * y) * Real.exp (2 * y) * Real.exp (2 * y) :=
          mul_le_mul h₅ hH' (by positivity) (by positivity)
      _ = Real.exp ((e + 4) * y) := by
          rw [← Real.exp_add, ← Real.exp_add]
          exact congrArg Real.exp (by ring)
  · have h₆ : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h₇ : (((2 ^ p) ^ (q * N) : ℕ) : ℝ) = 2 ^ (p * (q * N)) := by
      push_cast
      rw [← pow_mul]
    have h₈ : ((p * (q * N) : ℕ) : ℝ) * 1 ≤ p * q * a * y := by
      push_cast
      calc (p : ℝ) * ((q : ℝ) * N) * 1 = (p : ℝ) * q * N := by ring
        _ ≤ (p : ℝ) * q * (a * y) := mul_le_mul_of_nonneg_left hN (by positivity)
        _ = p * q * a * y := by ring
    rw [h₇]
    calc (2 : ℝ) ^ (p * (q * N)) ≤ Real.exp 1 ^ (p * (q * N)) :=
          pow_le_pow_left₀ zero_le_two h₆ _
      _ = Real.exp (((p * (q * N) : ℕ) : ℝ) * 1) := (Real.exp_natCast_mul (p * (q * N)) 1).symm
      _ ≤ Real.exp (p * q * a * y) := Real.exp_le_exp.2 h₈

end Numbers

/-! ## 5. The paths -/

section Main

variable {m : ℕ}

/-- At most `N` pairs of a group and a floor change a given cell, if the group has excess at most
`x` and the height of the floor is at most `B`. -/
def FewKeys (k : ℕ) (x : ℝ) (B N : ℕ) : Prop :=
  ∀ (u : Cell k) (A : Finset (Finset (Cell k → Col) × ℤ)), (∀ q ∈ A, IsStd plaqs (root k) q.1 ∧
    (∀ b ∈ q.1, IsStandard b ∧ IsInterface b) ∧ GroupAround q.1 u ∧
      (groupExcess q.1 : ℝ) ≤ x ∧ -(B : ℤ) ≤ q.2 ∧ q.2 ≤ B) → A.card ≤ N

/-- **What the paths need to know of the interfaces in `T`.**  They are typical, and their groups
are small: `l` is the scale, `M` bounds the excess of a group and `r` its diameter, and `a * l`
bounds what is seen from it.  The numbers `B` and `n` leave room in the region `D` of height `R`. -/
structure Small (a ρ R l : ℝ) (L H₀ r M B n : ℕ) (Q : Finset (Site (m + 1)))
    (D : Finset (Site (m + 1 + 1))) (𝒥 : Finset (Finset (Cell (m + 1))))
    (T : Finset (Finset (Site (m + 1 + 1)))) : Prop where
  region : IsRegion Q H₀ R D
  high : R ≤ H₀
  low : ρ ≤ B
  room : (B : ℝ) + 3 * M + n + 6 ≤ R
  flat : ∀ U ∈ T, U ∈ flatInterfaces (cylinder Q H₀ H₀)
  typical : ∀ U ∈ T, IsTypical l ρ l 𝒥 U
  remove_mem : ∀ U ∈ T, ∀ G ∈ groupsOf U, remove U G ∈ T
  allowed : ∀ U ∈ T, ∀ G ∈ groupsOf U, IsAllowed Q L G
  excess_le : ∀ U ∈ T, ∀ G ∈ groupsOf U, groupExcess G ≤ (M : ℤ)
  diam : ∀ U ∈ T, ∀ G ∈ groupsOf U, ∀ v ∈ covered G, ∀ w ∈ covered G, ∀ i,
    v i - w i ≤ (r : ℤ)
  seen_le : ∀ U ∈ T, ∀ G ∈ groupsOf U, ∀ I : Finset (Cell (m + 1)), I.card ≤ r + 1 →
    seenBound (m + 1) * ((nearCells G).card + l) + seenBound (m + 1) * (I.card + l) ≤ a * l
  /-- Each slice of a group lies in one of the sets in `𝒥`. -/
  rows : ∀ J ⊆ Q, (∀ v ∈ J, ∀ w ∈ J, v 0 = w 0) →
    (∀ v ∈ J, ∀ w ∈ J, ∀ i, v i - w i ≤ (r : ℤ)) → ∃ I ∈ 𝒥, J ⊆ I ∧ I.card ≤ r + 1

section Small

variable {a ρ R l β : ℝ} {L H₀ r M B n : ℕ} {Q : Finset (Site (m + 1))}
  {D : Finset (Site (m + 1 + 1))} {𝒥 : Finset (Finset (Cell (m + 1)))}
  {T : Finset (Finset (Site (m + 1 + 1)))} {U : Finset (Site (m + 1 + 1))}
  {G : Finset (Cell (m + 1) → Col)}

theorem Small.slab_le (h : Small a ρ R l L H₀ r M B n Q D 𝒥 T) : ρ ≤ R := by
  linarith [h.low, h.room, Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) n]

theorem Small.inSlab (hk : 2 ≤ m + 1) (h : Small a ρ R l L H₀ r M B n Q D 𝒥 T) (hU : U ∈ T) :
    InSlab ρ U :=
  TypicalInterfaces.IsTypical.inSlab hk (h.flat U hU) (h.typical U hU)

theorem Small.inside (hk : 2 ≤ m + 1) (h : Small a ρ R l L H₀ r M B n Q D 𝒥 T) (hU : U ∈ T) :
    U ⊆ D :=
  RearrangePaths.subset_region ((Frame.mem_flatInterfaces hk).1 (h.flat U hU)).1 (h.inSlab hk hU)
    h.region h.slab_le

theorem Small.subset_capped (h : Small a ρ R l L H₀ r M B n Q D 𝒥 T) :
    T ⊆ capped M (cylinder Q H₀ H₀) := fun U hU ↦
  RearrangePaths.mem_capped.2 ⟨h.flat U hU, h.excess_le U hU⟩

theorem Small.standard (h : Small a ρ R l L H₀ r M B n Q D 𝒥 T) (hU : U ∈ T)
    (hG : G ∈ groupsOf U) : ∀ b ∈ G, IsStandard b ∧ IsInterface b := fun b hb ↦
  ⟨(h.allowed U hU G hG).separate.1 b hb, (h.allowed U hU G hG).connected b hb⟩

/-- Each slice of a group lies in one of the sets in `𝒥`. -/
theorem Small.exists_slice (hk : 2 ≤ m + 1) (h : Small a ρ R l L H₀ r M B n Q D 𝒥 T) (hU : U ∈ T)
    (hG : G ∈ groupsOf U) (l' : Slide.Label m) :
    ∃ I ∈ 𝒥, Slide.slice (rise G) (covered G) l' ⊆ I ∧ I.card ≤ r + 1 := by
  have hsub : Slide.slice (rise G) (covered G) l' ⊆ covered G :=
    (Finset.filter_subset _ _).trans (Slide.swept_subset l'.back l'.level)
  exact h.rows _ (hsub.trans (covered_subset hk (h.allowed U hU G hG)))
    (fun v hv w hw ↦ (Finset.mem_filter.1 hv).2.trans (Finset.mem_filter.1 hw).2.symm)
    fun v hv w hw ↦ h.diam U hU G hG v (hsub hv) w (hsub hw)

/-- The loss of an interface near a group and near a set `J`. -/
theorem Small.loss_bound (hk : 2 ≤ m + 1) (h : Small a ρ R l L H₀ r M B n Q D 𝒥 T) (hl : 1 ≤ l)
    (hn : l ≤ n) (hβ₄ : 4 ≤ β)
    (hβ : 4 * (16 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 + ((m + 1 : ℕ) : ℝ) + 2) ≤ β)
    (hD : (D.card : ℝ) ≤ Real.exp ((((m + 1 : ℕ) : ℝ) + 2) * l)) (hU : U ∈ T)
    (hG : G ∈ groupsOf U) {J I : Finset (Cell (m + 1))} (hI : I ∈ 𝒥) (hJI : J ⊆ I)
    (hIc : I.card ≤ r + 1) :
    loss β (SweepPaths.nearby (nearCells G ∪ J) 1) n (visible D (spins (ground (m + 1)) U)) ≤
      (3 ^ (m + 1) * Real.exp 1 * a + 1) * l := by
  have h₁ := loss_le hk hβ₄ (h.flat U hU) hG (h.typical U hU) hI hJI D n
  have h₂ := far_term_le (k := m + 1) (β := β) hl hn hD
    (PathLoss.card_visible_le_card D (spins (ground (m + 1)) U)) hβ
  have h₃ : (0 : ℝ) ≤ 3 ^ (m + 1) * Real.exp 1 := by positivity
  have h₄ := mul_le_mul_of_nonneg_left (h.seen_le U hU G hG I hIc) h₃
  have h₅ : (3 ^ (m + 1) * Real.exp 1 * a + 1) * l =
      3 ^ (m + 1) * Real.exp 1 * (a * l) + l := by ring
  rw [h₅]
  linarith

/-- The groups of the interfaces in `T` satisfy what is needed to lower them. -/
theorem Small.setting (hk : 2 ≤ m + 1) (h : Small a ρ R l L H₀ r M B n Q D 𝒥 T) {M' N : ℕ}
    (hM' : FewKeys (m + 1) l B M') (hN : Real.exp 3 * (a * l) ≤ N) :
    SweepPaths.Setting (ground (m + 1)) D (T.sigma groupsOf) key (fun q ↦ rise q.1)
      (fun q ↦ covered q.1) (fun q ↦ nearCells q.1) (fun q ↦ irregular q.1) (fun q ↦ q.2)
      (fun i ↦ signs (columns (remove i.1 i.2))) (fun i ↦ signs (columns i.1)) M B
      ((2 * r + 1) ^ (m + 1)) M' N := by
  refine GroupSetting.setting hk (Λ₀ := cylinder Q H₀ H₀) (D := D) (𝒯 := T)
    (fun U hU ↦ h.flat U hU) (H := M) (B := B) (R := (2 * r + 1) ^ (m + 1)) (M := M') (N := N)
    (fun i hi ↦ ?_) (fun i hi v ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hi x hx hxG ↦ ?_)
    (fun u A hA ↦ ?_) (fun i hi l' _ Q' hQ' ↦ ?_)
  · obtain ⟨hU, hG⟩ := Finset.mem_sigma.1 hi
    exact h.inside hk (h.remove_mem i.1 hU i.2 hG)
  · obtain ⟨hU, hG⟩ := Finset.mem_sigma.1 hi
    have ha := h.allowed i.1 hU i.2 hG
    exact (abs_rise_le hk ha.separate ha.connected v).trans (h.excess_le i.1 hU i.2 hG)
  · obtain ⟨hU, hG⟩ := Finset.mem_sigma.1 hi
    exact card_le_of_diam (h.diam i.1 hU i.2 hG)
  · obtain ⟨hU, hG⟩ := Finset.mem_sigma.1 hi
    exact window_of_inSlab (h.inSlab hk (h.remove_mem i.1 hU i.2 hG)) h.low
  · obtain ⟨hU, hG⟩ := Finset.mem_sigma.1 hi
    by_contra hcon
    refine hx (mem_region h.region h.high (covered_subset hk (h.allowed i.1 hU i.2 hG) hxG)
      (N := (B : ℤ) + M + 1) (abs_le.2 (by constructor <;> omega)) ?_)
    push_cast
    linarith [h.room, Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) n]
  · refine hM' u A fun q hq ↦ ?_
    obtain ⟨i, hi, e, hu⟩ := hA q hq
    obtain ⟨hU, hG⟩ := Finset.mem_sigma.1 hi
    have ha := h.allowed i.1 hU i.2 hG
    rw [← e] at hu ⊢
    exact ⟨ha.std, h.standard hU hG, Groups.groupAround_of_ne hk ha.separate
      ((GroupSetting.mem_covered hk ha.separate).1 hu), (h.typical i.1 hU).excess_le i.2 hG,
      floorOf_bounds hk (h.flat i.1 hU) hG
        (window_of_inSlab (h.inSlab hk (h.remove_mem i.1 hU i.2 hG)) h.low)⟩
  · obtain ⟨hU, hG⟩ := Finset.mem_sigma.1 hi
    obtain ⟨I, hI, hJI, hIc⟩ := h.exists_slice hk hU hG l'
    rw [columns_remove hk (h.flat i.1 hU) i.2]
    refine GroupLoad.area_near_le hk (walls_of_interface hk (h.flat i.1 hU)).1 hG
      (over_le hk (h.flat i.1 hU) hG) (h.typical i.1 hU) hI hJI ?_ hQ'
    exact (mul_le_mul_of_nonneg_left (h.seen_le i.1 hU i.2 hG I hIc) (Real.exp_pos 3).le).trans hN

end Small

/-- **The first part of the paths: probability and loss.** -/
theorem exists_first (hk : 2 ≤ m + 1) : ∃ c : ℝ, 0 < c ∧
    ∀ {a ρ R l β : ℝ} {L H₀ r M B n : ℕ} {Q : Finset (Site (m + 1))}
      {D : Finset (Site (m + 1 + 1))} {𝒥 : Finset (Finset (Cell (m + 1)))}
      {T : Finset (Finset (Site (m + 1 + 1)))}, Small a ρ R l L H₀ r M B n Q D 𝒥 T →
      (M : ℝ) ≤ l → 1 ≤ l → l ≤ n → 4 ≤ β → 64 * ((m + 1 + 1 : ℕ) : ℝ) ≤ β →
      4 * (16 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 + ((m + 1 : ℕ) : ℝ) + 2) ≤ β →
      (D.card : ℝ) ≤ Real.exp ((((m + 1 : ℕ) : ℝ) + 2) * l) →
      ∀ U ∈ T, ∀ G ∈ groupsOf U, ∀ J I : Finset (Cell (m + 1)), I ∈ 𝒥 → J ⊆ I → I.card ≤ r + 1 →
        ∀ j ≤ RearrangePaths.steps ⟨U, G⟩,
          massOf β (ground (m + 1)) D U ≤
              Real.exp (c * β * ((6 + (3 ^ (m + 1) * Real.exp 1 * a + 1)) * l)) *
                massOf β (ground (m + 1)) D (RearrangePaths.path ⟨U, G⟩ j) ∧
            loss β (SweepPaths.nearby (nearCells G ∪ J) 1) n
                (visible D (spins (ground (m + 1)) (RearrangePaths.path ⟨U, G⟩ j))) ≤
              c * ((6 + (3 ^ (m + 1) * Real.exp 1 * a + 1)) * l) := by
  obtain ⟨c, hc, hmass⟩ := PathMass.exists_massOf_and_loss_le (k := m + 1) (by omega)
  refine ⟨c, hc, ?_⟩
  intro a ρ R l β L H₀ r M B n Q D 𝒥 T h hMl hl hn hβ₄ hβ₁ hβ₂ hD U hU G hG J I hI hJI hIc j hj
  have h₀ := h.loss_bound hk hl hn hβ₄ hβ₂ hD hU hG hI hJI hIc
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 3 ^ (m + 1) * Real.exp 1 * a + 1 := ⟨_, rfl⟩
  rw [← hA] at h₀ ⊢
  have hflat := h.flat U hU
  have hslab := h.inSlab hk hU
  have hWD : RearrangePaths.path ⟨U, G⟩ j ⊆ D :=
    Bubbles.symmDiff_subset (h.inside hk hU) ((Rearrange.beginning_subset hj).trans
      (RearrangePaths.flips_subset hk hflat hG hslab h.region h.slab_le))
  have hcost : cost (ground (m + 1)) D (RearrangePaths.path ⟨U, G⟩ j) ≤
      cost (ground (m + 1)) D U + 6 * M := by
    have h₁ := RearrangePaths.cost_path_le hk hflat hG D hj
    have h₂ := h.excess_le U hU G hG
    omega
  have hroom : (B : ℝ) + ((0 : ℕ) : ℝ) + n + 5 ≤ R := by
    rw [Nat.cast_zero]
    linarith [h.room, Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨h₁, h₂⟩ := hmass (B := Q) (Q := SweepPaths.nearby (nearCells G ∪ J) 1) (s := B)
    (T := 0) (n := n) (m := 6 * M) (g := 0) hβ₁ h.region h.high (h.inside hk hU) hWD
    (shifted_path hk hflat hG hj J)
    (fun v ↦ le_of_eq (by rw [Pi.zero_apply, abs_zero, Nat.cast_zero]))
    (abs_le_of_inSlab hslab h.low) (abs_le_of_inSlab (inSlab_path hk hflat hG hslab hj) h.low)
    hroom hcost
  have h₃ : ((6 * M : ℕ) : ℝ) + loss β (SweepPaths.nearby (nearCells G ∪ J) 1) n
      (visible D (spins (ground (m + 1)) U)) ≤ (6 + A) * l := by
    push_cast
    linarith
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left h₃ (mul_nonneg hc.le (by linarith)))) (Bubbles.massOf_pos _).le),
    h₂.trans (mul_le_mul_of_nonneg_left h₃ hc.le)⟩

/-- **The second part of the paths: the groups are lowered.** -/
theorem exists_second (hk : 2 ≤ m + 1) : ∃ c : ℝ, 0 < c ∧
    ∀ {a ρ R l β E : ℝ} {L H₀ r M B n M' N K : ℕ} {Q : Finset (Site (m + 1))}
      {D : Finset (Site (m + 1 + 1))} {𝒥 : Finset (Finset (Cell (m + 1)))}
      {T : Finset (Finset (Site (m + 1 + 1)))}, Small a ρ R l L H₀ r M B n Q D 𝒥 T →
      FewKeys (m + 1) l B M' → Real.exp 3 * (a * l) ≤ N → 64 * ((m + 1 + 1 : ℕ) : ℝ) ≤ β →
      (∀ U ∈ T, ∀ G ∈ groupsOf U, ∀ J I : Finset (Cell (m + 1)), I ∈ 𝒥 → J ⊆ I →
        I.card ≤ r + 1 → loss β (SweepPaths.nearby (nearCells G ∪ J) 1) n
          (visible D (spins (ground (m + 1))
            (RearrangePaths.path ⟨U, G⟩ (RearrangePaths.steps ⟨U, G⟩)))) ≤ E) →
      Real.exp (c * β * (2 * ((m : ℝ) + 1) * N + E)) ≤ K →
      2 * M * ((2 * r + 1) ^ (m + 1) * (2 * (B + M + 1))) ≤ K → M' * (2 * M) ≤ K →
      (2 ^ (Pieces.degree (m + 1) + 1)) ^ ((2 * (m + 1) + 1) * N) ≤ K →
      ∃ (len : Pairs (m + 1) → ℕ) (V : Pairs (m + 1) → ℕ → Finset (Site (m + 1 + 1)))
        (x : Pairs (m + 1) → ℕ → Site (m + 1 + 1))
        (label : Pairs (m + 1) → ℕ → (Finset (Cell (m + 1) → Col) × ℤ) × Slide.Label m),
        Labelled β (ground (m + 1)) D (T.sigma groupsOf) K len V x label ∧
          (∀ i ∈ T.sigma groupsOf, spins (ground (m + 1)) (V i 0) =
              stack (raised (signs (columns (remove i.1 i.2))) (rise i.2)) ∧
            spins (ground (m + 1)) (V i (len i)) = stack (signs (columns (remove i.1 i.2))) ∧
            ∀ j ≤ len i, ∀ y : Site (m + 1 + 1), Fin.tail y ∉ covered i.2 → spins (ground (m + 1)) (V i j) y =
              stack (signs (columns (remove i.1 i.2))) y) ∧
          (∀ i ∈ T.sigma groupsOf, ∀ j ≤ len i, Trace r M N 𝒥 D i.1 i.2 (V i j)) ∧
          ∀ i ∈ T.sigma groupsOf, ∀ j < len i, ∃ l : Slide.Label m,
            label i j = (GroupSetting.key i, l) ∧ ∀ b : Bool,
              Known (secC (GroupSetting.key i)) (secK (GroupSetting.key i) l)
                (secτ (GroupSetting.key i) l b) ((2 * (m + 1) + 1) * N) i.1 i.2
                (V i (j + b.toNat)) := by
  obtain ⟨c, hc, hmass⟩ := SweepMass.exists_mass_le.{0, 0} m
  refine ⟨c, hc, ?_⟩
  intro a ρ R l β E L H₀ r M B n M' N K Q D 𝒥 T h hM' hN hβ hE hK₀ hK₁ hK₂ hK₃
  have hset := h.setting hk hM' hN
  have hmB := hmass hset (E := E) (P := (↑Q : Set (Site (m + 1)))) (n := n) (K := K) hβ
    h.region.escapes
    (fun x hx ↦ Finset.mem_coe.2 (Frame.mem_cylinder.1 (h.region.inside hx)).2)
    (fun x hx hxN ↦ mem_region h.region h.high (Finset.mem_coe.1 hx) hxN (by
      push_cast
      linarith [h.room]))
    (fun i hi l' _ W₀ _ h₀ ↦ by
      obtain ⟨hU, hG⟩ := Finset.mem_sigma.1 hi
      obtain ⟨I, hI, hJI, hIc⟩ := h.exists_slice hk hU hG l'
      have e : W₀ = RearrangePaths.path ⟨i.1, i.2⟩ (RearrangePaths.steps ⟨i.1, i.2⟩) :=
        GroupSetting.spins_injective (h₀.trans (spins_rearranged hk (h.flat i.1 hU) hG).symm)
      rw [e]
      exact hE i.1 hU i.2 hG _ I hI hJI hIc)
    hK₀
  obtain ⟨len, V, x, label, hlab, hends, hstates⟩ := hset.exists_labelled hmB hK₁ hK₂ hK₃
  refine ⟨len, V, x, label, hlab, hends, fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_⟩
  · obtain ⟨hU, hG⟩ := Finset.mem_sigma.1 hi
    have hflat := h.flat i.1 hU
    have h₀ := spins_rearranged hk hflat hG
    have e₀ : V i 0 = RearrangePaths.path i (RearrangePaths.steps i) :=
      GroupSetting.spins_injective ((hends i hi).1.trans h₀.symm)
    have hW₀ : RearrangePaths.path i (RearrangePaths.steps i) ⊆ D :=
      e₀ ▸ hlab.inside i hi 0 (Nat.zero_le _)
    have key : ∀ l : Slide.Label m, Slide.Good (rise i.2) (covered i.2) M B l → ∀ b : Bool,
        ∀ W ⊆ D, spins (ground (m + 1)) W = stack (Slide.conf (rise i.2) (covered i.2)
          (signs (columns (remove i.1 i.2))) l b) → Trace r M N 𝒥 D i.1 i.2 W := by
      intro l hl b W hW h₁
      obtain ⟨I, hI, hJI, hIc⟩ := h.exists_slice hk hU hG l
      exact trace_of_sweep hk hset hi hflat (h.excess_le i.1 hU i.2 hG) hl b rfl hW₀ hW h₀ h₁
        hI hJI hIc
    rcases Nat.lt_or_ge j (len i) with h' | h'
    · obtain ⟨l, -, hl, h₁, -⟩ := hstates i hi j h'
      exact key l hl false _ (hlab.inside i hi j hj) h₁
    · rcases Nat.eq_zero_or_pos j with h'' | h''
      · rw [h'', e₀]
        obtain ⟨I, hI, -, hIc⟩ := h.rows ∅ (Finset.empty_subset Q)
          (fun v hv ↦ absurd hv (Finset.notMem_empty v))
          (fun v hv ↦ absurd hv (Finset.notMem_empty v))
        exact trace_of_path hk hflat hG le_rfl hW₀ (h.excess_le i.1 hU i.2 hG) hI hIc
      · obtain ⟨j', e⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        obtain ⟨l, -, hl, -, h₁⟩ := hstates i hi j' (by omega)
        rw [← e] at h₁
        exact key l hl true _ (hlab.inside i hi j hj) h₁
  · obtain ⟨l, e, hl, h₀, h₁⟩ := hstates i hi j hj
    refine ⟨l, e, fun b ↦ ?_⟩
    cases b
    · exact known_of_sweep hk hset hi hl false h₀
    · exact known_of_sweep hk hset hi hl true h₁

/-- **Both parts together.** -/
theorem labelledPaths_of_parts (hk : 2 ≤ m + 1) {β : ℝ} {Λ D : Finset (Site (m + 1 + 1))}
    {T : Finset (Finset (Site (m + 1 + 1)))} {K₁ K₂ : ℕ} {Lab : Type} {len : Pairs (m + 1) → ℕ}
    {V : Pairs (m + 1) → ℕ → Finset (Site (m + 1 + 1))}
    {x : Pairs (m + 1) → ℕ → Site (m + 1 + 1)} {label : Pairs (m + 1) → ℕ → Lab}
    (hflat : ∀ U ∈ T, U ∈ flatInterfaces Λ)
    (hA : Labelled β (ground (m + 1)) D (T.sigma groupsOf) K₁ RearrangePaths.steps
      RearrangePaths.path RearrangePaths.flipped RearrangePaths.label)
    (hB : Labelled β (ground (m + 1)) D (T.sigma groupsOf) K₂ len V x label)
    (hends : ∀ i ∈ T.sigma groupsOf, spins (ground (m + 1)) (V i 0) =
        stack (raised (signs (columns (remove i.1 i.2))) (rise i.2)) ∧
      spins (ground (m + 1)) (V i (len i)) = stack (signs (columns (remove i.1 i.2)))) :
    LabelledPaths β D T ((K₁ + 1) * (K₂ + 1)) (fun i ↦ RearrangePaths.steps i + len i)
      (joined RearrangePaths.steps RearrangePaths.path V)
      (joined RearrangePaths.steps RearrangePaths.flipped x)
      (joined RearrangePaths.steps (fun i j ↦
        (Sum.inl (RearrangePaths.label i j) : (Finset (Cell (m + 1) → Col) × ℤ × ℕ) ⊕ Lab))
        fun i j ↦ Sum.inr (label i j)) := by
  have hjoin : ∀ i ∈ T.sigma groupsOf,
      RearrangePaths.path i (RearrangePaths.steps i) = V i 0 := by
    intro i hi
    obtain ⟨hU, hG⟩ := Finset.mem_sigma.1 hi
    exact GroupSetting.spins_injective
      ((spins_rearranged hk (hflat i.1 hU) hG).trans (hends i hi).1.symm)
  have hglue := hA.glue hB hjoin
  exact
    { first := fun i hi ↦ (Bubbles.joined_first (hjoin i hi)).trans (RearrangePaths.path_zero i)
      last := fun i hi ↦ (Bubbles.joined_last (m := RearrangePaths.steps)
        (x := RearrangePaths.path) (y := V) (i := i) len).trans
          (GroupSetting.eq_remove (hends i hi).2)
      short := hglue.short
      inside := hglue.inside
      step := hglue.step
      mass := hglue.mass
      starts := hglue.starts
      labels := hglue.labels
      sets := hglue.sets }

/-- **Typical interfaces have small groups.** -/
theorem small_typical (hk : 2 ≤ m + 1) {c C l R : ℝ} {L H₀ r M B n : ℕ}
    {Q : Finset (Site (m + 1))} {D : Finset (Site (m + 1 + 1))}
    {𝒥 : Finset (Finset (Cell (m + 1)))} (hc : 0 ≤ c)
    (hbox : ∀ G : Finset (Cell (m + 1) → Col), IsStd plaqs (root (m + 1)) G →
      (∀ b ∈ G, IsStandard b ∧ IsInterface b) → ∀ x y, GroupAround G x → GroupAround G y →
        dist x y ≤ c * ((∑ b ∈ G, Walls.excess b : ℤ) : ℝ))
    (hl : l = Real.log L) (hl₁ : 1 ≤ l) (hM : M = ⌊l⌋₊) (hS : Sizes (m + 1) L H₀ L Q)
    (hD : IsRegion Q H₀ R D) (hR : R ≤ H₀) (hB : C * l / 8 - 1 ≤ B)
    (hroom : (B : ℝ) + 3 * M + n + 6 ≤ R) (hr₁ : c * l ≤ r) (hr₂ : (r : ℝ) ≤ (c + 1) * l)
    (hrows : ∀ J ⊆ Q, (∀ v ∈ J, ∀ w ∈ J, v 0 = w 0) →
      (∀ v ∈ J, ∀ w ∈ J, ∀ i, v i - w i ≤ (r : ℤ)) → ∃ I ∈ 𝒥, J ⊆ I ∧ I.card ≤ r + 1) :
    Small (seenBound (m + 1) * (3 / 2 * 3 ^ (m + 1) + 1) + seenBound (m + 1) * (c + 3))
      (C * l / 8 - 1) R l L H₀ r M B n Q D 𝒥 (typicalInterfaces C L 𝒥 (cylinder Q H₀ H₀)) := by
  have hl₀ : 0 ≤ l := by linarith
  obtain ⟨T, hT⟩ : ∃ T, T = typicalInterfaces C L 𝒥 (cylinder Q H₀ H₀) := ⟨_, rfl⟩
  rw [← hT]
  have htyp : ∀ U ∈ T, U ∈ capped L (cylinder Q H₀ H₀) ∧ IsTypical l (C * l / 8 - 1) l 𝒥 U := by
    intro U hU
    rw [hT] at hU
    rw [hl]
    exact mem_typicalInterfaces.1 hU
  have hallow : ∀ U ∈ T, ∀ G ∈ groupsOf U, IsAllowed Q L G := fun U hU G hG ↦
    isAllowed_of_mem hk hS (htyp U hU).1 hG
  have hexc : ∀ U ∈ T, ∀ G ∈ groupsOf U, (groupExcess G : ℝ) ≤ l := fun U hU G hG ↦
    (htyp U hU).2.excess_le G hG
  have hstd : ∀ U ∈ T, ∀ G ∈ groupsOf U, ∀ b ∈ G, IsStandard b ∧ IsInterface b :=
    fun U hU G hG b hb ↦ ⟨(hallow U hU G hG).separate.1 b hb, (hallow U hU G hG).connected b hb⟩
  refine
    { region := hD
      high := hR
      low := hB
      room := hroom
      flat := fun U hU ↦ flat_of_mem_capped (htyp U hU).1
      typical := fun U hU ↦ (htyp U hU).2
      remove_mem := fun U hU G hG ↦ ?_
      allowed := hallow
      excess_le := fun U hU G hG ↦ ?_
      diam := fun U hU G hG v hv w hw i ↦ ?_
      seen_le := fun U hU G hG I hI ↦ ?_
      rows := hrows }
  · rw [hT] at hU ⊢
    exact TypicalInterfaces.remove_mem hk hS hU hG
  · have h : groupExcess G ≤ ⌊l⌋ := Int.le_floor.2 (hexc U hU G hG)
    rwa [← Int.natCast_floor_eq_floor hl₀, ← hM] at h
  · have ha := hallow U hU G hG
    have h₁ := Groups.groupAround_of_ne hk ha.separate
      ((GroupSetting.mem_covered hk ha.separate).1 hv)
    have h₂ := Groups.groupAround_of_ne hk ha.separate
      ((GroupSetting.mem_covered hk ha.separate).1 hw)
    have h₃ : dist v w ≤ c * (groupExcess G : ℝ) := hbox G ha.std (hstd U hU G hG) v w h₁ h₂
    have h₄ : c * (groupExcess G : ℝ) ≤ c * l := mul_le_mul_of_nonneg_left (hexc U hU G hG) hc
    have h₅ := (dist_le_pi_dist v w i).trans ((h₃.trans h₄).trans hr₁)
    rw [Int.dist_eq] at h₅
    have h₆ : ((v i : ℤ) : ℝ) - ((w i : ℤ) : ℝ) ≤ (r : ℝ) := (le_abs_self _).trans h₅
    exact_mod_cast h₆
  · obtain ⟨σ, hσ⟩ : ∃ σ, σ = seenBound (m + 1) := ⟨_, rfl⟩
    have hσ₀ : 0 ≤ σ := by
      rw [hσ]
      exact GroupLoad.seenBound_nonneg (m + 1)
    obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, a₁ = 3 / 2 * 3 ^ (m + 1) := ⟨_, rfl⟩
    have ha₁₀ : 0 ≤ a₁ := by
      rw [ha₁]
      positivity
    have h₀ : ((nearCells G).card : ℝ) ≤ a₁ * l := by
      refine (card_nearCells_le fun b hb ↦ (hstd U hU G hG b hb).1.config).trans ?_
      rw [← ha₁]
      exact mul_le_mul_of_nonneg_left (hexc U hU G hG) ha₁₀
    have h₁ : (I.card : ℝ) ≤ r + 1 := by exact_mod_cast hI
    have h₂ : ((nearCells G).card : ℝ) + l ≤ (a₁ + 1) * l := by linarith
    have h₃ : (I.card : ℝ) + l ≤ (c + 3) * l := by linarith
    have h₄ : (σ * (a₁ + 1) + σ * (c + 3)) * l = σ * ((a₁ + 1) * l) + σ * ((c + 3) * l) := by
      ring
    rw [← hσ, ← ha₁, h₄]
    exact add_le_add (mul_le_mul_of_nonneg_left h₂ hσ₀) (mul_le_mul_of_nonneg_left h₃ hσ₀)

/-- The numbers that belong to the scale `l`. -/
theorem exists_numbers {C l a : ℝ} (hl : 1 ≤ l) (hC : 100 ≤ C) (ha : 0 ≤ a) : ∃ B n N : ℕ,
    C * l / 8 - 1 ≤ B ∧ (B : ℝ) ≤ C * l / 8 + 1 ∧ l ≤ n ∧
      (B : ℝ) + 3 * ⌊l⌋₊ + n + 6 ≤ C * l / 2 ∧ Real.exp 3 * (a * l) ≤ N ∧
        (N : ℝ) ≤ (Real.exp 3 * a + 1) * l := by
  have hl₀ : 0 ≤ l := by linarith
  have hCl : 100 * l ≤ C * l := mul_le_mul_of_nonneg_right hC hl₀
  have h₁ := Nat.le_ceil (C * l / 8)
  have h₂ := Nat.ceil_lt_add_one (a := C * l / 8) (by linarith)
  have h₃ := Nat.le_ceil l
  have h₄ := Nat.ceil_lt_add_one hl₀
  have h₅ := Nat.floor_le hl₀
  have h₆ := Nat.ceil_lt_add_one (a := Real.exp 3 * (a * l))
    (mul_nonneg (Real.exp_pos 3).le (mul_nonneg ha hl₀))
  have h₇ : (Real.exp 3 * a + 1) * l = Real.exp 3 * (a * l) + l := by ring
  refine ⟨⌈C * l / 8⌉₊, ⌈l⌉₊, ⌈Real.exp 3 * (a * l)⌉₊, ?_, h₂.le, h₃, ?_, Nat.le_ceil _, ?_⟩
  · linarith
  · linarith
  · rw [h₇]
    linarith

/-- The number `K` of the paths is a power of `L`. -/
theorem product_le {L K₁ K₂ : ℕ} {b₁ b₂ g β l y : ℝ} (hL : (0 : ℝ) < L) (hl : l = Real.log L)
    (hy : y = β * l) (hy₁ : 1 ≤ y) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hg : 0 ≤ g)
    (hK₁ : K₁ = ⌈Real.exp (b₁ * y)⌉₊) (hK₂ : K₂ = ⌈Real.exp (b₂ * y)⌉₊) :
    (((K₁ + 1) * (K₂ + 1) : ℕ) : ℝ) ≤ (L : ℝ) ^ ((b₁ + b₂ + g + 100) * β) := by
  have hy₀ : 0 ≤ y := by linarith
  have h₁ : (K₁ : ℝ) + 1 ≤ Real.exp (b₁ * y + 2) := by
    rw [hK₁]
    exact ceil_exp_le (mul_nonneg hb₁ hy₀)
  have h₂ : (K₂ : ℝ) + 1 ≤ Real.exp (b₂ * y + 2) := by
    rw [hK₂]
    exact ceil_exp_le (mul_nonneg hb₂ hy₀)
  have h₃ : (L : ℝ) ^ ((b₁ + b₂ + g + 100) * β) = Real.exp ((b₁ + b₂ + g + 100) * y) := by
    rw [Real.rpow_def_of_pos hL, ← hl, hy]
    exact congrArg Real.exp (by ring)
  have h₄ : b₁ * y + 2 + (b₂ * y + 2) ≤ (b₁ + b₂ + g + 100) * y := by
    have h₅ : 0 ≤ g * y := mul_nonneg hg hy₀
    have h₆ : (b₁ + b₂ + g + 100) * y = b₁ * y + b₂ * y + g * y + 100 * y := by ring
    rw [h₆]
    linarith
  rw [h₃]
  push_cast
  calc ((K₁ : ℝ) + 1) * ((K₂ : ℝ) + 1) ≤ Real.exp (b₁ * y + 2) * Real.exp (b₂ * y + 2) :=
        mul_le_mul h₁ h₂ (by positivity) (Real.exp_pos _).le
    _ = Real.exp (b₁ * y + 2 + (b₂ * y + 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((b₁ + b₂ + g + 100) * y) := Real.exp_le_exp.2 h₄

/-- **The paths that remove the groups of typical interfaces.**  The base lies in the box of side
`L`.  The hypothesis on `𝒥` says that a set of cells of diameter at most `r` with the same first
coordinate is contained in a set of `𝒥`, which has at most `r + 1` members. -/
theorem exists_paths (hk : 2 ≤ m + 1) : ∃ c₁ c a : ℝ, 0 ≤ c₁ ∧ 1 ≤ c ∧ 0 ≤ a ∧
    ∀ (C β : ℝ) (L H₀ r : ℕ) (Q : Finset (Site (m + 1))) (D : Finset (Site (m + 1 + 1)))
      (𝒥 : Finset (Finset (Cell (m + 1)))), c ≤ C → c + C ≤ β → 3 ≤ (L : ℝ) → C ≤ L →
      Sizes (m + 1) L H₀ L Q → IsRegion Q H₀ (C * Real.log L / 2) D →
      D.card ≤ L ^ (m + 1 + 2) → c₁ * Real.log L ≤ r → (r : ℝ) ≤ (c₁ + 1) * Real.log L →
      (∀ J ⊆ Q, (∀ v ∈ J, ∀ w ∈ J, v 0 = w 0) →
        (∀ v ∈ J, ∀ w ∈ J, ∀ i, v i - w i ≤ (r : ℤ)) → ∃ I ∈ 𝒥, J ⊆ I ∧ I.card ≤ r + 1) →
      ∃ (K : ℕ) (Lab : Type) (len : Pairs (m + 1) → ℕ)
        (W : Pairs (m + 1) → ℕ → Finset (Site (m + 1 + 1)))
        (v : Pairs (m + 1) → ℕ → Site (m + 1 + 1)) (label : Pairs (m + 1) → ℕ → Lab) (M N : ℕ)
        (C₀ C₁ : Lab → Set (Site (m + 1))) (τ : Lab → Bool → Site (m + 1) → ℤ → ZMod 2),
        (K : ℝ) ≤ (L : ℝ) ^ (c * β) ∧
          LabelledPaths β D (typicalInterfaces C L 𝒥 (cylinder Q H₀ H₀)) K len W v label ∧
          (M : ℝ) ≤ Real.log L ∧ (N : ℝ) ≤ a * Real.log L ∧
          (2 ^ (Pieces.degree (m + 1) + 1)) ^ ((2 * (m + 1) + 1) * N) ≤ K ∧
          ∀ U ∈ typicalInterfaces C L 𝒥 (cylinder Q H₀ H₀), ∀ G ∈ groupsOf U,
            (∀ j ≤ len ⟨U, G⟩, Trace r M N 𝒥 D U G (W ⟨U, G⟩ j)) ∧
              ∀ j < len ⟨U, G⟩, ∀ b : Bool,
                Known (C₀ (label ⟨U, G⟩ j)) (C₁ (label ⟨U, G⟩ j)) (τ (label ⟨U, G⟩ j) b)
                  ((2 * (m + 1) + 1) * N) U G (W ⟨U, G⟩ (j + b.toNat)) := by
  obtain ⟨c₁, hc₁, hbox⟩ := Groups.exists_box hk
  obtain ⟨c₂, hc₂, hkeys⟩ := exists_card_keys_le hk
  obtain ⟨cA, hcA, hstepA⟩ := RearrangePaths.exists_labelled hk
  obtain ⟨cM, hcM, hfirst⟩ := exists_first hk
  obtain ⟨cS, hcS, hsecond⟩ := exists_second hk
  -- the constants
  obtain ⟨a₃, ha₃⟩ : ∃ a₃ : ℝ, a₃ = seenBound (m + 1) * (3 / 2 * 3 ^ (m + 1) + 1) +
      seenBound (m + 1) * (c₁ + 3) := ⟨_, rfl⟩
  have ha₃₀ : 0 ≤ a₃ := by
    have h := GroupLoad.seenBound_nonneg (m + 1)
    rw [ha₃]
    exact add_nonneg (mul_nonneg h (by positivity)) (mul_nonneg h (by linarith))
  obtain ⟨a₄, ha₄⟩ : ∃ a₄ : ℝ, a₄ = Real.exp 3 * a₃ + 1 := ⟨_, rfl⟩
  have ha₄₀ : 0 ≤ a₄ := by
    rw [ha₄]
    positivity
  obtain ⟨a₆, ha₆⟩ : ∃ a₆ : ℝ, a₆ = cM * (6 + (3 ^ (m + 1) * Real.exp 1 * a₃ + 1)) := ⟨_, rfl⟩
  have ha₆₀ : 0 ≤ a₆ := by
    rw [ha₆]
    positivity
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = Pieces.degree (m + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 2 * (m + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℝ, b₁ = a₆ + 2 * cA := ⟨_, rfl⟩
  have hb₁₀ : 0 ≤ b₁ := by
    rw [hb₁]
    positivity
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : ℝ, e₁ = cS * (2 * ((m : ℝ) + 1) * a₄ + a₆) := ⟨_, rfl⟩
  have he₁₀ : 0 ≤ e₁ := by
    rw [he₁]
    positivity
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : ℝ, e₂ = 4 + ((m + 1 : ℕ) : ℝ) * (2 * (c₁ + 1) + 1) := ⟨_, rfl⟩
  have he₂₀ : 0 ≤ e₂ := by
    rw [he₂]
    positivity
  obtain ⟨e₄, he₄⟩ : ∃ e₄ : ℝ, e₄ = p * q * a₄ := ⟨_, rfl⟩
  have he₄₀ : 0 ≤ e₄ := by
    rw [he₄]
    positivity
  obtain ⟨b₂, hb₂⟩ : ∃ b₂ : ℝ, b₂ = e₁ + e₂ + (c₂ + 4) + e₄ := ⟨_, rfl⟩
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : ℝ, g₁ = 64 * ((m + 1 + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hg₁₀ : 0 ≤ g₁ := by
    rw [hg₁]
    positivity
  obtain ⟨g₂, hg₂⟩ : ∃ g₂ : ℝ, g₂ =
      4 * (16 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 + ((m + 1 : ℕ) : ℝ) + 2) := ⟨_, rfl⟩
  have hg₂₀ : 0 ≤ g₂ := by
    rw [hg₂]
    positivity
  have hb₂₀ : 0 ≤ b₂ := by linarith
  refine ⟨c₁, b₁ + b₂ + (g₁ + g₂) + 100, a₄, hc₁, by linarith, ha₄₀, ?_⟩
  intro C β L H₀ r Q D 𝒥 hC hβ hL hCL hS hD hDcard hr₁ hr₂ hrows
  -- the scale
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log L := ⟨_, rfl⟩
  have hL₀ : (0 : ℝ) < L := by linarith
  have hl₁ : 1 ≤ l := by
    rw [hl]
    exact TypicalInterfaces.one_le_log hL
  have hl₀ : 0 ≤ l := by linarith
  have hexp : Real.exp l = L := by
    rw [hl]
    exact Real.exp_log hL₀
  have hlL : l ≤ L := by
    rw [hl]
    exact Real.log_le_self hL₀.le
  rw [← hl] at hD hr₁ hr₂
  have hC₁₀₀ : 100 ≤ C := by linarith
  have hβ₀ : 0 ≤ β := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = β * l := ⟨_, rfl⟩
  have hly : l ≤ y := by
    rw [hy]
    exact le_mul_of_one_le_left hl₀ (by linarith)
  have hy₁ : 1 ≤ y := hl₁.trans hly
  have hy₀ : 0 ≤ y := by linarith
  have hCl : 0 ≤ C * l := mul_nonneg (by linarith) hl₀
  have hCy : (100 + C) * l ≤ y := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith) hl₀
  have hRH : C * l / 2 ≤ H₀ := by
    have h₁ : C * l ≤ (L : ℝ) * L := mul_le_mul hCL hlL hl₀ hL₀.le
    have h₂ : (L : ℝ) * L ≤ (L : ℝ) ^ (m + 1) := by
      rw [← sq]
      exact pow_le_pow_right₀ (by linarith) hk
    have h₃ : (L : ℝ) ^ (m + 1) ≤ H₀ := by exact_mod_cast hS.long
    linarith
  have hβ₄ : 4 ≤ β := by linarith
  have hβ₁ : 64 * ((m + 1 + 1 : ℕ) : ℝ) ≤ β := by
    rw [← hg₁]
    linarith
  have hβ₂ : 4 * (16 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 + ((m + 1 : ℕ) : ℝ) + 2) ≤ β := by
    rw [← hg₂]
    linarith
  have hDexp : (D.card : ℝ) ≤ Real.exp ((((m + 1 : ℕ) : ℝ) + 2) * l) := by
    have h₁ : (D.card : ℝ) ≤ (L : ℝ) ^ (m + 1 + 2) := by exact_mod_cast hDcard
    refine h₁.trans (le_of_eq ?_)
    rw [← hexp, ← Real.exp_natCast_mul]
    exact congrArg Real.exp (by push_cast; ring)
  -- the numbers
  obtain ⟨B, n, N, hB₁, hB₂, hn, hroom, hN₁, hN₂⟩ := exists_numbers hl₁ hC₁₀₀ ha₃₀
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊l⌋₊ := ⟨_, rfl⟩
  have hMl : (M : ℝ) ≤ l := by
    rw [hM]
    exact Nat.floor_le hl₀
  rw [← hM] at hroom
  rw [← ha₄] at hN₂
  obtain ⟨M', hM'⟩ : ∃ M' : ℕ, M' = ⌊Real.exp (c₂ * l) * (2 * B + 1)⌋₊ := ⟨_, rfl⟩
  have hM'₁ : (M' : ℝ) ≤ Real.exp (c₂ * l) * (2 * B + 1) := by
    rw [hM']
    exact Nat.floor_le (by positivity)
  have hfew : FewKeys (m + 1) l B M' := by
    intro u A hA
    rw [hM']
    exact Nat.le_floor (hkeys l B u A hA)
  -- the interfaces
  have hsmall := small_typical hk hc₁ hbox hl hl₁ hM hS hD hRH hB₁ hroom hr₁ hr₂ hrows
  rw [← ha₃] at hsmall
  obtain ⟨T, hT⟩ : ∃ T, T = typicalInterfaces C L 𝒥 (cylinder Q H₀ H₀) := ⟨_, rfl⟩
  rw [← hT] at hsmall ⊢
  -- the first part of the paths
  have hF := hfirst hsmall hMl hl₁ hn hβ₄ hβ₁ hβ₂ hDexp
  have h₅ : cM * ((6 + (3 ^ (m + 1) * Real.exp 1 * a₃ + 1)) * l) = a₆ * l := by
    rw [ha₆]
    ring
  have h₆ : cM * β * ((6 + (3 ^ (m + 1) * Real.exp 1 * a₃ + 1)) * l) = a₆ * y := by
    rw [ha₆, hy]
    ring
  rw [h₅, h₆] at hF
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℕ, K₁ = ⌈Real.exp (b₁ * y)⌉₊ := ⟨_, rfl⟩
  have hK₁' : Real.exp (b₁ * y) ≤ K₁ := by
    rw [hK₁]
    exact Nat.le_ceil _
  have hA := hstepA β Q H₀ M K₁ (C * l / 8 - 1) (C * l / 2) D T hsmall.subset_capped
    (fun U hU ↦ hsmall.inSlab hk hU) hD hsmall.slab_le
    (by
      refine (Real.exp_le_exp.2 ?_).trans hK₁'
      have h₁ : cA * ((M : ℝ) + 1) ≤ cA * (2 * y) :=
        mul_le_mul_of_nonneg_left (by linarith) hcA
      have h₂ : b₁ * y = a₆ * y + cA * (2 * y) := by
        rw [hb₁]
        ring
      have h₃ : 0 ≤ a₆ * y := mul_nonneg ha₆₀ hy₀
      linarith)
    (by
      intro i hi j hj
      obtain ⟨hU, hG⟩ := Finset.mem_sigma.1 hi
      obtain ⟨I, hI, hJI, hIc⟩ := hrows ∅ (Finset.empty_subset Q)
        (fun v hv ↦ absurd hv (Finset.notMem_empty v))
        (fun v hv ↦ absurd hv (Finset.notMem_empty v))
      refine (hF i.1 hU i.2 hG ∅ I hI hJI hIc j hj).1.trans
        (mul_le_mul_of_nonneg_right (le_trans (Real.exp_le_exp.2 ?_) hK₁')
          (Bubbles.massOf_pos _).le)
      refine mul_le_mul_of_nonneg_right ?_ hy₀
      linarith)
  -- the second part of the paths
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℕ, K₂ = ⌈Real.exp (b₂ * y)⌉₊ := ⟨_, rfl⟩
  have hparts : e₁ * y ≤ b₂ * y ∧ e₂ * y ≤ b₂ * y ∧ (c₂ + 4) * y ≤ b₂ * y ∧ e₄ * y ≤ b₂ * y := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine mul_le_mul_of_nonneg_right ?_ hy₀ <;> linarith
  have hnum := numbers_le (k := m + 1) (H := M) (r := r) (B := B) (N := N) (M := M') (p := p)
    (q := q) (y := y) (c := c₁ + 1) (a := a₄) (e := c₂) hy₁ (by linarith)
    (hr₂.trans (mul_le_mul_of_nonneg_left hly (by linarith)))
    (hN₂.trans (mul_le_mul_of_nonneg_left hly ha₄₀))
    (hM'₁.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hly hc₂)) (by positivity)))
  rw [← he₂, ← he₄] at hnum
  obtain ⟨len, V, x, label, hlab, hends, htrace, hknown⟩ := hsecond (E := a₆ * l) (K := K₂) hsmall hfew hN₁ hβ₁
    (fun U hU G hG J I hI hJI hIc ↦ (hF U hU G hG J I hI hJI hIc _ le_rfl).2)
    (by
      rw [hK₂]
      refine (Real.exp_le_exp.2 (le_trans ?_ hparts.1)).trans (Nat.le_ceil _)
      have h₁ : 2 * ((m : ℝ) + 1) * N ≤ 2 * ((m : ℝ) + 1) * (a₄ * l) :=
        mul_le_mul_of_nonneg_left hN₂ (by positivity)
      have h₂ : e₁ * y = cS * β * (2 * ((m : ℝ) + 1) * (a₄ * l) + a₆ * l) := by
        rw [he₁, hy]
        ring
      rw [h₂]
      exact mul_le_mul_of_nonneg_left (add_le_add h₁ le_rfl) (mul_nonneg hcS.le hβ₀))
    (by
      rw [hK₂]
      exact le_ceil_exp hnum.1 hparts.2.1)
    (by
      rw [hK₂]
      exact le_ceil_exp hnum.2.1 hparts.2.2.1)
    (by
      rw [hK₂, ← hp, ← hq]
      exact le_ceil_exp hnum.2.2 hparts.2.2.2)
  have hcount : (2 ^ (Pieces.degree (m + 1) + 1)) ^ ((2 * (m + 1) + 1) * N) ≤
      (K₁ + 1) * (K₂ + 1) := by
    have h₁ : (2 ^ (Pieces.degree (m + 1) + 1)) ^ ((2 * (m + 1) + 1) * N) ≤ K₂ := by
      rw [hK₂, ← hp, ← hq]
      exact le_ceil_exp hnum.2.2 hparts.2.2.2
    exact h₁.trans ((Nat.le_succ K₂).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos K₁)))
  have hjoin : ∀ U ∈ T, ∀ G ∈ groupsOf U,
      RearrangePaths.path ⟨U, G⟩ (RearrangePaths.steps ⟨U, G⟩) = V ⟨U, G⟩ 0 := fun U hU G hG ↦
    GroupSetting.spins_injective ((spins_rearranged hk (hsmall.flat U hU) hG).trans
      (hends ⟨U, G⟩ (Finset.mem_sigma.2 ⟨hU, hG⟩)).1.symm)
  refine ⟨(K₁ + 1) * (K₂ + 1), _, _, _, _, _, M, N,
    Sum.elim firstC (fun p ↦ secC p.1), Sum.elim (fun _ ↦ ∅) (fun p ↦ secK p.1 p.2),
    Sum.elim firstτ (fun p ↦ secτ p.1 p.2),
    product_le hL₀ hl hy hy₁ hb₁₀ hb₂₀ (add_nonneg hg₁₀ hg₂₀) hK₁ hK₂,
    labelledPaths_of_parts hk hsmall.flat hA hlab
      (fun i hi ↦ ⟨(hends i hi).1, (hends i hi).2.1⟩),
    hl ▸ hMl, hl ▸ hN₂, hcount, fun U hU G hG ↦ ?_⟩
  have hi : (⟨U, G⟩ : Pairs (m + 1)) ∈ T.sigma groupsOf := Finset.mem_sigma.2 ⟨hU, hG⟩
  have hflat := hsmall.flat U hU
  refine ⟨fun j hj ↦ ?_, fun j hj b ↦ ?_⟩
  · rcases Nat.lt_or_ge j (RearrangePaths.steps ⟨U, G⟩) with h' | h'
    · rw [Bubbles.joined_lt h']
      obtain ⟨I, hI, -, hIc⟩ := hrows ∅ (Finset.empty_subset Q)
        (fun v hv ↦ absurd hv (Finset.notMem_empty v))
        (fun v hv ↦ absurd hv (Finset.notMem_empty v))
      exact trace_of_path hk hflat hG h'.le (hA.inside _ hi j h'.le)
        (hsmall.excess_le U hU G hG) hI hIc
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h'
      rw [Bubbles.joined_add]
      exact htrace _ hi s (by omega)
  · have hb : b.toNat ≤ 1 := Bool.toNat_le b
    rcases Nat.lt_or_ge j (RearrangePaths.steps ⟨U, G⟩) with h' | h'
    · rw [Bubbles.joined_lt h', Bubbles.joined_le (hjoin U hU G hG) (by omega)]
      exact known_of_path hk hflat hG b (by omega)
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h'
      obtain ⟨l', e, h₁⟩ := hknown _ hi s (by omega)
      rw [Nat.add_assoc (RearrangePaths.steps ⟨U, G⟩), Bubbles.joined_add, Bubbles.joined_add, e]
      exact h₁ b

/-- The theorem `typicalPaths_of_rareGroups`, with the dimension of the base written `1 + 1`. -/
theorem typicalPaths_plane (hrare : RareGroups (1 + 1)) : TypicalPaths (1 + 1) := by
  obtain ⟨c₁, c, a, hc₁, hc, -, hpaths⟩ := exists_paths (m := 1) le_rfl
  obtain ⟨c', hc', htyp⟩ := TypicalInterfaces.exists_typicalInterfaces (k := 1 + 1) le_rfl hrare
  have hsum : 0 < c + c' := by linarith
  have hscales : AtScales fun C β L ↦ c ≤ C ∧ c + C ≤ β ∧ 3 ≤ (L : ℝ) ∧ C ≤ L := by
    refine (Filter.eventually_ge_atTop c).mono fun C hC ↦
      (Filter.eventually_ge_atTop (c + C)).mono fun β hβ ↦
        (Filter.eventually_ge_atTop (max 3 ⌈C⌉₊)).mono fun L hL ↦ ⟨hC, hβ, ?_, ?_⟩
    · exact_mod_cast (le_max_left 3 ⌈C⌉₊).trans hL
    · exact (Nat.le_ceil C).trans (Nat.cast_le.2 ((le_max_right 3 ⌈C⌉₊).trans hL))
  refine ⟨c + c', hsum, ((htyp fun _ ↦ 4).and hscales).mono ?_⟩
  rintro C β L ⟨htyp, hC, hβ, hL, hCL⟩ Q H D hS hD hDcard
  have hL₀ : (0 : ℝ) < L := by linarith
  have hlog : 1 ≤ Real.log L := TypicalInterfaces.one_le_log hL
  have hlog₀ : 0 ≤ c₁ * Real.log L := mul_nonneg hc₁ (by linarith)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = ⌈c₁ * Real.log L⌉₊ := ⟨_, rfl⟩
  have hr₁ : c₁ * Real.log L ≤ r := by
    rw [hr]
    exact Nat.le_ceil _
  have hr₂ : (r : ℝ) ≤ (c₁ + 1) * Real.log L := by
    have h := (Nat.ceil_lt_add_one hlog₀).le
    rw [← hr] at h
    linarith
  -- the parts of rows
  have hcard : ((GroupLoad.rows L r).card : ℝ) ≤ (L : ℝ) ^ (4 : ℝ) := by
    have h₁ : ((GroupLoad.rows L r).card : ℝ) ≤ (((L + 2) ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.2 (GroupLoad.card_rows_le L r)
    refine (h₁.trans (TypicalInterfaces.cells_le_exp 2 hL)).trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos hL₀]
    exact congrArg Real.exp (by push_cast; ring)
  have hrows : ∀ J ⊆ Q, (∀ v ∈ J, ∀ w ∈ J, v 0 = w 0) →
      (∀ v ∈ J, ∀ w ∈ J, ∀ i, v i - w i ≤ (r : ℤ)) →
        ∃ I ∈ GroupLoad.rows L r, J ⊆ I ∧ I.card ≤ r + 1 := by
    intro J hJ h₀ h₁
    rcases J.eq_empty_or_nonempty with e | hne
    · refine ⟨GroupLoad.row 0 0 r, Finset.mem_image.2 ⟨(0, 0), Finset.mem_product.2
        ⟨Finset.mem_Icc.2 ?_, Finset.mem_Icc.2 ?_⟩, rfl⟩, ?_, GroupLoad.card_row_le 0 0 r⟩
      · exact ⟨le_rfl, (by omega : (0 : ℤ) ≤ (L : ℤ) + 1)⟩
      · exact ⟨le_rfl, (by omega : (0 : ℤ) ≤ (L : ℤ) + 1)⟩
      · rw [e]
        exact Finset.empty_subset _
    · refine GroupLoad.exists_row hne h₀ (fun v hv w hw ↦ h₁ v hv w hw 1) fun v hv i ↦ ?_
      have h₂ := Frame.mem_cube.1 (hS.base (hJ hv)) i
      constructor <;> omega
  obtain ⟨h₁, h₂⟩ := htyp Q H (GroupLoad.rows L r) hS hcard
  obtain ⟨K, Lab, len, W, v, label, -, -, -, -, -, hK, hW, -⟩ :=
    hpaths C β L H r Q D (GroupLoad.rows L r) hC hβ hL hCL hS hD hDcard hr₁ hr₂ hrows
  have hβ₀ : 0 ≤ β := by linarith
  refine ⟨typicalInterfaces C L (GroupLoad.rows L r) (cylinder Q H H),
    fun U hU ↦ (mem_typicalInterfaces.1 hU).1, fun U hU ↦ (h₁ U hU).2, fun U hU ↦ (h₁ U hU).1,
    h₂.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_), K, Lab, len, W, v, label,
    hK.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_), hW⟩
  · have h₃ : β / (c + c') ≤ β / c' := div_le_div_of_nonneg_left hβ₀ hc' (by linarith)
    linarith
  · exact mul_le_mul_of_nonneg_right (by linarith) hβ₀

/-- **`Frame.TypicalPaths` over the plane**, if groups of walls are rare. -/
theorem typicalPaths_of_rareGroups (hrare : RareGroups 2) : TypicalPaths 2 :=
  typicalPaths_plane hrare

/-- **Typical interfaces over the plane.**  There is a class of interfaces that is closed under the
removal of a group of walls and has nearly full probability, and its groups can be removed along
paths on which the loss of probability is at most a power of `L`. -/
theorem typicalPaths : TypicalPaths 2 :=
  typicalPaths_of_rareGroups (Frame.rareGroups_of_two_le le_rfl)

end Main

end ColdIsing.Removal
