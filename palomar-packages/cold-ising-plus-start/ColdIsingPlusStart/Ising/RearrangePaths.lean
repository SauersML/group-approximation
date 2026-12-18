/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.CappedGroups
public import ColdIsingPlusStart.Ising.Frame.Paths
public import ColdIsingPlusStart.Ising.GroupsOfWalls
public import ColdIsingPlusStart.Ising.PathGlue
public import ColdIsingPlusStart.Ising.Pieces
public import ColdIsingPlusStart.Ising.Rearrange

/-!
# Paths that make the columns over a group of walls regular

Let `U` be an interface and `G` one of its groups of walls.  The group stands on one outer floor, at
the height `floorOf U G`.  Over the irregular cells of the group the columns of `U` are replaced by
the regular columns of the same heights, one site after the other.  This is the first half of the
way from `U` to `remove U G`.  It ends at `rearranged U G`, where the columns are those of
`remove U G`, each shifted by the height of the group.

The sites that change, and their order, depend only on the group and on the height of its floor.
So a step is described by a *label* with three entries: the group, this height, and the number of
the step.

* `path`, `steps`, `flipped`, `label`: the paths, their lengths, the sites that change, the labels.
* `path_zero`, `path_last`: a path leads from `U` to `rearranged U G`.
* `cost_path_le`: on the way there are at most `6 * groupExcess G` additional plaquettes.
* `mem_path_iff`: only the columns over irregular cells of the group change.
* `eq_of_carries`: **a configuration contains at most one of the states with a given label.**
* `exists_card_groups_over_le`: the number of groups with an irregular cell at a given place.
* `exists_labelled`: **the paths satisfy the conditions of `Bubbles.Labelled`** with a number `K`
  that is exponential in the largest excess of a group.  The condition on the masses is a
  hypothesis.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.RearrangePaths

open scoped Classical
open ColdIsing.Walls ColdIsing.Walls.Compose
open ColdIsing.Groups (conf Separate IsStd plaqs root)
open ColdIsing.Columns (site exists_site spinsOf)
open ColdIsing.Frame (ground groupsOf wallsOf groupExcess flatInterfaces capped cylinder InSlab
  IsRegion Pairs)
open ColdIsing.Rearrange (beginning order)
open Contours (Site Bond bd bdry ind spins cost NoBubble Isolated)
open Bubbles (Carries Labelled massOf)

variable {k : ℕ}

/-! ## 1. A group as a configuration -/

section Group

variable {G : Finset (Cell k → Col)}

theorem isConfig_conf (P : Facts k) (hG : Separate G) : IsConfig 0 (conf G) :=
  isConfig_compose P hG.isFamily

theorem mem_bad_conf (P : Facts k) (hG : Separate G) {p : Piece k} :
    p ∈ bad (conf G) ↔ ∃ b ∈ G, p ∈ bad b := by
  refine (mem_bad_compose P hG.isFamily).trans ⟨?_, fun ⟨b, hb, hp⟩ ↦
    ⟨b, Finset.mem_insert_of_mem hb, hp⟩⟩
  rintro ⟨b, hb, hp⟩
  rcases Finset.mem_insert.1 hb with e | hb
  · rw [e, bad_const] at hp
    exact absurd hp (Set.notMem_empty p)
  · exact ⟨b, hb, hp⟩

theorem mem_near_conf (P : Facts k) (hG : Separate G) {x : Cell k} :
    x ∈ near (bad (conf G)) ↔ ∃ b ∈ G, x ∈ near (bad b) := by
  constructor
  · intro h
    obtain ⟨p, hp, hx⟩ := Groups.mem_near_iff.1 h
    obtain ⟨b, hb, hp'⟩ := (mem_bad_conf P hG).1 hp
    exact ⟨b, hb, Groups.mem_near_iff.2 ⟨p, hp', hx⟩⟩
  · rintro ⟨b, hb, h⟩
    obtain ⟨p, hp, hx⟩ := Groups.mem_near_iff.1 h
    exact Groups.mem_near_iff.2 ⟨p, (mem_bad_conf P hG).2 ⟨b, hb, hp⟩, hx⟩

/-- The excess of a group is the sum of the excesses of its walls. -/
theorem excess_conf (P : Facts k) (hG : Separate G) :
    excess (conf G) = ∑ b ∈ G, excess b := by
  have hc := isConfig_conf P hG
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Piece k), ∀ p, p ∈ Q ↔ p ∈ bad (conf G) :=
    ⟨(finite_bad hc).toFinset, fun p ↦ (finite_bad hc).mem_toFinset⟩
  have h₁ : ∀ p, p ∉ bad (fun _ : Cell k ↦ flat 0) := by
    intro p hp
    rw [bad_const] at hp
    exact absurd hp (Set.notMem_empty p)
  have h₀ : ∀ p, (platesOver (fun _ : Cell k ↦ flat 0) p : ℤ) - flatCount p = 0 := by
    intro p
    rw [over_of_notMem (h₁ p), sub_self]
  rw [excess_eq hc (Q := Q) fun p hp ↦ Finset.mem_coe.2 ((hQ p).2 hp)]
  calc ∑ p ∈ Q, ((platesOver (conf G) p : ℤ) - flatCount p)
      = ∑ p ∈ Q, ∑ b ∈ G, ((platesOver b p : ℤ) - flatCount p) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have h := over_compose P hG.isFamily p
        rw [Finset.sum_insert (notMem_base P hG.isFamily), h₀ p, zero_add] at h
        exact h
    _ = ∑ b ∈ G, ∑ p ∈ Q, ((platesOver b p : ℤ) - flatCount p) := Finset.sum_comm
    _ = ∑ b ∈ G, excess b := Finset.sum_congr rfl fun b hb ↦
        (excess_eq (hG.1 b hb).config fun p hp ↦ Finset.mem_coe.2
          ((hQ p).2 ((mem_bad_conf P hG).2 ⟨b, hb, hp⟩))).symm

theorem two_mul_size_conf_le (P : Facts k) (hG : Separate G) :
    2 * (size (conf G) : ℤ) ≤ 3 * groupExcess G := by
  have h := two_mul_size_le (isConfig_conf P hG)
  rw [excess_conf P hG] at h
  exact h

/-- The sites that change when the group, standing at the height `t`, is made regular. -/
noncomputable def flips (t : ℤ) (G : Finset (Cell k → Col)) : Finset (Site (k + 1)) :=
  Rearrange.changed t (conf G)

theorem irregular_of_mem_flips (P : Facts k) (hG : Separate G) {t : ℤ} {x : Cell k} {z : ℤ}
    (h : site x z ∈ flips t G) : ¬ Regular (conf G x) :=
  Rearrange.irregular_of_mem_changed (isConfig_conf P hG) h

/-- If the floor is at another height, the sites that change are shifted. -/
theorem mem_flips_iff (P : Facts k) (hG : Separate G) {t : ℤ} {x : Cell k} {z : ℤ} :
    site x z ∈ flips t G ↔ site x (z - t) ∈ flips 0 G := by
  have hb := isConfig_conf P hG
  have e₁ : Rearrange.raised t (conf G) x z = Rearrange.raised 0 (conf G) x (z - t) := by
    change conf G x (z - t) = conf G x (z - t - 0)
    rw [sub_zero]
  have e₂ : Rearrange.leveled (Rearrange.raised t (conf G)) x z =
      Rearrange.leveled (Rearrange.raised 0 (conf G)) x (z - t) := by
    change flat (height (shift t (conf G x))) z = flat (height (shift 0 (conf G x))) (z - t)
    rw [height_shift (hb.column x), height_shift (hb.column x),
      ← flat_sub (height (conf G x) + t), ← flat_sub (height (conf G x) + 0)]
    exact congrArg (flat 0) (by ring)
  have h₁ : site x z ∈ flips t G ↔ Rearrange.raised t (conf G) x z ≠
      Rearrange.leveled (Rearrange.raised t (conf G)) x z := Rearrange.mem_changed hb
  have h₂ : site x (z - t) ∈ flips 0 G ↔ Rearrange.raised 0 (conf G) x (z - t) ≠
      Rearrange.leveled (Rearrange.raised 0 (conf G)) x (z - t) := Rearrange.mem_changed hb
  rw [h₁, h₂, e₁, e₂]

/-- The number of the sites that change. -/
theorem card_flips_le (hk : 2 ≤ k) (hG : Separate G) {M : ℕ} (hM : groupExcess G ≤ M) (t : ℤ) :
    (flips t G).card ≤ (3 * M) ^ 2 := by
  have P : Facts k := facts_of_two_le hk
  have h₁ := two_mul_size_conf_le P hG
  have h₂ : 2 * size (conf G) ≤ 3 * M := by omega
  exact (Rearrange.card_changed_le P (by omega) (isConfig_conf P hG) t).trans
    (Nat.pow_le_pow_left h₂ 2)

end Group

/-! ## 2. The floor of a group -/

section Floor

variable {Λ U : Finset (Site (k + 1))} {G : Finset (Cell k → Col)}

theorem separate_of_mem (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U) :
    Separate G :=
  (Frame.walls_of_interface hk hU).1.subset (Frame.mem_groupsOf.1 hG).subset

/-- Over the cells near the group, and over all cells next to them, the interface consists of the
group alone, shifted by one height `t`. -/
theorem exists_floor (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U) :
    ∃ t : ℤ, (∀ x ∈ near (bad (conf G)), conf (wallsOf U \ G) x = flat t) ∧
      ∀ y ∈ near (bad (conf G)), ∀ x, dist x y ≤ 1 →
        Frame.columns U x = shift t (conf G x) := by
  have P : Facts k := facts_of_two_le hk
  obtain ⟨hF, hconf, -⟩ := Frame.walls_of_interface hk hU
  have hg := Frame.mem_groupsOf.1 hG
  have hs := hF.subset hg.subset
  obtain ⟨t, h₁, h₂⟩ := Groups.exists_floor hk hF hg
  refine ⟨t, fun x hx ↦ ?_, fun y hy x hxy ↦ ?_⟩
  · obtain ⟨b, hb, hx'⟩ := (mem_near_conf P hs).1 hx
    exact (h₁ b hb x hx').1
  · have h₃ : conf (wallsOf U) x = shift t (conf G x) := by
      by_cases hx : x ∈ near (bad (conf G))
      · obtain ⟨b, hb, hx'⟩ := (mem_near_conf P hs).1 hx
        exact (h₁ b hb x hx').2
      · obtain ⟨b, hb, hy'⟩ := (mem_near_conf P hs).1 hy
        have h₄ := (h₂ b hb y hy' x hxy fun c hc h ↦
          hx ((mem_near_conf P hs).2 ⟨c, hc, h⟩)).2.2
        obtain ⟨m, hm⟩ := Groups.regular_of_notMem P hx
        rw [h₄, hm, height_flat, P.shift_flat]
    rw [hconf] at h₃
    exact h₃

/-- The height of the floor on which the group `G` of `U` stands. -/
noncomputable def floorOf (U : Finset (Site (k + 1))) (G : Finset (Cell k → Col)) : ℤ :=
  if h : ∃ t : ℤ, (∀ x ∈ near (bad (conf G)), conf (wallsOf U \ G) x = flat t) ∧
      ∀ y ∈ near (bad (conf G)), ∀ x, dist x y ≤ 1 → Frame.columns U x = shift t (conf G x)
  then h.choose else 0

theorem floorOf_spec (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U) :
    (∀ x ∈ near (bad (conf G)), conf (wallsOf U \ G) x = flat (floorOf U G)) ∧
      ∀ y ∈ near (bad (conf G)), ∀ x, dist x y ≤ 1 →
        Frame.columns U x = shift (floorOf U G) (conf G x) := by
  have h := exists_floor hk hU hG
  have e : floorOf U G = h.choose := dite_eq_left h
  rw [e]
  exact h.choose_spec

theorem columns_near (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U) {x : Cell k}
    (hx : x ∈ near (bad (conf G))) : Frame.columns U x = shift (floorOf U G) (conf G x) :=
  (floorOf_spec hk hU hG).2 x hx x (by rw [dist_self]; exact zero_le_one)

end Floor

/-! ## 3. The paths -/

section Paths

/-- The first half of the way from `U` to `remove U G`: the sites over the group are changed, one
after the other. -/
noncomputable def path (i : Pairs k) (j : ℕ) : Finset (Site (k + 1)) :=
  symmDiff i.1 (beginning (flips (floorOf i.1 i.2) i.2) j)

/-- The number of the steps. -/
noncomputable def steps (i : Pairs k) : ℕ := (flips (floorOf i.1 i.2) i.2).card

/-- The site that changes in a step. -/
noncomputable def flipped (i : Pairs k) (j : ℕ) : Site (k + 1) :=
  order (flips (floorOf i.1 i.2) i.2) j

/-- The label of a step: the group, the height of its floor, and the number of the step. -/
noncomputable def label (i : Pairs k) (j : ℕ) : Finset (Cell k → Col) × ℤ × ℕ :=
  (i.2, floorOf i.1 i.2, j)

/-- The interface without the walls in `G`, each column shifted by the height of the group.  If this
height is replaced by zero, the result is `remove U G`. -/
noncomputable def rearranged (U : Finset (Site (k + 1))) (G : Finset (Cell k → Col)) :
    Finset (Site (k + 1)) :=
  Frame.changed fun x ↦ shift (height (conf G x)) (conf (wallsOf U \ G) x)

theorem path_zero (i : Pairs k) : path i 0 = i.1 :=
  (congrArg (symmDiff i.1) (Rearrange.beginning_zero _)).trans (symmDiff_bot i.1)

theorem symmDiff_singleton_of_notMem {d : ℕ} {B : Finset (Site d)} {x : Site d} (h : x ∉ B) :
    symmDiff B {x} = insert x B := by
  ext y
  rw [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro (⟨h₁, -⟩ | ⟨h₁, -⟩)
    · exact Or.inr h₁
    · exact Or.inl h₁
  · rintro (h₁ | h₁)
    · exact Or.inr ⟨h₁, by rw [h₁]; exact h⟩
    · exact Or.inl ⟨h₁, fun e ↦ h (by rw [← e]; exact h₁)⟩

theorem path_succ {i : Pairs k} {j : ℕ} (hj : j < steps i) :
    path i (j + 1) = symmDiff (path i j) {flipped i j} := by
  have h := symmDiff_singleton_of_notMem
    (Rearrange.order_notMem (V := flips (floorOf i.1 i.2) i.2) hj)
  change symmDiff i.1 (beginning (flips (floorOf i.1 i.2) i.2) (j + 1)) =
    symmDiff (symmDiff i.1 (beginning (flips (floorOf i.1 i.2) i.2) j))
      {order (flips (floorOf i.1 i.2) i.2) j}
  rw [Rearrange.beginning_succ, symmDiff_assoc, h]

theorem flipped_mem {i : Pairs k} {j : ℕ} (hj : j < steps i) :
    flipped i j ∈ flips (floorOf i.1 i.2) i.2 := by
  refine Rearrange.beginning_subset (V := flips (floorOf i.1 i.2) i.2) (s := j + 1)
    (Nat.succ_le_of_lt hj) ?_
  rw [Rearrange.beginning_succ]
  exact Finset.mem_insert_self _ _

variable {Λ U : Finset (Site (k + 1))} {G : Finset (Cell k → Col)}

theorem spins_ground (U : Finset (Site (k + 1))) :
    spins (ground k) U = spinsOf (Frame.columns U) := by
  rw [Frame.columns_eq, ← Frame.ground_eq, Columns.spinsOf_columns]

/-- **The path ends at the interface without the group, shifted by the height of the group.** -/
theorem path_last (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U) :
    path ⟨U, G⟩ (steps ⟨U, G⟩) = rearranged U G := by
  have P : Facts k := facts_of_two_le hk
  obtain ⟨hF, hconf, -⟩ := Frame.walls_of_interface hk hU
  have hg := (Frame.mem_groupsOf.1 hG).subset
  have hs := hF.subset hg
  have hb := isConfig_conf P hs
  have ha := (Frame.isConfig_columns U).column
  have hfl := (floorOf_spec hk hU hG).1
  have hnear : ∀ x ∈ near (bad (conf G)),
      Frame.columns U x = shift (floorOf U G) (conf G x) := fun x hx ↦ columns_near hk hU hG hx
  have e₁ : path ⟨U, G⟩ (steps ⟨U, G⟩) =
      symmDiff U (Rearrange.changed (floorOf U G) (conf G)) :=
    congrArg (symmDiff U) (Rearrange.beginning_card (flips (floorOf U G) G))
  have h₁ : ∀ x, Regular (conf G x) →
      Frame.columns U x = shift (height (conf G x)) (conf (wallsOf U \ G) x) := by
    intro x hx
    by_cases hx' : x ∈ near (bad (conf G))
    · obtain ⟨m, hm⟩ := hx
      rw [hnear x hx', hfl x hx', hm, height_flat, P.shift_flat, P.shift_flat, add_comm]
    · have h := (Groups.outside_group P hF hg fun b hb' h ↦
        hx' ((mem_near_conf P hs).2 ⟨b, hb', h⟩)).2
      rw [hconf] at h
      exact h
  have h₂ : ∀ x, ¬ Regular (conf G x) → conf (wallsOf U \ G) x = flat (floorOf U G) :=
    fun x hx ↦ hfl x (near_of_irregular P (b := conf G) (x := x) hx)
  have e₂ := Rearrange.straighten_eq_shift P hb (a' := conf (wallsOf U \ G)) hnear h₁ h₂
  have e₃ : spins (ground k) (symmDiff U (Rearrange.changed (floorOf U G) (conf G))) =
      spinsOf (Rearrange.straighten (conf G) (Frame.columns U)) := by
    rw [← Contours.spins_spins, spins_ground, Rearrange.spins_changed P hb ha hnear]
  have e₄ : Frame.columns (symmDiff U (Rearrange.changed (floorOf U G) (conf G))) =
      Rearrange.straighten (conf G) (Frame.columns U) := by
    rw [Frame.columns_eq, ← Frame.ground_eq, e₃, Columns.columns_spinsOf fun x ↦
      (Rearrange.isColumn_straighten (conf G) ha x).zero_or_one]
  exact e₁.trans ((Frame.changed_columns _).symm.trans (congrArg Frame.changed (e₄.trans e₂)))

/-- **On the way there are at most `6 * groupExcess G` additional plaquettes.** -/
theorem cost_path_le (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U)
    (Λ' : Finset (Site (k + 1))) {j : ℕ} (hj : j ≤ steps ⟨U, G⟩) :
    (cost (ground k) Λ' (path ⟨U, G⟩ j) : ℤ) ≤ cost (ground k) Λ' U + 6 * groupExcess G := by
  have P : Facts k := facts_of_two_le hk
  have hs := separate_of_mem hk hU hG
  have h₁ : cost (ground k) Λ' (path ⟨U, G⟩ j) ≤ cost (ground k) Λ' U + 4 * size (conf G) :=
    Rearrange.cost_beginning_le P (isConfig_conf P hs) (ground k) Λ' U hj
  have h₂ := two_mul_size_conf_le P hs
  omega

/-- Over the regular cells of the group nothing changes. -/
theorem mem_path_iff (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U) {j : ℕ}
    (hj : j ≤ steps ⟨U, G⟩) {x : Cell k} (hx : Regular (conf G x)) (z : ℤ) :
    site x z ∈ path ⟨U, G⟩ j ↔ site x z ∈ U := by
  have P : Facts k := facts_of_two_le hk
  have h : site x z ∉ beginning (flips (floorOf U G) G) j := fun h ↦
    irregular_of_mem_flips P (separate_of_mem hk hU hG) (Rearrange.beginning_subset hj h) hx
  have h' : site x z ∈ path ⟨U, G⟩ j ↔ site x z ∈ U ∧
      site x z ∉ beginning (flips (floorOf U G) G) j ∨
        site x z ∈ beginning (flips (floorOf U G) G) j ∧ site x z ∉ U := Finset.mem_symmDiff
  rw [h']
  exact ⟨fun h₁ ↦ h₁.elim (fun h₂ ↦ h₂.1) fun h₂ ↦ absurd h₂.1 h, fun h₁ ↦ Or.inl ⟨h₁, h⟩⟩

end Paths

/-! ## 4. The paths stay inside -/

section Inside

variable {Λ U : Finset (Site (k + 1))} {G : Finset (Cell k → Col)}

theorem height_mono {s s' : Col} (hs : IsColumn s) (hs' : IsColumn s') (h : ∀ z, s z ≤ s' z) :
    height s ≤ height s' := by
  have hf := (finite_support hs).union (finite_support hs')
  have h₁ : height s = ∑ z ∈ hf.toFinset, (s z - flat 0 z) := by
    have e : height s = ∑ᶠ z, (s z - flat 0 z) := rfl
    rw [e]
    exact finsum_eq_sum_of_support_subset _ fun z hz ↦
      Finset.mem_coe.2 (hf.mem_toFinset.2 (Or.inl hz))
  have h₂ : height s' = ∑ z ∈ hf.toFinset, (s' z - flat 0 z) := by
    have e : height s' = ∑ᶠ z, (s' z - flat 0 z) := rfl
    rw [e]
    exact finsum_eq_sum_of_support_subset _ fun z hz ↦
      Finset.mem_coe.2 (hf.mem_toFinset.2 (Or.inr hz))
  rw [h₁, h₂]
  exact Finset.sum_le_sum fun z _ ↦ sub_le_sub_right (h z) _

/-- Where a column is equal to `flat 0`, from the height `z` on away from `0`, the regular column of
the same height is equal to it too. -/
theorem flat_height_eq {s : Col} (hs : IsColumn s) {z : ℤ}
    (h : (0 ≤ z ∧ ∀ y, z ≤ y → s y = flat 0 y) ∨ (z < 0 ∧ ∀ y, y ≤ z → s y = flat 0 y)) :
    s z = flat (height s) z := by
  rcases h with ⟨h₀, h⟩ | ⟨h₀, h⟩
  · have h₁ : height s ≤ height (flat z) := by
      refine height_mono hs (isColumn_flat z) fun y ↦ ?_
      rcases lt_or_ge y z with hy | hy
      · rw [flat_of_lt hy]
        rcases hs.zero_or_one y with h₂ | h₂ <;> omega
      · exact le_of_eq (by rw [h y hy, flat_of_le hy, flat_of_le (h₀.trans hy)])
    rw [height_flat] at h₁
    rw [h z le_rfl, flat_of_le h₀, flat_of_le h₁]
  · have h₁ : height (flat (z + 1)) ≤ height s := by
      refine height_mono (isColumn_flat (z + 1)) hs fun y ↦ ?_
      rcases lt_or_ge y (z + 1) with hy | hy
      · have h₂ : y ≤ z := by omega
        have h₃ : y < 0 := by omega
        exact le_of_eq (by rw [h y h₂, flat_of_lt hy, flat_of_lt h₃])
      · rw [flat_of_le hy]
        rcases hs.zero_or_one y with h₂ | h₂ <;> omega
    rw [height_flat] at h₁
    have h₂ : z < height s := by omega
    rw [h z le_rfl, flat_of_lt h₀, flat_of_lt h₂]

theorem columns_ne (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U) {x : Cell k}
    {z : ℤ} (h : site x z ∈ flips (floorOf U G) G) :
    Frame.columns U x z ≠ flat (height (Frame.columns U x)) z := by
  have P : Facts k := facts_of_two_le hk
  have hs := separate_of_mem hk hU hG
  have hr := irregular_of_mem_flips P hs h
  have h₁ : Rearrange.raised (floorOf U G) (conf G) x z ≠
      Rearrange.leveled (Rearrange.raised (floorOf U G) (conf G)) x z :=
    (Rearrange.mem_changed (isConfig_conf P hs)).1 h
  rw [columns_near hk hU hG (near_of_irregular P (b := conf G) (x := x) hr)]
  exact h₁

/-- The sites that change lie at the same heights as the interface. -/
theorem slab_of_mem_flips (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U) {r : ℝ}
    (hr : InSlab r U) {x : Cell k} {z : ℤ} (h : site x z ∈ flips (floorOf U G) G) :
    -r ≤ (z : ℝ) ∧ (z : ℝ) + 1 ≤ r := by
  by_contra hcon
  have hout : ∀ y : ℤ, ¬ (-r ≤ (y : ℝ) ∧ (y : ℝ) + 1 ≤ r) →
      Frame.columns U x y = flat 0 y := by
    intro y hy
    refine Frame.columns_iff.2 fun h' ↦ hy ?_
    exact hr (Fin.cons y x : Site (k + 1)) h'
  refine columns_ne hk hU hG h (flat_height_eq ((Frame.isConfig_columns U).column x) ?_)
  rcases le_or_gt 0 z with h₀ | h₀
  · refine Or.inl ⟨h₀, fun y hy ↦ hout y fun h' ↦ hcon ?_⟩
    have h₁ : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast h₀
    have h₂ : (z : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
    exact ⟨by linarith [h'.2], by linarith [h'.2]⟩
  · refine Or.inr ⟨h₀, fun y hy ↦ hout y fun h' ↦ hcon ?_⟩
    have h₁ : (z : ℝ) + 1 ≤ 0 := by
      have h₂ : z + 1 ≤ 0 := by omega
      exact_mod_cast h₂
    have h₂ : (y : ℝ) ≤ (z : ℝ) := by exact_mod_cast hy
    exact ⟨by linarith [h'.1], by linarith [h'.1]⟩

/-- Over each cell where something changes there is a site of the interface. -/
theorem exists_mem_of_mem_flips (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U)
    {x : Cell k} {z : ℤ} (h : site x z ∈ flips (floorOf U G) G) : ∃ y : ℤ, site x y ∈ U := by
  by_contra hcon
  have h₁ : Frame.columns U x = flat 0 :=
    funext fun y ↦ Frame.columns_iff.2 fun h' ↦ hcon ⟨y, h'⟩
  have h₂ := columns_ne hk hU hG h
  rw [h₁, height_flat] at h₂
  exact h₂ rfl

theorem mem_cylinder {Q : Finset (Site k)} {H : ℕ} {x : Cell k} {z : ℤ} :
    site x z ∈ cylinder Q H H ↔ (-(H : ℤ) ≤ z ∧ z < (H : ℤ)) ∧ x ∈ Q := by
  unfold cylinder
  constructor
  · intro h
    obtain ⟨⟨z', x'⟩, h₁, e⟩ := Finset.mem_image.1 h
    have h₂ := Finset.mem_product.1 h₁
    have h₃ : -(H : ℤ) ≤ z' ∧ z' < (H : ℤ) := Finset.mem_Ico.1 h₂.1
    have h₄ : x' ∈ Q := h₂.2
    have e₁ : z' = z := congrArg (fun y : Site (k + 1) ↦ y 0) e
    have e₂ : x' = x := congrArg (fun y : Site (k + 1) ↦ (Fin.tail y : Cell k)) e
    rw [e₁] at h₃
    rw [e₂] at h₄
    exact ⟨h₃, h₄⟩
  · rintro ⟨h₁, h₂⟩
    exact Finset.mem_image.2 ⟨(z, x), Finset.mem_product.2 ⟨Finset.mem_Ico.2 h₁, h₂⟩, rfl⟩

variable {Q : Finset (Site k)} {H : ℕ} {r R : ℝ} {D : Finset (Site (k + 1))}

theorem subset_region (hUQ : U ⊆ cylinder Q H H) (hr : InSlab r U) (hD : IsRegion Q H R D)
    (hrR : r ≤ R) : U ⊆ D := by
  intro y hy
  have h := hr y hy
  exact hD.free y (hUQ hy) (by linarith [h.1]) (by linarith [h.2])

/-- The sites that change lie in the region. -/
theorem flips_subset (hk : 2 ≤ k) (hU : U ∈ flatInterfaces (cylinder Q H H)) (hG : G ∈ groupsOf U)
    (hr : InSlab r U) (hD : IsRegion Q H R D) (hrR : r ≤ R) : flips (floorOf U G) G ⊆ D := by
  have hUQ := ((Frame.mem_flatInterfaces hk).1 hU).1
  have hH : InSlab (H : ℝ) U := by
    intro y hy
    obtain ⟨x, z, e⟩ := exists_site y
    rw [e] at hy ⊢
    have h := (mem_cylinder.1 (hUQ hy)).1
    have h₁ : z + 1 ≤ (H : ℤ) := by omega
    have h₂ : -(H : ℝ) ≤ (z : ℝ) := by exact_mod_cast h.1
    have h₃ : (z : ℝ) + 1 ≤ (H : ℝ) := by exact_mod_cast h₁
    exact ⟨h₂, h₃⟩
  intro y hy
  obtain ⟨x, z, e⟩ := exists_site y
  rw [e] at hy ⊢
  obtain ⟨y', hy'⟩ := exists_mem_of_mem_flips hk hU hG hy
  have h₁ := slab_of_mem_flips hk hU hG hH hy
  have h₂ := slab_of_mem_flips hk hU hG hr hy
  have h₃ : -(H : ℤ) ≤ z := by exact_mod_cast h₁.1
  have h₄ : z + 1 ≤ (H : ℤ) := by exact_mod_cast h₁.2
  have h₅ : -R ≤ (z : ℝ) := by linarith [h₂.1]
  have h₆ : (z : ℝ) + 1 ≤ R := by linarith [h₂.2]
  exact hD.free (site x z)
    (mem_cylinder.2 ⟨⟨h₃, by omega⟩, (mem_cylinder.1 (hUQ hy')).2⟩) h₅ h₆

end Inside

/-! ## 5. A configuration contains at most one state with a given label -/

section Unique

/-- Let two finite unions of components of `σ` be such that what remains of `σ` without them agrees
with an interface, except over `C`.  If they have the same plaquettes between sites over `C`, they
are equal. -/
theorem eq_of_isolated (hk : 1 ≤ k) {C : Set (Site k)} {σ : Site (k + 1) → ZMod 2}
    {V₁ V₂ : Finset (Site (k + 1))} (h₁ : Isolated (bd σ) (bdry V₁))
    (h₂ : Isolated (bd σ) (bdry V₂))
    (hm₁ : ∃ s t θ, Stack.Moved C ∅ s t θ ∧ NoBubble (bd (Stack.stack s)) ∧
      spins σ V₁ = Stack.stack t)
    (hm₂ : ∃ s t θ, Stack.Moved C ∅ s t θ ∧ NoBubble (bd (Stack.stack s)) ∧
      spins σ V₂ = Stack.stack t)
    (hC : ∀ b, Pieces.Inside C b → (b ∈ bdry V₁ ↔ b ∈ bdry V₂)) : V₁ = V₂ := by
  have hd : 2 ≤ k + 1 := by omega
  have key : ∀ V W : Finset (Site (k + 1)), Isolated (bd σ) (bdry V) → Isolated (bd σ) (bdry W) →
      (∃ s t θ, Stack.Moved C ∅ s t θ ∧ NoBubble (bd (Stack.stack s)) ∧
        spins σ W = Stack.stack t) →
      (∀ b, Pieces.Inside C b → b ∈ bdry V → b ∈ bdry W) → bdry V ⊆ bdry W := by
    intro V W hV hW hm hVW
    by_contra hns
    obtain ⟨a₀, ha₀, ha₀'⟩ := Finset.not_subset.1 hns
    have hA : Isolated (bd σ) (bdry V \ bdry W) := by
      intro a ha
      have ha' := Finset.mem_sdiff.1 ha
      refine ⟨(hV a ha'.1).1, fun b hb hbA ↦ ?_⟩
      by_contra hb₀
      have hb₁ : b ∈ bdry V := by
        by_contra h
        exact hb₀ ((hV a ha'.1).2 b hb h)
      have hb₂ : b ∈ bdry W := by
        by_contra h
        exact hbA (Finset.mem_sdiff.2 ⟨hb₁, h⟩)
      exact (hV a ha'.1).1 ((hW b hb₂).2 a (Contours.near_symm a b hb) ha'.2)
    obtain ⟨V₀, hV₀⟩ := Contours.exists_filling hd
      (Contours.closed_isolated (Contours.closed_bd σ) hA)
    obtain ⟨p, _, q, _, _, _, hp, _⟩ := Pieces.exists_pair hk (V₀ := V₀) hW hm
      (by rw [hV₀]; exact hA)
      (by rw [hV₀]; exact ⟨a₀, Finset.mem_sdiff.2 ⟨ha₀, ha₀'⟩⟩)
      (fun b hb ↦ by rw [hV₀] at hb; exact (Finset.mem_sdiff.1 hb).2)
      (fun b hb ho ↦ by
        rw [hV₀] at hb
        have h := Finset.mem_sdiff.1 hb
        exact h.2 (hVW b ho h.1))
    obtain ⟨y, _, hy⟩ := hp
    exact absurd hy (Set.notMem_empty _)
  exact Contours.bdry_injective (by omega)
    ((key V₁ V₂ h₁ h₂ hm₂ fun b ho ↦ (hC b ho).1).antisymm
      (key V₂ V₁ h₂ h₁ hm₁ fun b ho ↦ (hC b ho).2))

theorem stack_up (f : Site (k + 1) → ZMod 2) : Stack.stack (fun v z ↦ f (Stack.up v z)) = f :=
  funext fun x ↦ congrArg f (Stack.up_tail x)

/-- A state in the middle of the path agrees with the interface, except near the group. -/
theorem exists_moved (hk : 2 ≤ k) {Λ U B : Finset (Site (k + 1))} {G : Finset (Cell k → Col)}
    {t : ℤ} (hU : U ∈ flatInterfaces Λ) (hs : Separate G) (hB : B ⊆ flips t G) :
    ∃ s t' θ, Stack.Moved (near (bad (conf G))) ∅ s t' θ ∧ NoBubble (bd (Stack.stack s)) ∧
      spins (ground k) (symmDiff U B) = Stack.stack t' := by
  have P : Facts k := facts_of_two_le hk
  refine ⟨fun v z ↦ spins (ground k) U (Stack.up v z),
    fun v z ↦ spins (ground k) (symmDiff U B) (Stack.up v z), fun _ z ↦ z,
    ⟨⟨0, fun v z ↦ ?_⟩, fun v y ↦ Or.inl ⟨y, rfl⟩, fun u ↦ ?_⟩, ?_, (stack_up _).symm⟩
  · exact (show |z - z| = 0 by rw [sub_self, abs_zero]).le
  · by_cases hirr : ∃ v, Stack.Around u v ∧ ¬ Regular (conf G v)
    · obtain ⟨v, hv, hr⟩ := hirr
      refine Or.inl fun w hw ↦ ?_
      have h₁ : (fun j ↦ u j + 1 : Cell k) ∈ vset (bad (conf G)) := by
        refine ⟨Piece.cell v, hr, fun j ↦ ?_⟩
        have h := hv j
        have h' : v j ≤ u j + 1 ∧ u j + 1 ≤ v j + 1 := by omega
        exact h'
      refine ⟨_, h₁, fun j ↦ ?_⟩
      have h := hw j
      have h' : w j ≤ u j + 1 ∧ u j + 1 ≤ w j + 1 := by omega
      exact h'
    · refine Or.inr ⟨fun v hv z ↦ ?_, 0, Or.inl fun v _ z ↦ (add_zero z).symm⟩
      have h₁ : Stack.up v z ∉ B := fun h ↦ by
        have h₂ : site v z ∈ flips t G := hB h
        exact hirr ⟨v, hv, irregular_of_mem_flips P hs h₂⟩
      change ground k (Stack.up v z) + ind U (Stack.up v z) =
        ground k (Stack.up v z) + ind (symmDiff U B) (Stack.up v z)
      rw [Contours.ind_symmDiff, Contours.ind_of_notMem h₁, add_zero]
  · rw [stack_up (spins (ground k) U)]
    unfold flatInterfaces at hU
    exact (Finset.mem_filter.1 hU).2

variable {Λ U U' V B : Finset (Site (k + 1))} {G : Finset (Cell k → Col)}

/-- **A configuration contains at most one of the states with a given label.**  Near the group
the state is known from the label.  Elsewhere it is equal to an interface, and an interface has no
finite pieces. -/
theorem eq_of_carries (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) (hU' : U' ∈ flatInterfaces Λ)
    (hG : G ∈ groupsOf U) (hG' : G ∈ groupsOf U') (ht : floorOf U G = floorOf U' G)
    (hB : B ⊆ flips (floorOf U G) G) (h : Carries (ground k) V (symmDiff U B))
    (h' : Carries (ground k) V (symmDiff U' B)) : symmDiff U B = symmDiff U' B := by
  have hd : 2 ≤ k + 1 := by omega
  have hs := separate_of_mem hk hU hG
  -- what has to be added to a state in order to get the configuration
  have h₁ : ∀ S : Finset (Site (k + 1)), Carries (ground k) V S →
      Isolated (bd (spins (ground k) V)) (bdry (symmDiff S V)) := by
    intro S hS
    have e : spins (spins (ground k) S) (symmDiff S V) = spins (ground k) V := by
      rw [Contours.spins_spins, symmDiff_symmDiff_cancel_left]
    rw [← e]
    exact (Contours.far_iff hd).1 hS
  have h₂ : ∀ S : Finset (Site (k + 1)),
      spins (spins (ground k) V) (symmDiff S V) = spins (ground k) S := by
    intro S
    rw [Contours.spins_spins, symmDiff_comm S V, symmDiff_symmDiff_cancel_left]
  -- the two interfaces agree near the group
  have h₃ : ∀ y : Site (k + 1), (Fin.tail y : Cell k) ∈ near (bad (conf G)) →
      ind U y = ind U' y := by
    intro y hy
    have e₁ : Frame.columns U (Fin.tail y) = Frame.columns U' (Fin.tail y) := by
      rw [columns_near hk hU hG hy, columns_near hk hU' hG' hy, ht]
    have e₂ : (Fin.cons (y 0) (Fin.tail y) : Site (k + 1)) = y := Fin.cons_self_tail y
    have h₄ : Frame.columns U (Fin.tail y) (y 0) = flat 0 (y 0) ↔ y ∉ U :=
      Frame.columns_iff.trans (iff_of_eq (congrArg (fun w ↦ w ∉ U) e₂))
    have h₅ : Frame.columns U' (Fin.tail y) (y 0) = flat 0 (y 0) ↔ y ∉ U' :=
      Frame.columns_iff.trans (iff_of_eq (congrArg (fun w ↦ w ∉ U') e₂))
    rw [e₁] at h₄
    have h₆ : y ∈ U ↔ y ∈ U' := not_iff_not.1 (h₄.symm.trans h₅)
    by_cases hyU : y ∈ U
    · rw [Contours.ind_of_mem hyU, Contours.ind_of_mem (h₆.1 hyU)]
    · rw [Contours.ind_of_notMem hyU, Contours.ind_of_notMem fun h ↦ hyU (h₆.2 h)]
  have h₄ : ∀ b, Pieces.Inside (near (bad (conf G))) b →
      (b ∈ bdry (symmDiff (symmDiff U B) V) ↔ b ∈ bdry (symmDiff (symmDiff U' B) V)) := by
    intro b hb
    have e : bd (ind (symmDiff (symmDiff U B) V)) b =
        bd (ind (symmDiff (symmDiff U' B) V)) b := by
      refine Pieces.bd_congr fun y' hy' ↦ ?_
      rw [Contours.ind_symmDiff, Contours.ind_symmDiff, Contours.ind_symmDiff,
        Contours.ind_symmDiff, h₃ y' (hb y' hy')]
    rw [Contours.mem_bdry, Contours.mem_bdry, e]
  have h₅ : symmDiff (symmDiff U B) V = symmDiff (symmDiff U' B) V := by
    refine eq_of_isolated (by omega) (h₁ _ h) (h₁ _ h') ?_ ?_ h₄
    · rw [h₂]
      exact exists_moved hk hU hs hB
    · rw [h₂]
      exact exists_moved hk hU' hs hB
  exact symmDiff_left_injective V h₅

end Unique

/-! ## 6. The number of groups over a cell -/

section Count

/-- **The number of groups at a given place.**  At most `(M + 1) * exp (c * M)` groups with excess
at most `M` have the cell `x` near their bad pieces. -/
theorem exists_card_groups_over_le (hk : 2 ≤ k) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (M : ℕ) (x : Cell k)
    (𝒢 : Finset (Finset (Cell k → Col))),
      (∀ G ∈ 𝒢, IsStd plaqs (root k) G ∧ Separate G ∧ (∀ b ∈ G, IsStandard b ∧ IsInterface b) ∧
        groupExcess G ≤ M ∧ x ∈ near (bad (conf G))) →
      (𝒢.card : ℝ) ≤ (M + 1) * Real.exp (c * M) := by
  have P : Facts k := facts_of_two_le hk
  obtain ⟨c, hc⟩ := Groups.exists_card_groups_le hk
  refine ⟨max c 0, le_max_right _ _, fun M x 𝒢 h ↦ ?_⟩
  have h₀ : ∀ G ∈ 𝒢, 0 ≤ groupExcess G := by
    intro G hG
    have h₁ := two_mul_size_conf_le P (h G hG).2.1
    omega
  have h₂ : ∀ G ∈ 𝒢, (groupExcess G).toNat < M + 1 := by
    intro G hG
    have h₃ := (h G hG).2.2.2.1
    omega
  have h₁ : 𝒢.card = ∑ m ∈ Finset.range (M + 1),
      (𝒢.filter fun G ↦ (groupExcess G).toNat = m).card :=
    Finset.card_eq_sum_card_fiberwise fun G hG ↦
      Finset.mem_coe.2 (Finset.mem_range.2 (h₂ G (Finset.mem_coe.1 hG)))
  have h₃ : ∀ m ∈ Finset.range (M + 1),
      ((𝒢.filter fun G ↦ (groupExcess G).toNat = m).card : ℝ) ≤ Real.exp (max c 0 * M) := by
    intro m hm
    have hm' : m ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have hmM : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.2 hm'
    refine (hc x m _ fun G hG ↦ ?_).trans (Real.exp_le_exp.2 ?_)
    · obtain ⟨hG₁, hG₂⟩ := Finset.mem_filter.1 hG
      obtain ⟨h₄, h₅, h₆, -, h₇⟩ := h G hG₁
      obtain ⟨b, hb, hx⟩ := (mem_near_conf P h₅).1 h₇
      have h₈ : groupExcess G = m := by
        have h₉ := h₀ G hG₁
        omega
      exact ⟨h₄, h₆, h₈, Groups.subset_fat hb ((Groups.mem_support (h₅.1 b hb).config).2 hx)⟩
    · exact (mul_le_mul_of_nonneg_right (le_max_left c 0) (Nat.cast_nonneg m)).trans
        (mul_le_mul_of_nonneg_left hmM (le_max_right c 0))
  rw [h₁, Nat.cast_sum]
  refine (Finset.sum_le_sum h₃).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem number_le {c : ℝ} (hc : 0 ≤ c) {M K : ℕ}
    (hK : Real.exp ((c + 13) * ((M : ℝ) + 1)) ≤ K) :
    1 ≤ K ∧ (3 * M) ^ 2 ≤ K ∧
      ((M : ℝ) + 1) * Real.exp (c * M) * ((3 * (M : ℝ)) ^ 2 * (3 * (M : ℝ)) ^ 2) ≤ K := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = M := ⟨_, rfl⟩
  have hm₀ : 0 ≤ m := by
    rw [hm]
    exact Nat.cast_nonneg M
  rw [← hm] at hK ⊢
  have hcm : 0 ≤ c * m := mul_nonneg hc hm₀
  have h₁ : (3 * m) ^ 2 ≤ Real.exp (6 * m) := by
    have h₂ : 3 * m ≤ Real.exp (3 * m) := by linarith [Real.add_one_le_exp (3 * m)]
    refine (pow_le_pow_left₀ (by linarith) h₂ 2).trans (le_of_eq ?_)
    rw [sq, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have h₂ : m + 1 ≤ Real.exp m := Real.add_one_le_exp m
  refine ⟨Nat.one_le_cast.1 ((Real.one_le_exp ?_).trans hK), (Nat.cast_le (α := ℝ)).1 ?_, ?_⟩
  · exact mul_nonneg (by linarith) (by linarith)
  · rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, ← hm]
    refine (h₁.trans (Real.exp_le_exp.2 ?_)).trans hK
    linarith
  · refine le_trans ?_ hK
    calc (m + 1) * Real.exp (c * m) * ((3 * m) ^ 2 * (3 * m) ^ 2)
        ≤ Real.exp m * Real.exp (c * m) * (Real.exp (6 * m) * Real.exp (6 * m)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le)
            (mul_le_mul h₁ h₁ (sq_nonneg _) (Real.exp_pos _).le)
            (mul_nonneg (sq_nonneg _) (sq_nonneg _))
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = Real.exp (m + c * m + (6 * m + 6 * m)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add]
      _ ≤ Real.exp ((c + 13) * (m + 1)) := Real.exp_le_exp.2 (by linarith)

end Count

/-! ## 7. The conditions on the paths -/

section Labels

variable {Λ : Finset (Site (k + 1))} {T : Finset (Finset (Site (k + 1)))} {M : ℕ}

theorem mem_capped {U : Finset (Site (k + 1))} : U ∈ capped M Λ ↔
    U ∈ flatInterfaces Λ ∧ ∀ G ∈ groupsOf U, groupExcess G ≤ M := by
  unfold capped
  exact Finset.mem_filter

/-- `Finset.mem_filter`, with the decision procedure that occurs in the statement. -/
private theorem mem_filter_of {α : Type*} {p : α → Prop} {h : DecidablePred p} {s : Finset α}
    {x : α} : x ∈ Finset.filter p s ↔ x ∈ s ∧ p x :=
  Finset.mem_filter

/-- `Finset.mem_image`, with the decision procedure that occurs in the statement. -/
private theorem mem_image_of {α γ : Type*} {h : DecidableEq γ} {f : α → γ} {s : Finset α}
    {y : γ} : y ∈ Finset.image f s ↔ ∃ x ∈ s, f x = y :=
  Finset.mem_image

private theorem site_height (x : Cell k) (z : ℤ) : site x z 0 = z :=
  Fin.cons_zero (α := fun _ ↦ ℤ) z x

/-- What is known of the label of a step in which the site `y` changes. -/
private theorem label_facts (hk : 2 ≤ k) (hT : T ⊆ capped M Λ) {i : Pairs k}
    (hi : i ∈ T.sigma groupsOf) {j : ℕ} (hj : j < steps i) {y : Site (k + 1)}
    (hy : flipped i j = y) :
    (i.1 ∈ T ∧ i.2 ∈ groupsOf i.1) ∧ (Fin.tail y : Cell k) ∈ near (bad (conf i.2)) ∧
      site (Fin.tail y) (y 0 - floorOf i.1 i.2) ∈ flips 0 i.2 ∧ j < (3 * M) ^ 2 := by
  have P : Facts k := facts_of_two_le hk
  obtain ⟨hU, hG⟩ := Finset.mem_sigma.1 hi
  have hc := mem_capped.1 (hT hU)
  have hs : Separate i.2 := separate_of_mem hk hc.1 hG
  have h₁ : y ∈ flips (floorOf i.1 i.2) i.2 := by
    rw [← hy]
    exact flipped_mem hj
  have e : site (Fin.tail y) (y 0) = y := Fin.cons_self_tail y
  have h₂ : site (Fin.tail y) (y 0) ∈ flips (floorOf i.1 i.2) i.2 := by
    rw [e]
    exact h₁
  have h₃ : j < (flips (floorOf i.1 i.2) i.2).card := hj
  exact ⟨⟨hU, hG⟩, near_of_irregular P (b := conf i.2) (x := Fin.tail y)
    (irregular_of_mem_flips P hs h₂), (mem_flips_iff P hs).1 h₂,
    lt_of_lt_of_le h₃ (card_flips_le hk hs (hc.2 _ hG) _)⟩

/-- The number of the labels with a given group. -/
private theorem card_labels_of_group_le (y : Site (k + 1)) (G : Finset (Cell k → Col)) {N n : ℕ}
    (hN : (flips 0 G).card ≤ N) (L : Finset (Finset (Cell k → Col) × ℤ × ℕ))
    (hL : ∀ l ∈ L, l.1 = G ∧ site (Fin.tail y) (y 0 - l.2.1) ∈ flips 0 G ∧ l.2.2 < n) :
    L.card ≤ N * n := by
  have h₁ : L.card ≤ (flips 0 G ×ˢ Finset.range n).card := by
    refine Finset.card_le_card_of_injOn
      (fun l ↦ (site (Fin.tail y) (y 0 - l.2.1), l.2.2)) (fun l hl ↦ ?_)
      fun l hl l' hl' e ↦ ?_
    · obtain ⟨-, h₂, h₃⟩ := hL l (Finset.mem_coe.1 hl)
      have h₄ : (site (Fin.tail y) (y 0 - l.2.1), l.2.2) ∈ flips 0 G ×ˢ Finset.range n :=
        Finset.mem_product.2 ⟨h₂, Finset.mem_range.2 h₃⟩
      exact Finset.mem_coe.2 h₄
    · have e₀ : l.1 = l'.1 :=
        (hL l (Finset.mem_coe.1 hl)).1.trans (hL l' (Finset.mem_coe.1 hl')).1.symm
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      have e₃ : site (Fin.tail y) (y 0 - l.2.1) 0 = site (Fin.tail y) (y 0 - l'.2.1) 0 :=
        congrFun e₁ 0
      rw [site_height, site_height] at e₃
      have e₄ : l.2.1 = l'.2.1 := by omega
      exact Prod.ext e₀ (Prod.ext e₄ e₂)
  refine h₁.trans ?_
  rw [Finset.card_product, Finset.card_range]
  exact Nat.mul_le_mul_right n hN

/-- The number of the labels that belong to the steps in which the site `y` changes. -/
theorem card_labels_le (hk : 2 ≤ k) (hT : T ⊆ capped M Λ) (y : Site (k + 1))
    {𝒢 : Finset (Finset (Cell k → Col))}
    (h𝒢 : 𝒢 = (T.biUnion groupsOf).filter fun G ↦ (Fin.tail y : Cell k) ∈ near (bad (conf G)))
    (L : Finset (Finset (Cell k → Col) × ℤ × ℕ))
    (hL : ∀ l ∈ L, ∃ i ∈ T.sigma groupsOf, ∃ j < steps i, flipped i j = y ∧ label i j = l) :
    L.card ≤ 𝒢.card * ((3 * M) ^ 2 * (3 * M) ^ 2) := by
  have hmem : ∀ G ∈ 𝒢, (flips 0 G).card ≤ (3 * M) ^ 2 := by
    intro G hG
    rw [h𝒢] at hG
    obtain ⟨U, hU, hGU⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hG).1
    have h := mem_capped.1 (hT hU)
    exact card_flips_le hk (separate_of_mem hk h.1 hGU) (h.2 G hGU) 0
  have hfacts : ∀ l ∈ L, l.1 ∈ 𝒢 ∧ site (Fin.tail y) (y 0 - l.2.1) ∈ flips 0 l.1 ∧
      l.2.2 < (3 * M) ^ 2 := by
    intro l hl
    obtain ⟨i, hi, j, hj, hy, e⟩ := hL l hl
    obtain ⟨⟨hU, hG⟩, h₁, h₂, h₃⟩ := label_facts hk hT hi hj hy
    have h₄ : i.2 ∈ 𝒢 := by
      rw [h𝒢]
      exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨i.1, hU, hG⟩, h₁⟩
    have e' : l = (i.2, floorOf i.1 i.2, j) := e.symm
    rw [e']
    exact ⟨h₄, h₂, h₃⟩
  refine (Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst) (s := L) (t := 𝒢)
    (fun l hl ↦ (hfacts l hl).1) ((3 * M) ^ 2 * (3 * M) ^ 2) fun G hG ↦ ?_).trans
      (le_of_eq (Nat.mul_comm _ _))
  refine card_labels_of_group_le y G (hmem G hG) _ fun l hl ↦ ?_
  obtain ⟨hl₁, hl₂⟩ := mem_filter_of.1 hl
  obtain ⟨-, h₂, h₃⟩ := hfacts l hl₁
  have e : l.1 = G := hl₂
  rw [e] at h₂
  exact ⟨e, h₂, h₃⟩

/-- **The paths satisfy the conditions of `Bubbles.Labelled`.**  Let the groups of the interfaces in
`T` have excess at most `M`, and let these interfaces stay in the slab in which all spins of `D` are
free.  Then it is enough that `K` is at least `exp (c * (M + 1))`, where `c` depends only on the
dimension, and that the masses of the states on the way are at least `1 / K` times the mass at the
beginning. -/
theorem exists_labelled (hk : 2 ≤ k) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (β : ℝ) (Q : Finset (Site k))
    (H M K : ℕ) (r R : ℝ) (D : Finset (Site (k + 1))) (T : Finset (Finset (Site (k + 1)))),
    T ⊆ capped M (cylinder Q H H) → (∀ U ∈ T, InSlab r U) → IsRegion Q H R D → r ≤ R →
    Real.exp (c * ((M : ℝ) + 1)) ≤ K →
    (∀ i ∈ T.sigma groupsOf, ∀ j ≤ steps i,
      massOf β (ground k) D i.1 ≤ K * massOf β (ground k) D (path i j)) →
    Labelled β (ground k) D (T.sigma groupsOf) K steps path flipped label := by
  obtain ⟨c, hc, hcount⟩ := exists_card_groups_over_le hk
  refine ⟨c + 13, by linarith, fun β Q H M K r R D T hT hslab hD hrR hK hmass ↦ ?_⟩
  obtain ⟨hK₁, hK₂, hK₃⟩ := number_le hc hK
  -- what is known of an interface in `T` and one of its groups
  have hpair : ∀ i ∈ T.sigma groupsOf, i.1 ∈ flatInterfaces (cylinder Q H H) ∧
      i.2 ∈ groupsOf i.1 ∧ groupExcess i.2 ≤ M ∧ i.1 ⊆ D ∧
        flips (floorOf i.1 i.2) i.2 ⊆ D := by
    intro i hi
    obtain ⟨hU, hG⟩ := Finset.mem_sigma.1 hi
    have h := mem_capped.1 (hT hU)
    have hUQ := ((Frame.mem_flatInterfaces hk).1 h.1).1
    exact ⟨h.1, hG, h.2 _ hG, subset_region hUQ (hslab _ hU) hD hrR,
      flips_subset hk h.1 hG (hslab _ hU) hD hrR⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the lengths
    intro i hi
    obtain ⟨hU, hG, hM, -, -⟩ := hpair i hi
    exact (card_flips_le hk (separate_of_mem hk hU hG) hM _).trans hK₂
  · -- the states lie in the region
    intro i hi j hj
    obtain ⟨-, -, -, hUD, hVD⟩ := hpair i hi
    exact Bubbles.symmDiff_subset hUD ((Rearrange.beginning_subset hj).trans hVD)
  · -- one site in each step
    intro i hi j hj
    exact Or.inr ⟨(hpair i hi).2.2.2.2 (flipped_mem hj), path_succ hj⟩
  · -- the masses
    intro i hi j hj
    rw [path_zero]
    exact hmass i hi j hj
  · -- the label and the state determine the step
    intro r' _ l V
    refine (Finset.card_le_one.2 fun q hq q' hq' ↦ ?_).trans hK₁
    obtain ⟨-, hl, hV⟩ := mem_filter_of.1 hq
    obtain ⟨-, hl', hV'⟩ := mem_filter_of.1 hq'
    obtain ⟨⟨U, G⟩, j⟩ := q
    obtain ⟨⟨U', G'⟩, j'⟩ := q'
    have e : label ⟨U, G⟩ j = label ⟨U', G'⟩ j' := hl.trans hl'.symm
    have e₁ : G = G' := congrArg Prod.fst e
    have e₂ : floorOf U G = floorOf U' G' := congrArg (fun l ↦ l.2.1) e
    have e₃ : j = j' := congrArg (fun l ↦ l.2.2) e
    have h : symmDiff U (beginning (flips (floorOf U G) G) (j + r')) =
        symmDiff U' (beginning (flips (floorOf U' G') G') (j' + r')) := hV.trans hV'.symm
    rw [← e₂, ← e₁, ← e₃] at h
    have e₄ : U = U' := symmDiff_left_injective _ h
    rw [e₁, e₃, e₄]
  · -- the number of the labels
    intro y _
    obtain ⟨𝒢, h𝒢⟩ : ∃ 𝒢 : Finset (Finset (Cell k → Col)), 𝒢 =
        (T.biUnion groupsOf).filter fun G ↦ (Fin.tail y : Cell k) ∈ near (bad (conf G)) :=
      ⟨_, rfl⟩
    have h₁ : (𝒢.card : ℝ) ≤ ((M : ℝ) + 1) * Real.exp (c * M) := by
      refine hcount M (Fin.tail y) 𝒢 fun G hG ↦ ?_
      rw [h𝒢] at hG
      obtain ⟨hG₁, hG₂⟩ := Finset.mem_filter.1 hG
      obtain ⟨U, hU, hGU⟩ := Finset.mem_biUnion.1 hG₁
      have h := mem_capped.1 (hT hU)
      have hg := Frame.mem_groupsOf.1 hGU
      exact ⟨hg.isStd (Groups.one_le_root hk), separate_of_mem hk h.1 hGU,
        fun b hb ↦ (Frame.walls_of_interface hk h.1).2.2 b (hg.subset hb), h.2 G hGU, hG₂⟩
    refine (card_labels_le hk hT y h𝒢 _ fun l hl ↦ ?_).trans ((Nat.cast_le (α := ℝ)).1 ?_)
    · obtain ⟨q, hq, e⟩ := mem_image_of.1 hl
      obtain ⟨hq₁, -, hq₂⟩ := mem_filter_of.1 hq
      obtain ⟨hq₃, hq₄⟩ := Bubbles.mem_steps.1 hq₁
      exact ⟨q.1, hq₃, q.2, hq₄, hq₂, e⟩
    · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
      exact (mul_le_mul_of_nonneg_right h₁
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans hK₃
  · -- a configuration contains at most one state with a given label
    intro r' hr' V _ l
    refine (Finset.card_le_one.2 fun S hS S' hS' ↦ ?_).trans hK₁
    obtain ⟨q, hq, e⟩ := mem_image_of.1 hS
    obtain ⟨q', hq', e'⟩ := mem_image_of.1 hS'
    obtain ⟨hq₁, hl, hV⟩ := mem_filter_of.1 hq
    obtain ⟨hq₁', hl', hV'⟩ := mem_filter_of.1 hq'
    obtain ⟨⟨U, G⟩, j⟩ := q
    obtain ⟨⟨U', G'⟩, j'⟩ := q'
    obtain ⟨hi, hj⟩ := Bubbles.mem_steps.1 hq₁
    obtain ⟨hi', -⟩ := Bubbles.mem_steps.1 hq₁'
    obtain ⟨hU, hG, -⟩ := hpair ⟨U, G⟩ hi
    obtain ⟨hU', hG', -⟩ := hpair ⟨U', G'⟩ hi'
    have e₀ : label ⟨U, G⟩ j = label ⟨U', G'⟩ j' := hl.trans hl'.symm
    have e₁ : G = G' := congrArg Prod.fst e₀
    have e₂ : floorOf U G = floorOf U' G' := congrArg (fun l ↦ l.2.1) e₀
    have e₃ : j = j' := congrArg (fun l ↦ l.2.2) e₀
    have hG₁ : G ∈ groupsOf U' := by
      rw [e₁]
      exact hG'
    have e₄ : floorOf U G = floorOf U' G := by rw [e₂, e₁]
    have hj' : j + r' ≤ (flips (floorOf U G) G).card := by
      have h : j < (flips (floorOf U G) G).card := hj
      omega
    have hS₁ : symmDiff U (beginning (flips (floorOf U G) G) (j + r')) = S := e
    have hS₂ : symmDiff U' (beginning (flips (floorOf U G) G) (j + r')) = S' := by
      rw [e₂, e₁, e₃]
      exact e'
    have hV₁ : Carries (ground k) V S := by
      rw [← hS₁]
      exact hV
    have hV₂ : Carries (ground k) V S' := by
      rw [← e']
      exact hV'
    rw [← hS₁] at hV₁ ⊢
    rw [← hS₂] at hV₂ ⊢
    exact eq_of_carries hk hU hU' hG hG₁ e₄ (Rearrange.beginning_subset hj') hV₁ hV₂

end Labels

end ColdIsing.RearrangePaths
