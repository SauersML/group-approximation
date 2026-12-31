/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Ising.RearrangePaths
public import ColdIsingBox.Ising.GroupSetting
public import ColdIsingBox.Ising.SweepMass

/-!
# What is known of a state on the way of removing a group

The stepped boundary condition is treated by carrying the flat paths over.  Here is recorded, for
each state on the way, all that is needed for this:

* `Trace`: the state agrees with the interface away from the cells that the group covers, and it
  arises from it by two vertical shifts with few new plaquettes.  This gives the loss of
  probability.
* `Known`: the state arises from the interface by moving the sites inside their columns, its columns
  over `C` are known from the label, and it has few plaquettes over `C` and `K`.  This gives the
  number of the states with a given label inside a configuration.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Removal

open Walls (Cell Col Piece Facts Regular bad near shift facts_of_two_le)
open Walls.Compose (height_flat near_of_irregular)
open Groups (Separate conf)
open Contours (Site Bond bd spins cost ind)
open Frame (ground columns wallsOf groupsOf groupExcess remove flatInterfaces)
open GroupSetting (signs rise nearCells covered irregular)
open Stack (stack up)
open Slide (Label raised slice Good)
open Compare (Shifted)

variable {m : ℕ} {U W : Finset (Site (m + 1 + 1))} {G : Finset (Cell (m + 1) → Col)}
  {D Λ : Finset (Site (m + 1 + 1))} {r M N : ℕ} {𝒥 : Finset (Finset (Cell (m + 1)))}

/-- A state `W` on the way from `U`, when the group `G` is removed. -/
structure Trace (r M N : ℕ) (𝒥 : Finset (Finset (Cell (m + 1)))) (D U : Finset (Site (m + 1 + 1)))
    (G : Finset (Cell (m + 1) → Col)) (W : Finset (Site (m + 1 + 1))) : Prop where
  away : ∀ y : Site (m + 1 + 1), Fin.tail y ∉ covered G → (y ∈ W ↔ y ∈ U)
  data : ∃ (J I : Finset (Cell (m + 1))) (W₀ : Finset (Site (m + 1 + 1)))
    (h : Site (m + 1) → ℤ), I ∈ 𝒥 ∧ J ⊆ I ∧ I.card ≤ r + 1 ∧ J ⊆ covered G ∧ W₀ ⊆ D ∧
      (∀ y : Site (m + 1 + 1), Fin.tail y ∉ covered G → (y ∈ W₀ ↔ y ∈ U)) ∧
      Shifted (↑(SweepPaths.nearby (nearCells G ∪ J) 1)) 0 (spins (ground (m + 1)) U)
        (spins (ground (m + 1)) W₀) ∧
      cost (ground (m + 1)) D W₀ ≤ cost (ground (m + 1)) D U + 6 * M ∧
      Shifted (↑(SweepPaths.nearby (nearCells G ∪ J) 1)) h (spins (ground (m + 1)) W₀)
        (spins (ground (m + 1)) W) ∧
      (∀ v, |h v| ≤ 2 * (M : ℤ) + 1) ∧
      cost (ground (m + 1)) D W ≤ cost (ground (m + 1)) D W₀ + 2 * (m + 1) * N

/-- What the label of a step tells of a state `W` of this step. -/
structure Known (C K : Set (Site (m + 1))) (τ : Site (m + 1) → ℤ → ZMod 2) (N : ℕ)
    (U : Finset (Site (m + 1 + 1))) (G : Finset (Cell (m + 1) → Col))
    (W : Finset (Site (m + 1 + 1))) : Prop where
  moved : ∃ θ, Stack.Moved C K (fun v z ↦ spins (ground (m + 1)) U (up v z))
    (fun v z ↦ spins (ground (m + 1)) W (up v z)) θ
  near : ∀ x ∈ C ∪ K, ∃ w, (w ∈ nearCells G ∨ w ∈ covered G) ∧ ∀ j, |x j - w j| ≤ 1
  known : ∀ x ∈ C, ∀ z, spins (ground (m + 1)) W (up x z) = τ x z
  few : K.Nonempty → ∀ A : Finset (Bond (m + 1 + 1)),
    (∀ p ∈ A, Pieces.Over (C ∪ K) p ∧ bd (spins (ground (m + 1)) W) p ≠ 0) → A.card ≤ N

/-! ## 1. The first part of the path -/

/-- On the first part of the path nothing changes away from the cells near the group. -/
theorem shifted_path {k : ℕ} {Λ U : Finset (Site (k + 1))} {G : Finset (Cell k → Col)}
    (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U) {j : ℕ}
    (hj : j ≤ RearrangePaths.steps ⟨U, G⟩) (J : Finset (Site k)) :
    Shifted (↑(SweepPaths.nearby (nearCells G ∪ J) 1)) 0 (spins (ground k) U)
      (spins (ground k) (RearrangePaths.path ⟨U, G⟩ j)) := by
  have P : Walls.Facts k := facts_of_two_le hk
  have hs := RearrangePaths.separate_of_mem hk hU hG
  refine ⟨fun _ _ _ _ ↦ rfl, fun u hu x hx ↦ ?_⟩
  have h₁ : (Fin.tail x : Site k) ∉ nearCells G := by
    intro h
    refine hu (Finset.mem_coe.2 (SweepPaths.mem_nearby.2
      ⟨Fin.tail x, Finset.mem_union_left _ h, fun i ↦ ?_⟩))
    rw [abs_sub_comm]
    exact hx i
  have h₂ : Regular (Groups.conf G (Fin.tail x)) := by
    by_contra h
    exact h₁ ((GroupSetting.mem_nearCells hs).2 ((RearrangePaths.mem_near_conf P hs).1
      (near_of_irregular P (b := Groups.conf G) (x := Fin.tail x) h)))
  have h₃ : x ∈ RearrangePaths.path ⟨U, G⟩ j ↔ x ∈ U := by
    have h := RearrangePaths.mem_path_iff hk hU hG hj h₂ (x 0)
    have e : Columns.site (Fin.tail x) (x 0) = x := Fin.cons_self_tail x
    rwa [e] at h
  have e₀ : x + (Pi.single 0 ((0 : Site k → ℤ) u) : Site (k + 1)) = x := by
    rw [Pi.zero_apply, Pi.single_zero, add_zero]
  rw [e₀]
  change ground k x + ind (RearrangePaths.path ⟨U, G⟩ j) x = ground k x + ind U x
  by_cases hx' : x ∈ U
  · rw [Contours.ind_of_mem hx', Contours.ind_of_mem (h₃.2 hx')]
  · rw [Contours.ind_of_notMem hx', Contours.ind_of_notMem fun h ↦ hx' (h₃.1 h)]


/-- The cells of the first part of the paths with a known column. -/
noncomputable def firstC (l : Finset (Cell (m + 1) → Col) × ℤ × ℕ) : Set (Site (m + 1)) :=
  near (bad (conf l.1))

/-- The columns over these cells. -/
noncomputable def firstτ (l : Finset (Cell (m + 1) → Col) × ℤ × ℕ) (b : Bool) (x : Site (m + 1))
    (z : ℤ) : ZMod 2 :=
  ((shift l.2.1 (conf l.1 x) z : ℤ) : ZMod 2) +
    ind (Rearrange.beginning (RearrangePaths.flips l.2.1 l.1) (l.2.2 + b.toNat)) (up x z)

theorem path_away (hk : 2 ≤ m + 1) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U) {j : ℕ}
    (hj : j ≤ RearrangePaths.steps ⟨U, G⟩) (y : Site (m + 1 + 1))
    (hy : Fin.tail y ∉ covered G) : y ∈ RearrangePaths.path ⟨U, G⟩ j ↔ y ∈ U := by
  have hs := RearrangePaths.separate_of_mem hk hU hG
  have hr : Regular (conf G (Fin.tail y)) := by
    refine ⟨0, ?_⟩
    by_contra h
    exact hy ((GroupSetting.mem_covered hk hs).2 h)
  have h := RearrangePaths.mem_path_iff hk hU hG hj hr (y 0)
  have e : Columns.site (Fin.tail y) (y 0) = y := Fin.cons_self_tail y
  rwa [e] at h

theorem trace_of_path (hk : 2 ≤ m + 1) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U) {j : ℕ}
    (hj : j ≤ RearrangePaths.steps ⟨U, G⟩) (hWD : RearrangePaths.path ⟨U, G⟩ j ⊆ D)
    (hM : groupExcess G ≤ (M : ℤ)) {I : Finset (Cell (m + 1))} (hI : I ∈ 𝒥)
    (hIc : I.card ≤ r + 1) : Trace r M N 𝒥 D U G (RearrangePaths.path ⟨U, G⟩ j) := by
  have h₁ := RearrangePaths.cost_path_le hk hU hG D hj
  refine ⟨path_away hk hU hG hj, ∅, I, RearrangePaths.path ⟨U, G⟩ j, 0, hI,
    Finset.empty_subset _, hIc, Finset.empty_subset _, hWD, path_away hk hU hG hj,
    shifted_path hk hU hG hj ∅, by omega, ?_, fun v ↦ ?_, by omega⟩
  · refine ⟨fun _ _ _ _ ↦ rfl, fun u _ x _ ↦ ?_⟩
    rw [Pi.zero_apply, Pi.single_zero, add_zero]
  · rw [Pi.zero_apply, abs_zero]
    positivity

theorem known_of_path (hk : 2 ≤ m + 1) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U) {j : ℕ}
    (b : Bool) (hj : j + b.toNat ≤ RearrangePaths.steps ⟨U, G⟩) :
    Known (firstC (G, RearrangePaths.floorOf U G, j)) ∅
      (firstτ (G, RearrangePaths.floorOf U G, j) b) N U G
      (RearrangePaths.path ⟨U, G⟩ (j + b.toNat)) := by
  have P : Facts (m + 1) := facts_of_two_le hk
  have hs := RearrangePaths.separate_of_mem hk hU hG
  have hB : Rearrange.beginning (RearrangePaths.flips (RearrangePaths.floorOf U G) G)
      (j + b.toNat) ⊆ RearrangePaths.flips (RearrangePaths.floorOf U G) G :=
    Rearrange.beginning_subset hj
  refine ⟨?_, ?_, ?_, fun h ↦ absurd h Set.not_nonempty_empty⟩
  · refine ⟨fun _ z ↦ z, ⟨0, fun v z ↦ ?_⟩, fun v y ↦ Or.inl ⟨y, rfl⟩, fun u ↦ ?_⟩
    · exact (show |z - z| = 0 by rw [sub_self, abs_zero]).le
    · by_cases hirr : ∃ v, Stack.Around u v ∧ ¬ Regular (conf G v)
      · obtain ⟨v, hv, hr⟩ := hirr
        refine Or.inl fun w hw ↦ ?_
        have h₁ : (fun j ↦ u j + 1 : Cell (m + 1)) ∈ Walls.vset (bad (conf G)) := by
          refine ⟨Piece.cell v, hr, fun j ↦ ?_⟩
          have h := hv j
          have h' : v j ≤ u j + 1 ∧ u j + 1 ≤ v j + 1 := by omega
          exact h'
        refine ⟨_, h₁, fun j ↦ ?_⟩
        have h := hw j
        have h' : w j ≤ u j + 1 ∧ u j + 1 ≤ w j + 1 := by omega
        exact h'
      · refine Or.inr ⟨fun v hv z ↦ ?_, 0, Or.inl fun v _ z ↦ (add_zero z).symm⟩
        have h₁ : up v z ∉ Rearrange.beginning
            (RearrangePaths.flips (RearrangePaths.floorOf U G) G) (j + b.toNat) := fun h ↦
          hirr ⟨v, hv, RearrangePaths.irregular_of_mem_flips P hs (hB h)⟩
        change ground (m + 1) (up v z) + ind U (up v z) = ground (m + 1) (up v z) +
          ind (symmDiff U (Rearrange.beginning
            (RearrangePaths.flips (RearrangePaths.floorOf U G) G) (j + b.toNat))) (up v z)
        rw [Contours.ind_symmDiff, Contours.ind_of_notMem h₁, add_zero]
  · intro x hx
    rw [Set.union_empty] at hx
    refine ⟨x, Or.inl ((GroupSetting.mem_nearCells hs).2
      ((RearrangePaths.mem_near_conf P hs).1 hx)), fun j ↦ ?_⟩
    rw [sub_self, abs_zero]
    exact zero_le_one
  · intro x hx z
    have h₁ : spins (ground (m + 1)) U (up x z) = signs (columns U) x z :=
      (congrFun (GroupSetting.stack_columns U) (up x z)).symm
    have h₂ : signs (columns U) x z =
        ((shift (RearrangePaths.floorOf U G) (conf G x) z : ℤ) : ZMod 2) := by
      unfold signs
      rw [RearrangePaths.columns_near hk hU hG hx]
    change ground (m + 1) (up x z) + ind (symmDiff U (Rearrange.beginning
      (RearrangePaths.flips (RearrangePaths.floorOf U G) G) (j + b.toNat))) (up x z) = _
    rw [Contours.ind_symmDiff, ← add_assoc]
    exact congrArg (· + ind (Rearrange.beginning
      (RearrangePaths.flips (RearrangePaths.floorOf U G) G) (j + b.toNat)) (up x z))
      (h₁.trans h₂)

/-! ## 2. The second part of the path -/

variable {T : Finset (Finset (Site (m + 1 + 1)))} {H B R M' : ℕ}

/-- The key of a pair: the group and the height of its floor. -/
abbrev Key (m : ℕ) := Finset (Cell (m + 1) → Col) × ℤ

noncomputable def secC (q : Key m) : Set (Site (m + 1)) := ↑(nearCells q.1)

noncomputable def secK (q : Key m) (l : Label m) : Set (Site (m + 1)) :=
  {v | ∃ w ∈ slice (rise q.1) (covered q.1) l, ∀ j, |v j - w j| ≤ 1}

noncomputable def secτ (q : Key m) (l : Label m) (b : Bool) : Site (m + 1) → ℤ → ZMod 2 :=
  Slide.conf (rise q.1) (covered q.1) (fun _ ↦ Slide.flat q.2) l b

/-- The setting of the second part of the paths. -/
abbrev SecSetting (D : Finset (Site (m + 1 + 1))) (T : Finset (Finset (Site (m + 1 + 1))))
    (H B R M' N : ℕ) : Prop :=
  SweepPaths.Setting (ground (m + 1)) D (T.sigma groupsOf) GroupSetting.key (fun q ↦ rise q.1)
    (fun q ↦ covered q.1) (fun q ↦ nearCells q.1) (fun q ↦ irregular q.1) (fun q ↦ q.2)
    (fun i ↦ signs (columns (remove i.1 i.2))) (fun i ↦ signs (columns i.1)) H B R M' N

theorem trace_of_sweep (hk : 2 ≤ m + 1) (h : SecSetting D T M B R M' N)
    {i : Frame.Pairs (m + 1)} (hi : i ∈ T.sigma groupsOf) (hU : i.1 ∈ flatInterfaces Λ)
    (hM : groupExcess i.2 ≤ (M : ℤ)) {l : Label m} (hl : Good (rise i.2) (covered i.2) M B l)
    (b : Bool) {W₀ : Finset (Site (m + 1 + 1))}
    (e₀ : W₀ = RearrangePaths.path i (RearrangePaths.steps i)) (hW₀ : W₀ ⊆ D) (hW : W ⊆ D)
    (h₀ : spins (ground (m + 1)) W₀ =
      stack (raised (signs (columns (remove i.1 i.2))) (rise i.2)))
    (h₁ : spins (ground (m + 1)) W = stack (Slide.conf (rise i.2) (covered i.2)
      (signs (columns (remove i.1 i.2))) l b))
    {I : Finset (Cell (m + 1))} (hI : I ∈ 𝒥) (hJI : slice (rise i.2) (covered i.2) l ⊆ I)
    (hIc : I.card ≤ r + 1) : Trace r M N 𝒥 D i.1 i.2 W := by
  have hG : i.2 ∈ groupsOf i.1 := (Finset.mem_sigma.1 hi).2
  have hsupp : ∀ v, rise i.2 v ≠ 0 → v ∈ covered i.2 := h.support i hi
  have haway₀ : ∀ y : Site (m + 1 + 1), Fin.tail y ∉ covered i.2 → (y ∈ W₀ ↔ y ∈ i.1) := by
    rw [e₀]
    exact path_away hk hU hG le_rfl
  have haway : ∀ y : Site (m + 1 + 1), Fin.tail y ∉ covered i.2 → (y ∈ W ↔ y ∈ W₀) := by
    intro y hy
    have hg : rise i.2 (Fin.tail y) = 0 := by
      by_contra hne
      exact hy (hsupp _ hne)
    have e : spins (ground (m + 1)) W y = spins (ground (m + 1)) W₀ y := by
      rw [h₁, h₀]
      change Slide.conf (rise i.2) (covered i.2) (signs (columns (remove i.1 i.2))) l b
          (Fin.tail y) (y 0) =
        signs (columns (remove i.1 i.2)) (Fin.tail y) (y 0 - rise i.2 (Fin.tail y))
      rw [SweepPaths.conf_eq_of_notMem hsupp _ hl b hy, hg, sub_zero]
    have e' : ind W y = ind W₀ y := add_left_cancel e
    by_cases a₁ : y ∈ W <;> by_cases a₂ : y ∈ W₀ <;> simp_all [ind]
  have hcost₀ := RearrangePaths.cost_path_le hk hU hG D (j := RearrangePaths.steps i) le_rfl
  have hsh₀ := shifted_path hk hU hG (j := RearrangePaths.steps i) le_rfl
    (slice (rise i.2) (covered i.2) l)
  have hsh := SweepMass.shifted_conf hsupp hl.cell (h.parts i hi)
    (signs (columns (remove i.1 i.2))) b
  rw [← h₀, ← h₁] at hsh
  have hJc : slice (rise i.2) (covered i.2) l ⊆ covered i.2 :=
    (Finset.filter_subset _ _).trans (Slide.swept_subset l.back l.level)
  refine ⟨fun y hy ↦ (haway y hy).trans (haway₀ y hy), _, I, W₀,
    SweepMass.fall (rise i.2) (covered i.2) l, hI, hJI, hIc, hJc, hW₀, haway₀, ?_, ?_, hsh,
    SweepMass.abs_fall_le hsupp (h.height i hi) hl.cell, h.cost_le hi hl b hW₀ hW h₀ h₁⟩
  · rw [e₀]
    exact hsh₀
  · rw [e₀]
    change cost (ground (m + 1)) D (RearrangePaths.path ⟨i.1, i.2⟩ (RearrangePaths.steps i)) ≤ _
    have h₂ : (cost (ground (m + 1)) D (RearrangePaths.path ⟨i.1, i.2⟩ (RearrangePaths.steps i)) :
        ℤ) ≤ cost (ground (m + 1)) D i.1 + 6 * groupExcess i.2 := hcost₀
    omega

theorem known_of_sweep (hk : 2 ≤ m + 1) (h : SecSetting D T M B R M' N)
    {i : Frame.Pairs (m + 1)} (hi : i ∈ T.sigma groupsOf) {l : Label m}
    (hl : Good (rise i.2) (covered i.2) M B l) (b : Bool)
    (h₁ : spins (ground (m + 1)) W = stack (Slide.conf (rise i.2) (covered i.2)
      (signs (columns (remove i.1 i.2))) l b)) :
    Known (secC (GroupSetting.key i)) (secK (GroupSetting.key i) l)
      (secτ (GroupSetting.key i) l b) ((2 * (m + 1) + 1) * N) i.1 i.2 W := by
  have hsupp : ∀ v, rise i.2 v ≠ 0 → v ∈ covered i.2 := h.support i hi
  have hset : (secC (GroupSetting.key i) ∪ secK (GroupSetting.key i) l : Set (Site (m + 1))) =
      ↑(nearCells i.2 ∪ SweepPaths.nearby (slice (rise i.2) (covered i.2) l) 1) := by
    refine Set.ext fun v ↦ ?_
    rw [Finset.coe_union, Set.mem_union, Set.mem_union]
    exact or_congr Iff.rfl (by rw [Finset.mem_coe, SweepPaths.mem_nearby]; rfl)
  have eW : (fun v z ↦ spins (ground (m + 1)) W (up v z)) = Slide.conf (rise i.2) (covered i.2)
      (signs (columns (remove i.1 i.2))) l b := by
    funext v z
    rw [h₁]
    rfl
  have eU : (fun v z ↦ spins (ground (m + 1)) i.1 (up v z)) = signs (columns i.1) := by
    funext v z
    exact (congrFun (GroupSetting.stack_columns i.1) (up v z)).symm
  refine ⟨?_, fun x hx ↦ ?_, fun x hx z ↦ ?_, fun _ A hA ↦ ?_⟩
  · rw [eU, eW]
    exact Slide.moved_conf hsupp (h.height i hi) (h.parts i hi) (h.moved i hi) hl.cell b
  · rcases hx with hx | ⟨w, hw, hxw⟩
    · refine ⟨x, Or.inl hx, fun j ↦ ?_⟩
      rw [sub_self, abs_zero]
      exact zero_le_one
    · refine ⟨w, Or.inr ?_, hxw⟩
      exact ((Finset.filter_subset _ _).trans (Slide.swept_subset l.back l.level)) hw
  · have e := congrFun (congrFun eW x) z
    rw [e]
    exact congrFun (SweepPaths.conf_congr (rise i.2) (covered i.2) l b (h.floor i hi x hx)) z
  · rw [hset] at hA
    exact h.card_le hi hl b fun p hp ↦ ⟨(hA p hp).1,
      show bd (stack (Slide.conf (rise i.2) (covered i.2)
        (signs (columns (remove i.1 i.2))) l b)) p ≠ 0 from h₁ ▸ (hA p hp).2⟩

end ColdIsing.Removal
