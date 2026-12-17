/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Columns
public import ColdIsingPlusStart.Ising.Walls.Compose
public import ColdIsingPlusStart.Ising.Walls.Energy
public import ColdIsingPlusStart.Ising.Walls.Interfaces

/-!
# How far an interface is from its level

An interface over `ℤ^k` with flat boundary condition is made of standard walls, and its heights add
up over the walls.  A connected wall that reaches the height `z` has a vertical plaquette in each
layer between `0` and `z`, and each vertical plaquette counts for the excess.

* `card_layers_le`: the excess of a wall is at least the number of the layers in which it has a
  vertical plaquette.
* `abs_jump_le`: a standard wall that is an interface stays within its excess of the level.
* `abs_jump_le_sum`: **over the cell `u`, an interface stays within `s` of the level, where `s` is
  the sum of the excesses of those standard walls that change the column over `u`.**
* `lt_sum_of_mem`: the same in terms of spins.  If an interface leaves the slab of the heights from
  `-r` to `r` over the cell `x`, then this sum is larger than `r`.

This is an argument of R. Dobrushin (1972).
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Heights

open ColdIsing.Walls

variable {k : ℕ}

/-! ## 1. Layers -/

section Layers

variable {b : Cell k → Col}

/-- The height of a plaquette. -/
def lev : Plaq k → ℤ
  | .hor _ z => z
  | .ver _ _ z => z

theorem lt_lev_flatEdge {x : Cell k} {i : Fin k} {z j : ℤ} {p : Plaq k} (hp : p ∈ flatEdge x i z)
    (hj : ∀ y l, p ≠ .ver y l j) : j < lev p ↔ j < z := by
  rcases hp with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · have h₁ : z - 1 ≠ j := fun e ↦ hj x i (congrArg (Plaq.ver x i) e)
    change j < z - 1 ↔ j < z
    omega
  · exact Iff.rfl

theorem lev_uprightEdge {x : Cell k} {i j : Fin k} {z : ℤ} {p : Plaq k}
    (hp : p ∈ uprightEdge x i j z) : lev p = z := by
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

/-- **A connected interface crosses a layer only through a vertical plaquette.** -/
theorem exists_ver (hi : IsInterface b) {p q : Plaq k} (hp : p ∈ surface b) (hq : q ∈ surface b)
    {j : ℤ} (hpj : j < lev p) (hqj : lev q ≤ j) : ∃ x i, Plaq.ver x i j ∈ surface b := by
  by_contra hcon
  have hno : ∀ r ∈ surface b, ∀ y l, r ≠ .ver y l j := by
    intro r hr y l e
    rw [e] at hr
    exact hcon ⟨y, l, hr⟩
  have h₁ : j < lev q := by
    have h := hi p hp q hq
    clear hqj hq
    induction h with
    | refl => exact hpj
    | tail _ h₂ ih =>
      obtain ⟨hr, hr', hadj⟩ := h₂
      rcases hadj with ⟨x, i, z, h₃, h₄⟩ | ⟨x, i, i', z, _, h₃, h₄⟩
      · exact (lt_lev_flatEdge h₄ (hno _ hr')).2 ((lt_lev_flatEdge h₃ (hno _ hr)).1 ih)
      · rw [lev_uprightEdge h₄, ← lev_uprightEdge h₃]
        exact ih
  exact absurd hqj (not_le.2 h₁)

/-- **The excess counts the layers with a vertical plaquette.** -/
theorem card_layers_le (hb : IsConfig 0 b) {T : Finset ℤ}
    (h : ∀ j ∈ T, ∃ x i, Plaq.ver x i j ∈ surface b) : (T.card : ℤ) ≤ excess b := by
  classical
  have hown : {q ∈ surface b | q.under ∈ bad b}.Finite :=
    ((Compose.finite_bad hb).biUnion fun p _ ↦ Compose.finite_fiber hb.column p).subset
      fun _ hq ↦ Set.mem_biUnion hq.2 ⟨hq.1, rfl⟩
  have hirr : {x | ¬ Regular (b x)}.Finite := by
    refine hb.finite.subset fun x hx ↦ ?_
    have hx' : ¬ Regular (b x) := hx
    have h₁ : b x ≠ flat ((0 : Cell k → ℤ) x) := fun e ↦ hx' ⟨_, e⟩
    exact h₁
  -- a vertical plaquette for each layer, and a horizontal one for each irregular cell
  have h₁ : ∀ j : ℤ, ∃ q : Plaq k, j ∈ T → q ∈ surface b ∧ ∃ x i, q = .ver x i j := by
    intro j
    by_cases hj : j ∈ T
    · obtain ⟨x, i, hq⟩ := h j hj
      exact ⟨_, fun _ ↦ ⟨hq, x, i, rfl⟩⟩
    · exact ⟨.hor 0 0, fun h' ↦ absurd h' hj⟩
  choose f hf using h₁
  choose z hz using fun x ↦ Columns.exists_change (hb.column x)
  have hA : (f '' (T : Set ℤ)).ncard = T.card := by
    rw [← Set.ncard_coe_finset T]
    refine Set.InjOn.ncard_image fun j hj j' hj' e ↦ ?_
    obtain ⟨_, x, i, h₂⟩ := hf j (Finset.mem_coe.1 hj)
    obtain ⟨_, x', i', h₃⟩ := hf j' (Finset.mem_coe.1 hj')
    exact (Plaq.ver.inj (h₂.symm.trans (e.trans h₃))).2.2
  have hB : ((fun x ↦ Plaq.hor x (z x)) '' {x | ¬ Regular (b x)}).ncard =
      {x | ¬ Regular (b x)}.ncard :=
    Set.ncard_image_of_injective _ fun x x' e ↦ (Plaq.hor.inj e).1
  have hdisj : Disjoint (f '' (T : Set ℤ))
      ((fun x ↦ Plaq.hor x (z x)) '' {x | ¬ Regular (b x)}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨j, hj, rfl⟩ ⟨x, _, e⟩
    obtain ⟨_, y, i, h₂⟩ := hf j (Finset.mem_coe.1 hj)
    have e' : Plaq.hor x (z x) = Plaq.ver y i j := e.trans h₂
    cases e'
  have hsub : f '' (T : Set ℤ) ∪ (fun x ↦ Plaq.hor x (z x)) '' {x | ¬ Regular (b x)} ⊆
      {q ∈ surface b | q.under ∈ bad b} := by
    rintro _ (⟨j, hj, rfl⟩ | ⟨x, hx, rfl⟩)
    · obtain ⟨h₂, x, i, h₃⟩ := hf j (Finset.mem_coe.1 hj)
      refine ⟨h₂, ?_⟩
      rw [h₃] at h₂ ⊢
      have h₄ : b x j ≠ b (x + dir i) j := h₂
      have h₅ : b x ≠ b (x + dir i) := fun e ↦ h₄ (congrFun e j)
      exact h₅
    · exact ⟨hz x, hx⟩
  have h₂ := Set.ncard_le_ncard hsub hown
  rw [Set.ncard_union_eq hdisj (T.finite_toSet.image f) (hirr.image _), hA, hB] at h₂
  unfold excess size
  omega

theorem excess_nonneg (hb : IsConfig 0 b) : 0 ≤ excess b := by
  have h := card_layers_le hb (T := ∅) fun j hj ↦ absurd hj (Finset.notMem_empty j)
  rwa [Finset.card_empty, Nat.cast_zero] at h

theorem exists_flat (hk : 1 ≤ k) (hb : IsConfig 0 b) : ∃ v, b v = flat 0 := by
  haveI : Infinite (Cell k) := by
    refine Infinite.of_injective (fun n : ℕ ↦ (Pi.single ⟨0, hk⟩ (n : ℤ) : Cell k)) ?_
    intro n n' e
    have e₁ : (Pi.single ⟨0, hk⟩ (n : ℤ) : Cell k) ⟨0, hk⟩ =
        (Pi.single ⟨0, hk⟩ (n' : ℤ) : Cell k) ⟨0, hk⟩ := congrFun e ⟨0, hk⟩
    rw [Pi.single_eq_same, Pi.single_eq_same] at e₁
    exact_mod_cast e₁
  obtain ⟨v, hv⟩ := hb.finite.exists_notMem
  exact ⟨v, not_not.1 hv⟩

/-- **A wall stays within its excess of the level.** -/
theorem abs_jump_le (hk : 1 ≤ k) (hb : IsConfig 0 b) (hi : IsInterface b) {u : Cell k} {z : ℤ}
    (h : b u (z - 1) ≠ b u z) : |z| ≤ excess b := by
  obtain ⟨v, hv⟩ := exists_flat hk hb
  have hu : Plaq.hor u z ∈ surface b := h
  have hv' : Plaq.hor v 0 ∈ surface b := Columns.hor_mem hv
  rcases le_total 0 z with hz | hz
  · have h₁ := card_layers_le hb (T := Finset.Ico 0 z) fun j hj ↦ by
      have hj' := Finset.mem_Ico.1 hj
      exact exists_ver hi hu hv' hj'.2 hj'.1
    rw [Int.card_Ico] at h₁
    rw [abs_of_nonneg hz]
    omega
  · have h₁ := card_layers_le hb (T := Finset.Ico z 0) fun j hj ↦ by
      have hj' := Finset.mem_Ico.1 hj
      exact exists_ver hi hv' hu hj'.2 hj'.1
    rw [Int.card_Ico] at h₁
    rw [abs_of_nonpos hz]
    omega

theorem abs_height_le (hk : 1 ≤ k) (hb : IsConfig 0 b) (hi : IsInterface b) {u : Cell k}
    (hr : Regular (b u)) : |height (b u)| ≤ excess b := by
  obtain ⟨t, e⟩ := hr
  rw [e, Compose.height_flat]
  exact abs_jump_le hk hb hi (Columns.hor_mem e)

end Layers

/-! ## 2. The walls over a cell -/

section Sums

open scoped Classical in
/-- Over each cell the composition of walls stays within the sum of the excesses of those walls that
change the column there. -/
theorem abs_jump_compose_le (P : Facts k) (hk : 1 ≤ k) {F : Finset (Cell k → Col)}
    (hF : IsFamily 0 (fun _ ↦ flat 0) F) (hi : ∀ b ∈ F, IsInterface b) {u : Cell k} {z : ℤ}
    (h : compose (fun _ ↦ flat 0) F u (z - 1) ≠ compose (fun _ ↦ flat 0) F u z) :
    |z| ≤ ∑ b ∈ F.filter (fun b ↦ b u ≠ flat 0), excess b := by
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Cell k → Col, b₀ = fun _ ↦ flat 0 := ⟨_, rfl⟩
  rw [← hb₀] at hF h
  have hb₀u : b₀ u = flat 0 := by rw [hb₀]
  obtain ⟨e, he⟩ : ∃ e : (Cell k → Col) → ℤ,
      ∀ b, e b = if b u ≠ flat 0 then excess b else 0 := ⟨_, fun _ ↦ rfl⟩
  have hbase : e b₀ = 0 := by
    rw [he, ite_eq_right (not_not.2 hb₀u)]
  have hreg : ∀ b ∈ insert b₀ F, Regular (b u) → |height (b u)| ≤ e b := by
    intro b hb hr
    by_cases h₂ : b u = flat 0
    · have h₃ : |height (b u)| = e b := by
        rw [he, ite_eq_right (not_not.2 h₂), h₂, Compose.height_flat, abs_zero]
      exact h₃.le
    · rcases Finset.mem_insert.1 hb with h₁ | h₁
      · exact absurd (by rw [h₁, hb₀u]) h₂
      · rw [he, ite_eq_left h₂]
        exact abs_height_le hk (hF.standard b h₁).config (hi b h₁) hr
  have hsum : ∑ b ∈ insert b₀ F, e b = ∑ b ∈ F.filter (fun b ↦ b u ≠ flat 0), excess b := by
    rw [Finset.sum_insert (Compose.notMem_base P hF), hbase, zero_add, Finset.sum_filter]
    exact Finset.sum_congr rfl fun b _ ↦ he b
  rw [← hsum]
  by_cases hex : ∃ b ∈ insert b₀ F, ¬ Regular (b u)
  · -- one wall is irregular at `u`; the others only shift its column
    obtain ⟨b, hbF, hirr⟩ := hex
    have hne' : b u ≠ flat 0 := fun h₁ ↦ hirr ⟨0, h₁⟩
    have hbF' : b ∈ F := (Finset.mem_insert.1 hbF).resolve_left fun h₁ ↦ hne' (by rw [h₁, hb₀u])
    have hnear := Compose.near_of_irregular P hirr
    have h₁ := Compose.compose_near_bad P hF hbF hnear
    obtain ⟨s, hs⟩ : ∃ s, s = ∑ b' ∈ (insert b₀ F).erase b, height (b' u) := ⟨_, rfl⟩
    rw [h₁, ← hs] at h
    have h₂ : |z - s| ≤ e b := by
      rw [he, ite_eq_left hne']
      have h₃ : b u (z - 1 - s) ≠ b u (z - s) := h
      rw [sub_right_comm] at h₃
      exact abs_jump_le hk (hF.standard b hbF').config (hi b hbF') h₃
    have h₃ : |s| ≤ ∑ b' ∈ (insert b₀ F).erase b, e b' := by
      rw [hs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b' hb' ↦ ?_)
      have h₄ := Finset.mem_erase.1 hb'
      exact hreg b' h₄.2 (Compose.regular_other hF hbF h₄.2 h₄.1 hnear)
    rw [← Finset.add_sum_erase _ e hbF]
    have h₄ := abs_add_le (z - s) s
    rw [sub_add_cancel] at h₄
    linarith
  · have h₁ : ∀ b ∈ insert b₀ F, Regular (b u) := fun b hb ↦
      not_not.1 fun h₂ ↦ hex ⟨b, hb, h₂⟩
    have h₂ : z = ∑ b ∈ insert b₀ F, height (b u) :=
      Columns.eq_of_hor_mem (a := compose b₀ F) (Compose.compose_of_regular h₁) h
    rw [h₂]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun b hb ↦ hreg b hb (h₁ b hb))

open scoped Classical in
/-- **Over each cell an interface stays within the sum of the excesses of those standard walls that
change the column there.** -/
theorem abs_jump_le_sum (hk : 2 ≤ k) {a : Cell k → Col} (ha : IsConfig 0 a) (hi : IsInterface a)
    {u : Cell k} {z : ℤ} (h : a u (z - 1) ≠ a u z) :
    |z| ≤ ∑ b ∈ (family a).filter (fun b ↦ b u ≠ flat 0), excess b := by
  have P : Facts k := facts_of_two_le hk
  have h₁ := family_of_config P P.tame_zero ha
  rw [P.rest_zero ha] at h₁
  refine abs_jump_compose_le P (one_le_two.trans hk) h₁.1
    (fun b hb ↦ ((interface_family hk ha hi).1 b hb).2) ?_
  rw [h₁.2]
  exact h

end Sums

/-! ## 3. Interfaces that leave a slab -/

section Slab

variable {c : Col}

/-- Above a minus spin the column changes. -/
theorem exists_jump_above (hc : IsColumn c) {z : ℤ} (h : c z = 1) :
    ∃ z', z < z' ∧ c (z' - 1) ≠ c z' := by
  by_contra hcon
  have hall : ∀ n : ℕ, c (z + n) = 1 := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact h
    | succ n ih =>
      by_contra hne
      refine hcon ⟨z + ((n + 1 : ℕ) : ℤ), by omega, ?_⟩
      have e : z + ((n + 1 : ℕ) : ℤ) - 1 = z + (n : ℤ) := by omega
      rw [e, ih]
      exact fun h' ↦ hne h'.symm
  obtain ⟨m, hm⟩ := hc.above
  have h₁ := hall (m - z).toNat
  have h₂ : m ≤ z + ((m - z).toNat : ℤ) := by omega
  rw [hm _ h₂] at h₁
  exact zero_ne_one h₁

/-- Below a plus spin the column changes. -/
theorem exists_jump_below (hc : IsColumn c) {z : ℤ} (h : c z = 0) :
    ∃ z', z' ≤ z ∧ c (z' - 1) ≠ c z' := by
  by_contra hcon
  have hall : ∀ n : ℕ, c (z - n) = 0 := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, sub_zero]
      exact h
    | succ n ih =>
      by_contra hne
      refine hcon ⟨z - (n : ℤ), by omega, ?_⟩
      have e : z - ((n + 1 : ℕ) : ℤ) = z - (n : ℤ) - 1 := by omega
      rw [e] at hne
      rw [ih]
      exact hne
  obtain ⟨m, hm⟩ := hc.below
  have h₁ := hall (z - m + 1).toNat
  have h₂ : z - ((z - m + 1).toNat : ℤ) < m := by omega
  rw [hm _ h₂] at h₁
  exact one_ne_zero h₁

open scoped Classical in
/-- **If an interface leaves the slab of the heights from `-r` to `r` over the cell `x`, then the
walls that change the column over `x` have together an excess larger than `r`.** -/
theorem lt_sum_of_mem (hk : 2 ≤ k) {W : Finset (Contours.Site (k + 1))}
    (hW : Contours.NoBubble (Contours.bd (Contours.spins (Columns.ground (0 : Cell k → ℤ)) W)))
    {x : Cell k} {z r : ℤ} (hmem : Columns.site x z ∈ W) (hr : 0 ≤ r) (h : r ≤ z ∨ z < -r) :
    r < ∑ b ∈ (family (Columns.columns
      (Contours.spins (Columns.ground (0 : Cell k → ℤ)) W))).filter
        (fun b ↦ b x ≠ flat 0), excess b := by
  obtain ⟨a, ha⟩ : ∃ a, a = Columns.columns
      (Contours.spins (Columns.ground (0 : Cell k → ℤ)) W) := ⟨_, rfl⟩
  have hc : IsConfig 0 a := by
    rw [ha]
    exact Columns.isConfig_columns 0 W
  have hi : IsInterface a := by
    rw [ha]
    exact (Columns.isInterface_columns_iff hk 0 W).2 hW
  have hne : a x z ≠ flat 0 z := by
    rw [ha]
    exact fun h' ↦ Columns.columns_spins_iff.1 h' hmem
  rw [← ha]
  rcases h with h | h
  · have h₁ : a x z = 1 := ((hc.column x).zero_or_one z).resolve_left fun h' ↦
      hne (by rw [h', Columns.flat_above (hr.trans h)])
    obtain ⟨z', hz', hj⟩ := exists_jump_above (hc.column x) h₁
    have h₂ := abs_jump_le_sum hk hc hi hj
    have h₃ := le_abs_self z'
    linarith
  · have h₁ : a x z = 0 := ((hc.column x).zero_or_one z).resolve_right fun h' ↦
      hne (by rw [h', Columns.flat_below (show z < 0 by omega)])
    obtain ⟨z', hz', hj⟩ := exists_jump_below (hc.column x) h₁
    have h₂ := abs_jump_le_sum hk hc hi hj
    have h₃ := neg_le_abs z'
    linarith

end Slab

end ColdIsing.Heights
