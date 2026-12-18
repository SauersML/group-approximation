/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Contours
public import ColdIsingPlusStart.Ising.Walls.Defs

/-!
# Spins on `ℤ^(k+1)` and columns over `ℤ^k`

The contours of the Ising model are described by spins on the lattice `ℤ^(k+1)`, the walls of an
interface by columns over the base `ℤ^k`.  This file translates between the two descriptions.

* `spinsOf`, `columns`: the spins that belong to a family of columns, and back.
* `plaq`, `bond`: the plaquettes of the two descriptions correspond to each other;
  `mem_surface_iff`: so do the plaquettes of a configuration.
* `adjacent_iff_near`: two plaquettes are adjacent if and only if they belong to one unit square of
  the lattice.
* `isInterface_iff_noBubble`: **the plaquettes of a configuration are connected if and only if no
  finite part of them is isolated.**  This holds for every ground state `g`, with or without a step.
* `isConfig_columns`, `existsUnique_sites`: the configurations with the ground state `g` are the
  same as the finite sets of sites at which the spins of the ground state are changed.

For the converse in `isInterface_iff_noBubble` one sees that all plaquettes far away belong to one
component, because in dimension `k ≥ 2` the complement of a cube is connected.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Columns

open ColdIsing.Walls
open Contours (Site Bond bd square mem_square)

variable {k : ℕ}

/-! ## 1. Sites and columns -/

section Sites

/-- The site over the cell `x` at the height `z`. -/
def site (x : Cell k) (z : ℤ) : Site (k + 1) :=
  Fin.cons z x

theorem zero_or_succ (i : Fin (k + 1)) : i = 0 ∨ ∃ j : Fin k, i = j.succ :=
  Fin.cases (motive := fun i ↦ i = 0 ∨ ∃ j : Fin k, i = j.succ) (Or.inl rfl)
    (fun j ↦ Or.inr ⟨j, rfl⟩) i

theorem exists_site (y : Site (k + 1)) : ∃ (x : Cell k) (z : ℤ), y = site x z :=
  ⟨Fin.tail y, y 0, (Fin.cons_self_tail y).symm⟩

theorem site_up (x : Cell k) (z : ℤ) :
    site x z + (Pi.single 0 1 : Site (k + 1)) = site x (z + 1) := by
  funext l
  refine Fin.cases ?_ (fun j ↦ ?_) l
  · rw [Pi.add_apply, Pi.single_eq_same]
    rfl
  · rw [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero j), add_zero]
    rfl

theorem site_side (x : Cell k) (z : ℤ) (i : Fin k) :
    site x z + (Pi.single i.succ 1 : Site (k + 1)) = site (x + dir i) z := by
  funext l
  refine Fin.cases ?_ (fun j ↦ ?_) l
  · rw [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm, add_zero]
    rfl
  · change x j + (Pi.single i.succ 1 : Site (k + 1)) j.succ = x j + (Pi.single i 1 : Cell k) j
    by_cases h : j = i
    · rw [h, Pi.single_eq_same, Pi.single_eq_same]
    · have h' : j.succ ≠ i.succ := fun e ↦ h (Fin.succ_injective _ e)
      rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

/-- The spins of a family of columns. -/
def spinsOf (a : Cell k → Col) (y : Site (k + 1)) : ZMod 2 :=
  ((a (Fin.tail y) (y 0) : ℤ) : ZMod 2)

/-- The columns of the spins `σ`. -/
def columns (σ : Site (k + 1) → ZMod 2) : Cell k → Col :=
  fun x z ↦ ((σ (site x z)).val : ℤ)

theorem spinsOf_site (a : Cell k → Col) (x : Cell k) (z : ℤ) :
    spinsOf a (site x z) = ((a x z : ℤ) : ZMod 2) := rfl

theorem spinsOf_columns (σ : Site (k + 1) → ZMod 2) : spinsOf (columns σ) = σ := by
  funext y
  obtain ⟨x, z, e⟩ := exists_site y
  rw [e, spinsOf_site]
  change (((σ (site x z)).val : ℤ) : ZMod 2) = σ (site x z)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem columns_spinsOf {a : Cell k → Col} (ha : ∀ x z, a x z = 0 ∨ a x z = 1) :
    columns (spinsOf a) = a := by
  funext x z
  change ((((a x z : ℤ) : ZMod 2)).val : ℤ) = a x z
  have h₁ : (1 : ZMod 2).val = 1 := rfl
  rcases ha x z with h | h
  · rw [h, Int.cast_zero, ZMod.val_zero, Nat.cast_zero]
  · rw [h, Int.cast_one, h₁, Nat.cast_one]

theorem columns_zero_or_one (σ : Site (k + 1) → ZMod 2) (x : Cell k) (z : ℤ) :
    columns σ x z = 0 ∨ columns σ x z = 1 := by
  have h : ∀ s : ZMod 2, (s.val : ℤ) = 0 ∨ (s.val : ℤ) = 1 := by decide
  exact h _

theorem cast_add_ne_zero {u v : ℤ} (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) :
    (u : ZMod 2) + (v : ZMod 2) ≠ 0 ↔ u ≠ v := by
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv]
  · rw [Int.cast_zero]
    decide
  · rw [Int.cast_zero, Int.cast_one]
    decide
  · rw [Int.cast_zero, Int.cast_one]
    decide
  · rw [Int.cast_one]
    decide

end Sites

/-! ## 2. Plaquettes -/

section Plaquettes

/-- The plaquette between two sites, in the description by columns. -/
def plaq (b : Bond (k + 1)) : Plaq k :=
  Fin.cases (motive := fun _ ↦ Plaq k) (.hor (Fin.tail b.1) (b.1 0 + 1))
    (fun i ↦ .ver (Fin.tail b.1) i (b.1 0)) b.2

/-- The pair of neighbours that is separated by a plaquette. -/
def bond : Plaq k → Bond (k + 1)
  | .hor x z => (site x (z - 1), 0)
  | .ver x i z => (site x z, i.succ)

theorem plaq_hor (x : Cell k) (z : ℤ) : plaq (site x z, 0) = .hor x (z + 1) := rfl

theorem plaq_ver (x : Cell k) (z : ℤ) (i : Fin k) : plaq (site x z, i.succ) = .ver x i z := rfl

theorem plaq_bond (p : Plaq k) : plaq (bond p) = p := by
  cases p with
  | hor x z => exact congrArg (Plaq.hor x) (sub_add_cancel z 1)
  | ver x i z => rfl

theorem bond_plaq (b : Bond (k + 1)) : bond (plaq b) = b := by
  obtain ⟨y, i⟩ := b
  obtain ⟨x, z, e⟩ := exists_site y
  rw [e]
  rcases zero_or_succ i with hi | ⟨j, hi⟩
  · rw [hi, plaq_hor]
    change (site x (z + 1 - 1), (0 : Fin (k + 1))) = (site x z, 0)
    rw [add_sub_cancel_right]
  · rw [hi, plaq_ver]
    rfl

/-- **The plaquettes of a configuration are the same in both descriptions.** -/
theorem mem_surface_iff {a : Cell k → Col} (ha : ∀ x z, a x z = 0 ∨ a x z = 1)
    (b : Bond (k + 1)) : plaq b ∈ surface a ↔ bd (spinsOf a) b ≠ 0 := by
  obtain ⟨y, i⟩ := b
  obtain ⟨x, z, e⟩ := exists_site y
  rw [e]
  rcases zero_or_succ i with hi | ⟨j, hi⟩
  · rw [hi, plaq_hor]
    change a x (z + 1 - 1) ≠ a x (z + 1) ↔
      spinsOf a (site x z) + spinsOf a (site x z + (Pi.single 0 1 : Site (k + 1))) ≠ 0
    rw [site_up, spinsOf_site, spinsOf_site, cast_add_ne_zero (ha _ _) (ha _ _),
      add_sub_cancel_right]
  · rw [hi, plaq_ver]
    change a x z ≠ a (x + dir j) z ↔
      spinsOf a (site x z) + spinsOf a (site x z + (Pi.single j.succ 1 : Site (k + 1))) ≠ 0
    rw [site_side, spinsOf_site, spinsOf_site, cast_add_ne_zero (ha _ _) (ha _ _)]

theorem bond_iff {a : Cell k → Col} (ha : ∀ x z, a x z = 0 ∨ a x z = 1) (p : Plaq k) :
    bd (spinsOf a) (bond p) ≠ 0 ↔ p ∈ surface a := by
  rw [← mem_surface_iff ha, plaq_bond]

theorem flatEdge_of_square {x : Cell k} {z : ℤ} {i : Fin k} {b : Bond (k + 1)}
    (h : b ∈ square (site x z) 0 i.succ) : plaq b ∈ flatEdge x i (z + 1) := by
  rcases mem_square.1 h with h | h | h | h
  · rw [h]
    exact Or.inl rfl
  · rw [h, site_up]
    exact Or.inr (Or.inr (Or.inr rfl))
  · rw [h, plaq_ver]
    refine Or.inr (Or.inr (Or.inl ?_))
    rw [add_sub_cancel_right]
  · rw [h, site_side]
    exact Or.inr (Or.inl rfl)

theorem uprightEdge_of_square {x : Cell k} {z : ℤ} {i j : Fin k} {b : Bond (k + 1)}
    (h : b ∈ square (site x z) i.succ j.succ) : plaq b ∈ uprightEdge x i j z := by
  rcases mem_square.1 h with h | h | h | h
  · rw [h]
    exact Or.inl rfl
  · rw [h, site_side]
    exact Or.inr (Or.inl rfl)
  · rw [h]
    exact Or.inr (Or.inr (Or.inl rfl))
  · rw [h, site_side]
    exact Or.inr (Or.inr (Or.inr rfl))

theorem adjacent_of_near {b b' : Bond (k + 1)} (h : b' ∈ Contours.near b) :
    Adjacent (plaq b) (plaq b') := by
  obtain ⟨y, i, j, hij, h₁, h₂⟩ := Contours.mem_near.1 h
  obtain ⟨x, z, e⟩ := exists_site y
  rw [e] at h₁ h₂
  rcases zero_or_succ i with hi | ⟨i', hi⟩
  · rcases zero_or_succ j with hj | ⟨j', hj⟩
    · exact absurd (hi.trans hj.symm) hij
    · rw [hi, hj] at h₁ h₂
      exact Or.inl ⟨x, j', z + 1, flatEdge_of_square h₁, flatEdge_of_square h₂⟩
  · rcases zero_or_succ j with hj | ⟨j', hj⟩
    · rw [hi, hj] at h₁ h₂
      exact Or.inl ⟨x, i', z + 1, flatEdge_of_square (Contours.square_comm h₁),
        flatEdge_of_square (Contours.square_comm h₂)⟩
    · rw [hi, hj] at h₁ h₂
      have hij' : i' ≠ j' := fun h ↦ hij (by rw [hi, hj, h])
      exact Or.inr ⟨x, i', j', z, hij', uprightEdge_of_square h₁, uprightEdge_of_square h₂⟩

theorem square_of_flatEdge {x : Cell k} {i : Fin k} {z : ℤ} {p : Plaq k} (h : p ∈ flatEdge x i z) :
    bond p ∈ square (site x (z - 1)) 0 i.succ := by
  rcases h with h | h | h | h
  · rw [h]
    exact mem_square.2 (Or.inl rfl)
  · rw [h]
    refine mem_square.2 (Or.inr (Or.inr (Or.inr ?_)))
    rw [site_side]
    rfl
  · rw [h]
    exact mem_square.2 (Or.inr (Or.inr (Or.inl rfl)))
  · rw [h]
    refine mem_square.2 (Or.inr (Or.inl ?_))
    rw [site_up, sub_add_cancel]
    rfl

theorem square_of_uprightEdge {x : Cell k} {i j : Fin k} {z : ℤ} {p : Plaq k}
    (h : p ∈ uprightEdge x i j z) : bond p ∈ square (site x z) i.succ j.succ := by
  rcases h with h | h | h | h
  · rw [h]
    exact mem_square.2 (Or.inl rfl)
  · rw [h]
    refine mem_square.2 (Or.inr (Or.inl ?_))
    rw [site_side]
    rfl
  · rw [h]
    exact mem_square.2 (Or.inr (Or.inr (Or.inl rfl)))
  · rw [h]
    refine mem_square.2 (Or.inr (Or.inr (Or.inr ?_)))
    rw [site_side]
    rfl

theorem near_of_adjacent {p q : Plaq k} (h : Adjacent p q) : bond q ∈ Contours.near (bond p) := by
  rcases h with ⟨x, i, z, h₁, h₂⟩ | ⟨x, i, j, z, hij, h₁, h₂⟩
  · exact Contours.mem_near.2 ⟨_, _, _, (Fin.succ_ne_zero i).symm, square_of_flatEdge h₁,
      square_of_flatEdge h₂⟩
  · exact Contours.mem_near.2 ⟨_, _, _, fun e ↦ hij (Fin.succ_injective _ e),
      square_of_uprightEdge h₁, square_of_uprightEdge h₂⟩

/-- **Adjacent plaquettes are near, and conversely.** -/
theorem adjacent_iff_near {p q : Plaq k} : Adjacent p q ↔ bond q ∈ Contours.near (bond p) := by
  refine ⟨near_of_adjacent, fun h ↦ ?_⟩
  have h' := adjacent_of_near h
  rwa [plaq_bond, plaq_bond] at h'

end Plaquettes

/-! ## 3. A connected interface has no bubbles -/

section Interface

variable {a : Cell k → Col}

/-- Two plaquettes are joined by a chain of adjacent plaquettes of the configuration. -/
def Joined (a : Cell k → Col) (p q : Plaq k) : Prop :=
  Relation.ReflTransGen (fun p q ↦ p ∈ surface a ∧ q ∈ surface a ∧ Adjacent p q) p q

theorem adjacent_comm {p q : Plaq k} (h : Adjacent p q) : Adjacent q p := by
  rcases h with ⟨x, i, z, h₁, h₂⟩ | ⟨x, i, j, z, hij, h₁, h₂⟩
  · exact Or.inl ⟨x, i, z, h₂, h₁⟩
  · exact Or.inr ⟨x, i, j, z, hij, h₂, h₁⟩

theorem Joined.symm {p q : Plaq k} (h : Joined a p q) : Joined a q p := by
  unfold Joined at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h₂ ih => exact Relation.ReflTransGen.head ⟨h₂.2.1, h₂.1, adjacent_comm h₂.2.2⟩ ih

theorem joined_of_flatEdge {x : Cell k} {i : Fin k} {z : ℤ} {p q : Plaq k} (hp : p ∈ surface a)
    (hq : q ∈ surface a) (h₁ : p ∈ flatEdge x i z) (h₂ : q ∈ flatEdge x i z) : Joined a p q :=
  Relation.ReflTransGen.single ⟨hp, hq, Or.inl ⟨x, i, z, h₁, h₂⟩⟩

/-- A column changes at some height. -/
theorem exists_change {c : Col} (hc : IsColumn c) : ∃ z, c (z - 1) ≠ c z := by
  by_contra hcon
  obtain ⟨m, hm⟩ := hc.below
  obtain ⟨m', hm'⟩ := hc.above
  have hall : ∀ n : ℕ, c (m - 1 + n) = 1 := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact hm _ (sub_one_lt m)
    | succ n ih =>
      have h₁ : c (m - 1 + (n + 1 : ℕ) - 1) = c (m - 1 + (n + 1 : ℕ)) := by
        by_contra hne
        exact hcon ⟨_, hne⟩
      have e : m - 1 + ((n + 1 : ℕ) : ℤ) - 1 = m - 1 + (n : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rw [← h₁, e]
      exact ih
  have h₁ := hall (m' - m + 1).toNat
  have h₂ : m' ≤ m - 1 + ((m' - m + 1).toNat : ℤ) := by omega
  rw [hm' _ h₂] at h₁
  exact zero_ne_one h₁

theorem noBubble_of_isInterface (hk : 1 ≤ k) (ha : ∀ x, IsColumn (a x)) (h : IsInterface a) :
    Contours.NoBubble (bd (spinsOf a)) := by
  have h01 : ∀ x z, a x z = 0 ∨ a x z = 1 := fun x ↦ (ha x).zero_or_one
  intro Q hQ
  by_contra hne
  obtain ⟨b₀, hb₀⟩ := Finset.ne_empty_iff_nonempty.1 hne
  -- all plaquettes belong to `Q`
  have hall : ∀ p ∈ surface a, bond p ∈ Q := by
    intro p hp
    have hp₀ : plaq b₀ ∈ surface a := (mem_surface_iff h01 b₀).2 (hQ b₀ hb₀).1
    have h₁ := h _ hp₀ p hp
    induction h₁ with
    | refl =>
      rw [bond_plaq]
      exact hb₀
    | @tail q r _ h₂ ih =>
      have hq := ih h₂.1
      by_contra hr
      exact (bond_iff h01 r).2 hp ((hQ _ hq).2 _ (near_of_adjacent h₂.2.2) hr)
  -- but there are infinitely many
  choose z hz using fun x ↦ exists_change (ha x)
  have hinj : Function.Injective fun n : ℕ ↦
      bond (.hor (Pi.single ⟨0, hk⟩ (n : ℤ) : Cell k) (z (Pi.single ⟨0, hk⟩ (n : ℤ)))) := by
    intro n n' e
    have e₁ : plaq (bond _) = plaq (bond _) := congrArg plaq e
    rw [plaq_bond, plaq_bond] at e₁
    have e₂ : (Pi.single ⟨0, hk⟩ (n : ℤ) : Cell k) = Pi.single ⟨0, hk⟩ (n' : ℤ) :=
      (Plaq.hor.inj e₁).1
    have e₃ := congrFun e₂ ⟨0, hk⟩
    rw [Pi.single_eq_same, Pi.single_eq_same] at e₃
    exact_mod_cast e₃
  have hinf : (Q : Set (Bond (k + 1))).Infinite :=
    Set.infinite_of_injective_forall_mem hinj fun n ↦
      Finset.mem_coe.2 (hall _ (hz (Pi.single ⟨0, hk⟩ (n : ℤ))))
  exact hinf Q.finite_toSet

end Interface

/-! ## 4. The complement of a cube is connected -/

section Cube

/-- A property that does not change along a line. -/
theorem line_iff {φ : Cell k → Prop} {x : Cell k} {i : Fin k}
    (h : ∀ s : ℤ, φ (Function.update x i s) ↔ φ (Function.update x i (s + 1))) (s t : ℤ) :
    φ (Function.update x i s) ↔ φ (Function.update x i t) := by
  have h₀ : ∀ t : ℤ, φ (Function.update x i 0) ↔ φ (Function.update x i t) := by
    intro t
    induction t using Int.induction_on with
    | zero => exact Iff.rfl
    | succ n ih => exact ih.trans (h _)
    | pred n ih =>
      have h₁ := h (-(n : ℤ) - 1)
      rw [sub_add_cancel] at h₁
      exact ih.trans h₁.symm
  exact (h₀ s).symm.trans (h₀ t)

theorem update_add (x : Cell k) (i : Fin k) (s : ℤ) :
    Function.update x i s + dir i = Function.update x i (s + 1) := by
  funext j
  change Function.update x i s j + (Pi.single i 1 : Cell k) j = _
  by_cases h : j = i
  · rw [h, Function.update_self, Function.update_self, Pi.single_eq_same]
  · rw [Function.update_of_ne h, Function.update_of_ne h, Pi.single_eq_of_ne h, add_zero]

/-- **The complement of a cube is connected**, in dimension `k ≥ 2`. -/
theorem far_iff_far (hk : 2 ≤ k) {R : ℤ} {φ : Cell k → Prop}
    (h : ∀ x i, (∃ j, R < |x j|) → (∃ j, R < |(x + dir i) j|) → (φ x ↔ φ (x + dir i)))
    {x y : Cell k} (hx : ∃ j, R < |x j|) (hy : ∃ j, R < |y j|) : φ x ↔ φ y := by
  -- each cell far away is joined to the cell with all coordinates `|R| + 1`
  obtain ⟨N, hN⟩ : ∃ N : ℤ, R < |N| :=
    ⟨|R| + 1, ((le_abs_self R).trans_lt (lt_add_one _)).trans_le (le_abs_self _)⟩
  have hmove : ∀ (x : Cell k) (i j : Fin k) (s : ℤ), j ≠ i → R < |x j| →
      (φ x ↔ φ (Function.update x i s)) := by
    intro x i j s hji hj
    have h₁ : ∀ t : ℤ, ∃ j, R < |Function.update x i t j| := by
      intro t
      refine ⟨j, ?_⟩
      rw [Function.update_of_ne hji]
      exact hj
    have h₂ := line_iff (φ := φ) (x := x) (i := i) (fun t ↦ by
      have h₃ := h (Function.update x i t) i (h₁ t)
      rw [update_add] at h₃
      exact h₃ (h₁ (t + 1))) (x i) s
    rwa [Function.update_eq_self] at h₂
  have hmain : ∀ x : Cell k, (∃ j, R < |x j|) → (φ x ↔ φ fun _ ↦ N) := by
    rintro x ⟨j, hj⟩
    have h₁ : ∀ s : Finset (Fin k), j ∉ s → (φ x ↔ φ fun l ↦ if l ∈ s then N else x l) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        have e : (fun l : Fin k ↦ if l ∈ (∅ : Finset (Fin k)) then N else x l) = x :=
          funext fun l ↦ ite_eq_right (Finset.notMem_empty l)
        rw [e]
      | insert i s _ ih =>
        intro hjs
        have hji : j ≠ i := fun e ↦ hjs (by rw [e]; exact Finset.mem_insert_self _ _)
        have hjs' : j ∉ s := fun e ↦ hjs (Finset.mem_insert_of_mem e)
        have e : (fun l : Fin k ↦ if l ∈ insert i s then N else x l) =
            Function.update (fun l ↦ if l ∈ s then N else x l) i N := by
          funext l
          by_cases hl : l = i
          · rw [hl, Function.update_self, ite_eq_left (Finset.mem_insert_self _ _)]
          · rw [Function.update_of_ne hl]
            refine if_congr ?_ rfl rfl
            rw [Finset.mem_insert, or_iff_right hl]
        rw [e]
        refine (ih hjs').trans (hmove _ i j N hji ?_)
        rw [ite_eq_right hjs']
        exact hj
    haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
    obtain ⟨i, hi⟩ := exists_ne j
    have h₂ := h₁ (Finset.univ.erase j) (Finset.notMem_erase j _)
    have h₃ := hmove (fun l ↦ if l ∈ Finset.univ.erase j then N else x l) j i N hi (by
      rw [ite_eq_left (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)]
      exact hN)
    have e : Function.update (fun l ↦ if l ∈ Finset.univ.erase j then N else x l) j N =
        fun _ ↦ N := by
      funext l
      by_cases hl : l = j
      · rw [hl, Function.update_self]
      · exact (Function.update_of_ne hl _ _).trans
          (ite_eq_left (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩))
    rw [e] at h₃
    exact h₂.trans h₃
  exact (hmain x hx).trans (hmain y hy).symm

end Cube

/-! ## 5. A configuration without bubbles is a connected interface -/

section Converse

variable {a : Cell k → Col} {g : Cell k → ℤ}

theorem flat_below {h z : ℤ} (hz : z < h) : flat h z = 1 := ite_eq_left hz

theorem flat_above {h z : ℤ} (hz : h ≤ z) : flat h z = 0 := ite_eq_right (not_lt.2 hz)

theorem hor_mem {x : Cell k} {h : ℤ} (e : a x = flat h) : Plaq.hor x h ∈ surface a := by
  change a x (h - 1) ≠ a x h
  rw [e, flat_below (sub_one_lt h), flat_above le_rfl]
  exact one_ne_zero

theorem eq_of_hor_mem {x : Cell k} {h z : ℤ} (e : a x = flat h) (hz : Plaq.hor x z ∈ surface a) :
    z = h := by
  change a x (z - 1) ≠ a x z at hz
  rw [e] at hz
  by_contra hne
  refine hz ?_
  rcases lt_or_gt_of_ne hne with h₁ | h₁
  · rw [flat_below h₁, flat_below ((sub_one_lt z).trans h₁)]
  · rw [flat_above h₁.le, flat_above (show h ≤ z - 1 by omega)]

/-- The vertical plaquettes over a face at consecutive heights are joined. -/
theorem joined_ver {x : Cell k} {i : Fin k} {l u : ℤ}
    (h : ∀ z, l ≤ z → z < u → Plaq.ver x i z ∈ surface a) {z : ℤ} (hz : l ≤ z) (hzu : z < u) :
    Joined a (.ver x i l) (.ver x i z) := by
  have key : ∀ n : ℕ, l + n < u → Joined a (.ver x i l) (.ver x i (l + n)) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.cast_zero, add_zero]
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro hn
      have h₁ : l + (n : ℤ) < u := by
        rw [Nat.cast_add, Nat.cast_one] at hn
        linarith
      have e : l + (n : ℤ) = l + ((n + 1 : ℕ) : ℤ) - 1 := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      refine Relation.ReflTransGen.trans (ih h₁) ?_
      refine joined_of_flatEdge (x := x) (i := i) (z := l + ((n + 1 : ℕ) : ℤ))
        (h _ (by omega) h₁)
        (h _ (by omega) hn) ?_ ?_
      · rw [e]
        exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  obtain ⟨n, e⟩ : ∃ n : ℕ, z = l + n := ⟨(z - l).toNat, by omega⟩
  rw [e] at hzu ⊢
  exact key n hzu

/-- Across a face between two regular columns everything is joined. -/
theorem joined_face {x : Cell k} {i : Fin k} {h h' : ℤ} (e : a x = flat h)
    (e' : a (x + dir i) = flat h') : Joined a (.hor x h) (.hor (x + dir i) h') ∧
      ∀ z, Plaq.ver x i z ∈ surface a → Joined a (.hor x h) (.ver x i z) := by
  have hver : ∀ z, Plaq.ver x i z ∈ surface a ↔ flat h z ≠ flat h' z := by
    intro z
    change a x z ≠ a (x + dir i) z ↔ _
    rw [e, e']
  have m₁ := hor_mem e
  have m₂ := hor_mem e'
  rcases lt_trichotomy h h' with hlt | heq | hgt
  · -- the loud heights are those from `h` to `h' - 1`
    have hmem : ∀ z, h ≤ z → z < h' → Plaq.ver x i z ∈ surface a := by
      intro z hz hz'
      rw [hver, flat_above hz, flat_below hz']
      exact zero_ne_one
    have h₁ : Joined a (.hor x h) (.ver x i h) :=
      joined_of_flatEdge m₁ (hmem h le_rfl hlt) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl)))
    have h₂ : ∀ z, h ≤ z → z < h' → Joined a (.hor x h) (.ver x i z) := fun z hz hz' ↦
      Relation.ReflTransGen.trans h₁ (joined_ver hmem hz hz')
    refine ⟨Relation.ReflTransGen.trans (h₂ (h' - 1) (by omega) (by omega)) ?_, fun z hz ↦ ?_⟩
    · exact joined_of_flatEdge (hmem _ (by omega) (by omega)) m₂ (Or.inr (Or.inr (Or.inl rfl)))
        (Or.inr (Or.inl rfl))
    · rw [hver] at hz
      by_cases hz₁ : h ≤ z
      · by_cases hz₂ : z < h'
        · exact h₂ z hz₁ hz₂
        · exact absurd (by rw [flat_above hz₁, flat_above (not_lt.1 hz₂)]) hz
      · have hz₂ := not_le.1 hz₁
        exact absurd (by rw [flat_below hz₂, flat_below (hz₂.trans hlt)]) hz
  · refine ⟨?_, fun z hz ↦ ?_⟩
    · rw [← heq] at m₂ ⊢
      exact joined_of_flatEdge m₁ m₂ (Or.inl rfl) (Or.inr (Or.inl rfl))
    · rw [hver, heq] at hz
      exact absurd rfl hz
  · -- the loud heights are those from `h'` to `h - 1`
    have hmem : ∀ z, h' ≤ z → z < h → Plaq.ver x i z ∈ surface a := by
      intro z hz hz'
      rw [hver, flat_above hz, flat_below hz']
      exact one_ne_zero
    have h₁ : Joined a (.hor x h) (.ver x i (h - 1)) :=
      joined_of_flatEdge m₁ (hmem _ (by omega) (by omega)) (Or.inl rfl)
        (Or.inr (Or.inr (Or.inl rfl)))
    have h₀ : Joined a (.hor x h) (.ver x i h') :=
      Relation.ReflTransGen.trans h₁ (joined_ver hmem (by omega) (by omega)).symm
    have h₂ : ∀ z, h' ≤ z → z < h → Joined a (.hor x h) (.ver x i z) := fun z hz hz' ↦
      Relation.ReflTransGen.trans h₀ (joined_ver hmem hz hz')
    refine ⟨Relation.ReflTransGen.trans h₀ ?_, fun z hz ↦ ?_⟩
    · exact joined_of_flatEdge (hmem _ le_rfl hgt) m₂ (Or.inr (Or.inr (Or.inr rfl)))
        (Or.inr (Or.inl rfl))
    · rw [hver] at hz
      by_cases hz₁ : h' ≤ z
      · by_cases hz₂ : z < h
        · exact h₂ z hz₁ hz₂
        · exact absurd (by rw [flat_above hz₁, flat_above (not_lt.1 hz₂)]) hz
      · have hz₂ := not_le.1 hz₁
        exact absurd (by rw [flat_below hz₂, flat_below (hz₂.trans hgt)]) hz

/-- Two columns differ at finitely many heights only. -/
theorem finite_ne {c c' : Col} (hc : IsColumn c) (hc' : IsColumn c') : {z | c z ≠ c' z}.Finite := by
  obtain ⟨m, hm⟩ := hc.below
  obtain ⟨n, hn⟩ := hc.above
  obtain ⟨m', hm'⟩ := hc'.below
  obtain ⟨n', hn'⟩ := hc'.above
  refine (Set.finite_Icc (min m m') (max n n')).subset fun z hz ↦ ?_
  by_contra hcon
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hcon
  refine hz ?_
  rcases hcon with h | h
  · rw [hm z (h.trans_le (min_le_left _ _)), hm' z (h.trans_le (min_le_right _ _))]
  · rw [hn z ((le_max_left _ _).trans h.le), hn' z ((le_max_right _ _).trans h.le)]

theorem isColumn_down {c : Col} (hc : IsColumn c) : IsColumn fun z ↦ c (z - 1) := by
  obtain ⟨m, hm⟩ := hc.below
  obtain ⟨n, hn⟩ := hc.above
  exact ⟨fun z ↦ hc.zero_or_one _, ⟨m, fun z hz ↦ hm _ ((sub_one_lt z).trans hz)⟩,
    ⟨n + 1, fun z hz ↦ hn _ (by omega)⟩⟩

theorem isInterface_of_noBubble (hk : 2 ≤ k) (ha : IsConfig g a)
    (h : Contours.NoBubble (bd (spinsOf a))) : IsInterface a := by
  classical
  have h01 : ∀ x z, a x z = 0 ∨ a x z = 1 := fun x ↦ (ha.column x).zero_or_one
  obtain ⟨R, _, hR⟩ := Contours.exists_bound ha.finite.toFinset
  have hflat : ∀ x : Cell k, (∃ j, R < |x j|) → a x = flat (g x) := by
    rintro x ⟨j, hj⟩
    by_contra hne
    exact absurd (hR x (ha.finite.mem_toFinset.2 hne) j) (not_le.2 hj)
  -- all plaquettes far away are joined to `p₀`
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Cell k, ∃ j, R < |x₀ j| := by
    refine ⟨fun _ ↦ R + 1, ⟨0, by omega⟩, ?_⟩
    exact (lt_add_one R).trans_le (le_abs_self _)
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Plaq k, p₀ = .hor x₀ (g x₀) := ⟨_, rfl⟩
  have hfar : ∀ x : Cell k, (∃ j, R < |x j|) → Joined a p₀ (.hor x (g x)) := by
    intro x hx
    have h₁ := far_iff_far hk (φ := fun x ↦ Joined a p₀ (.hor x (g x))) (fun x i hx hx' ↦ by
      have h₂ := (joined_face (hflat x hx) (hflat _ hx')).1
      exact ⟨fun h₃ ↦ Relation.ReflTransGen.trans h₃ h₂,
        fun h₃ ↦ Relation.ReflTransGen.trans h₃ h₂.symm⟩) hx₀ hx
    refine h₁.1 ?_
    rw [hp₀]
    exact Relation.ReflTransGen.refl
  -- the others are finitely many
  have hbox : {x : Cell k | ∀ j, |x j| ≤ R + 1}.Finite := by
    refine (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-(R + 1)) (R + 1)).finite_toSet.subset ?_
    intro x hx
    exact Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun j ↦ Finset.mem_Icc.2 (abs_le.1 (hx j)))
  have hrest : {p | p ∈ surface a ∧ ¬ Joined a p₀ p}.Finite := by
    refine (hbox.biUnion (t := fun x ↦ (Plaq.hor x '' {z | a x (z - 1) ≠ a x z}) ∪
      ⋃ i : Fin k, Plaq.ver x i '' {z | a x z ≠ a (x + dir i) z}) fun x _ ↦ ?_).subset ?_
    · refine Set.Finite.union ?_ (Set.finite_iUnion fun i ↦ ?_)
      · exact (finite_ne (isColumn_down (ha.column x)) (ha.column x)).image _
      · exact (finite_ne (ha.column x) (ha.column _)).image _
    · rintro p ⟨hp, hpj⟩
      have hnear : ∀ (x : Cell k) (i : Fin k), ¬ ((∃ j, R < |x j|) ∧ ∃ j, R < |(x + dir i) j|) →
          ∀ j, |x j| ≤ R + 1 := by
        intro x i hno j
        by_contra hj
        rw [not_le] at hj
        have hx : ∃ j, R < |x j| := ⟨j, (lt_add_one R).trans hj⟩
        refine hno ⟨hx, j, ?_⟩
        have h₁ : |x j| ≤ |(x + dir i) j| + 1 := by
          have h₂ : (x + dir i) j = x j + (dir i : Cell k) j := rfl
          have h₃ : (dir i : Cell k) j = 0 ∨ (dir i : Cell k) j = 1 := by
            change (Pi.single i 1 : Cell k) j = 0 ∨ (Pi.single i 1 : Cell k) j = 1
            by_cases hji : j = i
            · exact Or.inr (by rw [hji, Pi.single_eq_same])
            · exact Or.inl (Pi.single_eq_of_ne hji _)
          have h₄ := abs_le.1 (le_refl |(x + dir i) j|)
          rw [h₂] at h₄ ⊢
          refine abs_le.2 ⟨?_, ?_⟩
          · rcases h₃ with h₃ | h₃ <;> linarith [h₄.1]
          · rcases h₃ with h₃ | h₃ <;> linarith [h₄.2]
        linarith
      cases p with
      | hor x z =>
        refine Set.mem_biUnion (x := x) ?_ (Or.inl ⟨z, hp, rfl⟩)
        intro j
        by_contra hj
        rw [not_le] at hj
        have hx : ∃ j, R < |x j| := ⟨j, (lt_add_one R).trans hj⟩
        refine hpj ?_
        rw [eq_of_hor_mem (hflat x hx) hp]
        exact hfar x hx
      | ver x i z =>
        refine Set.mem_biUnion (x := x) (hnear x i fun hx ↦ hpj ?_)
          (Or.inr (Set.mem_iUnion.2 ⟨i, z, hp, rfl⟩))
        exact Relation.ReflTransGen.trans (hfar x hx.1)
          ((joined_face (hflat x hx.1) (hflat _ hx.2)).2 z hp)
  -- so they are an isolated part, and there are none
  have hempty := h (hrest.toFinset.image bond) (by
    intro b hb
    obtain ⟨p, hp, e⟩ := Finset.mem_image.1 hb
    obtain ⟨hp₁, hp₂⟩ := hrest.mem_toFinset.1 hp
    rw [← e]
    refine ⟨(bond_iff h01 p).2 hp₁, fun b' hb' hno ↦ ?_⟩
    by_contra hb₁
    have hq : plaq b' ∈ surface a := (mem_surface_iff h01 b').2 hb₁
    have hadj : Adjacent p (plaq b') := by
      have h₁ := adjacent_of_near hb'
      rwa [plaq_bond] at h₁
    refine hno (Finset.mem_image.2 ⟨plaq b', hrest.mem_toFinset.2 ⟨hq, fun h₁ ↦ hp₂ ?_⟩,
      bond_plaq b'⟩)
    exact Relation.ReflTransGen.tail h₁ ⟨hq, hp₁, adjacent_comm hadj⟩)
  have hall : ∀ p ∈ surface a, Joined a p₀ p := by
    intro p hp
    by_contra hpj
    have h₁ := Finset.mem_image_of_mem bond (hrest.mem_toFinset.2 ⟨hp, hpj⟩)
    rw [hempty] at h₁
    exact absurd h₁ (Finset.notMem_empty _)
  exact fun p hp q hq ↦ Relation.ReflTransGen.trans (hall p hp).symm (hall q hq)

/-- **The plaquettes of a configuration are connected if and only if no finite part of them is
isolated.** -/
theorem isInterface_iff_noBubble (hk : 2 ≤ k) (ha : IsConfig g a) :
    IsInterface a ↔ Contours.NoBubble (bd (spinsOf a)) :=
  ⟨noBubble_of_isInterface (one_le_two.trans hk) ha.column, isInterface_of_noBubble hk ha⟩

end Converse

/-! ## 6. Configurations with a given ground state -/

section Ground

theorem isColumn_flat (h : ℤ) : IsColumn (flat h) := by
  refine ⟨fun z ↦ ?_, ⟨h, fun z hz ↦ flat_below hz⟩, ⟨h, fun z hz ↦ flat_above hz⟩⟩
  by_cases hz : z < h
  · exact Or.inr (flat_below hz)
  · exact Or.inl (flat_above (not_lt.1 hz))

/-- The spins of the ground state with the heights `g`. -/
def ground (g : Cell k → ℤ) : Site (k + 1) → ZMod 2 :=
  spinsOf fun x ↦ flat (g x)

theorem columns_eq_iff {σ τ : Site (k + 1) → ZMod 2} {x : Cell k} {z : ℤ} :
    columns σ x z = columns τ x z ↔ σ (site x z) = τ (site x z) := by
  constructor
  · intro h
    have h' : (σ (site x z)).val = (τ (site x z)).val := Nat.cast_injective (R := ℤ) h
    exact ZMod.val_injective 2 h'
  · intro h
    change ((σ (site x z)).val : ℤ) = ((τ (site x z)).val : ℤ)
    rw [h]

/-- The columns differ from the ground state exactly at the sites in `W`. -/
theorem columns_spins_iff {g : Cell k → ℤ} {W : Finset (Site (k + 1))} {x : Cell k} {z : ℤ} :
    columns (Contours.spins (ground g) W) x z = flat (g x) z ↔ site x z ∉ W := by
  have h01 : ∀ (x : Cell k) (z : ℤ), flat (g x) z = 0 ∨ flat (g x) z = 1 := fun x ↦
    (isColumn_flat (g x)).zero_or_one
  have h₂ : columns (ground g) x z = flat (g x) z :=
    congrFun (congrFun (columns_spinsOf h01) x) z
  rw [← h₂, columns_eq_iff]
  change ground g (site x z) + Contours.ind W (site x z) = ground g (site x z) ↔ _
  constructor
  · intro h hm
    have h' : ground g (site x z) + Contours.ind W (site x z) = ground g (site x z) + 0 :=
      h.trans (add_zero _).symm
    exact Contours.ind_ne_zero.2 hm (add_left_cancel h')
  · intro hm
    rw [Contours.ind_of_notMem hm, add_zero]

/-- **Changing finitely many spins of the ground state gives a configuration.** -/
theorem isConfig_columns (g : Cell k → ℤ) (W : Finset (Site (k + 1))) :
    IsConfig g (columns (Contours.spins (ground g) W)) := by
  classical
  obtain ⟨R, _, hR⟩ := Contours.exists_bound W
  have hbox : ∀ (x : Cell k) (z : ℤ), R < |z| → site x z ∉ W := fun x z hz hmem ↦
    absurd (show |z| ≤ R from hR _ hmem 0) (not_le.2 hz)
  refine ⟨fun x ↦ ⟨columns_zero_or_one _ x, ⟨min (g x) (-R), fun z hz ↦ ?_⟩,
    ⟨max (g x) (R + 1), fun z hz ↦ ?_⟩⟩, ?_⟩
  · have h₁ : z < -R := hz.trans_le (min_le_right _ _)
    have h₂ : R < |z| := lt_abs.2 (Or.inr (by linarith))
    rw [columns_spins_iff.2 (hbox x z h₂), flat_below (hz.trans_le (min_le_left _ _))]
  · have h₁ : R + 1 ≤ z := (le_max_right _ _).trans hz
    have h₂ : R < |z| := lt_abs.2 (Or.inl (by linarith))
    rw [columns_spins_iff.2 (hbox x z h₂), flat_above ((le_max_left _ _).trans hz)]
  · refine (W.image fun y ↦ (Fin.tail y : Cell k)).finite_toSet.subset fun x hx ↦ ?_
    by_contra hcon
    refine hx (funext fun z ↦ columns_spins_iff.2 fun hmem ↦ hcon ?_)
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨site x z, hmem, rfl⟩)

/-- **Every configuration arises in this way from exactly one finite set of sites.** -/
theorem existsUnique_sites {g : Cell k → ℤ} {a : Cell k → Col} (ha : IsConfig g a) :
    ∃! W : Finset (Site (k + 1)), columns (Contours.spins (ground g) W) = a := by
  classical
  have hfin : {y : Site (k + 1) | a (Fin.tail y) (y 0) ≠ flat (g (Fin.tail y)) (y 0)}.Finite := by
    refine (ha.finite.biUnion (t := fun x ↦ site x '' {z | a x z ≠ flat (g x) z}) fun x _ ↦
      (finite_ne (ha.column x) (isColumn_flat (g x))).image _).subset fun y hy ↦ ?_
    obtain ⟨x, z, e⟩ := exists_site y
    rw [e] at hy ⊢
    have hy' : a x z ≠ flat (g x) z := hy
    have hx : a x ≠ flat (g x) := fun h ↦ hy' (congrFun h z)
    exact Set.mem_biUnion (x := x) hx ⟨z, hy', rfl⟩
  have hmem : ∀ x z, site x z ∈ hfin.toFinset ↔ a x z ≠ flat (g x) z := fun x z ↦
    hfin.mem_toFinset
  -- two values among `0` and `1` that both differ from a third one are equal
  have htwo : ∀ u v w : ℤ, (u = 0 ∨ u = 1) → (v = 0 ∨ v = 1) → (w = 0 ∨ w = 1) → u ≠ w → v ≠ w →
      u = v := by
    intro u v w hu hv hw h₁ h₂
    omega
  refine ⟨hfin.toFinset, ?_, fun W hW ↦ ?_⟩
  · funext x z
    by_cases h : a x z = flat (g x) z
    · rw [h]
      exact columns_spins_iff.2 fun h' ↦ (hmem x z).1 h' h
    · refine htwo _ _ (flat (g x) z) (columns_zero_or_one _ x z) ((ha.column x).zero_or_one z)
        ((isColumn_flat (g x)).zero_or_one z) (fun h' ↦ ?_) h
      exact columns_spins_iff.1 h' ((hmem x z).2 h)
  · refine Finset.ext fun y ↦ ?_
    obtain ⟨x, z, e⟩ := exists_site y
    rw [e, hmem, ← hW, ne_eq, columns_spins_iff, not_not]

/-- **Spins without bubbles are connected interfaces.** -/
theorem isInterface_columns_iff (hk : 2 ≤ k) (g : Cell k → ℤ) (W : Finset (Site (k + 1))) :
    IsInterface (columns (Contours.spins (ground g) W)) ↔
      Contours.NoBubble (bd (Contours.spins (ground g) W)) := by
  have h := isInterface_iff_noBubble hk (isConfig_columns g W)
  rwa [spinsOf_columns] at h

end Ground

end ColdIsing.Columns
