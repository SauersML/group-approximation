/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Dimension.Kernel

/-!
# The coboundary of the Rips complex of a group, as matrices over the crossed product

Invariant cochains are determined by their values on the simplices beginning at `1`. The
coboundary is a matrix over the crossed product on these, and it squares to zero.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

namespace RankOneMERigidity.Lib.Dim

open MeasureTheory Finset

variable {Y : Type} [MeasurableSpace Y] {G : Type} [Group G] [MulAction G Y]
  [MeasurableConstSMul G Y]

/-- A set of pairs which may lie in a common simplex, invariant and with finite neighbourhoods. -/
structure Scale (G : Type) [Group G] where
  near : G → G → Prop
  mul : ∀ s a b : G, near (s * a) (s * b) ↔ near a b
  finite : {g : G | near 1 g}.Finite

variable (R : Scale G)

/-- The simplices with `n + 1` vertices beginning at `1`. -/
def Simp (n : ℕ) : Type :=
  {x : Fin (n + 1) → G // x 0 = 1 ∧ ∀ i j, R.near (x i) (x j)}

instance (n : ℕ) : Finite (Simp R n) := by
  have h : {x : Fin (n + 1) → G | x 0 = 1 ∧ ∀ i j, R.near (x i) (x j)}.Finite := by
    refine (Set.Finite.pi' fun _ : Fin (n + 1) => R.finite).subset fun x hx i => ?_
    have h := hx.2 0 i
    rwa [hx.1] at h
  exact h.to_subtype

noncomputable instance (n : ℕ) : Fintype (Simp R n) := Fintype.ofFinite _

/-- The `i`-th face, moved to begin at `1`. -/
def face {n : ℕ} (x : Simp R (n + 1)) (i : Fin (n + 2)) : Simp R n :=
  ⟨fun j => (x.1 (i.succAbove 0))⁻¹ * x.1 (i.succAbove j), inv_mul_cancel _,
    fun a b => (R.mul _ _ _).2 (x.2.2 _ _)⟩

/-- The constant function. -/
def Bdd.const (c : ℂ) : Bdd Y := ⟨fun _ => c, measurable_const, ‖c‖, fun _ => le_rfl⟩

open Classical in
/-- The coboundary. -/
noncomputable def cobd (n : ℕ) : Kern Y G (Simp R (n + 1)) (Simp R n) := fun x z =>
  (List.finRange (n + 2)).flatMap fun i =>
    if face R x i = z then [⟨Bdd.const ((-1) ^ (i : ℕ)), x.1 (i.succAbove 0)⟩] else []

theorem cobd_act (n : ℕ) (v : Simp R n → Y → G → ℂ) (x : Simp R (n + 1)) (y : Y) (h : G) :
    (cobd (Y := Y) R n).act v x y h =
      ∑ i : Fin (n + 2), (-1) ^ (i : ℕ) *
        v (face R x i) ((x.1 (i.succAbove 0))⁻¹ • y) ((x.1 (i.succAbove 0))⁻¹ * h) := by
  classical
  unfold Kern.act cobd
  have e : ∀ z : Simp R n, (((List.finRange (n + 2)).flatMap fun i =>
      if face R x i = z then
        [(⟨Bdd.const ((-1) ^ (i : ℕ)), x.1 (i.succAbove 0)⟩ : Mono Y G)] else []).map
        fun a => a.fn.f y * v z (a.g⁻¹ • y) (a.g⁻¹ * h)).sum =
      ∑ i : Fin (n + 2), if face R x i = z then
        (-1) ^ (i : ℕ) *
          v z ((x.1 (i.succAbove 0))⁻¹ • y) ((x.1 (i.succAbove 0))⁻¹ * h) else 0 := by
    intro z
    rw [sum_map_flatMap, Fin.sum_univ_def]
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    split_ifs <;> simp [Bdd.const]
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq, if_pos (mem_univ _)]

/-- The invariant cochain on all simplices given by its values on those beginning at `1`. -/
def spread {n : ℕ} (v : Simp R n → Y → G → ℂ) (y : Y) (h : G) (w : Fin (n + 1) → G)
    (hw : ∀ i j, R.near (w i) (w j)) : ℂ :=
  v ⟨fun j => (w 0)⁻¹ * w j, inv_mul_cancel _, fun a b => (R.mul _ _ _).2 (hw a b)⟩
    ((w 0)⁻¹ • y) ((w 0)⁻¹ * h)

theorem spread_act (n : ℕ) (v : Simp R n → Y → G → ℂ) (y : Y) (h : G) (w : Fin (n + 2) → G)
    (hw : ∀ i j, R.near (w i) (w j)) :
    spread R ((cobd (Y := Y) R n).act v) y h w hw =
      ∑ i : Fin (n + 2), (-1) ^ (i : ℕ) *
        spread R v y h (w ∘ i.succAbove) fun a b => hw _ _ := by
  unfold spread
  rw [cobd_act]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  have e : ∀ u : G, (w 0)⁻¹ * w (i.succAbove 0) = u → u⁻¹ * (w 0)⁻¹ = (w (i.succAbove 0))⁻¹ := by
    rintro u rfl
    group
  congr 1
  · exact Subtype.ext (funext fun j => by
      change ((w 0)⁻¹ * w (i.succAbove 0))⁻¹ * ((w 0)⁻¹ * w (i.succAbove j)) =
        (w (i.succAbove 0))⁻¹ * w (i.succAbove j)
      group)
  · change ((w 0)⁻¹ * w (i.succAbove 0))⁻¹ • (w 0)⁻¹ • y = (w (i.succAbove 0))⁻¹ • y
    rw [smul_smul, e _ rfl]
  · change ((w 0)⁻¹ * w (i.succAbove 0))⁻¹ * ((w 0)⁻¹ * h) = (w (i.succAbove 0))⁻¹ * h
    rw [← mul_assoc, e _ rfl]

end RankOneMERigidity.Lib.Dim
