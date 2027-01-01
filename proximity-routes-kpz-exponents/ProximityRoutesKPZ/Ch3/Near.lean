/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Contacts
public import ProximityRoutesKPZ.Copy

/-!
# Chapter 3, (1.1) and (1.2): what a contact says about the delays

Two points of the map near a regular cell are joined cheaply. At a contact both sources therefore
reach the low point at nearly the same value, and the two costs to the right face, with their
delays, are nearly equal.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence

namespace ProximityRoutesKPZ
namespace Ch3

open Cut

variable {M : Map} {j L : ℕ} {q : ℤ × ℤ}

/-- A point of the map near a regular cell is joined to the fence of the cell. -/
lemma to_fence (h : Regular M j q) {u : ℂ} (hu : OnMap M u)
    (hd : dist u (xc q) ≤ 145 / 100 * sa j) :
    ∃ z ∈ Phi M (fenceOf M.V j (xc q)), Cheap M u z (sa j ^ 5 / 50) := by
  have a6 := sa_big j
  rcases hu.2 with he | hf
  · exact edge_to_Phi h hd hu.1 he
  obtain ⟨z, hz, -, c⟩ := face_to_Phi h hd hu.1 hf
  refine ⟨z, hz, c.mono ?_⟩
  have price := h.price
  have a2 : sa j ^ 2 ≤ sa j ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have := mul_le_mul_of_nonneg_right price (show 0 ≤ sa j by linarith)
  have e : sa j ^ 2 = sa j * sa j := by ring
  have : 0 ≤ sa j ^ 5 := pow_nonneg (by linarith) _
  linarith

/-- **(1.1)**: two points of the map near a regular cell are joined cheaply. -/
lemma cheap_near (h : Regular M j q) {u v : ℂ} (hu : OnMap M u) (hv : OnMap M v)
    (du : dist u (xc q) ≤ 145 / 100 * sa j) (dv : dist v (xc q) ≤ 145 / 100 * sa j) :
    Cheap M u v (sa j ^ 5 / 10) := by
  have a6 := sa_big j
  obtain ⟨z, hz, c⟩ := to_fence h hu du
  obtain ⟨z', hz', c'⟩ := to_fence h hv dv
  refine ((c.trans h.valid (Phi_joined h hz hz')).trans h.valid c'.symm).mono ?_
  have : 0 ≤ sa j ^ 5 := pow_nonneg (by linarith) _
  linarith

/-- The scale whose radius holds the window of a contact at the scale `L`. -/
def wide (L : ℕ) : ℕ := 7 * L + 173

lemma le_wide (L : ℕ) : L ≤ wide L := by unfold wide; omega

lemma window_le_wide (L : ℕ) : sa L ^ 7 ≤ sa (wide L) := by
  have e : sa (wide L) = (400 * 4 ^ 10 * 2 ^ 173) * 2 ^ (7 * L) := by
    rw [sa_eq]
    unfold wide
    rw [pow_add]
    ring
  have e' : sa L ^ 7 = (400 * 4 ^ 10) ^ 7 * 2 ^ (7 * L) := by
    rw [sa_eq, mul_pow, ← pow_mul, mul_comm L 7]
  rw [e, e']
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- A cell regular at the scale `L` is regular at the wider scale. -/
lemma regular_wide (h : Regular M L q) : Regular M (wide L) q :=
  ⟨h.valid, h.rule, h.general, h.locFin, Explore.reg_mono h.locFin (le_wide L) h.reg, h.centre,
    h.price.trans (sa_mono (le_wide L))⟩

/-- The cost between two points of the window of a contact. -/
noncomputable def gap (L : ℕ) : ℝ := sa (wide L) ^ 5 / 10

lemma gap_nonneg (L : ℕ) : 0 ≤ gap L := by
  have := sa_big (wide L)
  exact div_nonneg (pow_nonneg (by linarith) _) (by norm_num)

lemma cheap_window (h : Regular M L q) {u v : ℂ} (hu : OnMap M u) (hv : OnMap M v)
    (du : dist u (xc q) < sa L ^ 7) (dv : dist v (xc q) < sa L ^ 7) :
    Cheap M u v (gap L) := by
  have a := window_le_wide L
  have a6 := sa_big (wide L)
  exact cheap_near (regular_wide h) hu hv (by linarith) (by linarith)

/-- A cost to the right face is at most the cost to a point and the cost from there. -/
lemma toRight_le_add (h : Valid M) (conn : ∀ u v, OnMap M u → OnMap M v → Joined M u v)
    {o x : ℂ} (ho : OnMap M o) (hx : OnMap M x) :
    toRight M o ≤ d M o x + toRight M x := by
  have key : toRight M o - d M o x ≤ toRight M x := by
    have n0 := h.n_nonneg
    have mem : (⟨M.n, 0⟩ : ℂ) ∈ strip M := ⟨n0, le_rfl⟩
    refine le_csInf ⟨_, ⟨M.n, 0⟩, ⟨mem, rfl⟩, rfl⟩ ?_
    rintro _ ⟨y, ⟨ys, ye⟩, rfl⟩
    have my : OnMap M y := ⟨ys, Or.inr (Or.inr ye)⟩
    have := (toRight_le h o ys ye).trans (d_triangle h (conn o x ho hx) (conn x y hx my))
    linarith
  linarith

lemma onMap_source (h : Valid M) {o : ℂ} (ho : o.re = 0) : OnMap M o :=
  ⟨⟨ho.ge, ho.le.trans h.n_nonneg⟩, Or.inr (Or.inl ho)⟩

/-- **(1.2)**: at a contact both sources reach the low point at nearly its value. -/
lemma contact_low (h : Regular M L q) (conn : ∀ u v, OnMap M u → OnMap M v → Joined M u v)
    {S : Sources} (s1 : S.o₁.re = 0) (s2 : S.o₂.re = 0) {g : ℝ}
    (c : Contact M S (xc q) (sa L ^ 7) g) :
    ∃ x, OnMap M x ∧ dist x (xc q) < sa L ^ 7 ∧ pot M S x + toRight M x < best M S + g ∧
      d M S.o₁ x + S.c₁ ≤ pot M S x + 2 * gap L ∧
      d M S.o₂ x + S.c₂ ≤ pot M S x + 2 * gap L := by
  have hv := h.valid
  have m1 := onMap_source hv s1
  have m2 := onMap_source hv s2
  have g0 := gap_nonneg L
  obtain ⟨y1, my1, dy1, lt1⟩ := c.one
  obtain ⟨y2, my2, dy2, lt2⟩ := c.two
  obtain ⟨x, mx, dx, low⟩ := c.low
  refine ⟨x, mx, dx, low, ?_⟩
  have a1 := cheap_window h my1 mx dy1 dx
  have a2 := cheap_window h my2 mx dy2 dx
  have t1 : d M S.o₁ x ≤ d M S.o₁ y1 + gap L :=
    (d_triangle hv (conn _ _ m1 my1) a1.1).trans (add_le_add le_rfl a1.2)
  have t2 : d M S.o₂ x ≤ d M S.o₂ y2 + gap L :=
    (d_triangle hv (conn _ _ m2 my2) a2.1).trans (add_le_add le_rfl a2.2)
  have u1 : d M S.o₁ y2 ≤ d M S.o₁ x + gap L :=
    (d_triangle hv (conn _ _ m1 mx) a2.symm.1).trans (add_le_add le_rfl a2.symm.2)
  have u2 : d M S.o₂ y1 ≤ d M S.o₂ x + gap L :=
    (d_triangle hv (conn _ _ m2 mx) a1.symm.1).trans (add_le_add le_rfl a1.symm.2)
  unfold pot
  rcases le_total (d M S.o₁ x + S.c₁) (d M S.o₂ x + S.c₂) with e | e
  · rw [min_eq_left e]
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right e]
    exact ⟨by linarith, by linarith⟩

/-- The two costs to the right face, with their delays, nearly agree at a contact. So the delays
with a contact at one place form a set of bounded length. -/
lemma contact_delays (h : Regular M L q) (conn : ∀ u v, OnMap M u → OnMap M v → Joined M u v)
    {S : Sources} (s1 : S.o₁.re = 0) (s2 : S.o₂.re = 0) {g : ℝ}
    (c : Contact M S (xc q) (sa L ^ 7) g) :
    |(toRight M S.o₁ + S.c₁) - (toRight M S.o₂ + S.c₂)| ≤ g + 2 * gap L := by
  obtain ⟨x, mx, -, low, e1, e2⟩ := contact_low h conn s1 s2 c
  have hv := h.valid
  have t1 := toRight_le_add hv conn (onMap_source hv s1) mx
  have t2 := toRight_le_add hv conn (onMap_source hv s2) mx
  have b1 : best M S ≤ toRight M S.o₁ + S.c₁ := min_le_left _ _
  have b2 : best M S ≤ toRight M S.o₂ + S.c₂ := min_le_right _ _
  rw [abs_le]
  constructor <;> linarith

end Ch3
end ProximityRoutesKPZ
