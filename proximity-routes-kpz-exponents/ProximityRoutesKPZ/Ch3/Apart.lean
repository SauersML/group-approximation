/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch3.Trace

/-!
# The routes of one contact stay apart from those of another

The metric part of Lemma 1.1. Prefixes to points of different types have no common point. A point
of a prefix or of the tail of one contact, which lies in a disc around another contact with a very
different place, would give the two contacts very different values.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence

namespace ProximityRoutesKPZ
namespace Ch3

open Cut

variable {M : Map} {J L : ℕ} {q q' : ℤ × ℤ}

lemma dist_le_d (h : Valid M) {x y : ℂ} (hj : Joined M x y) : dist x y / M.μ ≤ d M x y :=
  le_d hj fun l hl => dist_le_cost h l x y hl.head hl.last

lemma dist_le_mul (h : Valid M) {x y : ℂ} (hj : Joined M x y) {c : ℝ} (hc : d M x y ≤ c) :
    dist x y ≤ M.μ * c := by
  have μ0 : 0 < M.μ := one_pos.trans_le h.one_le_μ
  have := (dist_le_d h hj).trans hc
  rwa [div_le_iff₀ μ0, mul_comm] at this

/-- The value changes by at most the cost of the way. -/
lemma pot_le (h : Valid M) (conn : ∀ u v, OnMap M u → OnMap M v → Joined M u v) {S : Sources}
    (s1 : S.o₁.re = 0) (s2 : S.o₂.re = 0) {x y : ℂ} (mx : OnMap M x) (my : OnMap M y) :
    pot M S y ≤ pot M S x + d M x y := by
  have t1 := d_triangle h (conn _ _ (onMap_source h s1) mx) (conn x y mx my)
  have t2 := d_triangle h (conn _ _ (onMap_source h s2) mx) (conn x y mx my)
  unfold pot
  rw [← min_add_add_right]
  exact min_le_min (by linarith) (by linarith)

/-- **Prefixes to points of different types have no common point**, if they are nearly shortest
within the margins of the types. -/
lemma types_apart (h : Valid M) (conn : ∀ u v, OnMap M u → OnMap M v → Joined M u v)
    {o o' y y' z : ℂ} {c c' ε : ℝ} (mo : OnMap M o) (mo' : OnMap M o')
    {l l' : List ℂ} (w : Walk M o y l) (w' : Walk M o' y' l') (my : OnMap M y)
    (my' : OnMap M y') (n : cost M l ≤ d M o y + ε) (n' : cost M l' ≤ d M o' y' + ε)
    (type : d M o y + c + ε < d M o' y + c') (type' : d M o' y' + c' + ε < d M o y' + c)
    (zl : z ∈ Trace l) (zl' : z ∈ Trace l') : False := by
  obtain ⟨p1, j1, j2⟩ := on_prefix h w n zl
  obtain ⟨p2, j3, j4⟩ := on_prefix h w' n' zl'
  have t1 := d_triangle h j1 j4
  have t2 := d_triangle h j3 j2
  linarith

/-- The data of one contact which the argument uses: the low point `x₀`, of value `r`, reached
from the sources, and a point `y` near it. -/
structure Site (M : Map) (S : Sources) (p : ℂ) (L : ℕ) (g : ℝ) (x₀ : ℂ) : Prop where
  map : OnMap M x₀
  near : dist x₀ p < sa L ^ 7
  low : pot M S x₀ + toRight M x₀ < best M S + g

/-- A point on a prefix of a contact has at most its value, less the way to the end. -/
lemma prefix_upper (h : Regular M L q) (conn : ∀ u v, OnMap M u → OnMap M v → Joined M u v)
    {S : Sources} (s1 : S.o₁.re = 0) (s2 : S.o₂.re = 0) {g ε c : ℝ} {x₀ o y z : ℂ}
    (site : Site M S (xc q) L g x₀) (pot_o : ∀ w, pot M S w ≤ d M o w + c)
    (my : OnMap M y) (dy : dist y (xc q) < sa L ^ 7) (type : d M o y + c ≤ pot M S y)
    {l : List ℂ} (w : Walk M o y l) (n : cost M l ≤ d M o y + ε) (zl : z ∈ Trace l) :
    pot M S z + d M z y ≤ pot M S x₀ + gap L + ε ∧ Joined M z y := by
  have hv := h.valid
  obtain ⟨p1, -, j2⟩ := on_prefix hv w n zl
  have a := cheap_window h site.map my site.near dy
  have b := pot_le hv conn s1 s2 site.map my
  have e := pot_o z
  exact ⟨by linarith [a.2], j2⟩

/-- A point on the tail of a contact has at least its value, plus the way from its low point. -/
lemma tail_lower (h : Regular M L q) (conn : ∀ u v, OnMap M u → OnMap M v → Joined M u v)
    {S : Sources} (s1 : S.o₁.re = 0) (s2 : S.o₂.re = 0) {g ε : ℝ} {x₀ e z : ℂ}
    (site : Site M S (xc q) L g x₀) {l : List ℂ} (w : Walk M x₀ e l) (es : e ∈ strip M)
    (ee : e.re = M.n) (n : cost M l ≤ toRight M x₀ + ε) (zl : z ∈ Trace l) :
    pot M S x₀ + d M x₀ z - g - ε ≤ pot M S z ∧ Joined M x₀ z ∧ OnMap M z := by
  have hv := h.valid
  obtain ⟨t1, j, mz⟩ := on_tail hv w es ee n zl
  have b := best_le hv conn s1 s2 mz
  have := site.low
  exact ⟨by linarith, j, mz⟩

/-- **The wrong discs**: a point of a prefix of one contact in the disc of radius `1.45 sa J`
around another forces the two places to be close. -/
lemma prefix_disc (h : Regular M L q) (hJ : Regular M J q') (LJ : sa L ^ 7 ≤ sa J)
    (conn : ∀ u v, OnMap M u → OnMap M v → Joined M u v) {S : Sources} (s1 : S.o₁.re = 0)
    (s2 : S.o₂.re = 0) {g ε c : ℝ} {x₀ x₀' o y z : ℂ} (site : Site M S (xc q) L g x₀)
    (site' : Site M S (xc q') L g x₀') (pot_o : ∀ w, pot M S w ≤ d M o w + c)
    (my : OnMap M y) (dy : dist y (xc q) < sa L ^ 7) (type : d M o y + c ≤ pot M S y)
    {l : List ℂ} (w : Walk M o y l) (n : cost M l ≤ d M o y + ε) (zl : z ∈ Trace l)
    (mz : OnMap M z) (dz : dist z (xc q') ≤ 145 / 100 * sa J) :
    dist (xc q) (xc q') ≤ sa L ^ 7 + 145 / 100 * sa J
      + M.μ * (pot M S x₀ - pot M S x₀' + gap L + ε + sa J ^ 5 / 10) := by
  have hv := h.valid
  obtain ⟨up, j⟩ := prefix_upper h conn s1 s2 site pot_o my dy type w n zl
  have a6 := sa_big J
  have near := cheap_near hJ mz site'.map dz
    (le_trans site'.near.le (by linarith))
  have b := pot_le hv conn s1 s2 mz site'.map
  have dzy : d M z y ≤ pot M S x₀ - pot M S x₀' + gap L + ε + sa J ^ 5 / 10 := by
    linarith [near.2]
  have key := dist_le_mul hv j dzy
  have t := dist_triangle4 (xc q) y z (xc q')
  rw [dist_comm (xc q) y, dist_comm y z] at t
  linarith

/-- The same for a point of the tail. -/
lemma tail_disc (h : Regular M L q) (hJ : Regular M J q') (LJ : sa L ^ 7 ≤ sa J)
    (conn : ∀ u v, OnMap M u → OnMap M v → Joined M u v) {S : Sources} (s1 : S.o₁.re = 0)
    (s2 : S.o₂.re = 0) {g ε : ℝ} {x₀ x₀' e z : ℂ} (site : Site M S (xc q) L g x₀)
    (site' : Site M S (xc q') L g x₀') {l : List ℂ} (w : Walk M x₀ e l) (es : e ∈ strip M)
    (ee : e.re = M.n) (n : cost M l ≤ toRight M x₀ + ε) (zl : z ∈ Trace l)
    (dz : dist z (xc q') ≤ 145 / 100 * sa J) :
    dist (xc q) (xc q') ≤ sa L ^ 7 + 145 / 100 * sa J
      + M.μ * (pot M S x₀' - pot M S x₀ + g + ε + sa J ^ 5 / 10) := by
  have hv := h.valid
  obtain ⟨lo, j, mz⟩ := tail_lower h conn s1 s2 site w es ee n zl
  have a6 := sa_big J
  have near := cheap_near hJ site'.map mz (le_trans site'.near.le (by linarith)) dz
  have b := pot_le hv conn s1 s2 site'.map mz
  have dxz : d M x₀ z ≤ pot M S x₀' - pot M S x₀ + g + ε + sa J ^ 5 / 10 := by
    linarith [near.2]
  have key := dist_le_mul hv j dxz
  have t := dist_triangle4 (xc q) x₀ z (xc q')
  rw [dist_comm (xc q) x₀] at t
  have := site.near
  linarith

end Ch3
end ProximityRoutesKPZ
