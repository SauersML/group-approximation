/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Construction.Complex
public import BorsukMutualDomination.Construction.StraightLines

/-!
# The complex of a finite presentation in a normed space

For finitely many letters and words the complex `PC rel` is embedded in the normed space
`(S → ℝ²) × (R → ℝ × ℝ²)`, inside a union of finitely many convex sets that can be pushed onto it.
The files in `DimensionTwo` make a finite simplicial complex out of this.

* The loop of the letter `s` goes once around a triangle in the plane of `s` (`triLoop`).
* A point `v` of the square `[-1, 1]²` of the relator `r` is written `v = m p` with
  `m = max ‖v‖ (1/2)`.  Let `s = 2 m - 1`, and let `x` be the point of the boundary word at `p`.
  Then `v` goes to `join r s x p`, which is `s x` in the first factor and `(1 - s) (1, p)` at the
  place `r` in the second.  So the inner half of the square is a flat disc, and the outer half joins
  its boundary to the boundary word.  This is the embedding `emb rel`.
* The convex sets are the edges of the triangles (`edge`), parts of the flat discs (`plate`), and
  for each piece of the boundary of a square on which the word runs along one edge the join of that
  piece with this edge.  In such a join the point `x` is free.  The map `retr rel` pushes the union
  onto the image of the complex, along straight lines.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination.Construction

open ContinuousMap
open scoped unitInterval

noncomputable section

namespace Triangulate

/-! ## A triangle for each letter -/

section Triangle

/-- The first coordinate of the loop around the triangle. -/
def planeX (t : ℝ) : ℝ := min t (1 - t)

/-- The second coordinate of the loop around the triangle. -/
def planeY (t : ℝ) : ℝ := max 0 (min (2 * t - 1) (2 - 2 * t))

theorem continuous_planeX : Continuous planeX :=
  Continuous.min (f := fun t : ℝ ↦ t) (g := fun t : ℝ ↦ 1 - t) (by fun_prop) (by fun_prop)

theorem continuous_planeY : Continuous planeY :=
  Continuous.max (f := fun _ : ℝ ↦ 0) (g := fun t : ℝ ↦ min (2 * t - 1) (2 - 2 * t))
    continuous_const
    (Continuous.min (f := fun t : ℝ ↦ 2 * t - 1) (g := fun t : ℝ ↦ 2 - 2 * t) (by fun_prop)
      (by fun_prop))

theorem planeX_low {t : ℝ} (h : t ≤ 1 / 2) : planeX t = t := min_eq_left (by linarith)

theorem planeX_high {t : ℝ} (h : 1 / 2 ≤ t) : planeX t = 1 - t := min_eq_right (by linarith)

theorem planeY_low {t : ℝ} (h : t ≤ 1 / 2) : planeY t = 0 :=
  max_eq_left ((min_le_left _ _).trans (by linarith))

theorem planeY_mid {t : ℝ} (h : 1 / 2 ≤ t) (h' : t ≤ 3 / 4) : planeY t = 2 * t - 1 := by
  rw [planeY, min_eq_left (by linarith), max_eq_right (by linarith)]

theorem planeY_high {t : ℝ} (h : 3 / 4 ≤ t) (h' : t ≤ 1) : planeY t = 2 - 2 * t := by
  rw [planeY, min_eq_right (by linarith), max_eq_right (by linarith)]

theorem planeX_pos {t : ℝ} (h : 0 < t) (h' : t < 1) : 0 < planeX t :=
  lt_min h (by linarith)

theorem planeY_pos {t : ℝ} (h : 1 / 2 < t) (h' : t < 1) : 0 < planeY t :=
  lt_max_of_lt_right (lt_min (by linarith) (by linarith))

/-- The loop passes each point of the triangle once. -/
theorem plane_injective {s t : ℝ} (hs1 : s < 1) (ht1 : t < 1)
    (hX : planeX s = planeX t) (hY : planeY s = planeY t) : s = t := by
  rcases le_or_gt s (1 / 2) with hs | hs <;> rcases le_or_gt t (1 / 2) with ht | ht
  · rwa [planeX_low hs, planeX_low ht] at hX
  · have h := planeY_pos ht ht1
    rw [← hY, planeY_low hs] at h
    exact absurd h (lt_irrefl _)
  · have h := planeY_pos hs hs1
    rw [hY, planeY_low ht] at h
    exact absurd h (lt_irrefl _)
  · rw [planeX_high hs.le, planeX_high ht.le] at hX
    linarith

variable {S : Type*}

/-- A point of the wedge is the base point or an inner point of a loop. -/
theorem wedge_cases (w : Wedge S) :
    w = Wedge.pt S ∨ ∃ (s : S) (t : I), w = Wedge.loop s t ∧ 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  obtain ⟨⟨⟩ | ⟨s, t⟩⟩ := w
  · exact Or.inl rfl
  · by_cases h0 : t = 0
    · subst h0
      exact Or.inl (Quot.sound (.zero s))
    · by_cases h1 : t = 1
      · subst h1
        exact Or.inl (Quot.sound (.one s))
      · exact Or.inr ⟨s, t, rfl, lt_of_le_of_ne t.2.1 fun h ↦ h0 (Subtype.ext h.symm),
          lt_of_le_of_ne t.2.2 fun h ↦ h1 (Subtype.ext h)⟩

variable [DecidableEq S]

/-- The loop around the triangle in the plane of `s`. -/
def triLoop (s : S) : Path (0 : S → ℝ × ℝ) 0 where
  toFun t := Pi.single s (planeX t, planeY t)
  continuous_toFun := (continuous_single s).comp
    ((continuous_planeX.comp continuous_subtypeVal).prodMk
      (continuous_planeY.comp continuous_subtypeVal))
  source' := by
    have h : ((0 : I) : ℝ) ≤ 1 / 2 := by
      rw [Set.Icc.coe_zero]
      norm_num
    change (Pi.single s (planeX ((0 : I) : ℝ), planeY ((0 : I) : ℝ)) : S → ℝ × ℝ) = 0
    rw [planeX_low h, planeY_low h, Set.Icc.coe_zero]
    exact Pi.single_zero s
  target' := by
    have h : 3 / 4 ≤ ((1 : I) : ℝ) := by
      rw [Set.Icc.coe_one]
      norm_num
    have h' : 1 / 2 ≤ ((1 : I) : ℝ) := by
      rw [Set.Icc.coe_one]
      norm_num
    change (Pi.single s (planeX ((1 : I) : ℝ), planeY ((1 : I) : ℝ)) : S → ℝ × ℝ) = 0
    rw [planeX_high h', planeY_high h (1 : I).2.2, Set.Icc.coe_one, sub_self, mul_one, sub_self]
    exact Pi.single_zero s

theorem triLoop_apply (s : S) (t : I) : triLoop s t = Pi.single s (planeX t, planeY t) := rfl

/-- The wedge of circles as a union of triangles. -/
def wedgeEmb : C(Wedge S, S → ℝ × ℝ) := Wedge.out triLoop

theorem wedgeEmb_loop (s : S) (t : I) : wedgeEmb (Wedge.loop s t) = triLoop s t := rfl

theorem wedgeEmb_pt : wedgeEmb (Wedge.pt S) = 0 := rfl

theorem wedgeEmb_wordPath (w : List (S × Bool)) (t : I) :
    wedgeEmb (wordPath Wedge.loop w t) = wordPath triLoop w t :=
  wordPath_map (f := wedgeEmb (S := S)) wedgeEmb_pt wedgeEmb_loop w t

theorem wedgeEmb_injective : Function.Injective (wedgeEmb (S := S)) := by
  -- the value at an inner point of a loop is not zero at the place of its letter
  have hpos : ∀ (s : S) (t : I), 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < (triLoop s t s).1 := by
    intro s t h0 h1
    rw [triLoop_apply, Pi.single_eq_same]
    exact planeX_pos h0 h1
  intro w w' h
  rcases wedge_cases w with rfl | ⟨s, t, rfl, ht0, ht1⟩ <;>
    rcases wedge_cases w' with rfl | ⟨s', t', rfl, ht0', ht1'⟩
  · rfl
  · have h1 := hpos s' t' ht0' ht1'
    rw [← wedgeEmb_loop, ← h, wedgeEmb_pt] at h1
    exact absurd h1 (lt_irrefl _)
  · have h1 := hpos s t ht0 ht1
    rw [← wedgeEmb_loop, h, wedgeEmb_pt] at h1
    exact absurd h1 (lt_irrefl _)
  · rw [wedgeEmb_loop, wedgeEmb_loop] at h
    by_cases hs : s = s'
    · subst hs
      have h1 := congrFun h s
      rw [triLoop_apply, triLoop_apply, Pi.single_eq_same, Pi.single_eq_same] at h1
      have h2 : t = t' := Subtype.ext
        (plane_injective ht1 ht1' (congrArg Prod.fst h1) (congrArg Prod.snd h1))
      rw [h2]
    · have h1 := hpos s t ht0 ht1
      rw [h, triLoop_apply, Pi.single_eq_of_ne hs] at h1
      exact absurd h1 (lt_irrefl _)

end Triangle

/-! ## Coordinates on the square -/

section Square

/-- The square with the coordinates of `[-1, 1]²`. -/
def sq (u t : I) : ℝ × ℝ := (2 * (u : ℝ) - 1, 2 * (t : ℝ) - 1)

theorem clamp_val {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : (clamp a : ℝ) = a :=
  congrArg Subtype.val (clamp_coe ⟨a, h0, h1⟩)

theorem abs_two_mul_sub_one_le (t : I) : |2 * (t : ℝ) - 1| ≤ 1 :=
  abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

theorem norm_le_one {v : ℝ × ℝ} (h1 : |v.1| ≤ 1) (h2 : |v.2| ≤ 1) : ‖v‖ ≤ 1 := by
  rw [Prod.norm_def]
  exact max_le h1 h2

theorem norm_sq_le (u t : I) : ‖sq u t‖ ≤ 1 :=
  norm_le_one (abs_two_mul_sub_one_le u) (abs_two_mul_sub_one_le t)

theorem norm_eq_one_of_fst {v : ℝ × ℝ} (h : ‖v‖ ≤ 1) (h1 : |v.1| = 1) : ‖v‖ = 1 :=
  le_antisymm h (h1.symm.le.trans (norm_fst_le v))

theorem norm_eq_one_of_snd {v : ℝ × ℝ} (h : ‖v‖ ≤ 1) (h1 : |v.2| = 1) : ‖v‖ = 1 :=
  le_antisymm h (h1.symm.le.trans (norm_snd_le v))

theorem abs_fst_le {v : ℝ × ℝ} (h : ‖v‖ ≤ 1) : |v.1| ≤ 1 := (norm_fst_le v).trans h

theorem abs_snd_le {v : ℝ × ℝ} (h : ‖v‖ ≤ 1) : |v.2| ≤ 1 := (norm_snd_le v).trans h

theorem exists_sq {v : ℝ × ℝ} (h : ‖v‖ ≤ 1) : ∃ u t : I, sq u t = v := by
  have h1 := abs_le.mp (abs_fst_le h)
  have h2 := abs_le.mp (abs_snd_le h)
  refine ⟨⟨(v.1 + 1) / 2, by linarith [h1.1], by linarith [h1.2]⟩,
    ⟨(v.2 + 1) / 2, by linarith [h2.1], by linarith [h2.2]⟩, Prod.ext ?_ ?_⟩
  · change 2 * ((v.1 + 1) / 2) - 1 = v.1
    ring
  · change 2 * ((v.2 + 1) / 2) - 1 = v.2
    ring

theorem sq_injective {u t u' t' : I} (h : sq u t = sq u' t') : u = u' ∧ t = t' := by
  have h1 : 2 * (u : ℝ) - 1 = 2 * (u' : ℝ) - 1 := congrArg Prod.fst h
  have h2 : 2 * (t : ℝ) - 1 = 2 * (t' : ℝ) - 1 := congrArg Prod.snd h
  exact ⟨Subtype.ext (by linarith), Subtype.ext (by linarith)⟩

theorem continuous_sq : Continuous fun q : I × I ↦ sq q.1 q.2 := by
  unfold sq
  fun_prop

/-- The radius of a point, but at least one half. -/
def rad (v : ℝ × ℝ) : ℝ := max ‖v‖ (1 / 2)

theorem rad_pos (v : ℝ × ℝ) : 0 < rad v := lt_max_of_lt_right (by norm_num)

theorem half_le_rad (v : ℝ × ℝ) : 1 / 2 ≤ rad v := le_max_right _ _

theorem rad_le_one {v : ℝ × ℝ} (h : ‖v‖ ≤ 1) : rad v ≤ 1 := max_le h (by norm_num)

theorem continuous_rad : Continuous rad :=
  Continuous.max (f := fun v : ℝ × ℝ ↦ ‖v‖) (g := fun _ ↦ 1 / 2) continuous_norm continuous_const

/-- The pairs `(s, p)` that belong to points of the square: an inner point has `s = 0`, and
otherwise `p` is on the boundary. -/
def Good (s : ℝ) (p : ℝ × ℝ) : Prop := (s = 0 ∧ ‖p‖ ≤ 1) ∨ ‖p‖ = 1

theorem Good.norm_le {s : ℝ} {p : ℝ × ℝ} (h : Good s p) : ‖p‖ ≤ 1 :=
  h.elim (fun h ↦ h.2) fun h ↦ h.le

theorem good_rad (v : ℝ × ℝ) : Good (2 * rad v - 1) ((rad v)⁻¹ • v) := by
  rcases le_total ‖v‖ (1 / 2) with h | h
  · have hr : rad v = 1 / 2 := max_eq_right h
    have h2 : ‖(1 / 2 : ℝ)⁻¹‖ = 2 := by norm_num
    refine Or.inl ⟨by rw [hr]; norm_num, ?_⟩
    rw [norm_smul, hr, h2]
    linarith
  · have hr : rad v = ‖v‖ := max_eq_left h
    have hv : ‖v‖ ≠ 0 := (lt_of_lt_of_le (by norm_num) h).ne'
    refine Or.inr ?_
    rw [norm_smul, hr, norm_inv, norm_norm, inv_mul_cancel₀ hv]

theorem rad_smul_of_good {s : ℝ} {p : ℝ × ℝ} (h0 : 0 ≤ s) (h : Good s p) :
    rad (((s + 1) / 2) • p) = (s + 1) / 2 := by
  have hs : 0 ≤ (s + 1) / 2 := by linarith
  rw [rad, norm_smul, Real.norm_of_nonneg hs]
  rcases h with ⟨h1, hp⟩ | hp
  · have h2 : (s + 1) / 2 = 1 / 2 := by rw [h1, zero_add]
    rw [h2]
    exact max_eq_right (mul_le_of_le_one_right (by norm_num) hp)
  · rw [hp, mul_one]
    exact max_eq_left (by linarith)

end Square

/-! ## Joins -/

section Join

variable {S R : Type}

/-- The space that contains the complex. -/
abbrev Ambient (S R : Type) : Type := (S → ℝ × ℝ) × (R → ℝ × (ℝ × ℝ))

variable [DecidableEq R]

theorem single_same (r : R) (k : ℝ × (ℝ × ℝ)) : (Pi.single r k : R → ℝ × (ℝ × ℝ)) r = k :=
  Pi.single_eq_same (M := fun _ : R ↦ ℝ × (ℝ × ℝ)) r k

theorem single_ne {r r' : R} (h : r' ≠ r) (k : ℝ × (ℝ × ℝ)) :
    (Pi.single r k : R → ℝ × (ℝ × ℝ)) r' = 0 :=
  Pi.single_eq_of_ne (M := fun _ : R ↦ ℝ × (ℝ × ℝ)) h k

/-- The point that divides the segment from `(1, p)` at the place `r` to `x` in the ratio `s`. -/
def join (r : R) (s : ℝ) (x : S → ℝ × ℝ) (p : ℝ × ℝ) : Ambient S R :=
  (s • x, Pi.single r (1 - s, (1 - s) • p))

theorem join_one (r : R) (x : S → ℝ × ℝ) (p : ℝ × ℝ) : join r 1 x p = (x, 0) := by
  rw [join, one_smul, sub_self, zero_smul]
  exact Prod.ext rfl (Pi.single_zero r)

theorem join_zero (r : R) (x : S → ℝ × ℝ) (p : ℝ × ℝ) :
    join r 0 x p = ((0, Pi.single r (1, p)) : Ambient S R) := by
  rw [join, zero_smul, sub_zero, one_smul]

theorem join_eq (r : R) (s : ℝ) (x : S → ℝ × ℝ) (p : ℝ × ℝ) :
    join r s x p =
      s • ((x, 0) : Ambient S R) + (1 - s) • ((0, Pi.single r (1, p)) : Ambient S R) := by
  refine Prod.ext ?_ ?_
  · change s • x = s • x + (1 - s) • (0 : S → ℝ × ℝ)
    rw [smul_zero, add_zero]
  · change (Pi.single r (1 - s, (1 - s) • p) : R → ℝ × (ℝ × ℝ)) =
      s • (0 : R → ℝ × (ℝ × ℝ)) + (1 - s) • (Pi.single r ((1 : ℝ), p) : R → ℝ × (ℝ × ℝ))
    have h1 : (Pi.single r ((1 - s) • ((1 : ℝ), p)) : R → ℝ × (ℝ × ℝ)) =
        (1 - s) • (Pi.single r ((1 : ℝ), p) : R → ℝ × (ℝ × ℝ)) :=
      map_smul (LinearMap.single ℝ (fun _ : R ↦ ℝ × (ℝ × ℝ)) r) (1 - s) ((1 : ℝ), p)
    have h2 : (1 - s, (1 - s) • p) = (1 - s) • ((1 : ℝ), p) :=
      Prod.ext (mul_one (1 - s)).symm rfl
    rw [smul_zero, zero_add, ← h1, ← h2]

/-- For fixed `x` and `p` the point `join r s x p` is affine in `s`. -/
theorem join_segment (r : R) (s s' τ : ℝ) (x : S → ℝ × ℝ) (p : ℝ × ℝ) :
    (1 - τ) • join r s x p + τ • join r s' x p = join r ((1 - τ) * s + τ * s') x p := by
  rw [join_eq r s, join_eq r s', join_eq r ((1 - τ) * s + τ * s')]
  module

end Join

/-! ## The embedding -/

section Embedding

variable {S R : Type} (rel : R → List (S × Bool))

/-- A point of the complex lies on the wedge of circles or inside a square. -/
theorem pc_cases (P : PC rel) :
    (∃ w, P = PC.skel rel w) ∨ ∃ r u t, P = PC.disc rel r u t ∧ ‖sq u t‖ < 1 := by
  obtain ⟨w | ⟨r, u, t⟩⟩ := P
  · exact Or.inl ⟨w, rfl⟩
  · by_cases hu0 : u = 0
    · subst hu0
      exact Or.inl ⟨wordPath Wedge.loop (rel r) t, Quot.sound (.bottom r t)⟩
    by_cases hu1 : u = 1
    · subst hu1
      exact Or.inl ⟨Wedge.pt S, Quot.sound (.top r t)⟩
    by_cases ht0 : t = 0
    · subst ht0
      exact Or.inl ⟨Wedge.pt S, Quot.sound (.left r u)⟩
    by_cases ht1 : t = 1
    · subst ht1
      exact Or.inl ⟨Wedge.pt S, Quot.sound (.right r u)⟩
    have hin : ∀ s : I, s ≠ 0 → s ≠ 1 → |2 * (s : ℝ) - 1| < 1 := by
      intro s h0 h1
      have h0' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h ↦ h0 (Subtype.ext h.symm)
      have h1' : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h ↦ h1 (Subtype.ext h)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    refine Or.inr ⟨r, u, t, rfl, ?_⟩
    rw [Prod.norm_def]
    exact max_lt (hin u hu0 hu1) (hin t ht0 ht1)

variable [DecidableEq S]

/-- The boundary word of `r` as a loop along the triangles. -/
def wordLoop (r : R) : Path (0 : S → ℝ × ℝ) 0 := wordPath triLoop (rel r)

/-- The boundary word on the side `v.1 = -1`, extended to the plane.  It is zero on the other three
sides of the square. -/
def bdry (r : R) : C(ℝ × ℝ, S → ℝ × ℝ) where
  toFun v := (1 - (clamp ((v.1 + 1) / 2) : ℝ)) • wordLoop rel r (clamp ((v.2 + 1) / 2))
  continuous_toFun := by
    have h1 : Continuous fun v : ℝ × ℝ ↦ (clamp ((v.1 + 1) / 2) : ℝ) :=
      continuous_subtypeVal.comp (clamp.continuous.comp (by fun_prop))
    have h2 : Continuous fun v : ℝ × ℝ ↦ wordLoop rel r (clamp ((v.2 + 1) / 2)) :=
      (wordLoop rel r).continuous.comp (clamp.continuous.comp (by fun_prop))
    exact (continuous_const.sub h1).smul h2

theorem bdry_apply (r : R) (v : ℝ × ℝ) : bdry rel r v =
    (1 - (clamp ((v.1 + 1) / 2) : ℝ)) • wordLoop rel r (clamp ((v.2 + 1) / 2)) := rfl

theorem bdry_left (r : R) {v : ℝ × ℝ} (h : v.1 = -1) :
    bdry rel r v = wordLoop rel r (clamp ((v.2 + 1) / 2)) := by
  rw [bdry_apply, h, clamp_of_nonpos (a := (-1 + 1) / 2) (by norm_num), Set.Icc.coe_zero, sub_zero,
    one_smul]

theorem bdry_right (r : R) {v : ℝ × ℝ} (h : v.1 = 1) : bdry rel r v = 0 := by
  rw [bdry_apply, h, clamp_of_one_le (a := (1 + 1) / 2) (by norm_num), Set.Icc.coe_one, sub_self,
    zero_smul]

theorem bdry_bottom (r : R) {v : ℝ × ℝ} (h : v.2 = -1) : bdry rel r v = 0 := by
  rw [bdry_apply, h, clamp_of_nonpos (a := (-1 + 1) / 2) (by norm_num), Path.source, smul_zero]

theorem bdry_top (r : R) {v : ℝ × ℝ} (h : v.2 = 1) : bdry rel r v = 0 := by
  rw [bdry_apply, h, clamp_of_one_le (a := (1 + 1) / 2) (by norm_num), Path.target, smul_zero]

variable [DecidableEq R]

/-- The image of the point `v` of the square of `r`. -/
def discPt (r : R) (v : ℝ × ℝ) : Ambient S R :=
  join r (2 * rad v - 1) (bdry rel r ((rad v)⁻¹ • v)) ((rad v)⁻¹ • v)

theorem continuous_discPt (r : R) : Continuous (discPt rel r) := by
  have h1 : Continuous fun v : ℝ × ℝ ↦ 2 * rad v - 1 :=
    (continuous_const.mul continuous_rad).sub continuous_const
  have h2 : Continuous fun v : ℝ × ℝ ↦ (rad v)⁻¹ • v :=
    (continuous_rad.inv₀ fun v ↦ (rad_pos v).ne').smul continuous_id
  have h3 : Continuous fun v : ℝ × ℝ ↦ 1 - (2 * rad v - 1) := continuous_const.sub h1
  exact (h1.smul ((bdry rel r).continuous.comp h2)).prodMk
    ((continuous_single r).comp (h3.prodMk (h3.smul h2)))

theorem discPt_of_norm_one (r : R) {v : ℝ × ℝ} (h : ‖v‖ = 1) :
    discPt rel r v = (bdry rel r v, 0) := by
  have hr : rad v = 1 := by
    rw [rad, h]
    exact max_eq_left (by norm_num)
  have h1 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
  rw [discPt, hr, inv_one, one_smul, h1, join_one]

theorem discPt_eq_join (r : R) {s : ℝ} {p : ℝ × ℝ} (h0 : 0 ≤ s) (h : Good s p) :
    discPt rel r (((s + 1) / 2) • p) = join r s (bdry rel r p) p := by
  have hs : 0 < (s + 1) / 2 := by linarith
  have h1 : 2 * ((s + 1) / 2) - 1 = s := by ring
  rw [discPt, rad_smul_of_good h0 h, inv_smul_smul₀ hs.ne', h1]

/-- The embedding of the complex. -/
def emb : C(PC rel, Ambient S R) where
  toFun := Quot.lift
    (Sum.elim (fun w ↦ (wedgeEmb w, 0)) fun q ↦ discPt rel q.1 (sq q.2.1 q.2.2)) (by
    have hside : ∀ (r : R) (u t : I), ‖sq u t‖ = 1 → bdry rel r (sq u t) = 0 →
        discPt rel r (sq u t) = (wedgeEmb (Wedge.pt S), 0) := by
      intro r u t h h'
      rw [discPt_of_norm_one rel r h, h', wedgeEmb_pt]
    have hzero : 2 * ((0 : I) : ℝ) - 1 = -1 := by
      rw [Set.Icc.coe_zero]
      norm_num
    have hone : 2 * ((1 : I) : ℝ) - 1 = 1 := by
      rw [Set.Icc.coe_one]
      norm_num
    have habs : |2 * ((0 : I) : ℝ) - 1| = 1 := by rw [hzero, abs_neg, abs_one]
    have habs' : |2 * ((1 : I) : ℝ) - 1| = 1 := by rw [hone, abs_one]
    rintro _ _ (⟨r, t⟩ | ⟨r, t⟩ | ⟨r, u⟩ | ⟨r, u⟩)
    · change discPt rel r (sq 0 t) = (wedgeEmb (wordPath Wedge.loop (rel r) t), 0)
      have h1 : ‖sq 0 t‖ = 1 := norm_eq_one_of_fst (norm_sq_le 0 t) habs
      have h2 : ((sq 0 t).2 + 1) / 2 = (t : ℝ) := by
        change (2 * (t : ℝ) - 1 + 1) / 2 = t
        ring
      rw [discPt_of_norm_one rel r h1, bdry_left rel r (v := sq 0 t) hzero, h2, clamp_coe,
        wedgeEmb_wordPath, wordLoop]
    · exact hside r 1 t (norm_eq_one_of_fst (norm_sq_le 1 t) habs')
        (bdry_right rel r (v := sq 1 t) hone)
    · exact hside r u 0 (norm_eq_one_of_snd (norm_sq_le u 0) habs)
        (bdry_bottom rel r (v := sq u 0) hzero)
    · exact hside r u 1 (norm_eq_one_of_snd (norm_sq_le u 1) habs')
        (bdry_top rel r (v := sq u 1) hone))
  continuous_toFun := continuous_quot_lift _
    ((wedgeEmb.continuous.prodMk continuous_const).sumElim
      (continuous_sigma fun r ↦ (continuous_discPt rel r).comp continuous_sq))

theorem emb_skel (w : Wedge S) : emb rel (PC.skel rel w) = (wedgeEmb w, 0) := rfl

theorem emb_disc (r : R) (u t : I) : emb rel (PC.disc rel r u t) = discPt rel r (sq u t) := rfl

theorem emb_injective : Function.Injective (emb rel) := by
  have hpos : ∀ v : ℝ × ℝ, ‖v‖ < 1 → 0 < 1 - (2 * rad v - 1) := by
    intro v hv
    have : rad v < 1 := max_lt hv (by norm_num)
    linarith
  have hval : ∀ (r : R) (v : ℝ × ℝ), (discPt rel r v).2 r =
      (1 - (2 * rad v - 1), (1 - (2 * rad v - 1)) • (rad v)⁻¹ • v) := fun r v ↦ single_same r _
  -- an inner point of a square is not on the wedge
  have hne : ∀ (r : R) (v : ℝ × ℝ) (x : S → ℝ × ℝ), ‖v‖ < 1 → discPt rel r v ≠ (x, 0) := by
    intro r v x hv h
    have h1 := congrArg (fun z : Ambient S R ↦ (z.2 r).1) h
    change ((discPt rel r v).2 r).1 = 0 at h1
    rw [hval] at h1
    exact (hpos v hv).ne' h1
  intro P P' h
  rcases pc_cases rel P with ⟨w, rfl⟩ | ⟨r, u, t, rfl, hv⟩ <;>
    rcases pc_cases rel P' with ⟨w', rfl⟩ | ⟨r', u', t', rfl, hv'⟩
  · rw [emb_skel, emb_skel] at h
    rw [wedgeEmb_injective (congrArg Prod.fst h)]
  · rw [emb_skel, emb_disc] at h
    exact absurd h.symm (hne r' _ _ hv')
  · rw [emb_skel, emb_disc] at h
    exact absurd h (hne r _ _ hv)
  · rw [emb_disc, emb_disc] at h
    have h1 := congrArg (fun z : Ambient S R ↦ z.2 r) h
    change (discPt rel r (sq u t)).2 r = (discPt rel r' (sq u' t')).2 r at h1
    by_cases hr : r = r'
    · subst hr
      rw [hval, hval] at h1
      have h2 : 1 - (2 * rad (sq u t) - 1) = 1 - (2 * rad (sq u' t') - 1) := congrArg Prod.fst h1
      have h3 : (1 - (2 * rad (sq u t) - 1)) • (rad (sq u t))⁻¹ • sq u t =
          (1 - (2 * rad (sq u' t') - 1)) • (rad (sq u' t'))⁻¹ • sq u' t' := congrArg Prod.snd h1
      have h4 : rad (sq u t) = rad (sq u' t') := by linarith
      rw [← h4] at h3
      have h5 := smul_right_injective (ℝ × ℝ) (hpos _ hv).ne' h3
      have h6 := smul_right_injective (ℝ × ℝ) (inv_ne_zero (rad_pos (sq u t)).ne') h5
      obtain ⟨h7, h8⟩ := sq_injective h6
      rw [h7, h8]
    · have h2 : (discPt rel r' (sq u' t')).2 r = 0 := single_ne hr _
      rw [hval, h2] at h1
      exact absurd (congrArg Prod.fst h1) (hpos _ hv).ne'

/-- The points `join r s x p` with `x` on the boundary word at `p` are in the image. -/
theorem join_mem_range (r : R) {s : ℝ} {p : ℝ × ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (h : Good s p) :
    join r s (bdry rel r p) p ∈ Set.range (emb rel) := by
  have hs : 0 ≤ (s + 1) / 2 := by linarith
  have hn : ‖((s + 1) / 2) • p‖ ≤ 1 := by
    have hs' : (s + 1) / 2 ≤ 1 := by linarith
    rw [norm_smul, Real.norm_of_nonneg hs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs').trans h.norm_le
  obtain ⟨u, t, hut⟩ := exists_sq hn
  refine ⟨PC.disc rel r u t, ?_⟩
  rw [emb_disc, hut, discPt_eq_join rel r h0 h]

end Embedding

/-! ## The retraction -/

section Retraction

/-- `0` up to `1/4` and `1` from `1/2` on. -/
def cut (h : ℝ) : ℝ := (clamp (4 * h - 1) : ℝ)

theorem continuous_cut : Continuous cut :=
  continuous_subtypeVal.comp (clamp.continuous.comp (by fun_prop))

theorem cut_nonneg (h : ℝ) : 0 ≤ cut h := (clamp (4 * h - 1)).2.1

theorem cut_le_one (h : ℝ) : cut h ≤ 1 := (clamp (4 * h - 1)).2.2

theorem cut_low {h : ℝ} (hh : h ≤ 1 / 4) : cut h = 0 := by
  rw [cut, clamp_of_nonpos (by linarith), Set.Icc.coe_zero]

theorem cut_high {h : ℝ} (hh : 1 / 2 ≤ h) : cut h = 1 := by
  rw [cut, clamp_of_one_le (by linarith), Set.Icc.coe_one]

theorem cut_zero : cut 0 = 0 := cut_low (by norm_num)

/-- The direction of a point at the place `r`, computed so that it is continuous at zero. -/
def dirPt (k : ℝ × (ℝ × ℝ)) : ℝ × ℝ := (max k.1 (1 / 4))⁻¹ • k.2

theorem continuous_dirPt : Continuous dirPt := by
  have h1 : Continuous fun k : ℝ × (ℝ × ℝ) ↦ max k.1 (1 / 4) := continuous_fst.max continuous_const
  exact (h1.inv₀ fun _ ↦ (lt_max_of_lt_right (by norm_num)).ne').smul continuous_snd

theorem dirPt_join {h : ℝ} (hh : 1 / 4 ≤ h) (p : ℝ × ℝ) : dirPt (h, h • p) = p := by
  have h0 : h ≠ 0 := (lt_of_lt_of_le (by norm_num) hh).ne'
  change (max h (1 / 4))⁻¹ • h • p = p
  rw [max_eq_left hh, inv_smul_smul₀ h0]

variable {S R : Type} [Fintype R] [DecidableEq S] (rel : R → List (S × Bool))

/-- The retraction, as a map of the whole space. -/
def retr : C(Ambient S R, Ambient S R) where
  toFun z :=
    (((1 - ∑ r, cut (z.2 r).1) / max (1 - ∑ r, (z.2 r).1) (1 / 2)) • z.1 +
        ∑ r, (min 1 (2 - 2 * (z.2 r).1) * cut (z.2 r).1) • bdry rel r (dirPt (z.2 r)),
      fun r ↦ (max 0 (2 * (z.2 r).1 - 1), max 0 (2 * (z.2 r).1 - 1) • dirPt (z.2 r)))
  continuous_toFun := by
    have hk : ∀ r, Continuous fun z : Ambient S R ↦ z.2 r := fun r ↦
      (continuous_apply r).comp continuous_snd
    have hh : ∀ r, Continuous fun z : Ambient S R ↦ (z.2 r).1 := fun r ↦
      continuous_fst.comp (hk r)
    have hd : ∀ r, Continuous fun z : Ambient S R ↦ dirPt (z.2 r) := fun r ↦
      continuous_dirPt.comp (hk r)
    have hc : ∀ r, Continuous fun z : Ambient S R ↦ cut (z.2 r).1 := fun r ↦
      continuous_cut.comp (hh r)
    have hm : ∀ r, Continuous fun z : Ambient S R ↦ max 0 (2 * (z.2 r).1 - 1) := fun r ↦
      continuous_const.max ((continuous_const.mul (hh r)).sub continuous_const)
    have hn : ∀ r, Continuous fun z : Ambient S R ↦ min 1 (2 - 2 * (z.2 r).1) := fun r ↦
      continuous_const.min (continuous_const.sub (continuous_const.mul (hh r)))
    have hq : Continuous fun z : Ambient S R ↦ max (1 - ∑ r, (z.2 r).1) (1 / 2) :=
      (continuous_const.sub (continuous_finsetSum _ fun r _ ↦ hh r)).max continuous_const
    have h1 : Continuous fun z : Ambient S R ↦
        (1 - ∑ r, cut (z.2 r).1) / max (1 - ∑ r, (z.2 r).1) (1 / 2) :=
      (continuous_const.sub (continuous_finsetSum _ fun r _ ↦ hc r)).div hq
        fun _ ↦ (lt_max_of_lt_right (by norm_num)).ne'
    have h2 : Continuous fun z : Ambient S R ↦
        ∑ r, (min 1 (2 - 2 * (z.2 r).1) * cut (z.2 r).1) • bdry rel r (dirPt (z.2 r)) :=
      continuous_finsetSum _ fun r _ ↦
        ((hn r).mul (hc r)).smul ((bdry rel r).continuous.comp (hd r))
    exact ((h1.smul continuous_fst).add h2).prodMk
      (continuous_pi fun r ↦ (hm r).prodMk ((hm r).smul (hd r)))

theorem retr_apply (x : S → ℝ × ℝ) (k : R → ℝ × (ℝ × ℝ)) : retr rel (x, k) =
    (((1 - ∑ r, cut (k r).1) / max (1 - ∑ r, (k r).1) (1 / 2)) • x +
        ∑ r, (min 1 (2 - 2 * (k r).1) * cut (k r).1) • bdry rel r (dirPt (k r)),
      fun r ↦ (max 0 (2 * (k r).1 - 1), max 0 (2 * (k r).1 - 1) • dirPt (k r))) := rfl

/-- Points of the wedge do not move. -/
theorem retr_wedge (x : S → ℝ × ℝ) : retr rel (x, 0) = (x, 0) := by
  have h4 : max 0 (2 * (0 : ℝ) - 1) = 0 := max_eq_left (by norm_num)
  have h5 : max (1 - (0 : ℝ)) (1 / 2) = 1 := by
    rw [sub_zero]
    exact max_eq_left (by norm_num)
  rw [retr_apply]
  refine Prod.ext ?_ (funext fun r ↦ Prod.ext h4 ?_)
  · change ((1 - ∑ _r : R, cut 0) / max (1 - ∑ _r : R, (0 : ℝ)) (1 / 2)) • x +
      ∑ r : R, (min 1 (2 - 2 * (0 : ℝ)) * cut 0) • bdry rel r (dirPt 0) = x
    rw [cut_zero, Finset.sum_const_zero, h5, sub_zero, div_one, one_smul]
    simp only [mul_zero, zero_smul, Finset.sum_const_zero, add_zero]
  · change max 0 (2 * (0 : ℝ) - 1) • dirPt 0 = 0
    rw [h4, zero_smul]

variable [DecidableEq R]

/-- The retraction at a point with only one place in use. -/
theorem retr_single (x : S → ℝ × ℝ) (r : R) (k : ℝ × (ℝ × ℝ)) :
    retr rel (x, Pi.single r k) =
      (((1 - cut k.1) / max (1 - k.1) (1 / 2)) • x +
          (min 1 (2 - 2 * k.1) * cut k.1) • bdry rel r (dirPt k),
        Pi.single r (max 0 (2 * k.1 - 1), max 0 (2 * k.1 - 1) • dirPt k)) := by
  rw [retr_apply]
  generalize hK : (Pi.single r k : R → ℝ × (ℝ × ℝ)) = K
  have hr : K r = k := by rw [← hK, single_same]
  have hs : ∀ r', r' ≠ r → K r' = 0 := fun r' hr' ↦ by rw [← hK, single_ne hr']
  have h1 : ∑ r', cut (K r').1 = cut k.1 := by
    rw [Finset.sum_eq_single r, hr]
    · intro r' _ hr'
      rw [hs r' hr', Prod.fst_zero, cut_zero]
    · exact fun h ↦ absurd (Finset.mem_univ r) h
  have h2 : ∑ r', (K r').1 = k.1 := by
    rw [Finset.sum_eq_single r, hr]
    · intro r' _ hr'
      rw [hs r' hr', Prod.fst_zero]
    · exact fun h ↦ absurd (Finset.mem_univ r) h
  have h3 : ∑ r', (min 1 (2 - 2 * (K r').1) * cut (K r').1) • bdry rel r' (dirPt (K r')) =
      (min 1 (2 - 2 * k.1) * cut k.1) • bdry rel r (dirPt k) := by
    rw [Finset.sum_eq_single r, hr]
    · intro r' _ hr'
      rw [hs r' hr', Prod.fst_zero, cut_zero, mul_zero, zero_smul]
    · exact fun h ↦ absurd (Finset.mem_univ r) h
  rw [h1, h2, h3]
  refine Prod.ext rfl (funext fun r' ↦ ?_)
  change (max 0 (2 * (K r').1 - 1), max 0 (2 * (K r').1 - 1) • dirPt (K r')) =
    (Pi.single r (max 0 (2 * k.1 - 1), max 0 (2 * k.1 - 1) • dirPt k) : R → ℝ × (ℝ × ℝ)) r'
  by_cases hr' : r' = r
  · rw [hr', hr, single_same]
  · have h4 : max 0 (2 * (0 : ℝ) - 1) = 0 := max_eq_left (by norm_num)
    have h5 : max 0 (2 * (0 : ℝ) - 1) • dirPt 0 = 0 := by rw [h4, zero_smul]
    rw [hs r' hr', single_ne hr']
    exact Prod.ext h4 h5

/-- Near the disc the retraction stretches the join. -/
theorem retr_join_low (r : R) {s : ℝ} (h1 : s ≤ 1 / 2) (x : S → ℝ × ℝ)
    (p : ℝ × ℝ) : retr rel (join r s x p) = join r (2 * s) (bdry rel r p) p := by
  have hc : cut (1 - s) = 1 := cut_high (by linarith)
  have hm : max 0 (2 * (1 - s) - 1) = 1 - 2 * s := by
    rw [max_eq_right (by linarith)]
    ring
  have hn : min 1 (2 - 2 * (1 - s)) = 2 * s := by
    rw [min_eq_right (by linarith)]
    ring
  rw [join, retr_single, dirPt_join (by linarith)]
  change (((1 - cut (1 - s)) / max (1 - (1 - s)) (1 / 2)) • s • x +
      (min 1 (2 - 2 * (1 - s)) * cut (1 - s)) • bdry rel r p,
    (Pi.single r (max 0 (2 * (1 - s) - 1), max 0 (2 * (1 - s) - 1) • p) :
      R → ℝ × (ℝ × ℝ))) = join r (2 * s) (bdry rel r p) p
  rw [hc, hm, hn, sub_self, zero_div, zero_smul, zero_add, mul_one, join]

/-- Near the wedge the retraction ends on the wedge. -/
theorem retr_join_high (r : R) {s : ℝ} (h0 : 1 / 2 ≤ s) (x : S → ℝ × ℝ)
    (p : ℝ × ℝ) : ∃ τ : I, retr rel (join r s x p) =
      ((1 - (τ : ℝ)) • x + (τ : ℝ) • bdry rel r p, 0) := by
  refine ⟨⟨cut (1 - s), cut_nonneg _, cut_le_one _⟩, ?_⟩
  have hs : s ≠ 0 := (lt_of_lt_of_le (by norm_num) h0).ne'
  have hm : max 0 (2 * (1 - s) - 1) = 0 := max_eq_left (by linarith)
  have hn : min 1 (2 - 2 * (1 - s)) = 1 := min_eq_left (by linarith)
  have hq : max (1 - (1 - s)) (1 / 2) = s := by
    rw [sub_sub_cancel]
    exact max_eq_left h0
  have hd : cut (1 - s) • bdry rel r (dirPt (1 - s, (1 - s) • p)) = cut (1 - s) • bdry rel r p := by
    rcases le_total (1 / 4) (1 - s) with h | h
    · rw [dirPt_join h]
    · rw [cut_low h, zero_smul, zero_smul]
  rw [join, retr_single]
  change (((1 - cut (1 - s)) / max (1 - (1 - s)) (1 / 2)) • s • x +
      (min 1 (2 - 2 * (1 - s)) * cut (1 - s)) • bdry rel r (dirPt (1 - s, (1 - s) • p)),
    (Pi.single r (max 0 (2 * (1 - s) - 1),
      max 0 (2 * (1 - s) - 1) • dirPt (1 - s, (1 - s) • p)) : R → ℝ × (ℝ × ℝ))) =
    (((1 - cut (1 - s)) • x + cut (1 - s) • bdry rel r p, 0) : Ambient S R)
  rw [hm, hn, hq, one_mul, hd, smul_smul, div_mul_cancel₀ _ hs, zero_smul]
  exact Prod.ext rfl (Pi.single_zero r)

end Retraction

/-! ## The convex sets -/

section Cells

/-- The union of the segments between two compact sets is compact. -/
theorem isCompact_convexJoin {T : Type*} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
    [ContinuousAdd T] [ContinuousSMul ℝ T] {A B : Set T} (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (convexJoin ℝ A B) := by
  have h : convexJoin ℝ A B = (fun q : ℝ × T × T ↦ (1 - q.1) • q.2.1 + q.1 • q.2.2) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ A ×ˢ B) := by
    ext z
    rw [mem_convexJoin]
    constructor
    · rintro ⟨a, ha, b, hb, hz⟩
      rw [segment_eq_image] at hz
      obtain ⟨θ, hθ, rfl⟩ := hz
      exact ⟨(θ, a, b), ⟨hθ, ha, hb⟩, rfl⟩
    · rintro ⟨⟨θ, a, b⟩, ⟨hθ, ha, hb⟩, rfl⟩
      refine ⟨a, ha, b, hb, ?_⟩
      rw [segment_eq_image]
      exact ⟨θ, hθ, rfl⟩
  rw [h]
  exact (isCompact_Icc.prod (hA.prod hB)).image (by fun_prop)

variable {S R : Type}

section Plates

variable [DecidableEq R]

/-- The points `(1, p)` at the place `r`, for `p` in `D`. -/
def plate (S : Type) (r : R) (D : Set (ℝ × ℝ)) : Set (Ambient S R) :=
  ({0} : Set (S → ℝ × ℝ)) ×ˢ
    ((fun k ↦ (Pi.single r k : R → ℝ × (ℝ × ℝ))) '' (({1} : Set ℝ) ×ˢ D))

theorem isCompact_plate (r : R) {D : Set (ℝ × ℝ)} (hD : IsCompact D) : IsCompact (plate S r D) :=
  isCompact_singleton.prod ((isCompact_singleton.prod hD).image
    (continuous_single (A := fun _ : R ↦ ℝ × (ℝ × ℝ)) r))

theorem convex_plate (r : R) {D : Set (ℝ × ℝ)} (hD : Convex ℝ D) : Convex ℝ (plate S r D) :=
  (convex_singleton _).prod (((convex_singleton _).prod hD).linear_image
    (LinearMap.single ℝ (fun _ : R ↦ ℝ × (ℝ × ℝ)) r))

/-- A convex part `Q` of the wedge, as a subset of the ambient space. -/
def edge (R : Type) (Q : Set (S → ℝ × ℝ)) : Set (Ambient S R) :=
  Q ×ˢ ({0} : Set (R → ℝ × (ℝ × ℝ)))

theorem mem_convexJoin_plate {r : R} {D : Set (ℝ × ℝ)} {Q : Set (S → ℝ × ℝ)} {z : Ambient S R} :
    z ∈ convexJoin ℝ (edge R Q) (plate S r D) ↔
      ∃ s x p, 0 ≤ s ∧ s ≤ 1 ∧ x ∈ Q ∧ p ∈ D ∧ z = join r s x p := by
  rw [mem_convexJoin]
  constructor
  · rintro ⟨⟨x, k⟩, ⟨hx, hk⟩, ⟨x', k'⟩, ⟨hx', ⟨a, p⟩, ⟨ha, hp⟩, hk'⟩, α, β, hα, hβ, hαβ, rfl⟩
    have h1 : k = 0 := hk
    have h2 : x' = 0 := hx'
    have h3 : a = 1 := ha
    have h4 : (Pi.single r (a, p) : R → ℝ × (ℝ × ℝ)) = k' := hk'
    refine ⟨α, x, p, hα, by linarith, hx, hp, ?_⟩
    have h5 : β = 1 - α := by linarith
    rw [join_eq, h1, h2, ← h4, h3, h5]
  · rintro ⟨s, x, p, h0, h1, hx, hp, rfl⟩
    refine ⟨(x, 0), ⟨hx, rfl⟩, (0, Pi.single r (1, p)), ⟨rfl, (1, p), ⟨rfl, hp⟩, rfl⟩,
      s, 1 - s, h0, by linarith, by ring, ?_⟩
    rw [join_eq]

end Plates

end Cells

end Triangulate

end

end BorsukMutualDomination.Construction
