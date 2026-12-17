/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft

/-!
# Barycentric coordinates on a cube that is cut into half-cubes

The interval `[0,4]` is cut at `0, 2, 4`. So the cube `[0,4]^G` is cut into half-cubes. A *cell* is a function
`r : G → {0,1,2,3,4}`: an even value is a fixed coordinate, an odd value stands for the open interval around it. The
cells are ordered by "is a face of". This file gives the barycentric coordinates `wt r t` of a point `t` with respect to
the barycentric subdivision of the half-cubes, by a formula, and proves what the mirrors of the aspherical degree-one
example need:

* `wt_chain`: the cells with positive weight form a chain;
* `sum_wt`, `sum_wt_val`: the weights have sum 1, and `t` is the weighted mean of the cells;
* `wt_eq`: weights on a chain can be prescribed: the weighted mean has exactly these weights.

The idea: for a level `l` in `(0,1)` round every coordinate to the even number at distance less than `1 - l`, if there is
one, otherwise to the odd number next to it. This gives a cell `round t l`, and `wt r t` is the length of the set of all
levels at which this cell is `r`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical.HalfCube

open MeasureTheory Set

noncomputable section

/-! ## The five values of one coordinate -/

/-- The five values of a cell in one coordinate: `v0`, `v2`, `v4` are points, `v1`, `v3` are open intervals. -/
inductive Val : Type
  | v0 | v1 | v2 | v3 | v4
  deriving DecidableEq, Fintype

open Val

/-- The barycentre of the value, on the scale from 0 to 4. -/
def val (c : Val) : ℝ :=
  match c with
  | v0 => 0
  | v1 => 1
  | v2 => 2
  | v3 => 3
  | v4 => 4

/-- Is the value an open interval? -/
def isOdd (c : Val) : Bool :=
  match c with
  | v1 => true
  | v3 => true
  | _ => false

/-- `c` is a face of `d`: they are equal, or `c` is an end point of the interval `d`. -/
def face (c d : Val) : Bool :=
  match c, d with
  | v0, v1 => true
  | v2, v1 => true
  | v2, v3 => true
  | v4, v3 => true
  | c, d => decide (c = d)

theorem face_refl : ∀ c : Val, face c c = true := by decide

theorem face_trans : ∀ a b c : Val, face a b = true → face b c = true → face a c = true := by decide

theorem face_antisymm : ∀ a b : Val, face a b = true → face b a = true → a = b := by decide

/-- An open interval is a face only of itself. -/
theorem face_odd : ∀ c d : Val, isOdd c = true → face c d = true → c = d := by decide

/-- A point has no face but itself. -/
theorem face_even : ∀ c d : Val, isOdd d = false → face c d = true → c = d := by decide

instance : PartialOrder Val where
  le c d := face c d = true
  le_refl := face_refl
  le_trans := face_trans
  le_antisymm := face_antisymm

theorem le_of_face {c d : Val} (h : face c d = true) : c ≤ d := h

theorem face_of_le {c d : Val} (h : c ≤ d) : face c d = true := h

theorem dist_face (c d : Val) (h : face c d = true) : |val c - val d| ≤ 1 := by
  rw [abs_le]
  cases c <;> cases d <;>
    first
    | exact absurd h (by decide)
    | (constructor <;> simp only [val] <;> norm_num)

theorem val_nonneg (c : Val) : 0 ≤ val c := by
  cases c <;> simp only [val] <;> norm_num

theorem val_le_four (c : Val) : val c ≤ 4 := by
  cases c <;> simp only [val] <;> norm_num

theorem sum_val (f : Val → ℝ) : ∑ c, f c = f v0 + f v1 + f v2 + f v3 + f v4 := by
  have h : (Finset.univ : Finset Val) = {v0, v1, v2, v3, v4} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-! ## The levels of one coordinate -/

/-- Lower end of the levels at which `s` is rounded to `c`. -/
def lo (c : Val) (s : ℝ) : ℝ :=
  match c with
  | v0 => 0
  | v1 => |s - 1|
  | v2 => 0
  | v3 => |s - 3|
  | v4 => 0

/-- Upper end of the levels at which `s` is rounded to `c`. -/
def hi (c : Val) (s : ℝ) : ℝ :=
  match c with
  | v0 => 1 - |s|
  | v1 => 1
  | v2 => 1 - |s - 2|
  | v3 => 1
  | v4 => 1 - |s - 4|

theorem lo_nonneg (c : Val) (s : ℝ) : 0 ≤ lo c s := by
  cases c
  · exact le_refl _
  · exact abs_nonneg _
  · exact le_refl _
  · exact abs_nonneg _
  · exact le_refl _

theorem hi_le_one (c : Val) (s : ℝ) : hi c s ≤ 1 := by
  cases c
  · exact sub_le_self _ (abs_nonneg _)
  · exact le_refl _
  · exact sub_le_self _ (abs_nonneg _)
  · exact le_refl _
  · exact sub_le_self _ (abs_nonneg _)

theorem lo_of_odd {c : Val} (h : isOdd c = true) (s : ℝ) : lo c s = |s - val c| := by
  cases c
  · exact absurd h (by decide)
  · rfl
  · exact absurd h (by decide)
  · rfl
  · exact absurd h (by decide)

theorem lo_of_even {c : Val} (h : isOdd c = false) (s : ℝ) : lo c s = 0 := by
  cases c
  · rfl
  · exact absurd h (by decide)
  · rfl
  · exact absurd h (by decide)
  · rfl

theorem hi_of_odd {c : Val} (h : isOdd c = true) (s : ℝ) : hi c s = 1 := by
  cases c
  · exact absurd h (by decide)
  · rfl
  · exact absurd h (by decide)
  · rfl
  · exact absurd h (by decide)

theorem hi_of_even {c : Val} (h : isOdd c = false) (s : ℝ) : hi c s = 1 - |s - val c| := by
  cases c
  · simp only [hi, val, sub_zero]
  · exact absurd h (by decide)
  · rfl
  · exact absurd h (by decide)
  · rfl

theorem continuous_lo (c : Val) : Continuous (lo c) := by
  have h : ∀ a : ℝ, Continuous fun s : ℝ => |s - a| := fun a =>
    continuous_abs.comp (continuous_id.sub continuous_const)
  cases c
  · exact (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  · exact h 1
  · exact (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  · exact h 3
  · exact (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))

theorem continuous_hi (c : Val) : Continuous (hi c) := by
  have h : ∀ a : ℝ, Continuous fun s : ℝ => 1 - |s - a| := fun a =>
    continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const))
  cases c
  · exact (continuous_const.sub continuous_abs : Continuous fun s : ℝ => 1 - |s|)
  · exact (continuous_const : Continuous fun _ : ℝ => (1 : ℝ))
  · exact h 2
  · exact (continuous_const : Continuous fun _ : ℝ => (1 : ℝ))
  · exact h 4

/-- Round `s` at the level `l`. -/
def rd (s l : ℝ) : Val :=
  if |s| < 1 - l then v0
  else if |s - 2| < 1 - l then v2
  else if |s - 4| < 1 - l then v4
  else if s ≤ 2 then v1
  else v3

/-- The absolute values that occur, on the four pieces of `[0,4]`. -/
theorem regions {s : ℝ} (h0 : 0 ≤ s) (h4 : s ≤ 4) :
    ((0 ≤ s ∧ s ≤ 1) ∧ |s| = s ∧ |s - 1| = 1 - s ∧ |s - 2| = 2 - s ∧ |s - 3| = 3 - s ∧ |s - 4| = 4 - s) ∨
    ((1 ≤ s ∧ s ≤ 2) ∧ |s| = s ∧ |s - 1| = s - 1 ∧ |s - 2| = 2 - s ∧ |s - 3| = 3 - s ∧ |s - 4| = 4 - s) ∨
    ((2 ≤ s ∧ s ≤ 3) ∧ |s| = s ∧ |s - 1| = s - 1 ∧ |s - 2| = s - 2 ∧ |s - 3| = 3 - s ∧ |s - 4| = 4 - s) ∨
    ((3 ≤ s ∧ s ≤ 4) ∧ |s| = s ∧ |s - 1| = s - 1 ∧ |s - 2| = s - 2 ∧ |s - 3| = s - 3 ∧ |s - 4| = 4 - s) := by
  have n : ∀ a : ℝ, a ≤ s → |s - a| = s - a := fun a h => abs_of_nonneg (by linarith)
  have p : ∀ a : ℝ, s ≤ a → |s - a| = a - s := fun a h => by
    rw [abs_of_nonpos (by linarith)]
    ring
  have z : |s| = s := abs_of_nonneg h0
  rcases le_total s 1 with h | h
  · exact Or.inl ⟨⟨h0, h⟩, z, p 1 h, p 2 (by linarith), p 3 (by linarith), p 4 h4⟩
  rcases le_total s 2 with h' | h'
  · exact Or.inr (Or.inl ⟨⟨h, h'⟩, z, n 1 h, p 2 h', p 3 (by linarith), p 4 h4⟩)
  rcases le_total s 3 with h'' | h''
  · exact Or.inr (Or.inr (Or.inl ⟨⟨h', h''⟩, z, n 1 h, n 2 h', p 3 h'', p 4 h4⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨⟨h'', h4⟩, z, n 1 h, n 2 h', n 3 h'', p 4 h4⟩))

/-- `rd s l` is the value `c` exactly for the levels between `lo c s` and `hi c s`, up to end points. -/
theorem rd_spec {s l : ℝ} (h0 : 0 ≤ s) (h4 : s ≤ 4) (l0 : 0 < l) (l1 : l < 1) :
    lo (rd s l) s ≤ l ∧ l ≤ hi (rd s l) s ∧ ∀ c, lo c s < l → l < hi c s → rd s l = c := by
  unfold rd
  rcases regions h0 h4 with ⟨⟨a, a'⟩, e0, e1, e2, e3, e4⟩ | ⟨⟨a, a'⟩, e0, e1, e2, e3, e4⟩ |
    ⟨⟨a, a'⟩, e0, e1, e2, e3, e4⟩ | ⟨⟨a, a'⟩, e0, e1, e2, e3, e4⟩ <;>
  simp only [e0, e2, e4] <;>
  split_ifs <;>
  refine ⟨?_, ?_, fun c u u' => ?_⟩ <;>
  first
  | (simp only [lo, e1, e3]; linarith)
  | (simp only [hi, e0, e2, e4]; linarith)
  | (cases c <;> simp only [lo, hi, e0, e1, e2, e3, e4] at u u' <;> first | rfl | (exfalso; linarith))

/-- At a higher level the rounded value is larger. -/
theorem rd_mono {s l l' : ℝ} (h0 : 0 ≤ s) (h4 : s ≤ 4) (l0 : 0 < l) (h : l ≤ l') (l1 : l' < 1) :
    rd s l ≤ rd s l' := by
  unfold rd
  rcases regions h0 h4 with ⟨⟨a, a'⟩, e0, -, e2, -, e4⟩ | ⟨⟨a, a'⟩, e0, -, e2, -, e4⟩ |
    ⟨⟨a, a'⟩, e0, -, e2, -, e4⟩ | ⟨⟨a, a'⟩, e0, -, e2, -, e4⟩ <;>
  simp only [e0, e2, e4] <;>
  split_ifs <;>
  first
  | exact le_of_face rfl
  | (exfalso; linarith)

/-- Length of the set of levels at which `s` is rounded to `c`. -/
def wt1 (c : Val) (s : ℝ) : ℝ := max 0 (hi c s - lo c s)

theorem wt1_sums {s : ℝ} (h0 : 0 ≤ s) (h4 : s ≤ 4) :
    ∑ c, wt1 c s = 1 ∧ ∑ c, wt1 c s * val c = s := by
  rw [sum_val, sum_val]
  rcases regions h0 h4 with ⟨⟨a, a'⟩, e0, e1, e2, e3, e4⟩ | ⟨⟨a, a'⟩, e0, e1, e2, e3, e4⟩ |
    ⟨⟨a, a'⟩, e0, e1, e2, e3, e4⟩ | ⟨⟨a, a'⟩, e0, e1, e2, e3, e4⟩
  · have w0 : wt1 v0 s = 1 - s := by
      simp only [wt1, lo, hi, e0]; rw [max_eq_right] <;> linarith
    have w1 : wt1 v1 s = s := by
      simp only [wt1, lo, hi, e1]; rw [max_eq_right] <;> linarith
    have w2 : wt1 v2 s = 0 := by
      simp only [wt1, lo, hi, e2]; exact max_eq_left (by linarith)
    have w3 : wt1 v3 s = 0 := by
      simp only [wt1, lo, hi, e3]; exact max_eq_left (by linarith)
    have w4 : wt1 v4 s = 0 := by
      simp only [wt1, lo, hi, e4]; exact max_eq_left (by linarith)
    rw [w0, w1, w2, w3, w4]
    simp only [val]
    constructor <;> ring
  · have w0 : wt1 v0 s = 0 := by
      simp only [wt1, lo, hi, e0]; exact max_eq_left (by linarith)
    have w1 : wt1 v1 s = 2 - s := by
      simp only [wt1, lo, hi, e1]; rw [max_eq_right] <;> linarith
    have w2 : wt1 v2 s = s - 1 := by
      simp only [wt1, lo, hi, e2]; rw [max_eq_right] <;> linarith
    have w3 : wt1 v3 s = 0 := by
      simp only [wt1, lo, hi, e3]; exact max_eq_left (by linarith)
    have w4 : wt1 v4 s = 0 := by
      simp only [wt1, lo, hi, e4]; exact max_eq_left (by linarith)
    rw [w0, w1, w2, w3, w4]
    simp only [val]
    constructor <;> ring
  · have w0 : wt1 v0 s = 0 := by
      simp only [wt1, lo, hi, e0]; exact max_eq_left (by linarith)
    have w1 : wt1 v1 s = 0 := by
      simp only [wt1, lo, hi, e1]; exact max_eq_left (by linarith)
    have w2 : wt1 v2 s = 3 - s := by
      simp only [wt1, lo, hi, e2]; rw [max_eq_right] <;> linarith
    have w3 : wt1 v3 s = s - 2 := by
      simp only [wt1, lo, hi, e3]; rw [max_eq_right] <;> linarith
    have w4 : wt1 v4 s = 0 := by
      simp only [wt1, lo, hi, e4]; exact max_eq_left (by linarith)
    rw [w0, w1, w2, w3, w4]
    simp only [val]
    constructor <;> ring
  · have w0 : wt1 v0 s = 0 := by
      simp only [wt1, lo, hi, e0]; exact max_eq_left (by linarith)
    have w1 : wt1 v1 s = 0 := by
      simp only [wt1, lo, hi, e1]; exact max_eq_left (by linarith)
    have w2 : wt1 v2 s = 0 := by
      simp only [wt1, lo, hi, e2]; exact max_eq_left (by linarith)
    have w3 : wt1 v3 s = 4 - s := by
      simp only [wt1, lo, hi, e3]; rw [max_eq_right] <;> linarith
    have w4 : wt1 v4 s = s - 3 := by
      simp only [wt1, lo, hi, e4]; rw [max_eq_right] <;> linarith
    rw [w0, w1, w2, w3, w4]
    simp only [val]
    constructor <;> ring

/-! ## A sum of lengths is an integral over the levels -/

/-- If `ρ l = i` for the levels `l` between `A i` and `B i`, up to end points, then a sum weighted by the lengths of these
intervals is an integral over all levels. -/
theorem sum_length {ι : Type*} [Fintype ι] (ρ : ℝ → ι) (A B : ι → ℝ) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, B i ≤ 1)
    (h1 : ∀ i, ∀ l ∈ Ioo (0 : ℝ) 1, A i < l → l < B i → ρ l = i)
    (h2 : ∀ l ∈ Ioo (0 : ℝ) 1, A (ρ l) ≤ l ∧ l ≤ B (ρ l)) (f : ι → ℝ) :
    ∑ i, max 0 (B i - A i) * f i = ∫ l in Ioo (0 : ℝ) 1, f (ρ l) := by
  classical
  have hfin : (range A ∪ range B).Finite := (finite_range A).union (finite_range B)
  have hN : ∀ᵐ l ∂(volume : Measure ℝ), l ∈ (range A ∪ range B)ᶜ :=
    compl_mem_ae_iff.2 (hfin.measure_zero volume)
  have e : ∀ᵐ l ∂(volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1),
      f (ρ l) = ∑ i, (Ioo (A i) (B i)).indicator (fun _ => f i) l := by
    filter_upwards [ae_restrict_of_ae hN, ae_restrict_mem measurableSet_Ioo] with l hl hl'
    rw [Finset.sum_eq_single (ρ l)]
    · have hA' : A (ρ l) ≠ l := fun h => hl (Or.inl ⟨ρ l, h⟩)
      have hB' : l ≠ B (ρ l) := fun h => hl (Or.inr ⟨ρ l, h.symm⟩)
      have hm : l ∈ Ioo (A (ρ l)) (B (ρ l)) :=
        ⟨lt_of_le_of_ne (h2 l hl').1 hA', lt_of_le_of_ne (h2 l hl').2 hB'⟩
      rw [Set.indicator_apply, if_pos hm]
    · intro i _ hi
      rw [Set.indicator_apply, if_neg]
      exact fun hm => hi (h1 i l hl' hm.1 hm.2).symm
    · exact fun h => absurd (Finset.mem_univ _) h
  have hint : ∀ i ∈ (Finset.univ : Finset ι), Integrable ((Ioo (A i) (B i)).indicator fun _ => f i)
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) := fun i _ =>
    (integrable_const (f i)).indicator measurableSet_Ioo
  rw [integral_congr_ae e, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : Ioo (0 : ℝ) 1 ∩ Ioo (A i) (B i) = Ioo (A i) (B i) :=
    inter_eq_right.2 (Ioo_subset_Ioo (hA i) (hB i))
  rw [setIntegral_indicator measurableSet_Ioo, hs, setIntegral_const, smul_eq_mul, measureReal_def,
    Real.volume_Ioo, ENNReal.toReal_ofReal', max_comm]

/-! ## Cells and their weights -/

/-- A cell of the cube `[0,4]^G`, cut into half-cubes. The order is "is a face of". -/
abbrev Cell (G : Type*) := G → Val

variable {G : Type*} [Fintype G] [Nonempty G]

/-- Round all coordinates at the level `l`. -/
def round (t : G → ℝ) (l : ℝ) : Cell G := fun v => rd (t v) l

/-- Lower end of the levels at which `t` is rounded to `r`. -/
def low (r : Cell G) (t : G → ℝ) : ℝ :=
  (Finset.univ : Finset G).sup' Finset.univ_nonempty fun v => lo (r v) (t v)

/-- Upper end of the levels at which `t` is rounded to `r`. -/
def upp (r : Cell G) (t : G → ℝ) : ℝ :=
  (Finset.univ : Finset G).inf' Finset.univ_nonempty fun v => hi (r v) (t v)

/-- The barycentric coordinate of `t` at the barycentre of the cell `r`. -/
def wt (r : Cell G) (t : G → ℝ) : ℝ := max 0 (upp r t - low r t)

/-- `t` lies in the cube. -/
def Box (t : G → ℝ) : Prop := ∀ v, 0 ≤ t v ∧ t v ≤ 4

theorem wt_nonneg (r : Cell G) (t : G → ℝ) : 0 ≤ wt r t := le_max_left _ _

theorem low_nonneg (r : Cell G) (t : G → ℝ) : 0 ≤ low r t :=
  (lo_nonneg _ _).trans
    (Finset.le_sup' (fun v => lo (r v) (t v)) (Finset.mem_univ (Classical.arbitrary G)))

theorem upp_le_one (r : Cell G) (t : G → ℝ) : upp r t ≤ 1 :=
  (Finset.inf'_le (fun v => hi (r v) (t v)) (Finset.mem_univ (Classical.arbitrary G))).trans (hi_le_one _ _)

theorem continuous_wt (r : Cell G) : Continuous fun t : G → ℝ => wt r t := by
  unfold wt upp low
  refine continuous_const.max (Continuous.sub ?_ ?_)
  · exact Continuous.finset_inf'_apply _ fun v _ => (continuous_hi (r v)).comp (continuous_apply v)
  · exact Continuous.finset_sup'_apply _ fun v _ => (continuous_lo (r v)).comp (continuous_apply v)

theorem round_eq {t : G → ℝ} (ht : Box t) {r : Cell G} {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) (h : low r t < l)
    (h' : l < upp r t) : round t l = r := by
  funext v
  exact (rd_spec (ht v).1 (ht v).2 hl.1 hl.2).2.2 (r v)
    (lt_of_le_of_lt (Finset.le_sup' (fun v => lo (r v) (t v)) (Finset.mem_univ v)) h)
    (lt_of_lt_of_le h' (Finset.inf'_le (fun v => hi (r v) (t v)) (Finset.mem_univ v)))

theorem round_mem {t : G → ℝ} (ht : Box t) {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    low (round t l) t ≤ l ∧ l ≤ upp (round t l) t :=
  ⟨Finset.sup'_le _ _ fun v _ => (rd_spec (ht v).1 (ht v).2 hl.1 hl.2).1,
    Finset.le_inf' _ _ fun v _ => (rd_spec (ht v).1 (ht v).2 hl.1 hl.2).2.1⟩

theorem exists_level {t : G → ℝ} (ht : Box t) {r : Cell G} (h : 0 < wt r t) :
    ∃ l, 0 < l ∧ l < 1 ∧ round t l = r := by
  have h1 : low r t < upp r t := by
    unfold wt at h
    rcases lt_max_iff.1 h with h | h
    · exact absurd h (lt_irrefl _)
    · linarith
  have h2 := low_nonneg r t
  have h3 := upp_le_one r t
  refine ⟨(low r t + upp r t) / 2, by linarith, by linarith, round_eq ht ⟨by linarith, by linarith⟩ ?_ ?_⟩ <;>
    linarith

/-- **The cells with positive weight form a chain.** -/
theorem wt_chain {t : G → ℝ} (ht : Box t) {r r' : Cell G} (h : 0 < wt r t) (h' : 0 < wt r' t) :
    r ≤ r' ∨ r' ≤ r := by
  obtain ⟨l, l0, l1, rfl⟩ := exists_level ht h
  obtain ⟨l', l0', l1', rfl⟩ := exists_level ht h'
  rcases le_total l l' with e | e
  · exact Or.inl fun v => rd_mono (ht v).1 (ht v).2 l0 e l1'
  · exact Or.inr fun v => rd_mono (ht v).1 (ht v).2 l0' e l1

variable [DecidableEq G]

/-- A sum over all cells that depends only on one coordinate is a sum over the five values of this coordinate. -/
theorem sum_wt_coord {t : G → ℝ} (ht : Box t) (v : G) (f : Val → ℝ) :
    ∑ r : Cell G, wt r t * f (r v) = ∑ c, wt1 c (t v) * f c := by
  have h1 : ∑ r : Cell G, wt r t * f (r v) = ∫ l in Ioo (0 : ℝ) 1, f (rd (t v) l) :=
    sum_length (fun l => round t l) (fun r => low r t) (fun r => upp r t) (fun r => low_nonneg r t)
      (fun r => upp_le_one r t) (fun _ _ hl a b => round_eq ht hl a b) (fun _ hl => round_mem ht hl)
      (fun r => f (r v))
  have h2 : ∑ c, wt1 c (t v) * f c = ∫ l in Ioo (0 : ℝ) 1, f (rd (t v) l) :=
    sum_length (fun l => rd (t v) l) (fun c => lo c (t v)) (fun c => hi c (t v)) (fun c => lo_nonneg c _)
      (fun c => hi_le_one c _) (fun c _ hl a b => (rd_spec (ht v).1 (ht v).2 hl.1 hl.2).2.2 c a b)
      (fun _ hl => ⟨(rd_spec (ht v).1 (ht v).2 hl.1 hl.2).1, (rd_spec (ht v).1 (ht v).2 hl.1 hl.2).2.1⟩) f
  exact h1.trans h2.symm

/-- **The weights have sum 1.** -/
theorem sum_wt {t : G → ℝ} (ht : Box t) : ∑ r : Cell G, wt r t = 1 := by
  have h := sum_wt_coord ht (Classical.arbitrary G) fun _ => 1
  simp only [mul_one] at h
  rw [h, (wt1_sums (ht _).1 (ht _).2).1]

/-- **`t` is the weighted mean of the cells.** -/
theorem sum_wt_val {t : G → ℝ} (ht : Box t) (v : G) : ∑ r : Cell G, wt r t * val (r v) = t v := by
  rw [sum_wt_coord ht v val, (wt1_sums (ht v).1 (ht v).2).2]

/-! ## Weights on a chain can be prescribed -/

/-- The point with the weights `w`. -/
def mean (w : Cell G → ℝ) : G → ℝ := fun v => ∑ r, w r * val (r v)

omit [Nonempty G] in
theorem mean_box {w : Cell G → ℝ} (w0 : ∀ r, 0 ≤ w r) (w1 : ∑ r, w r = 1) : Box (mean w) := by
  intro v
  refine ⟨Finset.sum_nonneg fun r _ => mul_nonneg (w0 r) (val_nonneg _), ?_⟩
  calc mean w v ≤ ∑ r, w r * 4 := Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (val_le_four _) (w0 r)
    _ = 4 := by rw [← Finset.sum_mul, w1, one_mul]

omit [Nonempty G] in
theorem abs_mean_sub_le {w : Cell G → ℝ} (w0 : ∀ r, 0 ≤ w r) (w1 : ∑ r, w r = 1) (v : G) (c : ℝ) :
    |mean w v - c| ≤ ∑ r, w r * |val (r v) - c| := by
  have h : mean w v - c = ∑ r, w r * (val (r v) - c) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, w1, one_mul]
    rfl
  rw [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
  rw [abs_mul, abs_of_nonneg (w0 r)]

/-- **Weights on a chain can be prescribed.** -/
theorem wt_eq {w : Cell G → ℝ} (w0 : ∀ r, 0 ≤ w r) (w1 : ∑ r, w r = 1)
    (hc : ∀ r r', w r ≠ 0 → w r' ≠ 0 → r ≤ r' ∨ r' ≤ r) (r : Cell G) : wt r (mean w) = w r := by
  classical
  have main : ∀ r, w r ≤ wt r (mean w) := by
    intro r
    by_cases hr : w r = 0
    · rw [hr]
      exact wt_nonneg _ _
    obtain ⟨L, hL⟩ : ∃ L, L = ∑ r', if r' < r then w r' else 0 := ⟨_, rfl⟩
    obtain ⟨U, hU⟩ : ∃ U, U = ∑ r', if r < r' then w r' else 0 := ⟨_, rfl⟩
    have L0 : 0 ≤ L := by
      rw [hL]
      refine Finset.sum_nonneg fun r' _ => ?_
      split_ifs
      exacts [w0 r', le_refl _]
    have U0 : 0 ≤ U := by
      rw [hU]
      refine Finset.sum_nonneg fun r' _ => ?_
      split_ifs
      exacts [w0 r', le_refl _]
    have hs : ∀ r', w r' =
        (if r' < r then w r' else 0) + (if r' = r then w r' else 0) + (if r < r' then w r' else 0) := by
      intro r'
      by_cases h : w r' = 0
      · simp [h]
      rcases hc r' r h hr with h1 | h1
      · rcases h1.eq_or_lt with h2 | h2
        · subst h2
          simp
        · rw [if_pos h2, if_neg h2.ne, if_neg (lt_asymm h2)]
          ring
      · rcases h1.eq_or_lt with h2 | h2
        · subst h2
          simp
        · rw [if_neg (lt_asymm h2), if_neg h2.ne', if_pos h2]
          ring
    have hLU : L + w r + U = 1 := by
      rw [← w1, Finset.sum_congr rfl fun r' _ => hs r', Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq' Finset.univ r w, if_pos (Finset.mem_univ r), ← hL, ← hU]
    have h1 : low r (mean w) ≤ L := by
      refine Finset.sup'_le _ _ fun v _ => ?_
      by_cases ho : isOdd (r v) = true
      · rw [lo_of_odd ho, hL]
        refine (abs_mean_sub_le w0 w1 v _).trans (Finset.sum_le_sum fun r' _ => ?_)
        by_cases h : w r' = 0
        · simp [h]
        rcases hc r' r h hr with h1 | h1
        · rcases h1.eq_or_lt with h2 | h2
          · subst h2
            simp
          · rw [if_pos h2]
            exact mul_le_of_le_one_right (w0 r') (dist_face _ _ (face_of_le (h1 v)))
        · rw [← face_odd _ _ ho (face_of_le (h1 v)), sub_self, abs_zero, mul_zero]
          split_ifs
          exacts [w0 r', le_refl _]
      · rw [lo_of_even (by simpa using ho)]
        exact L0
    have h2 : L + w r ≤ upp r (mean w) := by
      refine Finset.le_inf' _ _ fun v _ => ?_
      by_cases ho : isOdd (r v) = true
      · rw [hi_of_odd ho]
        linarith
      · have he : isOdd (r v) = false := by simpa using ho
        have h3 : |mean w v - val (r v)| ≤ U := by
          rw [hU]
          refine (abs_mean_sub_le w0 w1 v _).trans (Finset.sum_le_sum fun r' _ => ?_)
          by_cases h : w r' = 0
          · simp [h]
          rcases hc r r' hr h with h1 | h1
          · rcases h1.eq_or_lt with h2 | h2
            · subst h2
              simp
            · rw [if_pos h2, abs_sub_comm]
              exact mul_le_of_le_one_right (w0 r') (dist_face _ _ (face_of_le (h1 v)))
          · rw [face_even _ _ he (face_of_le (h1 v)), sub_self, abs_zero, mul_zero]
            split_ifs
            exacts [w0 r', le_refl _]
        rw [hi_of_even he]
        linarith
    have h3 : w r ≤ upp r (mean w) - low r (mean w) := by linarith
    exact h3.trans (le_max_right _ _)
  exact ((Finset.sum_eq_sum_iff_of_le fun r _ => main r).1
    (w1.trans (sum_wt (mean_box w0 w1)).symm) r (Finset.mem_univ r)).symm

/-! ## The scale: from `[0,1]` to `[0,4]`, constant 2 on `[1/5, 4/5]` -/

/-- `10x` up to `1/5`, then 2 up to `4/5`, then `10x - 6`. -/
def scale (x : ℝ) : ℝ := min (10 * x) 2 + max (10 * x - 8) 0

theorem continuous_scale : Continuous scale :=
  ((continuous_const.mul continuous_id).min continuous_const).add
    (((continuous_const.mul continuous_id).sub continuous_const).max continuous_const)

theorem scale_low {x : ℝ} (h : x ≤ 1 / 5) : scale x = 10 * x := by
  unfold scale
  rw [min_eq_left (by linarith), max_eq_right (by linarith), add_zero]

theorem scale_mid {x : ℝ} (h : 1 / 5 ≤ x) (h' : x ≤ 4 / 5) : scale x = 2 := by
  unfold scale
  rw [min_eq_right (by linarith), max_eq_right (by linarith), add_zero]

theorem scale_high {x : ℝ} (h : 4 / 5 ≤ x) : scale x = 10 * x - 6 := by
  unfold scale
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  ring

theorem scale_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ scale x := by
  rcases le_total x (1 / 5) with h1 | h1
  · rw [scale_low h1]
    linarith
  rcases le_total x (4 / 5) with h2 | h2
  · rw [scale_mid h1 h2]
    norm_num
  · rw [scale_high h2]
    linarith

theorem scale_le_four {x : ℝ} (h : x ≤ 1) : scale x ≤ 4 := by
  rcases le_total x (1 / 5) with h1 | h1
  · rw [scale_low h1]
    linarith
  rcases le_total x (4 / 5) with h2 | h2
  · rw [scale_mid h1 h2]
    norm_num
  · rw [scale_high h2]
    linarith

/-- If `scale x` is not 2, it can be moved to any value on the same side of 2 by moving `x` with slope `1/10`. -/
theorem scale_move {x s : ℝ} (h : scale x < 2 ∧ s ≤ 2 ∨ 2 < scale x ∧ 2 ≤ s) :
    scale (x + (s - scale x) / 10) = s := by
  rcases le_total x (1 / 5) with h1 | h1
  · rw [scale_low h1] at h ⊢
    rcases h with ⟨_, h3⟩ | ⟨h2, _⟩
    · have e : x + (s - 10 * x) / 10 = s / 10 := by ring
      rw [e, scale_low (by linarith)]
      ring
    · exfalso
      linarith
  rcases le_total x (4 / 5) with h2 | h2
  · rw [scale_mid h1 h2] at h
    exfalso
    rcases h with ⟨h3, _⟩ | ⟨h3, _⟩ <;> exact lt_irrefl _ h3
  · rw [scale_high h2] at h ⊢
    rcases h with ⟨h3, _⟩ | ⟨_, h4⟩
    · exfalso
      linarith
    · have e : x + (s - (10 * x - 6)) / 10 = (s + 6) / 10 := by ring
      rw [e, scale_high (by linarith)]
      ring

end

end AsphericalHopfQuestion.Aspherical.HalfCube
