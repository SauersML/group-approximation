/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Construction.Basic

/-!
# A finite simplicial complex as a compact domain, and the product of a domain with a cube

* `exists_domain`: every finite simplicial complex with a vertex is homotopy equivalent to the
  carrier `{H ≤ 0}` of a `Domain` (`FinComplex.domain`, `FinComplex.domainEquiv`).
* `exists_cube`: the product of a domain with the cube `[-1, 1]^κ` is a domain on `ι ⊕ κ` with the
  same number of boxes (`Domain.cube`, `Domain.isCube_cube`).

The function `H` of a complex is a maximum of minima of functions `±(x i - p)`, where `p` is one of
the four levels `-1`, `1/4`, `1/2`, `2`:

`H x = max (max_T min_{i ∈ T} (x i - 1/4), max_i (-1 - x i), max_i (x i - 2), min_i (1/2 - x i))`,

where `T` runs over the sets of vertices that are not faces.  All coordinates are moved by one
function `turn` on the line that is `1` near `1/4` and `2` and `-1` near `-1` and `1/2`.  So each of
the functions `±(x i - p)` grows with speed one where its value is small, and never faster than
that.  Two inequalities on real numbers (`step_le`, `le_step`) carry this over to `H`.
-/

@[expose] public section

set_option autoImplicit false

namespace DegreeOneSelfMap.Construction

open Topology ContinuousMap

/-! ## Inequalities on real numbers -/

section Real

/-- A quantity `a ≤ u` that moves with speed `w`, `|w| ≤ 1`, stays below `u + s`, if the speed is
one or `a` is far from `0`. -/
theorem step_le {a w u s : ℝ} (hw : |w| ≤ 1) (h : w = 1 ∨ |u| + 2 * |s| ≤ |a|) (ha : a ≤ u) :
    a + s * w ≤ u + s := by
  rcases h with rfl | h
  · linarith
  · have h1 : |s * w| ≤ |s| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg s) hw
    have h2 := (abs_le.1 h1).2
    have h3 := neg_abs_le u
    have h4 := neg_abs_le s
    have h5 := abs_nonneg s
    have h6 := le_abs_self u
    rcases abs_cases a with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h <;> linarith

/-- The same from below. -/
theorem le_step {a w u s : ℝ} (hw : |w| ≤ 1) (h : w = 1 ∨ |u| + 2 * |s| ≤ |a|) (ha : u ≤ a) :
    u + s ≤ a + s * w := by
  rcases h with rfl | h
  · linarith
  · have h1 : |s * w| ≤ |s| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg s) hw
    have h2 := (abs_le.1 h1).1
    have h3 := neg_abs_le u
    have h4 := le_abs_self s
    have h5 := abs_nonneg s
    have h6 := le_abs_self u
    rcases abs_cases a with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h <;> linarith

theorem budget {u s c : ℝ} (t : ℝ) (hu : |u| ≤ c) (hus : |u + s| ≤ c) :
    |t - t| + (|u| + 2 * |s|) ≤ 5 * c := by
  have h : |s| ≤ 2 * c :=
    abs_le.2 ⟨by linarith [(abs_le.1 hu).2, (abs_le.1 hus).1],
      by linarith [(abs_le.1 hu).1, (abs_le.1 hus).2]⟩
  rw [sub_self, abs_zero]
  linarith

theorem line_le {a b p t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : a ≤ p) (hb : b ≤ p) :
    (1 - t) * a + t * b ≤ p := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha), mul_nonneg h0 (sub_nonneg.2 hb)]

theorem le_line {a b p t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : p ≤ a) (hb : p ≤ b) :
    p ≤ (1 - t) * a + t * b := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha), mul_nonneg h0 (sub_nonneg.2 hb)]

/-- The function that is `0` up to `r`, `1` from `r + 1/10` on, and linear between. -/
noncomputable def ramp (r t : ℝ) : ℝ := max 0 (min 1 (10 * (t - r)))

theorem ramp_nonneg (r t : ℝ) : 0 ≤ ramp r t := le_max_left _ _

theorem ramp_le_one (r t : ℝ) : ramp r t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem ramp_of_le {r t : ℝ} (h : t ≤ r) : ramp r t = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem ramp_of_ge {r t : ℝ} (h : r + 1 / 10 ≤ t) : ramp r t = 1 := by
  rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem continuous_ramp (r : ℝ) : Continuous (ramp r) := by
  unfold ramp
  fun_prop

theorem abs_ramp_sub_le (r a b : ℝ) : |ramp r a - ramp r b| ≤ 10 * |a - b| := by
  have h1 : |ramp r a - ramp r b| ≤
      max |(0 : ℝ) - 0| |min 1 (10 * (a - r)) - min 1 (10 * (b - r))| :=
    abs_max_sub_max_le_max _ _ _ _
  have h2 : |min 1 (10 * (a - r)) - min 1 (10 * (b - r))| ≤
      max |(1 : ℝ) - 1| |10 * (a - r) - 10 * (b - r)| :=
    abs_min_sub_min_le_max _ _ _ _
  have h3 : 10 * (a - r) - 10 * (b - r) = 10 * (a - b) := by ring
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h1 h2
  rw [h3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at h2
  exact h1.trans h2

/-- The direction in which a coordinate is moved: `-1` up to `0`, `1` on `[1/10, 7/20]`, `-1` on
`[9/20, 1]`, `1` from `11/10` on, and linear between. -/
noncomputable def turn (t : ℝ) : ℝ := -1 + 2 * ramp 0 t - 2 * ramp (7 / 20) t + 2 * ramp 1 t

theorem continuous_turn : Continuous turn := by
  have h0 := continuous_ramp 0
  have h1 := continuous_ramp (7 / 20)
  have h2 := continuous_ramp 1
  unfold turn
  fun_prop

theorem abs_turn_le (t : ℝ) : |turn t| ≤ 1 := by
  have h1 := ramp_nonneg 0 t
  have h2 := ramp_le_one 0 t
  have h3 := ramp_nonneg (7 / 20) t
  have h4 := ramp_le_one (7 / 20) t
  have h5 := ramp_nonneg 1 t
  have h6 := ramp_le_one 1 t
  rw [abs_le]
  unfold turn
  rcases le_total t (7 / 20) with h | h
  · have e1 : ramp (7 / 20) t = 0 := ramp_of_le h
    have e2 : ramp 1 t = 0 := ramp_of_le (by linarith)
    constructor <;> linarith
  · have e0 : ramp 0 t = 1 := ramp_of_ge (by linarith)
    rcases le_total t 1 with h' | h'
    · have e2 : ramp 1 t = 0 := ramp_of_le h'
      constructor <;> linarith
    · have e1 : ramp (7 / 20) t = 1 := ramp_of_ge (by linarith)
      constructor <;> linarith

theorem turn_low {t : ℝ} (h : t ≤ 0) : turn t = -1 := by
  have e0 : ramp 0 t = 0 := ramp_of_le h
  have e1 : ramp (7 / 20) t = 0 := ramp_of_le (by linarith)
  have e2 : ramp 1 t = 0 := ramp_of_le (by linarith)
  unfold turn
  linarith

theorem turn_quarter {t : ℝ} (h : 1 / 10 ≤ t) (h' : t ≤ 7 / 20) : turn t = 1 := by
  have e0 : ramp 0 t = 1 := ramp_of_ge (by linarith)
  have e1 : ramp (7 / 20) t = 0 := ramp_of_le h'
  have e2 : ramp 1 t = 0 := ramp_of_le (by linarith)
  unfold turn
  linarith

theorem turn_half {t : ℝ} (h : 9 / 20 ≤ t) (h' : t ≤ 1) : turn t = -1 := by
  have e0 : ramp 0 t = 1 := ramp_of_ge (by linarith)
  have e1 : ramp (7 / 20) t = 1 := ramp_of_ge (by linarith)
  have e2 : ramp 1 t = 0 := ramp_of_le h'
  unfold turn
  linarith

theorem turn_two {t : ℝ} (h : 11 / 10 ≤ t) : turn t = 1 := by
  have e0 : ramp 0 t = 1 := ramp_of_ge (by linarith)
  have e1 : ramp (7 / 20) t = 1 := ramp_of_ge (by linarith)
  have e2 : ramp 1 t = 1 := ramp_of_ge (by linarith)
  unfold turn
  linarith

theorem abs_turn_sub_le (a b : ℝ) : |turn a - turn b| ≤ 60 * |a - b| := by
  have h0 := abs_le.1 (abs_ramp_sub_le 0 a b)
  have h1 := abs_le.1 (abs_ramp_sub_le (7 / 20) a b)
  have h2 := abs_le.1 (abs_ramp_sub_le 1 a b)
  rw [abs_le]
  unfold turn
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

end Real

/-! ## Maxima of minima -/

section MaxMin

variable {ι J : Type} [Fintype J] [Nonempty J] (I : J → Finset ι) (hI : ∀ j, (I j).Nonempty)
  (σ p : J → ℝ)

/-- The maximum over `j` of the minimum over `i ∈ I j` of `σ j * (x i - p j)`. -/
noncomputable def maxMin : C(ι → ℝ, ℝ) where
  toFun x := Finset.univ.sup' Finset.univ_nonempty fun j ↦
    (I j).inf' (hI j) fun i ↦ σ j * (x i - p j)
  continuous_toFun := Continuous.finset_sup'_apply _ fun j _ ↦
    Continuous.finset_inf'_apply _ fun i _ ↦ by fun_prop

variable {I hI σ p}

theorem maxMin_le {x : ι → ℝ} {u : ℝ} :
    maxMin I hI σ p x ≤ u ↔ ∀ j, ∃ i ∈ I j, σ j * (x i - p j) ≤ u := by
  change (Finset.univ.sup' Finset.univ_nonempty fun j ↦
    (I j).inf' (hI j) fun i ↦ σ j * (x i - p j)) ≤ u ↔ _
  rw [Finset.sup'_le_iff]
  exact ⟨fun h j ↦ (Finset.inf'_le_iff _).1 (h j (Finset.mem_univ j)),
    fun h j _ ↦ (Finset.inf'_le_iff _).2 (h j)⟩

theorem le_maxMin {x : ι → ℝ} {u : ℝ} :
    u ≤ maxMin I hI σ p x ↔ ∃ j, ∀ i ∈ I j, u ≤ σ j * (x i - p j) := by
  change u ≤ (Finset.univ.sup' Finset.univ_nonempty fun j ↦
    (I j).inf' (hI j) fun i ↦ σ j * (x i - p j)) ↔ _
  rw [Finset.le_sup'_iff]
  exact ⟨fun ⟨j, _, h⟩ ↦ ⟨j, (Finset.le_inf'_iff _ _).1 h⟩,
    fun ⟨j, h⟩ ↦ ⟨j, Finset.mem_univ j, (Finset.le_inf'_iff _ _).2 h⟩⟩

theorem move_eq (σ p : ℝ) (z d : ι → ℝ) (s : ℝ) (i : ι) :
    σ * ((z + s • d) i - p) = σ * (z i - p) + s * (σ * d i) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem maxMin_add_le {z d : ι → ℝ} {u s : ℝ} (hw : ∀ j i, |σ j * d i| ≤ 1)
    (h : ∀ j i, σ j * d i = 1 ∨ |u| + 2 * |s| ≤ |σ j * (z i - p j)|)
    (hz : maxMin I hI σ p z ≤ u) : maxMin I hI σ p (z + s • d) ≤ u + s := by
  rw [maxMin_le] at hz ⊢
  intro j
  obtain ⟨i, hi, hle⟩ := hz j
  refine ⟨i, hi, ?_⟩
  rw [move_eq]
  exact step_le (hw j i) (h j i) hle

theorem le_maxMin_add {z d : ι → ℝ} {u s : ℝ} (hw : ∀ j i, |σ j * d i| ≤ 1)
    (h : ∀ j i, σ j * d i = 1 ∨ |u| + 2 * |s| ≤ |σ j * (z i - p j)|)
    (hz : u ≤ maxMin I hI σ p z) : u + s ≤ maxMin I hI σ p (z + s • d) := by
  rw [le_maxMin] at hz ⊢
  obtain ⟨j, hj⟩ := hz
  refine ⟨j, fun i hi ↦ ?_⟩
  rw [move_eq]
  exact le_step (hw j i) (h j i) (hj i hi)

end MaxMin

/-- A finite union of closed boxes is compact. -/
theorem isCompact_of_boxes {ι : Type} {n : ℕ} {l u : Fin n → ι → ℝ} {A : Set (ι → ℝ)}
    (h : A = ⋃ j, Set.Icc (l j) (u j)) : IsCompact A := by
  rw [h]
  exact isCompact_iUnion fun _ ↦ isCompact_Icc

/-- Two maps into a set are homotopic if the segments between their values stay in the set. -/
theorem homotopic_of_line {Y ι : Type} [TopologicalSpace Y] {A : Set (ι → ℝ)} (f g : C(Y, A))
    (h : ∀ y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (1 - t) • (f y : ι → ℝ) + t • (g y : ι → ℝ) ∈ A) : f.Homotopic g := by
  have hf : Continuous fun y ↦ (f y : ι → ℝ) := continuous_subtypeVal.comp f.continuous
  have hg : Continuous fun y ↦ (g y : ι → ℝ) := continuous_subtypeVal.comp g.continuous
  have ht : Continuous fun q : unitInterval × Y ↦ (q.1 : ℝ) :=
    continuous_subtypeVal.comp continuous_fst
  exact ⟨{
    toFun := fun q ↦ ⟨(1 - (q.1 : ℝ)) • (f q.2 : ι → ℝ) + (q.1 : ℝ) • (g q.2 : ι → ℝ),
      h q.2 q.1 q.1.2.1 q.1.2.2⟩
    continuous_toFun := (((continuous_const.sub ht).smul (hf.comp continuous_snd)).add
      (ht.smul (hg.comp continuous_snd))).subtype_mk _
    map_zero_left := fun y ↦ Subtype.ext (by simp)
    map_one_left := fun y ↦ Subtype.ext (by simp) }⟩

/-! ## The domain of a finite complex -/

namespace FinComplex

variable {V : Type} (L : FinComplex V)

/-- The terms of the maximum: a set that is not a face, a lower bound or an upper bound for one
coordinate, and the lower bound for the largest coordinate. -/
abbrev Clause : Type := {T : Finset V // T ∉ L.faces} ⊕ V ⊕ V ⊕ Unit

noncomputable instance [Fintype V] : Fintype L.Clause := Fintype.ofFinite _

instance : Nonempty L.Clause := ⟨.inr (.inr (.inr ()))⟩

/-- The set of coordinates of a term. -/
def clauseSet [Fintype V] : L.Clause → Finset V
  | .inl T => T.1
  | .inr (.inl v) => {v}
  | .inr (.inr (.inl v)) => {v}
  | .inr (.inr (.inr _)) => Finset.univ

/-- The sign of a term. -/
noncomputable def clauseSign : L.Clause → ℝ
  | .inl _ => 1
  | .inr (.inl _) => -1
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => -1

/-- The level of a term. -/
noncomputable def clauseLevel : L.Clause → ℝ
  | .inl _ => 1 / 4
  | .inr (.inl _) => -1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 1 / 2

theorem abs_clauseSign (j : L.Clause) : |L.clauseSign j| = 1 := by
  rcases j with T | v | v | v
  · exact abs_one
  · exact (abs_neg (1 : ℝ)).trans abs_one
  · exact abs_one
  · exact (abs_neg (1 : ℝ)).trans abs_one

theorem abs_clauseSign_mul_turn (j : L.Clause) (t : ℝ) : |L.clauseSign j * turn t| ≤ 1 := by
  rw [abs_mul, abs_clauseSign, one_mul]
  exact abs_turn_le t

theorem clauseSign_mul_turn (j : L.Clause) {t : ℝ}
    (h : |L.clauseSign j * (t - L.clauseLevel j)| ≤ 1 / 20) : L.clauseSign j * turn t = 1 := by
  rcases j with T | v | v | v
  · have h' : |(1 : ℝ) * (t - 1 / 4)| ≤ 1 / 20 := h
    rw [abs_le] at h'
    change (1 : ℝ) * turn t = 1
    rw [turn_quarter (by linarith [h'.1]) (by linarith [h'.2]), one_mul]
  · have h' : |(-1 : ℝ) * (t - -1)| ≤ 1 / 20 := h
    rw [abs_le] at h'
    change (-1 : ℝ) * turn t = 1
    rw [turn_low (by linarith [h'.1])]
    norm_num
  · have h' : |(1 : ℝ) * (t - 2)| ≤ 1 / 20 := h
    rw [abs_le] at h'
    change (1 : ℝ) * turn t = 1
    rw [turn_two (by linarith [h'.1]), one_mul]
  · have h' : |(-1 : ℝ) * (t - 1 / 2)| ≤ 1 / 20 := h
    rw [abs_le] at h'
    change (-1 : ℝ) * turn t = 1
    rw [turn_half (by linarith [h'.2]) (by linarith [h'.1])]
    norm_num

/-- At a coordinate `b` near `a` a term is far from `0`, or it has speed one in the direction that
belongs to `a`. -/
theorem clause_near (j : L.Clause) {a b u s : ℝ} (h : |a - b| + (|u| + 2 * |s|) ≤ 1 / 20) :
    L.clauseSign j * turn a = 1 ∨
      |u| + 2 * |s| ≤ |L.clauseSign j * (b - L.clauseLevel j)| := by
  by_cases ha : |L.clauseSign j * (a - L.clauseLevel j)| ≤ 1 / 20
  · exact .inl (L.clauseSign_mul_turn j ha)
  · right
    have h1 := abs_sub_abs_le_abs_sub (L.clauseSign j * (a - L.clauseLevel j))
      (L.clauseSign j * (b - L.clauseLevel j))
    have h2 : L.clauseSign j * (a - L.clauseLevel j) - L.clauseSign j * (b - L.clauseLevel j) =
        L.clauseSign j * (a - b) := by ring
    rw [h2, abs_mul (L.clauseSign j) (a - b), abs_clauseSign, one_mul] at h1
    linarith [not_le.1 ha]

variable (V) in
/-- The direction field: every coordinate is moved by `turn`. -/
noncomputable def domainDir : C(V → ℝ, V → ℝ) where
  toFun x i := turn (x i)
  continuous_toFun := continuous_pi fun i ↦ continuous_turn.comp (continuous_apply i)

theorem lipschitzWith_domainDir [Fintype V] : LipschitzWith 60 (domainDir V) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  refine (dist_pi_le_iff (by positivity)).2 fun i ↦ ?_
  have h1 : |turn (x i) - turn (y i)| ≤ 60 * |x i - y i| := abs_turn_sub_le _ _
  have h2 : |x i - y i| ≤ dist x y := dist_le_pi_dist x y i
  change |turn (x i) - turn (y i)| ≤ ((60 : NNReal) : ℝ) * dist x y
  have h3 : ((60 : NNReal) : ℝ) = 60 := by norm_num
  rw [h3]
  linarith

variable [Fintype V] [Nonempty V]

theorem clauseSet_nonempty (j : L.Clause) : (L.clauseSet j).Nonempty := by
  rcases j with ⟨T, hT⟩ | v | v | v
  · rw [← Finset.ne_empty_iff_nonempty]
    intro h
    have h' : T = ∅ := h
    rw [h'] at hT
    obtain ⟨v⟩ := ‹Nonempty V›
    exact hT (L.down_closed (L.singleton_mem v) (Finset.empty_subset _))
  · exact Finset.singleton_nonempty v
  · exact Finset.singleton_nonempty v
  · exact Finset.univ_nonempty

/-- The function whose domain `{H ≤ 0}` is a neighbourhood of the complex. -/
noncomputable def domainH : C(V → ℝ, ℝ) :=
  maxMin L.clauseSet L.clauseSet_nonempty L.clauseSign L.clauseLevel

theorem domainH_le {x : V → ℝ} {u : ℝ} : L.domainH x ≤ u ↔
    (∀ T ∉ L.faces, ∃ i ∈ T, x i - 1 / 4 ≤ u) ∧ (∀ v, -1 - x v ≤ u) ∧ (∀ v, x v - 2 ≤ u) ∧
      ∃ v, 1 / 2 - x v ≤ u := by
  unfold domainH
  rw [maxMin_le]
  constructor
  · intro h
    refine ⟨fun T hT ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, ?_⟩
    · obtain ⟨i, hi, h1⟩ := h (.inl ⟨T, hT⟩)
      have h2 : (1 : ℝ) * (x i - 1 / 4) ≤ u := h1
      exact ⟨i, hi, by linarith⟩
    · obtain ⟨i, hi, h1⟩ := h (.inr (.inl v))
      have hi' : i = v := Finset.mem_singleton.1 hi
      have h2 : (-1 : ℝ) * (x i - -1) ≤ u := h1
      rw [hi'] at h2
      linarith
    · obtain ⟨i, hi, h1⟩ := h (.inr (.inr (.inl v)))
      have hi' : i = v := Finset.mem_singleton.1 hi
      have h2 : (1 : ℝ) * (x i - 2) ≤ u := h1
      rw [hi'] at h2
      linarith
    · obtain ⟨i, -, h1⟩ := h (.inr (.inr (.inr ())))
      have h2 : (-1 : ℝ) * (x i - 1 / 2) ≤ u := h1
      exact ⟨i, by linarith⟩
  · rintro ⟨h1, h2, h3, v, h4⟩ (⟨T, hT⟩ | w | w | w)
    · obtain ⟨i, hi, h⟩ := h1 T hT
      refine ⟨i, hi, ?_⟩
      change (1 : ℝ) * (x i - 1 / 4) ≤ u
      linarith
    · refine ⟨w, Finset.mem_singleton_self w, ?_⟩
      change (-1 : ℝ) * (x w - -1) ≤ u
      linarith [h2 w]
    · refine ⟨w, Finset.mem_singleton_self w, ?_⟩
      change (1 : ℝ) * (x w - 2) ≤ u
      linarith [h3 w]
    · refine ⟨v, Finset.mem_univ v, ?_⟩
      change (-1 : ℝ) * (x v - 1 / 2) ≤ u
      linarith

/-! ### Moving a point in the direction field -/

theorem domainH_add_le {x z : V → ℝ} {u s : ℝ}
    (hs : ∀ i, |x i - z i| + (|u| + 2 * |s|) ≤ 1 / 20) (h : L.domainH z ≤ u) :
    L.domainH (z + s • domainDir V x) ≤ u + s :=
  maxMin_add_le (fun j i ↦ L.abs_clauseSign_mul_turn j (x i)) (fun j i ↦ L.clause_near j (hs i)) h

theorem le_domainH_add {x z : V → ℝ} {u s : ℝ}
    (hs : ∀ i, |x i - z i| + (|u| + 2 * |s|) ≤ 1 / 20) (h : u ≤ L.domainH z) :
    u + s ≤ L.domainH (z + s • domainDir V x) :=
  le_maxMin_add (fun j i ↦ L.abs_clauseSign_mul_turn j (x i)) (fun j i ↦ L.clause_near j (hs i)) h

/-! ### The boxes -/

/-- A box: a vertex in every set that is not a face, and one more vertex. -/
abbrev Box : Type := ((T : {T : Finset V // T ∉ L.faces}) → {v : V // v ∈ T.1}) × V

open Classical in
/-- The lower corner of a box. -/
noncomputable def boxLo (a : ℝ) (b : L.Box) (w : V) : ℝ := if w = b.2 then 1 / 2 - a else -1 - a

open Classical in
/-- The upper corner of a box. -/
noncomputable def boxUp (a : ℝ) (b : L.Box) (w : V) : ℝ :=
  if ∃ T, (b.1 T : V) = w then 1 / 4 + a else 2 + a

theorem domainH_le_eq_iUnion (a : ℝ) :
    {x | L.domainH x ≤ a} = ⋃ b : L.Box, Set.Icc (L.boxLo a b) (L.boxUp a b) := by
  ext x
  rw [Set.mem_ofPred_eq, domainH_le, Set.mem_iUnion]
  constructor
  · rintro ⟨h1, h2, h3, v, h4⟩
    choose f hf hf' using fun T : {T : Finset V // T ∉ L.faces} ↦ h1 T.1 T.2
    refine ⟨(fun T ↦ ⟨f T, hf T⟩, v), fun w ↦ ?_, fun w ↦ ?_⟩
    · unfold boxLo
      split_ifs with hw
      · have hw' : w = v := hw
        rw [hw']
        linarith
      · linarith [h2 w]
    · unfold boxUp
      split_ifs with hw
      · obtain ⟨T, hT⟩ := hw
        have hT' : f T = w := hT
        have h5 := hf' T
        rw [hT'] at h5
        linarith
      · linarith [h3 w]
  · rintro ⟨b, hl, hu⟩
    refine ⟨fun T hT ↦ ⟨b.1 ⟨T, hT⟩, (b.1 ⟨T, hT⟩).2, ?_⟩, fun w ↦ ?_, fun w ↦ ?_, b.2, ?_⟩
    · have h := hu (b.1 ⟨T, hT⟩)
      unfold boxUp at h
      have hex : ∃ T' : {T : Finset V // T ∉ L.faces}, (b.1 T' : V) = (b.1 ⟨T, hT⟩ : V) :=
        ⟨⟨T, hT⟩, rfl⟩
      rw [ite_eq_left hex] at h
      linarith
    · have h := hl w
      unfold boxLo at h
      split_ifs at h <;> linarith
    · have h := hu w
      unfold boxUp at h
      split_ifs at h <;> linarith
    · have h := hl b.2
      unfold boxLo at h
      rw [ite_eq_left rfl] at h
      linarith

theorem exists_boxes (a : ℝ) : ∃ l u : Fin (Nat.card L.Box) → V → ℝ,
    {x | L.domainH x ≤ a} = ⋃ j, Set.Icc (l j) (u j) := by
  let e : L.Box ≃ Fin (Nat.card L.Box) := Finite.equivFin L.Box
  refine ⟨fun j ↦ L.boxLo a (e.symm j), fun j ↦ L.boxUp a (e.symm j), ?_⟩
  rw [domainH_le_eq_iUnion]
  exact (e.symm.surjective.iUnion_comp fun b ↦ Set.Icc (L.boxLo a b) (L.boxUp a b)).symm

/-! ### The domain -/

/-- A finite complex as a compact domain. -/
noncomputable def domain : Domain V where
  H := L.domainH
  c := 1 / 100
  c_pos := by norm_num
  c_lt_one := by norm_num
  isCompact_le := by
    obtain ⟨l, u, h⟩ := L.exists_boxes (1 / 100)
    exact isCompact_of_boxes h
  dir := domainDir V
  dir_lipschitz := ⟨60, lipschitzWith_domainDir⟩
  H_add_dir_le := fun x _ _ hu hus h ↦
    L.domainH_add_le (fun i ↦ (budget (x i) hu hus).trans (by norm_num)) h
  H_add_dir := fun x _ hu hus ↦
    le_antisymm (L.domainH_add_le (fun i ↦ (budget (x i) hu hus).trans (by norm_num)) le_rfl)
      (L.le_domainH_add (fun i ↦ (budget (x i) hu hus).trans (by norm_num)) le_rfl)
  shift := by
    intro x₀ h₀
    have e1 : ∀ᶠ q : (V → ℝ) × (V → ℝ) × ℝ in 𝓝 (x₀, x₀, 0),
        ∀ i, |q.1 i - q.2.1 i| < 1 / 100 := by
      rw [Filter.eventually_all]
      intro i
      have hc : Continuous fun q : (V → ℝ) × (V → ℝ) × ℝ ↦ |q.1 i - q.2.1 i| := by fun_prop
      exact (isOpen_lt hc continuous_const).mem_nhds (by simp)
    have e2 : ∀ᶠ q : (V → ℝ) × (V → ℝ) × ℝ in 𝓝 (x₀, x₀, 0), |q.2.2| < 1 / 100 := by
      have hc : Continuous fun q : (V → ℝ) × (V → ℝ) × ℝ ↦ |q.2.2| := by fun_prop
      exact (isOpen_lt hc continuous_const).mem_nhds (by simp)
    have e3 : ∀ᶠ q : (V → ℝ) × (V → ℝ) × ℝ in 𝓝 (x₀, x₀, 0), |L.domainH q.2.1| < 1 / 100 := by
      have hc : Continuous fun q : (V → ℝ) × (V → ℝ) × ℝ ↦ |L.domainH q.2.1| :=
        (L.domainH.continuous.comp (continuous_fst.comp continuous_snd)).abs
      exact (isOpen_lt hc continuous_const).mem_nhds h₀
    filter_upwards [e1, e2, e3] with q h1 h2 h3
    have hs : ∀ i, |q.1 i - q.2.1 i| + (|L.domainH q.2.1| + 2 * |q.2.2|) ≤ 1 / 20 := by
      intro i
      linarith [h1 i]
    exact le_antisymm (L.domainH_add_le hs le_rfl) (L.le_domainH_add hs le_rfl)
  num := Nat.card L.Box
  boxes := fun a _ ↦ L.exists_boxes a

theorem mem_carrier_domain {x : V → ℝ} : x ∈ L.domain.carrier ↔
    (∀ T ∉ L.faces, ∃ i ∈ T, x i ≤ 1 / 4) ∧ (∀ v, -1 ≤ x v) ∧ (∀ v, x v ≤ 2) ∧
      ∃ v, 1 / 2 ≤ x v := by
  change L.domainH x ≤ 0 ↔ _
  rw [domainH_le]
  constructor
  · rintro ⟨h1, h2, h3, v, h4⟩
    refine ⟨fun T hT ↦ ?_, fun w ↦ by linarith [h2 w], fun w ↦ by linarith [h3 w], v,
      by linarith⟩
    obtain ⟨i, hi, h⟩ := h1 T hT
    exact ⟨i, hi, by linarith⟩
  · rintro ⟨h1, h2, h3, v, h4⟩
    refine ⟨fun T hT ↦ ?_, fun w ↦ by linarith [h2 w], fun w ↦ by linarith [h3 w], v,
      by linarith⟩
    obtain ⟨i, hi, h⟩ := h1 T hT
    exact ⟨i, hi, by linarith⟩

theorem mem_carrier_of_mem_space {x : V → ℝ} (hx : x ∈ L.space) : x ∈ L.domain.carrier := by
  obtain ⟨h1, ⟨v, hv⟩, S, hS, h2⟩ := hx
  rw [mem_carrier_domain]
  refine ⟨fun T hT ↦ ?_, fun w ↦ by linarith [(h1 w).1], fun w ↦ by linarith [(h1 w).2], v,
    by linarith⟩
  by_contra! h
  exact hT (L.down_closed hS fun i hi ↦ h2 i (by linarith [h i hi]))

/-- The retraction, before it is restricted: every coordinate up to `7/20` goes to `0`, every
coordinate from `9/20` on goes to `1`. -/
theorem ramp_mem_space {x : V → ℝ} (hx : x ∈ L.domain.carrier) :
    (fun v ↦ ramp (7 / 20) (x v)) ∈ L.space := by
  rw [mem_carrier_domain] at hx
  obtain ⟨h1, -, -, v, h4⟩ := hx
  refine ⟨fun _ ↦ ⟨ramp_nonneg _ _, ramp_le_one _ _⟩, ⟨v, ramp_of_ge (by linarith)⟩,
    Finset.univ.filter fun w ↦ 7 / 20 < x w, ?_, fun w hw ↦ ?_⟩
  · by_contra hT
    obtain ⟨i, hi, h⟩ := h1 _ hT
    linarith [(Finset.mem_filter.1 hi).2]
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ w, ?_⟩
    by_contra h
    have h5 : ramp (7 / 20) (x w) = 0 := ramp_of_le (not_lt.1 h)
    have h6 : 0 < ramp (7 / 20) (x w) := hw
    linarith

/-- The map from the domain to the complex. -/
noncomputable def toSpace : C(L.domain.carrier, L.space) where
  toFun x := ⟨fun v ↦ ramp (7 / 20) (x.1 v), L.ramp_mem_space x.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun v ↦ ?_) _
    exact (continuous_ramp _).comp ((continuous_apply v).comp continuous_subtypeVal)

/-- The inclusion of the complex in the domain. -/
noncomputable def ofSpace : C(L.space, L.domain.carrier) where
  toFun x := ⟨x.1, L.mem_carrier_of_mem_space x.2⟩
  continuous_toFun := Continuous.subtype_mk continuous_subtypeVal _

theorem ofSpace_comp_toSpace : (L.ofSpace.comp L.toSpace).Homotopic (.id L.domain.carrier) := by
  refine homotopic_of_line _ _ fun x t h0 h1 ↦ ?_
  have hx := L.mem_carrier_domain.1 x.2
  obtain ⟨a1, a2, a3, v, a4⟩ := hx
  have e : ∀ w, ((1 - t) • ((L.ofSpace.comp L.toSpace) x : V → ℝ) +
      t • ((ContinuousMap.id L.domain.carrier) x : V → ℝ)) w =
      (1 - t) * ramp (7 / 20) (x.1 w) + t * x.1 w := fun _ ↦ rfl
  rw [mem_carrier_domain]
  refine ⟨fun T hT ↦ ?_, fun w ↦ ?_, fun w ↦ ?_, v, ?_⟩
  · obtain ⟨i, hi, h⟩ := a1 T hT
    have h' : ramp (7 / 20) (x.1 i) = 0 := ramp_of_le (by linarith)
    exact ⟨i, hi, (e i).trans_le (line_le h0 h1 (by linarith) h)⟩
  · exact (le_line h0 h1 (by linarith [ramp_nonneg (7 / 20) (x.1 w)]) (a2 w)).trans_eq (e w).symm
  · exact (e w).trans_le (line_le h0 h1 (by linarith [ramp_le_one (7 / 20) (x.1 w)]) (a3 w))
  · have h' : ramp (7 / 20) (x.1 v) = 1 := ramp_of_ge (by linarith)
    exact (le_line h0 h1 (by linarith) a4).trans_eq (e v).symm

theorem toSpace_comp_ofSpace : (L.toSpace.comp L.ofSpace).Homotopic (.id L.space) := by
  refine homotopic_of_line _ _ fun x t h0 h1 ↦ ?_
  obtain ⟨a1, ⟨v, hv⟩, S, hS, a2⟩ := x.2
  have e : ∀ w, ((1 - t) • ((L.toSpace.comp L.ofSpace) x : V → ℝ) +
      t • ((ContinuousMap.id L.space) x : V → ℝ)) w =
      (1 - t) * ramp (7 / 20) (x.1 w) + t * x.1 w := fun _ ↦ rfl
  refine ⟨fun w ↦ ?_, ⟨v, ?_⟩, S, hS, fun w hw ↦ ?_⟩
  · exact ⟨(le_line h0 h1 (ramp_nonneg _ _) (a1 w).1).trans_eq (e w).symm,
      (e w).trans_le (line_le h0 h1 (ramp_le_one _ _) (a1 w).2)⟩
  · refine (e v).trans ?_
    rw [hv, ramp_of_ge (by norm_num)]
    ring
  · by_contra hS'
    have h3 : x.1 w ≤ 0 := not_lt.1 fun h ↦ hS' (a2 w h)
    have h4 : ramp (7 / 20) (x.1 w) = 0 := ramp_of_le (by linarith)
    have h5 : x.1 w = 0 := le_antisymm h3 (a1 w).1
    have h6 : 0 < (1 - t) * ramp (7 / 20) (x.1 w) + t * x.1 w := lt_of_lt_of_eq hw (e w)
    rw [h4, h5, mul_zero, mul_zero, add_zero] at h6
    exact lt_irrefl _ h6

/-- The domain of a complex is homotopy equivalent to the complex. -/
noncomputable def domainEquiv : L.domain.carrier ≃ₕ L.space where
  toFun := L.toSpace
  invFun := L.ofSpace
  left_inv := L.ofSpace_comp_toSpace
  right_inv := L.toSpace_comp_ofSpace

end FinComplex

/-! ## The product with a cube -/

/-- The direction of a coordinate of the cube: `2 t`, cut off at `-1` and `1`. -/
noncomputable def edge (t : ℝ) : ℝ := max (-1) (min 1 (2 * t))

theorem continuous_edge : Continuous edge := by
  unfold edge
  fun_prop

theorem abs_edge_le (t : ℝ) : |edge t| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem edge_of_ge {t : ℝ} (h : 1 / 2 ≤ t) : edge t = 1 := by
  rw [edge, min_eq_left (by linarith), max_eq_right (by norm_num)]

theorem edge_of_le {t : ℝ} (h : t ≤ -(1 / 2)) : edge t = -1 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem abs_edge_sub_le (a b : ℝ) : |edge a - edge b| ≤ 2 * |a - b| := by
  have h1 : |edge a - edge b| ≤ max |(-1 : ℝ) - -1| |min 1 (2 * a) - min 1 (2 * b)| :=
    abs_max_sub_max_le_max _ _ _ _
  have h2 : |min 1 (2 * a) - min 1 (2 * b)| ≤ max |(1 : ℝ) - 1| |2 * a - 2 * b| :=
    abs_min_sub_min_le_max _ _ _ _
  have h3 : 2 * a - 2 * b = 2 * (a - b) := by ring
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h1 h2
  rw [h3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
  exact h1.trans h2

theorem edge_near_pos {a b u s : ℝ} (h : |a - b| + (|u| + 2 * |s|) ≤ 1 / 2) :
    edge a = 1 ∨ |u| + 2 * |s| ≤ |b - 1| := by
  rcases le_total (1 / 2) a with ha | ha
  · exact .inl (edge_of_ge ha)
  · right
    have h1 := (abs_le.1 (le_refl |a - b|)).1
    have h2 := (abs_le.1 (le_refl |b - 1|)).1
    linarith

theorem edge_near_neg {a b u s : ℝ} (h : |a - b| + (|u| + 2 * |s|) ≤ 1 / 2) :
    -edge a = 1 ∨ |u| + 2 * |s| ≤ |-b - 1| := by
  rcases le_total a (-(1 / 2)) with ha | ha
  · left
    rw [edge_of_le ha]
    norm_num
  · right
    have h1 := (abs_le.1 (le_refl |a - b|)).2
    have h2 := (abs_le.1 (le_refl |-b - 1|)).1
    linarith

theorem abs_add_edge_le {a b u s : ℝ} (h : |a - b| + (|u| + 2 * |s|) ≤ 1 / 2)
    (hb : |b| ≤ 1 + u) : |b + s * edge a| ≤ 1 + u + s := by
  have h1 := step_le (a := b - 1) (abs_edge_le a) (edge_near_pos h) (by linarith [(abs_le.1 hb).2])
  have h2 := step_le (a := -b - 1) (w := -edge a) ((abs_neg _).trans_le (abs_edge_le a))
    (edge_near_neg h) (by linarith [(abs_le.1 hb).1])
  rw [mul_neg] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem le_abs_add_edge {a b u s : ℝ} (h : |a - b| + (|u| + 2 * |s|) ≤ 1 / 2)
    (hb : 1 + u ≤ |b|) : 1 + u + s ≤ |b + s * edge a| := by
  rcases abs_cases b with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e] at hb
    have h1 := le_step (a := b - 1) (u := u) (abs_edge_le a) (edge_near_pos h) (by linarith)
    exact le_trans (by linarith) (le_abs_self _)
  · rw [e] at hb
    have h1 := le_step (a := -b - 1) (u := u) (w := -edge a)
      ((abs_neg _).trans_le (abs_edge_le a)) (edge_near_neg h) (by linarith)
    rw [mul_neg] at h1
    have h2 := (abs_le.1 (le_refl |b + s * edge a|)).1
    linarith

theorem norm_add_edge_le {κ : Type} [Fintype κ] {x z : κ → ℝ} {u s : ℝ}
    (h : ∀ k, |x k - z k| + (|u| + 2 * |s|) ≤ 1 / 2) (hs : 0 ≤ 1 + u + s) (hz : ‖z‖ ≤ 1 + u) :
    ‖fun k ↦ z k + s * edge (x k)‖ ≤ 1 + u + s := by
  refine (pi_norm_le_iff_of_nonneg hs).2 fun k ↦ ?_
  have h1 : |z k| ≤ 1 + u := (norm_le_pi_norm z k).trans hz
  exact abs_add_edge_le (h k) h1

theorem le_norm_add_edge {κ : Type} [Fintype κ] {x z : κ → ℝ} {u s : ℝ}
    (h : ∀ k, |x k - z k| + (|u| + 2 * |s|) ≤ 1 / 2) (hu : 0 < 1 + u) (hz : 1 + u ≤ ‖z‖) :
    1 + u + s ≤ ‖fun k ↦ z k + s * edge (x k)‖ := by
  by_contra! hlt
  refine absurd hz (not_le.2 ((pi_norm_lt_iff hu).2 fun k ↦ ?_))
  by_contra! hk
  have h1 : 1 + u ≤ |z k| := hk
  have h2 : |z k + s * edge (x k)| ≤ ‖fun k ↦ z k + s * edge (x k)‖ :=
    norm_le_pi_norm (fun k ↦ z k + s * edge (x k)) k
  linarith [le_abs_add_edge (h k) h1]

theorem continuous_comp_inl {ι κ : Type} : Continuous fun x : ι ⊕ κ → ℝ ↦ x ∘ Sum.inl :=
  continuous_pi fun i ↦ continuous_apply (Sum.inl i)

theorem continuous_comp_inr {ι κ : Type} : Continuous fun x : ι ⊕ κ → ℝ ↦ x ∘ Sum.inr :=
  continuous_pi fun k ↦ continuous_apply (Sum.inr k)

namespace Domain

variable {ι : Type} [Fintype ι] (D : Domain ι) (κ : Type) [Fintype κ]

/-- The function of the product with a cube. -/
noncomputable def cubeH : C(ι ⊕ κ → ℝ, ℝ) where
  toFun x := max (D.H (x ∘ Sum.inl)) (‖x ∘ Sum.inr‖ - 1)
  continuous_toFun := (D.H.continuous.comp continuous_comp_inl).max
    (continuous_comp_inr.norm.sub continuous_const)

/-- The directions of the product with a cube. -/
noncomputable def cubeDir : C(ι ⊕ κ → ℝ, ι ⊕ κ → ℝ) where
  toFun x := Sum.elim (D.dir (x ∘ Sum.inl)) fun k ↦ edge (x (Sum.inr k))
  continuous_toFun := by
    refine continuous_pi ?_
    rintro (i | k)
    · exact (continuous_apply i).comp (D.dir.continuous.comp continuous_comp_inl)
    · exact continuous_edge.comp (continuous_apply (Sum.inr k))

variable {κ}

theorem cubeH_apply (x : ι ⊕ κ → ℝ) :
    D.cubeH κ x = max (D.H (x ∘ Sum.inl)) (‖x ∘ Sum.inr‖ - 1) := rfl

theorem cubeH_move (x z : ι ⊕ κ → ℝ) (s : ℝ) :
    D.cubeH κ (z + s • D.cubeDir κ x) =
      max (D.H (z ∘ Sum.inl + s • D.dir (x ∘ Sum.inl)))
        (‖fun k ↦ z (Sum.inr k) + s * edge (x (Sum.inr k))‖ - 1) := rfl

theorem cubeH_le {x : ι ⊕ κ → ℝ} {a : ℝ} :
    D.cubeH κ x ≤ a ↔ D.H (x ∘ Sum.inl) ≤ a ∧ ‖x ∘ Sum.inr‖ ≤ 1 + a := by
  rw [cubeH_apply, max_le_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem exists_cube_boxes {a : ℝ} (ha : |a| ≤ min D.c (1 / 10)) :
    ∃ l u : Fin D.num → ι ⊕ κ → ℝ, {x | D.cubeH κ x ≤ a} = ⋃ j, Set.Icc (l j) (u j) := by
  obtain ⟨ha1, ha2⟩ := le_min_iff.1 ha
  obtain ⟨l, u, h⟩ := D.boxes a ha1
  have h1a : 0 ≤ 1 + a := by linarith [(abs_le.1 ha2).1]
  refine ⟨fun j ↦ Sum.elim (l j) fun _ ↦ -(1 + a), fun j ↦ Sum.elim (u j) fun _ ↦ 1 + a, ?_⟩
  ext x
  have h1 := Set.ext_iff.1 h (x ∘ Sum.inl)
  rw [Set.mem_ofPred_eq, Set.mem_iUnion] at h1
  rw [Set.mem_ofPred_eq, Set.mem_iUnion, cubeH_le, h1, pi_norm_le_iff_of_nonneg h1a]
  constructor
  · rintro ⟨⟨j, hl, hu⟩, h2⟩
    refine ⟨j, ?_, ?_⟩
    · rintro (i | k)
      · exact hl i
      · have h3 : |x (Sum.inr k)| ≤ 1 + a := h2 k
        exact (abs_le.1 h3).1
    · rintro (i | k)
      · exact hu i
      · have h3 : |x (Sum.inr k)| ≤ 1 + a := h2 k
        exact (abs_le.1 h3).2
  · rintro ⟨j, hl, hu⟩
    refine ⟨⟨j, fun i ↦ hl (Sum.inl i), fun i ↦ hu (Sum.inl i)⟩, fun k ↦ ?_⟩
    have h3 : |x (Sum.inr k)| ≤ 1 + a := abs_le.2 ⟨hl (Sum.inr k), hu (Sum.inr k)⟩
    exact h3

theorem cube_add_le {x : ι ⊕ κ → ℝ} {u s : ℝ} (hu : |u| ≤ min D.c (1 / 10))
    (hus : |u + s| ≤ min D.c (1 / 10)) (h : D.cubeH κ x ≤ u) :
    D.cubeH κ (x + s • D.cubeDir κ x) ≤ u + s := by
  obtain ⟨hu1, hu2⟩ := le_min_iff.1 hu
  obtain ⟨hus1, hus2⟩ := le_min_iff.1 hus
  obtain ⟨h1, h2⟩ := D.cubeH_le.1 h
  rw [cubeH_move]
  refine max_le (D.H_add_dir_le _ _ _ hu1 hus1 h1) ?_
  have h3 := norm_add_edge_le (x := x ∘ Sum.inr) (z := x ∘ Sum.inr) (u := u) (s := s)
    (fun _ ↦ (budget _ hu2 hus2).trans (by norm_num)) (by linarith [(abs_le.1 hus2).1]) h2
  have h4 : ‖fun k ↦ x (Sum.inr k) + s * edge (x (Sum.inr k))‖ ≤ 1 + u + s := h3
  linarith

theorem le_cube_add {x : ι ⊕ κ → ℝ} {s : ℝ} (hu : |D.cubeH κ x| ≤ min D.c (1 / 10))
    (hus : |D.cubeH κ x + s| ≤ min D.c (1 / 10)) :
    D.cubeH κ x + s ≤ D.cubeH κ (x + s • D.cubeDir κ x) := by
  obtain ⟨hu1, hu2⟩ := le_min_iff.1 hu
  obtain ⟨hus1, hus2⟩ := le_min_iff.1 hus
  rw [cubeH_move]
  rcases le_total (‖x ∘ Sum.inr‖ - 1) (D.H (x ∘ Sum.inl)) with h | h
  · have e : D.cubeH κ x = D.H (x ∘ Sum.inl) := max_eq_left h
    rw [e] at hu1 hus1 ⊢
    exact le_trans (D.H_add_dir _ _ hu1 hus1).ge (le_max_left _ _)
  · have e : D.cubeH κ x = ‖x ∘ Sum.inr‖ - 1 := max_eq_right h
    have h3 := le_norm_add_edge (x := x ∘ Sum.inr) (z := x ∘ Sum.inr) (u := D.cubeH κ x) (s := s)
      (fun _ ↦ (budget _ hu2 hus2).trans (by norm_num)) (by linarith [(abs_le.1 hu2).1])
      (by linarith)
    have h4 : 1 + D.cubeH κ x + s ≤ ‖fun k ↦ x (Sum.inr k) + s * edge (x (Sum.inr k))‖ := h3
    exact le_trans (by linarith) (le_max_right _ _)

theorem lipschitzWith_cubeDir {K : NNReal} (hK : LipschitzWith K D.dir) :
    LipschitzWith (K + 2) (D.cubeDir κ) := by
  rw [lipschitzWith_iff_dist_le_mul] at hK ⊢
  intro x y
  have hd : 0 ≤ dist x y := dist_nonneg
  have hK0 : (0 : ℝ) ≤ K := K.2
  have e : ((K + 2 : NNReal) : ℝ) * dist x y = K * dist x y + 2 * dist x y := by
    push_cast
    ring
  rw [e]
  have hKd : 0 ≤ (K : ℝ) * dist x y := mul_nonneg hK0 hd
  refine (dist_pi_le_iff (by linarith)).2 ?_
  rintro (i | k)
  · have h1 : dist (D.dir (x ∘ Sum.inl) i) (D.dir (y ∘ Sum.inl) i) ≤
        dist (D.dir (x ∘ Sum.inl)) (D.dir (y ∘ Sum.inl)) := dist_le_pi_dist _ _ i
    have h2 : dist (x ∘ Sum.inl) (y ∘ Sum.inl) ≤ dist x y :=
      (dist_pi_le_iff hd).2 fun i ↦ dist_le_pi_dist x y (Sum.inl i)
    have h3 := hK (x ∘ Sum.inl) (y ∘ Sum.inl)
    have h4 := mul_le_mul_of_nonneg_left h2 hK0
    change dist (D.dir (x ∘ Sum.inl) i) (D.dir (y ∘ Sum.inl) i) ≤ _
    linarith
  · have h1 : |edge (x (Sum.inr k)) - edge (y (Sum.inr k))| ≤
        2 * |x (Sum.inr k) - y (Sum.inr k)| := abs_edge_sub_le _ _
    have h2 : |x (Sum.inr k) - y (Sum.inr k)| ≤ dist x y := dist_le_pi_dist x y (Sum.inr k)
    change |edge (x (Sum.inr k)) - edge (y (Sum.inr k))| ≤ _
    linarith

theorem cube_shift {x₀ : ι ⊕ κ → ℝ} (h₀ : |D.cubeH κ x₀| < min D.c (1 / 10)) :
    ∀ᶠ q : (ι ⊕ κ → ℝ) × (ι ⊕ κ → ℝ) × ℝ in 𝓝 (x₀, x₀, 0),
      D.cubeH κ (q.2.1 + q.2.2 • D.cubeDir κ q.1) = D.cubeH κ q.2.1 + q.2.2 := by
  obtain ⟨h₁, h₂⟩ := lt_min_iff.1 h₀
  have hz : Continuous fun q : (ι ⊕ κ → ℝ) × (ι ⊕ κ → ℝ) × ℝ ↦ q.2.1 :=
    continuous_fst.comp continuous_snd
  have ht : Continuous fun q : (ι ⊕ κ → ℝ) × (ι ⊕ κ → ℝ) × ℝ ↦ q.2.2 :=
    continuous_snd.comp continuous_snd
  have hv : Continuous fun q : (ι ⊕ κ → ℝ) × (ι ⊕ κ → ℝ) × ℝ ↦ D.cubeH κ q.2.1 :=
    (D.cubeH κ).continuous.comp hz
  have e1 : ∀ᶠ q : (ι ⊕ κ → ℝ) × (ι ⊕ κ → ℝ) × ℝ in 𝓝 (x₀, x₀, 0),
      ∀ k : κ, |q.1 (Sum.inr k) - q.2.1 (Sum.inr k)| < 1 / 10 := by
    rw [Filter.eventually_all]
    intro k
    have hc : Continuous fun q : (ι ⊕ κ → ℝ) × (ι ⊕ κ → ℝ) × ℝ ↦
        |q.1 (Sum.inr k) - q.2.1 (Sum.inr k)| := by fun_prop
    exact (isOpen_lt hc continuous_const).mem_nhds (by simp)
  have e2 : ∀ᶠ q : (ι ⊕ κ → ℝ) × (ι ⊕ κ → ℝ) × ℝ in 𝓝 (x₀, x₀, 0), |q.2.2| < 1 / 10 :=
    (isOpen_lt ht.abs continuous_const).mem_nhds (by simp)
  have e3 : ∀ᶠ q : (ι ⊕ κ → ℝ) × (ι ⊕ κ → ℝ) × ℝ in 𝓝 (x₀, x₀, 0),
      |D.cubeH κ q.2.1| < 1 / 10 :=
    (isOpen_lt hv.abs continuous_const).mem_nhds h₂
  -- the function `D.H` takes part in the maximum with speed one, or it stays below
  have e4 : ∀ᶠ q : (ι ⊕ κ → ℝ) × (ι ⊕ κ → ℝ) × ℝ in 𝓝 (x₀, x₀, 0),
      D.H (q.2.1 ∘ Sum.inl + q.2.2 • D.dir (q.1 ∘ Sum.inl)) = D.H (q.2.1 ∘ Sum.inl) + q.2.2 ∨
        (D.H (q.2.1 ∘ Sum.inl) < D.cubeH κ q.2.1 ∧
          D.H (q.2.1 ∘ Sum.inl + q.2.2 • D.dir (q.1 ∘ Sum.inl)) < D.cubeH κ q.2.1 + q.2.2) := by
    have hzl : Continuous fun q : (ι ⊕ κ → ℝ) × (ι ⊕ κ → ℝ) × ℝ ↦ q.2.1 ∘ Sum.inl :=
      continuous_comp_inl.comp hz
    have hxl : Continuous fun q : (ι ⊕ κ → ℝ) × (ι ⊕ κ → ℝ) × ℝ ↦ q.1 ∘ Sum.inl :=
      continuous_comp_inl.comp continuous_fst
    by_cases h : |D.H (x₀ ∘ Sum.inl)| < D.c
    · have hq : Filter.Tendsto
          (fun q : (ι ⊕ κ → ℝ) × (ι ⊕ κ → ℝ) × ℝ ↦ (q.1 ∘ Sum.inl, q.2.1 ∘ Sum.inl, q.2.2))
          (𝓝 (x₀, x₀, 0)) (𝓝 (x₀ ∘ Sum.inl, x₀ ∘ Sum.inl, 0)) :=
        (hxl.prodMk (hzl.prodMk ht)).tendsto' _ _ rfl
      exact (hq.eventually (D.shift _ h)).mono fun _ hq ↦ .inl hq
    · have h3 : D.H (x₀ ∘ Sum.inl) ≤ D.cubeH κ x₀ := le_max_left _ _
      have h4 : D.H (x₀ ∘ Sum.inl) < D.cubeH κ x₀ := by
        refine lt_of_le_of_ne h3 fun h5 ↦ h ?_
        rw [h5]
        exact h₁
      have hm : Continuous fun q : (ι ⊕ κ → ℝ) × (ι ⊕ κ → ℝ) × ℝ ↦
          D.H (q.2.1 ∘ Sum.inl + q.2.2 • D.dir (q.1 ∘ Sum.inl)) :=
        D.H.continuous.comp (hzl.add (ht.smul (D.dir.continuous.comp hxl)))
      have h5 : ∀ᶠ q : (ι ⊕ κ → ℝ) × (ι ⊕ κ → ℝ) × ℝ in 𝓝 (x₀, x₀, 0),
          D.H (q.2.1 ∘ Sum.inl) < D.cubeH κ q.2.1 :=
        (isOpen_lt (D.H.continuous.comp hzl) hv).mem_nhds h4
      have h6 : ∀ᶠ q : (ι ⊕ κ → ℝ) × (ι ⊕ κ → ℝ) × ℝ in 𝓝 (x₀, x₀, 0),
          D.H (q.2.1 ∘ Sum.inl + q.2.2 • D.dir (q.1 ∘ Sum.inl)) < D.cubeH κ q.2.1 + q.2.2 := by
        refine (isOpen_lt hm (hv.add ht)).mem_nhds ?_
        change D.H (x₀ ∘ Sum.inl + (0 : ℝ) • D.dir (x₀ ∘ Sum.inl)) < D.cubeH κ x₀ + 0
        rw [zero_smul, add_zero, add_zero]
        exact h4
      exact (h5.and h6).mono fun _ hq ↦ .inr hq
  filter_upwards [e1, e2, e3, e4] with q h1 h2 h3 h4
  have hs : ∀ k, |(q.1 ∘ Sum.inr) k - (q.2.1 ∘ Sum.inr) k| +
      (|D.cubeH κ q.2.1| + 2 * |q.2.2|) ≤ 1 / 2 := by
    intro k
    have h5 : |(q.1 ∘ Sum.inr) k - (q.2.1 ∘ Sum.inr) k| < 1 / 10 := h1 k
    linarith
  have hu := (abs_lt.1 h3).1
  have ht' := (abs_lt.1 h2).1
  obtain ⟨g1, g2⟩ := D.cubeH_le.1 (le_refl (D.cubeH κ q.2.1))
  rw [cubeH_move]
  apply le_antisymm
  · refine max_le ?_ ?_
    · rcases h4 with h4 | ⟨-, h4⟩
      · rw [h4]
        linarith
      · exact h4.le
    · have h6 : ‖fun k ↦ q.2.1 (Sum.inr k) + q.2.2 * edge (q.1 (Sum.inr k))‖ ≤
          1 + D.cubeH κ q.2.1 + q.2.2 := norm_add_edge_le hs (by linarith) g2
      linarith
  · rcases le_total (‖q.2.1 ∘ Sum.inr‖ - 1) (D.H (q.2.1 ∘ Sum.inl)) with h | h
    · have e : D.cubeH κ q.2.1 = D.H (q.2.1 ∘ Sum.inl) := max_eq_left h
      rcases h4 with h4 | ⟨h4, -⟩
      · rw [h4, e]
        exact le_max_left _ _
      · exact absurd h4 (by rw [e]; exact lt_irrefl _)
    · have e : D.cubeH κ q.2.1 = ‖q.2.1 ∘ Sum.inr‖ - 1 := max_eq_right h
      have h5 : 1 + D.cubeH κ q.2.1 ≤ ‖q.2.1 ∘ Sum.inr‖ := by linarith
      have h6 : 1 + D.cubeH κ q.2.1 + q.2.2 ≤
          ‖fun k ↦ q.2.1 (Sum.inr k) + q.2.2 * edge (q.1 (Sum.inr k))‖ :=
        le_norm_add_edge hs (by linarith) h5
      exact le_trans (by linarith) (le_max_right _ _)

variable (κ)

/-- The product of a domain with the cube `[-1, 1]^κ`.  Its constant is `min c (1/10)`: for `c` near
`1` no direction field on the cube would have the required properties. -/
noncomputable def cube : Domain (ι ⊕ κ) where
  H := D.cubeH κ
  c := min D.c (1 / 10)
  c_pos := lt_min D.c_pos (by norm_num)
  c_lt_one := (min_le_right _ _).trans_lt (by norm_num)
  isCompact_le := by
    have h : 0 < min D.c (1 / 10) := lt_min D.c_pos (by norm_num)
    obtain ⟨l, u, h⟩ := D.exists_cube_boxes (κ := κ) (abs_of_pos h).le
    exact isCompact_of_boxes h
  dir := D.cubeDir κ
  dir_lipschitz := by
    obtain ⟨K, hK⟩ := D.dir_lipschitz
    exact ⟨K + 2, D.lipschitzWith_cubeDir hK⟩
  H_add_dir_le := fun _ _ _ hu hus h ↦ D.cube_add_le hu hus h
  H_add_dir := fun _ _ hu hus ↦
    le_antisymm (D.cube_add_le hu hus le_rfl) (D.le_cube_add hu hus)
  shift := fun _ h₀ ↦ D.cube_shift h₀
  num := D.num
  boxes := fun _ ha ↦ D.exists_cube_boxes ha

variable {κ}

theorem isCube_cube : D.IsCube (D.cube κ) where
  c_le := min_le_left _ _
  le_iff := by
    intro z a ha
    change D.cubeH κ z ≤ a ↔ _
    rw [cubeH_le, pi_norm_le_iff_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + a)]
    refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
    change |z (Sum.inr j)| ≤ 1 + a ↔ |z (Sum.inr j)| - 1 ≤ a
    constructor <;> intro h <;> linarith
  lt_iff := by
    intro z
    change max (D.H (z ∘ Sum.inl)) (‖z ∘ Sum.inr‖ - 1) < 0 ↔ _
    rw [max_lt_iff, sub_neg, pi_norm_lt_iff one_pos]
    refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
    change |z (Sum.inr j)| < 1 ↔ |z (Sum.inr j)| - 1 < 0
    exact sub_neg.symm

end Domain

/-! ## The two statements -/

/-- Every finite simplicial complex with a vertex is, up to homotopy, a compact domain. -/
theorem exists_domain (V : Type) [Fintype V] [Nonempty V] (L : FinComplex V) :
    ∃ D : Domain V, Nonempty (D.carrier ≃ₕ L.space) :=
  ⟨L.domain, ⟨L.domainEquiv⟩⟩

/-- The product of a compact domain with a cube is a compact domain with the same number of
boxes. -/
theorem exists_cube (ι κ : Type) [Fintype ι] [Fintype κ] (D : Domain ι) :
    ∃ Q : Domain (ι ⊕ κ), D.IsCube Q ∧ Q.num = D.num :=
  ⟨D.cube κ, D.isCube_cube, rfl⟩

end DegreeOneSelfMap.Construction
