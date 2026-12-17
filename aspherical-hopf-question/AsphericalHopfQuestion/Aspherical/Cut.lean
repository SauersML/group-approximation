/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Transfer

/-!
# Cutting a complex of cliques along a wall

Let `H` be a finite graph, and `R`, `R'` disjoint sets of vertices.  Let `K` be `H` without the
edges between `R` and `R'`.  Assume that every vertex joined to both ends of such an edge lies in
`R` or in `R'` (`IsCut`).  Then the points with half of their weight on `R` and half on `R'` form
a wall in the complex of cliques of `H` (`IsCut.wall`), and the complement of the wall deforms to
the complex of cliques of `K` (`IsCut.retract`, `IsCut.homotopy`).

*Why.*  If a point has positive weight on both sides, then its support lies in `R ∪ R'`, so the two
weights have the sum one.  Scale the two parts: this is the strip.  Off the wall one of the weights
is larger than one half; drop the other part.  Everything is a formula, and no triangulation of the
wall is needed.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology Set
open scoped unitInterval

noncomputable section

/-! ## The weight on a set of vertices -/

section Mass

variable {U : Type} [Fintype U]

/-- The weight of a point on a set of vertices. -/
def mass (A : Set U) (x : U → ℝ) : ℝ := ∑ u, A.indicator x u

theorem mass_nonneg (A : Set U) {x : U → ℝ} (h : ∀ u, 0 ≤ x u) : 0 ≤ mass A x :=
  Finset.sum_nonneg fun u _ ↦ Set.indicator_nonneg (fun v _ ↦ h v) u

theorem le_mass {A : Set U} {x : U → ℝ} (h : ∀ u, 0 ≤ x u) {u : U} (hu : u ∈ A) :
    x u ≤ mass A x :=
  (Set.indicator_of_mem hu x).symm.le.trans (Finset.single_le_sum
    (fun v _ ↦ Set.indicator_nonneg (fun w _ ↦ h w) v) (Finset.mem_univ u))

theorem eq_zero_of_mass {A : Set U} {x : U → ℝ} (h : ∀ u, 0 ≤ x u) (h0 : mass A x = 0) {u : U}
    (hu : u ∈ A) : x u = 0 :=
  le_antisymm ((le_mass h hu).trans_eq h0) (h u)

theorem mass_eq_zero {A : Set U} {x : U → ℝ} (h : ∀ u ∈ A, x u = 0) : mass A x = 0 :=
  Finset.sum_eq_zero fun u _ ↦ Set.indicator_apply_eq_zero.2 (h u)

theorem exists_of_mass {A : Set U} {x : U → ℝ} (h : mass A x ≠ 0) : ∃ u ∈ A, x u ≠ 0 := by
  by_contra k
  exact h (mass_eq_zero fun u hu ↦ not_not.1 fun e ↦ k ⟨u, hu, e⟩)

theorem mass_of_mul {A : Set U} {x y : U → ℝ} {c : ℝ} (h : ∀ u ∈ A, y u = c * x u) :
    mass A y = c * mass A x := by
  unfold mass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ A
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, h u hu]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, mul_zero]

theorem mass_mix (A : Set U) (x y : U → ℝ) (s : ℝ) :
    mass A (fun v ↦ (1 - s) * x v + s * y v) = (1 - s) * mass A x + s * mass A y := by
  unfold mass
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ A
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, Set.indicator_of_mem hu]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, Set.indicator_of_notMem hu,
      mul_zero, mul_zero, add_zero]

omit [Fintype U] in
theorem continuous_part (A : Set U) (u : U) : Continuous fun x : U → ℝ ↦ A.indicator x u := by
  by_cases hu : u ∈ A
  · exact (continuous_apply u).congr fun x ↦ (Set.indicator_of_mem hu x).symm
  · exact continuous_const.congr fun x ↦ (Set.indicator_of_notMem hu x).symm

theorem continuous_mass (A : Set U) : Continuous (mass A) :=
  continuous_finsetSum _ fun u _ ↦ continuous_part A u

/-- Drop the part on `A`, and scale the rest. -/
def drop (A : Set U) (x : U → ℝ) (u : U) : ℝ := (x u - A.indicator x u) / (1 - mass A x)

theorem drop_of_mem {A : Set U} {x : U → ℝ} {u : U} (hu : u ∈ A) : drop A x u = 0 := by
  unfold drop
  rw [Set.indicator_of_mem hu, sub_self, zero_div]

theorem drop_of_notMem {A : Set U} {x : U → ℝ} {u : U} (hu : u ∉ A) :
    drop A x u = x u / (1 - mass A x) := by
  unfold drop
  rw [Set.indicator_of_notMem hu, sub_zero]

theorem drop_zero {A : Set U} {x : U → ℝ} {u : U} (h : x u = 0) : drop A x u = 0 := by
  by_cases hu : u ∈ A
  · exact drop_of_mem hu
  · rw [drop_of_notMem hu, h, zero_div]

theorem drop_self {A : Set U} {x : U → ℝ} (h : ∀ u, 0 ≤ x u) (h0 : mass A x = 0) :
    drop A x = x := by
  funext u
  by_cases hu : u ∈ A
  · rw [drop_of_mem hu, eq_zero_of_mass h h0 hu]
  · rw [drop_of_notMem hu, h0, sub_zero, div_one]

theorem mass_drop (A : Set U) (x : U → ℝ) : mass A (drop A x) = 0 :=
  mass_eq_zero fun _ hu ↦ drop_of_mem hu

theorem continuousAt_drop {Y : Type*} [TopologicalSpace Y] (A : Set U) {c : Y → U → ℝ}
    (hc : Continuous c) {y : Y} (h : mass A (c y) < 1) :
    ContinuousAt (fun z ↦ drop A (c z)) y := by
  refine continuousAt_pi.2 fun u ↦ ContinuousAt.div ?_ ?_ (sub_pos.2 h).ne'
  · exact (((continuous_apply u).comp hc).sub ((continuous_part A u).comp hc)).continuousAt
  · exact (continuous_const.sub ((continuous_mass A).comp hc)).continuousAt

/-- Scale the part on `A` by `c` and the rest by `c'`. -/
def scale (A : Set U) (c c' : ℝ) (x : U → ℝ) (u : U) : ℝ :=
  c * A.indicator x u + c' * (x u - A.indicator x u)

omit [Fintype U] in
theorem scale_of_mem {A : Set U} {c c' : ℝ} {x : U → ℝ} {u : U} (hu : u ∈ A) :
    scale A c c' x u = c * x u := by
  unfold scale
  rw [Set.indicator_of_mem hu, sub_self, mul_zero, add_zero]

omit [Fintype U] in
theorem scale_of_notMem {A : Set U} {c c' : ℝ} {x : U → ℝ} {u : U} (hu : u ∉ A) :
    scale A c c' x u = c' * x u := by
  unfold scale
  rw [Set.indicator_of_notMem hu, mul_zero, sub_zero, zero_add]

omit [Fintype U] in
theorem scale_zero {A : Set U} {c c' : ℝ} {x : U → ℝ} {u : U} (h : x u = 0) :
    scale A c c' x u = 0 := by
  by_cases hu : u ∈ A
  · rw [scale_of_mem hu, h, mul_zero]
  · rw [scale_of_notMem hu, h, mul_zero]

omit [Fintype U] in
theorem scale_scale (A : Set U) (c c' d d' : ℝ) (x : U → ℝ) :
    scale A c c' (scale A d d' x) = scale A (c * d) (c' * d') x := by
  funext u
  by_cases hu : u ∈ A
  · rw [scale_of_mem hu, scale_of_mem hu, scale_of_mem hu, mul_assoc]
  · rw [scale_of_notMem hu, scale_of_notMem hu, scale_of_notMem hu, mul_assoc]

omit [Fintype U] in
theorem scale_one (A : Set U) (x : U → ℝ) : scale A 1 1 x = x := by
  funext u
  unfold scale
  rw [one_mul, one_mul, add_sub_cancel]

omit [Fintype U] in
theorem continuous_scale {Y : Type*} [TopologicalSpace Y] (A : Set U) {c c' : Y → ℝ}
    {x : Y → U → ℝ} (hc : Continuous c) (hc' : Continuous c') (hx : Continuous x) :
    Continuous fun y ↦ scale A (c y) (c' y) (x y) :=
  continuous_pi fun u ↦ (hc.mul ((continuous_part A u).comp hx)).add
    (hc'.mul (((continuous_apply u).comp hx).sub ((continuous_part A u).comp hx)))

variable {H : SimpleGraph U}

theorem sum_eq_one {x : U → ℝ} (hx : x ∈ Realization H) : ∑ u, x u = 1 :=
  (finsum_eq_sum_of_fintype _).symm.trans hx.2.2

/-- A point with a smaller support. -/
theorem mem_of_support {x y : U → ℝ} (hx : x ∈ Realization H) (h0 : ∀ u, 0 ≤ y u)
    (hs : ∀ u, x u = 0 → y u = 0) (h1 : ∑ u, y u = 1) : y ∈ Realization H := by
  refine ⟨⟨h0, fun v w hne hadj ↦ ?_⟩, Set.toFinite _, (finsum_eq_sum_of_fintype _).trans h1⟩
  by_contra h
  rw [not_or] at h
  exact (close_of_ne_zero hx.1 (fun e ↦ h.1 (hs v e)) fun e ↦ h.2 (hs w e)).elim hne hadj

theorem drop_mem {A : Set U} {x : U → ℝ} (hx : x ∈ Realization H) (h : mass A x < 1) :
    drop A x ∈ Realization H := by
  refine mem_of_support hx (fun u ↦ ?_) (fun _ ↦ drop_zero) ?_
  · by_cases hu : u ∈ A
    · exact (drop_of_mem hu).ge
    · rw [drop_of_notMem hu]
      exact div_nonneg (hx.1.1 u) (sub_pos.2 h).le
  · unfold drop
    rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_eq_one hx]
    exact div_self (sub_pos.2 h).ne'

end Mass

/-! ## The cut -/

/-- `K` is `H` without the edges between the disjoint sets `R` and `R'`, and a vertex joined to both
ends of such an edge lies in one of the two sets. -/
structure IsCut {U : Type} (H K : SimpleGraph U) (R R' : Set U) : Prop where
  disjoint : ∀ u ∈ R, u ∉ R'
  le : ∀ u v, K.Adj u v → H.Adj u v
  same : ∀ u v, H.Adj u v → K.Adj u v ∨ (u ∈ R ∧ v ∈ R') ∨ (v ∈ R ∧ u ∈ R')
  apart : ∀ u ∈ R, ∀ v ∈ R', ¬ K.Adj u v
  common : ∀ u ∈ R, ∀ u' ∈ R', H.Adj u u' → ∀ v, H.Adj u v → H.Adj v u' → v ∈ R ∨ v ∈ R'

namespace IsCut

variable {U : Type} {H K : SimpleGraph U} {R R' : Set U}

theorem symm (h : IsCut H K R R') : IsCut H K R' R where
  disjoint u hu hu' := h.disjoint u hu' hu
  le := h.le
  same u v k := by
    rcases h.same u v k with k | k | k
    · exact Or.inl k
    · exact Or.inr (Or.inr k.symm)
    · exact Or.inr (Or.inl k.symm)
  apart u hu v hv k := h.apart v hv u hu k.symm
  common u hu u' hu' k v k₁ k₂ := (h.common u' hu' u hu k.symm v k₂.symm k₁.symm).symm

theorem close_le (h : IsCut H K R R') {u v : U} (k : Close K u v) : Close H u v :=
  k.imp id (h.le u v)

/-- An old point is a point of the larger complex. -/
theorem mem_new (h : IsCut H K R R') {x : U → ℝ} (hx : x ∈ Realization K) : x ∈ Realization H :=
  ⟨⟨hx.1.1, fun v w hne hadj ↦ hx.1.2 v w hne fun k ↦ hadj (h.le v w k)⟩, hx.2⟩

variable [Fintype U]

/-- With weight on both sides the support lies in the two sides. -/
theorem covered (h : IsCut H K R R') {x : U → ℝ} (hx : x ∈ Realization H) (ha : mass R x ≠ 0)
    (hb : mass R' x ≠ 0) {v : U} (hv : x v ≠ 0) : v ∈ R ∨ v ∈ R' := by
  obtain ⟨u, hu, hu0⟩ := exists_of_mass ha
  obtain ⟨u', hu', hu0'⟩ := exists_of_mass hb
  rcases close_of_ne_zero hx.1 hu0 hv with e | k₁
  · exact Or.inl (e ▸ hu)
  rcases close_of_ne_zero hx.1 hv hu0' with e | k₂
  · exact Or.inr (e ▸ hu')
  rcases close_of_ne_zero hx.1 hu0 hu0' with e | k
  · exact absurd hu' (e ▸ h.disjoint u hu)
  · exact h.common u hu u' hu' k v k₁ k₂

theorem mass_add (h : IsCut H K R R') {x : U → ℝ} (hx : x ∈ Realization H) (ha : mass R x ≠ 0)
    (hb : mass R' x ≠ 0) : mass R x + mass R' x = 1 := by
  rw [← sum_eq_one hx]
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ R
  · rw [Set.indicator_of_mem hu, Set.indicator_of_notMem (h.disjoint u hu), add_zero]
  · rw [Set.indicator_of_notMem hu, zero_add]
    by_cases hu' : u ∈ R'
    · exact Set.indicator_of_mem hu' x
    · rw [Set.indicator_of_notMem hu']
      by_contra k
      exact (h.covered hx ha hb (Ne.symm k)).elim hu hu'

/-- A point with weight on one side only is a point of the smaller complex. -/
theorem mem_old (h : IsCut H K R R') {x : U → ℝ} (hx : x ∈ Realization H)
    (h0 : mass R x = 0 ∨ mass R' x = 0) : x ∈ Realization K := by
  have no : ∀ u ∈ R, ∀ v ∈ R', x u ≠ 0 → x v ≠ 0 → False := fun u hu v hv ku kv ↦
    h0.elim (fun e ↦ ku (eq_zero_of_mass hx.1.1 e hu)) fun e ↦ kv (eq_zero_of_mass hx.1.1 e hv)
  refine ⟨⟨hx.1.1, fun v w hne hadj ↦ ?_⟩, hx.2⟩
  by_contra k
  rw [not_or] at k
  rcases h.same v w ((close_of_ne_zero hx.1 k.1 k.2).resolve_left hne) with e | e | e
  · exact hadj e
  · exact no v e.1 w e.2 k.1 k.2
  · exact no w e.1 v e.2 k.2 k.1

theorem old_zero (h : IsCut H K R R') {x : U → ℝ} (hx : x ∈ Realization K) :
    mass R x = 0 ∨ mass R' x = 0 := by
  by_contra k
  rw [not_or] at k
  obtain ⟨u, hu, hu0⟩ := exists_of_mass k.1
  obtain ⟨u', hu', hu0'⟩ := exists_of_mass k.2
  rcases close_of_ne_zero hx.1 hu0 hu0' with e | e
  · exact h.disjoint u hu (e ▸ hu')
  · exact h.apart u hu u' hu' e

/-! ### The strip -/

variable (H R R') in
/-- The wall: half of the weight on each side. -/
def seamSet : Set (Realization H) := {x | mass R x.1 = 1 / 2 ∧ mass R' x.1 = 1 / 2}

variable (H R R') in
/-- The strip around the wall: some weight on each side. -/
def seamOpen : Set (Realization H) := {x | 0 < mass R x.1 ∧ 0 < mass R' x.1}

theorem isClosed_seamSet : IsClosed (seamSet H R R') :=
  (isClosed_eq ((continuous_mass R).comp continuous_subtypeVal) continuous_const).inter
    (isClosed_eq ((continuous_mass R').comp continuous_subtypeVal) continuous_const)

theorem isOpen_seamOpen : IsOpen (seamOpen H R R') :=
  (isOpen_lt continuous_const ((continuous_mass R).comp continuous_subtypeVal)).inter
    (isOpen_lt continuous_const ((continuous_mass R').comp continuous_subtypeVal))

theorem half_ne {a : ℝ} (h : a = 1 / 2) : a ≠ 0 := by
  rw [h]
  norm_num

theorem mass_scale_left (c c' : ℝ) (x : U → ℝ) : mass R (scale R c c' x) = c * mass R x :=
  mass_of_mul fun _ hu ↦ scale_of_mem hu

theorem mass_scale_right (h : IsCut H K R R') (c c' : ℝ) (x : U → ℝ) :
    mass R' (scale R c c' x) = c' * mass R' x :=
  mass_of_mul fun u hu ↦ scale_of_notMem fun k ↦ h.disjoint u k hu

theorem scale_mem (h : IsCut H K R R') {x : U → ℝ} (hx : x ∈ Realization H) (ha : mass R x ≠ 0)
    (hb : mass R' x ≠ 0) {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (h1 : c * mass R x + c' * mass R' x = 1) : scale R c c' x ∈ Realization H := by
  refine mem_of_support hx (fun u ↦ ?_) (fun _ ↦ scale_zero) ?_
  · by_cases hu : u ∈ R
    · rw [scale_of_mem hu]
      exact mul_nonneg hc (hx.1.1 u)
    · rw [scale_of_notMem hu]
      exact mul_nonneg hc' (hx.1.1 u)
  · have e : 1 - mass R x = mass R' x := by linarith [h.mass_add hx ha hb]
    unfold scale
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      sum_eq_one hx]
    change c * mass R x + c' * (1 - mass R x) = 1
    rw [e, h1]

theorem exp_pos' (s : ℝ) : 0 < 1 + Real.exp s := add_pos one_pos (Real.exp_pos s)

/-- The point of the strip over `v` at height `s`: the weights are as `1` to `exp s`. -/
def stripPt (h : IsCut H K R R') (q : seamSet H R R' × ℝ) : Realization H :=
  ⟨scale R (2 / (1 + Real.exp q.2)) (2 * Real.exp q.2 / (1 + Real.exp q.2)) q.1.1.1,
    h.scale_mem q.1.1.2 (half_ne q.1.2.1) (half_ne q.1.2.2)
      (div_nonneg zero_le_two (exp_pos' _).le)
      (div_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) (exp_pos' _).le) (by
        have k := mul_inv_cancel₀ (exp_pos' q.2).ne'
        rw [q.1.2.1, q.1.2.2]
        linear_combination k)⟩

theorem mass_strip_left (h : IsCut H K R R') (q : seamSet H R R' × ℝ) :
    mass R (h.stripPt q).1 = 1 / (1 + Real.exp q.2) := by
  refine (mass_scale_left _ _ _).trans ?_
  rw [q.1.2.1]
  ring

theorem mass_strip_right (h : IsCut H K R R') (q : seamSet H R R' × ℝ) :
    mass R' (h.stripPt q).1 = Real.exp q.2 / (1 + Real.exp q.2) := by
  refine (h.mass_scale_right _ _ _).trans ?_
  rw [q.1.2.2]
  ring

theorem strip_zero (h : IsCut H K R R') (v : seamSet H R R') : h.stripPt (v, 0) = v.1 := by
  refine Subtype.ext ?_
  change scale R (2 / (1 + Real.exp 0)) (2 * Real.exp 0 / (1 + Real.exp 0)) v.1.1 = v.1.1
  rw [Real.exp_zero, mul_one, show (2 : ℝ) / (1 + 1) = 1 by norm_num, scale_one]

theorem strip_middle (h : IsCut H K R R') : h.stripPt '' {q | q.2 = 0} = seamSet H R R' := by
  ext x
  constructor
  · rintro ⟨⟨v, s⟩, hs, rfl⟩
    obtain rfl : s = 0 := hs
    rw [h.strip_zero]
    exact v.2
  · exact fun hx ↦ ⟨(⟨x, hx⟩, 0), rfl, h.strip_zero ⟨x, hx⟩⟩

theorem back_mem (h : IsCut H K R R') (x : seamOpen H R R') :
    scale R (1 / (2 * mass R x.1.1)) (1 / (2 * mass R' x.1.1)) x.1.1 ∈ Realization H := by
  have ha := x.2.1
  have hb := x.2.2
  refine h.scale_mem x.1.2 ha.ne' hb.ne' (div_pos one_pos (mul_pos two_pos ha)).le
    (div_pos one_pos (mul_pos two_pos hb)).le ?_
  linear_combination (1 / 2) * mul_inv_cancel₀ ha.ne' + (1 / 2) * mul_inv_cancel₀ hb.ne'

/-- **The strip is an open set of the complex.** -/
def stripHomeo (h : IsCut H K R R') : seamSet H R R' × ℝ ≃ₜ seamOpen H R R' where
  toFun q := ⟨h.stripPt q, by
    refine ⟨?_, ?_⟩
    · rw [h.mass_strip_left]
      exact div_pos one_pos (exp_pos' _)
    · rw [h.mass_strip_right]
      exact div_pos (Real.exp_pos _) (exp_pos' _)⟩
  invFun x := (⟨⟨_, h.back_mem x⟩, by
    have ha := x.2.1
    have hb := x.2.2
    refine ⟨(mass_scale_left _ _ _).trans ?_, (h.mass_scale_right _ _ _).trans ?_⟩
    · linear_combination (1 / 2) * mul_inv_cancel₀ ha.ne'
    · linear_combination (1 / 2) * mul_inv_cancel₀ hb.ne'⟩, Real.log (mass R' x.1.1 / mass R x.1.1))
  left_inv q := by
    have k := (exp_pos' q.2).ne'
    have k' := (Real.exp_pos q.2).ne'
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) ?_
    · change scale R (1 / (2 * mass R (h.stripPt q).1)) (1 / (2 * mass R' (h.stripPt q).1))
        (scale R (2 / (1 + Real.exp q.2)) (2 * Real.exp q.2 / (1 + Real.exp q.2)) q.1.1.1) =
          q.1.1.1
      have e₁ : 1 / (2 * (1 / (1 + Real.exp q.2))) * (2 / (1 + Real.exp q.2)) = 1 := by
        rw [mul_one_div, one_div_mul_cancel (div_ne_zero two_ne_zero k)]
      have e₂ : 1 / (2 * (Real.exp q.2 / (1 + Real.exp q.2))) *
          (2 * Real.exp q.2 / (1 + Real.exp q.2)) = 1 := by
        have e : 2 * (Real.exp q.2 / (1 + Real.exp q.2)) =
            2 * Real.exp q.2 / (1 + Real.exp q.2) := by ring
        rw [e, one_div_mul_cancel (div_ne_zero (mul_ne_zero two_ne_zero k') k)]
      rw [h.mass_strip_left, h.mass_strip_right, scale_scale, e₁, e₂, scale_one]
    · change Real.log (mass R' (h.stripPt q).1 / mass R (h.stripPt q).1) = q.2
      have e : Real.exp q.2 / (1 + Real.exp q.2) / (1 / (1 + Real.exp q.2)) = Real.exp q.2 := by
        rw [div_div_eq_mul_div, div_one, div_mul_cancel₀ _ k]
      rw [h.mass_strip_left, h.mass_strip_right, e, Real.log_exp]
  right_inv x := by
    have ha := x.2.1
    have hb := x.2.2
    have e₀ : 1 + mass R' x.1.1 / mass R x.1.1 = 1 / mass R x.1.1 := by
      rw [eq_div_iff ha.ne', add_mul, one_mul, div_mul_cancel₀ _ ha.ne']
      exact h.mass_add x.1.2 ha.ne' hb.ne'
    have e₁ : 2 / (1 / mass R x.1.1) * (1 / (2 * mass R x.1.1)) = 1 := by
      rw [div_div_eq_mul_div, div_one, mul_one_div_cancel (mul_ne_zero two_ne_zero ha.ne')]
    have e₂ : 2 * (mass R' x.1.1 / mass R x.1.1) / (1 / mass R x.1.1) *
        (1 / (2 * mass R' x.1.1)) = 1 := by
      have e : 2 * (mass R' x.1.1 / mass R x.1.1) * mass R x.1.1 = 2 * mass R' x.1.1 := by
        rw [mul_assoc, div_mul_cancel₀ _ ha.ne']
      rw [div_div_eq_mul_div, div_one, e, mul_one_div_cancel (mul_ne_zero two_ne_zero hb.ne')]
    refine Subtype.ext (Subtype.ext ?_)
    change scale R (2 / (1 + Real.exp (Real.log (mass R' x.1.1 / mass R x.1.1))))
      (2 * Real.exp (Real.log (mass R' x.1.1 / mass R x.1.1)) /
        (1 + Real.exp (Real.log (mass R' x.1.1 / mass R x.1.1))))
      (scale R (1 / (2 * mass R x.1.1)) (1 / (2 * mass R' x.1.1)) x.1.1) = x.1.1
    rw [Real.exp_log (div_pos hb ha), scale_scale, e₀, e₁, e₂, scale_one]
  continuous_toFun := by
    have c : Continuous fun q : seamSet H R R' × ℝ ↦ Real.exp q.2 :=
      Real.continuous_exp.comp continuous_snd
    have k : ∀ q : seamSet H R R' × ℝ, 1 + Real.exp q.2 ≠ 0 := fun q ↦ (exp_pos' q.2).ne'
    exact ((continuous_scale R (continuous_const.div (continuous_const.add c) k)
      ((continuous_const.mul c).div (continuous_const.add c) k)
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst))).subtype_mk
        _).subtype_mk _
  continuous_invFun := by
    have cx : Continuous fun x : seamOpen H R R' ↦ x.1.1 :=
      continuous_subtypeVal.comp continuous_subtypeVal
    have ca := (continuous_mass R).comp cx
    have cb := (continuous_mass R').comp cx
    refine Continuous.prodMk (((continuous_scale R
      (continuous_const.div (continuous_const.mul ca) fun x ↦ ?_)
      (continuous_const.div (continuous_const.mul cb) fun x ↦ ?_) cx).subtype_mk _).subtype_mk _)
      ((cb.div ca fun x ↦ x.2.1.ne').log fun x ↦ (div_pos x.2.2 x.2.1).ne')
    · exact mul_ne_zero two_ne_zero x.2.1.ne'
    · exact mul_ne_zero two_ne_zero x.2.2.ne'

/-- **The wall.** -/
def wall (h : IsCut H K R R') : Wall (Realization H) (seamSet H R R') where
  strip := h.stripPt
  isOpenEmbedding := isOpen_seamOpen.isOpenEmbedding_subtypeVal.comp h.stripHomeo.isOpenEmbedding
  isClosed_middle := by
    rw [h.strip_middle]
    exact isClosed_seamSet

theorem mem_rest (h : IsCut H K R R') {x : Realization H} :
    x ∈ h.wall.rest ↔ ¬ (mass R x.1 = 1 / 2 ∧ mass R' x.1 = 1 / 2) := by
  change ¬ x ∈ h.stripPt '' {q | q.2 = 0} ↔ _
  rw [h.strip_middle]
  exact Iff.rfl

/-! ### The complement of the wall deforms to the smaller complex -/

open Classical in
variable (R R') in
/-- Drop the side with the smaller weight. -/
def retr (x : U → ℝ) : U → ℝ :=
  if 1 / 2 < mass R x then drop R' x else if 1 / 2 < mass R' x then drop R x else x

theorem small (h : IsCut H K R R') {x : U → ℝ} (hx : x ∈ Realization H)
    (ha : 1 / 2 < mass R x) : mass R' x < 1 / 2 := by
  by_cases hb : mass R' x = 0
  · rw [hb]
    norm_num
  · have k : 0 < mass R x := by linarith
    linarith [h.mass_add hx k.ne' hb]

theorem retr_left {x : U → ℝ} (ha : 1 / 2 < mass R x) : retr R R' x = drop R' x := if_pos ha

theorem retr_right (h : IsCut H K R R') {x : U → ℝ} (hx : x ∈ Realization H)
    (hb : 1 / 2 < mass R' x) : retr R R' x = drop R x :=
  (if_neg (lt_asymm (h.symm.small hx hb))).trans (if_pos hb)

theorem retr_same {x : U → ℝ} (hx : x ∈ Realization H) (h0 : mass R x = 0 ∨ mass R' x = 0) :
    retr R R' x = x := by
  unfold retr
  split_ifs with ha hb
  · refine drop_self hx.1.1 (h0.resolve_left fun e ↦ ?_)
    rw [e] at ha
    norm_num at ha
  · refine drop_self hx.1.1 (h0.resolve_right fun e ↦ ?_)
    rw [e] at hb
    norm_num at hb
  · rfl

theorem retr_zero {x : U → ℝ} {u : U} (h : x u = 0) : retr R R' x u = 0 := by
  unfold retr
  split_ifs
  · exact drop_zero h
  · exact drop_zero h
  · exact h

/-- Off the wall and with no large side, one side is empty. -/
theorem one_zero (h : IsCut H K R R') {x : U → ℝ} (hx : x ∈ Realization H)
    (hr : ¬ (mass R x = 1 / 2 ∧ mass R' x = 1 / 2)) (ha : ¬ 1 / 2 < mass R x)
    (hb : ¬ 1 / 2 < mass R' x) : mass R x = 0 ∨ mass R' x = 0 := by
  by_contra k
  rw [not_or] at k
  have e := h.mass_add hx k.1 k.2
  exact hr ⟨by linarith, by linarith⟩

theorem retr_mem (h : IsCut H K R R') {x : U → ℝ} (hx : x ∈ Realization H)
    (hr : ¬ (mass R x = 1 / 2 ∧ mass R' x = 1 / 2)) : retr R R' x ∈ Realization K := by
  by_cases ha : 1 / 2 < mass R x
  · rw [retr_left ha]
    exact h.mem_old (drop_mem hx (by linarith [h.small hx ha])) (Or.inr (mass_drop R' x))
  by_cases hb : 1 / 2 < mass R' x
  · rw [h.retr_right hx hb]
    exact h.mem_old (drop_mem hx (by linarith [h.symm.small hx hb])) (Or.inl (mass_drop R x))
  · have k := h.one_zero hx hr ha hb
    rw [retr_same hx k]
    exact h.mem_old hx k

theorem continuous_retr (h : IsCut H K R R') :
    Continuous fun x : h.wall.rest ↦ retr R R' x.1.1 := by
  have hc : Continuous fun x : h.wall.rest ↦ x.1.1 :=
    continuous_subtypeVal.comp continuous_subtypeVal
  have ca := (continuous_mass R).comp hc
  have cb := (continuous_mass R').comp hc
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases ha : 1 / 2 < mass R x.1.1
  · refine (continuousAt_drop R' hc (by linarith [h.small x.1.2 ha])).congr ?_
    filter_upwards [(isOpen_lt continuous_const ca).mem_nhds ha] with y hy
    exact (retr_left hy).symm
  by_cases hb : 1 / 2 < mass R' x.1.1
  · refine (continuousAt_drop R hc (by linarith [h.symm.small x.1.2 hb])).congr ?_
    filter_upwards [(isOpen_lt continuous_const cb).mem_nhds hb] with y hy
    exact (h.retr_right y.1.2 hy).symm
  · have k := h.one_zero x.1.2 (h.mem_rest.1 x.2) ha hb
    have small : mass R x.1.1 + mass R' x.1.1 < 1 := by
      rcases k with e | e
      · linarith
      · linarith
    refine hc.continuousAt.congr ?_
    filter_upwards [(isOpen_lt (ca.add cb) continuous_const).mem_nhds small] with y hy
    refine (retr_same y.1.2 ?_).symm
    by_contra k'
    rw [not_or] at k'
    exact (ne_of_lt hy) (h.mass_add y.1.2 k'.1 k'.2)

/-- **From the complement of the wall to the smaller complex.** -/
def retract (h : IsCut H K R R') : C(h.wall.rest, Realization K) where
  toFun x := ⟨retr R R' x.1.1, h.retr_mem x.1.2 (h.mem_rest.1 x.2)⟩
  continuous_toFun := h.continuous_retr.subtype_mk _

/-- The smaller complex does not meet the wall. -/
def incl (h : IsCut H K R R') : C(Realization K, h.wall.rest) where
  toFun x := ⟨⟨x.1, h.mem_new x.2⟩, h.mem_rest.2 fun k ↦
    (h.old_zero x.2).elim (half_ne k.1) (half_ne k.2)⟩
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

theorem retract_incl (h : IsCut H K R R') (x : Realization K) : h.retract (h.incl x) = x :=
  Subtype.ext (retr_same (h.mem_new x.2) (h.old_zero x.2))

theorem near_retract (h : IsCut H K R R') (x : h.wall.rest) :
    Near x.1 (h.incl (h.retract x)).1 := fun _ _ hv hw ↦
  close_of_ne_zero x.1.2.1 hv fun e ↦ hw (retr_zero e)

theorem mass_retr_left (h : IsCut H K R R') {x : U → ℝ} (hx : x ∈ Realization H)
    (ha : 1 / 2 < mass R x) : 1 / 2 < mass R (retr R R' x) := by
  have hs := h.small hx ha
  have hb := mass_nonneg R' hx.1.1
  have e : mass R (drop R' x) = (1 - mass R' x)⁻¹ * mass R x := mass_of_mul fun u hu ↦ by
    rw [drop_of_notMem (h.disjoint u hu), div_eq_inv_mul]
  rw [retr_left ha, e]
  have k : 1 ≤ (1 - mass R' x)⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith)
  exact ha.trans_le (le_mul_of_one_le_left (by linarith) k)

theorem mass_retr_right (h : IsCut H K R R') {x : U → ℝ} (hx : x ∈ Realization H)
    (hb : 1 / 2 < mass R' x) : 1 / 2 < mass R' (retr R R' x) := by
  have k := h.symm.mass_retr_left hx hb
  rwa [retr_left hb, ← h.retr_right hx hb] at k

/-- The way to the smaller complex does not cross the wall. -/
theorem stays (h : IsCut H K R R') (x : h.wall.rest) (t : I) :
    straight (h.near_retract x) t ∈ h.wall.rest := by
  refine h.mem_rest.2 ?_
  have m : ∀ A : Set U, mass A (straight (h.near_retract x) t).1 =
      (1 - (t : ℝ)) * mass A x.1.1 + t * mass A (retr R R' x.1.1) := fun A ↦ mass_mix A _ _ _
  have big : ∀ {a b : ℝ}, 1 / 2 < a → 1 / 2 < b → 1 / 2 < (1 - (t : ℝ)) * a + t * b :=
    fun ha hb ↦ convex_Ioi (1 / 2 : ℝ) ha hb (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
  rw [m, m]
  by_cases ha : 1 / 2 < mass R x.1.1
  · exact fun k ↦ (big ha (h.mass_retr_left x.1.2 ha)).ne' k.1
  by_cases hb : 1 / 2 < mass R' x.1.1
  · exact fun k ↦ (big hb (h.mass_retr_right x.1.2 hb)).ne' k.2
  · have k := h.mem_rest.1 x.2
    rw [retr_same x.1.2 (h.one_zero x.1.2 k ha hb), ← add_mul, ← add_mul, sub_add_cancel, one_mul,
      one_mul]
    exact k

/-- **The complement of the wall deforms to the smaller complex.** -/
def homotopy (h : IsCut H K R R') :
    (ContinuousMap.id h.wall.rest).Homotopy (h.incl.comp h.retract) where
  toFun p := ⟨straight (h.near_retract p.2) p.1, h.stays p.2 p.1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun v ↦ ?_) _) _
    have h1 : Continuous fun p : I × h.wall.rest ↦ (p.1 : ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    have h2 : Continuous fun p : I × h.wall.rest ↦ p.2.1.1 v :=
      (continuous_apply v).comp
        (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd))
    have h3 : Continuous fun p : I × h.wall.rest ↦ retr R R' p.2.1.1 v :=
      (continuous_apply v).comp (h.continuous_retr.comp continuous_snd)
    exact ((continuous_const.sub h1).mul h2).add (h1.mul h3)
  map_zero_left x := Subtype.ext (straight (h.near_retract x)).source
  map_one_left x := Subtype.ext (straight (h.near_retract x)).target

end IsCut

end

end AsphericalHopfQuestion.Aspherical
