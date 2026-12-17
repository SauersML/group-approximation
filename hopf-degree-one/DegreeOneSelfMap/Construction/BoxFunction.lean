/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Construction.Domain

/-!
# A union of boxes whose walls keep their distance is a compact domain

Let `[l j, u j]`, `j ∈ J`, be finitely many boxes in `ι → ℝ` such that no lower wall is an upper
wall: `|l j i - u k i| ≥ r > 0` for all `i`, `j`, `k`.  Then their union is the carrier `{H ≤ 0}` of
a `Domain` (`exists_domain_of_gap`), with

`H x = min_j max (-1, max_i max (l j i - x i) (x i - u j i))`.

The coordinate `i` is moved with a speed between `-1` and `1` that depends only on `x i`: it is `-1`
near the lower walls and `1` near the upper walls (`wallDir`).  So every term `l j i - x i` and
`x i - u j i` whose value is small grows with speed one, and no term grows faster.  By `step_le` and
`le_step` the same holds for `H`.

The term `-1` is only there for `ι = ∅`; it plays no role near the walls.
-/

@[expose] public section

set_option autoImplicit false

namespace DegreeOneSelfMap.Construction

open Topology ContinuousMap

/-! ## The speed of one coordinate -/

section Wall

/-- The speed at `t`, if `A` are the lower and `B` the upper walls and `r` is their distance: `-1`
near `A` and `1` near `B`. -/
noncomputable def wallDir (A B : Set ℝ) (r t : ℝ) : ℝ :=
  edge ((Metric.infDist t A - Metric.infDist t B) / r)

theorem continuous_wallDir (A B : Set ℝ) (r : ℝ) : Continuous (wallDir A B r) :=
  continuous_edge.comp
    (((Metric.continuous_infDist_pt A).sub (Metric.continuous_infDist_pt B)).div_const r)

theorem abs_wallDir_le (A B : Set ℝ) (r t : ℝ) : |wallDir A B r t| ≤ 1 := by
  unfold wallDir
  exact abs_edge_le _

theorem abs_wallDir_sub_le (A B : Set ℝ) {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    |wallDir A B r a - wallDir A B r b| ≤ 4 / r * |a - b| := by
  have h1 : Metric.infDist a A ≤ Metric.infDist b A + |a - b| :=
    Metric.infDist_le_infDist_add_dist
  have h2 : Metric.infDist b A ≤ Metric.infDist a A + |b - a| :=
    Metric.infDist_le_infDist_add_dist
  have h3 : Metric.infDist a B ≤ Metric.infDist b B + |a - b| :=
    Metric.infDist_le_infDist_add_dist
  have h4 : Metric.infDist b B ≤ Metric.infDist a B + |b - a| :=
    Metric.infDist_le_infDist_add_dist
  rw [abs_sub_comm b a] at h2 h4
  have h5 : |(Metric.infDist a A - Metric.infDist a B) / r -
      (Metric.infDist b A - Metric.infDist b B) / r| ≤ 2 * |a - b| / r := by
    rw [← sub_div, abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hr.le
  have h6 : 2 * (2 * |a - b| / r) = 4 / r * |a - b| := by ring
  unfold wallDir
  refine (abs_edge_sub_le _ _).trans ?_
  rw [← h6]
  exact mul_le_mul_of_nonneg_left h5 zero_le_two

/-- Near a lower wall `p` the speed is `-1`. -/
theorem wallDir_lower {A B : Set ℝ} {r p t : ℝ} (hr : 0 < r) (hB : B.Nonempty) (hp : p ∈ A)
    (h : ∀ q ∈ B, r ≤ |p - q|) (ht : |p - t| ≤ r / 4) : wallDir A B r t = -1 := by
  have h1 : Metric.infDist t A ≤ |t - p| := Metric.infDist_le_dist_of_mem hp
  have h2 : 3 / 4 * r ≤ Metric.infDist t B := by
    refine (Metric.le_infDist hB).2 fun q hq ↦ ?_
    change 3 / 4 * r ≤ |t - q|
    linarith [abs_sub_le p t q, h q hq]
  rw [abs_sub_comm t p] at h1
  unfold wallDir
  refine edge_of_le ?_
  rw [div_le_iff₀ hr]
  linarith

/-- Near an upper wall `q` the speed is `1`. -/
theorem wallDir_upper {A B : Set ℝ} {r q t : ℝ} (hr : 0 < r) (hA : A.Nonempty) (hq : q ∈ B)
    (h : ∀ p ∈ A, r ≤ |p - q|) (ht : |t - q| ≤ r / 4) : wallDir A B r t = 1 := by
  have h1 : Metric.infDist t B ≤ |t - q| := Metric.infDist_le_dist_of_mem hq
  have h2 : 3 / 4 * r ≤ Metric.infDist t A := by
    refine (Metric.le_infDist hA).2 fun p hp ↦ ?_
    change 3 / 4 * r ≤ |t - p|
    have h3 := abs_sub_le p t q
    rw [abs_sub_comm p t] at h3
    linarith [h p hp]
  unfold wallDir
  refine edge_of_ge ?_
  rw [le_div_iff₀ hr]
  linarith

/-- At a coordinate `z` near `x` a lower wall `p` is far, or `p - z` has speed one in the direction
that belongs to `x`. -/
theorem lower_near {A B : Set ℝ} {r p x z t s : ℝ} (hr : 0 < r) (hB : B.Nonempty) (hp : p ∈ A)
    (h : ∀ q ∈ B, r ≤ |p - q|) (hs : |x - z| + (|t| + 2 * |s|) ≤ r / 4) :
    -wallDir A B r x = 1 ∨ |t| + 2 * |s| ≤ |p - z| := by
  by_cases hx : |p - x| ≤ r / 4
  · left
    rw [wallDir_lower hr hB hp h hx, neg_neg]
  · right
    have h1 := abs_sub_le p z x
    rw [abs_sub_comm z x] at h1
    linarith [not_le.1 hx]

/-- The same for an upper wall `q` and `z - q`. -/
theorem upper_near {A B : Set ℝ} {r q x z t s : ℝ} (hr : 0 < r) (hA : A.Nonempty) (hq : q ∈ B)
    (h : ∀ p ∈ A, r ≤ |p - q|) (hs : |x - z| + (|t| + 2 * |s|) ≤ r / 4) :
    wallDir A B r x = 1 ∨ |t| + 2 * |s| ≤ |z - q| := by
  by_cases hx : |x - q| ≤ r / 4
  · exact .inl (wallDir_upper hr hA hq h hx)
  · right
    linarith [not_le.1 hx, abs_sub_le x z q]

end Wall

/-! ## The function of a union of boxes -/

section BoxFunction

/-- How far `x` lies outside the box `[a, b]` in the maximum norm; inside the box it is minus the
distance from the walls, but at least `-1`. -/
noncomputable def boxFun {ι : Type} [Fintype ι] (a b x : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun o : Option ι ↦
    o.elim (-1) fun i ↦ max (a i - x i) (x i - b i)

theorem boxFun_le {ι : Type} [Fintype ι] {a b x : ι → ℝ} {t : ℝ} (ht : -1 ≤ t) :
    boxFun a b x ≤ t ↔ ∀ i, a i - x i ≤ t ∧ x i - b i ≤ t := by
  unfold boxFun
  rw [Finset.sup'_le_iff]
  constructor
  · intro h i
    have h1 : max (a i - x i) (x i - b i) ≤ t := h (some i) (Finset.mem_univ _)
    exact max_le_iff.1 h1
  · intro h o _
    cases o with
    | none => exact ht
    | some i => exact max_le (h i).1 (h i).2

theorem le_boxFun {ι : Type} [Fintype ι] {a b x : ι → ℝ} {t : ℝ} (ht : -1 < t) :
    t ≤ boxFun a b x ↔ ∃ i, t ≤ a i - x i ∨ t ≤ x i - b i := by
  unfold boxFun
  rw [Finset.le_sup'_iff]
  constructor
  · rintro ⟨o, -, h⟩
    cases o with
    | none =>
      have h1 : t ≤ -1 := h
      exact absurd h1 (not_le.2 ht)
    | some i =>
      have h1 : t ≤ max (a i - x i) (x i - b i) := h
      exact ⟨i, le_max_iff.1 h1⟩
  · rintro ⟨i, h⟩
    have h1 : t ≤ max (a i - x i) (x i - b i) := le_max_iff.2 h
    exact ⟨some i, Finset.mem_univ _, h1⟩

theorem continuous_boxFun {ι : Type} [Fintype ι] (a b : ι → ℝ) : Continuous (boxFun a b) := by
  unfold boxFun
  refine Continuous.finset_sup'_apply _ fun o _ ↦ ?_
  cases o with
  | none =>
    change Continuous fun _ : ι → ℝ ↦ (-1 : ℝ)
    exact continuous_const
  | some i =>
    change Continuous fun x : ι → ℝ ↦ max (a i - x i) (x i - b i)
    exact (continuous_const.sub (continuous_apply i)).max
      ((continuous_apply i).sub continuous_const)

variable {ι J : Type} (l u : J → ι → ℝ)

/-- The function of a union of boxes: the minimum of the functions of the boxes. -/
noncomputable def boxH [Fintype ι] [Fintype J] [Nonempty J] : C(ι → ℝ, ℝ) where
  toFun x := Finset.univ.inf' Finset.univ_nonempty fun j ↦ boxFun (l j) (u j) x
  continuous_toFun := Continuous.finset_inf'_apply _ fun j _ ↦ continuous_boxFun (l j) (u j)

/-- The direction field: every coordinate is moved by `wallDir`. -/
noncomputable def boxDir (r : ℝ) : C(ι → ℝ, ι → ℝ) where
  toFun x i := wallDir (Set.range fun j ↦ l j i) (Set.range fun j ↦ u j i) r (x i)
  continuous_toFun := continuous_pi fun i ↦
    (continuous_wallDir (Set.range fun j ↦ l j i) (Set.range fun j ↦ u j i) r).comp
      (continuous_apply i)

theorem boxDir_apply (r : ℝ) (x : ι → ℝ) (i : ι) :
    boxDir l u r x i = wallDir (Set.range fun j ↦ l j i) (Set.range fun j ↦ u j i) r (x i) :=
  rfl

theorem abs_boxDir_le (r : ℝ) (x : ι → ℝ) (i : ι) : |boxDir l u r x i| ≤ 1 := by
  rw [boxDir_apply]
  exact abs_wallDir_le _ _ _ _

theorem lipschitzWith_boxDir [Fintype ι] {r : ℝ} (hr : 0 < r) :
    LipschitzWith (Real.toNNReal (4 / r)) (boxDir l u r) := by
  have h0 : 0 ≤ 4 / r := (div_pos four_pos hr).le
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.coe_toNNReal _ h0]
  refine (dist_pi_le_iff (mul_nonneg h0 dist_nonneg)).2 fun i ↦ ?_
  have h1 : |x i - y i| ≤ dist x y := dist_le_pi_dist x y i
  have h2 := abs_wallDir_sub_le (Set.range fun j ↦ l j i) (Set.range fun j ↦ u j i) hr (x i) (y i)
  change |boxDir l u r x i - boxDir l u r y i| ≤ 4 / r * dist x y
  rw [boxDir_apply, boxDir_apply]
  exact h2.trans (mul_le_mul_of_nonneg_left h1 h0)

variable {l u}

theorem boxH_le [Fintype ι] [Fintype J] [Nonempty J] {x : ι → ℝ} {t : ℝ} (ht : -1 ≤ t) :
    boxH l u x ≤ t ↔ ∃ j, ∀ i, l j i - x i ≤ t ∧ x i - u j i ≤ t := by
  change (Finset.univ.inf' Finset.univ_nonempty fun j ↦ boxFun (l j) (u j) x) ≤ t ↔ _
  rw [Finset.inf'_le_iff]
  exact ⟨fun ⟨j, _, h⟩ ↦ ⟨j, (boxFun_le ht).1 h⟩,
    fun ⟨j, h⟩ ↦ ⟨j, Finset.mem_univ j, (boxFun_le ht).2 h⟩⟩

theorem le_boxH [Fintype ι] [Fintype J] [Nonempty J] {x : ι → ℝ} {t : ℝ} (ht : -1 < t) :
    t ≤ boxH l u x ↔ ∀ j, ∃ i, t ≤ l j i - x i ∨ t ≤ x i - u j i := by
  change t ≤ (Finset.univ.inf' Finset.univ_nonempty fun j ↦ boxFun (l j) (u j) x) ↔ _
  rw [Finset.le_inf'_iff]
  exact ⟨fun h j ↦ (le_boxFun ht).1 (h j (Finset.mem_univ j)),
    fun h j _ ↦ (le_boxFun ht).2 (h j)⟩

/-! ### Moving a point in the direction field -/

theorem sub_move (p : ℝ) (z d : ι → ℝ) (s : ℝ) (i : ι) :
    p - (z + s • d) i = p - z i + s * -d i := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem move_sub (q : ℝ) (z d : ι → ℝ) (s : ℝ) (i : ι) :
    (z + s • d) i - q = z i - q + s * d i := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable {r : ℝ}

theorem lower_step [Nonempty J] (hr : 0 < r) (h : ∀ i j k, r ≤ |l j i - u k i|) {x z : ι → ℝ}
    {t s : ℝ} {i : ι} (hs : |x i - z i| + (|t| + 2 * |s|) ≤ r / 4) (j : J) :
    -boxDir l u r x i = 1 ∨ |t| + 2 * |s| ≤ |l j i - z i| := by
  rw [boxDir_apply]
  refine lower_near hr (Set.range_nonempty _) ⟨j, rfl⟩ ?_ hs
  rintro _ ⟨k, rfl⟩
  exact h i j k

theorem upper_step [Nonempty J] (hr : 0 < r) (h : ∀ i j k, r ≤ |l j i - u k i|) {x z : ι → ℝ}
    {t s : ℝ} {i : ι} (hs : |x i - z i| + (|t| + 2 * |s|) ≤ r / 4) (j : J) :
    boxDir l u r x i = 1 ∨ |t| + 2 * |s| ≤ |z i - u j i| := by
  rw [boxDir_apply]
  refine upper_near hr (Set.range_nonempty _) ⟨j, rfl⟩ ?_ hs
  rintro _ ⟨k, rfl⟩
  exact h i k j

theorem boxH_add_le [Fintype ι] [Fintype J] [Nonempty J] (hr : 0 < r)
    (h : ∀ i j k, r ≤ |l j i - u k i|) {x z : ι → ℝ} {t s : ℝ}
    (hs : ∀ i, |x i - z i| + (|t| + 2 * |s|) ≤ r / 4) (ht : -1 < t) (hts : -1 < t + s)
    (hz : boxH l u z ≤ t) : boxH l u (z + s • boxDir l u r x) ≤ t + s := by
  rw [boxH_le ht.le] at hz
  rw [boxH_le hts.le]
  obtain ⟨j, hj⟩ := hz
  refine ⟨j, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [sub_move]
    exact step_le ((abs_neg _).trans_le (abs_boxDir_le l u r x i)) (lower_step hr h (hs i) j)
      (hj i).1
  · rw [move_sub]
    exact step_le (abs_boxDir_le l u r x i) (upper_step hr h (hs i) j) (hj i).2

theorem le_boxH_add [Fintype ι] [Fintype J] [Nonempty J] (hr : 0 < r)
    (h : ∀ i j k, r ≤ |l j i - u k i|) {x z : ι → ℝ} {t s : ℝ}
    (hs : ∀ i, |x i - z i| + (|t| + 2 * |s|) ≤ r / 4) (ht : -1 < t) (hts : -1 < t + s)
    (hz : t ≤ boxH l u z) : t + s ≤ boxH l u (z + s • boxDir l u r x) := by
  rw [le_boxH ht] at hz
  rw [le_boxH hts]
  intro j
  obtain ⟨i, hi | hi⟩ := hz j
  · refine ⟨i, .inl ?_⟩
    rw [sub_move]
    exact le_step ((abs_neg _).trans_le (abs_boxDir_le l u r x i)) (lower_step hr h (hs i) j) hi
  · refine ⟨i, .inr ?_⟩
    rw [move_sub]
    exact le_step (abs_boxDir_le l u r x i) (upper_step hr h (hs i) j) hi

/-! ### The boxes -/

theorem exists_boxes_boxH [Fintype ι] [Fintype J] [Nonempty J] {a : ℝ} (ha : -1 ≤ a) :
    ∃ l' u' : Fin (Fintype.card J) → ι → ℝ,
      {x | boxH l u x ≤ a} = ⋃ j, Set.Icc (l' j) (u' j) := by
  obtain ⟨e⟩ : Nonempty (J ≃ Fin (Fintype.card J)) := ⟨Fintype.equivFin J⟩
  refine ⟨fun j i ↦ l (e.symm j) i - a, fun j i ↦ u (e.symm j) i + a, ?_⟩
  ext x
  rw [Set.mem_ofPred_eq, boxH_le ha, Set.mem_iUnion]
  constructor
  · rintro ⟨j, h⟩
    refine ⟨e j, fun i ↦ ?_, fun i ↦ ?_⟩
    · change l (e.symm (e j)) i - a ≤ x i
      rw [e.symm_apply_apply]
      linarith [(h i).1]
    · change x i ≤ u (e.symm (e j)) i + a
      rw [e.symm_apply_apply]
      linarith [(h i).2]
  · rintro ⟨j, h1, h2⟩
    refine ⟨e.symm j, fun i ↦ ⟨?_, ?_⟩⟩
    · have h3 : l (e.symm j) i - a ≤ x i := h1 i
      linarith
    · have h3 : x i ≤ u (e.symm j) i + a := h2 i
      linarith

/-! ### The domain -/

/-- Close to `(x₀, x₀, 0)` everything that matters for `Domain.shift` is small. -/
theorem eventually_small [Finite ι] {F : (ι → ℝ) → ℝ} (hF : Continuous F) {c : ℝ} (hc : 0 < c)
    {x₀ : ι → ℝ} (h₀ : |F x₀| < c) : ∀ᶠ q : (ι → ℝ) × (ι → ℝ) × ℝ in 𝓝 (x₀, x₀, 0),
      (∀ i, |q.1 i - q.2.1 i| < c) ∧ |q.2.2| < c ∧ |F q.2.1| < c := by
  have e1 : ∀ᶠ q : (ι → ℝ) × (ι → ℝ) × ℝ in 𝓝 (x₀, x₀, 0), ∀ i, |q.1 i - q.2.1 i| < c := by
    rw [Filter.eventually_all]
    intro i
    have hq : Continuous fun q : (ι → ℝ) × (ι → ℝ) × ℝ ↦ |q.1 i - q.2.1 i| := by fun_prop
    refine (isOpen_lt hq continuous_const).mem_nhds ?_
    change |x₀ i - x₀ i| < c
    rwa [sub_self, abs_zero]
  have e2 : ∀ᶠ q : (ι → ℝ) × (ι → ℝ) × ℝ in 𝓝 (x₀, x₀, 0), |q.2.2| < c := by
    have hq : Continuous fun q : (ι → ℝ) × (ι → ℝ) × ℝ ↦ |q.2.2| := by fun_prop
    refine (isOpen_lt hq continuous_const).mem_nhds ?_
    change |(0 : ℝ)| < c
    rwa [abs_zero]
  have e3 : ∀ᶠ q : (ι → ℝ) × (ι → ℝ) × ℝ in 𝓝 (x₀, x₀, 0), |F q.2.1| < c := by
    have hq : Continuous fun q : (ι → ℝ) × (ι → ℝ) × ℝ ↦ |F q.2.1| :=
      (hF.comp (continuous_fst.comp continuous_snd)).abs
    exact (isOpen_lt hq continuous_const).mem_nhds h₀
  exact e1.and (e2.and e3)

/-- **A finite union of boxes is a compact domain**, if every lower wall has distance at least `r`
from every upper wall in the same direction. -/
theorem exists_domain_of_gap [Fintype ι] [Fintype J] [Nonempty J] (hr : 0 < r)
    (h : ∀ i j k, r ≤ |l j i - u k i|) :
    ∃ D : Domain ι, D.carrier = ⋃ j, Set.Icc (l j) (u j) := by
  obtain ⟨c, c0, c1, c2⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ c ≤ r / 20 :=
    ⟨min (1 / 2) (r / 20), lt_min (by norm_num) (by linarith), min_le_left _ _, min_le_right _ _⟩
  have c3 : 5 * c ≤ r / 4 := by linarith
  have low : ∀ {t : ℝ}, |t| ≤ c → -1 < t := fun ht ↦ by linarith [(abs_le.1 ht).1]
  refine ⟨{
    H := boxH l u
    c := c
    c_pos := c0
    c_lt_one := by linarith
    isCompact_le := by
      obtain ⟨l', u', h'⟩ := exists_boxes_boxH (l := l) (u := u) (a := c) (by linarith)
      exact isCompact_of_boxes h'
    dir := boxDir l u r
    dir_lipschitz := ⟨_, lipschitzWith_boxDir l u hr⟩
    H_add_dir_le := fun x _ _ ht hts hz ↦
      boxH_add_le hr h (fun i ↦ (budget (x i) ht hts).trans c3) (low ht) (low hts) hz
    H_add_dir := fun x _ ht hts ↦
      le_antisymm
        (boxH_add_le hr h (fun i ↦ (budget (x i) ht hts).trans c3) (low ht) (low hts) le_rfl)
        (le_boxH_add hr h (fun i ↦ (budget (x i) ht hts).trans c3) (low ht) (low hts) le_rfl)
    shift := by
      intro x₀ h₀
      filter_upwards [eventually_small (boxH l u).continuous c0 h₀] with q hq
      obtain ⟨h1, h2, h3⟩ := hq
      have hs : ∀ i, |q.1 i - q.2.1 i| + (|boxH l u q.2.1| + 2 * |q.2.2|) ≤ r / 4 := by
        intro i
        linarith [h1 i]
      have h4 : -1 < boxH l u q.2.1 := low h3.le
      have h5 : -1 < boxH l u q.2.1 + q.2.2 := by linarith [(abs_lt.1 h3).1, (abs_lt.1 h2).1]
      exact le_antisymm (boxH_add_le hr h hs h4 h5 le_rfl) (le_boxH_add hr h hs h4 h5 le_rfl)
    num := Fintype.card J
    boxes := fun a ha ↦ exists_boxes_boxH (low ha).le }, ?_⟩
  ext x
  change boxH l u x ≤ 0 ↔ _
  rw [boxH_le (t := 0) (by norm_num), Set.mem_iUnion]
  refine exists_congr fun j ↦ ⟨fun hj ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun hj i ↦ ⟨?_, ?_⟩⟩
  · linarith [(hj i).1]
  · linarith [(hj i).2]
  · linarith [hj.1 i]
  · linarith [hj.2 i]

end BoxFunction

end DegreeOneSelfMap.Construction
