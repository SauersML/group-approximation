/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.CircleComplement
public import AsphericalHopfQuestion.Aspherical.LoopHomology

/-!
# The covering of the double mapping cylinder is simply connected and acyclic

Let `S` be the unit sphere of a normed space `V` and `C ⊆ ℝ × S`.  Over each `t ∈ ℝ` take the double
cone of the fibre of `C`, with the apexes `(t, 0, 1)` and `(t, 0, -1)`.  The union is `susp C`.

* `simplyConnectedSpace_susp`: if `C` is path connected, then `susp C` is simply connected.
* `isZero_homology_susp`: if moreover `C` has no homology in positive degrees, then neither has
  `susp C`.
* `unroll_suspension`: for `K ⊆ Circle × S` the infinite cyclic covering of `suspension K` is
  `susp C`, where `C` is the infinite cyclic covering of `K`.

So if the infinite cyclic covering of `K` is path connected and acyclic, then all homotopy groups of
`suspension K` in degree at least two vanish, and its fundamental group is that of the circle.  This
is the input for the deformation that `CircleComplement.lean` takes as a hypothesis.

The proof.  `susp C` is the union of two open sets, the points with height `> -1` and those with
height `< 1`.  Each of them contracts to the line of its apexes, and so to a point.  They meet in
the points with `|s| < 1`, which form a space homeomorphic to `C × (-1, 1)`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory CategoryTheory.Limits Topology
open AsphericalHopfQuestion.Construction
open scoped unitInterval

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ## 1. The space -/

/-- The double cones of the fibres of `C`, and the two lines of apexes. -/
def susp (C : Set (ℝ × Metric.sphere (0 : V) 1)) : Set (ℝ × (V × ℝ)) :=
  {x | (∃ u : Metric.sphere (0 : V) 1, (x.1, u) ∈ C ∧ |x.2.2| ≤ 1 ∧
    x.2.1 = (1 - |x.2.2|) • (u : V)) ∨ (|x.2.2| = 1 ∧ x.2.1 = 0)}

theorem coneMap_zero (u : V) (s : ℝ) : coneMap (0 : V) (u, s) = ((1 - |s|) • u, s) := by
  show (0 + (1 - |s|) • (u - 0), s) = ((1 - |s|) • u, s)
  rw [zero_add, sub_zero]

theorem unroll_suspension (K : Set (Circle × Metric.sphere (0 : V) 1)) :
    unroll (suspension K) = susp (unroll K) := by
  have h₁ : |(1 : ℝ)| = 1 := abs_one
  have h₂ : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have key : ∀ (ε : ℝ), |ε| = 1 → ∀ y : ℝ × (V × ℝ), (Circle.exp y.1, y.2) ∈ sheet K ε →
      y ∈ susp (unroll K) := by
    rintro ε hε y (⟨x, hx, e⟩ | h)
    · have e₁ : x.1.1 = Circle.exp y.1 := (Prod.ext_iff.1 e).1
      have e₂ : coneMap (0 : V) ((x.1.2 : V), x.2) = y.2 := (Prod.ext_iff.1 e).2
      rw [coneMap_zero] at e₂
      have e₃ : x.2 = y.2.2 := (Prod.ext_iff.1 e₂).2
      have e₄ : (1 - |x.2|) • (x.1.2 : V) = y.2.1 := (Prod.ext_iff.1 e₂).1
      rw [e₃] at e₄
      refine Or.inl ⟨x.1.2, ?_, ?_, e₄.symm⟩
      · show (Circle.exp y.1, x.1.2) ∈ K
        rw [← e₁]
        exact hx.1
      · rw [← e₃]
        exact hx.2.2
    · have h' : y.2 = (0, ε) := h
      refine Or.inr ⟨?_, ?_⟩
      · rw [h']
        exact hε
      · rw [h']
  ext y
  constructor
  · rintro (h | h)
    · exact key 1 h₁ y h
    · exact key (-1) h₂ y h
  · rintro (⟨u, hu, hs, hv⟩ | ⟨hs, hv⟩)
    · have hy : (Circle.exp y.1, coneMap (0 : V) ((u : V), y.2.2)) = (Circle.exp y.1, y.2) := by
        rw [coneMap_zero, ← hv]
      have hs' : y.2.2 ∈ arm 1 ∪ arm (-1) := by
        rw [arm_union]
        exact hs
      exact hs'.imp (fun h => Or.inl ⟨((Circle.exp y.1, u), y.2.2), ⟨hu, h⟩, hy⟩)
        fun h => Or.inl ⟨((Circle.exp y.1, u), y.2.2), ⟨hu, h⟩, hy⟩
    · rcases abs_choice y.2.2 with h | h
      · rw [hs] at h
        exact Or.inl (Or.inr (Prod.ext hv h.symm))
      · rw [hs] at h
        exact Or.inr (Or.inr (Prod.ext hv (show y.2.2 = -1 by linarith)))

variable {C : Set (ℝ × Metric.sphere (0 : V) 1)}

/-- A point that is no apex. -/
theorem exists_of_height_lt {x : ℝ × (V × ℝ)} (hx : x ∈ susp C) (h : |x.2.2| < 1) :
    ∃ u : Metric.sphere (0 : V) 1, (x.1, u) ∈ C ∧ x.2.1 = (1 - |x.2.2|) • (u : V) := by
  rcases hx with ⟨u, hu, _, hv⟩ | ⟨h', _⟩
  · exact ⟨u, hu, hv⟩
  · exact absurd h' h.ne

theorem apex_mem_susp (t : ℝ) {ε : ℝ} (hε : |ε| = 1) : ((t, (0, ε)) : ℝ × (V × ℝ)) ∈ susp C :=
  Or.inr ⟨hε, rfl⟩

/-! ## 2. The two open sets -/

/-- All points except the apexes on the other side. -/
def cap (C : Set (ℝ × Metric.sphere (0 : V) 1)) (ε : ℝ) : Set ↥(susp C) :=
  {x | -1 < ε * (x : ℝ × (V × ℝ)).2.2}

theorem continuous_height : Continuous fun x : ↥(susp C) => (x : ℝ × (V × ℝ)).2.2 :=
  continuous_snd.comp (continuous_snd.comp continuous_subtypeVal)

theorem isOpen_cap (ε : ℝ) : IsOpen (cap C ε) :=
  isOpen_lt continuous_const (continuous_const.mul continuous_height)

theorem cap_union : cap C 1 ∪ cap C (-1) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  by_cases h : -1 < 1 * (x : ℝ × (V × ℝ)).2.2
  · exact Or.inl h
  · refine Or.inr ?_
    show -1 < -1 * (x : ℝ × (V × ℝ)).2.2
    linarith [not_lt.1 h]

theorem mem_cap_inter {x : ↥(susp C)} :
    x ∈ cap C 1 ∩ cap C (-1) ↔ |(x : ℝ × (V × ℝ)).2.2| < 1 := by
  rw [abs_lt]
  constructor
  · rintro ⟨h₁, h₂⟩
    have h₁' : -1 < 1 * (x : ℝ × (V × ℝ)).2.2 := h₁
    have h₂' : -1 < -1 * (x : ℝ × (V × ℝ)).2.2 := h₂
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, ?_⟩
    · show -1 < 1 * (x : ℝ × (V × ℝ)).2.2
      linarith
    · show -1 < -1 * (x : ℝ × (V × ℝ)).2.2
      linarith

/-! ## 3. The open sets are contractible -/

/-- How far a point lies on the other side. -/
def depth (ε : ℝ) (x : ℝ × (V × ℝ)) : ℝ := max (-(ε * x.2.2)) 0

omit [InnerProductSpace ℝ V] in
theorem depth_continuous (ε : ℝ) : Continuous (depth ε : ℝ × (V × ℝ) → ℝ) :=
  (continuous_const.mul (continuous_snd.comp continuous_snd)).neg.max continuous_const

/-- First step: pull the points of the other side to height zero. -/
def pull (ε l : ℝ) (x : ℝ × (V × ℝ)) : ℝ × (V × ℝ) :=
  (x.1, (((1 - (1 - l) * depth ε x) / (1 - depth ε x)) • x.2.1, x.2.2 + l * (ε * depth ε x)))

theorem mul_self_of_abs {ε : ℝ} (hε : |ε| = 1) : ε * ε = 1 := by
  rw [← abs_mul_abs_self, hε, one_mul]

theorem abs_eq_abs_mul {ε : ℝ} (hε : |ε| = 1) (s : ℝ) : |s| = |ε * s| := by
  rw [abs_mul, hε, one_mul]

theorem pull_height {ε : ℝ} (hε : |ε| = 1) (l : ℝ) (x : ℝ × (V × ℝ)) :
    ε * (pull ε l x).2.2 = ε * x.2.2 + l * depth ε x := by
  show ε * (x.2.2 + l * (ε * depth ε x)) = ε * x.2.2 + l * depth ε x
  linear_combination (l * depth ε x) * mul_self_of_abs hε

theorem pull_mem {ε : ℝ} (hε : |ε| = 1) {l : ℝ} (hl₀ : 0 ≤ l) (hl₁ : l ≤ 1) {x : ℝ × (V × ℝ)}
    (hx : x ∈ susp C) (h : -1 < ε * x.2.2) :
    pull ε l x ∈ susp C ∧ -1 < ε * (pull ε l x).2.2 := by
  have hd : 0 ≤ depth ε x := le_max_right _ _
  refine ⟨?_, by rw [pull_height hε]; linarith [mul_nonneg hl₀ hd]⟩
  rcases le_or_gt 0 (ε * x.2.2) with h₀ | h₀
  · -- nothing moves
    have h₁ : depth ε x = 0 := max_eq_right (neg_nonpos.2 h₀)
    have h₂ : pull ε l x = x := by
      unfold pull
      rw [h₁, mul_zero, mul_zero, mul_zero, sub_zero, div_one, one_smul, add_zero]
    rwa [h₂]
  · have h₁ : depth ε x = -(ε * x.2.2) := max_eq_left (neg_nonneg.2 h₀.le)
    have h₂ : |x.2.2| = depth ε x := by
      rw [abs_eq_abs_mul hε, abs_of_neg h₀, h₁]
    have h₃ : depth ε x < 1 := by
      rw [h₁]
      linarith
    obtain ⟨u, hu, hv⟩ := exists_of_height_lt hx (by rw [h₂]; exact h₃)
    have h₄ : |(pull ε l x).2.2| = (1 - l) * depth ε x := by
      have h₅ : ε * (pull ε l x).2.2 = -((1 - l) * depth ε x) := by
        rw [pull_height hε, h₁]
        ring
      rw [abs_eq_abs_mul hε, h₅, abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.2 hl₁) hd)]
    refine Or.inl ⟨u, hu, ?_, ?_⟩
    · rw [h₄]
      exact mul_le_one₀ (sub_le_self _ hl₀) hd h₃.le
    · rw [h₄]
      show ((1 - (1 - l) * depth ε x) / (1 - depth ε x)) • x.2.1 =
        (1 - (1 - l) * depth ε x) • (u : V)
      rw [hv, h₂, smul_smul, div_mul_cancel₀ _ (sub_pos.2 h₃).ne']

/-- Second step: move a point with height of sign `ε` to its apex. -/
theorem push_mem {ε : ℝ} (hε : |ε| = 1) {l : ℝ} (hl₀ : 0 ≤ l) (hl₁ : l ≤ 1) {x : ℝ × (V × ℝ)}
    (hx : x ∈ susp C) (h : 0 ≤ ε * x.2.2) :
    ((x.1, ((1 - l) • x.2.1, (1 - l) * x.2.2 + l * ε)) : ℝ × (V × ℝ)) ∈ susp C ∧
      -1 < ε * ((1 - l) * x.2.2 + l * ε) := by
  have h₁ : ε * ((1 - l) * x.2.2 + l * ε) = (1 - l) * (ε * x.2.2) + l := by
    linear_combination l * mul_self_of_abs hε
  have h₂ : 0 ≤ (1 - l) * (ε * x.2.2) := mul_nonneg (sub_nonneg.2 hl₁) h
  have h₃ : |x.2.2| = ε * x.2.2 := by rw [abs_eq_abs_mul hε, abs_of_nonneg h]
  have h₄ : |(1 - l) * x.2.2 + l * ε| = (1 - l) * |x.2.2| + l := by
    rw [abs_eq_abs_mul hε, h₁, abs_of_nonneg (add_nonneg h₂ hl₀), h₃]
  refine ⟨?_, by rw [h₁]; linarith⟩
  rcases hx with ⟨u, hu, hs, hv⟩ | ⟨hs, hv⟩
  · refine Or.inl ⟨u, hu, ?_, ?_⟩
    · show |(1 - l) * x.2.2 + l * ε| ≤ 1
      rw [h₄]
      have h₅ := mul_le_mul_of_nonneg_left hs (sub_nonneg.2 hl₁)
      linarith
    · show (1 - l) • x.2.1 = (1 - |(1 - l) * x.2.2 + l * ε|) • (u : V)
      rw [h₄, hv, smul_smul]
      congr 1
      ring
  · refine Or.inr ⟨?_, ?_⟩
    · show |(1 - l) * x.2.2 + l * ε| = 1
      rw [h₄, hs]
      ring
    · show (1 - l) • x.2.1 = 0
      rw [hv, smul_zero]

theorem contractibleSpace_cap {ε : ℝ} (hε : |ε| = 1) : ContractibleSpace ↥(cap C ε) := by
  have hεε := mul_self_of_abs hε
  have cx : Continuous fun x : ↥(cap C ε) => ((x : ↥(susp C)) : ℝ × (V × ℝ)) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  have cl : Continuous fun q : I × ↥(cap C ε) => (q.1 : ℝ) :=
    continuous_subtypeVal.comp continuous_fst
  have cq : Continuous fun q : I × ↥(cap C ε) => ((q.2 : ↥(susp C)) : ℝ × (V × ℝ)) :=
    cx.comp continuous_snd
  have hd : ∀ x : ↥(cap C ε), depth ε ((x : ↥(susp C)) : ℝ × (V × ℝ)) < 1 := fun x =>
    max_lt (by
      have h : -1 < ε * ((x : ↥(susp C)) : ℝ × (V × ℝ)).2.2 := x.2
      linarith) one_pos
  -- the first homotopy
  have c₁ : Continuous fun q : I × ↥(cap C ε) =>
      pull ε (q.1 : ℝ) ((q.2 : ↥(susp C)) : ℝ × (V × ℝ)) := by
    have cd := (depth_continuous (V := V) ε).comp cq
    exact (continuous_fst.comp cq).prodMk
      ((((continuous_const.sub ((continuous_const.sub cl).mul cd)).div (continuous_const.sub cd)
        fun q => (sub_pos.2 (hd q.2)).ne').smul
          (continuous_fst.comp (continuous_snd.comp cq))).prodMk
          ((continuous_snd.comp (continuous_snd.comp cq)).add (cl.mul (continuous_const.mul cd))))
  let P : I × ↥(cap C ε) → ↥(cap C ε) := fun q =>
    ⟨⟨pull ε (q.1 : ℝ) ((q.2 : ↥(susp C)) : ℝ × (V × ℝ)),
      (pull_mem hε q.1.2.1 q.1.2.2 (q.2 : ↥(susp C)).2 q.2.2).1⟩,
      (pull_mem hε q.1.2.1 q.1.2.2 (q.2 : ↥(susp C)).2 q.2.2).2⟩
  have cP : Continuous P := (c₁.subtype_mk _).subtype_mk _
  let r : C(↥(cap C ε), ↥(cap C ε)) :=
    ⟨fun x => P (1, x), cP.comp (continuous_const.prodMk continuous_id)⟩
  have hr : ∀ x : ↥(cap C ε), 0 ≤ ε * ((r x : ↥(susp C)) : ℝ × (V × ℝ)).2.2 := by
    intro x
    show 0 ≤ ε * (pull ε (1 : ℝ) ((x : ↥(susp C)) : ℝ × (V × ℝ))).2.2
    rw [pull_height hε, one_mul]
    have h := le_max_left (-(ε * ((x : ↥(susp C)) : ℝ × (V × ℝ)).2.2)) 0
    have h' : -(ε * ((x : ↥(susp C)) : ℝ × (V × ℝ)).2.2) ≤
      depth ε ((x : ↥(susp C)) : ℝ × (V × ℝ)) := h
    linarith
  have H₁ : (ContinuousMap.id ↥(cap C ε)).Homotopic r := Nonempty.intro {
    toFun := P
    continuous_toFun := cP
    map_zero_left := fun x => Subtype.ext (Subtype.ext (by
      show pull ε (0 : ℝ) ((x : ↥(susp C)) : ℝ × (V × ℝ)) = ((x : ↥(susp C)) : ℝ × (V × ℝ))
      unfold pull
      rw [sub_zero, one_mul, div_self (sub_pos.2 (hd x)).ne', one_smul, zero_mul, add_zero]))
    map_one_left := fun _ => rfl }
  -- the line of the apexes
  have ha : -1 < ε * ε := by
    rw [hεε]
    norm_num
  let a : ℝ → ↥(cap C ε) := fun t => ⟨⟨(t, (0, ε)), apex_mem_susp t hε⟩, ha⟩
  have ca : Continuous a :=
    ((continuous_id.prodMk continuous_const).subtype_mk _).subtype_mk _
  -- the second homotopy
  have cr : Continuous fun q : I × ↥(cap C ε) => ((r q.2 : ↥(susp C)) : ℝ × (V × ℝ)) :=
    cx.comp (r.continuous.comp continuous_snd)
  have c₂ : Continuous fun q : I × ↥(cap C ε) =>
      ((((r q.2 : ↥(susp C)) : ℝ × (V × ℝ)).1,
        ((1 - (q.1 : ℝ)) • ((r q.2 : ↥(susp C)) : ℝ × (V × ℝ)).2.1,
          (1 - (q.1 : ℝ)) * ((r q.2 : ↥(susp C)) : ℝ × (V × ℝ)).2.2 + (q.1 : ℝ) * ε)) :
            ℝ × (V × ℝ)) :=
    (continuous_fst.comp cr).prodMk (((continuous_const.sub cl).smul
      (continuous_fst.comp (continuous_snd.comp cr))).prodMk
        (((continuous_const.sub cl).mul (continuous_snd.comp (continuous_snd.comp cr))).add
          (cl.mul continuous_const)))
  let m : C(↥(cap C ε), ↥(cap C ε)) := ⟨fun x => a ((r x : ↥(susp C)) : ℝ × (V × ℝ)).1,
    ca.comp (continuous_fst.comp (cx.comp r.continuous))⟩
  have H₂ : r.Homotopic m := Nonempty.intro {
    toFun := fun q => ⟨⟨_, (push_mem hε q.1.2.1 q.1.2.2 (r q.2 : ↥(susp C)).2 (hr q.2)).1⟩,
      (push_mem hε q.1.2.1 q.1.2.2 (r q.2 : ↥(susp C)).2 (hr q.2)).2⟩
    continuous_toFun := (c₂.subtype_mk _).subtype_mk _
    map_zero_left := fun x => Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext (by
      show (1 - (0 : ℝ)) • ((r x : ↥(susp C)) : ℝ × (V × ℝ)).2.1 =
        ((r x : ↥(susp C)) : ℝ × (V × ℝ)).2.1
      rw [sub_zero, one_smul]) (by
      show (1 - (0 : ℝ)) * ((r x : ↥(susp C)) : ℝ × (V × ℝ)).2.2 + (0 : ℝ) * ε =
        ((r x : ↥(susp C)) : ℝ × (V × ℝ)).2.2
      rw [sub_zero, one_mul, zero_mul, add_zero]))))
    map_one_left := fun x => Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext (by
      show (1 - (1 : ℝ)) • ((r x : ↥(susp C)) : ℝ × (V × ℝ)).2.1 = 0
      rw [sub_self, zero_smul]) (by
      show (1 - (1 : ℝ)) * ((r x : ↥(susp C)) : ℝ × (V × ℝ)).2.2 + (1 : ℝ) * ε = ε
      rw [sub_self, zero_mul, zero_add, one_mul])))) }
  -- the third homotopy
  have H₃ : m.Homotopic (ContinuousMap.const ↥(cap C ε) (a 0)) := Nonempty.intro {
    toFun := fun q => a ((1 - (q.1 : ℝ)) * ((r q.2 : ↥(susp C)) : ℝ × (V × ℝ)).1)
    continuous_toFun := ca.comp ((continuous_const.sub cl).mul (continuous_fst.comp cr))
    map_zero_left := fun x => congrArg a
      (show (1 - (0 : ℝ)) * ((r x : ↥(susp C)) : ℝ × (V × ℝ)).1 =
        ((r x : ↥(susp C)) : ℝ × (V × ℝ)).1 by rw [sub_zero, one_mul])
    map_one_left := fun x => congrArg a
      (show (1 - (1 : ℝ)) * ((r x : ↥(susp C)) : ℝ × (V × ℝ)).1 = 0 by rw [sub_self, zero_mul]) }
  exact (contractible_iff_id_nullhomotopic _).2 ⟨a 0, (H₁.trans H₂).trans H₃⟩

/-! ## 4. The intersection -/

theorem middle_mem {q : ℝ × Metric.sphere (0 : V) 1} (hq : q ∈ C) {s : ℝ} (hs : |s| < 1) :
    ((q.1, ((1 - |s|) • (q.2 : V), s)) : ℝ × (V × ℝ)) ∈ susp C :=
  Or.inl ⟨q.2, hq, hs.le, rfl⟩

theorem isPathConnected_cap_inter (hC : IsPathConnected C) :
    IsPathConnected (cap C 1 ∩ cap C (-1)) := by
  haveI : PathConnectedSpace C := isPathConnected_iff_pathConnectedSpace.1 hC
  haveI : PathConnectedSpace (Set.Ioo (-1 : ℝ) 1) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Ioo (-1 : ℝ) 1).isPathConnected ⟨0, by norm_num, by norm_num⟩)
  have hs : ∀ s : Set.Ioo (-1 : ℝ) 1, |(s : ℝ)| < 1 := fun s => abs_lt.2 ⟨s.2.1, s.2.2⟩
  let f : C × Set.Ioo (-1 : ℝ) 1 → ↥(cap C 1 ∩ cap C (-1)) := fun p =>
    ⟨⟨_, middle_mem p.1.2 (hs p.2)⟩, mem_cap_inter.2 (hs p.2)⟩
  have c₁ : Continuous fun p : C × Set.Ioo (-1 : ℝ) 1 => (p.1 : ℝ × Metric.sphere (0 : V) 1) :=
    continuous_subtypeVal.comp continuous_fst
  have c₂ : Continuous fun p : C × Set.Ioo (-1 : ℝ) 1 => (p.2 : ℝ) :=
    continuous_subtypeVal.comp continuous_snd
  have cf : Continuous f := (((continuous_fst.comp c₁).prodMk
    (((continuous_const.sub (continuous_abs.comp c₂)).smul
      (continuous_subtypeVal.comp (continuous_snd.comp c₁))).prodMk c₂)).subtype_mk _).subtype_mk _
  refine isPathConnected_iff_pathConnectedSpace.2 (Function.Surjective.pathConnectedSpace
    (f := f) ?_ cf)
  intro x
  have hx := mem_cap_inter.1 x.2
  obtain ⟨u, hu, hv⟩ := exists_of_height_lt (x : ↥(susp C)).2 hx
  refine ⟨(⟨_, hu⟩, ⟨_, abs_lt.1 hx⟩), Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl)))⟩
  exact hv.symm

theorem isZero_homology_cap_inter {i : ℕ} (hC : IsZero (Homology i C)) :
    IsZero (Homology i ↥(cap C 1 ∩ cap C (-1))) := by
  have h₀ : |(0 : ℝ)| < 1 := by
    rw [abs_zero]
    exact one_pos
  have hx : ∀ x : ↥(cap C 1 ∩ cap C (-1)), |((x : ↥(susp C)) : ℝ × (V × ℝ)).2.2| < 1 := fun x =>
    mem_cap_inter.1 x.2
  -- the direction of a point
  have hb : ∀ x : ↥(cap C 1 ∩ cap C (-1)), ∃ u : Metric.sphere (0 : V) 1,
      (((x : ↥(susp C)) : ℝ × (V × ℝ)).1, u) ∈ C ∧
        (1 - |((x : ↥(susp C)) : ℝ × (V × ℝ)).2.2|)⁻¹ • ((x : ↥(susp C)) : ℝ × (V × ℝ)).2.1 =
          (u : V) := by
    intro x
    obtain ⟨u, hu, hv⟩ := exists_of_height_lt (x : ↥(susp C)).2 (hx x)
    refine ⟨u, hu, ?_⟩
    rw [hv]
    exact inv_smul_smul₀ (sub_pos.2 (hx x)).ne' (u : V)
  choose d hdC hd using hb
  have cx : Continuous fun x : ↥(cap C 1 ∩ cap C (-1)) => ((x : ↥(susp C)) : ℝ × (V × ℝ)) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  have cd : Continuous d := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
    have e : (Subtype.val ∘ d) = fun x : ↥(cap C 1 ∩ cap C (-1)) =>
        (1 - |((x : ↥(susp C)) : ℝ × (V × ℝ)).2.2|)⁻¹ • ((x : ↥(susp C)) : ℝ × (V × ℝ)).2.1 :=
      funext fun x => (hd x).symm
    have c₁ : Continuous fun x : ↥(cap C 1 ∩ cap C (-1)) =>
        1 - |((x : ↥(susp C)) : ℝ × (V × ℝ)).2.2| :=
      continuous_const.sub (continuous_abs.comp (continuous_snd.comp (continuous_snd.comp cx)))
    have c₂ : Continuous fun x : ↥(cap C 1 ∩ cap C (-1)) =>
        (1 - |((x : ↥(susp C)) : ℝ × (V × ℝ)).2.2|)⁻¹ :=
      c₁.inv₀ fun x => (sub_pos.2 (hx x)).ne'
    rw [e]
    exact c₂.smul (continuous_fst.comp (continuous_snd.comp cx))
  have hv : ∀ x : ↥(cap C 1 ∩ cap C (-1)), (1 - |((x : ↥(susp C)) : ℝ × (V × ℝ)).2.2|) • (d x : V) =
      ((x : ↥(susp C)) : ℝ × (V × ℝ)).2.1 := fun x => by
    rw [← hd x]
    exact smul_inv_smul₀ (sub_pos.2 (hx x)).ne' _
  let f : C(C, ↥(cap C 1 ∩ cap C (-1))) :=
    ⟨fun q => ⟨⟨_, middle_mem q.2 h₀⟩, mem_cap_inter.2 h₀⟩,
      (((continuous_fst.comp continuous_subtypeVal).prodMk ((continuous_const.smul
        (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal))).prodMk
          continuous_const)).subtype_mk _).subtype_mk _⟩
  let g : C(↥(cap C 1 ∩ cap C (-1)), C) :=
    ⟨fun x => ⟨(((x : ↥(susp C)) : ℝ × (V × ℝ)).1, d x), hdC x⟩,
      ((continuous_fst.comp cx).prodMk cd).subtype_mk _⟩
  have H₁ : (g.comp f).Homotopic (ContinuousMap.id C) := by
    refine homotopic_of_eq (ContinuousMap.ext fun q => Subtype.ext (Prod.ext rfl (Subtype.ext ?_)))
    refine (hd (f q)).symm.trans ?_
    show (1 - |(0 : ℝ)|)⁻¹ • ((1 - |(0 : ℝ)|) • ((q : ℝ × Metric.sphere (0 : V) 1).2 : V)) =
      ((q : ℝ × Metric.sphere (0 : V) 1).2 : V)
    exact inv_smul_smul₀ (sub_pos.2 h₀).ne' _
  have hs : ∀ (l : I) (x : ↥(cap C 1 ∩ cap C (-1))),
      |(l : ℝ) * ((x : ↥(susp C)) : ℝ × (V × ℝ)).2.2| < 1 := fun l x => by
    rw [abs_mul, abs_of_nonneg l.2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) l.2.2).trans_lt (hx x)
  have H₂ : (f.comp g).Homotopic (ContinuousMap.id ↥(cap C 1 ∩ cap C (-1))) := by
    have cl : Continuous fun q : I × ↥(cap C 1 ∩ cap C (-1)) =>
        (q.1 : ℝ) * ((q.2 : ↥(susp C)) : ℝ × (V × ℝ)).2.2 :=
      (continuous_subtypeVal.comp continuous_fst).mul
        (continuous_snd.comp (continuous_snd.comp (cx.comp continuous_snd)))
    exact Nonempty.intro {
      toFun := fun q => ⟨⟨_, middle_mem (hdC q.2) (hs q.1 q.2)⟩, mem_cap_inter.2 (hs q.1 q.2)⟩
      continuous_toFun := (((continuous_fst.comp (cx.comp continuous_snd)).prodMk
        (((continuous_const.sub (continuous_abs.comp cl)).smul (continuous_subtypeVal.comp
          (cd.comp continuous_snd))).prodMk cl)).subtype_mk _).subtype_mk _
      map_zero_left := fun x => Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext (by
        show (1 - |(0 : ℝ) * ((x : ↥(susp C)) : ℝ × (V × ℝ)).2.2|) • (d x : V) =
          (1 - |(0 : ℝ)|) • (d x : V)
        rw [zero_mul]) (zero_mul _))))
      map_one_left := fun x => Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext (by
        show (1 - |(1 : ℝ) * ((x : ↥(susp C)) : ℝ × (V × ℝ)).2.2|) • (d x : V) =
          ((x : ↥(susp C)) : ℝ × (V × ℝ)).2.1
        rw [one_mul, hv]) (one_mul _)))) }
  haveI := isIso_homologyMap_of_homotopic i g f H₂ H₁
  exact hC.of_iso (asIso (homologyMap i g))

/-! ## 5. The two theorems -/

theorem simplyConnectedSpace_susp (hC : IsPathConnected C) : SimplyConnectedSpace ↥(susp C) := by
  have h₁ : |(1 : ℝ)| = 1 := abs_one
  have h₂ : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  haveI := contractibleSpace_cap (C := C) h₁
  haveI := contractibleSpace_cap (C := C) h₂
  exact simplyConnectedSpace_of_union (isOpen_cap 1) (isOpen_cap (-1)) cap_union
    (isPathConnected_cap_inter hC) (inferInstance : SimplyConnectedSpace ↥(cap C 1))
    (inferInstance : SimplyConnectedSpace ↥(cap C (-1)))

theorem isZero_homology_susp (hC : IsPathConnected C) (h : ∀ i : ℕ, 1 ≤ i → IsZero (Homology i C))
    {i : ℕ} (hi : 1 ≤ i) : IsZero (Homology i ↥(susp C)) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · haveI := simplyConnectedSpace_susp hC
    exact isZero_homology_one fun e p => SimplyConnectedSpace.paths_homotopic p (Path.refl e)
  · have h₁ : |(1 : ℝ)| = 1 := abs_one
    have h₂ : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
    haveI := contractibleSpace_cap (C := C) h₁
    haveI := contractibleSpace_cap (C := C) h₂
    have hU := isZero_homology_union j (isOpen_cap (C := C) 1) (isOpen_cap (-1))
      (isZero_homology_of_contractible hi) (isZero_homology_of_contractible hi)
      (isZero_homology_cap_inter (h j hj))
    haveI := isIso_homologyMap_val (j + 1) (cap_union (C := C))
    exact hU.of_iso (asIso (homologyMap (j + 1) (⟨Subtype.val, continuous_subtypeVal⟩ :
      C(↥(cap C 1 ∪ cap C (-1)), ↥(susp C))))).symm

end

end AsphericalHopfQuestion.Aspherical
