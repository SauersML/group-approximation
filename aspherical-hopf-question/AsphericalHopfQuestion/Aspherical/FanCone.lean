/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.ConicalDef
public import AsphericalHopfQuestion.Aspherical.SphereStatement

/-!
# The conical neighbourhood of a full subcomplex

Let `S` be a complete fan with a pair of rays for every vertex of the graph `G`, and `φ` a linear
function on the space of the fan with opposite values on the two rays of each pair in `V₁`.  Inside
the kernel of `φ` lies a copy of the complex of `V₁`: the points with sum one whose coordinates are
equal on the two rays of every pair in `V₁`, and zero elsewhere.

For the coordinates `x` of a point let `corePart x` be the smaller coordinate of each pair in `V₁`,
on both rays of the pair.  The rest `x - corePart x` is not negative.  Both parts lie in the kernel
of `φ`.  Multiply the rest by a number `c ≥ 0` (`dilate`).  The support does not grow, so the new
point belongs to the fan, and its `corePart` is the same.  This is the action that makes the space
`CoreNbhd` of all points in the kernel with `∑ corePart x = 1` conical (`isConical_radius`).  The
core is the copy of the complex.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology
open scoped NNReal

noncomputable section

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I) (V₁ : Set V)

/-! ## 1. The part of a point in the core -/

/-- The smaller one of the two coordinates of the pair of `y`. -/
def pairMin (x : S.U → ℝ) (y : V) : ℝ := min (x (S.ι (y, true))) (x (S.ι (y, false)))

open scoped Classical in
/-- The smaller coordinate of each pair in `V₁`, on both rays of the pair; zero elsewhere. -/
def corePart (x : S.U → ℝ) : S.U → ℝ :=
  Function.extend S.ι (fun e ↦ if e.1 ∈ V₁ then S.pairMin x e.1 else 0) 0

variable {V₁} in
theorem corePart_in (x : S.U → ℝ) {y : V} (hy : y ∈ V₁) (b : Bool) :
    S.corePart V₁ x (S.ι (y, b)) = S.pairMin x y :=
  (S.ι.injective.extend_apply _ _ (y, b)).trans (if_pos hy)

variable {V₁} in
theorem corePart_out (x : S.U → ℝ) {y : V} (hy : y ∉ V₁) (b : Bool) :
    S.corePart V₁ x (S.ι (y, b)) = 0 :=
  (S.ι.injective.extend_apply _ _ (y, b)).trans (if_neg hy)

theorem corePart_else (x : S.U → ℝ) {u : S.U} (h : ∀ e, S.ι e ≠ u) : S.corePart V₁ x u = 0 :=
  Function.extend_apply' _ _ _ fun ⟨e, he⟩ ↦ h e he

/-- A coordinate belongs to a pair in `V₁`, or it is always zero in the core. -/
theorem corePart_cases (u : S.U) :
    (∃ y ∈ V₁, ∃ b, S.ι (y, b) = u) ∨ ∀ x, S.corePart V₁ x u = 0 := by
  by_cases h : ∃ e, S.ι e = u
  · obtain ⟨⟨y, b⟩, rfl⟩ := h
    by_cases hy : y ∈ V₁
    · exact Or.inl ⟨y, hy, b, rfl⟩
    · exact Or.inr fun x ↦ S.corePart_out x hy b
  · exact Or.inr fun x ↦ S.corePart_else V₁ x fun e he ↦ h ⟨e, he⟩

theorem pairMin_le (x : S.U → ℝ) (y : V) (b : Bool) : S.pairMin x y ≤ x (S.ι (y, b)) := by
  cases b
  · exact min_le_right _ _
  · exact min_le_left _ _

variable {S} in
theorem corePart_nonneg {x : S.U → ℝ} (hx : ∀ u, 0 ≤ x u) (u : S.U) : 0 ≤ S.corePart V₁ x u := by
  rcases S.corePart_cases V₁ u with ⟨y, hy, b, rfl⟩ | h
  · rw [S.corePart_in x hy]
    exact le_min (hx _) (hx _)
  · exact (h x).ge

variable {S} in
theorem corePart_le {x : S.U → ℝ} (hx : ∀ u, 0 ≤ x u) (u : S.U) : S.corePart V₁ x u ≤ x u := by
  rcases S.corePart_cases V₁ u with ⟨y, hy, b, rfl⟩ | h
  · rw [S.corePart_in x hy]
    exact S.pairMin_le x y b
  · rw [h x]
    exact hx u

theorem continuous_corePart : Continuous (S.corePart V₁) := by
  refine continuous_pi fun u ↦ ?_
  rcases S.corePart_cases V₁ u with ⟨y, hy, b, rfl⟩ | h
  · have h1 : Continuous fun x : S.U → ℝ ↦ min (x (S.ι (y, true))) (x (S.ι (y, false))) :=
      (continuous_apply _).min (continuous_apply _)
    exact h1.congr fun x ↦ (S.corePart_in x hy b).symm
  · have h1 : Continuous fun _ : S.U → ℝ ↦ (0 : ℝ) := continuous_const
    exact h1.congr fun x ↦ (h x).symm

theorem corePart_smul {t : ℝ} (ht : 0 ≤ t) (x : S.U → ℝ) :
    S.corePart V₁ (t • x) = t • S.corePart V₁ x := by
  funext u
  rcases S.corePart_cases V₁ u with ⟨y, hy, b, rfl⟩ | h
  · rw [Pi.smul_apply, S.corePart_in _ hy, S.corePart_in _ hy]
    exact (mul_min_of_nonneg _ _ ht).symm
  · rw [Pi.smul_apply, h, h, smul_zero]

/-! ## 2. Multiplying the rest -/

/-- Multiply the part outside of the core by `c`. -/
def dilate (c : ℝ) (x : S.U → ℝ) : S.U → ℝ :=
  fun u ↦ S.corePart V₁ x u + c * (x u - S.corePart V₁ x u)

theorem corePart_dilate {c : ℝ} (hc : 0 ≤ c) (x : S.U → ℝ) :
    S.corePart V₁ (S.dilate V₁ c x) = S.corePart V₁ x := by
  funext u
  rcases S.corePart_cases V₁ u with ⟨y, hy, b, rfl⟩ | h
  · have e : ∀ b, S.dilate V₁ c x (S.ι (y, b)) =
        S.pairMin x y + c * (x (S.ι (y, b)) - S.pairMin x y) := by
      intro b
      unfold dilate
      rw [S.corePart_in x hy]
    rw [S.corePart_in _ hy, S.corePart_in _ hy]
    change min (S.dilate V₁ c x (S.ι (y, true))) (S.dilate V₁ c x (S.ι (y, false))) = S.pairMin x y
    rw [e, e]
    rcases le_total (x (S.ι (y, true))) (x (S.ι (y, false))) with h | h
    · have hm : S.pairMin x y = x (S.ι (y, true)) := min_eq_left h
      rw [hm, sub_self, mul_zero, add_zero]
      exact min_eq_left (le_add_of_nonneg_right (mul_nonneg hc (sub_nonneg.2 h)))
    · have hm : S.pairMin x y = x (S.ι (y, false)) := min_eq_right h
      rw [hm, sub_self, mul_zero, add_zero]
      exact min_eq_right (le_add_of_nonneg_right (mul_nonneg hc (sub_nonneg.2 h)))
  · rw [h, h]

theorem dilate_dilate (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (x : S.U → ℝ) :
    S.dilate V₁ a (S.dilate V₁ b x) = S.dilate V₁ (a * b) x := by
  funext u
  change S.corePart V₁ (S.dilate V₁ b x) u +
    a * (S.dilate V₁ b x u - S.corePart V₁ (S.dilate V₁ b x) u) = _
  rw [S.corePart_dilate V₁ hb]
  unfold dilate
  ring

theorem dilate_one (x : S.U → ℝ) : S.dilate V₁ 1 x = x := by
  funext u
  unfold dilate
  ring

variable {S} in
theorem dilate_mem {x : S.U → ℝ} (hx : x ∈ CliqueCone S.H) {c : ℝ} (hc : 0 ≤ c) :
    S.dilate V₁ c x ∈ CliqueCone S.H := by
  have key : ∀ u, x u = 0 → S.dilate V₁ c x u = 0 := fun u hu ↦ by
    have h1 : S.corePart V₁ x u = 0 :=
      le_antisymm ((corePart_le V₁ hx.1 u).trans hu.le) (corePart_nonneg V₁ hx.1 u)
    unfold dilate
    rw [h1, hu, sub_zero, mul_zero, add_zero]
  exact ⟨fun u ↦ add_nonneg (corePart_nonneg V₁ hx.1 u)
    (mul_nonneg hc (sub_nonneg.2 (corePart_le V₁ hx.1 u))),
    fun v w hne hadj ↦ (hx.2 v w hne hadj).imp (key v) (key w)⟩

/-- The point of the space of the fan moves on a line. -/
theorem toFan_dilate (c : ℝ) (x : S.U → ℝ) : S.toFan (S.dilate V₁ c x) =
    S.toFan (S.corePart V₁ x) + c • (S.toFan x - S.toFan (S.corePart V₁ x)) := by
  unfold toFan
  rw [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  unfold dilate
  rw [add_smul, mul_smul, sub_smul]

variable {V₁} in
/-- The core lies in the kernel of `φ`. -/
theorem apply_toFan_corePart [Fintype V] {φ : (I → ℝ) →ₗ[ℝ] ℝ}
    (hφ : ∀ y ∈ V₁, φ (S.w (S.ι (y, true))) + φ (S.w (S.ι (y, false))) = 0) (x : S.U → ℝ) :
    φ (S.toFan (S.corePart V₁ x)) = 0 := by
  unfold toFan
  rw [map_sum]
  have h0 : ∀ u ∉ range S.ι, φ (S.corePart V₁ x u • S.w u) = 0 := fun u hu ↦ by
    rw [S.corePart_else V₁ x fun e he ↦ hu ⟨e, he⟩, zero_smul, map_zero]
  have h1 : ∑ e : V × Bool, φ (S.corePart V₁ x (S.ι e) • S.w (S.ι e)) =
      ∑ u, φ (S.corePart V₁ x u • S.w u) :=
    Fintype.sum_of_injective S.ι S.ι.injective _ _ h0 fun _ ↦ rfl
  rw [← h1, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rw [Fintype.sum_bool, map_smul, map_smul]
  by_cases hy : y ∈ V₁
  · rw [S.corePart_in x hy, S.corePart_in x hy, ← smul_add, hφ y hy, smul_zero]
  · rw [S.corePart_out x hy, S.corePart_out x hy, zero_smul, zero_smul, add_zero]

/-! ## 3. The conical space -/

variable (φ : (I → ℝ) →ₗ[ℝ] ℝ)

/-- **The neighbourhood of the core** in the kernel of `φ`, one point on every ray. -/
abbrev CoreNbhd : Type :=
  {x : S.U → ℝ // x ∈ CliqueCone S.H ∧ φ (S.toFan x) = 0 ∧ φ (S.toFan (S.corePart V₁ x)) = 0 ∧
    ∑ u, S.corePart V₁ x u = 1}

theorem dilate_mem_nbhd (x : S.CoreNbhd V₁ φ) (c : ℝ≥0) :
    S.dilate V₁ c x.1 ∈ CliqueCone S.H ∧ φ (S.toFan (S.dilate V₁ c x.1)) = 0 ∧
      φ (S.toFan (S.corePart V₁ (S.dilate V₁ c x.1))) = 0 ∧
        ∑ u, S.corePart V₁ (S.dilate V₁ c x.1) u = 1 := by
  rw [S.corePart_dilate V₁ c.coe_nonneg]
  refine ⟨dilate_mem V₁ x.2.1 c.coe_nonneg, ?_, x.2.2.2.1, x.2.2.2.2⟩
  rw [S.toFan_dilate, map_add, map_smul, map_sub, x.2.2.1, x.2.2.2.1, sub_zero, smul_zero, add_zero]

/-- The action of `[0, ∞)`. -/
instance : MulAction ℝ≥0 (S.CoreNbhd V₁ φ) where
  smul c x := ⟨S.dilate V₁ c x.1, S.dilate_mem_nbhd V₁ φ x c⟩
  one_smul x := Subtype.ext
    ((congrArg (fun c ↦ S.dilate V₁ c x.1) NNReal.coe_one).trans (S.dilate_one V₁ x.1))
  mul_smul a b x := Subtype.ext
    ((congrArg (fun c ↦ S.dilate V₁ c x.1) (NNReal.coe_mul a b)).trans
      (S.dilate_dilate V₁ a b.coe_nonneg x.1).symm)

theorem smul_val (c : ℝ≥0) (x : S.CoreNbhd V₁ φ) : (c • x).1 = S.dilate V₁ c x.1 := rfl

/-- The distance from the core: the sum of the coordinates of the rest. -/
def radius (x : S.CoreNbhd V₁ φ) : ℝ≥0 :=
  ⟨∑ u, (x.1 u - S.corePart V₁ x.1 u), Finset.sum_nonneg fun u _ ↦
    sub_nonneg.2 (corePart_le V₁ x.2.1.1 u)⟩

theorem coe_radius (x : S.CoreNbhd V₁ φ) :
    (S.radius V₁ φ x : ℝ) = ∑ u, (x.1 u - S.corePart V₁ x.1 u) := rfl

/-- On the core the point is its own core part. -/
theorem corePart_eq_of_radius {x : S.CoreNbhd V₁ φ} (h : S.radius V₁ φ x = 0) :
    S.corePart V₁ x.1 = x.1 := by
  have h1 : ∑ u, (x.1 u - S.corePart V₁ x.1 u) = 0 :=
    (S.coe_radius V₁ φ x).symm.trans ((congrArg NNReal.toReal h).trans NNReal.coe_zero)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
    sub_nonneg.2 (corePart_le V₁ x.2.1.1 u)).1 h1
  exact funext fun u ↦ (sub_eq_zero.1 (h2 u (Finset.mem_univ u))).symm

theorem continuous_fan : Continuous S.toFan :=
  continuous_finsetSum _ fun v _ ↦ (continuous_apply v).smul continuous_const

theorem isClosed_coreNbhd [Fintype I] : IsClosed {x : S.U → ℝ | x ∈ CliqueCone S.H ∧
    φ (S.toFan x) = 0 ∧ φ (S.toFan (S.corePart V₁ x)) = 0 ∧ ∑ u, S.corePart V₁ x u = 1} := by
  have h1 : IsClosed (CliqueCone S.H) := by
    have e : CliqueCone S.H = (⋂ v, {x : S.U → ℝ | 0 ≤ x v}) ∩
        ⋂ (v) (w) (_ : v ≠ w) (_ : ¬ S.H.Adj v w), {x : S.U → ℝ | x v = 0 ∨ x w = 0} := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨mem_iInter.2 h1, ?_⟩
        simp only [mem_iInter]
        exact h2
      · rintro ⟨h1, h2⟩
        simp only [mem_iInter] at h2
        exact ⟨fun v ↦ mem_iInter.1 h1 v, h2⟩
    rw [e]
    refine (isClosed_iInter fun v ↦ isClosed_le continuous_const (continuous_apply v)).inter ?_
    exact isClosed_iInter fun v ↦ isClosed_iInter fun w ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ (isClosed_eq (continuous_apply v) continuous_const).union
        (isClosed_eq (continuous_apply w) continuous_const)
  have h2 : Continuous fun x : S.U → ℝ ↦ φ (S.toFan x) :=
    φ.continuous_of_finiteDimensional.comp S.continuous_fan
  exact h1.inter ((isClosed_eq h2 continuous_const).inter
    ((isClosed_eq (h2.comp (S.continuous_corePart V₁)) continuous_const).inter
      (isClosed_eq (continuous_finsetSum _ fun u _ ↦ (continuous_apply u).comp
        (S.continuous_corePart V₁)) continuous_const)))

theorem continuous_radius : Continuous (S.radius V₁ φ) := by
  have h : Continuous fun x : S.CoreNbhd V₁ φ ↦ ∑ u, (x.1 u - S.corePart V₁ x.1 u) :=
    continuous_finsetSum _ fun u _ ↦ ((continuous_apply u).comp continuous_subtypeVal).sub
      ((continuous_apply u).comp ((S.continuous_corePart V₁).comp continuous_subtypeVal))
  exact h.nnRealMk fun x ↦ Finset.sum_nonneg fun u _ ↦
    sub_nonneg.2 (corePart_le V₁ x.2.1.1 u)

/-- **The neighbourhood of the core is conical.** -/
theorem isConical_radius [Fintype I] : IsConical (S.radius V₁ φ) where
  continuous_act := by
    have h1 : Continuous fun q : ℝ≥0 × S.CoreNbhd V₁ φ ↦ q.2.1 :=
      continuous_subtypeVal.comp continuous_snd
    have h2 : Continuous fun q : ℝ≥0 × S.CoreNbhd V₁ φ ↦ S.corePart V₁ q.2.1 :=
      (S.continuous_corePart V₁).comp h1
    have h3 : Continuous fun q : ℝ≥0 × S.CoreNbhd V₁ φ ↦ S.dilate V₁ q.1 q.2.1 :=
      continuous_pi fun u ↦ ((continuous_apply u).comp h2).add
        ((NNReal.continuous_coe.comp continuous_fst).mul
          (((continuous_apply u).comp h1).sub ((continuous_apply u).comp h2)))
    exact h3.subtype_mk _
  continuous := S.continuous_radius V₁ φ
  smul c x := by
    have h1 : ∑ u, (S.dilate V₁ c x.1 u - S.corePart V₁ (S.dilate V₁ c x.1) u) =
        c * ∑ u, (x.1 u - S.corePart V₁ x.1 u) := by
      rw [S.corePart_dilate V₁ c.coe_nonneg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ add_sub_cancel_left _ _
    refine NNReal.eq (h1.trans ?_)
    rw [NNReal.coe_mul, S.coe_radius]
  fixed c x h := Subtype.ext (funext fun u ↦ by
    change S.corePart V₁ x.1 u + c * (x.1 u - S.corePart V₁ x.1 u) = x.1 u
    rw [S.corePart_eq_of_radius V₁ φ h, sub_self, mul_zero, add_zero])
  compact s := by
    have h1 : IsClosedEmbedding (Subtype.val : S.CoreNbhd V₁ φ → S.U → ℝ) :=
      (S.isClosed_coreNbhd V₁ φ).isClosedEmbedding_subtypeVal
    have h2 : IsCompact ((Subtype.val : S.CoreNbhd V₁ φ → S.U → ℝ) ⁻¹'
        Icc 0 fun _ ↦ 1 + (s : ℝ)) := h1.isCompact_preimage isCompact_Icc
    refine h2.of_isClosed_subset (isClosed_le (S.continuous_radius V₁ φ) continuous_const)
      fun x hx ↦ ⟨x.2.1.1, fun u ↦ ?_⟩
    have h3 : (S.radius V₁ φ x : ℝ) ≤ s := NNReal.coe_le_coe.2 hx
    rw [S.coe_radius, Finset.sum_sub_distrib, x.2.2.2.2] at h3
    have h4 : x.1 u ≤ ∑ v, x.1 v :=
      Finset.single_le_sum (f := x.1) (fun v _ ↦ x.2.1.1 v) (Finset.mem_univ u)
    change x.1 u ≤ 1 + (s : ℝ)
    linarith

end Sphere

end

end AsphericalHopfQuestion.Aspherical
