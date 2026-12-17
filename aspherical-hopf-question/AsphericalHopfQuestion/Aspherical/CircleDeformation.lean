/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.CircleComplement
public import AsphericalHopfQuestion.Aspherical.PathsOver

/-!
# The complement of a twisted complex over the circle

Let `S` be the unit sphere of a finite dimensional space `V` and `K ⊆ Circle × S` closed.  Suppose
that `K` is homotopy equivalent, over the circle, to the complex of a presentation: words in `x` and
`y_s` whose Fox derivatives by the `y_s` form an invertible matrix, with `x` going once around the
circle.

**Theorem** (`isZero_homology_compl_complex_circle`).  The infinite cyclic covering of
`Circle × S ∖ K` has no homology in positive degrees, wherever `K` lies.  Nothing is said about
degree zero, that is, about the components of the covering.

**Theorem** (`compl_complex_circle`).  If `K` lies in codimension two, then this covering is also
simply connected.

So in codimension two the complement of `K` has the homotopy groups of a circle.  An example is the
complex of `knotWord`, which is not homotopy equivalent to a circle (not proved here).  No duality
theorem is used.

The proof.  By `isCircleLike_complex` the cylinder `K × [-1, 1] → suspension K` can be changed, as a
family of paths over the circle, to a family that depends on the point of the circle only.  This
gives a deformation of the double mapping cylinder `suspension K` into the circle of its upper
apexes, and `CircleComplement.lean` applies.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory CategoryTheory.Limits Topology
open AsphericalHopfQuestion.Construction
open AsphericalHopfQuestion.Aspherical.PathsOver
open scoped unitInterval

noncomputable section

/-! ## 1. Turning a path over the circle -/

section Turn

variable {M : Type} [TopologicalSpace M] {a b : C(Circle, M)}

theorem run_zero (q : PathsOver a b) : run q 0 = a (proj a b q) := q.2.1

theorem run_one (q : PathsOver a b) : run q 1 = b (proj a b q) := q.2.2

end Turn

/-! ## 2. The double mapping cylinder as a family of paths -/

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The circle of the lower apexes. -/
def lowerApex (K : Set (Circle × Metric.sphere (0 : V) 1)) : C(Circle, suspension K) :=
  ⟨fun z => ⟨(z, ((0 : V), (-1 : ℝ))), Or.inr (Or.inr rfl)⟩,
    (continuous_id.prodMk continuous_const).subtype_mk fun _ => Or.inr (Or.inr rfl)⟩

/-- The circle of the upper apexes. -/
def upperApex (K : Set (Circle × Metric.sphere (0 : V) 1)) : C(Circle, suspension K) :=
  ⟨fun z => ⟨(z, ((0 : V), (1 : ℝ))), Or.inl (Or.inr rfl)⟩,
    (continuous_id.prodMk continuous_const).subtype_mk fun _ => Or.inl (Or.inr rfl)⟩

/-- The projection of `K` to the circle. -/
def toCircle (K : Set (Circle × Metric.sphere (0 : V) 1)) : C(K, Circle) :=
  ⟨fun k => (k : Circle × Metric.sphere (0 : V) 1).1, continuous_fst.comp continuous_subtypeVal⟩

theorem coneCylinder_mem {K : Set (Circle × Metric.sphere (0 : V) 1)} (x : K × I) :
    (((x.1 : Circle × Metric.sphere (0 : V) 1).1, coneMap (0 : V)
      (((x.1 : Circle × Metric.sphere (0 : V) 1).2 : V), 2 * (x.2 : ℝ) - 1)) :
        Circle × (V × ℝ)) ∈ suspension K := by
  have h : 2 * (x.2 : ℝ) - 1 ∈ arm 1 ∪ arm (-1) := by
    have h₀ : (0 : ℝ) ≤ (x.2 : ℝ) := x.2.2.1
    have h₁ : (x.2 : ℝ) ≤ 1 := x.2.2.2
    have h₂ : -1 ≤ 2 * (x.2 : ℝ) - 1 := by linarith
    have h₃ : 2 * (x.2 : ℝ) - 1 ≤ 1 := by linarith
    rw [arm_union]
    exact abs_le.2 ⟨h₂, h₃⟩
  exact h.imp (fun h => Or.inl ⟨(x.1, 2 * (x.2 : ℝ) - 1), ⟨x.1.2, h⟩, rfl⟩)
    fun h => Or.inl ⟨(x.1, 2 * (x.2 : ℝ) - 1), ⟨x.1.2, h⟩, rfl⟩

/-- The cylinder over `K`, with heights `2 t - 1`. -/
def coneCylinder (K : Set (Circle × Metric.sphere (0 : V) 1)) : C(K × I, suspension K) where
  toFun x := ⟨_, coneCylinder_mem x⟩
  continuous_toFun := by
    have cv : Continuous fun x : K × I => (x.1 : Circle × Metric.sphere (0 : V) 1) :=
      continuous_subtypeVal.comp continuous_fst
    have ct : Continuous fun x : K × I => 2 * (x.2 : ℝ) - 1 :=
      (continuous_const.mul (continuous_subtypeVal.comp continuous_snd)).sub continuous_const
    exact ((continuous_fst.comp cv).prodMk ((continuous_coneMap 0).comp
      ((continuous_subtypeVal.comp (continuous_snd.comp cv)).prodMk ct))).subtype_mk
        coneCylinder_mem

theorem coneCylinder_zero (K : Set (Circle × Metric.sphere (0 : V) 1)) (k : K) :
    coneCylinder K (k, 0) = lowerApex K (toCircle K k) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  have e : 2 * ((0 : I) : ℝ) - 1 = -1 := by
    show 2 * (0 : ℝ) - 1 = -1
    norm_num
  show coneMap (0 : V) (((k : Circle × Metric.sphere (0 : V) 1).2 : V), 2 * ((0 : I) : ℝ) - 1) =
    (0, -1)
  rw [e]
  exact coneMap_of_height_one 0 _ (by rw [abs_neg, abs_one])

theorem coneCylinder_one (K : Set (Circle × Metric.sphere (0 : V) 1)) (k : K) :
    coneCylinder K (k, 1) = upperApex K (toCircle K k) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  have e : 2 * ((1 : I) : ℝ) - 1 = 1 := by
    show 2 * (1 : ℝ) - 1 = 1
    norm_num
  show coneMap (0 : V) (((k : Circle × Metric.sphere (0 : V) 1).2 : V), 2 * ((1 : I) : ℝ) - 1) =
    (0, 1)
  rw [e]
  exact coneMap_of_height_one 0 _ abs_one

/-! ## 3. The deformation -/

/-- The cylinder over `K` and the two circles of apexes, each times the interval. -/
abbrev Pieces (K : Set (Circle × Metric.sphere (0 : V) 1)) : Type :=
  (I × (K × I)) ⊕ ((I × Circle) ⊕ (I × Circle))

/-- The pieces cover the double mapping cylinder, times the interval. -/
def piecesMap (K : Set (Circle × Metric.sphere (0 : V) 1)) : C(Pieces K, I × suspension K) :=
  ⟨Sum.elim (fun x => (x.1, coneCylinder K x.2))
    (Sum.elim (fun x => (x.1, lowerApex K x.2)) fun x => (x.1, upperApex K x.2)),
    (continuous_fst.prodMk ((coneCylinder K).continuous.comp continuous_snd)).sumElim
      ((continuous_fst.prodMk ((lowerApex K).continuous.comp continuous_snd)).sumElim
        (continuous_fst.prodMk ((upperApex K).continuous.comp continuous_snd)))⟩

section Moving

variable {K : Set (Circle × Metric.sphere (0 : V) 1)}
  (G : C(Circle, PathsOver (lowerApex K) (upperApex K)))
  (Ψ : C(I × K, PathsOver (lowerApex K) (upperApex K)))

/-- First the paths over `K` move by `Ψ`, then all points move up along the paths of `G`. -/
def moveFun : Pieces K → suspension K :=
  Sum.elim (fun x => run (Ψ (clamp (2 * (x.1 : ℝ)), x.2.1))
      (clamp (max (x.2.2 : ℝ) (2 * (x.1 : ℝ) - 1))))
    (Sum.elim (fun x => run (G x.2) (clamp (2 * (x.1 : ℝ) - 1))) fun x => upperApex K x.2)

theorem continuous_moveFun : Continuous (moveFun G Ψ) := by
  have c₁ : Continuous fun x : I × (K × I) => 2 * (x.1 : ℝ) :=
    continuous_const.mul (continuous_subtypeVal.comp continuous_fst)
  have c₂ : Continuous fun x : I × Circle => 2 * (x.1 : ℝ) - 1 :=
    (continuous_const.mul (continuous_subtypeVal.comp continuous_fst)).sub continuous_const
  have a₀ : Continuous fun x : I × (K × I) => 2 * (x.1 : ℝ) - 1 := c₁.sub continuous_const
  have a₁ : Continuous fun x : I × (K × I) => max (x.2.2 : ℝ) (2 * (x.1 : ℝ) - 1) :=
    (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)).max a₀
  have a₂ : Continuous fun x : I × (K × I) => Ψ (clamp (2 * (x.1 : ℝ)), x.2.1) :=
    Ψ.continuous.comp ((clamp.continuous.comp c₁).prodMk (continuous_fst.comp continuous_snd))
  have c₃ : Continuous fun x : I × (K × I) => run (Ψ (clamp (2 * (x.1 : ℝ)), x.2.1))
      (clamp (max (x.2.2 : ℝ) (2 * (x.1 : ℝ) - 1))) :=
    continuous_run.comp (a₂.prodMk (clamp.continuous.comp a₁))
  have c₄ : Continuous fun x : I × Circle => run (G x.2) (clamp (2 * (x.1 : ℝ) - 1)) :=
    continuous_run.comp ((G.continuous.comp continuous_snd).prodMk (clamp.continuous.comp c₂))
  exact c₃.sumElim (c₄.sumElim ((upperApex K).continuous.comp continuous_snd))

/-- The motion, on the pieces. -/
def moveMap : C(Pieces K, suspension K) := ⟨moveFun G Ψ, continuous_moveFun G Ψ⟩

/-- A point of the pieces lies inside of the cylinder, or it is a lower or an upper apex. -/
theorem cases_pieces (hG : ∀ z, proj (lowerApex K) (upperApex K) (G z) = z)
    (hΨ₁ : ∀ k, Ψ (1, k) = G (toCircle K k))
    (hΨ : ∀ u k, proj (lowerApex K) (upperApex K) (Ψ (u, k)) = toCircle K k) (z : Pieces K) :
    (∃ (u : I) (k : K) (s : I), z = Sum.inl (u, (k, s)) ∧ 0 < (s : ℝ) ∧ (s : ℝ) < 1) ∨
      (∃ (u : I) (c : Circle), piecesMap K z = (u, lowerApex K c) ∧
        moveMap G Ψ z = run (G c) (clamp (2 * (u : ℝ) - 1))) ∨
      ∃ (u : I) (c : Circle), piecesMap K z = (u, upperApex K c) ∧
        moveMap G Ψ z = upperApex K c := by
  revert z
  rintro (⟨u, k, s⟩ | ⟨u, c⟩ | ⟨u, c⟩)
  · rcases s.2.1.eq_or_lt with h₀ | h₀
    · obtain rfl : s = 0 := Subtype.ext h₀.symm
      refine Or.inr (Or.inl ⟨u, toCircle K k, Prod.ext rfl (coneCylinder_zero K k), ?_⟩)
      show run (Ψ (clamp (2 * (u : ℝ)), k)) (clamp (max ((0 : I) : ℝ) (2 * (u : ℝ) - 1))) =
        run (G (toCircle K k)) (clamp (2 * (u : ℝ) - 1))
      rcases le_total (u : ℝ) (1 / 2) with hu | hu
      · have e₁ : max ((0 : I) : ℝ) (2 * (u : ℝ) - 1) = 0 :=
          max_eq_left (show 2 * (u : ℝ) - 1 ≤ 0 by linarith)
        have e₂ : clamp (2 * (u : ℝ) - 1) = 0 := clamp_of_nonpos (by linarith)
        rw [e₁, e₂, clamp_of_nonpos le_rfl, run_zero, run_zero, hΨ, hG]
      · have e₁ : clamp (2 * (u : ℝ)) = 1 := clamp_of_one_le (by linarith)
        have e₂ : max ((0 : I) : ℝ) (2 * (u : ℝ) - 1) = 2 * (u : ℝ) - 1 :=
          max_eq_right (show (0 : ℝ) ≤ 2 * (u : ℝ) - 1 by linarith)
        rw [e₁, e₂, hΨ₁]
    · rcases s.2.2.eq_or_lt with h₁ | h₁
      · obtain rfl : s = 1 := Subtype.ext h₁
        refine Or.inr (Or.inr ⟨u, toCircle K k, Prod.ext rfl (coneCylinder_one K k), ?_⟩)
        show run (Ψ (clamp (2 * (u : ℝ)), k)) (clamp (max ((1 : I) : ℝ) (2 * (u : ℝ) - 1))) =
          upperApex K (toCircle K k)
        have e₁ : max ((1 : I) : ℝ) (2 * (u : ℝ) - 1) = 1 :=
          max_eq_left (show 2 * (u : ℝ) - 1 ≤ 1 by linarith [u.2.2])
        rw [e₁, clamp_of_one_le le_rfl, run_one, hΨ]
      · exact Or.inl ⟨u, k, s, rfl, h₀, h₁⟩
  · exact Or.inr (Or.inl ⟨u, c, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨u, c, rfl, rfl⟩)

/-- The motion is well defined on the double mapping cylinder. -/
theorem moveMap_congr (hG : ∀ z, proj (lowerApex K) (upperApex K) (G z) = z)
    (hΨ₁ : ∀ k, Ψ (1, k) = G (toCircle K k))
    (hΨ : ∀ u k, proj (lowerApex K) (upperApex K) (Ψ (u, k)) = toCircle K k) {z z' : Pieces K}
    (e : piecesMap K z = piecesMap K z') : moveMap G Ψ z = moveMap G Ψ z' := by
  have hZ := cases_pieces G Ψ hG hΨ₁ hΨ
  have ht : ∀ {x x' : I × suspension K}, x = x' →
      (x.2 : Circle × (V × ℝ)).2.2 = (x'.2 : Circle × (V × ℝ)).2.2 := fun h => by rw [h]
  have hc : ∀ {x x' : I × suspension K}, x = x' →
      (x.2 : Circle × (V × ℝ)).1 = (x'.2 : Circle × (V × ℝ)).1 := fun h => by rw [h]
  rcases hZ z with ⟨u, k, s, rfl, h₀, h₁⟩ | ⟨u, c, hq, hw⟩ | ⟨u, c, hq, hw⟩
  · rcases hZ z' with ⟨u', k', s', rfl, h₀', h₁'⟩ | ⟨u', c', hq', hw'⟩ | ⟨u', c', hq', hw'⟩
    · have e₁ : u = u' := (Prod.ext_iff.1 e).1
      have e₂ : 2 * (s : ℝ) - 1 = 2 * (s' : ℝ) - 1 := ht e
      have e₃ : s = s' := Subtype.ext (by linarith)
      subst e₁
      subst e₃
      have e₄ : (k : Circle × Metric.sphere (0 : V) 1).1 =
        (k' : Circle × Metric.sphere (0 : V) 1).1 := hc e
      have e₅ : (0 : V) + (1 - |2 * (s : ℝ) - 1|) •
          (((k : Circle × Metric.sphere (0 : V) 1).2 : V) - 0) = 0 + (1 - |2 * (s : ℝ) - 1|) •
            (((k' : Circle × Metric.sphere (0 : V) 1).2 : V) - 0) :=
        congrArg (fun x : I × suspension K => (x.2 : Circle × (V × ℝ)).2.1) e
      simp only [zero_add, sub_zero] at e₅
      have e₆ : 1 - |2 * (s : ℝ) - 1| ≠ 0 :=
        (sub_pos.2 (abs_lt.2 ⟨by linarith, by linarith⟩)).ne'
      have e₇ : k = k' :=
        Subtype.ext (Prod.ext e₄ (Subtype.ext (smul_right_injective V e₆ e₅)))
      rw [e₇]
    · have e₁ : 2 * (s : ℝ) - 1 = -1 := ht (e.trans hq')
      exact absurd e₁ (by linarith)
    · have e₁ : 2 * (s : ℝ) - 1 = 1 := ht (e.trans hq')
      exact absurd e₁ (by linarith)
  · rcases hZ z' with ⟨u', k', s', rfl, h₀', h₁'⟩ | ⟨u', c', hq', hw'⟩ | ⟨u', c', hq', hw'⟩
    · have e₁ : (-1 : ℝ) = 2 * (s' : ℝ) - 1 := ht (hq.symm.trans e)
      exact absurd e₁ (by linarith)
    · have e₀ := hq.symm.trans (e.trans hq')
      have e₁ : u = u' := (Prod.ext_iff.1 e₀).1
      have e₂ : c = c' := hc e₀
      rw [hw, hw', e₁, e₂]
    · have e₁ : (-1 : ℝ) = 1 := ht (hq.symm.trans (e.trans hq'))
      exact absurd e₁ (by norm_num)
  · rcases hZ z' with ⟨u', k', s', rfl, h₀', h₁'⟩ | ⟨u', c', hq', hw'⟩ | ⟨u', c', hq', hw'⟩
    · have e₁ : (1 : ℝ) = 2 * (s' : ℝ) - 1 := ht (hq.symm.trans e)
      exact absurd e₁ (by linarith)
    · have e₁ : (1 : ℝ) = -1 := ht (hq.symm.trans (e.trans hq'))
      exact absurd e₁ (by norm_num)
    · have e₂ : c = c' := hc (hq.symm.trans (e.trans hq'))
      rw [hw, hw', e₂]

theorem moveMap_zero (hG : ∀ z, proj (lowerApex K) (upperApex K) (G z) = z)
    (hΨ₀ : ∀ k s, run (Ψ (0, k)) s = coneCylinder K (k, s)) :
    ∀ z, (piecesMap K z).1 = 0 → moveMap G Ψ z = (piecesMap K z).2 := by
  rintro (⟨u, k, s⟩ | ⟨u, c⟩ | ⟨u, c⟩) hu
  · obtain rfl : u = 0 := hu
    have e₁ : clamp (2 * ((0 : I) : ℝ)) = 0 :=
      clamp_of_nonpos (show 2 * (0 : ℝ) ≤ 0 by norm_num)
    have e₂ : max (s : ℝ) (2 * ((0 : I) : ℝ) - 1) = s :=
      max_eq_left (show 2 * (0 : ℝ) - 1 ≤ s by linarith [s.2.1])
    show run (Ψ (clamp (2 * ((0 : I) : ℝ)), k)) (clamp (max (s : ℝ) (2 * ((0 : I) : ℝ) - 1))) =
      coneCylinder K (k, s)
    rw [e₁, e₂, clamp_coe, hΨ₀]
  · obtain rfl : u = 0 := hu
    have e₁ : clamp (2 * ((0 : I) : ℝ) - 1) = 0 :=
      clamp_of_nonpos (show 2 * (0 : ℝ) - 1 ≤ 0 by norm_num)
    show run (G c) (clamp (2 * ((0 : I) : ℝ) - 1)) = lowerApex K c
    rw [e₁, run_zero, hG]
  · rfl

theorem moveMap_one :
    ∀ z, (piecesMap K z).1 = 1 → (moveMap G Ψ z : Circle × (V × ℝ)).2 = (0, 1) := by
  rintro (⟨u, k, s⟩ | ⟨u, c⟩ | ⟨u, c⟩) hu
  · obtain rfl : u = 1 := hu
    have e₁ : clamp (max (s : ℝ) (2 * ((1 : I) : ℝ) - 1)) = 1 :=
      clamp_of_one_le (le_max_of_le_right (show (1 : ℝ) ≤ 2 * (1 : ℝ) - 1 by norm_num))
    show ((run (Ψ (clamp (2 * ((1 : I) : ℝ)), k))
      (clamp (max (s : ℝ) (2 * ((1 : I) : ℝ) - 1))) : suspension K) : Circle × (V × ℝ)).2 = (0, 1)
    rw [e₁]
    exact (congrArg (fun w : suspension K => (w : Circle × (V × ℝ)).2)
      (run_one (Ψ (clamp (2 * ((1 : I) : ℝ)), k)))).trans rfl
  · obtain rfl : u = 1 := hu
    have e₁ : clamp (2 * ((1 : I) : ℝ) - 1) = 1 :=
      clamp_of_one_le (show (1 : ℝ) ≤ 2 * (1 : ℝ) - 1 by norm_num)
    show ((run (G c) (clamp (2 * ((1 : I) : ℝ) - 1)) : suspension K) :
      Circle × (V × ℝ)).2 = (0, 1)
    rw [e₁]
    exact (congrArg (fun w : suspension K => (w : Circle × (V × ℝ)).2) (run_one (G c))).trans rfl
  · rfl

end Moving

theorem piecesMap_surjective (K : Set (Circle × Metric.sphere (0 : V) 1)) :
    Function.Surjective (piecesMap K) := by
  rintro ⟨u, x⟩
  have key : ∀ (ε : ℝ) (y : (Circle × Metric.sphere (0 : V) 1) × ℝ), y ∈ K ×ˢ arm ε →
      (y.1.1, coneMap (0 : V) ((y.1.2 : V), y.2)) = (x : Circle × (V × ℝ)) →
        ∃ z, piecesMap K z = (u, x) := by
    intro ε y hy e
    have h₁ := abs_le.1 (show |y.2| ≤ 1 from hy.2.2)
    refine ⟨Sum.inl (u, (⟨y.1, hy.1⟩, ⟨(y.2 + 1) / 2, by linarith, by linarith⟩)),
      Prod.ext rfl (Subtype.ext ?_)⟩
    have e' : 2 * ((y.2 + 1) / 2) - 1 = y.2 := by ring
    show (y.1.1, coneMap (0 : V) ((y.1.2 : V), 2 * ((y.2 + 1) / 2) - 1)) =
      (x : Circle × (V × ℝ))
    rw [e']
    exact e
  rcases x.2 with (⟨y, hy, e⟩ | e) | (⟨y, hy, e⟩ | e)
  · exact key 1 y hy e
  · have e' : (x : Circle × (V × ℝ)).2 = (0, 1) := e
    exact ⟨Sum.inr (Sum.inr (u, (x : Circle × (V × ℝ)).1)),
      Prod.ext rfl (Subtype.ext (Prod.ext rfl e'.symm))⟩
  · exact key (-1) y hy e
  · have e' : (x : Circle × (V × ℝ)).2 = (0, -1) := e
    exact ⟨Sum.inr (Sum.inl (u, (x : Circle × (V × ℝ)).1)),
      Prod.ext rfl (Subtype.ext (Prod.ext rfl e'.symm))⟩

/-- **A motion of the paths over the circle deforms the double mapping cylinder.**  Let `G` be a
family of paths from the lower to the upper apexes over the circle, and let `Ψ` move the vertical
paths over `K` to the paths of `G`, over the circle.  Then the double mapping cylinder of
`K → Circle` can be deformed into the circle of its upper apexes. -/
theorem exists_deformation_of_motion [FiniteDimensional ℝ V]
    {K : Set (Circle × Metric.sphere (0 : V) 1)} (hK : IsClosed K)
    (G : C(Circle, PathsOver (lowerApex K) (upperApex K)))
    (Ψ : C(I × K, PathsOver (lowerApex K) (upperApex K)))
    (hG : ∀ z, proj (lowerApex K) (upperApex K) (G z) = z)
    (hΨ₀ : ∀ k s, run (Ψ (0, k)) s = coneCylinder K (k, s)) (hΨ₁ : ∀ k, Ψ (1, k) = G (toCircle K k))
    (hΨ : ∀ u k, proj (lowerApex K) (upperApex K) (Ψ (u, k)) = toCircle K k) :
    ∃ h : C(I × suspension K, suspension K), (∀ b, h (0, b) = b) ∧
      ∀ b, (h (1, b) : Circle × (V × ℝ)).2 = (0, 1) := by
  haveI : CompactSpace (Metric.sphere (0 : V) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  have hsurj := piecesMap_surjective K
  have hquot : IsQuotientMap (piecesMap K) :=
    IsClosedMap.isQuotientMap (piecesMap K).continuous.isClosedMap (piecesMap K).continuous hsurj
  let D : C(I × suspension K, suspension K) :=
    hquot.lift (moveMap G Ψ) fun _ _ e => moveMap_congr G Ψ hG hΨ₁ hΨ e
  have hD : ∀ z, D (piecesMap K z) = moveMap G Ψ z := fun z =>
    DFunLike.congr_fun
      (hquot.lift_comp (moveMap G Ψ) fun _ _ e => moveMap_congr G Ψ hG hΨ₁ hΨ e) z
  refine ⟨D, fun x => ?_, fun x => ?_⟩
  · obtain ⟨z, hz⟩ := hsurj (0, x)
    have h₁ := moveMap_zero G Ψ hG hΨ₀ z ((Prod.ext_iff.1 hz).1)
    rw [← hz, hD, h₁, hz]
  · obtain ⟨z, hz⟩ := hsurj (1, x)
    have h₁ := moveMap_one G Ψ z ((Prod.ext_iff.1 hz).1)
    rw [← hz, hD]
    exact h₁

/-! ## 4. The theorem -/

end

end AsphericalHopfQuestion.Aspherical
