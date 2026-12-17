import Mathlib

/-!
# Local charts from formulas

`Looks x y` says that a neighbourhood of `x` is homeomorphic to a neighbourhood of `y`, with `x` going to `y`. This
relation can be composed and multiplied. `Looks.ofSets` gives it for two subsets `A`, `B` of larger spaces from a pair of
formulas `f`, `g` that are inverse to each other where both are defined. `looks_reflect` carries such a chart over to the
space reflected in the zeros of functions. `LocEuc.charted` makes a charted space from charts at all points.
-/

namespace GroupApproximation.Aspherical

open Topology

noncomputable section

/-- Near `x` the space `X` looks like the space `Y` near `y`. -/
def Looks {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y) : Prop :=
  ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ e x = y

namespace Looks

variable {X Y Z X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace X']
  [TopologicalSpace Y']

theorem trans {x : X} {y : Y} {z : Z} (h : Looks x y) (h' : Looks y z) : Looks x z := by
  obtain ⟨e, hx, rfl⟩ := h
  obtain ⟨e', hy, rfl⟩ := h'
  refine ⟨e.trans e', ?_, rfl⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨hx, hy⟩

theorem symm {x : X} {y : Y} (h : Looks x y) : Looks y x := by
  obtain ⟨e, hx, rfl⟩ := h
  exact ⟨e.symm, e.map_source hx, e.left_inv hx⟩

theorem prod {x : X} {y : Y} {x' : X'} {y' : Y'} (h : Looks x y) (h' : Looks x' y') : Looks (x, x') (y, y') := by
  obtain ⟨e, hx, rfl⟩ := h
  obtain ⟨e', hx', rfl⟩ := h'
  exact ⟨e.prod e', ⟨hx, hx'⟩, rfl⟩

theorem ofHomeo (e : X ≃ₜ Y) (x : X) : Looks x (e x) :=
  ⟨e.toOpenPartialHomeomorph, Set.mem_univ x, rfl⟩

theorem refl (x : X) : Looks x x := ofHomeo (Homeomorph.refl X) x

/-- **A local chart between two subsets of larger spaces, from two formulas.** The formulas `f` and `g` are continuous on
the open parts `U` and `V`, and they are inverse to each other at all points for which both are defined. -/
theorem exists_ofSets {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {A : Set E} {B : Set F} {U : Set E} {V : Set F}
    (hU : IsOpen U) (hV : IsOpen V) {f : E → F} {g : F → E} (hf : ContinuousOn f (A ∩ U))
    (hg : ContinuousOn g (B ∩ V)) (mf : ∀ a ∈ A, a ∈ U → f a ∈ V → f a ∈ B)
    (mg : ∀ b ∈ B, b ∈ V → g b ∈ U → g b ∈ A) (gf : ∀ a ∈ A, a ∈ U → f a ∈ V → g (f a) = a)
    (fg : ∀ b ∈ B, b ∈ V → g b ∈ U → f (g b) = b) (x : A) (hx : (x : E) ∈ U) (y : B) (hxy : f x = y)
    (hy : (y : F) ∈ V) : ∃ e : OpenPartialHomeomorph A B, x ∈ e.source ∧ e x = y ∧
      ∀ a ∈ e.source, (a : E) ∈ U ∧ (e a : F) = f a := by
  classical
  obtain ⟨f', hf'⟩ : ∃ f' : A → B, ∀ a : A, f a ∈ B → (f' a : F) = f a :=
    ⟨fun a => if h : f a ∈ B then ⟨f a, h⟩ else y, fun a h => congrArg Subtype.val
      (dif_pos h : (if h : f a ∈ B then (⟨f a, h⟩ : B) else y) = ⟨f a, h⟩)⟩
  obtain ⟨g', hg'⟩ : ∃ g' : B → A, ∀ b : B, g b ∈ A → (g' b : E) = g b :=
    ⟨fun b => if h : g b ∈ A then ⟨g b, h⟩ else x, fun b h => congrArg Subtype.val
      (dif_pos h : (if h : g b ∈ A then (⟨g b, h⟩ : A) else x) = ⟨g b, h⟩)⟩
  have ef : ∀ a : A, (a : E) ∈ U → f a ∈ V → (f' a : F) = f a := fun a h1 h2 => hf' a (mf a a.2 h1 h2)
  have eg : ∀ b : B, (b : F) ∈ V → g b ∈ U → (g' b : E) = g b := fun b h1 h2 => hg' b (mg b b.2 h1 h2)
  have cf : ContinuousOn (fun a : A => f a) {a : A | (a : E) ∈ U} :=
    hf.comp continuous_subtype_val.continuousOn fun a ha => ⟨a.2, ha⟩
  have cg : ContinuousOn (fun b : B => g b) {b : B | (b : F) ∈ V} :=
    hg.comp continuous_subtype_val.continuousOn fun b hb => ⟨b.2, hb⟩
  have key : ∃ e : OpenPartialHomeomorph A B, e.source = {a : A | (a : E) ∈ U ∧ f a ∈ V} ∧ ∀ a, e a = f' a := by
    refine ⟨{ toFun := f'
              invFun := g'
              source := {a : A | (a : E) ∈ U ∧ f a ∈ V}
              target := {b : B | (b : F) ∈ V ∧ g b ∈ U}
              map_source' := ?_
              map_target' := ?_
              left_inv' := ?_
              right_inv' := ?_
              continuousOn_toFun := ?_
              continuousOn_invFun := ?_
              open_source := cf.isOpen_inter_preimage (hU.preimage continuous_subtype_val) hV
              open_target := cg.isOpen_inter_preimage (hV.preimage continuous_subtype_val) hU }, rfl, fun _ => rfl⟩
    · rintro a ⟨h1, h2⟩
      show (f' a : F) ∈ V ∧ g (f' a) ∈ U
      rw [ef a h1 h2, gf a a.2 h1 h2]
      exact ⟨h2, h1⟩
    · rintro b ⟨h1, h2⟩
      show (g' b : E) ∈ U ∧ f (g' b) ∈ V
      rw [eg b h1 h2, fg b b.2 h1 h2]
      exact ⟨h2, h1⟩
    · rintro a ⟨h1, h2⟩
      apply Subtype.ext
      have h3 := ef a h1 h2
      have h4 := gf a a.2 h1 h2
      rw [eg (f' a) (by rw [h3]; exact h2) (by rw [h3, h4]; exact h1), h3, h4]
    · rintro b ⟨h1, h2⟩
      apply Subtype.ext
      have h3 := eg b h1 h2
      have h4 := fg b b.2 h1 h2
      rw [ef (g' b) (by rw [h3]; exact h2) (by rw [h3, h4]; exact h1), h3, h4]
    · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
      refine (cf.mono ?_).congr ?_
      · rintro a ⟨h1, _⟩
        exact h1
      · rintro a ⟨h1, h2⟩
        exact ef a h1 h2
    · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
      refine (cg.mono ?_).congr ?_
      · rintro b ⟨h1, _⟩
        exact h1
      · rintro b ⟨h1, h2⟩
        exact eg b h1 h2
  obtain ⟨e, he, he'⟩ := key
  have h2 : f x ∈ V := by
    rw [hxy]
    exact hy
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [he]
    exact ⟨hx, h2⟩
  · rw [he']
    exact Subtype.ext ((ef x hx h2).trans hxy)
  · intro a ha
    rw [he] at ha
    obtain ⟨h3, h4⟩ := ha
    rw [he']
    exact ⟨h3, ef a h3 h4⟩

/-- The same, without the formulas in the conclusion. -/
theorem ofSets {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {A : Set E} {B : Set F} {U : Set E} {V : Set F}
    (hU : IsOpen U) (hV : IsOpen V) {f : E → F} {g : F → E} (hf : ContinuousOn f (A ∩ U))
    (hg : ContinuousOn g (B ∩ V)) (mf : ∀ a ∈ A, a ∈ U → f a ∈ V → f a ∈ B)
    (mg : ∀ b ∈ B, b ∈ V → g b ∈ U → g b ∈ A) (gf : ∀ a ∈ A, a ∈ U → f a ∈ V → g (f a) = a)
    (fg : ∀ b ∈ B, b ∈ V → g b ∈ U → f (g b) = b) (x : A) (hx : (x : E) ∈ U) (y : B) (hxy : f x = y)
    (hy : (y : F) ∈ V) : Looks x y := by
  obtain ⟨e, h1, h2, _⟩ := exists_ofSets hU hV hf hg mf mg gf fg x hx y hxy hy
  exact ⟨e, h1, h2⟩

end Looks

/-! ## Reflection in the zeros of functions -/

/-- The space made by reflection in the zeros of the functions `m j ≥ 0`: a sign for each `j` with
`m j x ≠ 0`. No quotient is needed. -/
def Reflect {X J : Type*} (m : J → X → ℝ) : Set (X × (J → ℝ)) := {p | ∀ j, |p.2 j| = m j p.1}

/-- A number with absolute value `1` and the sign of `c`. -/
def sgn (c : ℝ) : ℝ := c / |c|

theorem abs_sgn {c : ℝ} (h : c ≠ 0) : |sgn c| = 1 := by
  unfold sgn
  rw [abs_div, abs_abs]
  exact div_self (abs_ne_zero.2 h)

theorem sgn_mul_abs {c a : ℝ} (h : 0 < a * c) : sgn c * |a| = a := by
  unfold sgn
  rcases lt_trichotomy c 0 with hc | hc | hc
  · have ha : a < 0 := by
      by_contra hn
      exact absurd (mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hn) hc.le) (not_le.2 h)
    rw [abs_of_neg hc, abs_of_neg ha, div_neg, div_self hc.ne, neg_one_mul, neg_neg]
  · rw [hc, mul_zero] at h
    exact absurd h (lt_irrefl _)
  · have ha : 0 < a := by
      by_contra hn
      exact absurd (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hc.le) (not_le.2 h)
    rw [abs_of_pos hc, abs_of_pos ha, div_self hc.ne', one_mul]

/-- **A local chart of a space gives one of the reflected space.** Only the mirrors through the point matter; the index `i`
runs over some mirrors `κ i`, among them all mirrors through the point. In the chart they are given by the functions
`n i`. -/
theorem looks_reflect {X Y J L : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Finite J]
    (e : OpenPartialHomeomorph X Y) {m : J → X → ℝ} (hm : ∀ j, Continuous (m j)) (m0 : ∀ j x, 0 ≤ m j x)
    {κ : L → J} (hκ : Function.Injective κ) {n : L → Y → ℝ} (hmn : ∀ i, ∀ x ∈ e.source, m (κ i) x = n i (e x))
    (p : Reflect m) (hp : p.1.1 ∈ e.source) (hL : ∀ j, (∀ i, κ i ≠ j) → m j p.1.1 ≠ 0)
    (q : Reflect n) (hq : q.1 = (e p.1.1, fun i => p.1.2 (κ i))) : Looks p q := by
  classical
  obtain ⟨⟨x₀, a₀⟩, h₀⟩ := p
  have hp' : x₀ ∈ e.source := hp
  have h₀' : ∀ j, |a₀ j| = m j x₀ := h₀
  have ha₀ : ∀ j, (∀ i, κ i ≠ j) → a₀ j ≠ 0 := fun j hj h => hL j hj (by
    show m j x₀ = 0
    rw [← h₀' j, h, abs_zero])
  obtain ⟨g, g1, g2⟩ : ∃ g : Y × (L → ℝ) → J → ℝ, (∀ q i, g q (κ i) = q.2 i) ∧
      ∀ q j, (∀ i, κ i ≠ j) → g q j = sgn (a₀ j) * m j (e.symm q.1) := by
    refine ⟨fun q j => if h : ∃ i, κ i = j then q.2 h.choose else sgn (a₀ j) * m j (e.symm q.1),
      fun q i => ?_, fun q j hj => ?_⟩
    · have h : ∃ i', κ i' = κ i := ⟨i, rfl⟩
      exact (dif_pos h).trans (congrArg q.2 (hκ h.choose_spec))
    · exact dif_neg fun ⟨i, hi⟩ => hj i hi
  have cg : ContinuousOn g {q | q.1 ∈ e.target} := by
    refine continuousOn_pi.2 fun j => ?_
    by_cases hj : ∃ i, κ i = j
    · obtain ⟨i, rfl⟩ := hj
      exact ((continuous_apply i).comp continuous_snd).continuousOn.congr fun q _ => g1 q i
    · have hj' : ∀ i, κ i ≠ j := fun i hi => hj ⟨i, hi⟩
      have h1 : ContinuousOn (fun q : Y × (L → ℝ) => e.symm q.1) {q | q.1 ∈ e.target} :=
        e.continuousOn_symm.comp continuous_fst.continuousOn fun q hq => hq
      exact (continuousOn_const.mul ((hm j).comp_continuousOn h1)).congr fun q _ => g2 q j hj'
  have cG : ContinuousOn (fun q : Y × (L → ℝ) => (e.symm q.1, g q)) {q | q.1 ∈ e.target} := by
    have h1 : ContinuousOn (fun q : Y × (L → ℝ) => e.symm q.1) {q | q.1 ∈ e.target} :=
      e.continuousOn_symm.comp continuous_fst.continuousOn fun q hq => hq
    exact h1.prodMk cg
  have cf : ContinuousOn (fun q : X × (J → ℝ) => (e q.1, fun i => q.2 (κ i))) {q | q.1 ∈ e.source} := by
    have h1 : ContinuousOn (fun q : X × (J → ℝ) => e q.1) {q | q.1 ∈ e.source} :=
      e.continuousOn.comp continuous_fst.continuousOn fun q hq => hq
    have h2 : Continuous fun q : X × (J → ℝ) => fun i => q.2 (κ i) :=
      continuous_pi fun i => (continuous_apply (κ i)).comp continuous_snd
    exact h1.prodMk h2.continuousOn
  have oU : IsOpen {q : X × (J → ℝ) | q.1 ∈ e.source ∧ ∀ j : {j // ∀ i, κ i ≠ j}, 0 < q.2 j.1 * a₀ j.1} := by
    have h1 : IsOpen (⋂ j : {j // ∀ i, κ i ≠ j}, {q : X × (J → ℝ) | 0 < q.2 j.1 * a₀ j.1}) :=
      isOpen_iInter_of_finite fun j =>
        isOpen_lt continuous_const (((continuous_apply j.1).comp continuous_snd).mul continuous_const)
    have h2 : IsOpen {q : X × (J → ℝ) | q.1 ∈ e.source} := e.open_source.preimage continuous_fst
    have h3 : {q : X × (J → ℝ) | q.1 ∈ e.source ∧ ∀ j : {j // ∀ i, κ i ≠ j}, 0 < q.2 j.1 * a₀ j.1} =
        {q | q.1 ∈ e.source} ∩ ⋂ j : {j // ∀ i, κ i ≠ j}, {q | 0 < q.2 j.1 * a₀ j.1} := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    rw [h3]
    exact h2.inter h1
  refine Looks.ofSets (A := Reflect m) (B := Reflect n)
    (U := {q | q.1 ∈ e.source ∧ ∀ j : {j // ∀ i, κ i ≠ j}, 0 < q.2 j.1 * a₀ j.1}) (V := {q | q.1 ∈ e.target})
    (f := fun q => (e q.1, fun i => q.2 (κ i))) (g := fun q => (e.symm q.1, g q))
    oU (e.open_target.preimage continuous_fst) (cf.mono fun q hq => hq.2.1) (cG.mono fun q hq => hq.2)
    ?_ ?_ ?_ ?_ ⟨(x₀, a₀), h₀⟩ ?_ q hq.symm ?_
  · rintro ⟨x, a⟩ h1 ⟨h2, _⟩ _ i
    exact (h1 (κ i)).trans (hmn i x h2)
  · rintro ⟨y, b⟩ h1 h2 _ j
    have h2' : y ∈ e.target := h2
    show |g (y, b) j| = m j (e.symm y)
    by_cases hj : ∃ i, κ i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [g1, hmn i _ (e.map_target h2'), e.right_inv h2']
      exact h1 i
    · have hj' : ∀ i, κ i ≠ j := fun i hi => hj ⟨i, hi⟩
      rw [g2 _ j hj', abs_mul, abs_sgn (ha₀ j hj'), one_mul]
      exact abs_of_nonneg (m0 _ _)
  · rintro ⟨x, a⟩ h1 ⟨h2, h3⟩ _
    have h2' : x ∈ e.source := h2
    have h4 : e.symm (e x) = x := e.left_inv h2'
    refine Prod.ext h4 (funext fun j => ?_)
    show g (e x, fun i => a (κ i)) j = a j
    by_cases hj : ∃ i, κ i = j
    · obtain ⟨i, rfl⟩ := hj
      exact g1 _ i
    · have hj' : ∀ i, κ i ≠ j := fun i hi => hj ⟨i, hi⟩
      have h5 : |a j| = m j x := h1 j
      have h6 : 0 < a j * a₀ j := h3 ⟨j, hj'⟩
      rw [g2 _ j hj']
      show sgn (a₀ j) * m j (e.symm (e x)) = a j
      rw [h4, ← h5]
      exact sgn_mul_abs h6
  · rintro ⟨y, b⟩ _ h2 _
    have h2' : y ∈ e.target := h2
    exact Prod.ext (e.right_inv h2') (funext fun i => g1 _ i)
  · refine ⟨hp', fun j => ?_⟩
    exact mul_self_pos.2 (ha₀ j.1 j.2)
  · show q.1.1 ∈ e.target
    rw [hq]
    exact e.map_source hp'

/-- Every point of `X` has a neighbourhood that is homeomorphic to an open piece of `ℝ^n`. -/
def LocEuc (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ y : EuclideanSpace ℝ (Fin n), Looks x y

/-- Charts at all points make a charted space. -/
theorem LocEuc.charted {n : ℕ} {X : Type*} [TopologicalSpace X] (h : LocEuc n X) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) X) := by
  have h' : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ e.source := fun x => by
    obtain ⟨_, e, hx, _⟩ := h x
    exact ⟨e, hx⟩
  choose e he using h'
  exact ⟨{ atlas := Set.range e
           chartAt := e
           mem_chart_source := he
           chart_mem_atlas := fun x => ⟨x, rfl⟩ }⟩

end

end GroupApproximation.Aspherical
