/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Integrable.Statement
public import QuaternionicCayleyMERigidity.Taut.Integrable.TreeKernel
public import Mathlib.MeasureTheory.Order.Lattice

/-!
# Sections of a cocycle, and the pseudometrics they define on the group

Let `c : G × X → H` be a cocycle whose equation holds everywhere, and `z : X → H` a map. The group
`G` acts on such maps by `(g z) x = c (g, g⁻¹ x) * z (g⁻¹ x)` (`moved`). For each `x` the distances
between the points `(g z) x` give a pseudometric on `G` (`orbitDist`). It satisfies the four-point
condition if `H` is hyperbolic, and `G` permutes these pseudometrics. The displacement of `z` at `x`
is the largest distance from `1` to a generator.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open QuaternionicCayleyMERigidity.Lib.WordMetric QuaternionicCayleyMERigidity.Lib.Hyperbolic

namespace QuaternionicCayleyMERigidity.Lib.Taut.Integrable

/-! ## Countability and measurability -/

theorem countable_of_generatingSet {H : Type*} [Group H] {T : Finset H}
    (hT : IsSymmetricGeneratingSet (T : Set H)) : Countable H := by
  have h1 : Function.Surjective fun l : List (T : Set H) => (l.map Subtype.val).prod := by
    intro g
    obtain ⟨l, hl⟩ := exists_isWord hT g
    have h2 := hl.letters
    have h3 := hl.prod_eq
    lift l to List (T : Set H) using h2
    exact ⟨l, h3⟩
  exact h1.countable

section Level

variable {X Y Z : Type*} [MeasurableSpace X]

/-- `f` has measurable level sets. For a countable target this is measurability. -/
def HasLevels (f : X → Y) : Prop := ∀ y, MeasurableSet {x | f x = y}

theorem HasLevels.preimage [Countable Y] {f : X → Y} (hf : HasLevels f) (U : Set Y) :
    MeasurableSet {x | f x ∈ U} := by
  have h1 : {x | f x ∈ U} = ⋃ y ∈ U, {x | f x = y} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop, exists_eq_right']
  rw [h1]
  exact MeasurableSet.biUnion (Set.to_countable U) fun y _ => hf y

theorem HasLevels.map [Countable Y] {f : X → Y} (hf : HasLevels f) (φ : Y → Z) :
    HasLevels fun x => φ (f x) := fun z => hf.preimage {y | φ y = z}

theorem HasLevels.measurable [Countable Y] {f : X → Y} (hf : HasLevels f) [MeasurableSpace Z]
    (φ : Y → Z) : Measurable fun x => φ (f x) := fun U _ => hf.preimage (φ ⁻¹' U)

theorem HasLevels.prodMk {f : X → Y} {g : X → Z} (hf : HasLevels f) (hg : HasLevels g) :
    HasLevels fun x => (f x, g x) := by
  rintro ⟨y, z⟩
  have h1 : {x | (f x, g x) = (y, z)} = {x | f x = y} ∩ {x | g x = z} := by
    ext x
    simp only [Set.mem_setOf_eq, Prod.mk.injEq, Set.mem_inter_iff]
  rw [h1]
  exact (hf y).inter (hg z)

theorem HasLevels.map₂ [Countable Y] [Countable Z] {W : Type*} {f : X → Y} {g : X → Z}
    (hf : HasLevels f) (hg : HasLevels g) (φ : Y → Z → W) : HasLevels fun x => φ (f x) (g x) :=
  (hf.prodMk hg).map fun p => φ p.1 p.2

theorem HasLevels.measurable₂ [Countable Y] [Countable Z] {W : Type*} [MeasurableSpace W]
    {f : X → Y} {g : X → Z} (hf : HasLevels f) (hg : HasLevels g) (φ : Y → Z → W) :
    Measurable fun x => φ (f x) (g x) :=
  (hf.prodMk hg).measurable fun p => φ p.1 p.2

theorem HasLevels.comp {W : Type*} [MeasurableSpace W] {f : X → Y} (hf : HasLevels f) {φ : W → X}
    (hφ : Measurable φ) : HasLevels fun w => f (φ w) := fun y => hφ (hf y)

end Level

/-! ## The action on sections -/

section Action

variable {G X H : Type*} [Group G] [MulAction G X] [Group H]

/-- The cocycle equation at every point. -/
def IsStrict (c : G → X → H) : Prop := ∀ g k x, c (g * k) x = c g (k • x) * c k x

/-- The section `z`, moved by `g`. -/
def moved (c : G → X → H) (z : X → H) (g : G) (x : X) : H := c g (g⁻¹ • x) * z (g⁻¹ • x)

/-- The distance between the values of `g z` and `h z` at `x`. -/
noncomputable def orbitDist (T : Set H) (c : G → X → H) (z : X → H) (x : X) (g h : G) : ℕ :=
  wordDist T (moved c z g x) (moved c z h x)

variable {c : G → X → H} {T : Set H}

theorem IsStrict.one (hc : IsStrict c) (x : X) : c 1 x = 1 := by
  have h1 := hc 1 1 x
  rw [mul_one, one_smul] at h1
  exact left_eq_mul.1 h1

theorem move_one (hc : IsStrict c) (z : X → H) (x : X) : moved c z 1 x = z x := by
  rw [moved, inv_one, one_smul, hc.one, one_mul]

theorem move_smul (hc : IsStrict c) (z : X → H) (s g : G) (x : X) :
    moved c z (s * g) (s • x) = c s x * moved c z g x := by
  have h1 : (s * g)⁻¹ • s • x = g⁻¹ • x := by
    rw [mul_inv_rev, mul_smul, inv_smul_smul]
  rw [moved, h1, hc, smul_inv_smul, moved, mul_assoc]

theorem orbitDist_smul (hc : IsStrict c) (z : X → H) (x : X) (s g h : G) :
    orbitDist T c z (s • x) (s * g) (s * h) = orbitDist T c z x g h := by
  rw [orbitDist, move_smul hc, move_smul hc, wordDist_left_invariant, orbitDist]

theorem isFourPointMetric_orbitDist (hT : IsSymmetricGeneratingSet T) {δ : ℕ}
    (hδ : IsFourPointHyperbolic T δ) (z : X → H) (x : X) :
    IsFourPointMetric (orbitDist T c z x) δ :=
  ⟨fun _ => wordDist_self T _, fun _ _ => wordDist_comm hT _ _,
    fun _ _ _ => wordDist_triangle hT _ _ _, fun _ _ _ _ => hδ _ _ _ _⟩

theorem wordDist_eq_orbitDist (hc : IsStrict c) (z : X → H) (s : G) (x : X) :
    wordDist T (z (s • x)) (c s x * z x) = orbitDist T c z (s • x) 1 s := by
  have h1 := move_smul hc z s 1 x
  rw [mul_one, move_one hc] at h1
  rw [orbitDist, move_one hc, h1]

variable {S : Finset G}

theorem le_disp (z : X → H) {s : G} (hs : s ∈ S) (x : X) :
    wordDist T (z (s • x)) (c s x * z x) ≤ disp S T c z x :=
  Finset.le_sup (f := fun s => wordDist T (z (s • x)) (c s x * z x)) hs

theorem disp_le {z : X → H} {x : X} {n : ℕ}
    (h : ∀ s ∈ S, wordDist T (z (s • x)) (c s x * z x) ≤ n) : disp S T c z x ≤ n :=
  Finset.sup_le h

/-- The distance from `1` to a generator is at most the displacement. -/
theorem orbitDist_one_le_disp (hc : IsStrict c) (hT : IsSymmetricGeneratingSet T)
    (hS : IsSymmetricGeneratingSet (S : Set G)) (z : X → H) {s : G} (hs : s ∈ S) (x : X) :
    orbitDist T c z x 1 s ≤ disp S T c z x := by
  have hs' : s⁻¹ ∈ S := hS.inv_mem s hs
  refine le_trans (le_of_eq ?_) (le_disp z hs' x)
  have h1 := orbitDist_smul (T := T) hc z x s⁻¹ 1 s
  rw [mul_one, inv_mul_cancel] at h1
  rw [wordDist_eq_orbitDist hc, ← h1]
  exact wordDist_comm hT _ _

/-- The displacement of the section `x ↦ (γ x) z`. -/
theorem wordDist_move (hc : IsStrict c) (z : X → H) (γ : X → G) (s : G) (x : X) :
    wordDist T (moved c z (γ (s • x)) (s • x)) (c s x * moved c z (γ x) x) =
      orbitDist T c z (s • x) (γ (s • x)) (s * γ x) := by
  rw [orbitDist, move_smul hc]

end Action

/-! ## Measurability of sections -/

section Measurable

variable {G X H : Type*} [Group G] [MulAction G X] [Group H] [MeasurableSpace X]
  [MeasurableConstSMul G X] [Countable H] {c : G → X → H} {z : X → H}

theorem hasLevels_move (hc : ∀ g, HasLevels (c g)) (hz : HasLevels z) (g : G) :
    HasLevels (moved c z g) :=
  ((hc g).map₂ hz fun a b => a * b).comp (measurable_const_smul g⁻¹)

theorem hasLevels_move_choice [Countable G] (hc : ∀ g, HasLevels (c g)) (hz : HasLevels z)
    {γ : X → G} (hγ : HasLevels γ) : HasLevels fun x => moved c z (γ x) x := by
  intro h
  have h1 : {x | moved c z (γ x) x = h} = ⋃ g : G, {x | γ x = g} ∩ {x | moved c z g x = h} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_eq_left']
  rw [h1]
  exact MeasurableSet.iUnion fun g => (hγ g).inter (hasLevels_move hc hz g h)

theorem hasLevels_orbitDist (T : Set H) (hc : ∀ g, HasLevels (c g)) (hz : HasLevels z)
    (g h : G) : HasLevels fun x => orbitDist T c z x g h :=
  (hasLevels_move hc hz g).map₂ (hasLevels_move hc hz h) fun a b => wordDist T a b

theorem measurable_disp (S : Finset G) (T : Set H) (hc : ∀ g, HasLevels (c g))
    (hz : HasLevels z) : Measurable (disp S T c z) := by
  classical
  have h1 : ∀ s : G, Measurable fun x => wordDist T (z (s • x)) (c s x * z x) := fun s =>
    (hz.comp (measurable_const_smul s)).measurable₂ ((hc s).map₂ hz fun a b => a * b)
      fun a b => wordDist T a b
  have h2 : ∀ S' : Finset G,
      Measurable fun x => S'.sup fun s => wordDist T (z (s • x)) (c s x * z x) := by
    intro S'
    induction S' using Finset.induction_on with
    | empty =>
      simp only [Finset.sup_empty]
      exact measurable_const
    | insert s S' _ ih =>
      simp only [Finset.sup_insert]
      exact (h1 s).sup ih
  exact h2 S

theorem measurable_disp_real (S : Finset G) (T : Set H) (hc : ∀ g, HasLevels (c g))
    (hz : HasLevels z) : Measurable fun x => (disp S T c z x : ℝ) :=
  measurable_from_nat.comp (measurable_disp S T hc hz)

end Measurable

/-! ## The size of the set where two points differ -/

section Words

variable {G X H : Type*} [Group G] [MulAction G X] [Group H] [MeasurableSpace X]
  [MeasurableConstSMul G X] [Countable H] {c : G → X → H} {T : Set H} {S : Finset G}

omit [MeasurableConstSMul G X] in
theorem measureReal_smul_mem (μ : Measure X) [SMulInvariantMeasure G X μ] (s : G) {A : Set X}
    (hA : MeasurableSet A) : μ.real {x | s • x ∈ A} = μ.real A := by
  rw [measureReal_def, measureReal_def]
  congr 1
  exact measure_preimage_smul_of_nullMeasurableSet hA.nullMeasurableSet s

/-- The set where `g z` and `h z` differ is at most a multiple of the set where `z` is moved, and
the factor depends on `g` and `h` only. -/
theorem exists_measureReal_orbitDist_le (hc : IsStrict c) (hcm : ∀ g, HasLevels (c g))
    (hT : IsSymmetricGeneratingSet T) (hS : IsSymmetricGeneratingSet (S : Set G))
    (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ] (g h : G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : X → H, HasLevels z →
      μ.real {x | 1 ≤ orbitDist T c z x g h} ≤ C * μ.real {x | 1 ≤ disp S T c z x} := by
  have hinv : ∀ (z : X → H), HasLevels z → ∀ s g h : G,
      μ.real {x | 1 ≤ orbitDist T c z x (s * g) (s * h)} =
        μ.real {x | 1 ≤ orbitDist T c z x g h} := by
    intro z hz s g h
    have hA : MeasurableSet {x | 1 ≤ orbitDist T c z x (s * g) (s * h)} :=
      (hasLevels_orbitDist T hcm hz _ _).preimage {n | 1 ≤ n}
    rw [← measureReal_smul_mem μ s hA]
    simp only [Set.mem_setOf_eq, orbitDist_smul hc]
  have key : ∀ g : G, g ∈ Subgroup.closure (S : Set G) → ∃ C : ℝ, 0 ≤ C ∧ ∀ z : X → H,
      HasLevels z →
        μ.real {x | 1 ≤ orbitDist T c z x 1 g} ≤ C * μ.real {x | 1 ≤ disp S T c z x} := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem s hs =>
      refine ⟨1, zero_le_one, fun z _ => ?_⟩
      rw [one_mul]
      refine measureReal_mono fun x hx => ?_
      exact le_trans hx (orbitDist_one_le_disp hc hT hS z hs x)
    | one =>
      refine ⟨0, le_rfl, fun z _ => ?_⟩
      have h1 : {x : X | 1 ≤ orbitDist T c z x 1 1} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => ?_
        have h2 : 1 ≤ wordDist T (moved c z 1 x) (moved c z 1 x) := hx
        rw [wordDist_self] at h2
        omega
      rw [h1, measureReal_empty, zero_mul]
    | mul g h _ _ hg hh =>
      obtain ⟨C, hC0, hC⟩ := hg
      obtain ⟨D, hD0, hD⟩ := hh
      refine ⟨C + D, add_nonneg hC0 hD0, fun z hz => ?_⟩
      have h1 : {x | 1 ≤ orbitDist T c z x 1 (g * h)} ⊆
          {x | 1 ≤ orbitDist T c z x 1 g} ∪ {x | 1 ≤ orbitDist T c z x (g * 1) (g * h)} := by
        intro x hx
        have h2 : orbitDist T c z x 1 (g * h) ≤
            orbitDist T c z x 1 g + orbitDist T c z x g (g * h) := wordDist_triangle hT _ _ _
        have h3 : 1 ≤ orbitDist T c z x 1 (g * h) := hx
        simp only [Set.mem_union, Set.mem_setOf_eq, mul_one]
        omega
      calc _ ≤ _ := measureReal_mono h1
        _ ≤ _ := measureReal_union_le _ _
        _ ≤ C * μ.real {x | 1 ≤ disp S T c z x} + D * μ.real {x | 1 ≤ disp S T c z x} := by
            rw [hinv z hz]
            exact add_le_add (hC z hz) (hD z hz)
        _ = _ := by ring
    | inv g _ hg =>
      obtain ⟨C, hC0, hC⟩ := hg
      refine ⟨C, hC0, fun z hz => le_trans (le_of_eq ?_) (hC z hz)⟩
      rw [← hinv z hz g 1 g⁻¹, mul_one, mul_inv_cancel]
      simp only [orbitDist, wordDist_comm hT (moved c z g _)]
  obtain ⟨C, hC0, hC⟩ := key (g⁻¹ * h) (by rw [hS.closure_eq]; exact Subgroup.mem_top _)
  refine ⟨C, hC0, fun z hz => le_trans (le_of_eq ?_) (hC z hz)⟩
  rw [← hinv z hz g⁻¹ g h, inv_mul_cancel]

end Words

end QuaternionicCayleyMERigidity.Lib.Taut.Integrable
