import Mathlib

/-!
# Tucker-Drob's Question 3.9: the statement

R. D. Tucker-Drob, *Shift-minimal groups, fixed price 1, and the unique trace property*,
arXiv:1211.6395v3, Question 3.9 (pages 11 and 43):

> Let `Γ` be a countable group acting by automorphisms on a compact Polish group `G` and assume the
> action is tempered. Does it follow that the action is weakly contained in `s_Γ`? As a special
> case, is it true that the action `SL₂(ℤ) ↷ (𝕋², λ²)` is weakly contained in `s_{SL₂(ℤ)}`?

`GeneralQuestion` is the first sentence and `SpecialQuestion` is the second one. This file only
states them; nothing about them is proved here.

## How the words of the question are read

* **Measure preserving action**: `PMPAction Γ μ`, a map `Γ → X → X` that satisfies the two laws of
  an action and preserves the measure `μ`.
* **`s_Γ`**, the Bernoulli shift: `bernoulliShift Γ`, the action of `Γ` on `[0,1]^Γ` with the
  product of the Lebesgue measures, `(g • z) h = z (g⁻¹ * h)`. This is the formula on page 3 of the
  paper.
* **Weakly contained**: `WeaklyContained a b`. The paper refers for background to A. S. Kechris,
  *Global aspects of ergodic group actions*. The definition is printed in P. J. Burton and
  A. S. Kechris, *Weak containment of measure preserving group actions*, arXiv:1611.07921v5,
  Definition 2.1 (page 7): for all Borel sets `A₁, …, Aₙ ⊆ X`, all finite `F ⊆ Γ` and all `ε > 0`
  there are Borel sets `B₁, …, Bₙ ⊆ Y` with `|μ(g Aᵢ ∩ Aⱼ) - ν(g Bᵢ ∩ Bⱼ)| < ε` for all `g ∈ F` and
  all `i, j`.
* **`SL₂(ℤ) ↷ (𝕋², λ²)`**: `torusAction`, matrix multiplication on `𝕋² = (ℝ/ℤ)²` with the product of
  the Haar measures of total mass `1`.
* **Tempered**: `Tempered a`. The unitary representation of `Γ` on the functions in `L²(X, μ)` with
  integral `0` is weakly contained in the regular representation of `Γ` on `ℓ²(Γ)`: each function
  `g ↦ ⟨g • f, f⟩` is, on each finite set and up to each `ε > 0`, a finite sum of functions
  `g ↦ ⟨g • v, v⟩` with `v ∈ ℓ²(Γ)`. See also Remark 3.7 (page 11) of the paper.
* **Compact Polish group**: written additively, since the torus is. It is not assumed to be
  commutative. Its measure is the Haar measure of total mass `1`.
-/

set_option autoImplicit false

namespace GroupApproximation.TuckerDrob

open MeasureTheory
open scoped MatrixGroups ComplexConjugate

/-! ### Actions and weak containment -/

/-- A measure preserving action of the group `Γ` on the space `X` with the measure `μ`. -/
structure PMPAction (Γ : Type*) [Group Γ] {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  /-- The action. -/
  act : Γ → X → X
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)
  measurePreserving : ∀ g, MeasurePreserving (act g) μ μ

/-- The action `a` is weakly contained in the action `b`. -/
def WeaklyContained {Γ : Type*} [Group Γ] {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (a : PMPAction Γ μ) (b : PMPAction Γ ν) : Prop :=
  ∀ (n : ℕ) (A : Fin n → Set X), (∀ i, MeasurableSet (A i)) →
    ∀ (F : Finset Γ) (ε : ℝ), 0 < ε →
      ∃ B : Fin n → Set Y, (∀ i, MeasurableSet (B i)) ∧
        ∀ g ∈ F, ∀ i j, |μ.real (a.act g '' A i ∩ A j) - ν.real (b.act g '' B i ∩ B j)| < ε

/-- The action `a` is tempered: its unitary representation on the functions with integral `0` is
weakly contained in the regular representation. -/
def Tempered {Γ : Type*} [Group Γ] {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a : PMPAction Γ μ) : Prop :=
  ∀ f : X → ℂ, MemLp f 2 μ → ∫ x, f x ∂μ = 0 →
    ∀ (F : Finset Γ) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (v : Fin n → Γ → ℂ), (∀ k, Memℓp (v k) 2) ∧
        ∀ g ∈ F, ‖∫ x, f (a.act g⁻¹ x) * conj (f x) ∂μ
          - ∑ k, ∑' h, v k (g⁻¹ * h) * conj (v k h)‖ < ε

/-! ### The Bernoulli shift -/

/-- A choice of different coordinates preserves the product measure. -/
theorem measurePreserving_comp {ι κ : Type*} {j : ι → κ} (hj : Function.Injective j) :
    MeasurePreserving (fun (z : κ → unitInterval) (i : ι) => z (j i))
      (Measure.infinitePi fun _ : κ => (volume : Measure unitInterval))
      (Measure.infinitePi fun _ : ι => (volume : Measure unitInterval)) := by
  classical
  have hm : Measurable fun (z : κ → unitInterval) (i : ι) => z (j i) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (j i)
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have h : (fun (z : κ → unitInterval) (i : ι) => z (j i)) ⁻¹' (Set.pi (s : Set ι) t)
      = Set.pi ((s.image j : Finset κ) : Set κ) (Function.extend j t fun _ => Set.univ) := by
    ext z
    constructor
    · intro hz k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hk)
      rw [hj.extend_apply]
      exact hz i hi
    · intro hz i hi
      have h2 := hz (j i) (Finset.mem_coe.mpr (Finset.mem_image_of_mem j (Finset.mem_coe.mp hi)))
      rw [hj.extend_apply] at h2
      exact h2
  have hs : ∀ k ∈ s.image j, MeasurableSet (Function.extend j t (fun _ => Set.univ) k) := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    rw [hj.extend_apply]
    exact ht i
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i), h,
    Measure.infinitePi_pi _ hs, Finset.prod_image hj.injOn]
  exact Finset.prod_congr rfl fun i _ => by rw [hj.extend_apply]

/-- The Bernoulli shift `s_Γ`: the group `Γ` acts on `[0,1]^Γ` by `(g • z) h = z (g⁻¹ * h)`. -/
noncomputable def bernoulliShift (Γ : Type*) [Group Γ] :
    PMPAction Γ (Measure.infinitePi fun _ : Γ => (volume : Measure unitInterval)) where
  act g z := fun h => z (g⁻¹ * h)
  act_one z := funext fun h => congrArg z (show (1 : Γ)⁻¹ * h = h by rw [inv_one, one_mul])
  act_mul g h z := funext fun k =>
    congrArg z (show (g * h)⁻¹ * k = h⁻¹ * (g⁻¹ * k) by rw [mul_inv_rev, mul_assoc])
  measurePreserving g := measurePreserving_comp (mul_right_injective g⁻¹)

/-! ### The action of `SL₂(ℤ)` on the torus -/

/-- The automorphism `x ↦ g x` of the torus `𝕋² = (ℝ/ℤ)²`, for a matrix `g ∈ SL₂(ℤ)`. -/
noncomputable def torusMap (g : SL(2, ℤ)) : UnitAddTorus (Fin 2) →+ UnitAddTorus (Fin 2) where
  toFun x := fun i => ∑ j, g.1 i j • x j
  map_zero' := by
    funext i
    exact Finset.sum_eq_zero fun j _ => smul_zero _
  map_add' x y := by
    funext i
    change ∑ j, g.1 i j • (x j + y j) = ∑ j, g.1 i j • x j + ∑ j, g.1 i j • y j
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => smul_add _ _ _

@[simp] theorem torusMap_apply (g : SL(2, ℤ)) (x : UnitAddTorus (Fin 2)) (i : Fin 2) :
    torusMap g x i = ∑ j, g.1 i j • x j := rfl

theorem torusMap_one (x : UnitAddTorus (Fin 2)) : torusMap 1 x = x := by
  funext i
  rw [torusMap_apply, Matrix.SpecialLinearGroup.coe_one]
  have h : ∀ j, (1 : Matrix (Fin 2) (Fin 2) ℤ) i j • x j = if i = j then x j else 0 := by
    intro j
    rw [Matrix.one_apply]
    split_ifs
    · exact one_smul _ _
    · exact zero_smul _ _
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]

theorem torusMap_mul (g h : SL(2, ℤ)) (x : UnitAddTorus (Fin 2)) :
    torusMap (g * h) x = torusMap g (torusMap h x) := by
  funext i
  have h1 : ∀ j, (g * h).1 i j • x j = ∑ k, g.1 i k • h.1 k j • x j := by
    intro j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ => mul_smul _ _ _
  have h2 : ∀ k, g.1 i k • torusMap h x k = ∑ j, g.1 i k • h.1 k j • x j := by
    intro k
    rw [torusMap_apply, Finset.smul_sum]
  rw [torusMap_apply, torusMap_apply, Finset.sum_congr rfl fun j _ => h1 j,
    Finset.sum_congr rfl fun k _ => h2 k]
  exact Finset.sum_comm

theorem continuous_torusMap (g : SL(2, ℤ)) : Continuous (torusMap g) := by
  have h : ∀ i, Continuous fun x : UnitAddTorus (Fin 2) => ∑ j, g.1 i j • x j := fun i =>
    continuous_finsetSum _ fun j _ => (continuous_apply j).zsmul (g.1 i j)
  exact continuous_pi h

/-- The action of `SL₂(ℤ)` on the torus `𝕋²` by matrix multiplication. -/
noncomputable def torusAction :
    PMPAction SL(2, ℤ) (volume : Measure (UnitAddTorus (Fin 2))) where
  act g := torusMap g
  act_one := torusMap_one
  act_mul := torusMap_mul
  measurePreserving g := by
    refine AddMonoidHom.measurePreserving (continuous_torusMap g) (fun y => ?_) rfl
    exact ⟨torusMap g⁻¹ y, by rw [← torusMap_mul, mul_inv_cancel, torusMap_one]⟩

/-! ### The two questions -/

/-- The first sentence of Question 3.9. -/
def GeneralQuestion : Prop :=
  ∀ (Γ : Type) [Group Γ] [Countable Γ] (G : Type) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] (a : PMPAction Γ μ),
    (∀ g, Continuous (a.act g) ∧ ∀ x y, a.act g (x + y) = a.act g x + a.act g y) →
      Tempered a → WeaklyContained a (bernoulliShift Γ)

/-- The second sentence of Question 3.9. -/
def SpecialQuestion : Prop := WeaklyContained torusAction (bernoulliShift SL(2, ℤ))

end GroupApproximation.TuckerDrob
