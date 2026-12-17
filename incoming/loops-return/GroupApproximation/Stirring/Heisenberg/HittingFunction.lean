import GroupApproximation.Stirring.Heisenberg.MatrixContraction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The minimal hitting function and its energy

Let `U` be a matrix with nonnegative entries and with row and column sums at most one, `U i j` being
the probability to go from `j` to `i`.  `hitting U T i` is the probability that the walk from `i` is
in `T` now or later.  This is Lemma 4.5 of the source:

* `hitting_bounds`, `hitting_on`, `hitting_harmonic`: it lies in `[0, 1]`, is `1` on `T`, and off
  `T` it is the mean of its values after one step, formula (4.15);
* `hitting_minimal`: it is the smallest nonnegative function of this kind;
* `hitting_energy`: `⟨f, (1 - U) f⟩` is the sum over `T` of the probabilities not to return,
  formula (4.16).

The first part, on `affineHit`, is the same for an equation `f = b + A f`, where the minimal solution
is `(1 - A)⁻¹ b` as soon as `1 - A` is invertible.

The mathematics is from OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet*,
24 September 2026, Sections 4 and 7.  This file is a port of `HittingKernels.lean` and
`HittingEnergy.lean` in the Lean proof that OpenAI published with it (github.com/openai/math,
commit d8a83e95, Apache-2.0).  The structure `DoublySubstochastic`, which they define twice, is
taken from `MatrixContraction`; the rest is unchanged.
-/

set_option autoImplicit false

open scoped Classical

noncomputable section

namespace OAI

namespace Heisenberg.Hitting
open Filter Matrix

export MatrixContraction (DoublySubstochastic)

variable {V : Type*} [Fintype V]

/-- The iterates of `f ↦ b + A f`, begun at zero. -/
def affineIter (A : Matrix V V ℝ) (b : V → ℝ) : ℕ → V → ℝ
  | 0 => 0
  | n+1 => b + A *ᵥ affineIter A b n

omit [Fintype V] in
lemma mulVec_mono {W : Type*} [Fintype W] {A : Matrix V W ℝ} (hA : ∀ i j,0 ≤ A i j)
    {f g : W → ℝ} (h : f ≤ g) : A *ᵥ f ≤ A *ᵥ g := by
  intro i
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (hA i j))

lemma affineIter_mono {A : Matrix V V ℝ} {b : V → ℝ}
    (hA : ∀ i j,0 ≤ A i j) (hb : 0 ≤ b) : Monotone (affineIter A b) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => simpa [affineIter] using hb
  | succ n ih => exact add_le_add le_rfl (mulVec_mono hA ih)

lemma affineIter_nonneg {A : Matrix V V ℝ} {b : V → ℝ}
    (hA : ∀ i j,0 ≤ A i j) (hb : 0 ≤ b) (n : ℕ) : 0 ≤ affineIter A b n :=
  affineIter_mono hA hb (Nat.zero_le n)

lemma affineIter_super {A : Matrix V V ℝ} {b g : V → ℝ}
    (hA : ∀ i j,0 ≤ A i j) (hg : 0 ≤ g) (hs : b + A *ᵥ g ≤ g) (n : ℕ) :
    affineIter A b n ≤ g := by
  induction n with
  | zero => exact hg
  | succ n ih => exact (add_le_add le_rfl (mulVec_mono hA ih)).trans hs

/-- The smallest nonnegative solution of `f = b + A f`. -/
def affineHit (A : Matrix V V ℝ) (b : V → ℝ) (i : V) : ℝ := ⨆ n, affineIter A b n i

lemma affineIter_bdd {A : Matrix V V ℝ} {b g : V → ℝ}
    (hA : ∀ i j,0 ≤ A i j) (hg : 0 ≤ g) (hs : b + A *ᵥ g ≤ g) (i : V) :
    BddAbove (Set.range (fun n => affineIter A b n i)) :=
  ⟨g i,fun _ ⟨n,hn⟩ => hn ▸ affineIter_super hA hg hs n i⟩

lemma affineIter_tendsto {A : Matrix V V ℝ} {b g : V → ℝ}
    (hA : ∀ i j,0 ≤ A i j) (hb : 0 ≤ b)
    (hg : 0 ≤ g) (hs : b + A *ᵥ g ≤ g) (i : V) :
    Tendsto (fun n => affineIter A b n i) atTop (nhds (affineHit A b i)) :=
  tendsto_atTop_ciSup (fun _ _ h => affineIter_mono hA hb h i) (affineIter_bdd hA hg hs i)

lemma affineHit_fixed {A : Matrix V V ℝ} {b g : V → ℝ}
    (hA : ∀ i j,0 ≤ A i j) (hb : 0 ≤ b)
    (hg : 0 ≤ g) (hs : b + A *ᵥ g ≤ g) : b + A *ᵥ affineHit A b = affineHit A b := by
  funext i
  have h₁ : Tendsto (fun n => b i + ∑ j,A i j * affineIter A b n j) atTop
      (nhds (b i + ∑ j,A i j * affineHit A b j)) :=
    tendsto_const_nhds.add (tendsto_finsetSum _
      (fun j _ => tendsto_const_nhds.mul (affineIter_tendsto hA hb hg hs j)))
  have h₂ := (affineIter_tendsto hA hb hg hs i).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h₁ h₂

lemma affineHit_super {A : Matrix V V ℝ} {b g : V → ℝ}
    (hA : ∀ i j,0 ≤ A i j) (hg : 0 ≤ g) (hs : b + A *ᵥ g ≤ g) :
    affineHit A b ≤ g := fun i => ciSup_le (fun n => affineIter_super hA hg hs n i)

lemma affineHit_nonneg {A : Matrix V V ℝ} {b g : V → ℝ}
    (hA : ∀ i j,0 ≤ A i j) (hg : 0 ≤ g) (hs : b + A *ᵥ g ≤ g) :
    0 ≤ affineHit A b := by
  intro i
  exact le_ciSup (affineIter_bdd hA hg hs i) 0

theorem affineHit_inverse [DecidableEq V] {A : Matrix V V ℝ} {b g : V → ℝ}
    (hA : ∀ i j,0 ≤ A i j) (hb : 0 ≤ b)
    (hg : 0 ≤ g) (hs : b + A *ᵥ g ≤ g) (hd : (1-A).det ≠ 0) :
    affineHit A b = (1-A)⁻¹ *ᵥ b := by
  have he : (1-A) *ᵥ affineHit A b = b := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec]
    exact sub_eq_iff_eq_add.mpr (affineHit_fixed hA hb hg hs).symm
  calc
    affineHit A b = (1-A)⁻¹ *ᵥ ((1-A) *ᵥ affineHit A b) := by
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mulVec]
    _ = (1-A)⁻¹ *ᵥ b := by rw [he]

/-- The mean of `f` after one step of the walk with the column-forward matrix `U`. -/
def backward (U : Matrix V V ℝ) (f : V → ℝ) (i : V) : ℝ := ∑ j, U j i * f j

/-- One step of the recursion (4.17). -/
def hitStep (U : Matrix V V ℝ) (T : Finset V) (f : V → ℝ) (i : V) : ℝ :=
  if i ∈ T then 1 else backward U f i

/-- The probability to be in `T` now or within the next `n` steps. -/
def hitIter (U : Matrix V V ℝ) (T : Finset V) : ℕ → V → ℝ
  | 0 => fun i => if i ∈ T then 1 else 0
  | n + 1 => hitStep U T (hitIter U T n)

lemma backward_mono {U : Matrix V V ℝ} (hU : DoublySubstochastic U)
    {f g : V → ℝ} (hfg : f ≤ g) : backward U f ≤ backward U g := by
  intro i
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (hfg j) (hU.nonneg j i)

lemma backward_nonneg {U : Matrix V V ℝ} (hU : DoublySubstochastic U)
    {f : V → ℝ} (hf : 0 ≤ f) : 0 ≤ backward U f := by
  intro i
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hU.nonneg j i) (hf j))

lemma backward_le_one {U : Matrix V V ℝ} (hU : DoublySubstochastic U)
    {f : V → ℝ} (hf : f ≤ 1) : backward U f ≤ 1 := by
  intro i
  exact (Finset.sum_le_sum (fun j _ =>
    mul_le_of_le_one_right (hU.nonneg j i) (hf j))).trans (hU.col i)

lemma hitStep_mono {U : Matrix V V ℝ} (hU : DoublySubstochastic U)
    (T : Finset V) : Monotone (hitStep U T) := by
  intro f g h i
  dsimp [hitStep]
  split_ifs
  · rfl
  · exact backward_mono hU h i

lemma hitIter_bounds {U : Matrix V V ℝ} (hU : DoublySubstochastic U)
    (T : Finset V) (n : ℕ) : 0 ≤ hitIter U T n ∧ hitIter U T n ≤ 1 := by
  induction n with
  | zero => constructor <;> intro i <;> simp [hitIter] <;> split_ifs <;> norm_num
  | succ n ih =>
    constructor <;> intro i <;> dsimp [hitIter, hitStep] <;> split_ifs
    · norm_num
    · exact backward_nonneg hU ih.1 i
    · rfl
    · exact backward_le_one hU ih.2 i

lemma hitIter_mono {U : Matrix V V ℝ} (hU : DoublySubstochastic U)
    (T : Finset V) : Monotone (hitIter U T) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
    intro i
    dsimp [hitIter, hitStep]
    split_ifs
    · rfl
    · exact backward_nonneg hU (hitIter_bounds hU T 0).1 i
  | succ n ih => exact hitStep_mono hU T ih

/-- The probability to be in `T` now or later. -/
def hitting (U : Matrix V V ℝ) (T : Finset V) (i : V) : ℝ :=
  ⨆ n, hitIter U T n i

lemma hitIter_bdd {U : Matrix V V ℝ} (hU : DoublySubstochastic U)
    (T : Finset V) (i : V) : BddAbove (Set.range (fun n => hitIter U T n i)) :=
  ⟨1, fun _ ⟨n, hn⟩ => hn ▸ (hitIter_bounds hU T n).2 i⟩

lemma hitIter_tendsto {U : Matrix V V ℝ} (hU : DoublySubstochastic U)
    (T : Finset V) (i : V) :
    Tendsto (fun n => hitIter U T n i) atTop (nhds (hitting U T i)) :=
  tendsto_atTop_ciSup (fun _ _ h => hitIter_mono hU T h i) (hitIter_bdd hU T i)

lemma hitting_bounds {U : Matrix V V ℝ} (hU : DoublySubstochastic U)
    (T : Finset V) : 0 ≤ hitting U T ∧ hitting U T ≤ 1 := by
  constructor
  · intro i
    exact (hitIter_bounds hU T 0).1 i |>.trans (le_ciSup (hitIter_bdd hU T i) 0)
  · intro i
    exact ciSup_le (fun n => (hitIter_bounds hU T n).2 i)

lemma hitting_on {U : Matrix V V ℝ} (hU : DoublySubstochastic U)
    (T : Finset V) {i : V} (hi : i ∈ T) : hitting U T i = 1 := by
  apply le_antisymm ((hitting_bounds hU T).2 i)
  have h := le_ciSup (hitIter_bdd hU T i) 0
  simpa only [hitIter, if_pos hi, Pi.one_apply, hitting] using h

lemma hitting_harmonic {U : Matrix V V ℝ} (hU : DoublySubstochastic U)
    (T : Finset V) {i : V} (hi : i ∉ T) :
    backward U (hitting U T) i = hitting U T i := by
  have ha : Tendsto (fun n => backward U (hitIter U T n) i) atTop
      (nhds (backward U (hitting U T) i)) := by
    unfold backward
    exact tendsto_finsetSum _ (fun j _ => tendsto_const_nhds.mul (hitIter_tendsto hU T j))
  have hb : Tendsto (fun n => backward U (hitIter U T n) i) atTop
      (nhds (hitting U T i)) := by
    have ht := (hitIter_tendsto hU T i).comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun n => hitIter U T (n + 1) i) atTop _ at ht
    simpa only [hitIter, hitStep, if_neg hi] using ht
  exact tendsto_nhds_unique ha hb

/-- The hitting function is the smallest nonnegative solution of (4.15). -/
theorem hitting_minimal {U : Matrix V V ℝ} (hU : DoublySubstochastic U)
    (T : Finset V) {g : V → ℝ} (hg : 0 ≤ g)
    (hgT : ∀ i ∈ T, g i = 1) (hgh : ∀ i ∉ T, backward U g i = g i) :
    hitting U T ≤ g := by
  have hn (n : ℕ) : hitIter U T n ≤ g := by
    induction n with
    | zero => intro i; dsimp [hitIter]; split_ifs with hi
              · rw [hgT i hi]
              · exact hg i
    | succ n ih =>
      intro i
      dsimp [hitIter, hitStep]
      split_ifs with hi
      · rw [hgT i hi]
      · exact (backward_mono hU ih i).trans_eq (hgh i hi)
  exact fun i => ciSup_le (fun n => hn n i)

/-- The quadratic form `⟨f, (1 - U) f⟩`. -/
def energy (U : Matrix V V ℝ) (f : V → ℝ) : ℝ :=
  ∑ i, f i * (f i - ∑ j, U i j * f j)

lemma energy_transpose (U : Matrix V V ℝ) (f : V → ℝ) :
    energy U f = ∑ i, f i * (f i - backward U f i) := by
  simp only [energy, backward, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Formula (4.16), the identity: the energy is the sum over `T` of the probabilities not
to return. -/
theorem hitting_energy {U : Matrix V V ℝ} (hU : DoublySubstochastic U)
    (T : Finset V) :
    energy U (hitting U T) = ∑ i ∈ T, (1 - backward U (hitting U T) i) := by
  rw [energy_transpose]
  rw [← Finset.sum_subset (Finset.subset_univ T)]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [hitting_on hU T hi, one_mul]
  · intro i _ hi
    rw [hitting_harmonic hU T hi, sub_self, mul_zero]

end Heisenberg.Hitting

end OAI
