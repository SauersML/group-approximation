import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Collapse of approximate representations

`Collapses G` is the finite form of the statement that `G` has no nontrivial approximate
representation in normalised Hilbert--Schmidt norm: to make the matrix of `g` close to `1` it is
enough to test finitely many products to a finite accuracy, uniformly in the size of the matrices.

`SeparatedModel G` is what a counterexample looks like for a simple group: maps to unitary groups
along a filter, asymptotically multiplicative, with every nontrivial element bounded away from `1`.
`collapses_of_no_separatedModel` reduces the first notion to the absence of the second.  This is the
only place in this file where simplicity is used.
-/

namespace GroupApproximation
namespace TwoTapes

open Filter Topology

universe u

/-- The squared Hilbert--Schmidt norm of a matrix, not normalised. -/
noncomputable def frobSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

/-- The squared normalised Hilbert--Schmidt norm.  In size zero it is `0`. -/
noncomputable def hsSq {n : Type*} [Fintype n] (A : Matrix n n ℂ) : ℝ :=
  frobSq A / Fintype.card n

section Basic

variable {m n : Type*} [Fintype m] [Fintype n]

theorem frobSq_nonneg (A : Matrix m n ℂ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem hsSq_nonneg (A : Matrix n n ℂ) : 0 ≤ hsSq A :=
  div_nonneg (frobSq_nonneg A) (Nat.cast_nonneg _)

@[simp] theorem hsSq_zero : hsSq (0 : Matrix n n ℂ) = 0 := by
  simp [hsSq, frobSq]

theorem frobSq_add_le (A B : Matrix m n ℂ) : frobSq (A + B) ≤ 2 * frobSq A + 2 * frobSq B := by
  unfold frobSq
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have h : ‖(A + B) i j‖ ≤ ‖A i j‖ + ‖B i j‖ := norm_add_le _ _
  have h0 : 0 ≤ ‖(A + B) i j‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖A i j‖ - ‖B i j‖), norm_nonneg (A i j), norm_nonneg (B i j)]

theorem hsSq_add_le (A B : Matrix n n ℂ) : hsSq (A + B) ≤ 2 * hsSq A + 2 * hsSq B := by
  unfold hsSq
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (frobSq_add_le A B) (Nat.cast_nonneg _)

@[simp] theorem frobSq_neg (A : Matrix m n ℂ) : frobSq (-A) = frobSq A := by
  simp [frobSq]

@[simp] theorem hsSq_neg (A : Matrix n n ℂ) : hsSq (-A) = hsSq A := by
  simp [hsSq]

/-- The squared norm as a trace. -/
theorem frobSq_eq_trace (A : Matrix m n ℂ) :
    ((frobSq A : ℝ) : ℂ) = Matrix.trace (A.conjTranspose * A) := by
  unfold frobSq
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- The squared norm as the other trace. -/
theorem frobSq_eq_trace' (A : Matrix m n ℂ) :
    ((frobSq A : ℝ) : ℂ) = Matrix.trace (A * A.conjTranspose) := by
  rw [frobSq_eq_trace, Matrix.trace_mul_comm]

/-- Multiplying on the left by an isometry does not change the norm. -/
theorem frobSq_mul_left_of_isometry {l : Type*} [Fintype l] [DecidableEq m] {U : Matrix l m ℂ}
    (hU : U.conjTranspose * U = 1) (A : Matrix m n ℂ) : frobSq (U * A) = frobSq A := by
  have h : ((frobSq (U * A) : ℝ) : ℂ) = frobSq A := by
    rw [frobSq_eq_trace, frobSq_eq_trace, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc U.conjTranspose, hU, Matrix.one_mul]
  exact_mod_cast h

/-- Multiplying on the right by a co-isometry does not change the norm. -/
theorem frobSq_mul_right_of_isometry {l : Type*} [Fintype l] [DecidableEq n] {U : Matrix l n ℂ}
    (hU : U.conjTranspose * U = 1) (A : Matrix m n ℂ) :
    frobSq (A * U.conjTranspose) = frobSq A := by
  have h : ((frobSq (A * U.conjTranspose) : ℝ) : ℂ) = frobSq A := by
    rw [frobSq_eq_trace', frobSq_eq_trace', Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U.conjTranspose,
      hU, Matrix.one_mul]
  exact_mod_cast h

theorem hsSq_mul_unitary_left [DecidableEq n] (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    hsSq ((U : Matrix n n ℂ) * A) = hsSq A := by
  unfold hsSq
  rw [frobSq_mul_left_of_isometry (Matrix.mem_unitaryGroup_iff'.mp U.2)]

theorem hsSq_mul_unitary_right [DecidableEq n] (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    hsSq (A * (U : Matrix n n ℂ)) = hsSq A := by
  have hU : ((U : Matrix n n ℂ).conjTranspose).conjTranspose * (U : Matrix n n ℂ).conjTranspose
      = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp U.2
  have h := frobSq_mul_right_of_isometry hU A
  rw [Matrix.conjTranspose_conjTranspose] at h
  unfold hsSq
  rw [h]

end Basic

/-- **Collapse.**  For every element and every accuracy there are a finite test set `F` and a
tolerance `δ > 0` such that, in every finite size `d`, a map to `d × d` unitary matrices which is
`δ`-multiplicative on `F` moves that element's matrix by less than `ε` from the identity.  Both
errors are squared normalised Hilbert--Schmidt norms. -/
def Collapses (G : Type*) [Group G] : Prop :=
  ∀ (g : G) (ε : ℝ), 0 < ε → ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧
    ∀ (d : ℕ) (φ : G → Matrix.unitaryGroup (Fin d) ℂ),
      (∀ a ∈ F, ∀ b ∈ F,
        hsSq ((φ (a * b) : Matrix (Fin d) (Fin d) ℂ) - (φ a).1 * (φ b).1) ≤ δ) →
      hsSq ((φ g : Matrix (Fin d) (Fin d) ℂ) - 1) < ε

/-- An asymptotically multiplicative family of maps to unitary groups, along a filter, which keeps
every nontrivial element a fixed distance from the identity. -/
structure SeparatedModel (G : Type u) [Group G] where
  /-- The index set. -/
  ι : Type u
  /-- "Sufficiently late" means eventually along this filter. -/
  l : Filter ι
  neBot : l.NeBot
  /-- The size of the matrices at each stage. -/
  d : ι → ℕ
  /-- The unitary matrix assigned to each group element. -/
  φ : ∀ i, G → Matrix.unitaryGroup (Fin (d i)) ℂ
  mul : ∀ a b : G, Tendsto (fun i ↦ hsSq ((φ i (a * b) : Matrix (Fin (d i)) (Fin (d i)) ℂ) -
    (φ i a).1 * (φ i b).1)) l (𝓝 0)
  sep : ∀ g : G, g ≠ 1 → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ i in l, c ≤ hsSq ((φ i g : Matrix (Fin (d i)) (Fin (d i)) ℂ) - 1)

attribute [instance] SeparatedModel.neBot

section Kernel

variable {G : Type*} [Group G] {ι : Type*} {l : Filter ι} {n : ι → Type}
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

/-- The statement that a family of maps is asymptotically multiplicative along a filter. -/
def AsympMul (l : Filter ι) (φ : ∀ i, G → Matrix.unitaryGroup (n i) ℂ) : Prop :=
  ∀ a b : G, Tendsto (fun i ↦ hsSq ((φ i (a * b) : Matrix (n i) (n i) ℂ) -
    (φ i a : Matrix (n i) (n i) ℂ) * (φ i b : Matrix (n i) (n i) ℂ))) l (𝓝 0)

/-- The elements which tend to the identity along the filter. -/
def AsympTrivial (l : Filter ι) (φ : ∀ i, G → Matrix.unitaryGroup (n i) ℂ) (g : G) : Prop :=
  Tendsto (fun i ↦ hsSq ((φ i g : Matrix (n i) (n i) ℂ) - 1)) l (𝓝 0)

/-- Squeeze: a nonnegative quantity bounded by a finite combination of null quantities is null. -/
theorem tendsto_zero_of_le {f g : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i)
    (hg : Tendsto g l (𝓝 0)) : Tendsto f l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg h0 hfg

theorem AsympTrivial.mul {φ : ∀ i, G → Matrix.unitaryGroup (n i) ℂ} (hφ : AsympMul l φ)
    {a b : G} (ha : AsympTrivial l φ a) (hb : AsympTrivial l φ b) :
    AsympTrivial l φ (a * b) := by
  have hbound : Tendsto (fun i ↦ 2 * hsSq ((φ i (a * b) : Matrix (n i) (n i) ℂ) -
      (φ i a : Matrix (n i) (n i) ℂ) * (φ i b : Matrix (n i) (n i) ℂ)) +
      2 * (2 * hsSq ((φ i a : Matrix (n i) (n i) ℂ) - 1) +
        2 * hsSq ((φ i b : Matrix (n i) (n i) ℂ) - 1))) l (𝓝 0) := by
    simpa using ((hφ a b).const_mul 2).add (((ha.const_mul 2).add (hb.const_mul 2)).const_mul 2)
  refine tendsto_zero_of_le (fun i ↦ hsSq_nonneg _) (fun i ↦ ?_) hbound
  have h1 : (φ i (a * b) : Matrix (n i) (n i) ℂ) - 1 =
      ((φ i (a * b) : Matrix (n i) (n i) ℂ) -
        (φ i a : Matrix (n i) (n i) ℂ) * (φ i b : Matrix (n i) (n i) ℂ)) +
      (((φ i a : Matrix (n i) (n i) ℂ) - 1) * (φ i b : Matrix (n i) (n i) ℂ) +
        ((φ i b : Matrix (n i) (n i) ℂ) - 1)) := by
    rw [sub_mul, one_mul]; abel
  rw [h1]
  refine (hsSq_add_le _ _).trans ?_
  have h2 := hsSq_add_le (((φ i a : Matrix (n i) (n i) ℂ) - 1) * (φ i b : Matrix (n i) (n i) ℂ))
    ((φ i b : Matrix (n i) (n i) ℂ) - 1)
  rw [hsSq_mul_unitary_right] at h2
  linarith

theorem asympTrivial_one {φ : ∀ i, G → Matrix.unitaryGroup (n i) ℂ} (hφ : AsympMul l φ) :
    AsympTrivial l φ (1 : G) := by
  refine (hφ 1 1).congr fun i ↦ ?_
  have h : (φ i (1 * 1) : Matrix (n i) (n i) ℂ) -
      (φ i 1 : Matrix (n i) (n i) ℂ) * (φ i 1 : Matrix (n i) (n i) ℂ) =
      (φ i 1 : Matrix (n i) (n i) ℂ) * -((φ i 1 : Matrix (n i) (n i) ℂ) - 1) := by
    rw [mul_one, mul_neg, mul_sub, mul_one]; abel
  rw [h, hsSq_mul_unitary_left, hsSq_neg]

/-- A conjugate of an asymptotically trivial element is asymptotically trivial. -/
theorem AsympTrivial.conj {φ : ∀ i, G → Matrix.unitaryGroup (n i) ℂ} (hφ : AsympMul l φ)
    {a : G} (ha : AsympTrivial l φ a) (g : G) : AsympTrivial l φ (g * a * g⁻¹) := by
  -- compare `φ (g a g⁻¹) φ g` with `φ (g a)`, then with `φ g φ a`
  have h1 := hφ (g * a * g⁻¹) g
  have h2 := hφ g a
  have e : g * a * g⁻¹ * g = g * a := by group
  rw [e] at h1
  have hbound : Tendsto (fun i ↦ 2 * hsSq ((φ i (g * a) : Matrix (n i) (n i) ℂ) -
      (φ i (g * a * g⁻¹) : Matrix (n i) (n i) ℂ) * (φ i g : Matrix (n i) (n i) ℂ)) +
      2 * (2 * hsSq ((φ i (g * a) : Matrix (n i) (n i) ℂ) -
        (φ i g : Matrix (n i) (n i) ℂ) * (φ i a : Matrix (n i) (n i) ℂ)) +
        2 * hsSq ((φ i a : Matrix (n i) (n i) ℂ) - 1))) l (𝓝 0) := by
    simpa using (h1.const_mul 2).add (((h2.const_mul 2).add (ha.const_mul 2)).const_mul 2)
  refine tendsto_zero_of_le (fun i ↦ hsSq_nonneg _) (fun i ↦ ?_) hbound
  rw [← hsSq_mul_unitary_right (φ i g)]
  have h3 : ((φ i (g * a * g⁻¹) : Matrix (n i) (n i) ℂ) - 1) * (φ i g : Matrix (n i) (n i) ℂ) =
      -((φ i (g * a) : Matrix (n i) (n i) ℂ) -
        (φ i (g * a * g⁻¹) : Matrix (n i) (n i) ℂ) * (φ i g : Matrix (n i) (n i) ℂ)) +
      (((φ i (g * a) : Matrix (n i) (n i) ℂ) -
        (φ i g : Matrix (n i) (n i) ℂ) * (φ i a : Matrix (n i) (n i) ℂ)) +
        (φ i g : Matrix (n i) (n i) ℂ) * ((φ i a : Matrix (n i) (n i) ℂ) - 1)) := by
    rw [sub_mul, one_mul, mul_sub, mul_one]; abel
  rw [h3]
  refine (hsSq_add_le _ _).trans ?_
  rw [hsSq_neg]
  have h4 := hsSq_add_le ((φ i (g * a) : Matrix (n i) (n i) ℂ) -
      (φ i g : Matrix (n i) (n i) ℂ) * (φ i a : Matrix (n i) (n i) ℂ))
    ((φ i g : Matrix (n i) (n i) ℂ) * ((φ i a : Matrix (n i) (n i) ℂ) - 1))
  rw [hsSq_mul_unitary_left] at h4
  linarith

theorem AsympTrivial.inv {φ : ∀ i, G → Matrix.unitaryGroup (n i) ℂ} (hφ : AsympMul l φ)
    {a : G} (ha : AsympTrivial l φ a) : AsympTrivial l φ a⁻¹ := by
  have h1 := hφ a⁻¹ a
  rw [inv_mul_cancel] at h1
  have h0 := asympTrivial_one hφ
  have hbound : Tendsto (fun i ↦ 2 * hsSq ((φ i 1 : Matrix (n i) (n i) ℂ) -
      (φ i a⁻¹ : Matrix (n i) (n i) ℂ) * (φ i a : Matrix (n i) (n i) ℂ)) +
      2 * (2 * hsSq ((φ i 1 : Matrix (n i) (n i) ℂ) - 1) +
        2 * hsSq ((φ i a : Matrix (n i) (n i) ℂ) - 1))) l (𝓝 0) := by
    simpa using (h1.const_mul 2).add (((h0.const_mul 2).add (ha.const_mul 2)).const_mul 2)
  refine tendsto_zero_of_le (fun i ↦ hsSq_nonneg _) (fun i ↦ ?_) hbound
  rw [← hsSq_mul_unitary_right (φ i a)]
  have h3 : ((φ i a⁻¹ : Matrix (n i) (n i) ℂ) - 1) * (φ i a : Matrix (n i) (n i) ℂ) =
      -((φ i 1 : Matrix (n i) (n i) ℂ) -
        (φ i a⁻¹ : Matrix (n i) (n i) ℂ) * (φ i a : Matrix (n i) (n i) ℂ)) +
      (((φ i 1 : Matrix (n i) (n i) ℂ) - 1) + -((φ i a : Matrix (n i) (n i) ℂ) - 1)) := by
    rw [sub_mul, one_mul]; abel
  rw [h3]
  refine (hsSq_add_le _ _).trans ?_
  rw [hsSq_neg]
  have h4 := hsSq_add_le ((φ i 1 : Matrix (n i) (n i) ℂ) - 1)
    (-((φ i a : Matrix (n i) (n i) ℂ) - 1))
  rw [hsSq_neg] at h4
  linarith

/-- The asymptotic kernel of an asymptotically multiplicative family. -/
def asympKernel (φ : ∀ i, G → Matrix.unitaryGroup (n i) ℂ) (hφ : AsympMul l φ) : Subgroup G where
  carrier := {g | AsympTrivial l φ g}
  one_mem' := asympTrivial_one hφ
  mul_mem' := fun ha hb ↦ AsympTrivial.mul hφ ha hb
  inv_mem' := fun ha ↦ AsympTrivial.inv hφ ha

theorem asympKernel_normal (φ : ∀ i, G → Matrix.unitaryGroup (n i) ℂ) (hφ : AsympMul l φ) :
    (asympKernel φ hφ).Normal :=
  ⟨fun _ ha g ↦ AsympTrivial.conj hφ ha g⟩

/-- **Simplicity spreads separation.**  If one element stays away from the identity along the
filter, then so does every nontrivial element. -/
theorem separated_of_isSimpleGroup [IsSimpleGroup G] (φ : ∀ i, G → Matrix.unitaryGroup (n i) ℂ)
    (hφ : AsympMul l φ) {g₀ : G} {ε : ℝ} (hε : 0 < ε)
    (h₀ : ∀ᶠ i in l, ε ≤ hsSq ((φ i g₀ : Matrix (n i) (n i) ℂ) - 1)) {g : G} (hg : g ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, c ≤ hsSq ((φ i g : Matrix (n i) (n i) ℂ) - 1) := by
  by_contra hcon
  have hcon' : ∀ c : ℝ, 0 < c → ∃ᶠ i in l, hsSq ((φ i g : Matrix (n i) (n i) ℂ) - 1) < c := by
    intro c hc
    by_contra h
    exact hcon ⟨c, hc, (not_frequently.mp h).mono fun i hi ↦ not_lt.mp hi⟩
  -- along a finer filter `g` tends to the identity
  let f : ι → ℝ := fun i ↦ hsSq ((φ i g : Matrix (n i) (n i) ℂ) - 1)
  let l' : Filter ι := l ⊓ comap f (𝓝 0)
  have hne : l'.NeBot := by
    refine forall_mem_nonempty_iff_neBot.mp fun s hs ↦ ?_
    obtain ⟨t₁, ht₁, t₂, ⟨u, hu, hut⟩, rfl⟩ := mem_inf_iff.mp hs
    obtain ⟨c, hc, hcu⟩ := Metric.mem_nhds_iff.mp hu
    obtain ⟨i, hi, hi₁⟩ := ((hcon' c hc).and_eventually
      (show ∀ᶠ i in l, i ∈ t₁ from ht₁)).exists
    refine ⟨i, hi₁, hut (hcu ?_)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (hsSq_nonneg _)]
    exact hi
  have hle : l' ≤ l := inf_le_left
  have hφ' : AsympMul l' φ := fun a b ↦ (hφ a b).mono_left hle
  have hgker : g ∈ asympKernel φ hφ' := by
    show Tendsto f l' (𝓝 0)
    exact tendsto_comap.mono_left inf_le_right
  have htop : asympKernel φ hφ' = ⊤ := by
    rcases (asympKernel_normal φ hφ').eq_bot_or_eq_top with h | h
    · rw [h, Subgroup.mem_bot] at hgker
      exact absurd hgker hg
    · exact h
  have hg₀ : AsympTrivial l' φ g₀ := by
    have : g₀ ∈ asympKernel φ hφ' := htop ▸ Subgroup.mem_top g₀
    exact this
  have hlt : ∀ᶠ i in l', hsSq ((φ i g₀ : Matrix (n i) (n i) ℂ) - 1) < ε :=
    hg₀.eventually (gt_mem_nhds hε)
  obtain ⟨i, hi₁, hi₂⟩ := (hlt.and (hle h₀)).exists
  exact absurd hi₂ (not_le.mpr hi₁)

end Kernel

/-- **Reduction of the collapse to the absence of separated models.** -/
theorem collapses_of_no_separatedModel {G : Type u} [Group G] [IsSimpleGroup G]
    (h : SeparatedModel G → False) : Collapses G := by
  classical
  by_contra hcon
  have hcon' : ∃ (g₀ : G) (ε : ℝ), 0 < ε ∧ ∀ (F : Finset G) (δ : ℝ), 0 < δ →
      ∃ (d : ℕ) (φ : G → Matrix.unitaryGroup (Fin d) ℂ),
        (∀ a ∈ F, ∀ b ∈ F,
          hsSq ((φ (a * b) : Matrix (Fin d) (Fin d) ℂ) - (φ a).1 * (φ b).1) ≤ δ) ∧
        ε ≤ hsSq ((φ g₀ : Matrix (Fin d) (Fin d) ℂ) - 1) := by
    by_contra hno
    refine hcon fun g ε hε ↦ ?_
    by_contra hF
    refine hno ⟨g, ε, hε, fun F δ hδ ↦ ?_⟩
    by_contra hd
    refine hF ⟨F, δ, hδ, fun d φ hφ ↦ ?_⟩
    by_contra hlt
    exact hd ⟨d, φ, hφ, not_lt.mp hlt⟩
  obtain ⟨g₀, ε, hε, hbad⟩ := hcon'
  -- one bad model for every finite test set and every tolerance `1 / (k + 1)`
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k ↦ Nat.one_div_pos_of_nat
  choose d φ hmul hsep using fun p : Finset G × ℕ ↦ hbad p.1 _ (hpos p.2)
  have hφ : AsympMul (n := fun p ↦ Fin (d p)) (atTop : Filter (Finset G × ℕ)) φ := by
    intro a b
    have hsnd : Tendsto (fun p : Finset G × ℕ ↦ p.2) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_snd
    have hlim : Tendsto (fun p : Finset G × ℕ ↦ 1 / ((p.2 : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hsnd
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun p ↦ hsSq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop ((({a, b} : Finset G), 0) : Finset G × ℕ)] with p hp
    have hsub : ({a, b} : Finset G) ⊆ p.1 := hp.1
    exact hmul p a (hsub (by simp)) b (hsub (by simp))
  exact h
    { ι := Finset G × ℕ
      l := atTop
      neBot := inferInstance
      d := d
      φ := φ
      mul := hφ
      sep := fun g hg ↦ separated_of_isSimpleGroup φ hφ hε
        (Eventually.of_forall fun p ↦ hsep p) hg }

/-! ### Matrices indexed by an arbitrary finite type -/

theorem frobSq_submatrix_equiv {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m']
    [Fintype n'] (A : Matrix m n ℂ) (e : m' ≃ m) (f : n' ≃ n) :
    frobSq (A.submatrix e f) = frobSq A := by
  unfold frobSq
  simp only [Matrix.submatrix_apply]
  rw [← e.sum_comp fun i ↦ ∑ j, ‖A i j‖ ^ 2]
  exact Finset.sum_congr rfl fun i _ ↦ f.sum_comp fun j ↦ ‖A (e i) j‖ ^ 2

theorem hsSq_submatrix_equiv {n n' : Type*} [Fintype n] [Fintype n'] (A : Matrix n n ℂ)
    (e : n' ≃ n) : hsSq (A.submatrix e e) = hsSq A := by
  unfold hsSq
  rw [frobSq_submatrix_equiv, Fintype.card_congr e]

/-- The collapse for matrices indexed by any finite type. -/
theorem Collapses.fintype {G : Type*} [Group G] (h : Collapses G) (g : G) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧
      ∀ (n : Type) [Fintype n] [DecidableEq n] (φ : G → Matrix.unitaryGroup n ℂ),
        (∀ a ∈ F, ∀ b ∈ F, hsSq ((φ (a * b) : Matrix n n ℂ) - (φ a).1 * (φ b).1) ≤ δ) →
        hsSq ((φ g : Matrix n n ℂ) - 1) < ε := by
  obtain ⟨F, δ, hδ, hF⟩ := h g ε hε
  refine ⟨F, δ, hδ, fun n _ _ φ hφ ↦ ?_⟩
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  have hu : ∀ a, (φ a).1.submatrix e e ∈ Matrix.unitaryGroup (Fin (Fintype.card n)) ℂ := by
    intro a
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp (φ a).2, Matrix.submatrix_one_equiv]
  have h1 := hF (Fintype.card n) (fun a ↦ ⟨(φ a).1.submatrix e e, hu a⟩) fun a ha b hb ↦ by
    have h2 : (φ (a * b)).1.submatrix e e - (φ a).1.submatrix e e * (φ b).1.submatrix e e =
        ((φ (a * b)).1 - (φ a).1 * (φ b).1).submatrix e e := by
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_sub]; rfl
    show hsSq ((φ (a * b)).1.submatrix e e -
      (φ a).1.submatrix e e * (φ b).1.submatrix e e) ≤ δ
    rw [h2, hsSq_submatrix_equiv]
    exact hφ a ha b hb
  have h3 : (φ g).1.submatrix e e - 1 = ((φ g).1 - 1).submatrix e e := by
    rw [Matrix.submatrix_sub]
    show _ = (φ g).1.submatrix e e - (1 : Matrix n n ℂ).submatrix e e
    rw [Matrix.submatrix_one_equiv]
  have h4 : hsSq ((φ g).1.submatrix e e - 1) < ε := h1
  rwa [h3, hsSq_submatrix_equiv] at h4

end TwoTapes
end GroupApproximation
