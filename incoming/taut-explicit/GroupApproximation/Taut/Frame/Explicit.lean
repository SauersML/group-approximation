import GroupApproximation.Kazhdan.KazhdanComplex
import GroupApproximation.Taut.Frame.MainTwo
import GroupApproximation.Taut.Lattice.Orientation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The rigidity theorems, stated with explicit definitions only

The two theorems at the end follow from `Taut.allGroups` and `Taut.theoremOne`. All that their
statements use, besides Mathlib, is defined in the first part of this file: the hyperbolic distance
is a formula on the unit ball, an isometry is a map of the ball, the integrability of a coupling is
stated with a cocycle, and property (T) with unitary representations on complex Hilbert spaces.

The second part goes from these definitions to those of the library. The equation for the family of
isometries has the two groups in the other order there, so the family is replaced by its inverse;
`measurable_symm_apply` shows that this is measurable too. `isomEquiv` is the isomorphism of the two
isometry groups. It is a homeomorphism, so it carries Haar measures and lattices along.

In `measureEquivalent_quaternionic_lattice` it is a hypothesis that some torsion-free cocompact lattice
in `Sp(n,1)` has Kazhdan's property (T). All of them have it (B. Kostant, D. Kazhdan), which is not
proved here.
-/


set_option autoImplicit false

open MeasureTheory
open scoped ENNReal Matrix Quaternion

namespace HyperbolicLatticeCouplings

universe u

/-! ### Hyperbolic space and its groups

`K` is `ℂ` or `ℍ` in the theorems. Scalars act on columns from the right, matrices from the left. -/

section Space

/-- Columns of length `n` over `K`, with the Euclidean norm. -/
abbrev Vec (K : Type*) [NormedDivisionRing K] (n : ℕ) : Type _ := EuclideanSpace K (Fin n)

/-- Hyperbolic space of dimension `n` over `K`, as a set: the open unit ball. -/
abbrev hypSpace (K : Type*) [NormedDivisionRing K] (n : ℕ) : Set (Vec K n) := Metric.ball 0 1

variable {K : Type*} [NormedDivisionRing K] {n : ℕ}

/-- The column `(1, x)` of length `n + 1`. A point `x` of the ball stands for the line through it. -/
def column (x : Vec K n) : Fin (n + 1) → K := Fin.cons (α := fun _ => K) 1 fun i => x i

variable [StarRing K]

/-- The hyperbolic form `X₀* Y₀ - X₁* Y₁ - ... - Xₙ* Yₙ`, where `*` is the conjugation of `K`. -/
def form (X Y : Fin (n + 1) → K) : K :=
  star (X 0) * Y 0 - ∑ i : Fin n, star (X i.succ) * Y i.succ

/-- The hyperbolic distance of two points `x`, `y` of the ball. Its hyperbolic cosine is
`|1 - ∑ xᵢ* yᵢ| / (√(1 - |x|²) √(1 - |y|²))`; the numerator is the form of `(1, x)` and `(1, y)`. -/
noncomputable def hypDist (x y : Vec K n) : ℝ :=
  Real.arcosh (‖form (column x) (column y)‖ / (√(1 - ‖x‖ ^ 2) * √(1 - ‖y‖ ^ 2)))

variable (K n) in
/-- The group `O(n,1)`, `U(n,1)` or `Sp(n,1)`: the invertible matrices over `K` with `n + 1` rows that
preserve the hyperbolic form. -/
def hypGroup : Subgroup (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ where
  carrier := {g | ∀ X Y : Fin (n + 1) → K, form (g.1 *ᵥ X) (g.1 *ᵥ Y) = form X Y}
  one_mem' := by
    change ∀ X Y : Fin (n + 1) → K,
      form ((1 : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ).1 *ᵥ X)
        ((1 : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ).1 *ᵥ Y) = form X Y
    intro X Y
    rw [Units.val_one, Matrix.one_mulVec, Matrix.one_mulVec]
  mul_mem' := by
    intro g h hg hh
    have hg' : ∀ X Y : Fin (n + 1) → K, form (g.1 *ᵥ X) (g.1 *ᵥ Y) = form X Y := hg
    have hh' : ∀ X Y : Fin (n + 1) → K, form (h.1 *ᵥ X) (h.1 *ᵥ Y) = form X Y := hh
    change ∀ X Y : Fin (n + 1) → K, form ((g * h).1 *ᵥ X) ((g * h).1 *ᵥ Y) = form X Y
    intro X Y
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg', hh']
  inv_mem' := by
    intro g hg
    have hg' : ∀ X Y : Fin (n + 1) → K, form (g.1 *ᵥ X) (g.1 *ᵥ Y) = form X Y := hg
    change ∀ X Y : Fin (n + 1) → K, form (g⁻¹.1 *ᵥ X) (g⁻¹.1 *ᵥ Y) = form X Y
    intro X Y
    rw [← hg' (g⁻¹.1 *ᵥ X) (g⁻¹.1 *ᵥ Y), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Units.mul_inv, Matrix.one_mulVec, Matrix.one_mulVec]

/-- The action of the group on the ball: `act g x` is the point `y` for which `(1, y)` spans the same
line as `g (1, x)`. The entries of `g (1, x)` below the top one are divided by the top one. -/
noncomputable def act (g : hypGroup K n) (x : Vec K n) : Vec K n :=
  WithLp.toLp 2 fun i : Fin n => (g.1.1 *ᵥ column x) i.succ * ((g.1.1 *ᵥ column x) 0)⁻¹

/-- `T` maps hyperbolic space isometrically onto itself. Its values outside the ball don't matter. -/
def IsHypIsometry (T : Vec K n → Vec K n) : Prop :=
  Set.BijOn T (hypSpace K n) (hypSpace K n) ∧
    ∀ x ∈ hypSpace K n, ∀ y ∈ hypSpace K n, hypDist (T x) (T y) = hypDist x y

/-- `Γ` is a torsion-free cocompact lattice: it is discrete, has no element of finite order except
`1`, and the translates of some compact subset of hyperbolic space cover the space. -/
structure IsUniformLattice (Γ : Subgroup (hypGroup K n)) : Prop where
  discrete : DiscreteTopology Γ
  torsionFree : ∀ g ∈ Γ, IsOfFinOrder g → g = 1
  cocompact : ∃ C : Set (Vec K n), IsCompact C ∧ C ⊆ hypSpace K n ∧
    ∀ y ∈ hypSpace K n, ∃ g ∈ Γ, act g y ∈ C

variable (K n) in
/-- The isometry group of hyperbolic space: all maps of the ball onto itself, one to one, that keep the
hyperbolic distance. -/
def isomGroup : Subgroup (Equiv.Perm (hypSpace K n)) where
  carrier := {T | ∀ x y : hypSpace K n, hypDist (T x).1 (T y).1 = hypDist x.1 y.1}
  one_mem' := by
    change ∀ x y : hypSpace K n, hypDist x.1 y.1 = hypDist x.1 y.1
    exact fun _ _ => rfl
  mul_mem' := by
    intro S T hS hT
    have hS' : ∀ x y : hypSpace K n, hypDist (S x).1 (S y).1 = hypDist x.1 y.1 := hS
    have hT' : ∀ x y : hypSpace K n, hypDist (T x).1 (T y).1 = hypDist x.1 y.1 := hT
    change ∀ x y : hypSpace K n, hypDist (S (T x)).1 (S (T y)).1 = hypDist x.1 y.1
    exact fun x y => (hS' (T x) (T y)).trans (hT' x y)
  inv_mem' := by
    intro T hT
    have hT' : ∀ x y : hypSpace K n, hypDist (T x).1 (T y).1 = hypDist x.1 y.1 := hT
    change ∀ x y : hypSpace K n, hypDist (T.symm x).1 (T.symm y).1 = hypDist x.1 y.1
    intro x y
    rw [← hT' (T.symm x) (T.symm y), Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The topology of pointwise convergence on the isometry group. -/
instance isomTopology : TopologicalSpace (isomGroup K n) :=
  TopologicalSpace.induced (fun T (x : hypSpace K n) => (T.1 x).1) inferInstance

/-- The Borel sets of the isometry group. -/
instance isomMeasurableSpace : MeasurableSpace (isomGroup K n) := borel (isomGroup K n)

end Space

/-- `Γ` is a lattice in the group `G` with Haar measure `μ`: it is discrete, and some set of finite
measure meets every coset `g Γ`. -/
structure IsLattice {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] (μ : Measure G)
    (Γ : Subgroup G) : Prop where
  discrete : DiscreteTopology Γ
  covolume : ∃ F : Set G, MeasurableSet F ∧ μ F ≠ ∞ ∧ ∀ g : G, ∃ γ ∈ Γ, g * γ ∈ F

/-! ### Couplings -/

section Couplings

variable (A B : Type*) [Group A] [Group B] {Ω : Type*} [MeasurableSpace Ω] [MulAction (A × B) Ω]

/-- `Y` is a fundamental domain of finite measure for the group `A`: almost every point is moved into
`Y` by exactly one element of `A`. -/
structure IsLeftDomain (m : Measure Ω) (Y : Set Ω) : Prop where
  measurableSet : MeasurableSet Y
  measure_ne_top : m Y ≠ ∞
  existsUnique : ∀ᵐ ω ∂m, ∃! a : A, (a, (1 : B)) • ω ∈ Y

/-- `X` is a fundamental domain of finite measure for the group `B`: almost every point is moved into
`X` by exactly one element of `B`. -/
structure IsRightDomain (m : Measure Ω) (X : Set Ω) : Prop where
  measurableSet : MeasurableSet X
  measure_ne_top : m X ≠ ∞
  existsUnique : ∀ᵐ ω ∂m, ∃! b : B, ((1 : A), b) • ω ∈ X

/-- `(Ω, m)` is a *coupling* of `A` and `B`: the two groups act on it, commuting with each other and
preserving the measure `m`, which is not zero, and each has a fundamental domain of finite measure. -/
structure IsCoupling (m : Measure Ω) : Prop where
  measurePreserving : ∀ g : A × B, MeasurePreserving (fun ω : Ω => g • ω) m m
  ne_zero : m ≠ 0
  left : ∃ Y : Set Ω, IsLeftDomain A B m Y
  right : ∃ X : Set Ω, IsRightDomain A B m X

/-- The coupling is *ergodic*: every invariant measurable set or its complement has measure zero. -/
def IsErgodic (m : Measure Ω) : Prop :=
  ∀ E : Set Ω, MeasurableSet E → (∀ (g : A × B) (ω : Ω), g • ω ∈ E ↔ ω ∈ E) → m E = 0 ∨ m Eᶜ = 0

/-- The word length of `g`: the least length of a list of elements of `S` with product `g`. -/
noncomputable def wordLength {G : Type*} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf {k : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.prod = g ∧ l.length = k}

/-- The finite set `S` generates the group and contains the inverses of its elements. -/
def IsSymmetricGenerating {G : Type*} [Group G] (S : Finset G) : Prop :=
  (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤

/-- The cocycle `A × X → B` is integrable for some fundamental domain `X` of `B`. For `a` in `A` and
almost every `ω` in `X` there is exactly one element `c a ω` of `B` that brings `a ω` back into `X`; its
word length is an integrable function on `X`, for every `a`. -/
def IsRightIntegrable (m : Measure Ω) : Prop :=
  ∃ (S : Finset B) (X : Set Ω) (c : A → Ω → B), IsSymmetricGenerating S ∧ IsRightDomain A B m X ∧
    ∀ a : A, (∀ᵐ ω ∂m.restrict X, (a, c a ω) • ω ∈ X) ∧
      ∫⁻ ω in X, (wordLength S (c a ω) : ℝ≥0∞) ∂m ≠ ∞

/-- The same with the two groups exchanged: the cocycle `B × Y → A` is integrable for some fundamental
domain `Y` of `A`. -/
def IsLeftIntegrable (m : Measure Ω) : Prop :=
  ∃ (S : Finset A) (Y : Set Ω) (c : B → Ω → A), IsSymmetricGenerating S ∧ IsLeftDomain A B m Y ∧
    ∀ b : B, (∀ᵐ ω ∂m.restrict Y, (c b ω, b) • ω ∈ Y) ∧
      ∫⁻ ω in Y, (wordLength S (c b ω) : ℝ≥0∞) ∂m ≠ ∞

/-- The coupling is *integrable*: both cocycles are, each for a suitable fundamental domain. -/
def IsIntegrable (m : Measure Ω) : Prop := IsRightIntegrable A B m ∧ IsLeftIntegrable A B m

end Couplings

/-- `A` and `B` are *measure equivalent*: there is a coupling of the two groups on a standard Borel
space. -/
def MeasureEquivalent (A B : Type) [Group A] [Group B] : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : MulAction (A × B) Ω)
    (m : Measure Ω), IsCoupling A B m

/-- The coupling `(Ω, m)` of `Γ` with itself is *given by isometries*: there is a measurable family of
isometries `Φ ω` of hyperbolic space with `Φ ((g, h) ω) = g ∘ Φ ω ∘ h⁻¹` for all `g`, `h` in `Γ` and
almost every `ω`. Measurable means that `ω ↦ Φ ω y` is a Borel function for every point `y`. That the
family is unique is not stated. -/
def IsGivenByIsometries {K : Type*} [NormedDivisionRing K] [StarRing K] {n : ℕ}
    (Γ : Subgroup (hypGroup K n)) {Ω : Type*} [MeasurableSpace Ω] [MulAction (Γ × Γ) Ω]
    (m : Measure Ω) : Prop :=
  ∃ Φ : Ω → Vec K n → Vec K n,
    (∀ ω, IsHypIsometry (Φ ω)) ∧
    (∀ y ∈ hypSpace K n, ∀ U : Set (Vec K n), IsOpen U → MeasurableSet {ω | Φ ω y ∈ U}) ∧
    ∀ g h : Γ, ∀ᵐ ω ∂m, ∀ y ∈ hypSpace K n, Φ ((g, h) • ω) (act h.1 y) = act g.1 (Φ ω y)

/-! ### Property (T) -/

/-- A Kazhdan pair `(Q, ε)` for a discrete group `G`: `ε > 0`, and every unitary representation of `G`
on a complex Hilbert space that has a unit vector moved by less than `ε` by each element of the finite
set `Q` has a nonzero invariant vector. -/
def IsKazhdanPair (G : Type) [Group G] (Q : Finset G) (ε : ℝ) : Prop :=
  0 < ε ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E],
      ∀ ρ : G →* (E ≃ₗᵢ[ℂ] E), ∀ x : E, ‖x‖ = 1 → (∀ q ∈ Q, ‖ρ q x - x‖ < ε) →
        ∃ y : E, y ≠ 0 ∧ ∀ g : G, ρ g y = y

/-- Kazhdan's property (T) for a discrete group: there is a Kazhdan pair. -/
def HasPropertyT (G : Type) [Group G] : Prop := ∃ (Q : Finset G) (ε : ℝ), IsKazhdanPair G Q ε


/-! ### From these definitions to those of the library -/

open GroupApproximation

section Couplings

variable {A B : Type*} [Group A] [Group B] {Ω : Type*} [MeasurableSpace Ω] [MulAction (A × B) Ω]
  {m : Measure Ω}

theorem IsLeftDomain.toTaut {Y : Set Ω} (h : IsLeftDomain A B m Y) : Taut.IsLeftDomain A B m Y :=
  ⟨h.measurableSet, h.measure_ne_top, h.existsUnique⟩

theorem IsRightDomain.toTaut {X : Set Ω} (h : IsRightDomain A B m X) :
    Taut.IsRightDomain A B m X :=
  ⟨h.measurableSet, h.measure_ne_top, h.existsUnique⟩

theorem IsCoupling.toTaut (h : IsCoupling A B m) : Taut.IsCoupling A B m :=
  ⟨fun g => (h.measurePreserving g).measurable, fun g => (h.measurePreserving g).map_eq, h.ne_zero,
    h.left.imp fun _ hY => hY.toTaut, h.right.imp fun _ hX => hX.toTaut⟩

theorem IsErgodic.toTaut (h : IsErgodic A B m) : Taut.IsErgodic A B m :=
  fun E hE hi => h E hE fun g ω => Set.ext_iff.1 (hi g) ω

theorem wordLength_eq {G : Type*} [Group G] (S : Finset G) (g : G) :
    wordLength S g = WordMetric.wordNorm (S : Set G) g := by
  have h : {k : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.prod = g ∧ l.length = k} =
      WordMetric.wordLengths (S : Set G) g := by
    ext k
    exact ⟨fun ⟨l, h1, h2, h3⟩ => ⟨l, ⟨fun x hx => Finset.mem_coe.2 (h1 x hx), h2⟩, h3⟩,
      fun ⟨l, h, h3⟩ => ⟨l, fun x hx => Finset.mem_coe.1 (h.letters x hx), h.prod_eq, h3⟩⟩
  exact congrArg sInf h

theorem IsRightIntegrable.toTaut (h : IsRightIntegrable A B m) : Taut.IsRightIntegrable A B m := by
  obtain ⟨S, X, c, hS, hX, hc⟩ := h
  refine ⟨S, X, ⟨fun x hx => hS.1 x hx, hS.2⟩, hX.toTaut, fun a => ?_⟩
  refine ne_top_of_le_ne_top (hc a).2 (lintegral_mono_ae ?_)
  filter_upwards [(hc a).1] with ω hω
  rw [wordLength_eq]
  exact iInf₂_le (c a ω) hω

theorem IsLeftIntegrable.toTaut (h : IsLeftIntegrable A B m) : Taut.IsLeftIntegrable A B m := by
  obtain ⟨S, Y, c, hS, hY, hc⟩ := h
  refine ⟨S, Y, ⟨fun x hx => hS.1 x hx, hS.2⟩, hY.toTaut, fun b => ?_⟩
  refine ne_top_of_le_ne_top (hc b).2 (lintegral_mono_ae ?_)
  filter_upwards [(hc b).1] with ω hω
  rw [wordLength_eq]
  exact iInf₂_le (c b ω) hω

theorem IsIntegrable.toTaut (h : IsIntegrable A B m) : Taut.IsIntegrable A B m :=
  ⟨h.1.toTaut, h.2.toTaut⟩

end Couplings

theorem HasPropertyT.toTaut {G : Type} [Group G] (h : HasPropertyT G) :
    HasKazhdanPropertyT.{0, 0} G :=
  hasKazhdanPropertyT_iff_complex.2 h

/-- If all functions `ω ↦ Θ ω y` are measurable, for a family of isometries `Θ ω`, then so are those
of the inverse maps. -/
theorem measurable_symm_apply {H : Type*} [MetricSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {Ω : Type*} [MeasurableSpace Ω] {Θ : Ω → (H ≃ᵢ H)}
    (h : ∀ y : H, Measurable fun ω => Θ ω y) (y : H) : Measurable fun ω => (Θ ω).symm y := by
  haveI : Nonempty H := ⟨y⟩
  have hd : ∀ (ω : Ω) (z : H), dist ((Θ ω).symm y) z = dist y (Θ ω z) := fun ω z => by
    rw [← (Θ ω).dist_eq, (Θ ω).apply_symm_apply]
  refine measurable_of_isOpen fun U hU => ?_
  have h1 : (fun ω => (Θ ω).symm y) ⁻¹' U =
      ⋃ (k : ℕ) (j : ℕ) (_ : Metric.ball (TopologicalSpace.denseSeq H k) (1 / ((j : ℝ) + 1)) ⊆ U),
        {ω | dist y (Θ ω (TopologicalSpace.denseSeq H k)) < 1 / ((j : ℝ) + 1)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    constructor
    · intro hω
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU _ hω
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
      obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq H).exists_dist_lt ((Θ ω).symm y)
        (Nat.one_div_pos_of_nat (α := ℝ) (n := j))
      refine ⟨k, j, fun w hw => hb ?_, by rwa [← hd]⟩
      rw [Metric.mem_ball] at hw ⊢
      rw [dist_comm] at hk
      have h2 := dist_triangle w (TopologicalSpace.denseSeq H k) ((Θ ω).symm y)
      linarith
    · rintro ⟨k, j, hb, hk⟩
      exact hb (by rwa [Metric.mem_ball, hd])
  rw [h1]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    measurableSet_lt (measurable_const.dist (h _)) measurable_const

section Space

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  [Taut.IsHypScalar K] {n : ℕ}

theorem hypDist_val (x y : Taut.Hyp K n) : hypDist x.val y.val = dist x y := by
  have h : form (column x.val) (column y.val) = 1 - Taut.hdot x.val y.val :=
    Taut.form_lift x.val y.val
  rw [Taut.Hyp.dist_eq, Taut.hdist, Taut.coshD, Taut.ch, Taut.ch, ← mul_inv, ← div_eq_mul_inv,
    hypDist, h]

omit [StarRing K] [InnerProductSpace ℝ K] [Taut.IsHypScalar K] in
theorem val_mem (x : Taut.Hyp K n) : x.val ∈ hypSpace K n := mem_ball_zero_iff.2 x.norm_lt

omit [StarRing K] [InnerProductSpace ℝ K] [Taut.IsHypScalar K] in
theorem exists_val {x : Vec K n} (hx : x ∈ hypSpace K n) : ∃ z : Taut.Hyp K n, z.val = x :=
  ⟨Taut.Hyp.mk x (mem_ball_zero_iff.1 hx), rfl⟩

theorem IsUniformLattice.toTaut {Γ : Subgroup (Taut.hypGroup K n)}
    (h : IsUniformLattice (K := K) (n := n) Γ) : Taut.IsUniformLattice Γ := by
  refine ⟨h.discrete, h.torsionFree, ?_⟩
  obtain ⟨C, hC, hCs, hcov⟩ := h.cocompact
  refine ⟨Taut.Hyp.val ⁻¹' C, ?_, fun y => hcov y.val (val_mem y)⟩
  have h1 : (Taut.Hyp.val : Taut.Hyp K n → Taut.V K n) '' (Taut.Hyp.val ⁻¹' C) = C := by
    refine Set.image_preimage_eq_of_subset ?_
    rw [Taut.range_hypVal]
    exact hCs
  rw [Taut.Hyp.isOpenEmbedding_val.isInducing.isCompact_iff, h1]
  exact hC

/-- An isometry of the hyperbolic space of the library as a map of columns. Outside the ball it is
the identity. -/
noncomputable def extend (T : Taut.Hyp K n ≃ᵢ Taut.Hyp K n) (x : Vec K n) : Vec K n :=
  if hx : ‖x‖ < 1 then (T (Taut.Hyp.mk x hx)).val else x

theorem extend_val (T : Taut.Hyp K n ≃ᵢ Taut.Hyp K n) (x : Taut.Hyp K n) :
    extend T x.val = (T x).val := dif_pos x.norm_lt

theorem isHypIsometry_extend (T : Taut.Hyp K n ≃ᵢ Taut.Hyp K n) : IsHypIsometry (extend T) := by
  refine ⟨⟨fun x hx => ?_, fun x hx y hy h => ?_, fun y hy => ?_⟩, fun x hx y hy => ?_⟩
  · obtain ⟨z, rfl⟩ := exists_val hx
    rw [extend_val]
    exact val_mem _
  · obtain ⟨z, rfl⟩ := exists_val hx
    obtain ⟨w, rfl⟩ := exists_val hy
    rw [extend_val, extend_val] at h
    exact congrArg Taut.Hyp.val (T.injective (Taut.Hyp.val_injective h))
  · obtain ⟨w, rfl⟩ := exists_val hy
    exact ⟨(T.symm w).val, val_mem _, by rw [extend_val, T.apply_symm_apply]⟩
  · obtain ⟨z, rfl⟩ := exists_val hx
    obtain ⟨w, rfl⟩ := exists_val hy
    rw [extend_val, extend_val, hypDist_val, hypDist_val, T.dist_eq]

theorem isGivenByIsometries_of_taut {Γ : Subgroup (Taut.hypGroup K n)} {Ω : Type*}
    [MeasurableSpace Ω] [act' : MulAction (Γ × Γ) Ω] {m : Measure Ω}
    (h : Taut.IsGivenByIsometries Γ Γ (Taut.Hyp K n) m) :
    @IsGivenByIsometries K _ _ n Γ Ω _ act' m := by
  obtain ⟨Θ, hΘ, he⟩ := h
  have key : ∀ g h : Γ, ∀ᵐ ω ∂m, ∀ y ∈ hypSpace K n,
      extend (Θ ((g, h) • ω)).symm (Taut.frac h.1 y) = Taut.frac g.1 (extend (Θ ω).symm y) := by
    intro g h
    filter_upwards [he g h] with ω hω y hy
    obtain ⟨z, rfl⟩ := exists_val hy
    have h1 : (Θ ((g, h) • ω)).symm (h • z) = g • (Θ ω).symm z := by
      rw [IsometryEquiv.symm_apply_eq, hω, (Θ ω).apply_symm_apply]
    exact (extend_val _ (h • z)).trans ((congrArg Taut.Hyp.val h1).trans
      (congrArg (Taut.frac g.1) (extend_val (Θ ω).symm z).symm))
  refine ⟨fun ω => extend (Θ ω).symm, fun ω => isHypIsometry_extend _, fun y hy U hU => ?_, key⟩
  obtain ⟨z, rfl⟩ := exists_val hy
  have h1 : MeasurableSet (Taut.Hyp.val ⁻¹' U : Set (Taut.Hyp K n)) :=
    (hU.preimage Taut.Hyp.continuous_val).measurableSet
  have h2 : {ω | extend (Θ ω).symm z.val ∈ U} =
      (fun ω => (Θ ω).symm z) ⁻¹' (Taut.Hyp.val ⁻¹' U) := by
    ext ω
    rw [Set.mem_setOf_eq, extend_val]
    rfl
  change MeasurableSet {ω | extend (Θ ω).symm z.val ∈ U}
  rw [h2]
  exact measurable_symm_apply hΘ z h1

/-- The integrable case, for all three kinds of scalars. -/
theorem integrable_of_taut (hn : 2 ≤ n) (hN : 4 ≤ n * Module.finrank ℝ K)
    {Γ : Subgroup (Taut.hypGroup K n)} (hΓ : IsUniformLattice (K := K) (n := n) Γ)
    (hO : Taut.OrientedInChart Γ (Taut.Hyp.val : Taut.Hyp K n → Taut.V K n)) {Ω : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] {act' : MulAction (Γ × Γ) Ω} {m : Measure Ω}
    (hm : IsCoupling Γ Γ m) (he : IsErgodic Γ Γ m) (hi : IsIntegrable Γ Γ m) :
    @IsGivenByIsometries K _ _ n Γ Ω _ act' m :=
  isGivenByIsometries_of_taut
    (Taut.theoremOne K n hn hN Γ hΓ.toTaut hO Ω m hm.toTaut he.toTaut hi.toTaut)

end Space

theorem MeasureEquivalent.toTaut {A B : Type} [Group A] [Group B] (h : MeasureEquivalent A B) :
    Taut.MeasureEquivalent A B := by
  obtain ⟨Ω, mΩ, sb, act, m, hm⟩ := h
  exact ⟨Ω, mΩ, sb, act, m, hm.toTaut⟩

/-- An isomorphism of groups that is a homeomorphism carries lattices to lattices. -/
theorem IsLattice.map {G G' : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [BorelSpace G']
    {μ : Measure G} {Γ : Subgroup G} (h : IsLattice μ Γ) (e : G ≃* G') (he : Continuous e)
    (he' : Continuous e.symm) : IsLattice (μ.map e) (Γ.map (e : G →* G')) := by
  obtain ⟨F, hF, hFμ, hFc⟩ := h.covolume
  haveI := h.discrete
  have h1 : ∀ g : Γ.map (e : G →* G'), e.symm g.1 ∈ Γ := by
    rintro ⟨_, γ, hγ, rfl⟩
    change e.symm (e γ) ∈ Γ
    rw [e.symm_apply_apply]
    exact hγ
  have hc : Continuous fun g : Γ.map (e : G →* G') => (⟨e.symm g.1, h1 g⟩ : Γ) :=
    (he'.comp continuous_subtype_val).subtype_mk _
  refine ⟨DiscreteTopology.of_continuous_injective hc fun a b hab =>
    Subtype.ext (e.symm.injective (congrArg Subtype.val hab)), e.symm ⁻¹' F,
    he'.measurable hF, ?_, fun g => ?_⟩
  · have h2 : e ⁻¹' (e.symm ⁻¹' F) = F := by
      ext g
      change e.symm (e g) ∈ F ↔ g ∈ F
      rw [e.symm_apply_apply]
    rw [Measure.map_apply he.measurable (he'.measurable hF), h2]
    exact hFμ
  · obtain ⟨γ, hγ, hg⟩ := hFc (e.symm g)
    refine ⟨e γ, Subgroup.mem_map_of_mem (e : G →* G') hγ, ?_⟩
    change e.symm (g * e γ) ∈ F
    rw [map_mul, e.symm_apply_apply]
    exact hg

section Isometries

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  [Taut.IsHypScalar K] {n : ℕ}

theorem toEquiv_mem (S : Taut.Hyp K n ≃ᵢ Taut.Hyp K n) :
    (S.toEquiv : Equiv.Perm (hypSpace K n)) ∈ isomGroup K n := by
  have h : ∀ x y : Taut.Hyp K n, hypDist (S x).val (S y).val = hypDist x.val y.val := fun x y => by
    rw [hypDist_val, hypDist_val, S.dist_eq]
  exact h

theorem isometry_of_mem {T : Equiv.Perm (hypSpace K n)} (hT : T ∈ isomGroup K n) :
    Isometry (fun x : Taut.Hyp K n => (T x : Taut.Hyp K n)) := by
  have h : ∀ x y : hypSpace K n, hypDist (T x).1 (T y).1 = hypDist x.1 y.1 := hT
  exact isometry_iff_dist_eq.2 fun x y =>
    (hypDist_val (T x) (T y)).symm.trans ((h x y).trans (hypDist_val x y))

variable (K n) in
/-- The group of the isometries of the ball is the isometry group of the hyperbolic space of the
library. -/
noncomputable def isomEquiv : isomGroup K n ≃* (Taut.Hyp K n ≃ᵢ Taut.Hyp K n) where
  toFun T := ⟨T.1, isometry_of_mem T.2⟩
  invFun S := ⟨S.toEquiv, toEquiv_mem S⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem continuous_isomEquiv : Continuous (isomEquiv K n) := by
  refine Taut.IsomGroup.continuous_iff.2 fun x => ?_
  rw [Taut.Hyp.isOpenEmbedding_val.isInducing.continuous_iff]
  have h : Continuous fun (T : isomGroup K n) (y : hypSpace K n) => (T.1 y).1 :=
    continuous_induced_dom
  exact continuous_pi_iff.1 h x

theorem continuous_isomEquiv_symm : Continuous (isomEquiv K n).symm :=
  continuous_induced_rng.2 (continuous_pi fun x =>
    Taut.Hyp.continuous_val.comp (Taut.IsomGroup.continuous_eval (X := Taut.Hyp K n) x))

instance : BorelSpace (isomGroup K n) := ⟨rfl⟩

instance : IsTopologicalGroup (isomGroup K n) :=
  Topology.IsInducing.topologicalGroup (isomEquiv K n)
    (Homeomorph.mk (isomEquiv K n).toEquiv continuous_isomEquiv continuous_isomEquiv_symm).isInducing

end Isometries

/-- The statement on all groups, from the one of the library. -/
theorem measureEquivalent_of_taut {n : ℕ} (hn : 2 ≤ n) {Δ : Subgroup (Taut.hypGroup ℍ n)}
    (hΔ : IsUniformLattice (K := ℍ) (n := n) Δ) (hT : HasPropertyT Δ)
    (μ : Measure (isomGroup ℍ n)) [μ.IsHaarMeasure] {Γ : Subgroup (isomGroup ℍ n)}
    (hΓ : IsLattice μ Γ) (Λ : Type) [Group Λ] [Countable Λ] (h : MeasureEquivalent Λ Γ) :
    ∃ ρ : Λ →* isomGroup ℍ n, Finite ρ.ker ∧ IsLattice μ ρ.range := by
  have he := continuous_isomEquiv (K := ℍ) (n := n)
  have he' := continuous_isomEquiv_symm (K := ℍ) (n := n)
  haveI : (μ.map (isomEquiv ℍ n)).IsHaarMeasure := (isomEquiv ℍ n).isHaarMeasure_map μ he he'
  have h1 := hΓ.map (isomEquiv ℍ n) he he'
  obtain ⟨ρ, hρ, hρL⟩ := Taut.allGroups hn hΔ.toTaut hT.toTaut (μ.map (isomEquiv ℍ n)) Λ _
    ⟨h1.discrete, h1.covolume⟩ (h.toTaut.congr_right ((isomEquiv ℍ n).subgroupMap Γ))
  refine ⟨((isomEquiv ℍ n).symm : _ →* isomGroup ℍ n).comp ρ, ?_, ?_⟩
  · have h2 : (((isomEquiv ℍ n).symm : _ →* isomGroup ℍ n).comp ρ).ker = ρ.ker := by
      ext l
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
      exact (isomEquiv ℍ n).symm.map_eq_one_iff
    rw [h2]
    exact hρ
  · have h2 : IsLattice (μ.map (isomEquiv ℍ n)) ρ.range := ⟨hρL.discrete, hρL.covolume⟩
    have h3 := h2.map (isomEquiv ℍ n).symm he' he
    have h4 : (isomEquiv ℍ n).symm ∘ (isomEquiv ℍ n) = id :=
      funext (isomEquiv ℍ n).symm_apply_apply
    rw [Measure.map_map he'.measurable he.measurable, h4, Measure.map_id, MonoidHom.map_range] at h3
    exact h3

/-! ### The theorems -/

/-- **All groups that are measure equivalent to a lattice.** Let `n ≥ 2`, and let some torsion-free
cocompact lattice in `Sp(n,1)` have Kazhdan's property (T). Let `Γ` be any lattice in the isometry group
of the quaternionic hyperbolic space of dimension `n`, and let `Λ` be a countable group that is measure
equivalent to `Γ`. Then `Λ` has a homomorphism to the isometry group with finite kernel whose image is a
lattice. -/
theorem measureEquivalent_quaternionic_lattice {n : ℕ} (hn : 2 ≤ n)
    (hT : ∃ Δ : Subgroup (hypGroup ℍ n), IsUniformLattice Δ ∧ HasPropertyT Δ)
    (μ : Measure (isomGroup ℍ n)) [μ.IsHaarMeasure] (Γ : Subgroup (isomGroup ℍ n))
    (hΓ : IsLattice μ Γ) (Λ : Type) [Group Λ] [Countable Λ] (h : MeasureEquivalent Λ Γ) :
    ∃ ρ : Λ →* isomGroup ℍ n, Finite ρ.ker ∧ IsLattice μ ρ.range :=
  hT.elim fun _ hΔ => measureEquivalent_of_taut hn hΔ.1 hΔ.2 μ hΓ Λ h

/-- **Complex hyperbolic spaces.** Let `n ≥ 2` and let `Γ` be a torsion-free cocompact lattice in
`U(n,1)`. Every integrable ergodic coupling of `Γ` with itself is given by isometries. -/
theorem complex_integrable {n : ℕ} (hn : 2 ≤ n) (Γ : Subgroup (hypGroup ℂ n))
    (hΓ : IsUniformLattice Γ) {Ω : Type u} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MulAction (Γ × Γ) Ω] (m : Measure Ω) (hm : IsCoupling Γ Γ m) (he : IsErgodic Γ Γ m)
    (hi : IsIntegrable Γ Γ m) : IsGivenByIsometries Γ m :=
  integrable_of_taut hn (by rw [Complex.finrank_real_complex]; omega) hΓ
    (fun g => Taut.orientedAction_complex n g.1) hm he hi

end HyperbolicLatticeCouplings
