import GroupApproximation.NaiveEntropy.Statement
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Sofic entropy

The definition of T. Meyerovitch, *Positive sofic entropy implies finite stabilizer*, arXiv:1504.08137, Section 2,
which follows T. Austin, *Additivity properties of sofic entropy and measures on model spaces*, arXiv:1510.02392.

* `χ = {0,1}^ℕ` is `Cantor`, with the metric `cantorDist a b = 2^{-m}`, where `m` is the first place at which `a` and
  `b` differ.  The group `G` acts on `χ^G` by the shift `(g x)_h = x_{g⁻¹ h}`.
* A *sofic approximation* is a sequence of maps `ξ n` from `G` to the permutations of finite sets `V n`.  For each
  finite `F ⊆ G` and `ε > 0` all but finitely many of them are `(F, ε)`-approximations (`IsApproximation`).
* For `z ∈ χ^V` the *pullback name* of `z` at `v` is the point of `χ^G` whose coordinate at `g⁻¹` is `z (ξ g v)`.  The
  *empirical distribution* of `z` is the mean of the point masses at the pullback names.
* For a weak-* neighbourhood `O` of `μ` the *good models* are the `z` whose empirical distribution lies in `O`.
* The sofic entropy of a measure `μ` on `χ^G` is
  `sup_{δ > 0} inf_O limsup_n (1 / |V n|) log sep_δ (good models)`,
  where `sep_δ` is the largest number of points with pairwise mean distance at least `δ`, and `log 0 = -∞`.

An action of `G` on `(X, μ)` and a measurable map `φ : X → χ` give the equivariant map `itinerary G φ : X → χ^G`.  On a
standard Borel space `X` there is a `φ` for which it is an embedding (`exists_measurableEmbedding_itinerary`).  Then
`(X, μ)` is isomorphic to `χ^G` with the image of `μ`, and the sofic entropy of the action is that of the image measure.
Meyerovitch and Austin say that it does not depend on the choice of `φ`; this is not proved here, and the theorems are
stated for every measurable `φ`, so for each such embedding too.

Meyerovitch assumes that the approximations are symmetric, `ξ g⁻¹ = (ξ g)⁻¹` on `F`.  This is not assumed here, so there
are more approximations.  It is assumed that no `V n` is empty.
-/

set_option autoImplicit false

namespace SoficEntropy

open MeasureTheory Filter Topology

open scoped ENNReal

/-- The alphabet `χ = {0,1}^ℕ`. -/
abbrev Cantor : Type := ℕ → Bool

open Classical in
/-- The metric of `χ`: `2^{-m}`, where `m` is the first place at which `a` and `b` differ, and `0` if `a = b`. -/
noncomputable def cantorDist (a b : Cantor) : ℝ :=
  if a = b then 0 else (1 / 2) ^ PiNat.firstDiff a b

/-! ### Sofic approximations -/

/-- `ξ` is an `(F, ε)`-approximation of the group `G`: for `g, h ∈ F` the maps `ξ g ∘ ξ h` and `ξ (g h)` differ on less
than the part `ε` of `V`, and for `g ∈ F`, `g ≠ 1`, the map `ξ g` fixes less than the part `ε` of `V`. -/
def IsApproximation {G V : Type} [Group G] [Fintype V] (F : Finset G) (ε : ℝ) (ξ : G → Equiv.Perm V) : Prop :=
  (∀ g ∈ F, ∀ h ∈ F, (({v : V | ξ g (ξ h v) ≠ ξ (g * h) v} : Set V).ncard : ℝ) / Fintype.card V < ε) ∧
    ∀ g ∈ F, g ≠ 1 → (({v : V | ξ g v = v} : Set V).ncard : ℝ) / Fintype.card V < ε

/-- A sofic approximation of `G`: for every finite `F ⊆ G` and every `ε > 0`, all but finitely many of the maps `ξ n` are
`(F, ε)`-approximations. -/
def IsSoficApproximation {G : Type} [Group G] (V : ℕ → Type) [∀ n, Fintype (V n)]
    (ξ : ∀ n, G → Equiv.Perm (V n)) : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, IsApproximation F ε (ξ n)

/-! ### Good models -/

/-- The pullback name of `z ∈ χ^V` at `v`: its coordinate at `g⁻¹` is `z (ξ g v)`. -/
def pullbackName {G V : Type} [Group G] (ξ : G → Equiv.Perm V) (z : V → Cantor) (v : V) : G → Cantor :=
  fun g => z (ξ g⁻¹ v)

/-- The empirical distribution of `z`: the mean of the point masses at its pullback names. -/
noncomputable def empirical {G V : Type} [Group G] [Fintype V] [Nonempty V] (ξ : G → Equiv.Perm V)
    (z : V → Cantor) : ProbabilityMeasure (G → Cantor) :=
  ⟨(Fintype.card V : ℝ≥0∞)⁻¹ • ∑ v : V, Measure.dirac (pullbackName ξ z v), ⟨by
    rw [Measure.smul_apply, Measure.finsetSum_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)⟩⟩

/-- The `(O, ξ)`-approximations, or good models: the `z ∈ χ^V` whose empirical distribution lies in `O`. -/
def goodModels {G V : Type} [Group G] [Fintype V] [Nonempty V] (O : Set (ProbabilityMeasure (G → Cantor)))
    (ξ : G → Equiv.Perm V) : Set (V → Cantor) :=
  {z | empirical ξ z ∈ O}

/-- The mean distance of two points of `χ^V`. -/
noncomputable def meanDist {V : Type} [Fintype V] (z z' : V → Cantor) : ℝ :=
  (∑ v, cantorDist (z v) (z' v)) / Fintype.card V

/-- The largest number of points of `S` with pairwise mean distance at least `δ`. -/
noncomputable def sepNumber {V : Type} [Fintype V] (δ : ℝ) (S : Set (V → Cantor)) : ℝ≥0∞ :=
  ⨆ (E : Finset (V → Cantor)) (_ : (E : Set (V → Cantor)) ⊆ S)
    (_ : (E : Set (V → Cantor)).Pairwise fun z z' => δ ≤ meanDist z z'), (E.card : ℝ≥0∞)

/-! ### The entropy -/

/-- The sofic entropy of a probability measure `μ` on `χ^G`, for the sofic approximation `ξ`. -/
noncomputable def soficEntropy {G : Type} [Group G] [Countable G] (V : ℕ → Type) [∀ n, Fintype (V n)]
    [∀ n, Nonempty (V n)] (ξ : ∀ n, G → Equiv.Perm (V n)) (μ : ProbabilityMeasure (G → Cantor)) : EReal :=
  ⨆ (δ : ℝ) (_ : 0 < δ), ⨅ (O : Set (ProbabilityMeasure (G → Cantor))) (_ : O ∈ 𝓝 μ),
    limsup (fun n => ENNReal.log (sepNumber δ (goodModels O (ξ n))) / (Fintype.card (V n) : EReal)) atTop

/-- The equivariant map `X → χ^G` of a map `φ : X → χ`: the coordinate of the image of `x` at `g` is `φ (g⁻¹ x)`. -/
def itinerary (G : Type) {X : Type} [Group G] [MulAction G X] (φ : X → Cantor) (x : X) : G → Cantor :=
  fun g => φ (g⁻¹ • x)

theorem measurable_itinerary (G : Type) {X : Type} [Group G] [MulAction G X] [MeasurableSpace X]
    [MeasurableConstSMul G X] {φ : X → Cantor} (hφ : Measurable φ) : Measurable (itinerary G φ) :=
  measurable_pi_iff.2 fun g => hφ.comp (measurable_const_smul g⁻¹)

/-- Every action on a standard Borel space can be written as a shift on a part of `χ^G`. -/
theorem exists_measurableEmbedding_itinerary (G X : Type) [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableConstSMul G X] :
    ∃ φ : X → Cantor, Measurable φ ∧ MeasurableEmbedding (itinerary G φ) := by
  obtain ⟨φ, hφ, hinj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  refine ⟨φ, hφ, (measurable_itinerary G hφ).measurableEmbedding fun x y h => hinj ?_⟩
  have h1 : φ ((1 : G)⁻¹ • x) = φ ((1 : G)⁻¹ • y) := congrFun h 1
  rwa [inv_one, one_smul, one_smul] at h1

/-- The image of `μ` in `χ^G`. -/
noncomputable def itineraryLaw (G : Type) {X : Type} [Group G] [MulAction G X] [MeasurableSpace X]
    [MeasurableConstSMul G X] (μ : Measure X) [IsProbabilityMeasure μ] {φ : X → Cantor} (hφ : Measurable φ) :
    ProbabilityMeasure (G → Cantor) :=
  ⟨μ.map (itinerary G φ), Measure.isProbabilityMeasure_map (measurable_itinerary G hφ).aemeasurable⟩

/-- `itinerary G φ` is equivariant for the shift `(k y)_g = y_{k⁻¹ g}`. -/
theorem itinerary_smul (G : Type) {X : Type} [Group G] [MulAction G X] (φ : X → Cantor) (k g : G) (x : X) :
    itinerary G φ (k • x) g = itinerary G φ x (k⁻¹ * g) := by
  show φ (g⁻¹ • k • x) = φ ((k⁻¹ * g)⁻¹ • x)
  rw [mul_inv_rev, inv_inv, mul_smul]

end SoficEntropy
