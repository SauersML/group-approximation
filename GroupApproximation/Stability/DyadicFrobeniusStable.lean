import GroupApproximation.Algebra.DyadicRationals
import GroupApproximation.KTheory.K1Scalar
import GroupApproximation.Meta.AxiomGuard
import GroupApproximation.Stability.UnnormalizedSchattenApproximation
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.Basic

/-!
# `ℤ[1/2]` is Frobenius stable and has nonzero second unitary cohomology

Let `A = ℤ[1/2]`, written multiplicatively.

* `residuallyFinite_dyadic`: `A` is residually finite.
* `isStableWithRespectTo_of_sqrt`: `A` is stable with respect to every family of
  groups with bi-invariant metrics in which every element has a square root.
* `isStable_unitary_of_biinvariant`: this applies to finite-dimensional unitary groups
  with arbitrary bi-invariant metrics, because a unitary matrix has a unitary square root.
* `isSchattenTwoStable_dyadic`: the case of the unnormalized Frobenius metric.
* `exists_unitary_representation_nonzero_class`: `A` has a unitary representation on
  `ℓ²(ℕ)` without nonzero invariant vectors and a 2-cocycle with values in it which is not
  a coboundary.  Cohomology is ordinary, not reduced, cohomology.

The question is F. Fournier-Facio, arXiv:2512.09180, Question E: "Does there exist a (finitely
presented) residually finite Frobenius stable group that does not have (T_2)?"

What is proved is the strong failure of (T_2): the second cohomology does not vanish.  This matters.
Property (T_2) of U. Bader and R. Sauer, arXiv:2308.06517, Definition 1.1, also asks that the first
cohomology vanishes, so it implies Kazhdan's property (T).  Read in this way, the question is
already answered by the group of integers, which is free, hence Frobenius stable, and does not
have (T).  The theorem here answers the question for that definition, and also if only the second
cohomology is asked to vanish.

The group is not finitely generated.  So in the second reading this answers the question only
without the words "finitely presented".
-/

namespace GroupApproximation
namespace DyadicFrobeniusStable

open Filter Topology DyadicRationals LinearMetricApproximation
open UnnormalizedSchattenApproximation (PositiveDimension UnitaryTarget schattenTwoDist
  schattenTwoMetricSpace dist_eq_schattenTwoDist IsSchattenTwoStable)
open scoped Matrix ENNReal

universe u v

/-! ## Homomorphisms out of `ℤ[1/2]` from chains of square roots -/

/-- The generator `1 / 2 ^ k` of the `k`-th infinite cyclic subgroup. -/
def gen (k : ℕ) : Multiplicative DyadicRationals.Dyadic := Multiplicative.ofAdd (dyadicOf 1 k)

theorem gen_zpow (k : ℕ) (t : ℤ) :
    gen k ^ t = Multiplicative.ofAdd (dyadicOf t k) := by
  rw [gen, ← ofAdd_zsmul, zsmul_dyadicOf_one]

/-- Every dyadic rational becomes an integer after multiplication by a large power of two. -/
theorem exists_mul_pow_eq_intCast (K : ℕ) (x : DyadicRationals.Dyadic) :
    ∃ (j : ℕ) (m : ℤ), (x : ℚ) * 2 ^ (K + j) = (m : ℚ) := by
  obtain ⟨k, n, hx⟩ := exists_rep x
  have h2 : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  refine ⟨n, k * 2 ^ K, ?_⟩
  rw [hx, pow_add, div_mul_eq_mul_div, div_eq_iff h2]
  push_cast
  ring

/-- If every element of `H` is a square, every element `u` is the image of `1 / 2 ^ K` under
some homomorphism from `ℤ[1/2]`. -/
theorem exists_hom_of_sqrt {H : Type*} [Group H] (hroot : ∀ u : H, ∃ w : H, w ^ 2 = u)
    (K : ℕ) (u : H) :
    ∃ ψ : Multiplicative DyadicRationals.Dyadic →* H,
      ∀ m : ℤ, ψ (Multiplicative.ofAdd (dyadicOf m K)) = u ^ m := by
  choose root hsq using hroot
  obtain ⟨r, hr0, hr1⟩ : ∃ r : ℕ → H, r 0 = u ∧ ∀ j, r (j + 1) ^ 2 = r j :=
    ⟨fun j ↦ root^[j] u, rfl, fun j ↦ by
      show (root^[j + 1] u) ^ 2 = root^[j] u
      rw [Function.iterate_succ_apply', hsq]⟩
  have hrpow : ∀ i j : ℕ, r (j + i) ^ (2 ^ i) = r j := by
    intro i
    induction i with
    | zero => intro j; rw [pow_zero, pow_one, add_zero]
    | succ i ih =>
      intro j
      have he : 2 ^ (i + 1) = 2 * 2 ^ i := pow_succ' 2 i
      rw [he, pow_mul, ← add_assoc, hr1, ih]
  have hz : ∀ (i j : ℕ) (m : ℤ), r j ^ m = r (j + i) ^ (((2 ^ i : ℕ) : ℤ) * m) := by
    intro i j m
    rw [zpow_mul, zpow_natCast, hrpow]
  have hwd : ∀ (x : DyadicRationals.Dyadic) (j j' : ℕ) (m m' : ℤ),
      (x : ℚ) * 2 ^ (K + j) = (m : ℚ) → (x : ℚ) * 2 ^ (K + j') = (m' : ℚ) →
        r j ^ m = r j' ^ m' := by
    intro x j j' m m' h h'
    have hq : ((2 ^ j' : ℕ) : ℤ) * m = ((2 ^ j : ℕ) : ℤ) * m' := by
      have hrat : (2 : ℚ) ^ j' * (m : ℚ) = 2 ^ j * (m' : ℚ) := by
        rw [← h, ← h', pow_add, pow_add]
        ring
      exact_mod_cast hrat
    rw [hz j' j m, hz j j' m', hq, add_comm j' j]
  choose J μ hJ using exists_mul_pow_eq_intCast K
  have hone : r (J 0) ^ μ 0 = 1 := by
    rw [hwd 0 (J 0) 0 (μ 0) 0 (hJ 0) (by simp), zpow_zero]
  have hmul : ∀ x y : DyadicRationals.Dyadic,
      r (J (x + y)) ^ μ (x + y) = r (J x) ^ μ x * r (J y) ^ μ y := by
    intro x y
    have hs : ((x + y : DyadicRationals.Dyadic) : ℚ) * 2 ^ (K + (J x + J y))
        = ((((2 ^ J y : ℕ) : ℤ) * μ x + ((2 ^ J x : ℕ) : ℤ) * μ y : ℤ) : ℚ) := by
      push_cast
      rw [← hJ x, ← hJ y]
      ring
    rw [hwd (x + y) _ (J x + J y) _ _ (hJ (x + y)) hs, zpow_add, ← hz (J y) (J x) (μ x),
      add_comm (J x) (J y), ← hz (J x) (J y) (μ y)]
  refine ⟨{ toFun := fun g ↦ r (J (Multiplicative.toAdd g)) ^ μ (Multiplicative.toAdd g)
            map_one' := hone
            map_mul' := fun g h ↦ hmul (Multiplicative.toAdd g) (Multiplicative.toAdd h) }, ?_⟩
  intro m
  have h2 : (2 : ℚ) ^ K ≠ 0 := pow_ne_zero _ two_ne_zero
  have h0 : ((dyadicOf m K : DyadicRationals.Dyadic) : ℚ) * 2 ^ (K + 0) = (m : ℚ) := by
    rw [coe_dyadicOf, add_zero, div_mul_cancel₀ _ h2]
  have h := hwd (dyadicOf m K) _ 0 _ m (hJ (dyadicOf m K)) h0
  rw [hr0] at h
  exact h

/-! ## Residual finiteness -/

theorem residuallyFinite_dyadic :
    Group.ResiduallyFinite (Multiplicative DyadicRationals.Dyadic) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro x hx
  obtain ⟨m, K, hm⟩ := exists_rep (Multiplicative.toAdd x)
  have hxeq : x = Multiplicative.ofAdd (dyadicOf m K) :=
    Multiplicative.toAdd.injective (Subtype.ext hm)
  have hm0 : m ≠ 0 := by
    intro h
    apply hx
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    rw [hm, h]
    simp
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = m.natAbs := ⟨_, rfl⟩
  have hq : (2 * (k : ZMod (2 * k + 1)) + 1) = 0 := by
    have h := ZMod.natCast_self (2 * k + 1)
    push_cast at h
    exact h
  have hroot : ∀ y : Multiplicative (ZMod (2 * k + 1)),
      ∃ w : Multiplicative (ZMod (2 * k + 1)), w ^ 2 = y := by
    intro y
    refine ⟨Multiplicative.ofAdd (((k : ZMod (2 * k + 1)) + 1) * Multiplicative.toAdd y), ?_⟩
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, two_nsmul]
    calc ((k : ZMod (2 * k + 1)) + 1) * Multiplicative.toAdd y
          + ((k : ZMod (2 * k + 1)) + 1) * Multiplicative.toAdd y
        = (2 * (k : ZMod (2 * k + 1)) + 1) * Multiplicative.toAdd y
          + Multiplicative.toAdd y := by ring
      _ = Multiplicative.toAdd y := by rw [hq, zero_mul, zero_add]
  obtain ⟨ψ, hψ⟩ := exists_hom_of_sqrt hroot K (Multiplicative.ofAdd 1)
  refine ⟨Multiplicative (ZMod (2 * k + 1)), inferInstance, inferInstance, ψ, ?_⟩
  intro h
  rw [hxeq, hψ] at h
  have hzero : (m : ZMod (2 * k + 1)) = 0 := by
    have h' := congrArg Multiplicative.toAdd h
    rw [toAdd_zpow, toAdd_ofAdd, zsmul_one, toAdd_one] at h'
    exact h'
  have hdvd : ((2 * k + 1 : ℕ) : ℤ) ∣ m :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd m (2 * k + 1)).1 hzero
  have hdvd' : 2 * k + 1 ∣ m.natAbs := Int.natCast_dvd.1 hdvd
  have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hm0) hdvd'
  omega

/-! ## Stability -/

/-- A diagonal choice: if every `P k` holds eventually, there is a slowly growing index `K`
with `P (K n) n` for all large `n`. -/
theorem exists_slow_index (P : ℕ → ℕ → Prop) (h : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧ ∀ᶠ n in atTop, P (K n) n := by
  classical
  refine ⟨fun n ↦ Nat.findGreatest (fun k ↦ ∀ m ≥ n, P k m) n, ?_, ?_⟩
  · rw [tendsto_atTop]
    intro k
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h k)
    refine eventually_atTop.2 ⟨max N k, fun n hn ↦ ?_⟩
    exact Nat.le_findGreatest (le_trans (le_max_right N k) hn)
      (fun m hm ↦ hN m (le_trans (le_trans (le_max_left N k) hn) hm))
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (h 0)
    refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    have hs := Nat.findGreatest_spec (P := fun k ↦ ∀ m ≥ n, P k m) (Nat.zero_le n)
      (fun m hm ↦ hN m (le_trans hn hm))
    exact hs n le_rfl

section Stability

variable {I : Type u} {M : I → Type v}
variable [∀ i, Group (M i)] [∀ i, PseudoMetricSpace (M i)]
variable {G : Type*} [Group G]

theorem tendsto_defect (A : AlmostRepresentation I M G) (g h : G) :
    Tendsto (fun n ↦ dist (A.map n (g * h)) (A.map n g * A.map n h)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := A.asymptoticallyMultiplicative g h ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact hN n hn

theorem tendsto_one (hl : ∀ i (a b c : M i), dist (a * b) (a * c) = dist b c)
    (A : AlmostRepresentation I M G) :
    Tendsto (fun n ↦ dist (A.map n 1) 1) atTop (𝓝 0) := by
  refine (tendsto_defect A 1 1).congr fun n ↦ ?_
  have h1 : A.map n ((1 : G) * 1) = A.map n 1 * 1 := by rw [mul_one, mul_one]
  rw [h1, hl, dist_comm]

theorem tendsto_pow (hl : ∀ i (a b c : M i), dist (a * b) (a * c) = dist b c)
    (hr : ∀ i (a b c : M i), dist (a * c) (b * c) = dist a b)
    (A : AlmostRepresentation I M G) (g : G) (s : ℕ) :
    Tendsto (fun n ↦ dist (A.map n (g ^ s)) (A.map n g ^ s)) atTop (𝓝 0) := by
  induction s with
  | zero => simpa only [pow_zero] using tendsto_one hl A
  | succ s ih =>
    have h := (tendsto_defect A (g ^ s) g).add ih
    rw [add_zero] at h
    refine squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_) h
    have h2 := dist_triangle (A.map n (g ^ s * g)) (A.map n (g ^ s) * A.map n g)
      (A.map n g ^ s * A.map n g)
    rw [hr (A.index n) (A.map n (g ^ s)) (A.map n g ^ s) (A.map n g)] at h2
    rw [pow_succ g s, pow_succ (A.map n g) s]
    exact h2

theorem dist_inv_inv_of_biinvariant
    (hl : ∀ i (a b c : M i), dist (a * b) (a * c) = dist b c)
    (hr : ∀ i (a b c : M i), dist (a * c) (b * c) = dist a b) (i : I) (a b : M i) :
    dist a⁻¹ b⁻¹ = dist a b := by
  calc dist a⁻¹ b⁻¹ = dist (a * a⁻¹) (a * b⁻¹) := (hl i a _ _).symm
    _ = dist (b * b⁻¹) (a * b⁻¹) := by rw [mul_inv_cancel a, mul_inv_cancel b]
    _ = dist b a := hr i _ _ _
    _ = dist a b := dist_comm _ _

theorem tendsto_inv (hl : ∀ i (a b c : M i), dist (a * b) (a * c) = dist b c)
    (hr : ∀ i (a b c : M i), dist (a * c) (b * c) = dist a b)
    (A : AlmostRepresentation I M G) (g : G) :
    Tendsto (fun n ↦ dist (A.map n g⁻¹) (A.map n g)⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_defect A g⁻¹ g).add (tendsto_one hl A)
  rw [add_zero] at h
  refine squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_) h
  have h1 : dist (A.map n g⁻¹) (A.map n g)⁻¹ = dist (A.map n g⁻¹ * A.map n g) 1 := by
    rw [← hr (A.index n) (A.map n g⁻¹) (A.map n g)⁻¹ (A.map n g), inv_mul_cancel]
  have h2 : dist (A.map n g⁻¹ * A.map n g) 1 ≤
      dist (A.map n (g⁻¹ * g)) (A.map n g⁻¹ * A.map n g) + dist (A.map n 1) 1 := by
    rw [inv_mul_cancel g, dist_comm (A.map n 1) (A.map n g⁻¹ * A.map n g)]
    exact dist_triangle _ _ _
  rw [h1]
  exact h2

theorem tendsto_zpow (hl : ∀ i (a b c : M i), dist (a * b) (a * c) = dist b c)
    (hr : ∀ i (a b c : M i), dist (a * c) (b * c) = dist a b)
    (A : AlmostRepresentation I M G) (g : G) (s : ℤ) :
    Tendsto (fun n ↦ dist (A.map n (g ^ s)) (A.map n g ^ s)) atTop (𝓝 0) := by
  obtain ⟨k, rfl | rfl⟩ := s.eq_nat_or_neg
  · simpa only [zpow_natCast] using tendsto_pow hl hr A g k
  · have h := (tendsto_inv hl hr A (g ^ k)).add (tendsto_pow hl hr A g k)
    rw [add_zero] at h
    refine squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_) h
    have h2 := dist_triangle (A.map n (g ^ k)⁻¹) (A.map n (g ^ k))⁻¹ (A.map n g ^ k)⁻¹
    rw [dist_inv_inv_of_biinvariant hl hr (A.index n) (A.map n (g ^ k)) (A.map n g ^ k)] at h2
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact h2

/-- **Stability of `ℤ[1/2]`.**  If the metrics are bi-invariant and every element of every
target is a square, every almost representation of `ℤ[1/2]` is pointwise asymptotic to genuine
homomorphisms into the same targets. -/
theorem isStableWithRespectTo_of_sqrt
    (hl : ∀ i (a b c : M i), dist (a * b) (a * c) = dist b c)
    (hr : ∀ i (a b c : M i), dist (a * c) (b * c) = dist a b)
    (hroot : ∀ i (y : M i), ∃ w : M i, w ^ 2 = y) :
    IsStableWithRespectTo (I := I) (M := M) (Multiplicative DyadicRationals.Dyadic) := by
  intro A
  have hP : ∀ k : ℕ, ∀ᶠ n in atTop,
      ∀ t ∈ Finset.Icc (-((k * 2 ^ k : ℕ) : ℤ)) ((k * 2 ^ k : ℕ) : ℤ),
        dist (A.map n (gen k ^ t)) (A.map n (gen k) ^ t) < 1 / ((k : ℝ) + 1) := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h : ∀ t ∈ Finset.Icc (-((k * 2 ^ k : ℕ) : ℤ)) ((k * 2 ^ k : ℕ) : ℤ),
        ∀ᶠ n in atTop,
          dist (A.map n (gen k ^ t)) (A.map n (gen k) ^ t) < 1 / ((k : ℝ) + 1) :=
      fun t _ ↦ (tendsto_zpow hl hr A (gen k) t).eventually_lt_const hpos
    exact (Filter.eventually_all_finset _).2 h
  obtain ⟨K, hK, hPK⟩ := exists_slow_index _ hP
  choose ψ hψ using fun n ↦
    exists_hom_of_sqrt (hroot (A.index n)) (K n) (A.map n (gen (K n)))
  refine ⟨ψ, fun g ε hε ↦ ?_⟩
  obtain ⟨s, i, hs⟩ := exists_rep (Multiplicative.toAdd g)
  obtain ⟨L, hL⟩ := exists_nat_one_div_lt hε
  have h1 : ∀ᶠ n in atTop, max L (max i s.natAbs) ≤ K n := hK.eventually_ge_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and hPK)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hKn, hPn⟩ := hN n hn
  have hLK : L ≤ K n := (le_max_left _ _).trans hKn
  have hiK : i ≤ K n := (le_max_left _ _).trans ((le_max_right _ _).trans hKn)
  have hsK : s.natAbs ≤ K n := (le_max_right _ _).trans ((le_max_right _ _).trans hKn)
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hiK
  have heK : e ≤ K n := by omega
  have h2 : (2 : ℚ) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
  have hg : g = Multiplicative.ofAdd (dyadicOf (s * 2 ^ e) (K n)) := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    rw [toAdd_ofAdd, coe_dyadicOf, hs, he, pow_add]
    push_cast
    rw [mul_div_mul_right _ _ h2]
  have hnat : (s * 2 ^ e).natAbs ≤ K n * 2 ^ K n := by
    have habs2 : (2 : ℤ).natAbs = 2 := rfl
    rw [Int.natAbs_mul, Int.natAbs_pow, habs2]
    exact Nat.mul_le_mul hsK (Nat.pow_le_pow_right (by norm_num) heK)
  have ht : s * 2 ^ e ∈
      Finset.Icc (-((K n * 2 ^ K n : ℕ) : ℤ)) ((K n * 2 ^ K n : ℕ) : ℤ) := by
    rw [Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs]
    exact_mod_cast hnat
  have hclose := hPn (s * 2 ^ e) ht
  rw [gen_zpow, ← hg] at hclose
  have hψg : ψ n g = A.map n (gen (K n)) ^ (s * 2 ^ e) := by
    conv_lhs => rw [hg]
    exact hψ n (s * 2 ^ e)
  rw [hψg]
  have hmono : 1 / ((K n : ℝ) + 1) ≤ 1 / ((L : ℝ) + 1) := by
    have hcast : (L : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hLK
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact hclose.trans (hmono.trans_lt hL)

end Stability

/-! ## Square roots of unitary matrices and the Frobenius metric -/

section Unitary

open scoped ComplexOrder

/-- A unitary matrix is the square of a unitary matrix. -/
theorem exists_unitary_sq (n : ℕ) (y : Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ w : Matrix.unitaryGroup (Fin n) ℂ, w ^ 2 = y := by
  let e : Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] CStarMat n ℂ := CStarMatrix.ofMatrixStarAlgEquiv
  have hy := Unitary.mem_iff.1 y.2
  have hmem : e (y : Matrix (Fin n) (Fin n) ℂ) ∈ unitary (CStarMat n ℂ) := by
    rw [Unitary.mem_iff]
    constructor
    · rw [← map_star, ← map_mul, hy.1, map_one]
    · rw [← map_star, ← map_mul, hy.2, map_one]
  obtain ⟨V, hV⟩ : ∃ V : unitary (CStarMat n ℂ), V * V = ⟨e y, hmem⟩ := by
    refine ⟨selfAdjoint.expUnitary
      ((2⁻¹ : ℝ) • Unitary.argSelfAdjoint (⟨e y, hmem⟩ : unitary (CStarMat n ℂ))), ?_⟩
    rw [← Commute.expUnitary_add (Commute.refl _), ← add_smul]
    have hhalf : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
    rw [hhalf, one_smul]
    exact expUnitary_argSelfAdjoint_of_finite_spectrum (finite_spectrum_cstarMat_complex n _)
  have hVV : (V : CStarMat n ℂ) * (V : CStarMat n ℂ) = e y := congrArg Subtype.val hV
  have hVu := Unitary.mem_iff.1 V.2
  have hw : e.symm (V : CStarMat n ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩
    · rw [← map_star, ← map_mul, hVu.1, map_one]
    · rw [← map_star, ← map_mul, hVu.2, map_one]
  refine ⟨⟨e.symm (V : CStarMat n ℂ), hw⟩, ?_⟩
  rw [pow_two]
  apply Subtype.ext
  change e.symm (V : CStarMat n ℂ) * e.symm (V : CStarMat n ℂ) = (y : Matrix _ _ ℂ)
  rw [← map_mul, hVV]
  exact e.symm_apply_apply _

end Unitary

/-- **`ℤ[1/2]` is stable for arbitrary bi-invariant metrics on finite-dimensional
unitary groups.** -/
theorem isStable_unitary_of_biinvariant (m : ℕ → ℕ)
    [∀ n, PseudoMetricSpace (Matrix.unitaryGroup (Fin (m n)) ℂ)]
    (hl : ∀ n (a b c : Matrix.unitaryGroup (Fin (m n)) ℂ), dist (a * b) (a * c) = dist b c)
    (hr : ∀ n (a b c : Matrix.unitaryGroup (Fin (m n)) ℂ), dist (a * c) (b * c) = dist a b) :
    IsStableWithRespectTo (I := ℕ) (M := fun n ↦ Matrix.unitaryGroup (Fin (m n)) ℂ)
      (Multiplicative DyadicRationals.Dyadic) :=
  isStableWithRespectTo_of_sqrt (I := ℕ) (M := fun n ↦ Matrix.unitaryGroup (Fin (m n)) ℂ)
    hl hr (fun n y ↦ exists_unitary_sq (m n) y)

theorem sum_norm_rpow_two_eq_trace {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) :
    ((∑ i, ∑ j, ‖D i j‖ ^ (2 : ℝ) : ℝ) : ℂ) = Matrix.trace (Dᴴ * D) := by
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_two, Complex.ofReal_pow, Complex.star_def, Complex.conj_mul']

theorem sum_norm_rpow_two_mul_left {n : ℕ} (W D : Matrix (Fin n) (Fin n) ℂ)
    (hW : Wᴴ * W = 1) :
    ∑ i, ∑ j, ‖(W * D) i j‖ ^ (2 : ℝ) = ∑ i, ∑ j, ‖D i j‖ ^ (2 : ℝ) := by
  apply Complex.ofReal_injective
  rw [sum_norm_rpow_two_eq_trace, sum_norm_rpow_two_eq_trace]
  have h : (W * D)ᴴ * (W * D) = Dᴴ * D := by
    calc (W * D)ᴴ * (W * D) = Dᴴ * (Wᴴ * W) * D := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = Dᴴ * D := by rw [hW, Matrix.mul_one]
  rw [h]

theorem sum_norm_rpow_two_mul_right {n : ℕ} (W D : Matrix (Fin n) (Fin n) ℂ)
    (hW : W * Wᴴ = 1) :
    ∑ i, ∑ j, ‖(D * W) i j‖ ^ (2 : ℝ) = ∑ i, ∑ j, ‖D i j‖ ^ (2 : ℝ) := by
  apply Complex.ofReal_injective
  rw [sum_norm_rpow_two_eq_trace, sum_norm_rpow_two_eq_trace]
  calc Matrix.trace ((D * W)ᴴ * (D * W)) = Matrix.trace (Wᴴ * (Dᴴ * D * W)) := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Dᴴ * D * W * Wᴴ) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (Dᴴ * D) := by rw [Matrix.mul_assoc (Dᴴ * D) W Wᴴ, hW, Matrix.mul_one]

theorem schattenTwoDist_mul_left {d : PositiveDimension} (W U V : UnitaryTarget d) :
    schattenTwoDist (W * U) (W * V) = schattenTwoDist U V := by
  have hW : (W : Matrix (Fin d.1) (Fin d.1) ℂ)ᴴ * (W : Matrix (Fin d.1) (Fin d.1) ℂ) = 1 :=
    (Unitary.mem_iff.1 W.2).1
  have h := sum_norm_rpow_two_mul_left (W : Matrix (Fin d.1) (Fin d.1) ℂ)
    ((U : Matrix (Fin d.1) (Fin d.1) ℂ) - (V : Matrix (Fin d.1) (Fin d.1) ℂ)) hW
  rw [Matrix.mul_sub] at h
  exact congrArg (fun t : ℝ ↦ Real.rpow t (1 / 2 : ℝ)) h

theorem schattenTwoDist_mul_right {d : PositiveDimension} (W U V : UnitaryTarget d) :
    schattenTwoDist (U * W) (V * W) = schattenTwoDist U V := by
  have hW : (W : Matrix (Fin d.1) (Fin d.1) ℂ) * (W : Matrix (Fin d.1) (Fin d.1) ℂ)ᴴ = 1 :=
    (Unitary.mem_iff.1 W.2).2
  have h := sum_norm_rpow_two_mul_right (W : Matrix (Fin d.1) (Fin d.1) ℂ)
    ((U : Matrix (Fin d.1) (Fin d.1) ℂ) - (V : Matrix (Fin d.1) (Fin d.1) ℂ)) hW
  rw [Matrix.sub_mul] at h
  exact congrArg (fun t : ℝ ↦ Real.rpow t (1 / 2 : ℝ)) h

/-- **`ℤ[1/2]` is Frobenius stable.** -/
theorem isSchattenTwoStable_dyadic :
    IsSchattenTwoStable (Multiplicative DyadicRationals.Dyadic) := by
  letI : ∀ d : PositiveDimension, PseudoMetricSpace ↑(UnitaryTarget d) :=
    fun d ↦ (schattenTwoMetricSpace d).toPseudoMetricSpace
  have h : IsStableWithRespectTo (I := PositiveDimension) (M := fun d ↦ ↑(UnitaryTarget d))
      (Multiplicative DyadicRationals.Dyadic) := by
    refine isStableWithRespectTo_of_sqrt (I := PositiveDimension)
      (M := fun d ↦ ↑(UnitaryTarget d)) ?_ ?_ (fun d y ↦ exists_unitary_sq d.1 y)
    · intro d a b c
      exact (dist_eq_schattenTwoDist d (a * b) (a * c)).trans
        ((schattenTwoDist_mul_left a b c).trans (dist_eq_schattenTwoDist d b c).symm)
    · intro d a b c
      exact (dist_eq_schattenTwoDist d (a * c) (b * c)).trans
        ((schattenTwoDist_mul_right c a b).trans (dist_eq_schattenTwoDist d a b).symm)
  exact h

/-! ## A unitary representation with nonzero second cohomology -/

/-- The Hilbert space of square summable complex sequences. -/
abbrev SeqSpace : Type := lp (fun _ : ℕ ↦ ℂ) 2

theorem two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

theorem memlp_circle_mul (z : ℕ → Circle) (w : SeqSpace) :
    Memℓp (E := fun _ : ℕ ↦ ℂ) (fun j ↦ (z j : ℂ) * w j) 2 := by
  refine memℓp_gen ?_
  have h := (memℓp_gen_iff two_toReal_pos).1 (lp.memℓp w)
  simpa only [norm_mul, Circle.norm_coe, one_mul] using h

/-- Coordinatewise multiplication by complex numbers of absolute value one. -/
noncomputable def diag (z : ℕ → Circle) (w : SeqSpace) : SeqSpace :=
  ⟨((fun j ↦ (z j : ℂ) * w j) : ∀ _ : ℕ, ℂ), memlp_circle_mul z w⟩

theorem diag_apply (z : ℕ → Circle) (w : SeqSpace) (j : ℕ) :
    diag z w j = (z j : ℂ) * w j := rfl

theorem norm_diag (z : ℕ → Circle) (w : SeqSpace) : ‖diag z w‖ = ‖w‖ := by
  rw [lp.norm_eq_tsum_rpow two_toReal_pos, lp.norm_eq_tsum_rpow two_toReal_pos]
  simp only [diag_apply, norm_mul, Circle.norm_coe, one_mul]

theorem diag_inv_diag (z : ℕ → Circle) (w : SeqSpace) :
    diag (fun j ↦ (z j)⁻¹) (diag z w) = w := by
  refine lp.ext (funext fun j ↦ ?_)
  rw [diag_apply, diag_apply, ← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one,
    one_mul]

theorem diag_diag_inv (z : ℕ → Circle) (w : SeqSpace) :
    diag z (diag (fun j ↦ (z j)⁻¹) w) = w := by
  refine lp.ext (funext fun j ↦ ?_)
  rw [diag_apply, diag_apply, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one,
    one_mul]

/-- The diagonal unitary operator with the given diagonal. -/
noncomputable def diagIso (z : ℕ → Circle) : SeqSpace ≃ₗᵢ[ℂ] SeqSpace where
  toFun := diag z
  invFun := diag fun j ↦ (z j)⁻¹
  map_add' w w' := lp.ext (funext fun j ↦ mul_add (z j : ℂ) (w j) (w' j))
  map_smul' c w := lp.ext (funext fun j ↦ mul_left_comm (z j : ℂ) c (w j))
  left_inv := diag_inv_diag z
  right_inv := diag_diag_inv z
  norm_map' := norm_diag z

/-- The character `x ↦ exp (2 π i 2 ^ j x)` of `ℤ[1/2]`. -/
noncomputable def chi (j : ℕ) (x : DyadicRationals.Dyadic) : Circle :=
  Circle.exp (2 * Real.pi * (2 ^ j * ((x : ℚ) : ℝ)))

theorem chi_add (j : ℕ) (x y : DyadicRationals.Dyadic) : chi j (x + y) = chi j x * chi j y := by
  unfold chi
  rw [← Circle.exp_add]
  refine congrArg (fun t : ℝ ↦ Circle.exp t) ?_
  push_cast
  ring

/-- The `j`-th character is trivial on `2 ^ (-j) ℤ`. -/
theorem chi_eq_one {j : ℕ} {x : DyadicRationals.Dyadic} {m : ℤ} (h : (x : ℚ) * 2 ^ j = (m : ℚ)) :
    chi j x = 1 := by
  have hreal : (2 : ℝ) ^ j * ((x : ℚ) : ℝ) = (m : ℝ) := by
    have h' : (((x : ℚ) * 2 ^ j : ℚ) : ℝ) = ((m : ℚ) : ℝ) := congrArg (fun q : ℚ ↦ (q : ℝ)) h
    push_cast at h'
    rw [mul_comm]
    exact h'
  unfold chi
  rw [hreal, Circle.exp_two_pi_mul_int]

/-- The `j`-th character takes the value `-1` at `2 ^ (-(j + 1))`. -/
theorem chi_dyadicOf_one (j : ℕ) : ((chi j (dyadicOf 1 (j + 1)) : Circle) : ℂ) = -1 := by
  have h2 : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero _ two_ne_zero
  have harg : 2 * Real.pi * (2 ^ j * (((dyadicOf 1 (j + 1) : DyadicRationals.Dyadic) : ℚ) : ℝ))
      = Real.pi := by
    rw [coe_dyadicOf]
    push_cast
    have h3 : (2 : ℝ) ^ j * (1 / 2 ^ (j + 1)) = 1 / 2 := by
      rw [pow_succ, ← mul_div_assoc, mul_div_mul_left _ _ h2]
    rw [h3]
    ring
  unfold chi
  rw [harg, Circle.coe_exp, Complex.exp_pi_mul_I]

/-- The diagonal representation of `ℤ[1/2]` on `ℓ²(ℕ)` with characters `chi j`. -/
noncomputable def rho : Multiplicative DyadicRationals.Dyadic →* (SeqSpace ≃ₗᵢ[ℂ] SeqSpace) where
  toFun g := diagIso fun j ↦ chi j (Multiplicative.toAdd g)
  map_one' := by
    refine LinearIsometryEquiv.ext fun w ↦ lp.ext (funext fun j ↦ ?_)
    change ((chi j (0 : DyadicRationals.Dyadic) : Circle) : ℂ) * w j = w j
    have h0 : chi j (0 : DyadicRationals.Dyadic) = 1 := chi_eq_one (m := 0) (by simp)
    rw [h0, Circle.coe_one, one_mul]
  map_mul' g h := by
    refine LinearIsometryEquiv.ext fun w ↦ lp.ext (funext fun j ↦ ?_)
    change ((chi j (Multiplicative.toAdd g + Multiplicative.toAdd h) : Circle) : ℂ) * w j
      = (chi j (Multiplicative.toAdd g) : ℂ) * ((chi j (Multiplicative.toAdd h) : ℂ) * w j)
    rw [chi_add, Circle.coe_mul, mul_assoc]

theorem rho_apply (g : Multiplicative DyadicRationals.Dyadic) (w : SeqSpace) (j : ℕ) :
    rho g w j = (chi j (Multiplicative.toAdd g) : ℂ) * w j := rfl

/-- Being an integer after multiplication by `2 ^ j`. -/
def IntegralAt (j : ℕ) (x : DyadicRationals.Dyadic) : Prop := ∃ m : ℤ, (x : ℚ) * 2 ^ j = (m : ℚ)

theorem IntegralAt.add {j : ℕ} {x y : DyadicRationals.Dyadic} (hx : IntegralAt j x)
    (hy : IntegralAt j y) :
    IntegralAt j (x + y) := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨m', hm'⟩ := hy
  refine ⟨m + m', ?_⟩
  push_cast
  rw [add_mul, hm, hm']

theorem exists_integralAt (x : DyadicRationals.Dyadic) : ∃ N : ℕ, ∀ j ≥ N, IntegralAt j x := by
  obtain ⟨k, n, hx⟩ := exists_rep x
  have h2 : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  refine ⟨n, fun j hj ↦ ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  refine ⟨k * 2 ^ i, ?_⟩
  rw [hx, pow_add, div_mul_eq_mul_div, div_eq_iff h2]
  push_cast
  ring

open Classical in
/-- The coordinates of the 1-cochain whose coboundary is the cocycle: `2 ^ j x` where this is
an integer, and `0` elsewhere.  For fixed `x ≠ 0` they are unbounded in `j`. -/
noncomputable def cochain (j : ℕ) (x : DyadicRationals.Dyadic) : ℂ :=
  if IntegralAt j x then (((x : ℚ) * 2 ^ j : ℚ) : ℂ) else 0

theorem cochain_add {j : ℕ} {x y : DyadicRationals.Dyadic} (hx : IntegralAt j x)
    (hy : IntegralAt j y) :
    cochain j (x + y) = cochain j x + cochain j y := by
  unfold cochain
  rw [if_pos hx, if_pos hy, if_pos (hx.add hy)]
  push_cast
  ring

/-- The coordinates of the cocycle. -/
noncomputable def cocycleFun (x y : DyadicRationals.Dyadic) (j : ℕ) : ℂ :=
  cochain j x + (chi j x : ℂ) * cochain j y - cochain j (x + y)

theorem memlp_of_eventually_zero (w : ℕ → ℂ) (N : ℕ) (h : ∀ j ≥ N, w j = 0) :
    Memℓp (E := fun _ : ℕ ↦ ℂ) w 2 := by
  refine memℓp_gen (summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ ?_)
  have hNj : N ≤ j := by simpa using hj
  rw [h j hNj, norm_zero, Real.zero_rpow two_toReal_pos.ne']

theorem cocycleFun_mem (x y : DyadicRationals.Dyadic) :
    Memℓp (E := fun _ : ℕ ↦ ℂ) (cocycleFun x y) 2 := by
  obtain ⟨N, hN⟩ := exists_integralAt x
  obtain ⟨N', hN'⟩ := exists_integralAt y
  refine memlp_of_eventually_zero _ (max N N') fun j hj ↦ ?_
  have hx := hN j ((le_max_left _ _).trans hj)
  have hy := hN' j ((le_max_right _ _).trans hj)
  have hchi : chi j x = 1 := by
    obtain ⟨m, hm⟩ := hx
    exact chi_eq_one hm
  unfold cocycleFun
  rw [hchi, cochain_add hx hy, Circle.coe_one, one_mul, sub_self]

/-- The cocycle, with values in `ℓ²(ℕ)`. -/
noncomputable def cocycle (g h : Multiplicative DyadicRationals.Dyadic) : SeqSpace :=
  ⟨(cocycleFun (Multiplicative.toAdd g) (Multiplicative.toAdd h) : ∀ _ : ℕ, ℂ),
    cocycleFun_mem _ _⟩

theorem cocycle_apply (g h : Multiplicative DyadicRationals.Dyadic) (j : ℕ) :
    cocycle g h j = cocycleFun (Multiplicative.toAdd g) (Multiplicative.toAdd h) j := rfl

theorem cocycle_identity (g h k : Multiplicative DyadicRationals.Dyadic) :
    cocycle g h + cocycle (g * h) k = rho g (cocycle h k) + cocycle g (h * k) := by
  refine lp.ext (funext fun j ↦ ?_)
  rw [lp.coeFn_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply, rho_apply, cocycle_apply,
    cocycle_apply, cocycle_apply, cocycle_apply, toAdd_mul, toAdd_mul]
  unfold cocycleFun
  rw [chi_add, Circle.coe_mul, add_assoc (Multiplicative.toAdd g)]
  ring

theorem eq_zero_of_invariant (w : SeqSpace) (h : ∀ g, rho g w = w) : w = 0 := by
  refine lp.ext (funext fun j ↦ ?_)
  have hj := congrArg (fun w' : SeqSpace ↦ w' j)
    (h (Multiplicative.ofAdd (dyadicOf 1 (j + 1))))
  simp only [rho_apply, toAdd_ofAdd, chi_dyadicOf_one] at hj
  rw [lp.coeFn_zero, Pi.zero_apply]
  linear_combination (-1 / 2 : ℂ) * hj

theorem cocycle_not_coboundary :
    ¬ ∃ f : Multiplicative DyadicRationals.Dyadic → SeqSpace,
      ∀ g h, cocycle g h = f g + rho g (f h) - f (g * h) := by
  rintro ⟨f, hf⟩
  have hcoord : ∀ j : ℕ, f (Multiplicative.ofAdd (ofInt 1)) j = (2 : ℂ) ^ j := by
    intro j
    have hint : ((ofInt 1 : DyadicRationals.Dyadic) : ℚ) * 2 ^ j = (((2 : ℤ) ^ j : ℤ) : ℚ) := by
      rw [coe_ofInt]
      push_cast
      ring
    have hI : IntegralAt j (ofInt 1) := Exists.intro ((2 : ℤ) ^ j) hint
    have hchi : chi j (ofInt 1) = 1 := chi_eq_one hint
    have hco : cochain j (ofInt 1) = (2 : ℂ) ^ j := by
      unfold cochain
      rw [if_pos hI, hint]
      push_cast
      ring
    have h1 := congrArg (fun w : SeqSpace ↦ w j)
      (hf (Multiplicative.ofAdd (ofInt 1)) (Multiplicative.ofAdd (dyadicOf 1 (j + 1))))
    have h2 := congrArg (fun w : SeqSpace ↦ w j)
      (hf (Multiplicative.ofAdd (dyadicOf 1 (j + 1))) (Multiplicative.ofAdd (ofInt 1)))
    have hab' : dyadicOf 1 (j + 1) + ofInt 1 = ofInt 1 + dyadicOf 1 (j + 1) := add_comm _ _
    rw [mul_comm (Multiplicative.ofAdd (dyadicOf 1 (j + 1)))
      (Multiplicative.ofAdd (ofInt 1))] at h2
    simp only [lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply, rho_apply,
      cocycle_apply, toAdd_ofAdd, cocycleFun, hchi, chi_dyadicOf_one, Circle.coe_one,
      one_mul, hab', hco] at h1 h2
    linear_combination (1 / 2 : ℂ) * (h2 - h1)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖f (Multiplicative.ofAdd (ofInt 1))‖
    (one_lt_two : (1 : ℝ) < 2)
  have hle : ‖f (Multiplicative.ofAdd (ofInt 1)) n‖ ≤ ‖f (Multiplicative.ofAdd (ofInt 1))‖ :=
    lp.norm_apply_le_norm two_ne_zero _ n
  have hnorm : ‖(2 : ℂ) ^ n‖ = (2 : ℝ) ^ n := by
    rw [norm_pow]
    norm_num
  rw [hcoord n, hnorm] at hle
  exact absurd hn (not_lt.2 hle)

/-- **Nonzero second cohomology.**  `ℤ[1/2]` has a unitary representation on `ℓ²(ℕ)` without
nonzero invariant vectors, and a 2-cocycle with values in it which is not the coboundary of any
1-cochain with values in it. -/
theorem exists_unitary_representation_nonzero_class :
    ∃ ρ : Multiplicative DyadicRationals.Dyadic →* (SeqSpace ≃ₗᵢ[ℂ] SeqSpace),
      (∀ w : SeqSpace, (∀ g, ρ g w = w) → w = 0) ∧
      ∃ c : Multiplicative DyadicRationals.Dyadic → Multiplicative DyadicRationals.Dyadic →
          SeqSpace,
        (∀ g h k, c g h + c (g * h) k = ρ g (c h k) + c g (h * k)) ∧
        ¬ ∃ f : Multiplicative DyadicRationals.Dyadic → SeqSpace,
          ∀ g h, c g h = f g + ρ g (f h) - f (g * h) :=
  ⟨rho, eq_zero_of_invariant, cocycle, cocycle_identity, cocycle_not_coboundary⟩

/-- **A residually finite, Frobenius stable group with nonzero second cohomology in a unitary
representation without nonzero invariant vectors.**  The group is `ℤ[1/2]`. -/
theorem dyadic_frobeniusStable_with_nonzero_second_cohomology :
    Group.ResiduallyFinite (Multiplicative DyadicRationals.Dyadic) ∧
    IsSchattenTwoStable (Multiplicative DyadicRationals.Dyadic) ∧
    ∃ ρ : Multiplicative DyadicRationals.Dyadic →* (SeqSpace ≃ₗᵢ[ℂ] SeqSpace),
      (∀ w : SeqSpace, (∀ g, ρ g w = w) → w = 0) ∧
      ∃ c : Multiplicative DyadicRationals.Dyadic → Multiplicative DyadicRationals.Dyadic →
          SeqSpace,
        (∀ g h k, c g h + c (g * h) k = ρ g (c h k) + c g (h * k)) ∧
        ¬ ∃ f : Multiplicative DyadicRationals.Dyadic → SeqSpace,
          ∀ g h, c g h = f g + ρ g (f h) - f (g * h) :=
  ⟨residuallyFinite_dyadic, isSchattenTwoStable_dyadic,
    exists_unitary_representation_nonzero_class⟩

#audit_axioms isStable_unitary_of_biinvariant
#audit_closed_axioms dyadic_frobeniusStable_with_nonzero_second_cohomology

end DyadicFrobeniusStable
end GroupApproximation
