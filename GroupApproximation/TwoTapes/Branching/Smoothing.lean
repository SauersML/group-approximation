import GroupApproximation.Kazhdan.KazhdanProjection
import GroupApproximation.TwoTapes.Lamps.Late
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Averages of a subgroup with property (T) are smoothing

Let `K` be a subgroup of `G` with property (T).  It has a finite generating set `S` such that high
powers of the average of `S` make the displacement by the elements of `K` as small as we like,
compared with the displacement at the start.  The bound is the same for all actions of `G` by
isometries.

* `compRep`: an action by isometries on a space with a seminorm gives a representation on its
  completion;
* `norm_sub_averageOperator_pow_le`: the estimate in a Hilbert space;
* `exists_smooth_avg`: the statement used in the construction of the rooms.
-/

namespace GroupApproximation.TwoTapes.Branching

open UniformSpace
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

/-! ### From a seminorm to a Hilbert space -/

section completion

variable {G : Type} [Group G] {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H}

/-- A group element as a continuous linear map. -/
def stepL (hΦ : IsIso Φ) (g : G) : H →L[ℝ] H :=
  LinearMap.mkContinuous (Φ (gl g)) 1 fun v => by rw [hΦ, one_mul]

theorem stepL_apply (hΦ : IsIso Φ) (g : G) (v : H) : stepL hΦ g v = Φ (gl g) v := rfl

/-- A group element on the completion. -/
def stepC (hΦ : IsIso Φ) (g : G) : Completion H ≃ₗᵢ[ℝ] Completion H := by
  let T : Completion H →L[ℝ] Completion H := (stepL hΦ g).completion
  let T' : Completion H →L[ℝ] Completion H := (stepL hΦ g⁻¹).completion
  refine
    { toFun := T
      invFun := T'
      left_inv := fun x => ?_
      right_inv := fun x => ?_
      map_add' := T.map_add
      map_smul' := T.map_smul
      norm_map' := fun x => ?_ }
  · induction x using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih v => simp [T, T', stepL_apply, gl_apply_mul, gl_apply_one]
  · induction x using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih v => simp [T, T', stepL_apply, gl_apply_mul, gl_apply_one]
  · induction x using Completion.induction_on with
    | hp =>
      change IsClosed {x | ‖T x‖ = ‖x‖}
      exact isClosed_eq (continuous_norm.comp T.continuous) continuous_norm
    | ih v =>
      have hn : ‖stepL hΦ g v‖ = ‖v‖ := hΦ g v
      simpa [T] using hn

theorem stepC_coe (hΦ : IsIso Φ) (g : G) (v : H) :
    stepC hΦ g (v : Completion H) = ((Φ (gl g) v : H) : Completion H) :=
  ContinuousLinearMap.completion_apply_coe (stepL hΦ g) v

/-- The representation on the completion. -/
def compRep (hΦ : IsIso Φ) : G →* (Completion H ≃ₗᵢ[ℝ] Completion H) where
  toFun := stepC hΦ
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    induction x using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih v => simp [stepC_coe, gl_apply_one]
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro x
    induction x using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih v =>
      show stepC hΦ (g * h) (v : Completion H) = stepC hΦ g (stepC hΦ h (v : Completion H))
      rw [stepC_coe, stepC_coe, stepC_coe, gl_apply_mul]

/-- The same for a subgroup. -/
def subRep (hΦ : IsIso Φ) (K : Subgroup G) : K →* (Completion H ≃ₗᵢ[ℝ] Completion H) :=
  (compRep hΦ).comp K.subtype

theorem subRep_coe (hΦ : IsIso Φ) {K : Subgroup G} (g : K) (v : H) :
    subRep hΦ K g (v : Completion H) = ((Φ (gl (g : G)) v : H) : Completion H) :=
  stepC_coe hΦ _ v

/-- The average of a finite set of elements of a subgroup, in the group algebra. -/
def avgOf {K : Subgroup G} (S : Finset K) : MonoidAlgebra ℝ G := uavg fun q : S => gl ((q : K) : G)

theorem coe_sum {κ : Type} [Fintype κ] (f : κ → H) :
    ((∑ k, f k : H) : Completion H) = ∑ k, ((f k : H) : Completion H) :=
  map_sum (Completion.toCompl : H →+ Completion H) f Finset.univ

theorem coe_avg (hΦ : IsIso Φ) {K : Subgroup G} (S : Finset K) (v : H) :
    ((Φ (avgOf S) v : H) : Completion H)
      = KazhdanProjection.averageOperator S (subRep hΦ K) (v : Completion H) := by
  rw [KazhdanProjection.averageOperator_apply, IsKazhdanPair.orbitAverage, avgOf, map_uavg, uavg_apply, uavg,
    Fintype.card_coe, Completion.coe_smul, ← Finset.sum_coe_sort S, coe_sum]
  congr 1
  exact Finset.sum_congr rfl fun q _ => (subRep_coe hΦ _ v).symm

theorem coe_avg_pow (hΦ : IsIso Φ) {K : Subgroup G} (S : Finset K) (n : ℕ) (v : H) :
    ((Φ (avgOf S ^ n) v : H) : Completion H)
      = (KazhdanProjection.averageOperator S (subRep hΦ K) ^ n) (v : Completion H) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (avgOf S), map_mul, Module.End.mul_apply, coe_avg hΦ, ih,
      pow_succ' (KazhdanProjection.averageOperator S (subRep hΦ K)), mul_apply_eq_comp]

end completion

/-! ### The estimate in a Hilbert space -/

theorem contraction_nonneg {s : ℕ} (hs : 0 < s) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    0 ≤ 1 - ε ^ 2 / (4 * s) := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h2 : ε ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  rw [sub_nonneg, div_le_one (by linarith)]
  linarith

theorem contraction_lt_one {s : ℕ} (hs : 0 < s) {ε : ℝ} (h0 : 0 < ε) : 1 - ε ^ 2 / (4 * s) < 1 := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h2 : 0 < ε ^ 2 / (4 * s) := by positivity
  linarith

/-- If the elements of the Kazhdan set move `x` by at most `m`, all elements of the group move the
image of `x` under a high power of the average by little. -/
theorem norm_sub_averageOperator_pow_le {K : Type} [Group K] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : Finset K} {ε : ℝ} (hS : IsKazhdanPair.{0, 0} K S ε)
    (h1 : 1 ∈ S) (hε1 : ε ≤ 1) (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (x : E) {m : ℝ}
    (hm : ∀ q ∈ S, ‖ρ q x - x‖ ≤ m) (n : ℕ) (g : K) :
    ‖ρ g ((KazhdanProjection.averageOperator S ρ ^ n) x) - (KazhdanProjection.averageOperator S ρ ^ n) x‖
      ≤ 2 * ((1 - ε ^ 2 / (4 * S.card)) ^ n * (m / ε)) := by
  classical
  let U := KazhdanOrthogonal.invariantSubmodule ρ
  letI : CompleteSpace U := (KazhdanProjection.isClosed_invariantSubmodule ρ).completeSpace_coe
  obtain ⟨p, w, hp, hw, hx⟩ : ∃ p w : E, p ∈ U ∧ w ∈ Uᗮ ∧ p + w = x :=
    ⟨U.starProjection x, Uᗮ.starProjection x, U.starProjection_apply_mem x, Uᗮ.starProjection_apply_mem x,
      U.starProjection_add_starProjection_orthogonal x⟩
  have hpg : ∀ g, ρ g p = p := (KazhdanOrthogonal.mem_invariantSubmodule ρ p).1 hp
  have h2 : (KazhdanProjection.averageOperator S ρ ^ n) x
      = p + (KazhdanProjection.averageOperator S ρ ^ n) w := by
    rw [← hx, map_add, KazhdanProjection.averageOperator_pow_apply_of_invariant S h1 ρ hp n]
  have h3 : ∀ (g : K) (z : E), ρ g (p + z) - (p + z) = ρ g z - z := fun g z => by
    rw [map_add, hpg]; abel
  have hw1 : ‖w‖ ≤ m / ε := by
    rw [le_div_iff₀ hS.1]
    by_cases h0 : w = 0
    · rw [h0, norm_zero, zero_mul]
      exact (norm_nonneg _).trans (hm 1 h1)
    · obtain ⟨q, hq, h⟩ := KazhdanOrthogonal.exists_moved_mul_norm_of_mem_orthogonal hS ρ hw h0
      have h5 := hm q hq
      rw [← hx, h3] at h5
      linarith
  rw [h2, h3]
  have h4 := KazhdanProjection.norm_averageOperator_pow_le hS S (Finset.Subset.refl S) h1 hε1 ρ hw n
  have hc : 0 ≤ (1 - ε ^ 2 / (4 * S.card)) ^ n :=
    pow_nonneg (contraction_nonneg (Finset.card_pos.2 ⟨1, h1⟩) hS.1 hε1) n
  have h6 := mul_le_mul_of_nonneg_left hw1 hc
  calc ‖ρ g ((KazhdanProjection.averageOperator S ρ ^ n) w) - (KazhdanProjection.averageOperator S ρ ^ n) w‖
      ≤ ‖ρ g ((KazhdanProjection.averageOperator S ρ ^ n) w)‖
        + ‖(KazhdanProjection.averageOperator S ρ ^ n) w‖ := norm_sub_le _ _
    _ = 2 * ‖(KazhdanProjection.averageOperator S ρ ^ n) w‖ := by rw [(ρ g).norm_map]; ring
    _ ≤ _ := by linarith

/-! ### Smoothing in all actions at once -/

variable {G : Type} [Group G]

/-- A member of the family moves `v` by at most the root of the displacement. -/
theorem norm_le_sqrt_en {σ : Type} [Fintype σ] (u : σ → G) {H : Type} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (v : H) (x : σ) :
    ‖Φ (gl (u x)) v - v‖ ≤ √(Lamps.en u Φ v) :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun x => ‖Φ (gl (u x)) v - v‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ x))

/-- **Averages are smoothing.**  `S` generates the subgroup `K` with property (T).  For every
finite family `u` of elements of `K` that contains `S`, and every `r > 0`, a finite average `ν` of
products of elements of `S` reduces the squared displacement by `u` to `r` times its value. -/
theorem exists_smooth_avg {K : Subgroup G} (hK : HasKazhdanPropertyT.{0, 0} K) :
    ∃ S : Finset K, 1 ∈ S ∧ Subgroup.closure (S : Set K) = ⊤ ∧
      ∀ {σ : Type} [Fintype σ] (u : σ → G), (∀ x, u x ∈ K) → (∀ q ∈ S, ∃ x, u x = (q : G)) →
        ∀ r : ℝ, 0 < r → ∃ ν : MonoidAlgebra ℝ G, IsAvg ν ∧ (∃ C, 0 ≤ C ∧ Lamps.Ctl u ν C) ∧
          ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
            (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ →
              ∀ v, Lamps.en u Φ (Φ ν v) ≤ r * Lamps.en u Φ v := by
  classical
  obtain ⟨S, ε, h1, -, hgen, hε, hε1, hS⟩ :=
    KazhdanProjection.HasKazhdanPropertyT.exists_symmetric_generating_pair hK
  refine ⟨S, h1, hgen, ?_⟩
  intro σ _ u hu hSu r hr
  haveI : Nonempty S := ⟨⟨1, h1⟩⟩
  have hcard : 0 < S.card := Finset.card_pos.2 ⟨1, h1⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card σ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact Nat.cast_nonneg _
  have hN1 : N + 1 ≠ 0 := by positivity
  have hε0 : ε ≠ 0 := hε.ne'
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ t ^ 2 = r := ⟨√r, Real.sqrt_pos.2 hr, Real.sq_sqrt hr.le⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < t * ε / (2 * (N + 1)) by positivity)
    (contraction_lt_one hcard hε)
  refine ⟨avgOf S ^ n, IsAvg.pow (IsAvg.uavg fun _ => IsAvg.single _) n, ?_, ?_⟩
  · -- the average is controlled by the family
    obtain ⟨C, hC, h⟩ := exists_unif (κ := S) (P := fun q C => Lamps.Ctl u (gl ((q : K) : G)) C)
      (fun _ _ _ hCC h => h.weaken hCC) fun q => Lamps.exists_ctl (by
        obtain ⟨x, hx⟩ := hSu q.1 q.2
        rw [← hx]; exact Subgroup.subset_closure ⟨x, rfl⟩)
    exact ⟨n * C, by positivity, (Lamps.ctl_avg h).npow n⟩
  · intro H _ _ Φ hΦ v
    have hm : ∀ q ∈ S, ‖subRep hΦ K q (v : Completion H) - (v : Completion H)‖ ≤ √(Lamps.en u Φ v) := by
      intro q hq
      obtain ⟨x, hx⟩ := hSu q hq
      rw [subRep_coe, ← Completion.coe_sub, Completion.norm_coe, ← hx]
      exact norm_le_sqrt_en u Φ v x
    have h2 : 2 * (1 - ε ^ 2 / (4 * S.card)) ^ n ≤ t / (N + 1) * ε := by
      calc 2 * (1 - ε ^ 2 / (4 * S.card)) ^ n ≤ 2 * (t * ε / (2 * (N + 1))) := by linarith
        _ = t / (N + 1) * ε := by field_simp
    have hterm : ∀ x, ‖Φ (gl (u x)) (Φ (avgOf S ^ n) v) - Φ (avgOf S ^ n) v‖ ^ 2
        ≤ (t / (N + 1)) ^ 2 * Lamps.en u Φ v := by
      intro x
      have h3 := norm_sub_averageOperator_pow_le hS h1 hε1 (subRep hΦ K) (v : Completion H) hm n ⟨u x, hu x⟩
      rw [← coe_avg_pow hΦ, subRep_coe, ← Completion.coe_sub, Completion.norm_coe] at h3
      have h4 : 2 * ((1 - ε ^ 2 / (4 * S.card)) ^ n * (√(Lamps.en u Φ v) / ε)) ≤ t / (N + 1) * √(Lamps.en u Φ v) := by
        have h5 : 0 ≤ √(Lamps.en u Φ v) / ε := by positivity
        calc _ = 2 * (1 - ε ^ 2 / (4 * S.card)) ^ n * (√(Lamps.en u Φ v) / ε) := by ring
          _ ≤ t / (N + 1) * ε * (√(Lamps.en u Φ v) / ε) := mul_le_mul_of_nonneg_right h2 h5
          _ = _ := by field_simp
      calc _ ≤ (t / (N + 1) * √(Lamps.en u Φ v)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h3.trans h4) 2
        _ = _ := by rw [mul_pow, Real.sq_sqrt (Lamps.en_nonneg u Φ v)]
    calc Lamps.en u Φ (Φ (avgOf S ^ n) v) ≤ ∑ _x : σ, (t / (N + 1)) ^ 2 * Lamps.en u Φ v :=
          Finset.sum_le_sum fun x _ => hterm x
      _ = N * (t / (N + 1)) ^ 2 * Lamps.en u Φ v := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN, mul_assoc]
      _ ≤ r * Lamps.en u Φ v := by
          refine mul_le_mul_of_nonneg_right ?_ (Lamps.en_nonneg u Φ v)
          rw [← ht, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
          have h6 : 0 ≤ t ^ 2 * (N ^ 2 + N + 1) := by positivity
          nlinarith

end

end GroupApproximation.TwoTapes.Branching
