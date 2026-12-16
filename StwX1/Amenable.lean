/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StwX1.Defs
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Tactic
public import Mathlib.Topology.Sequences

/-!
# An amenable trace from almost invariant finite families of vectors

Let `e n : Y n → H` be finite orthonormal families in a Hilbert space `H`, and let `A` be a closed
star subalgebra of `B(H)` contained in the closed span of a countable set `S`. Suppose that for each
`b ∈ S` the vectors `b (e n y)` lie, on average over `y`, almost in the span of the family `e n`.
Then, after passing to a subsequence, the averages of `⟪e n y, a (e n y)⟫` converge to an amenable
trace on `A`. This is `exists_amenable_trace`.
-/

@[expose] public section

set_option autoImplicit false

namespace StwX1

open Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

section Limits

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Contractive linear functionals that converge on a set converge on its closed span. -/
theorem tendsto_of_mem_closure (f : ℕ → V →ₗ[ℂ] ℂ) (hf : ∀ n a, ‖f n a‖ ≤ ‖a‖) (S : Set V)
    (hS : ∀ b ∈ S, ∃ L, Tendsto (fun n => f n b) atTop (𝓝 L)) {a : V}
    (ha : a ∈ closure (Submodule.span ℂ S : Set V)) :
    ∃ L, Tendsto (fun n => f n a) atTop (𝓝 L) := by
  have h1 : ∀ b ∈ Submodule.span ℂ S, ∃ L, Tendsto (fun n => f n b) atTop (𝓝 L) := by
    intro b hb
    refine Submodule.span_induction
      (p := fun b _ => ∃ L, Tendsto (fun n => f n b) atTop (𝓝 L)) hS ?_ ?_ ?_ hb
    · refine ⟨0, ?_⟩
      simp only [map_zero]
      exact tendsto_const_nhds
    · rintro x y _ _ ⟨L, hL⟩ ⟨K, hK⟩
      refine ⟨L + K, ?_⟩
      simp only [map_add]
      exact hL.add hK
    · rintro c x _ ⟨L, hL⟩
      refine ⟨c * L, ?_⟩
      simp only [map_smul, smul_eq_mul]
      exact hL.const_mul c
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
  obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.mp ha (ε / 4) (by linarith)
  obtain ⟨L, hL⟩ := h1 b hb
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hL.cauchySeq (ε / 4) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn
  rw [dist_eq_norm] at h2 hab ⊢
  have h3 : f n a - f N a = f n (a - b) + (f n b - f N b) - f N (a - b) := by
    rw [map_sub, map_sub]
    ring
  rw [h3]
  have h4 := hf n (a - b)
  have h5 := hf N (a - b)
  have h6 := norm_sub_le (f n (a - b) + (f n b - f N b)) (f N (a - b))
  have h7 := norm_add_le (f n (a - b)) (f n b - f N b)
  linarith

/-- Contractive linear functionals have a subsequence that converges on a given countable set. -/
theorem exists_subseq (f : ℕ → V →ₗ[ℂ] ℂ) (hf : ∀ n a, ‖f n a‖ ≤ ‖a‖) {S : Set V}
    (hS : S.Countable) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ b ∈ S, ∃ L, Tendsto (fun n => f (ψ n) b) atTop (𝓝 L) := by
  have : Countable S := hS.to_subtype
  have hK : IsCompact (Set.pi Set.univ fun b : S => Metric.closedBall (0 : ℂ) ‖(b : V)‖) :=
    isCompact_univ_pi fun b => isCompact_closedBall _ _
  obtain ⟨L, _, ψ, hψ, hL⟩ := hK.tendsto_subseq (x := fun n (b : S) => f n b) (by
    intro n
    refine Set.mem_univ_pi.mpr fun b => ?_
    rw [mem_closedBall_zero_iff]
    exact hf n b)
  refine ⟨ψ, hψ, fun b hb => ⟨L ⟨b, hb⟩, ?_⟩⟩
  exact (tendsto_pi_nhds.mp hL) ⟨b, hb⟩

end Limits

section Compress

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Y : FiniteCarrier}

/-- The compression of an operator to the span of a finite family, as a matrix. -/
noncomputable def compress (e : Y → H) : (H →L[ℂ] H) →ₗ[ℂ] Matrix Y Y ℂ where
  toFun a := Matrix.of fun x y => ⟪e x, a (e y)⟫_ℂ
  map_add' a b := by
    ext x y
    show ⟪e x, a (e y) + b (e y)⟫_ℂ = ⟪e x, a (e y)⟫_ℂ + ⟪e x, b (e y)⟫_ℂ
    exact inner_add_right _ _ _
  map_smul' c a := by
    ext x y
    show ⟪e x, c • a (e y)⟫_ℂ = c * ⟪e x, a (e y)⟫_ℂ
    exact inner_smul_right _ _ _

theorem compress_apply (e : Y → H) (a : H →L[ℂ] H) (x y : Y) :
    compress e a x y = ⟪e x, a (e y)⟫_ℂ := rfl

/-- The component of a vector orthogonal to a finite orthonormal family. -/
noncomputable def off (e : Y → H) (w : H) : H := w - ∑ z, ⟪e z, w⟫_ℂ • e z

theorem off_add (e : Y → H) (v w : H) : off e (v + w) = off e v + off e w := by
  simp only [off, inner_add_right, add_smul, Finset.sum_add_distrib]
  abel

theorem off_smul (e : Y → H) (c : ℂ) (w : H) : off e (c • w) = c • off e w := by
  simp only [off, inner_smul_right, mul_smul, smul_sub, Finset.smul_sum]

theorem inner_off {e : Y → H} (he : Orthonormal ℂ e) (x : Y) (w : H) : ⟪e x, off e w⟫_ℂ = 0 := by
  rw [off, inner_sub_right, he.inner_right_fintype (fun z => ⟪e z, w⟫_ℂ) x, sub_self]

theorem norm_off_le {e : Y → H} (he : Orthonormal ℂ e) (w : H) : ‖off e w‖ ≤ ‖w‖ := by
  have h1 : ⟪off e w, ∑ z, ⟪e z, w⟫_ℂ • e z⟫_ℂ = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [inner_smul_right, ← inner_conj_symm (off e w) (e z), inner_off he, map_zero, mul_zero]
  have h2 : ⟪off e w, off e w⟫_ℂ = ⟪off e w, w⟫_ℂ := by
    calc ⟪off e w, off e w⟫_ℂ = ⟪off e w, w - ∑ z, ⟪e z, w⟫_ℂ • e z⟫_ℂ := rfl
      _ = ⟪off e w, w⟫_ℂ := by rw [inner_sub_right, h1, sub_zero]
  have h3 : ‖off e w‖ ^ 2 ≤ ‖off e w‖ * ‖w‖ := by
    calc ‖off e w‖ ^ 2 = (⟪off e w, off e w⟫_ℂ).re :=
          InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _
      _ = (⟪off e w, w⟫_ℂ).re := by rw [h2]
      _ ≤ ‖⟪off e w, w⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖off e w‖ * ‖w‖ := norm_inner_le_norm _ _
  by_contra hcon
  rw [not_le] at hcon
  have h4 : 0 < ‖off e w‖ := (norm_nonneg w).trans_lt hcon
  nlinarith

/-- The average square distance of the vectors `b (e y)` from the span of the family. -/
noncomputable def leak (e : Y → H) (b : H →L[ℂ] H) : ℝ :=
  (∑ y, ‖off e (b (e y))‖ ^ 2) / Fintype.card Y

theorem leak_nonneg (e : Y → H) (b : H →L[ℂ] H) : 0 ≤ leak e b :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem leak_le {e : Y → H} (he : Orthonormal ℂ e) (b : H →L[ℂ] H) : leak e b ≤ ‖b‖ ^ 2 := by
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (sq_nonneg _) ?_
  calc ∑ y, ‖off e (b (e y))‖ ^ 2 ≤ ∑ _y : Y, ‖b‖ ^ 2 := by
        refine Finset.sum_le_sum fun y _ => ?_
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        refine (norm_off_le he _).trans ((b.le_opNorm _).trans ?_)
        rw [he.1 y, mul_one]
    _ = ‖b‖ ^ 2 * Fintype.card Y := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem leak_add (e : Y → H) (a b : H →L[ℂ] H) :
    leak e (a + b) ≤ 2 * leak e a + 2 * leak e b := by
  have h1 : ∀ y : Y, ‖off e ((a + b) (e y))‖ ^ 2 ≤
      2 * ‖off e (a (e y))‖ ^ 2 + 2 * ‖off e (b (e y))‖ ^ 2 := by
    intro y
    have e1 : off e ((a + b) (e y)) = off e (a (e y)) + off e (b (e y)) := off_add e _ _
    rw [e1]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (off e (a (e y))) (off e (b (e y)))) 2
    have h3 := sq_nonneg (‖off e (a (e y))‖ - ‖off e (b (e y))‖)
    linarith
  calc leak e (a + b) ≤
        (∑ y, (2 * ‖off e (a (e y))‖ ^ 2 + 2 * ‖off e (b (e y))‖ ^ 2)) / Fintype.card Y :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => h1 y) (Nat.cast_nonneg _)
    _ = 2 * leak e a + 2 * leak e b := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, leak, leak]
        ring

theorem leak_smul (e : Y → H) (c : ℂ) (b : H →L[ℂ] H) :
    leak e (c • b) = ‖c‖ ^ 2 * leak e b := by
  have h1 : ∀ y : Y, ‖off e ((c • b) (e y))‖ ^ 2 = ‖c‖ ^ 2 * ‖off e (b (e y))‖ ^ 2 := by
    intro y
    have e1 : off e ((c • b) (e y)) = c • off e (b (e y)) := off_smul e _ _
    rw [e1, norm_smul, mul_pow]
  rw [leak, leak, Finset.sum_congr rfl fun y _ => h1 y, ← Finset.mul_sum, mul_div_assoc]

/-- The defect of multiplicativity of the compression, in the Hilbert–Schmidt norm. -/
theorem hilbertSchmidtNorm_defect_le {e : Y → H} (he : Orthonormal ℂ e) (a b : H →L[ℂ] H) :
    hilbertSchmidtNorm Y (compress e (a * b) - compress e a * compress e b) ≤
      √(‖a‖ ^ 2 * leak e b) := by
  have h1 : ∀ x y : Y, (compress e (a * b) - compress e a * compress e b) x y =
      ⟪e x, a (off e (b (e y)))⟫_ℂ := by
    intro x y
    rw [Matrix.sub_apply, Matrix.mul_apply, off, map_sub, map_sum, inner_sub_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [compress_apply, compress_apply, map_smul, inner_smul_right, mul_comm]
  have h2 : ∀ y : Y, ∑ x : Y, Complex.normSq
      ((compress e (a * b) - compress e a * compress e b) x y) ≤
        ‖a‖ ^ 2 * ‖off e (b (e y))‖ ^ 2 := by
    intro y
    calc ∑ x : Y, Complex.normSq ((compress e (a * b) - compress e a * compress e b) x y)
        = ∑ x : Y, ‖⟪e x, a (off e (b (e y)))⟫_ℂ‖ ^ 2 :=
          Finset.sum_congr rfl fun x _ => by rw [h1, Complex.normSq_eq_norm_sq]
      _ ≤ ‖a (off e (b (e y)))‖ ^ 2 := he.sum_inner_products_le _
      _ ≤ (‖a‖ * ‖off e (b (e y))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (a.le_opNorm _) 2
      _ = ‖a‖ ^ 2 * ‖off e (b (e y))‖ ^ 2 := mul_pow _ _ _
  refine Real.sqrt_le_sqrt ?_
  rw [leak, ← mul_div_assoc, Finset.sum_comm, Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => h2 y) (Nat.cast_nonneg _)

theorem normalizedTrace_le_hilbertSchmidtNorm (T : Matrix Y Y ℂ) :
    ‖normalizedTrace Y T‖ ≤ hilbertSchmidtNorm Y T := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : ‖Matrix.trace T‖ ^ 2 ≤
      Fintype.card Y * ∑ i : Y, ∑ j : Y, Complex.normSq (T i j) := by
    calc ‖Matrix.trace T‖ ^ 2 ≤ (∑ i : Y, ‖T i i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ Fintype.card Y * ∑ i : Y, ‖T i i‖ ^ 2 := by
          have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Y))
            (f := fun i => ‖T i i‖)
          rwa [Finset.card_univ] at h2
      _ ≤ Fintype.card Y * ∑ i : Y, ∑ j : Y, Complex.normSq (T i j) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
          rw [← Complex.normSq_eq_norm_sq]
          exact Finset.single_le_sum (f := fun j => Complex.normSq (T i j))
            (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  rw [normalizedTrace, norm_div, Complex.norm_natCast, div_pow]
  rcases Nat.eq_zero_or_pos (Fintype.card Y) with h0 | h0
  · rw [h0]
    simp
  · have h3 : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr h0
    rw [div_le_div_iff₀ (pow_pos h3 2) h3]
    calc ‖Matrix.trace T‖ ^ 2 * Fintype.card Y
        ≤ (Fintype.card Y * ∑ i : Y, ∑ j : Y, Complex.normSq (T i j)) * Fintype.card Y :=
          mul_le_mul_of_nonneg_right h1 h3.le
      _ = (∑ i : Y, ∑ j : Y, Complex.normSq (T i j)) * (Fintype.card Y : ℝ) ^ 2 := by ring

/-- The normalized trace of a compression is an average of matrix coefficients. -/
theorem normalizedTrace_compress (e : Y → H) (a : H →L[ℂ] H) :
    normalizedTrace Y (compress e a) = (∑ y, ⟪e y, a (e y)⟫_ℂ) / Fintype.card Y := rfl

theorem norm_normalizedTrace_compress_le {e : Y → H} (he : Orthonormal ℂ e) (a : H →L[ℂ] H) :
    ‖normalizedTrace Y (compress e a)‖ ≤ ‖a‖ := by
  rw [normalizedTrace_compress, norm_div, Complex.norm_natCast]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (norm_nonneg _) ?_
  calc ‖∑ y, ⟪e y, a (e y)⟫_ℂ‖ ≤ ∑ _y : Y, ‖a‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        refine (norm_inner_le_norm _ _).trans ?_
        rw [he.1 y, one_mul]
        refine (a.le_opNorm _).trans ?_
        rw [he.1 y, mul_one]
    _ = ‖a‖ * Fintype.card Y := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem compress_one {e : Y → H} (he : Orthonormal ℂ e) :
    compress e (1 : H →L[ℂ] H) = 1 := by
  ext x y
  have h1 : compress e (1 : H →L[ℂ] H) x y = ⟪e x, e y⟫_ℂ := rfl
  rw [h1, orthonormal_iff_ite.mp he x y, Matrix.one_apply]

theorem inner_self_ofReal (w : H) : ⟪w, w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
  · rw [Complex.ofReal_im]
    exact inner_self_im (𝕜 := ℂ) w

variable [CompleteSpace H]

/-- Compressions are completely positive. -/
theorem compress_form (e : Y → H) {m : ℕ} (a : Fin m → H →L[ℂ] H) (ξ : Fin m → Y → ℂ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, ∑ x : Y, ∑ y : Y,
      star (ξ i x) * compress e (star (a i) * a j) x y * ξ j y := by
  obtain ⟨w, hw⟩ : ∃ w : H, w = ∑ i : Fin m, ∑ x : Y, ξ i x • a i (e x) := ⟨_, rfl⟩
  have h1 : ∑ i : Fin m, ∑ j : Fin m, ∑ x : Y, ∑ y : Y,
      star (ξ i x) * compress e (star (a i) * a j) x y * ξ j y = ⟪w, w⟫_ℂ := by
    conv_rhs => rw [hw]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h2 : compress e (star (a i) * a j) x y = ⟪a i (e x), a j (e y)⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_right (a i) (e x) (a j (e y))
    rw [h2, inner_smul_left, inner_smul_right, Complex.star_def]
    ring
  rw [h1, inner_self_ofReal]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

end Compress

section Trace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Y : ℕ → FiniteCarrier}

/-- Small leakage passes to the closed span. -/
theorem leak_tendsto_of_mem_closure (e : ∀ n, Y n → H) (he : ∀ n, Orthonormal ℂ (e n))
    (S : Set (H →L[ℂ] H)) (hS : ∀ b ∈ S, Tendsto (fun n => leak (e n) b) atTop (𝓝 0))
    {a : H →L[ℂ] H} (ha : a ∈ closure (Submodule.span ℂ S : Set (H →L[ℂ] H))) :
    Tendsto (fun n => leak (e n) a) atTop (𝓝 0) := by
  have h1 : ∀ b ∈ Submodule.span ℂ S, Tendsto (fun n => leak (e n) b) atTop (𝓝 0) := by
    intro b hb
    refine Submodule.span_induction
      (p := fun b _ => Tendsto (fun n => leak (e n) b) atTop (𝓝 0)) hS ?_ ?_ ?_ hb
    · have h0 : ∀ n, leak (e n) (0 : H →L[ℂ] H) = 0 := by
        intro n
        have h2 := leak_smul (e n) 0 (0 : H →L[ℂ] H)
        rwa [zero_smul, norm_zero, zero_pow two_ne_zero, zero_mul] at h2
      simp only [h0]
      exact tendsto_const_nhds
    · intro x y _ _ hx hy
      have h2 : Tendsto (fun n => 2 * leak (e n) x + 2 * leak (e n) y) atTop (𝓝 0) := by
        simpa using (hx.const_mul 2).add (hy.const_mul 2)
      exact squeeze_zero (fun n => leak_nonneg _ _) (fun n => leak_add _ _ _) h2
    · intro c x _ hx
      have h2 : Tendsto (fun n => ‖c‖ ^ 2 * leak (e n) x) atTop (𝓝 0) := by
        simpa using hx.const_mul (‖c‖ ^ 2)
      exact h2.congr fun n => (leak_smul _ _ _).symm
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have hδ : 0 < min 1 (ε / 4) := lt_min one_pos (by linarith)
  obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.mp ha _ hδ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h1 b hb) (ε / 4) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (leak_nonneg _ _)] at h2 ⊢
  rw [dist_eq_norm] at hab
  have h3 : ‖a - b‖ < 1 := hab.trans_le (min_le_left _ _)
  have h4 : ‖a - b‖ < ε / 4 := hab.trans_le (min_le_right _ _)
  have h5 := leak_add (e n) (a - b) b
  rw [sub_add_cancel] at h5
  have h6 := leak_le (he n) (a - b)
  have h7 : ‖a - b‖ ^ 2 ≤ ‖a - b‖ := by nlinarith [norm_nonneg (a - b)]
  linarith

/-- **Amenable traces from almost invariant finite families.** The trace that comes out vanishes on
every operator all of whose compressions have trace zero. -/
theorem exists_amenable_trace (e : ∀ n, Y n → H) (he : ∀ n, Orthonormal ℂ (e n))
    (hY : ∀ n, Nonempty (Y n)) (A : StarSubalgebra ℂ (H →L[ℂ] H))
    [IsClosed (A : Set (H →L[ℂ] H))] {S : Set (H →L[ℂ] H)} (hS : S.Countable)
    (hA : ∀ a ∈ A, a ∈ closure (Submodule.span ℂ S : Set (H →L[ℂ] H)))
    (hleak : ∀ b ∈ S, Tendsto (fun n => leak (e n) b) atTop (𝓝 0)) :
    ∃ τ : TracialState A, IsAmenableTrace τ ∧
      ∀ a : A, (∀ n, normalizedTrace (Y n) (compress (e n) a.1) = 0) → τ.toLinearMap a = 0 := by
  -- the averaged diagonal coefficients
  let f : ℕ → (H →L[ℂ] H) →ₗ[ℂ] ℂ := fun n =>
    { toFun := fun a => normalizedTrace (Y n) (compress (e n) a)
      map_add' := fun a b => by
        show normalizedTrace (Y n) (compress (e n) (a + b)) =
          normalizedTrace (Y n) (compress (e n) a) + normalizedTrace (Y n) (compress (e n) b)
        simp only [normalizedTrace, map_add, Matrix.trace_add, add_div]
      map_smul' := fun c a => by
        show normalizedTrace (Y n) (compress (e n) (c • a)) =
          c * normalizedTrace (Y n) (compress (e n) a)
        simp only [normalizedTrace, map_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc] }
  have hfdef : ∀ n a, f n a = normalizedTrace (Y n) (compress (e n) a) := fun _ _ => rfl
  have hf : ∀ n a, ‖f n a‖ ≤ ‖a‖ := fun n a => norm_normalizedTrace_compress_le (he n) a
  obtain ⟨ψ, hψ, hψS⟩ := exists_subseq f hf hS
  have hlim : ∀ a : A, ∃ L, Tendsto (fun n => f (ψ n) a.1) atTop (𝓝 L) := fun a =>
    tendsto_of_mem_closure (fun n => f (ψ n)) (fun n b => hf (ψ n) b) S hψS (hA a.1 a.2)
  choose L hL using hlim
  have hleakA : ∀ a : A, Tendsto (fun n => leak (e (ψ n)) a.1) atTop (𝓝 0) := fun a =>
    (leak_tendsto_of_mem_closure e he S hleak (hA a.1 a.2)).comp hψ.tendsto_atTop
  -- asymptotic multiplicativity in the Hilbert–Schmidt norm
  have hmul : ∀ a b : A, Tendsto (fun n => hilbertSchmidtNorm (Y (ψ n))
      (compress (e (ψ n)) (a.1 * b.1) - compress (e (ψ n)) a.1 * compress (e (ψ n)) b.1))
        atTop (𝓝 0) := by
    intro a b
    have h1 : Tendsto (fun n => √(‖a.1‖ ^ 2 * leak (e (ψ n)) b.1)) atTop (𝓝 0) := by
      have h2 := ((hleakA b).const_mul (‖a.1‖ ^ 2)).sqrt
      rwa [mul_zero, Real.sqrt_zero] at h2
    exact squeeze_zero (fun n => Real.sqrt_nonneg _)
      (fun n => hilbertSchmidtNorm_defect_le (he _) _ _) h1
  have htr : ∀ a b : A, Tendsto (fun n => f (ψ n) (a.1 * b.1) - normalizedTrace (Y (ψ n))
      (compress (e (ψ n)) a.1 * compress (e (ψ n)) b.1)) atTop (𝓝 0) := by
    intro a b
    refine squeeze_zero_norm (fun n => ?_) (hmul a b)
    have h1 : f (ψ n) (a.1 * b.1) - normalizedTrace (Y (ψ n))
        (compress (e (ψ n)) a.1 * compress (e (ψ n)) b.1) = normalizedTrace (Y (ψ n))
          (compress (e (ψ n)) (a.1 * b.1) -
            compress (e (ψ n)) a.1 * compress (e (ψ n)) b.1) := by
      rw [hfdef, normalizedTrace, normalizedTrace, normalizedTrace, Matrix.trace_sub, sub_div]
    rw [h1]
    exact normalizedTrace_le_hilbertSchmidtNorm _
  let τ : TracialState A :=
    { toLinearMap :=
        { toFun := L
          map_add' := fun a b => by
            refine tendsto_nhds_unique (hL (a + b)) (((hL a).add (hL b)).congr fun n => ?_)
            exact (map_add (f (ψ n)) a.1 b.1).symm
          map_smul' := fun c a => by
            refine tendsto_nhds_unique (hL (c • a)) (((hL a).const_mul c).congr fun n => ?_)
            exact (map_smul (f (ψ n)) c a.1).symm }
      map_one := by
        refine tendsto_nhds_unique (hL 1) (tendsto_const_nhds.congr fun n => ?_)
        have h1 : f (ψ n) (1 : H →L[ℂ] H) = 1 := by
          have h2 : ((Fintype.card (Y (ψ n)) : ℕ) : ℂ) ≠ 0 := by
            have := hY (ψ n)
            exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          rw [hfdef, compress_one (he _), normalizedTrace, Matrix.trace_one, div_self h2]
        exact h1.symm
      map_star_mul_self_nonneg := fun x => by
        refine ge_of_tendsto' (hL (star x * x)) fun n => ?_
        have h1 : ∀ y, ⟪e (ψ n) y, (star x.1 * x.1) (e (ψ n) y)⟫_ℂ =
            ((‖x.1 (e (ψ n) y)‖ ^ 2 : ℝ) : ℂ) := fun y =>
          (ContinuousLinearMap.adjoint_inner_right x.1 (e (ψ n) y) (x.1 (e (ψ n) y))).trans
            (inner_self_ofReal _)
        have h2 : f (ψ n) (star x.1 * x.1) =
            (((∑ y, ‖x.1 (e (ψ n) y)‖ ^ 2) / Fintype.card (Y (ψ n)) : ℝ) : ℂ) := by
          rw [hfdef, normalizedTrace_compress, Finset.sum_congr rfl fun y _ => h1 y,
            Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
        have h3 : 0 ≤ f (ψ n) (star x.1 * x.1) := by
          rw [h2]
          exact Complex.zero_le_real.mpr
            (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
        exact h3
      map_mul_comm := fun a b => by
        have h1 := (hL (a * b)).sub (htr a b)
        have h2 := (hL (b * a)).sub (htr b a)
        rw [sub_zero] at h1 h2
        refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
        show f (ψ n) (b.1 * a.1) - (f (ψ n) (b.1 * a.1) - normalizedTrace (Y (ψ n))
            (compress (e (ψ n)) b.1 * compress (e (ψ n)) a.1)) =
          f (ψ n) (a.1 * b.1) - (f (ψ n) (a.1 * b.1) - normalizedTrace (Y (ψ n))
            (compress (e (ψ n)) a.1 * compress (e (ψ n)) b.1))
        rw [sub_sub_cancel, sub_sub_cancel, normalizedTrace, normalizedTrace,
          Matrix.trace_mul_comm] }
  have hτ : ∀ a, τ.toLinearMap a = L a := fun _ => rfl
  refine ⟨τ, ⟨?_⟩, ?_⟩
  · exact
      { space := fun n => Y (ψ n)
        map := fun n =>
          { toFun := fun a => compress (e (ψ n)) a.1
            map_add' := fun a b => map_add (compress (e (ψ n))) a.1 b.1
            map_smul' := fun c a => map_smul (compress (e (ψ n))) c a.1 }
        map_one := fun n => compress_one (he _)
        completelyPositive := fun n m a ξ =>
          compress_form (e (ψ n)) (fun i => (a i).1) ξ
        tendsto_mul := hmul
        tendsto_trace := fun a => by
          have h1 := ((tendsto_const_nhds (x := L a)).sub (hL a)).norm
          rw [sub_self, norm_zero] at h1
          exact h1 }
  · intro a ha
    rw [hτ]
    refine tendsto_nhds_unique (hL a) (tendsto_const_nhds.congr fun n => ?_)
    exact (ha (ψ n)).symm

end Trace

end StwX1
