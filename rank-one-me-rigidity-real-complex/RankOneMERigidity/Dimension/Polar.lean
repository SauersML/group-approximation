/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Ported from github.com/constantterm/gln (Apache-2.0), commit 9924a353b78b2920c20fdf585ae0e302d6206451,
file GaussianModel/Foundations/Existence/VonNeumannAlgebra/PolarDecomposition.lean. Changes: module system, namespace, Lean 4.37.
-/
module

public import RankOneMERigidity.Dimension.Tracial

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section
namespace RankOneMERigidity.Lib.Dim
open Filter Topology
variable {N : Type} [TracialVonNeumannAlgebra N] {x y z p q v : N} {α : Type*} {l : Filter α} {c : ℝ}

theorem exists_conv_of_monotone {a : ℕ → N} (m : Monotone a) (h : ∀ n, 0 ≤ a n) (k : ∀ n, a n ≤ 1) : ∃ x, Conv atTop a x := by
  refine exists_conv (fun n => (CStarAlgebra.norm_le_one_iff_of_nonneg _ (h n)).2 (k n)) (Metric.cauchySeq_iff'.2 fun ε e => ?_)
  have t := tendsto_atTop_ciSup (f := fun n => tr (a n)) (fun _ _ l => tr_mono (m l)) ⟨tr 1, Set.forall_mem_range.2 fun n => tr_mono (k n)⟩
  refine (Metric.cauchySeq_iff'.1 t.cauchySeq (ε ^ 2) (by positivity)).imp fun i d n l => ?_
  have p := sub_nonneg.2 (m l)
  rw [dist_toL2, ← sq_lt_sq₀ (by simp) e.le, nrm_sq, p.star_eq]
  exact (tr_mul_mono p ((sub_le_self _ (h i)).trans (k n))).trans_lt (by simpa using (le_abs_self _).trans_lt (d n l))

theorem abs_mul_eq_zero : CFC.abs x * y = 0 ↔ x * y = 0 := by
  rw [← CStarRing.star_mul_self_eq_zero_iff,
    ← (CStarRing.star_mul_self_eq_zero_iff : star (x * y) * (x * y) = 0 ↔ x * y = 0), star_mul, star_mul, (CFC.abs_nonneg x).star_eq,
    mul_assoc, ← mul_assoc (CFC.abs x), CFC.abs_mul_abs, mul_assoc, mul_assoc]

structure IsPolar (x v : N) : Prop where
  mul_abs : v * CFC.abs x = x
  star_mul : star v * x = CFC.abs x
  conv : ∃ f : ℕ → ℝ → ℝ, (∀ n, Continuous (f n)) ∧ Conv atTop (fun n => x * cfc (f n) (CFC.abs x)) v

theorem exists_inverses {a : N} (pa : 0 ≤ a) : ∃ (f : ℕ → ℝ → ℝ) (e : N), (∀ n, Continuous (f n)) ∧ (∀ n, ‖a * cfc (f n) a‖ ≤ 1) ∧
    Conv atTop (fun n => a * cfc (f n) a) e ∧ a * e = a := by
  have sa : IsSelfAdjoint a := .of_nonneg pa
  have sp {s : ℝ} (m : s ∈ spectrum ℝ a) : 0 ≤ s := spectrum_nonneg_of_nonneg pa m
  obtain ⟨f, cf, one⟩ : ∃ f : ℕ → ℝ → ℝ, (∀ n, Continuous (f n)) ∧ ∀ n s, 0 ≤ s → s * f n s = 1 - 1 / ((n + 1) * s + 1) :=
    ⟨fun n s => (n + 1) / ((n + 1) * |s| + 1), fun n => continuous_const.div (by fun_prop) fun _ => by positivity,
      fun n s p => by simp only [abs_of_nonneg p]; field_simp; ring⟩
  have ee {f : ℝ → ℝ} (c : Continuous f) : a * cfc f a = cfc (fun s => s * f s) a := by
    rw [cfc_mul (fun s => s) f a continuousOn_id c.continuousOn, cfc_id' ℝ a sa]
  have cg n : Continuous fun s => s * f n s := continuous_id.mul (cf n)
  have e0 n : 0 ≤ a * cfc (f n) a := by
    rw [ee (cf n)]
    refine cfc_nonneg fun s m => ?_
    have := sp m
    rw [one n s this, sub_nonneg]; exact div_le_self zero_le_one (le_add_of_nonneg_left (by positivity))
  have e1 n : a * cfc (f n) a ≤ 1 := by
    rw [ee (cf n)]; exact cfc_le_one _ _ fun s m => by have := sp m; rw [one n s this, sub_le_self_iff]; positivity
  obtain ⟨e, t⟩ := exists_conv_of_monotone (a := fun n => a * cfc (f n) a) (fun i j l => by
    simp only [ee (cf _)]
    exact cfc_mono (fun s m => by have := sp m; rw [one i s this, one j s this]; gcongr) (cg i).continuousOn (cg j).continuousOn) e0 e1
  refine ⟨f, e, cf, fun n => (CStarAlgebra.norm_le_one_iff_of_nonneg _ (e0 n)).2 (e1 n), t, ?_⟩
  have z : Conv atTop (fun n : ℕ => (1 / (n + 1) : ℝ) • (a * cfc (f n) a)) 0 := by
    simpa only [Conv, ContinuousLinearMap.map_smul_of_tower, zero_smul, map_zero] using Tendsto.smul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) t
  refine (add_zero _).symm.trans (((t.const_mul a).add z).eq .const (.of_forall fun n => ?_))
  rw [ee (cf n), ee (cg n), ← cfc_const_mul _ _ a (cg n).continuousOn,
    ← cfc_add a (fun s => s * (s * f n s)) _ (continuous_id.mul (cg n)).continuousOn ((cg n).const_mul _).continuousOn]
  refine (cfc_congr fun s m => ?_).trans (cfc_id' ℝ a sa)
  have := sp m
  simp only [one n s this]; field_simp; ring

theorem exists_polar (x : N) : ∃ v, IsPolar x v := by
  obtain ⟨f, e, cf, b, t, ae⟩ := exists_inverses (CFC.abs_nonneg x)
  have sa := (CFC.abs_nonneg x).star_eq
  have sf n : star (cfc (f n) (CFC.abs x)) = cfc (f n) (CFC.abs x) := cfc_predicate (f n) (CFC.abs x)
  have key (y : N) : star (x * y) * (x * y) = star (CFC.abs x * y) * (CFC.abs x * y) := by
    rw [star_mul, star_mul, sa, mul_assoc _ (CFC.abs x), ← mul_assoc (CFC.abs x), CFC.abs_mul_abs]; simp only [mul_assoc]
  obtain ⟨v, h⟩ := exists_conv (a := fun n => x * cfc (f n) (CFC.abs x)) (c := 1)
    (fun n => by
      rw [← sq_le_one_iff₀ (norm_nonneg _), sq, ← CStarRing.norm_star_mul_self, key, CStarRing.norm_star_mul_self]
      exact (mul_le_of_le_one_left (norm_nonneg _) (b n)).trans (b n))
    (by simpa only [Metric.cauchySeq_iff, dist_toL2, ← mul_sub, tracialL2Norm, key] using Tendsto.cauchySeq t)
  have xe : x * e = x := by simpa only [mul_sub, sub_eq_zero, mul_one, ae, true_iff] using abs_mul_eq_zero (x := x) (y := e - 1)
  refine ⟨v, ?_, ?_, f, cf, h⟩
  · exact ((h.mul_const _).eq (t.const_mul x) (.of_forall fun n => by rw [mul_assoc, ((Commute.refl (CFC.abs x)).cfc_real _).eq])).trans xe
  · rw [(h.star.mul_const x).eq (t.const_mul (CFC.abs x)).star (.of_forall fun n => by simp only [star_mul, sf, sa, mul_assoc, CFC.abs_mul_abs]), ae, sa]

namespace IsPolar
variable (h : IsPolar x v)
include h

theorem left_zero : y * v = 0 ↔ y * x = 0 :=
  ⟨fun e => by rw [← h.mul_abs, ← mul_assoc, e, zero_mul], fun e => let ⟨_, _, t⟩ := h.conv; (t.const_mul y).eq .const (by simp [← mul_assoc, e])⟩

theorem right_zero : v * y = 0 ↔ x * y = 0 := by
  refine ⟨fun e => abs_mul_eq_zero.1 ?_, fun e => let ⟨f, _, t⟩ := h.conv; (t.mul_const y).eq .const (.of_forall fun n => ?_)⟩
  · rw [← (CFC.abs_nonneg x).star_eq, ← h.star_mul]; simp [mul_assoc, e]
  · rw [mul_assoc, ← abs_mul_eq_zero, ← mul_assoc, ← ((Commute.refl (CFC.abs x)).cfc_real _).eq, mul_assoc, abs_mul_eq_zero.2 e, mul_zero]

theorem mul_star_mul : v * star v * v = v := by
  simpa [sub_mul, sub_eq_zero] using (h.left_zero (y := v * star v - 1)).2 (by simp [sub_mul, mul_assoc, h.star_mul, h.mul_abs])

theorem star_mul_star : star v * v * star v = star v := by simpa [mul_assoc] using congrArg star h.mul_star_mul
theorem isProj : IsStarProjection (v * star v) := ⟨by rw [IsIdempotentElem, ← mul_assoc, h.mul_star_mul], .mul_star_self v⟩
theorem isProj' : IsStarProjection (star v * v) := ⟨by rw [IsIdempotentElem, ← mul_assoc, h.star_mul_star], .star_mul_self v⟩

end IsPolar

theorem exists_supp (x : N) : ∃ p, IsStarProjection p ∧ ∀ y, y * p = 0 ↔ y * x = 0 :=
  let ⟨v, h⟩ := exists_polar x
  ⟨_, h.isProj, fun y => .trans ⟨fun e => by rw [← h.mul_star_mul, ← mul_assoc, e, zero_mul], fun e => by rw [← mul_assoc, e, zero_mul]⟩ h.left_zero⟩

def supp (x : N) : N := (exists_supp x).choose

theorem isProj_supp (x : N) : IsStarProjection (supp x) := (exists_supp x).choose_spec.1
theorem mul_supp_eq_zero : y * supp x = 0 ↔ y * x = 0 := (exists_supp x).choose_spec.2 y
@[simp] theorem star_supp (x : N) : star (supp x) = supp x := (isProj_supp x).2
theorem mul_supp_eq : y * supp x = z * supp x ↔ y * x = z * x := by simpa [sub_mul, sub_eq_zero] using mul_supp_eq_zero (y := y - z) (x := x)
@[simp] theorem supp_mul (x : N) : supp x * x = x := by simpa using (mul_supp_eq (z := 1)).1 ((isProj_supp x).1.trans (one_mul _).symm)
@[simp] theorem mul_supp (x : N) : x * supp (star x) = x := star_injective (by simp)
theorem supp_mul_eq_zero : supp (star x) * y = 0 ↔ x * y = 0 := by rw [← star_eq_zero, ← star_eq_zero (x := x * y)]; simp [-star_eq_zero, mul_supp_eq_zero]

theorem supp_le (h : IsStarProjection p) : supp x ≤ p ↔ p * x = x := by
  simpa [(isProj_supp x).le_iff_mul_eq_right h] using mul_supp_eq (z := 1) (y := p) (x := x)

theorem supp_mono (h : ∀ z, z * y = 0 → z * x = 0) : supp x ≤ supp y :=
  (supp_le (isProj_supp y)).2 (by simpa [sub_mul, sub_eq_zero] using h (supp y - 1))

theorem supp_congr (h : ∀ z, z * x = 0 ↔ z * y = 0) : supp x = supp y := (supp_mono fun z => (h z).2).antisymm (supp_mono fun z => (h z).1)
theorem supp_proj (h : IsStarProjection p) : supp p = p := ((supp_le h).2 h.1).antisymm ((h.le_iff_mul_eq_right (isProj_supp p)).2 (by simp))
theorem supp_eq (h : IsStarProjection p) (e : ∀ z, z * x = 0 ↔ z * p = 0) : supp x = p := (supp_congr e).trans (supp_proj h)
theorem supp_mul_le (x y : N) : supp (x * y) ≤ supp x := supp_mono (by simp +contextual [← mul_assoc])
@[simp] theorem supp_mul_supp (x y : N) : supp (x * supp y) = supp (x * y) := supp_congr (by simp [← mul_assoc, mul_supp_eq_zero])
@[simp] theorem supp_zero : supp (0 : N) = 0 := supp_proj (.zero _)
@[simp] theorem supp_one : supp (1 : N) = 1 := supp_proj (.one _)
@[simp] theorem supp_neg (x : N) : supp (-x) = supp x := supp_congr (by simp)
theorem supp_smul {a : ℂ} (h : a ≠ 0) (x : N) : supp (a • x) = supp x := supp_congr (by simp [h])

@[simp] theorem supp_mul_star (x : N) : supp (x * star x) = supp x :=
  (supp_mul_le ..).antisymm (supp_mono fun z h => CStarRing.mul_star_self_eq_zero_iff.1 (by rw [star_mul, ← mul_assoc, mul_assoc z, h, zero_mul]))

theorem IsPolar.mul_star (h : IsPolar x v) : v * star v = supp x := by rw [← supp_proj h.isProj, supp_mul_star, supp_congr fun _ => h.left_zero]

theorem IsPolar.star_mul_self (h : IsPolar x v) : star v * v = supp (star x) := by
  rw [← supp_proj h.isProj', show supp (star v * v) = supp (star v) by simpa using supp_mul_star (star v)]
  exact supp_congr fun z => by rw [← star_eq_zero, ← star_eq_zero (x := z * star x)]; simp [-star_eq_zero, h.right_zero]

def rank (x : N) : ℝ := tr (supp x)

theorem rank_proj (h : IsStarProjection p) : rank p = tr p := by rw [rank, supp_proj h]
theorem nrm_proj (h : IsStarProjection p) : ‖p‖₂ ^ 2 = tr p := by rw [nrm_sq, h.2, h.1]
@[simp] theorem rank_nonneg (x : N) : 0 ≤ rank x := tr_nonneg (isProj_supp x).nonneg
theorem rank_le (x : N) : rank x ≤ tr (1 : N) := tr_mono (isProj_supp x).le_one
@[simp] theorem rank_zero : rank (0 : N) = 0 := by simp [rank]
@[simp] theorem rank_one : rank (1 : N) = tr (1 : N) := by simp [rank]
@[simp] theorem rank_neg (x : N) : rank (-x) = rank x := by simp [rank]
theorem rank_smul {a : ℂ} (h : a ≠ 0) (x : N) : rank (a • x) = rank x := by simp [rank, supp_smul h]
theorem rank_sub_rev (x y : N) : rank (x - y) = rank (y - x) := by rw [← rank_neg, neg_sub]
@[simp] theorem rank_star (x : N) : rank (star x) = rank x := by obtain ⟨v, h⟩ := exists_polar x; rw [rank, rank, ← h.star_mul_self, ← h.mul_star, tr_comm]
theorem rank_mul_le_left (x y : N) : rank (x * y) ≤ rank x := tr_mono (supp_mul_le x y)
theorem rank_mul_le_right (x y : N) : rank (x * y) ≤ rank y := by simpa [← star_mul] using rank_mul_le_left (star y) (star x)

@[simp] theorem rank_eq_zero : rank x = 0 ↔ x = 0 :=
  ⟨fun h => by rw [← supp_mul x, eq_zero_of_tr (isProj_supp x).nonneg h.le, zero_mul], by simp +contextual⟩

theorem rank_le_tr (h : IsStarProjection p) (e : p * x = x) : rank x ≤ tr p := tr_mono ((supp_le h).2 e)

theorem rank_add_le (x y : N) : rank (x + y) ≤ rank x + rank y := by
  have o : supp x * supp ((1 - supp x) * y) = 0 := by simp [mul_supp_eq_zero, ← mul_assoc, (isProj_supp x).mul_one_sub_self]
  have o' : supp ((1 - supp x) * y) * supp x = 0 := by simpa using congrArg star o
  grw [rank_le_tr ((isProj_supp x).add (isProj_supp _) o), map_add, ← rank_mul_le_right (1 - supp x) y]; rfl
  have := supp_mul ((1 - supp x) * y)
  rw [← mul_assoc, mul_sub, o', sub_zero, mul_one] at this
  rw [add_mul, mul_add, mul_add, this, mul_supp_eq_zero.1 o', supp_mul]; noncomm_ring

theorem rank_sub_le (x y : N) : rank (x - y) ≤ rank x + rank y := by simpa [sub_eq_add_neg] using rank_add_le x (-y)
theorem rank_triangle (x y z : N) : rank (x - z) ≤ rank (x - y) + rank (y - z) := by simpa using rank_add_le (x - y) (y - z)

theorem rank_sum_le (s : Finset α) (x : α → N) : rank (∑ a ∈ s, x a) ≤ ∑ a ∈ s, rank (x a) :=
  Finset.le_sum_of_subadditive rank rank_zero.le rank_add_le s x

theorem rank_mul_sub_le (x y x' y' : N) : rank (x * y - x' * y') ≤ rank (x - x') + rank (y - y') := by
  grw [rank_triangle _ (x' * y), ← sub_mul, ← mul_sub, rank_mul_le_left (x - x'), rank_mul_le_right x']

theorem le_rank (x y : N) : tr (1 : N) - ‖1 - x * y‖₂ ^ 2 ≤ rank x := by
  have p := (isProj_supp x).one_sub
  have : ‖1 - supp x‖₂ ≤ ‖1 - x * y‖₂ := by
    grw [show 1 - supp x = (1 - supp x) * (1 - x * y) by simp [mul_sub, sub_mul, ← mul_assoc], nrm_mul_le, p.norm_le, one_mul]; simp
  have := pow_le_pow_left₀ (by simp) this 2
  rw [nrm_proj p, map_sub] at this; rw [rank]; linarith

theorem exists_conv_supp (x : N) : ∃ y : ℕ → N, Conv atTop (fun n => x * y n) (supp x) :=
  let ⟨v, h⟩ := exists_polar x
  let ⟨f, _, t⟩ := h.conv
  ⟨fun n => cfc (f n) (CFC.abs x) * star v, by simpa [h.mul_star, mul_assoc] using t.mul_const (star v)⟩

theorem Conv.lt_rank {a : α → N} (t : Conv l a x) (h : c < rank x) : ∀ᶠ i in l, c < rank (a i) := by
  obtain ⟨y, k⟩ := exists_conv_supp x
  have := ((const (x := 1)).sub k).nrm.pow 2 |>.const_sub (tr (1 : N))
  rw [nrm_proj (isProj_supp x).one_sub, map_sub, sub_sub_cancel] at this
  obtain ⟨n, h⟩ := (this.eventually_const_lt h).exists
  exact ((((const.sub (t.mul_const (y n))).nrm.pow 2).const_sub _).eventually_const_lt h).mono fun i h => h.trans_le (le_rank ..)

theorem Conv.rank_le [l.NeBot] {a : α → N} (t : Conv l a x) (h : ∀ᶠ i in l, rank (a i) ≤ c) : rank x ≤ c :=
  not_lt.1 fun k => ((t.lt_rank k).and h).exists.elim fun _ h => h.1.not_ge h.2

theorem isClosed_rank_le (c : ℝ) : IsClosed {x : N | rank x ≤ c} := IsSeqClosed.isClosed fun _ _ m t => (Conv.of_tendsto t).rank_le (.of_forall m)

variable {N' : Type} [TracialVonNeumannAlgebra N'] {F : Type*} [FunLike F N N'] [NonUnitalRingHomClass F N N'] [StarHomClass F N N'] {f : F} (e : ∀ x, τ (f x) = τ x)
include e

theorem nrm_map (x : N) : ‖f x‖₂ = ‖x‖₂ := by simp only [tracialL2Norm, tr_def, ← map_star, ← map_mul, e]
theorem Conv.map {a : α → N} (t : Conv l a x) : Conv l (fun i => f (a i)) (f x) := by simpa only [conv_iff, ← map_sub, nrm_map e] using t

theorem supp_map (x : N) : supp (f x) = f (supp x) := by
  obtain ⟨y, t⟩ := exists_conv_supp x
  exact supp_eq ((isProj_supp x).map f) fun z => ⟨fun h => ((t.map e).const_mul z).eq .const (by simp [← mul_assoc, h]),
    fun h => by rw [← supp_mul x, map_mul, ← mul_assoc, h, zero_mul]⟩

theorem rank_map (x : N) : rank (f x) = rank x := by simp only [rank, supp_map e, tr_def, e]

end RankOneMERigidity.Lib.Dim
