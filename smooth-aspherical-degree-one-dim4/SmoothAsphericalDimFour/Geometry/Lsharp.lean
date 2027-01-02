/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.LatticePlanes
public import SmoothAsphericalDimFour.Geometry.Squared
public import SmoothAsphericalDimFour.Geometry.Squares

/-!
# The values at the points of the subdivision (`lem:Lsharp` (a)), and the complex of the squares `L`

Let `a` be a convex combination of points of simplices that all contain the vertex `v`.  Then for every
vertex `u` the real part of `omega u a - omega v a` is not negative, it is at least `μ` if `u` lies in
none of the simplices, and the imaginary part is at most a constant times `η` times the real part.
-/

@[expose] public section

open Set
open scoped BigOperators

noncomputable section

namespace SmoothAsphericalDimFour.Planes

variable {κ η μ : ℝ}

/-- A point of a nonempty simplex is at distance at most `1` from its vertices. -/
theorem sq_dist_le_one (hκ : 0 ≤ κ) (hμ : 0 ≤ μ) {S : Finset (Fin 4 → ℤ)} {a : Fin 4 → ℝ}
    (ha : IsPointOf κ η μ S a) {d : Fin 4 → ℤ} (hd : d ∈ S) : ∑ l, (a l - pos d l) ^ 2 ≤ 1 := by
  set u : Fin 4 → ℤ := fun l => 2 * round (a l) with hu
  have hpos : ∀ l, pos u l = round (a l) := fun l => by
    simp [pos, hu]
  have hu2 : ∑ l, (a l - pos u l) ^ 2 ≤ 1 := by
    have h : ∀ l, (a l - pos u l) ^ 2 ≤ 1 / 4 := fun l => by
      rw [hpos]
      have h1 := abs_sub_round (a l)
      have h2 := abs_le.1 h1
      nlinarith [h2.1, h2.2]
    refine (Finset.sum_le_sum fun l _ => h l).trans ?_
    norm_num
  have huv : IsVertex u := Or.inl fun l => even_two_mul _
  have hk : kap κ u = 0 := by
    rw [kap, if_pos]
    exact fun l => even_two_mul _
  have hkd : 0 ≤ kap κ d := by
    unfold kap
    split
    · exact le_rfl
    · exact hκ
  have h : (omega κ η d a).re ≤ (omega κ η u a).re := by
    by_cases h : u ∈ S
    · rw [(ha d hd).1 u h]
    · linarith [(ha d hd).2 u huv h]
  change ∑ l, (a l - pos d l) ^ 2 + kap κ d ≤ ∑ l, (a l - pos u l) ^ 2 + kap κ u at h
  linarith

theorem abs_bil_le (x : Fin 4 → ℝ) : |bil x x| ≤ 32 * ∑ l, x l ^ 2 := by
  have hG : ∀ p q : Fin 4, |(Gm p q : ℝ)| ≤ 8 := by
    intro p q
    have h : ∀ p q : Fin 4, |Gm p q| ≤ 8 := by decide
    exact_mod_cast h p q
  have h : ∀ p q : Fin 4, |(Gm p q : ℝ) * x p * x q| ≤ 4 * x p ^ 2 + 4 * x q ^ 2 := by
    intro p q
    rw [abs_mul, abs_mul, mul_assoc]
    have h1 : |x p| * |x q| ≤ (x p ^ 2 + x q ^ 2) / 2 := by
      have := two_mul_le_add_sq |x p| |x q|
      rw [sq_abs, sq_abs] at this
      linarith
    have := mul_le_mul (hG p q) h1 (by positivity) (by norm_num : (0 : ℝ) ≤ 8)
    linarith
  unfold bil
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => h p q).trans_eq ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.mul_sum, ← Finset.smul_sum, nsmul_eq_mul]
  ring

theorem abs_G_le (x : Fin 4 → ℝ) : |G η x| ≤ 16 * |η| * ∑ l, x l ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (abs_bil_le x) (abs_nonneg (η / 2))
  rw [← abs_mul] at h
  refine h.trans_eq ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- The difference of two values. -/
def delta (κ η : ℝ) (u v : Fin 4 → ℤ) (a : Fin 4 → ℝ) : ℂ := omega κ η u a - omega κ η v a

theorem delta_eq (u v : Fin 4 → ℤ) (a : Fin 4 → ℝ) :
    delta κ η u v a = (dc κ η u - dc κ η v) - (lin η u a - lin η v a) := by
  have h : delta κ η u v a = Dv κ η u a - Dv κ η v a := by
    simp only [delta, Dv]
    ring
  rw [h, Dv_eq, Dv_eq]
  ring

theorem lin_zero (n : Fin 4 → ℤ) : lin η n 0 = 0 := by
  have := lin_smul η n 0 0
  simpa using this

theorem lin_sum {ι : Type*} (s : Finset ι) (n : Fin 4 → ℤ) (a : ι → Fin 4 → ℝ) :
    lin η n (∑ i ∈ s, a i) = ∑ i ∈ s, lin η n (a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [lin_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, lin_add, ih]

/-- `delta` is affine. -/
theorem delta_combo {ι : Type*} (s : Finset ι) (c : ι → ℝ) (a : ι → Fin 4 → ℝ)
    (hc : ∑ i ∈ s, c i = 1) (u v : Fin 4 → ℤ) :
    delta κ η u v (∑ i ∈ s, c i • a i) = ∑ i ∈ s, c i • delta κ η u v (a i) := by
  have h1 : ∑ i ∈ s, c i • (dc κ η u - dc κ η v) = dc κ η u - dc κ η v := by
    rw [← Finset.sum_smul, hc, one_smul]
  simp only [delta_eq, lin_sum, lin_smul]
  simp only [smul_sub, Finset.sum_sub_distrib] at h1 ⊢
  rw [h1]

/-- At a point of a simplex containing `v`. -/
theorem delta_point (hκ : 0 ≤ κ) (hμ : 0 < μ) {S : Finset (Fin 4 → ℤ)} {a : Fin 4 → ℝ}
    (ha : IsPointOf κ η μ S a) {v : Fin 4 → ℤ} (hv : v ∈ S) (u : Fin 4 → ℤ) (hu : IsVertex u) :
    0 ≤ (delta κ η u v a).re ∧ (u ∉ S → μ ≤ (delta κ η u v a).re) ∧
      |(delta κ η u v a).im| ≤ 16 * |η| * (1 + 2 / μ) * (delta κ η u v a).re := by
  by_cases huS : u ∈ S
  · have h : delta κ η u v a = 0 := by
      rw [delta, (ha v hv).1 u huS, sub_self]
    rw [h]
    exact ⟨le_rfl, fun h => absurd huS h, by simp⟩
  have hre : μ ≤ (delta κ η u v a).re := by
    rw [delta, Complex.sub_re]
    linarith [(ha v hv).2 u hu huS]
  refine ⟨hμ.le.trans hre, fun _ => hre, ?_⟩
  have hv1 := sq_dist_le_one hκ hμ.le ha hv
  have hkv : kap κ v ≤ kap κ u + 1 ∨ 0 ≤ kap κ u := by
    right
    unfold kap
    split
    · exact le_rfl
    · exact hκ
  set R := (delta κ η u v a).re with hR
  have hu1 : ∑ l, (a l - pos u l) ^ 2 ≤ R + 1 + kap κ v - kap κ u := by
    have e : R = (∑ l, (a l - pos u l) ^ 2 + kap κ u) - (∑ l, (a l - pos v l) ^ 2 + kap κ v) :=
      rfl
    linarith
  have hw : ∑ l, (a l - pos v l) ^ 2 + kap κ v ≤ 1 := by
    set z : Fin 4 → ℤ := fun l => 2 * round (a l) with hz
    have hz2 : ∑ l, (a l - pos z l) ^ 2 ≤ 1 := by
      have h : ∀ l, (a l - pos z l) ^ 2 ≤ 1 / 4 := fun l => by
        have hp : pos z l = round (a l) := by simp [pos, hz]
        rw [hp]
        have h2 := abs_le.1 (abs_sub_round (a l))
        nlinarith [h2.1, h2.2]
      refine (Finset.sum_le_sum fun l _ => h l).trans ?_
      norm_num
    have hkz : kap κ z = 0 := by
      rw [kap, if_pos]
      exact fun l => even_two_mul _
    have h : (omega κ η v a).re ≤ (omega κ η z a).re := by
      by_cases h : z ∈ S
      · rw [(ha v hv).1 z h]
      · linarith [(ha v hv).2 z (Or.inl fun l => even_two_mul _) h]
    change ∑ l, (a l - pos v l) ^ 2 + kap κ v ≤ ∑ l, (a l - pos z l) ^ 2 + kap κ z at h
    linarith
  have hku : 0 ≤ kap κ u := by
    unfold kap
    split
    · exact le_rfl
    · exact hκ
  have hu2 : ∑ l, (a l - pos u l) ^ 2 ≤ R + 1 := by linarith
  have him : (delta κ η u v a).im = G η (a - pos u) - G η (a - pos v) := rfl
  have h1 := abs_G_le (η := η) (a - pos u)
  have h2 := abs_G_le (η := η) (a - pos v)
  simp only [Pi.sub_apply] at h1 h2
  have h3 : |(delta κ η u v a).im| ≤ 16 * |η| * (R + 2) := by
    rw [him]
    refine (abs_sub _ _).trans ?_
    have := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ 16 * |η| by positivity)
    have := mul_le_mul_of_nonneg_left hv1 (show 0 ≤ 16 * |η| by positivity)
    linarith
  refine h3.trans ?_
  have h4 : R + 2 ≤ (1 + 2 / μ) * R := by
    have : 2 ≤ 2 / μ * R := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
      linarith
    linarith
  have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 16 * |η| by positivity)
  linarith

/-- **`lem:Lsharp` (a).** -/
theorem delta_subdivision (hκ : 0 ≤ κ) (hμ : 0 < μ) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (a : ι → Fin 4 → ℝ) (S : ι → Finset (Fin 4 → ℤ)) (hc0 : ∀ i ∈ s, 0 ≤ c i)
    (hc : ∑ i ∈ s, c i = 1) (ha : ∀ i ∈ s, IsPointOf κ η μ (S i) (a i)) {v : Fin 4 → ℤ}
    (hv : ∀ i ∈ s, v ∈ S i) (u : Fin 4 → ℤ) (hu : IsVertex u) :
    0 ≤ (delta κ η u v (∑ i ∈ s, c i • a i)).re ∧
      (∀ i ∈ s, u ∉ S i → c i * μ ≤ (delta κ η u v (∑ i ∈ s, c i • a i)).re) ∧
      ((∀ i ∈ s, u ∉ S i) → μ ≤ (delta κ η u v (∑ i ∈ s, c i • a i)).re) ∧
      |(delta κ η u v (∑ i ∈ s, c i • a i)).im|
        ≤ 16 * |η| * (1 + 2 / μ) * (delta κ η u v (∑ i ∈ s, c i • a i)).re := by
  have hp := fun i hi => delta_point hκ hμ (ha i hi) (hv i hi) u hu
  have hre : (delta κ η u v (∑ i ∈ s, c i • a i)).re
      = ∑ i ∈ s, c i * (delta κ η u v (a i)).re := by
    rw [delta_combo s c a hc, Complex.re_sum]
    simp only [Complex.smul_re, smul_eq_mul]
  have him : (delta κ η u v (∑ i ∈ s, c i • a i)).im
      = ∑ i ∈ s, c i * (delta κ η u v (a i)).im := by
    rw [delta_combo s c a hc, Complex.im_sum]
    simp only [Complex.smul_im, smul_eq_mul]
  rw [hre, him]
  have hnn : ∀ i ∈ s, 0 ≤ c i * (delta κ η u v (a i)).re := fun i hi =>
    mul_nonneg (hc0 i hi) (hp i hi).1
  refine ⟨Finset.sum_nonneg hnn, fun i hi h => ?_, fun h => ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left ((hp i hi).2.1 h) (hc0 i hi)).trans
      (Finset.single_le_sum hnn hi)
  · have := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ((hp i hi).2.1 (h i hi)) (hc0 i hi)
    rwa [← Finset.sum_mul, hc, one_mul] at this
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [abs_mul, abs_of_nonneg (hc0 i hi)]
    have := mul_le_mul_of_nonneg_left (hp i hi).2.2 (hc0 i hi)
    linarith

/-! ## The complex of the squares -/

/-- The centres of the four halves of a square of `Squares`, in the coordinates of the planes: these
are four times the coordinates of the list. -/
def centres (σ : Thicken.Cell 4) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun l => if (σ l).2 then {4 * (σ l).1 + 1, 4 * (σ l).1 + 3} else {4 * (σ l).1}

/-- The centres of the squares of `L`. -/
def centresL : Finset (Fin 4 → ℤ) := Squares.squaresL.toFinset.biUnion centres

/-- The vertices of `L`. -/
abbrev VertL : Type := sqVerts centresL

/-- **The planes of `L`.** -/
theorem exists_planeData_L {κ η : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 12) (hη : η ≠ 0) :
    ∃ D : Geometry.PlaneData ((Fin 4 → ℝ) × ℂ) VertL,
      (∀ S, D.Simp S ↔ SqSimp centresL (S.map (Function.Embedding.subtype _))) ∧
        ∀ v, D.w v = wA κ η v.1 :=
  exists_squares_planeData centresL hκ hκ' hη

end SmoothAsphericalDimFour.Planes
