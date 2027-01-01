/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Blocked
public import ProximityRoutesKPZ.Ch2.ShapeCut

/-!
# Chapter 2, Lemma 3.2: tools

A measurable event which says that **all** routes between two windows of neighbouring columns are
long, sub-boxes of occupied boxes, and points near a vertex.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real TopologicalSpace
open ProximityRoutesKPZ.Cells
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ} {Ω : Type u} [MeasurableSpace Ω] {ω : Ω → Set ℂ}

lemma measurable_cut (h : Meas.RandomPoints ω) (hE : IsNetworkRule E) (x y : ℂ) {M : ℝ}
    (hM : 0 ≤ M) : Measurable fun a => cut E (ω a) x y M := by
  refine measurable_of_Iio fun r => ?_
  have e : (fun a => cut E (ω a) x y M) ⁻¹' Iio r = {_a | M < r} ∪ {a | ∃ l,
      Connects E (ω a) (nearest (ω a) x) (nearest (ω a) y) l ∧ pathLength l < r} := by
    ext a
    change cut E (ω a) x y M < r ↔ M < r ∨ _
    unfold cut
    rw [csInf_lt_iff (cut_bdd hM x y) ⟨M, mem_insert _ _⟩]
    constructor
    · rintro ⟨b, rfl | ⟨l, hl, rfl⟩, hb⟩
      exacts [Or.inl hb, Or.inr ⟨l, hl, hb⟩]
    · rintro (h | ⟨l, hl, hb⟩)
      exacts [⟨M, mem_insert _ _, h⟩, ⟨_, mem_insert_of_mem _ ⟨l, hl, rfl⟩, hb⟩]
  rw [e]
  exact (MeasurableSet.const _).union ((Meas.measurableSet_route h hE x y).1 r)

/-- All routes from the window at `c` to the window at `c + L` are longer than their distance by
`A / 8`, as seen through a dense sequence of places. -/
def Pos (E : Set ℂ → ℂ → ℂ → Prop) (V : Set ℂ) (μ A L δ M : ℝ) (c : ℂ) : Prop :=
  ∀ m m' : ℕ, |(denseSeq ℂ m - c).re| ≤ 2 * A → |(denseSeq ℂ m - c).im| ≤ 2 * δ * √(L * A) →
    |(denseSeq ℂ m' - c).re - L| ≤ 2 * A → |(denseSeq ℂ m' - c).im| ≤ 2 * δ * √(L * A) →
      μ * (dist (denseSeq ℂ m) (denseSeq ℂ m') + A / 8)
        ≤ cut E V (denseSeq ℂ m) (denseSeq ℂ m') M

lemma measurableSet_pos (h : Meas.RandomPoints ω) (hE : IsNetworkRule E) (μ A L δ : ℝ) {M : ℝ}
    (hM : 0 ≤ M) (c : ℂ) : MeasurableSet {a | Pos E (ω a) μ A L δ M c} := by
  unfold Pos
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun m' => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (measurable_cut h hE _ _ hM)

/-- The points of `U` form again a random set of points. -/
lemma randomPoints_inter (h : Meas.RandomPoints ω) {U : Set ℂ} (hU : MeasurableSet U) :
    Meas.RandomPoints fun a => ω a ∩ U := by
  refine ⟨fun a R => (h.locFin a R).subset (inter_subset_inter_left _ inter_subset_left),
    fun A hA hAb => ?_⟩
  have e : (fun a => (ω a ∩ U ∩ A).ncard) = fun a => (ω a ∩ (U ∩ A)).ncard := by
    funext a
    rw [inter_assoc]
  rw [e]
  exact h.count _ (hU.inter hA) (hAb.subset inter_subset_right)

/-- A box which lies deep in an occupied box is occupied. -/
lemma allOcc_sub {c y : ℂ} {n N : ℕ} {σ D : ℝ} (h : AllOcc V c N σ) (hd : dist y c ≤ D)
    (hN : D + 2 * n + 8 ≤ N) : AllOcc V y n σ := by
  intro i hi
  have h1 := dist_xc_cellAt hi y
  have h2 := dist_triangle (xc (cellAt y i)) y c
  have r1 : |((cellAt y i).1 : ℝ) - (xc (cellAt y i)).re| ≤ 2 := by
    change |((cellAt y i).1 : ℝ) - (((cellAt y i).1 : ℝ) + 1 / 2)| ≤ 2
    rw [abs_le]
    constructor <;> linarith
  have r2 : |((cellAt y i).2 : ℝ) - (xc (cellAt y i)).im| ≤ 2 := by
    change |((cellAt y i).2 : ℝ) - (((cellAt y i).2 : ℝ) + 1 / 2)| ≤ 2
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨j, hj, e⟩ := mem_box (m := N) (x0 := c) (D := D + 2 * n + 4) r1 r2 (by linarith)
    (by linarith)
  rw [e]
  exact h j hj

/-- Near a vertex, the vertex is the only nearest one. -/
lemma near_vertex {u : ℂ} (hfin : (V ∩ closedBall u 1).Finite) (hu : u ∈ V) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : ℂ, dist y u < r → nearest V y = {u} := by
  have far : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ ∀ v ∈ V, v ≠ u → 2 * r ≤ dist v u := by
    set S : Set ℂ := (V ∩ closedBall u 1) \ {u} with hS
    have Sfin : S.Finite := hfin.subset sdiff_subset
    have out : ∀ v ∈ V, v ≠ u → v ∈ S ∨ 1 < dist v u := by
      intro v hv hne
      rcases le_or_gt (dist v u) 1 with h | h
      · exact Or.inl ⟨⟨hv, mem_closedBall.2 h⟩, hne⟩
      · exact Or.inr h
    rcases S.eq_empty_or_nonempty with h | h
    · refine ⟨1 / 2, by norm_num, le_rfl, fun v hv hne => ?_⟩
      rcases out v hv hne with h' | h'
      · rw [h] at h'
        exact absurd h' (notMem_empty _)
      · linarith
    obtain ⟨w, hw, hmin⟩ := Set.exists_min_image S (fun v => dist v u) Sfin h
    have w0 : 0 < dist w u := dist_pos.2 hw.2
    refine ⟨min (dist w u / 2) (1 / 2), lt_min (half_pos w0) (by norm_num), min_le_right _ _,
      fun v hv hne => ?_⟩
    rcases out v hv hne with h' | h'
    · linarith [hmin v h', min_le_left (dist w u / 2) (1 / 2)]
    · linarith [min_le_right (dist w u / 2) (1 / 2)]
  obtain ⟨r, r0, -, h⟩ := far
  refine ⟨r, r0, fun y hy => ?_⟩
  have strict : ∀ v ∈ V, v ≠ u → dist y u < dist y v := by
    intro v hv hne
    have h1 := h v hv hne
    have h2 := dist_triangle v y u
    rw [dist_comm v y] at h2
    linarith
  ext x
  constructor
  · rintro ⟨hx, hmin⟩
    by_contra hne
    exact absurd (hmin u hu) (not_le.2 (strict x hx hne))
  · rintro rfl
    refine ⟨hu, fun v hv => ?_⟩
    rcases eq_or_ne v x with rfl | hne
    · exact le_rfl
    · exact (strict v hv hne).le

/-- A route between two vertices which is longer than every nearby cost of the dense places. -/
lemma le_of_pos {μ A L δ M : ℝ} {c u v : ℂ} {ℓ : ℝ} (hμ : 0 ≤ μ) (hA : 0 < A) (hδ : 0 < δ)
    (hL : 0 < L) (hfu : (V ∩ closedBall u 1).Finite) (hfv : (V ∩ closedBall v 1).Finite)
    (hu : u ∈ V) (hv : v ∈ V) (hur : |(u - c).re| ≤ A) (hui : |(u - c).im| ≤ δ * √(L * A))
    (hvr : |(v - c).re - L| ≤ A) (hvi : |(v - c).im| ≤ δ * √(L * A))
    (hcut : ∀ y z : ℂ, dist y c ≤ L → nearest V y = {u} → nearest V z = {v} →
      |(y - c).re| ≤ 2 * A → |(y - c).im| ≤ 2 * δ * √(L * A) → |(z - c).re - L| ≤ 2 * A →
      |(z - c).im| ≤ 2 * δ * √(L * A) →
      (∀ m : ℕ, y = denseSeq ℂ m → ∀ m' : ℕ, z = denseSeq ℂ m' →
        μ * (dist y z + A / 8) ≤ ℓ))
    (hsize : 2 * A + 2 * δ * √(L * A) ≤ L) :
    μ * (dist u v + A / 8) ≤ ℓ := by
  obtain ⟨ru, ru0, hru⟩ := near_vertex hfu hu
  obtain ⟨rv, rv0, hrv⟩ := near_vertex hfv hv
  have W0 : 0 < δ * √(L * A) := mul_pos hδ (sqrt_pos.2 (mul_pos hL hA))
  refine le_of_forall_pos_le_add fun η hη => ?_
  set e : ℝ := min (min (min ru rv) (min A (δ * √(L * A)))) (η / (2 * μ + 1)) with he
  have e0 : 0 < e := lt_min (lt_min (lt_min ru0 rv0) (lt_min hA W0))
    (div_pos hη (by linarith))
  have e1 : e ≤ ru := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : e ≤ rv := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : e ≤ A := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : e ≤ δ * √(L * A) :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have e5 : e * (2 * μ + 1) ≤ η := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  obtain ⟨m, hm⟩ := (denseRange_denseSeq ℂ).exists_dist_lt u e0
  obtain ⟨m', hm'⟩ := (denseRange_denseSeq ℂ).exists_dist_lt v e0
  set y := denseSeq ℂ m with hy
  set z := denseSeq ℂ m' with hz
  have close : ∀ p q c' : ℂ, dist p q < e →
      |(q - c').re - (p - c').re| ≤ e ∧ |(q - c').im - (p - c').im| ≤ e := by
    intro p q c' h
    have e6 : (q - c') - (p - c') = q - p := by ring
    rw [dist_comm, dist_eq_norm] at h
    constructor
    · rw [← Complex.sub_re, e6]
      exact (Complex.abs_re_le_norm _).trans h.le
    · rw [← Complex.sub_im, e6]
      exact (Complex.abs_im_le_norm _).trans h.le
  have cu := close u y c hm
  have cv := close v z c hm'
  have yr : |(y - c).re| ≤ 2 * A := by
    have := abs_add_le ((y - c).re - (u - c).re) (u - c).re
    rw [sub_add_cancel] at this
    linarith [cu.1]
  have yi : |(y - c).im| ≤ 2 * δ * √(L * A) := by
    have := abs_add_le ((y - c).im - (u - c).im) (u - c).im
    rw [sub_add_cancel] at this
    have e7 : 2 * δ * √(L * A) = δ * √(L * A) + δ * √(L * A) := by ring
    linarith [cu.2]
  have zr : |(z - c).re - L| ≤ 2 * A := by
    have := abs_add_le ((z - c).re - (v - c).re) ((v - c).re - L)
    rw [sub_add_sub_cancel] at this
    linarith [cv.1]
  have zi : |(z - c).im| ≤ 2 * δ * √(L * A) := by
    have := abs_add_le ((z - c).im - (v - c).im) (v - c).im
    rw [sub_add_cancel] at this
    have e7 : 2 * δ * √(L * A) = δ * √(L * A) + δ * √(L * A) := by ring
    linarith [cv.2]
  have yc : dist y c ≤ L := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    linarith
  have du : dist y u < ru := by rw [dist_comm]; exact hm.trans_le e1
  have dv : dist z v < rv := by rw [dist_comm]; exact hm'.trans_le e2
  have key := hcut y z yc (hru y du) (hrv z dv) yr yi zr zi m hy m' hz
  have d : dist u v ≤ dist y z + 2 * e := by
    have := dist_triangle4 u y z v
    rw [dist_comm z v] at this
    linarith
  have h1 := mul_le_mul_of_nonneg_left (show dist u v + A / 8 ≤ dist y z + A / 8 + 2 * e by
    linarith) hμ
  have e8 : μ * (dist y z + A / 8 + 2 * e) = μ * (dist y z + A / 8) + 2 * μ * e := by ring
  have e9 : e * (2 * μ + 1) = 2 * μ * e + e := by ring
  linarith

/-- Sums over `K` blocks of length `b`. -/
lemma sum_range_blocks (f : ℕ → ℝ) (K b : ℕ) :
    ∑ m ∈ Finset.range (K * b), f m
      = ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range b, f (j * b + i) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Nat.add_mul, one_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

/-- A step with a small sideways move is longer than its forward part by a square term. -/
lemma add_sq_div_le_sqrt {a b : ℝ} (ha : 0 < a) (hb : |b| ≤ a) :
    a + b ^ 2 / (3 * a) ≤ √(a ^ 2 + b ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : b ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rwa [sq_abs] at this
  have e : (a + b ^ 2 / (3 * a)) ^ 2 = a ^ 2 + 2 / 3 * b ^ 2 + b ^ 2 / (9 * a ^ 2) * b ^ 2 := by
    field_simp
    ring
  have h2 : b ^ 2 / (9 * a ^ 2) ≤ 1 / 9 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg b)
  have := sq_nonneg b
  linarith

end Ch2
end ProximityRoutesKPZ
