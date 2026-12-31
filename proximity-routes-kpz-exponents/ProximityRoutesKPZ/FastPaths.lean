/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Rate
public import ProximityRoutesKPZ.Poisson

/-!
# Routes are longer than the straight line: `mu > 1` (Lemma 7.0 of chapter 2)

Tile the plane by squares of side `l = 64 k ^ 2`. A square is *bad* if a small square near it is
empty, or if near it two points and ten further points form an almost straight chain. Bad squares
are rare. A shortest route crosses many lines, and at a good square near such a line it has a piece
which is longer than the distance of its ends by at least `l ^ (-8)`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Metric Filter
open ProximityRoutesKPZ.Grid ProximityRoutesKPZ.Linear ProximityRoutesKPZ.Rate
open scoped ENNReal Topology ComplexConjugate

namespace ProximityRoutesKPZ
namespace Fast

universe u

/-! ### The squares -/

/-- The side of a big square. -/
def side (k : ℕ) : ℝ := 64 * (k : ℝ) ^ 2

/-- The big square of `z`. -/
noncomputable def big (k : ℕ) (z : ℂ) : ℤ × ℤ := idx (side k) z

/-- The big square which holds a small square. -/
def up (k : ℕ) (i : ℤ × ℤ) : ℤ × ℤ := (i.1 / ((64 * k : ℕ) : ℤ), i.2 / ((64 * k : ℕ) : ℤ))

lemma big_eq_up {k : ℕ} (hk : 0 < k) (z : ℂ) : big k z = up k (idx k z) := by
  have h : 0 < 64 * k := by positivity
  have e : side k = (k : ℝ) * ((64 * k : ℕ) : ℝ) := by
    unfold side
    push_cast
    ring
  simp only [big, idx, up, e, ← div_div, floor_div_ratio _ _ h]

lemma side_pos {k : ℕ} (hk : 0 < k) : 0 < side k := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  unfold side
  positivity

/-- The centre of a big square. -/
noncomputable def ctr (k : ℕ) (q : ℤ × ℤ) : ℂ :=
  ⟨side k * (q.1 + 1 / 2), side k * (q.2 + 1 / 2)⟩

lemma dist_ctr_le {k : ℕ} (hk : 0 < k) (z : ℂ) : dist z (ctr k (big k z)) ≤ 3 / 4 * side k := by
  have h : ∀ x : ℝ, |x - side k * (⌊x / side k⌋ + 1 / 2)| ≤ 1 / 2 * side k := by
    intro x
    have := abs_sub_ctr (side_pos hk) x ⌊x / side k⌋ ⌊x / side k⌋ (j := 0) (by simp)
    simpa using this
  refine (dist_le_of_abs (r := 1 / 2 * side k) (h z.re) (h z.im)).trans (le_of_eq (by ring))

/-! ### Bad squares -/

/-- How much longer than its chord an almost straight chain may be. -/
noncomputable def slack (k : ℕ) : ℝ := 2 / side k ^ 8

/-- Two points near `q`, far from each other, and ten points almost on the segment between them. -/
def tset (k : ℕ) (q : ℤ × ℤ) : Set (Fin 12 → ℂ) :=
  {x | dist (x 0) (ctr k q) < 4 * side k ∧ side k / 5 < dist (x 0) (x 1) ∧
    dist (x 0) (x 1) < 2 * side k ∧
    ∀ i : Fin 10, dist (x i.succ.succ) (x 0) + dist (x i.succ.succ) (x 1)
      < dist (x 0) (x 1) + slack k}

/-- A bad big square. -/
def Bad (k : ℕ) (V : Set ℂ) (q : ℤ × ℤ) : Prop :=
  (∃ i, Near 3 q (up k i) ∧ ∀ v ∈ V, idx k v ≠ i) ∨ ∃ x ∈ tuples V 12, x ∈ tset k q

lemma isOpen_tset (k : ℕ) (q : ℤ × ℤ) : IsOpen (tset k q) := by
  have c : ∀ i j : Fin 12, Continuous fun x : Fin 12 → ℂ => dist (x i) (x j) :=
    fun i j => (continuous_apply i).dist (continuous_apply j)
  have e : tset k q = {x | dist (x 0) (ctr k q) < 4 * side k} ∩
      {x | side k / 5 < dist (x 0) (x 1)} ∩ {x | dist (x 0) (x 1) < 2 * side k} ∩
      ⋂ i : Fin 10, {x | dist (x i.succ.succ) (x 0) + dist (x i.succ.succ) (x 1)
        < dist (x 0) (x 1) + slack k} := by
    ext x
    simp only [tset, mem_setOf_eq, mem_inter_iff, mem_iInter, and_assoc]
  rw [e]
  refine (((isOpen_lt ((continuous_apply 0).dist continuous_const) continuous_const).inter
    (isOpen_lt continuous_const (c 0 1))).inter (isOpen_lt (c 0 1) continuous_const)).inter ?_
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt ((c _ _).add (c _ _)) ((c 0 1).add continuous_const)

/-- The places whose big square is near `q`. -/
def region8 (k : ℕ) (q : ℤ × ℤ) : Set ℂ := {p | Near 8 q (big k p)}

lemma slack_le_one {k : ℕ} (hk : 0 < k) : slack k ≤ 1 := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (64 : ℝ) ≤ side k := by
    unfold side
    nlinarith
  have h3 : (2 : ℝ) ≤ side k ^ 8 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  unfold slack
  rw [div_le_one (by positivity)]
  exact h3

lemma tset_near {k : ℕ} (hk : 0 < k) {q : ℤ × ℤ} {x : Fin 12 → ℂ} (hx : x ∈ tset k q)
    (i : Fin 12) : Near 8 q (big k (x i)) := by
  have hL := side_pos hk
  have h64 : (64 : ℝ) ≤ side k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    unfold side
    nlinarith
  obtain ⟨h0, h1, h2, h3⟩ := hx
  have key : dist (x i) (ctr k q) < 7 * side k := by
    induction i using Fin.cases with
    | zero => linarith
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        have := dist_triangle (x 1) (x 0) (ctr k q)
        rw [dist_comm (x 1) (x 0)] at this
        change dist (x 1) (ctr k q) < _
        linarith
      | succ i =>
        have := dist_triangle (x i.succ.succ) (x 0) (ctr k q)
        have h4 := h3 i
        have h5 := dist_nonneg (x := x i.succ.succ) (y := x 1)
        have h6 := slack_le_one hk
        linarith
  have box : ∀ (y : ℝ) (a : ℤ), |y - side k * (a + 1 / 2)| < 7 * side k →
      |a - ⌊y / side k⌋| ≤ ((8 : ℕ) : ℤ) := by
    intro y a hy
    rw [abs_lt] at hy
    have h1 : (a : ℝ) - 8 ≤ y / side k := by
      rw [le_div_iff₀ hL]
      linarith [hy.1]
    have h2 : y / side k < (a : ℝ) + 9 := by
      rw [div_lt_iff₀ hL]
      linarith [hy.2]
    have h3 : a - 8 ≤ ⌊y / side k⌋ := Int.le_floor.2 (by push_cast; linarith)
    have h4 : ⌊y / side k⌋ < a + 9 := Int.floor_lt.2 (by push_cast; linarith)
    rw [abs_le]
    push_cast
    omega
  rw [dist_eq_norm] at key
  refine ⟨box _ _ ?_, box _ _ ?_⟩
  · have := (Complex.abs_re_le_norm (x i - ctr k q)).trans_lt key
    simpa [ctr] using this
  · have := (Complex.abs_im_le_norm (x i - ctr k q)).trans_lt key
    simpa [ctr] using this

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}

lemma seen_Bad (h : IsPoissonProcess P ω) {k : ℕ} (hk : 0 < k) (q : ℤ × ℤ) :
    MeasurableSet[seen ω (region8 k q)] {a | Bad k (ω a) q} := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e : {a | Bad k (ω a) q} =
      (⋃ i ∈ {i : ℤ × ℤ | Near 3 q (up k i)}, {a | ∃ v ∈ ω a, v ∈ {p | idx k p = i}}ᶜ) ∪
        {a | ∃ x ∈ tuples (ω a) 12, x ∈ tset k q} := by
    ext a
    simp only [Bad, mem_setOf_eq, mem_union, mem_iUnion, mem_compl_iff, exists_prop, not_exists,
      not_and]
  rw [e]
  refine @MeasurableSet.union _ (seen ω (region8 k q)) _ _ ?_
    (seen_tuples h (isOpen_tset k q) fun x hx i => tset_near hk hx i)
  refine @MeasurableSet.biUnion _ _ (seen ω (region8 k q)) _ _ (to_countable _) fun i hi => ?_
  refine (seen_exists h (measurableSet_square hk0 i) (isBounded_square hk0 i) fun p hp => ?_).compl
  change Near 8 q (big k p)
  rw [big_eq_up hk, show idx k p = i from hp]
  exact ⟨le_trans hi.1 (by norm_num), le_trans hi.2 (by norm_num)⟩

/-- Events decided in disjoint regions are independent. -/
lemma measure_far [IsProbabilityMeasure P] (h : IsPoissonProcess P ω) (U : ℤ × ℤ → Set ℂ)
    (E : ℤ × ℤ → Set Ω) (hE : ∀ q, MeasurableSet[seen ω (U q)] (E q)) {p : ℝ≥0∞}
    (hp : ∀ q, P (E q) ≤ p) (T : Finset (ℤ × ℤ))
    (hT : (T : Set (ℤ × ℤ)).Pairwise fun a b => Disjoint (U a) (U b)) :
    P (⋂ q ∈ T, E q) ≤ p ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.coe_insert, Set.pairwise_insert] at hT
    have h2 : MeasurableSet[seen ω (U q)ᶜ] (⋂ b ∈ T, E b) := by
      refine @Finset.measurableSet_biInter _ _ (seen ω (U q)ᶜ) _ T fun b hb => ?_
      have hne : q ≠ b := fun e => hq (e ▸ hb)
      exact seen_mono (U := U b) (V := (U q)ᶜ)
        (subset_compl_iff_disjoint_left.2 (hT.2 b hb hne).1) _ (hE b)
    obtain ⟨S1, hS1, e1⟩ := MeasurableSpace.measurableSet_comap.1 (hE q)
    obtain ⟨S2, hS2, e2⟩ := MeasurableSpace.measurableSet_comap.1 h2
    have key := (indepFun_iff_measure_inter_preimage_eq_mul.1 (h.indepFun_counts (U q)))
      S1 S2 hS1 hS2
    rw [e1, e2] at key
    rw [Finset.set_biInter_insert, key, Finset.card_insert_of_notMem hq, pow_succ']
    exact mul_le_mul' (hp q) (ih hT.1)

lemma disjoint_region8 (k : ℕ) {a b : ℤ × ℤ} (h : ¬ Near 16 a b) :
    Disjoint (region8 k a) (region8 k b) := by
  refine Set.disjoint_left.2 fun z ha hb => h ?_
  have a1 := abs_le.1 ha.1
  have a2 := abs_le.1 ha.2
  have b1 := abs_le.1 hb.1
  have b2 := abs_le.1 hb.2
  constructor <;> rw [abs_le] <;> push_cast at * <;> omega

/-! ### A square is rarely bad -/

/-- The height of the rectangle which holds an almost straight chain. -/
noncomputable def height (k : ℕ) : ℝ := 1 / (4 * k * side k ^ 3)

lemma volume_thin {k : ℕ} (hk : 0 < k) {a b : ℂ} (h1 : side k / 5 < dist a b)
    (h2 : dist a b < 2 * side k) :
    volume {v : ℂ | dist v a + dist v b < dist a b + slack k}
      ≤ ENNReal.ofReal (6 * side k * (2 * height k)) := by
  have hL := side_pos hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h64 : (64 : ℝ) ≤ side k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    unfold side
    nlinarith
  set d := dist a b with hd
  have hd0 : 0 < d := lt_trans (by positivity) h1
  have hδ := slack_le_one hk
  have hδ0 : 0 ≤ slack k := by
    unfold slack
    positivity
  set u : ℂ := (b - a) / (d : ℂ) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_real, Real.norm_of_nonneg hd0.le, norm_sub_rev, ← dist_eq_norm,
      ← hd, div_self hd0.ne']
  set c : Circle := ⟨u⁻¹, mem_sphere_zero_iff_norm.2 (by rw [norm_inv, hu1, inv_one])⟩ with hc
  set R : Set ℂ := Complex.measurableEquivRealProd ⁻¹'
    (Icc (-(3 * side k)) (3 * side k) ×ˢ Icc (-(height k)) (height k)) with hR
  have hRm : MeasurableSet R :=
    (measurableSet_Icc.prod measurableSet_Icc).preimage Complex.measurableEquivRealProd.measurable
  have hsub : {v : ℂ | dist v a + dist v b < d + slack k}
      ⊆ (fun v => v + -a) ⁻¹' (rotation c ⁻¹' R) := by
    intro v hv
    set z : ℂ := u⁻¹ * (v - a) with hz
    have hu0 : u ≠ 0 := fun e => by simp [e] at hu1
    have hva : v - a = u * z := by rw [hz, mul_inv_cancel_left₀ hu0]
    have hdu : (d : ℂ) * u = b - a := by
      rw [hu, mul_div_cancel₀]
      exact_mod_cast hd0.ne'
    have n1 : dist v a = ‖z‖ := by rw [dist_eq_norm, hva, norm_mul, hu1, one_mul]
    have n2 : dist v b = ‖(d : ℂ) - z‖ := by
      have : v - b = u * (z - d) := by
        rw [mul_sub, ← hva, mul_comm u, hdu]
        ring
      rw [dist_eq_norm, this, norm_mul, hu1, one_mul, norm_sub_rev]
    change dist v a + dist v b < d + slack k at hv
    rw [n1, n2] at hv
    have hre : |z.re| ≤ 3 * side k := by
      refine (Complex.abs_re_le_norm z).trans ?_
      have := norm_nonneg ((d : ℂ) - z)
      linarith
    have him : |z.im| ≤ height k := by
      have tri : ‖(d : ℂ) + (2 * z.im : ℝ) * Complex.I‖ ≤ ‖z‖ + ‖(d : ℂ) - z‖ := by
        have e : (d : ℂ) + (2 * z.im : ℝ) * Complex.I = z + conj ((d : ℂ) - z) := by
          apply Complex.ext <;> simp [two_mul]
        rw [e]
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [RCLike.norm_conj]
      have sq : ‖(d : ℂ) + (2 * z.im : ℝ) * Complex.I‖ ^ 2 = d ^ 2 + 4 * z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
        ring
      have h3 := pow_lt_pow_left₀ (lt_of_le_of_lt tri hv) (norm_nonneg _) two_ne_zero
      rw [sq] at h3
      have h4 : z.im ^ 2 < 5 * side k * slack k / 4 := by
        have e1 : d * slack k ≤ 2 * side k * slack k :=
          mul_le_mul_of_nonneg_right h2.le hδ0
        have e2 : slack k * slack k ≤ side k * slack k :=
          mul_le_mul_of_nonneg_right (by linarith) hδ0
        nlinarith
      have h5 : 5 * side k * slack k / 4 ≤ height k ^ 2 := by
        have e : height k ^ 2 = 4 / side k ^ 7 := by
          unfold height side
          field_simp
          ring
        have e' : 5 * side k * slack k / 4 = (5 / 2) / side k ^ 7 := by
          unfold slack
          field_simp
          ring
        rw [e, e']
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have h6 : 0 ≤ height k := by
        have := side_pos hk
        unfold height
        positivity
      exact abs_le_of_sq_le_sq (h4.le.trans h5) h6
    have e : rotation c (v + -a) = z := by
      rw [rotation_apply, hz, ← sub_eq_add_neg]
    change rotation c (v + -a) ∈ R
    rw [e]
    exact ⟨abs_le.1 hre, abs_le.1 him⟩
  refine (measure_mono hsub).trans ?_
  rw [measure_preimage_add_right,
    (rotation c).measurePreserving.measure_preimage hRm.nullMeasurableSet, hR,
    Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- A set whose slices are small over a set of starts is small. -/
lemma volume_le_slices {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SFinite (volume : Measure α)] [SFinite (volume : Measure β)] {S : Set (α × β)}
    (hS : MeasurableSet S) {B : Set α} (hB : MeasurableSet B) (h : ∀ p ∈ S, p.1 ∈ B) {c : ℝ≥0∞}
    (hc : ∀ x ∈ B, volume (Prod.mk x ⁻¹' S) ≤ c) : volume S ≤ volume B * c := by
  rw [Measure.volume_eq_prod, Measure.prod_apply hS, mul_comm, ← lintegral_indicator_const hB]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    exact hc x hx
  · have : Prod.mk x ⁻¹' S = ∅ := eq_empty_of_forall_notMem fun y hy => hx (h _ hy)
    simp [this]

lemma volume_tset {k : ℕ} (hk : 0 < k) (q : ℤ × ℤ) :
    volume (tset k q) ≤ ENNReal.ofReal ((4 * side k) ^ 2 * Real.pi *
      ((2 * side k) ^ 2 * Real.pi * (6 * side k * (2 * height k)) ^ 10)) := by
  have hL := side_pos hk
  set e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 12 => ℂ) 0 with he1
  set e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 11 => ℂ) 0 with he2
  have m1 : MeasurePreserving e1 volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 12 => ℂ) 0
  have m2 : MeasurePreserving e2 volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 11 => ℂ) 0
  set S : Set (ℂ × ℂ × (Fin 10 → ℂ)) := {p | dist p.1 (ctr k q) < 4 * side k ∧
    side k / 5 < dist p.1 p.2.1 ∧ dist p.1 p.2.1 < 2 * side k ∧
    ∀ i, dist (p.2.2 i) p.1 + dist (p.2.2 i) p.2.1 < dist p.1 p.2.1 + slack k} with hS
  have hSm : MeasurableSet S := by
    have d1 : Measurable fun p : ℂ × ℂ × (Fin 10 → ℂ) => dist p.1 p.2.1 :=
      measurable_fst.dist (measurable_fst.comp measurable_snd)
    have e : S = {p | dist p.1 (ctr k q) < 4 * side k} ∩ {p | side k / 5 < dist p.1 p.2.1} ∩
        {p | dist p.1 p.2.1 < 2 * side k} ∩ ⋂ i, {p : ℂ × ℂ × (Fin 10 → ℂ) |
          dist (p.2.2 i) p.1 + dist (p.2.2 i) p.2.1 < dist p.1 p.2.1 + slack k} := by
      ext p
      simp only [hS, mem_setOf_eq, mem_inter_iff, mem_iInter, and_assoc]
    rw [e]
    refine (((measurableSet_lt (measurable_fst.dist measurable_const) measurable_const).inter
      (measurableSet_lt measurable_const d1)).inter (measurableSet_lt d1 measurable_const)).inter
      (MeasurableSet.iInter fun i => ?_)
    have mi : Measurable fun p : ℂ × ℂ × (Fin 10 → ℂ) => p.2.2 i :=
      (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
    exact measurableSet_lt ((mi.dist measurable_fst).add
      (mi.dist (measurable_fst.comp measurable_snd))) (d1.add_const _)
  set F : (Fin 12 → ℂ) → ℂ × ℂ × (Fin 10 → ℂ) := Prod.map id e2 ∘ e1 with hF
  have mF : MeasurePreserving F volume volume := by
    have : MeasurePreserving (Prod.map (id : ℂ → ℂ) e2) volume volume :=
      (MeasurePreserving.id volume).prod m2
    exact this.comp m1
  have hsub : tset k q ⊆ F ⁻¹' S := by
    intro x hx
    exact hx
  refine (measure_mono hsub).trans ?_
  rw [mF.measure_preimage hSm.nullMeasurableSet]
  have hpi : ((NNReal.pi : ℝ≥0∞)) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have hball : ∀ (z : ℂ) (r : ℝ), 0 ≤ r → volume (ball z r) = ENNReal.ofReal (r ^ 2 * Real.pi) := by
    intro z r hr
    rw [Complex.volume_ball, hpi, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
  have hh : 0 ≤ height k := by
    have := side_pos hk
    unfold height
    positivity
  set A : ℝ := 6 * side k * (2 * height k) with hA
  have hA0 : 0 ≤ A := by positivity
  have inner : ∀ x0 : ℂ, volume (Prod.mk x0 ⁻¹' S)
      ≤ volume (ball x0 (2 * side k)) * ENNReal.ofReal A ^ 10 := by
    intro x0
    refine volume_le_slices (measurable_prodMk_left hSm) measurableSet_ball (fun p hp => ?_)
      fun x1 _ => ?_
    · rw [mem_ball']
      exact hp.2.2.1
    by_cases hd : side k / 5 < dist x0 x1 ∧ dist x0 x1 < 2 * side k
    · refine (measure_mono (t := univ.pi fun _ : Fin 10 =>
        {v : ℂ | dist v x0 + dist v x1 < dist x0 x1 + slack k})
        fun y hy i _ => (show (x0, x1, y) ∈ S from hy).2.2.2 i).trans ?_
      rw [volume_pi_pi]
      refine (Finset.prod_le_prod' fun _ _ => volume_thin hk hd.1 hd.2).trans (le_of_eq ?_)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · have : Prod.mk x1 ⁻¹' (Prod.mk x0 ⁻¹' S) = ∅ :=
        eq_empty_of_forall_notMem fun y hy =>
          have hy' : (x0, x1, y) ∈ S := hy
          hd ⟨hy'.2.1, hy'.2.2.1⟩
      simp [this]
  refine (volume_le_slices hSm (B := ball (ctr k q) (4 * side k)) measurableSet_ball
    (c := ENNReal.ofReal ((2 * side k) ^ 2 * Real.pi * A ^ 10)) (fun p hp => hp.1)
    fun x0 _ => ?_).trans ?_
  · refine (inner x0).trans (le_of_eq ?_)
    rw [hball x0 _ (by positivity), ← ENNReal.ofReal_pow hA0,
      ← ENNReal.ofReal_mul (by positivity)]
  · rw [hball _ _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-- The bound for the probability that a square is bad. -/
noncomputable def badBound (k : ℕ) : ℝ :=
  ((7 * (64 * k)) ^ 2 : ℕ) * Real.exp (-(k : ℝ) ^ 2) +
    (4 * side k) ^ 2 * Real.pi *
      ((2 * side k) ^ 2 * Real.pi * (6 * side k * (2 * height k)) ^ 10)

lemma measure_Bad_le [IsProbabilityMeasure P] (h : IsPoissonProcess P ω) {k : ℕ} (hk : 0 < k)
    (q : ℤ × ℤ) : P {a | Bad k (ω a) q} ≤ ENNReal.ofReal (badBound k) := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set M : ℤ := ((64 * k : ℕ) : ℤ) with hM
  have hr : (0 : ℤ) < M := by
    have : 0 < 64 * k := by positivity
    simp only [hM]
    exact_mod_cast this
  set J : ℤ → Finset ℤ := fun a => Finset.Ico (M * (a - 3)) (M * (a + 4)) with hJ
  have hJc : ∀ a, (J a).card = 7 * (64 * k) := by
    intro a
    have e : M * (a + 4) - M * (a - 3) = ((7 * (64 * k) : ℕ) : ℤ) := by
      rw [hM]
      push_cast
      ring
    rw [hJ]
    dsimp only
    rw [Int.card_Ico, e, Int.toNat_natCast]
  have hsub : {a | Bad k (ω a) q} ⊆
      (⋃ i ∈ J q.1 ×ˢ J q.2, {a | (ω a ∩ {p | idx k p = i}).ncard = 0}) ∪
      {a | (tuples (ω a) 12 ∩ tset k q).Nonempty} := by
    rintro a (⟨i, hi, hv⟩ | ⟨x, hx, hxt⟩)
    · refine Or.inl (mem_iUnion₂.2 ⟨i, ?_, ?_⟩)
      · have key : ∀ a b : ℤ, |a - b / M| ≤ ((3 : ℕ) : ℤ) → b ∈ J a := by
          intro a b hab
          rw [abs_le] at hab
          push_cast at hab
          refine Finset.mem_Ico.2 ⟨?_, ?_⟩
          · rw [mul_comm]
            exact (Int.le_ediv_iff_mul_le hr).1 (by omega)
          · rw [mul_comm]
            exact (Int.ediv_lt_iff_lt_mul hr).1 (by omega)
        exact Finset.mem_product.2 ⟨key _ _ hi.1, key _ _ hi.2⟩
      · have : ω a ∩ {p | idx k p = i} = ∅ :=
          eq_empty_of_forall_notMem fun v hv' => hv v hv'.1 hv'.2
        simp [this]
    · exact Or.inr ⟨x, hx, hxt⟩
  have h1 : ∀ i : ℤ × ℤ, P {a | (ω a ∩ {p | idx k p = i}).ncard = 0}
      = ENNReal.ofReal (Real.exp (-(k : ℝ) ^ 2)) := by
    intro i
    rw [h.void (measurableSet_square hk0 i) (isBounded_square hk0 i), volume_square hk0,
      ENNReal.toReal_ofReal (sq_nonneg _)]
  have h2 := (h.measure_exists_tuple_le (isOpen_tset k q).measurableSet).trans (volume_tset hk q)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have hh : 0 ≤ height k := by
    have := side_pos hk
    unfold height
    positivity
  have hL := side_pos hk
  unfold badBound
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ((measure_biUnion_finset_le _ _).trans ?_) h2
  simp only [h1, Finset.sum_const, nsmul_eq_mul, Finset.card_product, hJc]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact le_of_eq (by rw [sq (7 * (64 * k))])

lemma exists_badBound_lt {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, 6 ≤ k ∧ badBound k ≤ ε := by
  have hsq : Tendsto (fun k : ℕ => k ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have t1 := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (Real.exp_pos (-1)).le
    (Real.exp_lt_one_iff.2 (by norm_num))).comp hsq
  set c : ℝ := (4 * 64) ^ 2 * Real.pi * ((2 * 64) ^ 2 * Real.pi * (6 * 64 * 2 / (4 * 64 ^ 3)) ^ 10)
    with hc
  have t2 : Tendsto (fun k : ℕ => c / (k : ℝ) ^ 42) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : (42 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have t := (t1.const_mul ((7 * 64) ^ 2 : ℝ)).add t2
  rw [mul_zero, add_zero] at t
  obtain ⟨k, hk, hk6⟩ := ((t.eventually (eventually_le_nhds hε)).and (eventually_ge_atTop 6)).exists
  refine ⟨k, hk6, le_trans (le_of_eq ?_) hk⟩
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by
      have : 0 < k := by omega
      exact_mod_cast this
    exact this.ne'
  simp only [Function.comp_apply, Nat.cast_pow, pow_one]
  unfold badBound
  congr 1
  · have e : Real.exp (-(k : ℝ) ^ 2) = Real.exp (-1) ^ (k ^ 2) := by
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    rw [e]
    push_cast
    try ring
  · rw [hc]
    unfold height side
    field_simp
    try ring

/-! ### A walk along a route -/

/-- The polygonal line through a list, parametrized by length. -/
noncomputable def par : List ℂ → ℝ → ℂ
  | [], _ => 0
  | [x], _ => x
  | x :: y :: l, t => if t ≤ dist x y then AffineMap.lineMap x y (t / dist x y)
      else par (y :: l) (t - dist x y)

lemma par_zero : ∀ (x : ℂ) (l : List ℂ), par (x :: l) 0 = x
  | x, [] => rfl
  | x, y :: l => by simp [par]

lemma dist_par_le : ∀ (l : List ℂ) (s t : ℝ), 0 ≤ s → s ≤ t → dist (par l s) (par l t) ≤ t - s
  | [], s, t, _, h => by simp [par, h]
  | [x], s, t, _, h => by simp [par, h]
  | x :: y :: l, s, t, hs, hst => by
    set d := dist x y with hd
    have hd0 : 0 ≤ d := dist_nonneg
    have seg : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ d →
        dist (AffineMap.lineMap x y (a / d)) (AffineMap.lineMap x y (b / d)) ≤ b - a := by
      intro a b _ hab _
      rw [dist_lineMap_lineMap, Real.dist_eq, ← hd, ← sub_div, abs_div, abs_of_nonneg hd0,
        abs_sub_comm, abs_of_nonneg (by linarith)]
      rcases eq_or_lt_of_le hd0 with h0 | h0
      · rw [← h0]
        simpa using hab
      · rw [div_mul_cancel₀ _ h0.ne']
    by_cases ht : t ≤ d
    · simp only [par, if_pos ht, if_pos (hst.trans ht), ← hd]
      exact seg s t hs hst ht
    rw [not_le] at ht
    by_cases hsd : s ≤ d
    · have h1 : dist (par (x :: y :: l) s) y ≤ d - s := by
        have := seg s d hs hsd le_rfl
        simp only [par, if_pos hsd, ← hd]
        rcases eq_or_lt_of_le hd0 with h0 | h0
        · have hxy : x = y := dist_eq_zero.1 h0.symm
          subst hxy
          have : s = d := le_antisymm hsd (h0 ▸ hs)
          simp [this, ← h0]
        · rwa [div_self h0.ne', AffineMap.lineMap_apply_one] at this
      have h2 := dist_par_le (y :: l) 0 (t - d) le_rfl (by linarith)
      rw [par_zero, sub_zero] at h2
      have h3 : par (x :: y :: l) t = par (y :: l) (t - d) := by
        simp only [par, ← hd, if_neg (not_le.2 ht)]
      rw [h3]
      have := dist_triangle (par (x :: y :: l) s) y (par (y :: l) (t - d))
      linarith
    · have h3 : ∀ u, d < u → par (x :: y :: l) u = par (y :: l) (u - d) := fun u hu => by
        simp only [par, ← hd, if_neg (not_le.2 hu)]
      rw [not_le] at hsd
      rw [h3 s hsd, h3 t ht]
      have := dist_par_le (y :: l) (s - d) (t - d) (by linarith) (by linarith)
      linarith

/-- Every point of an edge of the list is a value of the parametrization. -/
lemma exists_par : ∀ (l : List ℂ) (i : ℕ) (hi : i + 1 < l.length) (z : ℂ),
    z ∈ segment ℝ (l[i]'(by omega)) l[i + 1] → ∃ t, 0 ≤ t ∧ t ≤ pathLength l ∧ par l t = z
  | [], i, hi, _, _ => by simp at hi
  | [_], i, hi, _, _ => by simp at hi
  | x :: y :: l, 0, _, z, hz => by
    have hz' : z ∈ segment ℝ x y := hz
    have hsum := dist_add_dist_of_mem_segment hz'
    refine ⟨dist x z, dist_nonneg, ?_, ?_⟩
    · have := pathLength_nonneg (y :: l)
      simp only [pathLength]
      linarith [dist_nonneg (x := z) (y := y)]
    have hle : dist x z ≤ dist x y := by linarith [dist_nonneg (x := z) (y := y)]
    simp only [par, if_pos hle]
    obtain ⟨θ, hθ, rfl⟩ := (segment_eq_image_lineMap ℝ x y ▸ hz' : z ∈ _ '' _)
    rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | h0
    · have hxy : x = y := dist_eq_zero.1 h0.symm
      subst hxy
      simp
    · have e : dist x (AffineMap.lineMap x y θ) = θ * dist x y := by
        rw [dist_comm, dist_lineMap_left, Real.norm_of_nonneg hθ.1]
      rw [e, mul_div_assoc, div_self h0.ne', mul_one]
  | x :: y :: l, i + 1, hi, z, hz => by
    have hi' : i + 1 < (y :: l).length := by simpa using hi
    obtain ⟨t, ht0, htl, htz⟩ := exists_par (y :: l) i hi' z (by simpa using hz)
    rcases eq_or_lt_of_le ht0 with h0 | h0
    · refine ⟨dist x y, dist_nonneg, ?_, ?_⟩
      · simp only [pathLength]
        linarith [pathLength_nonneg (y :: l)]
      rw [← h0, par_zero] at htz
      subst htz
      rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd | hd
      · have hxy : x = y := dist_eq_zero.1 hd.symm
        simp [par, hxy]
      · simp only [par, le_refl, if_true, div_self hd.ne', AffineMap.lineMap_apply_one]
    · refine ⟨dist x y + t, by positivity, ?_, ?_⟩
      · simp only [pathLength]
        linarith
      have : ¬ dist x y + t ≤ dist x y := by linarith
      simp only [par, if_neg this, add_sub_cancel_left]
      exact htz

/-- The squares near a route form a small neighbourhood of a short walk. -/
lemma exists_walk_squares {k : ℕ} (hk : 0 < k) (γ : List ℂ) (s : ℂ) (hs : γ.head? = some s)
    (hs0 : dist 0 s ≤ side k) (n : ℕ) (hn : pathLength γ / side k + 3 ≤ n) :
    ∃ W, Grown 5 (big k 0) W ∧ W.card = n ∧ ∀ (i : ℕ) (hi : i + 1 < γ.length) (z : ℂ),
      z ∈ segment ℝ (γ[i]'(by omega)) γ[i + 1] → big k z ∈ around W 1 := by
  classical
  have hL := side_pos hk
  have hlen := pathLength_nonneg γ
  set N := ⌈pathLength γ / side k⌉₊ with hN
  set w := (List.range (N + 1)).map fun i : ℕ => big k (par γ ((i : ℝ) * side k)) with hw
  set l := big k 0 :: w with hl
  have hstep : ∀ a b : ℂ, dist a b ≤ side k → Near 1 (big k a) (big k b) := fun a b h =>
    near_idx hL (by rwa [Nat.cast_one, one_mul])
  have hpar0 : par γ 0 = s := by
    cases γ with
    | nil => simp at hs
    | cons a r =>
      simp only [List.head?_cons, Option.some.injEq] at hs
      rw [par_zero, hs]
  have hwc : w.IsChain (Near 5) := by
    refine List.isChain_iff_getElem.2 fun i hi => ?_
    simp only [hw, List.getElem_map, List.getElem_range]
    have := hstep (par γ (i * side k)) (par γ ((i + 1 : ℕ) * side k)) (by
      refine (dist_par_le γ _ _ (by positivity) ?_).trans ?_
      · push_cast
        linarith
      · push_cast
        linarith)
    exact ⟨this.1.trans (by norm_num), this.2.trans (by norm_num)⟩
  have hlc : l.IsChain (Near 5) := by
    refine List.isChain_cons.2 ⟨fun y hy => ?_, hwc⟩
    have : w.head? = some (big k s) := by
      rw [hw, List.range_succ_eq_map, List.map_cons, List.head?_cons]
      simp [hpar0]
    rw [this] at hy
    cases hy
    have := hstep 0 s hs0
    exact ⟨this.1.trans (by norm_num), this.2.trans (by norm_num)⟩
  have hg : Grown 5 (big k 0) l.toFinset := grown_of_chain l hlc rfl
  have hcard : l.toFinset.card ≤ n := by
    have h1 : l.toFinset.card ≤ N + 2 := (List.toFinset_card_le l).trans (by simp [hl, hw])
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ pathLength γ / side k from div_nonneg hlen hL.le)
    have h3 : ((N + 2 : ℕ) : ℝ) ≤ n := by
      rw [← hN] at h2
      push_cast
      linarith
    exact h1.trans (by exact_mod_cast h3)
  obtain ⟨W, hsub, hW, hc⟩ := grown_extend hg ⟨big k 0, by simp [hl]⟩ (by norm_num) hcard
  refine ⟨W, hW, hc, fun i hi z hz => ?_⟩
  obtain ⟨t, ht0, htl, htz⟩ := exists_par γ i hi z hz
  set j := ⌊t / side k⌋₊ with hj
  have hjt : (j : ℝ) * side k ≤ t := by
    have := Nat.floor_le (show 0 ≤ t / side k from div_nonneg ht0 hL.le)
    rwa [← hj, le_div_iff₀ hL] at this
  have htj : t - j * side k ≤ side k := by
    have := Nat.lt_floor_add_one (t / side k)
    rw [← hj, div_lt_iff₀ hL] at this
    linarith
  have hjN : j < N + 1 := by
    have h1 : t / side k ≤ N := (div_le_div_of_nonneg_right htl hL.le).trans (Nat.le_ceil _)
    have h2 : (j : ℝ) ≤ N :=
      (Nat.floor_le (div_nonneg ht0 hL.le)).trans h1
    have : j ≤ N := by exact_mod_cast h2
    omega
  have hmem : big k (par γ (j * side k)) ∈ W := by
    refine hsub (List.mem_toFinset.2 (List.mem_cons_of_mem _ ?_))
    exact List.mem_map.2 ⟨j, List.mem_range.2 hjN, rfl⟩
  refine mem_around.2 ⟨_, hmem, ?_⟩
  rw [← htz]
  exact hstep _ _ ((dist_par_le γ _ _ (by positivity) hjt).trans htj)

/-! ### Excess lengths add up -/

/-- The excess of disjoint pieces of a route adds up to at most the excess of the route. -/
lemma sum_excess (g : ℕ → ℂ) (J : Finset ℕ) (m b : ℕ → ℕ) (hmb : ∀ j ∈ J, m j ≤ b j)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i < j → b i ≤ m j) (n : ℕ) (hn : ∀ j ∈ J, b j ≤ n) :
    ∑ j ∈ J, (∑ i ∈ Finset.Ico (m j) (b j), dist (g i) (g (i + 1)) - dist (g (m j)) (g (b j)))
      + dist (g 0) (g n) ≤ ∑ i ∈ Finset.range n, dist (g i) (g (i + 1)) := by
  set D : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, dist (g i) (g (i + 1)) with hD
  have piece : ∀ a c : ℕ, a ≤ c → ∑ i ∈ Finset.Ico a c, dist (g i) (g (i + 1)) = D c - D a :=
    fun a c h => Finset.sum_Ico_eq_sub _ h
  have tri : ∀ a c : ℕ, a ≤ c → dist (g a) (g c) ≤ D c - D a := fun a c h =>
    piece a c h ▸ dist_le_Ico_sum_dist g h
  induction J using Finset.induction_on_max generalizing n with
  | empty =>
    simp only [Finset.sum_empty, zero_add]
    exact dist_le_range_sum_dist g n
  | insert a J ha ih =>
    have haJ : a ∉ J := fun h => lt_irrefl a (ha a h)
    rw [Finset.sum_insert haJ]
    have mem : ∀ j ∈ J, j ∈ insert a J := fun j hj => Finset.mem_insert_of_mem hj
    have h1 := ih (fun j hj => hmb j (mem j hj)) (fun i hi j hj => hsep i (mem i hi) j (mem j hj))
      (m a) (fun j hj => hsep j (mem j hj) a (Finset.mem_insert_self _ _) (ha j hj))
    have h2 := hmb a (Finset.mem_insert_self _ _)
    have h3 := hn a (Finset.mem_insert_self _ _)
    rw [piece _ _ h2]
    have t1 := dist_triangle (g 0) (g (m a)) (g n)
    have t2 := dist_triangle (g (m a)) (g (b a)) (g n)
    have t3 := tri _ _ h3
    change _ ≤ D n
    change _ ≤ D (m a) at h1
    linarith

lemma pathLength_eq_sum : ∀ (l : List ℂ),
    pathLength l = ∑ i ∈ Finset.range (l.length - 1), dist (l.getD i 0) (l.getD (i + 1) 0)
  | [] => by simp [pathLength]
  | [_] => by simp [pathLength]
  | a :: b :: l => by
    have := pathLength_eq_sum (b :: l)
    simp only [List.length_cons, Nat.add_sub_cancel] at this ⊢
    rw [Finset.sum_range_succ']
    simp only [pathLength, List.getD_cons_succ, List.getD_cons_zero]
    rw [this, add_comm]
    rfl

/-! ### Long edges -/

/-- A long edge passes through empty disc squares: a square near each of its points is bad. -/
lemma bad_of_long {E : Set ℂ → ℂ → ℂ → Prop} (hE : IsNetworkRule E) {V : Set ℂ} {k : ℕ}
    (hk : 6 ≤ k) {a b u : ℂ} (hab : E V a b) (hlong : 8 * (k : ℝ) ≤ dist a b)
    (hu : u ∈ segment ℝ a b) {q : ℤ × ℤ} (hq : Near 2 q (big k u)) : Bad k V q := by
  have hk0 : 0 < k := by omega
  have hkr : (6 : ℝ) ≤ k := by exact_mod_cast hk
  set d := dist a b with hd
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hlong
  -- a point of the edge far from both ends, near `u`
  obtain ⟨θ, hθ, rfl⟩ := (segment_eq_image_lineMap ℝ a b ▸ hu : u ∈ _ '' _)
  set ρ : ℝ := 4 * k / d with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ2 : ρ ≤ 1 / 2 := by
    rw [hρ, div_le_iff₀ hd0]
    linarith
  set θ' : ℝ := max ρ (min θ (1 - ρ)) with hθ'
  have h1 : ρ ≤ θ' := le_max_left _ _
  have h2 : θ' ≤ 1 - ρ := max_le (by linarith) (min_le_right _ _)
  have h3 : |θ' - θ| ≤ ρ := by
    rw [abs_le, hθ']
    constructor
    · rcases le_total θ (1 - ρ) with h | h
      · rw [min_eq_left h]
        linarith [le_max_right ρ θ]
      · rw [min_eq_right h]
        linarith [le_max_right ρ (1 - ρ), hθ.2]
    · have : max ρ (min θ (1 - ρ)) ≤ θ + ρ :=
        max_le (by linarith [hθ.1]) ((min_le_left _ _).trans (by linarith))
      linarith
  set p := AffineMap.lineMap a b θ' with hp
  have hρd : ρ * d = 4 * k := by rw [hρ, div_mul_cancel₀ _ hd0.ne']
  have hpa : (4 : ℝ) * k ≤ dist p a := by
    rw [hp, dist_lineMap_left, Real.norm_of_nonneg (hρ0.trans h1), ← hd, ← hρd]
    exact mul_le_mul_of_nonneg_right h1 hd0.le
  have hpb : (4 : ℝ) * k ≤ dist p b := by
    rw [hp, dist_lineMap_right, Real.norm_of_nonneg (by linarith), ← hd, ← hρd]
    exact mul_le_mul_of_nonneg_right (by linarith) hd0.le
  have hpu : dist p (AffineMap.lineMap a b θ) ≤ 4 * k := by
    rw [hp, dist_lineMap_lineMap, Real.dist_eq, ← hd, ← hρd]
    exact mul_le_mul_of_nonneg_right h3 hd0.le
  have hpseg : p ∈ segment ℝ a b := by
    rw [segment_eq_image_lineMap]
    exact ⟨θ', ⟨hρ0.trans h1, by linarith⟩, rfl⟩
  obtain ⟨c, hc, hdisj⟩ : ∃ c : ℂ, dist c p ≤ 2 * k ∧ Disjoint (ball c (2 * k)) V := by
    rcases hE with ⟨S, hS, rfl⟩ | rfl
    · refine ⟨p, by rw [dist_self]; positivity, ?_⟩
      exact (empty_disc_template hS hab hpseg hpa hpb).mono_left
        (ball_subset_ball (by linarith))
    · obtain ⟨c, hc, h⟩ := empty_disc_delaunay hab hpseg (by positivity) hpa hpb
      have e : (4 : ℝ) * k / 2 = 2 * k := by ring
      rw [e] at hc h
      exact ⟨c, hc, h⟩
  refine Or.inl ⟨idx k c, ?_, fun v hv hvi => ?_⟩
  · rw [← big_eq_up hk0]
    have hL := side_pos hk0
    have hfar : dist (AffineMap.lineMap a b θ) c ≤ side k := by
      have := dist_triangle (AffineMap.lineMap a b θ) p c
      rw [dist_comm _ p, dist_comm p c] at this
      have h6 : 6 * (k : ℝ) ≤ side k := by
        unfold side
        nlinarith
      linarith
    have hn : Near 1 (big k (AffineMap.lineMap a b θ)) (big k c) :=
      near_idx hL (by rwa [Nat.cast_one, one_mul])
    have a1 := abs_le.1 hq.1
    have a2 := abs_le.1 hq.2
    have b1 := abs_le.1 hn.1
    have b2 := abs_le.1 hn.2
    constructor <;> rw [abs_le] <;> push_cast at * <;> omega
  · have hk1 : (0 : ℝ) < k := by exact_mod_cast hk0
    have : dist v c < 2 * k := by
      refine (dist_lt_of_near hk1 (j := 0) (z := v) (w := c)
        (by rw [hvi]; exact near_refl _ _)).trans_le ?_
      push_cast
      linarith
    exact Set.disjoint_left.1 hdisj this hv

/-! ### A route has many excesses -/

/-- **The deterministic bound.** A route from near `0` to near `r` which crosses `J` lines is longer
than the distance of its ends by the number of good squares on these lines times `side ^ (-8)`. -/
lemma excess {E : Set ℂ → ℂ → ℂ → Prop} (hE : IsNetworkRule E) {V : Set ℂ} {k : ℕ} (hk : 6 ≤ k)
    (γ : List ℂ) (hc : γ.IsChain (E V)) (hn : γ.Nodup) (hV : ∀ v ∈ γ, v ∈ V) (s t : ℂ)
    (hs : γ.head? = some s) (ht : γ.getLast? = some t) (hs0 : dist 0 s < side k) (r : ℝ)
    (ht0 : r - side k < t.re) (J : ℕ) (hJ : (2 * J + 2) * side k ≤ r) :
    ∃ q : ℕ → ℤ × ℤ, (∀ j, (q j).1 = 2 * (j : ℤ) → True) ∧
      (∀ j ∈ Finset.Icc 1 J, (q j).1 = 2 * (j : ℤ) ∧
        ∃ (i : ℕ) (hi : i + 1 < γ.length), ∃ z ∈ segment ℝ (γ[i]'(by omega)) γ[i + 1],
          q j = big k z) ∧
      ∀ G ⊆ Finset.Icc 1 J, (∀ j ∈ G, ¬ Bad k V (q j)) →
        dist s t + G.card * (1 / side k ^ 8) ≤ pathLength γ := by
  classical
  have hk0 : 0 < k := by omega
  have hkr : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hL := side_pos hk0
  have h8k : 8 * (k : ℝ) * 8 ≤ side k := by
    unfold side
    nlinarith
  set l := side k with hl
  set len := γ.length with hlen
  have hlen0 : 0 < len := by
    rcases γ with _ | ⟨a, γ⟩
    · simp at hs
    · simp [hlen]
  set g : ℕ → ℂ := fun i => γ.getD i 0 with hg
  have gget : ∀ i (h : i < len), g i = γ[i] := fun i h => List.getD_eq_getElem γ 0 h
  have g0 : g 0 = s := by
    rw [gget 0 hlen0]
    rw [List.head?_eq_some_head (List.length_pos_iff.1 hlen0)] at hs
    rw [← Option.some.inj hs, List.head_eq_getElem]
  have gl : g (len - 1) = t := by
    rw [gget _ (by omega)]
    rw [List.getLast?_eq_some_getLast (List.length_pos_iff.1 hlen0)] at ht
    rw [← Option.some.inj ht, List.getLast_eq_getElem]
  have edge : ∀ i, i + 1 < len → E V (g i) (g (i + 1)) := by
    intro i hi
    rw [gget i (by omega), gget _ hi]
    exact (List.isChain_iff_getElem.1 hc) i hi
  have sre : s.re < l := by
    refine lt_of_le_of_lt ((le_abs_self _).trans (Complex.abs_re_le_norm s)) ?_
    rwa [dist_zero_left] at hs0
  have line : ∀ j ∈ Finset.Icc 1 J, 2 * l * j + 2 * l ≤ r := by
    intro j hj
    obtain ⟨-, h2⟩ := Finset.mem_Icc.1 hj
    have : (j : ℝ) ≤ J := by exact_mod_cast h2
    have := mul_le_mul_of_nonneg_right this hL.le
    linarith
  have line1 : ∀ j ∈ Finset.Icc 1 J, 2 * l ≤ 2 * l * j := by
    intro j hj
    have : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
    exact le_mul_of_one_le_right (by positivity) this
  -- the first index beyond the line `j`
  have hex : ∀ j, ∃ i, j ∈ Finset.Icc 1 J → 2 * l * j ≤ (g i).re ∧ i < len := by
    intro j
    by_cases hj : j ∈ Finset.Icc 1 J
    · refine ⟨len - 1, fun _ => ⟨?_, by omega⟩⟩
      rw [gl]
      have := line j hj
      linarith
    · exact ⟨0, fun h => (hj h).elim⟩
  set m : ℕ → ℕ := fun j => Nat.find (hex j) with hm
  have mspec : ∀ j ∈ Finset.Icc 1 J, 2 * l * j ≤ (g (m j)).re ∧ m j < len := fun j hj =>
    Nat.find_spec (hex j) hj
  have mmin : ∀ j ∈ Finset.Icc 1 J, ∀ i < m j, (g i).re < 2 * l * j := by
    intro j hj i hi
    have := Nat.find_min (hex j) hi
    rw [Classical.not_imp] at this
    have hil : i < len := lt_trans hi (mspec j hj).2
    by_contra hcon
    exact this.2 ⟨not_lt.1 hcon, hil⟩
  have mpos : ∀ j ∈ Finset.Icc 1 J, 0 < m j := by
    intro j hj
    refine Nat.pos_of_ne_zero fun h => ?_
    have := (mspec j hj).1
    rw [h, g0] at this
    have := line1 j hj
    linarith
  -- the squares
  set long : ℕ → Prop := fun j => 8 * (k : ℝ) ≤ dist (g (m j - 1)) (g (m j)) with hlong
  have cross : ∀ j ∈ Finset.Icc 1 J, ∃ z ∈ segment ℝ (g (m j - 1)) (g (m j)),
      z.re = 2 * l * j := by
    intro j hj
    have h1 := mmin j hj (m j - 1) (by have := mpos j hj; omega)
    have h2 := (mspec j hj).1
    have hcont : Continuous fun θ : ℝ => (AffineMap.lineMap (g (m j - 1)) (g (m j)) θ : ℂ).re :=
      Complex.continuous_re.comp AffineMap.lineMap_continuous
    obtain ⟨θ, hθ, e⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
      (show 2 * l * (j : ℝ) ∈ Icc _ _ by
        simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
        exact ⟨h1.le, h2⟩)
    refine ⟨_, ?_, e⟩
    rw [segment_eq_image_lineMap]
    exact ⟨θ, hθ, rfl⟩
  have hz : ∀ j, ∃ z, j ∈ Finset.Icc 1 J →
      z ∈ segment ℝ (g (m j - 1)) (g (m j)) ∧ z.re = 2 * l * j := by
    intro j
    by_cases hj : j ∈ Finset.Icc 1 J
    · obtain ⟨z, h1, h2⟩ := cross j hj
      exact ⟨z, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose z hz using hz
  set q : ℕ → ℤ × ℤ := fun j => if long j then big k (z j) else big k (g (m j)) with hq
  have short_re : ∀ j ∈ Finset.Icc 1 J, ¬ long j → (g (m j)).re < 2 * l * j + 8 * k := by
    intro j hj h
    have h1 := mmin j hj (m j - 1) (by have := mpos j hj; omega)
    have h2 : (g (m j)).re - (g (m j - 1)).re ≤ dist (g (m j - 1)) (g (m j)) := by
      rw [dist_comm, dist_eq_norm, ← Complex.sub_re]
      exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have h3 : dist (g (m j - 1)) (g (m j)) < 8 * k := not_le.1 h
    linarith
  have floor2 : ∀ (j : ℕ) (x : ℝ), 2 * l * j ≤ x → x < 2 * l * j + l → ⌊x / l⌋ = 2 * (j : ℤ) := by
    intro j x h1 h2
    rw [Int.floor_eq_iff, le_div_iff₀ hL, div_lt_iff₀ hL]
    push_cast
    constructor <;> linarith
  have qfirst : ∀ j ∈ Finset.Icc 1 J, (q j).1 = 2 * (j : ℤ) := by
    intro j hj
    simp only [hq]
    split_ifs with h
    · exact floor2 j _ (by rw [(hz j hj).2]) (by rw [(hz j hj).2]; linarith)
    · exact floor2 j _ (mspec j hj).1 (lt_of_lt_of_le (short_re j hj h) (by linarith))
  refine ⟨q, fun _ _ => trivial, fun j hj => ⟨qfirst j hj, ?_⟩, fun G hG hgood => ?_⟩
  · have h0 := mpos j hj
    have h1 := (mspec j hj).2
    refine ⟨m j - 1, by omega, ?_⟩
    have e1 : γ[m j - 1]'(by omega) = g (m j - 1) := (gget _ (by omega)).symm
    have e2 : γ[m j - 1 + 1]'(by omega) = g (m j) := by
      rw [gget (m j) h1]
      congr 1
      omega
    rw [e1, e2]
    simp only [hq]
    split_ifs
    · exact ⟨z j, (hz j hj).1, rfl⟩
    · exact ⟨g (m j), right_mem_segment ℝ _ _, rfl⟩
  -- the pieces at good squares
  have good_short : ∀ j ∈ G, ¬ long j := by
    intro j hj h
    have hjJ := hG hj
    have h0 := mpos j hjJ
    have h1 := (mspec j hjJ).2
    have hed := edge (m j - 1) (by omega)
    have e : m j - 1 + 1 = m j := by omega
    rw [e] at hed
    refine hgood j hj (bad_of_long hE hk hed h (hz j hjJ).1 ?_)
    simp only [hq, if_pos h]
    exact near_refl _ _
  have far : ∀ j ∈ G, ∃ i, m j ≤ i ∧ i < len ∧ l / 4 ≤ dist (g (m j)) (g i) := by
    intro j hj
    have hjJ := hG hj
    refine ⟨len - 1, by have := (mspec j hjJ).2; omega, by omega, ?_⟩
    rw [gl]
    have h1 := short_re j hjJ (good_short j hj)
    have h2 := line j hjJ
    have h3 : t.re - (g (m j)).re ≤ dist (g (m j)) t := by
      rw [dist_comm, dist_eq_norm, ← Complex.sub_re]
      exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
    linarith
  have hb : ∀ j, ∃ i, j ∈ G → m j ≤ i ∧ i < len ∧ l / 4 ≤ dist (g (m j)) (g i) := by
    intro j
    by_cases hj : j ∈ G
    · obtain ⟨i, h⟩ := far j hj
      exact ⟨i, fun _ => h⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  set b : ℕ → ℕ := fun j => Nat.find (hb j) with hbd
  have bspec : ∀ j ∈ G, m j ≤ b j ∧ b j < len ∧ l / 4 ≤ dist (g (m j)) (g (b j)) := fun j hj =>
    Nat.find_spec (hb j) hj
  have bmin : ∀ j ∈ G, ∀ i, m j ≤ i → i < b j → dist (g (m j)) (g i) < l / 4 := by
    intro j hj i h1 h2
    have := Nat.find_min (hb j) h2
    rw [Classical.not_imp] at this
    have hil : i < len := lt_trans h2 (bspec j hj).2.1
    by_contra hcon
    exact this.2 ⟨h1, hil, not_lt.1 hcon⟩
  -- inside a good piece every step is short
  have steps : ∀ j ∈ G, ∀ i, m j ≤ i → i < b j → dist (g i) (g (i + 1)) < 8 * k := by
    intro j hj i h1 h2
    by_contra h
    rw [not_lt] at h
    have hi1 : i + 1 < len := by have := (bspec j hj).2.1; omega
    refine hgood j hj (bad_of_long hE hk (edge i hi1) h (left_mem_segment ℝ _ _) ?_)
    have hd := bmin j hj i h1 h2
    have : Near 1 (big k (g (m j))) (big k (g i)) :=
      near_idx hL (by rw [Nat.cast_one, one_mul]; linarith)
    simp only [hq, if_neg (good_short j hj)]
    exact ⟨this.1.trans (by norm_num), this.2.trans (by norm_num)⟩
  have within : ∀ j ∈ G, ∀ i, m j ≤ i → i ≤ b j → dist (g (m j)) (g i) < l / 4 + 8 * k := by
    intro j hj i h1 h2
    rcases lt_or_eq_of_le h2 with h2 | h2
    · exact lt_of_lt_of_le (bmin j hj i h1 h2) (le_add_of_nonneg_right (by positivity))
    have hmb : m j < b j := by
      refine lt_of_le_of_ne (bspec j hj).1 fun e => ?_
      have := (bspec j hj).2.2
      rw [← e, dist_self] at this
      linarith
    have h3 := bmin j hj (b j - 1) (by omega) (by omega)
    have h4 := steps j hj (b j - 1) (by omega) (by omega)
    have e : b j - 1 + 1 = b j := by omega
    rw [e] at h4
    have := dist_triangle (g (m j)) (g (b j - 1)) (g (b j))
    rw [h2]
    linarith
  -- each piece is longer than its chord
  have piece : ∀ j ∈ G, 1 / l ^ 8 ≤ ∑ i ∈ Finset.Ico (m j) (b j), dist (g i) (g (i + 1))
      - dist (g (m j)) (g (b j)) := by
    intro j hj
    have hjJ := hG hj
    obtain ⟨hmb, hbl, hfar⟩ := bspec j hj
    by_contra hcon
    rw [not_le] at hcon
    have count : m j + 12 ≤ b j := by
      have h1 : dist (g (m j)) (g (b j)) ≤ ∑ i ∈ Finset.Ico (m j) (b j), (8 * (k : ℝ)) :=
        (dist_le_Ico_sum_dist g hmb).trans (Finset.sum_le_sum fun i hi => by
          rw [Finset.mem_Ico] at hi
          exact (steps j hj i hi.1 hi.2).le)
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
      have h2 : l / 4 = 2 * k * (8 * k) := by
        rw [hl]
        unfold side
        ring
      have h3 : (2 * k : ℝ) * (8 * k) ≤ ((b j - m j : ℕ) : ℝ) * (8 * k) := by linarith
      have h4 : (2 * k : ℝ) ≤ ((b j - m j : ℕ) : ℝ) :=
        le_of_mul_le_mul_right h3 (by positivity)
      have h5 : 2 * k ≤ b j - m j := by exact_mod_cast h4
      omega
    set x : Fin 12 → ℕ := Fin.cons (m j) (Fin.cons (b j) fun i : Fin 10 => m j + 1 + i.1) with hx
    have x0 : x 0 = m j := rfl
    have x1 : x 1 = b j := rfl
    have x2 : ∀ i : Fin 10, x i.succ.succ = m j + 1 + i.1 := fun i => by simp [hx]
    have xr : ∀ i, m j ≤ x i ∧ x i ≤ b j := by
      intro i
      induction i using Fin.cases with
      | zero => exact ⟨le_rfl, hmb⟩
      | succ i =>
        induction i using Fin.cases with
        | zero => exact ⟨hmb, le_rfl⟩
        | succ i =>
          rw [x2]
          have := i.2
          omega
    have xinj : Function.Injective x := by
      refine Fin.cons_injective_iff.2 ⟨?_, Fin.cons_injective_iff.2 ⟨?_, ?_⟩⟩
      · rintro ⟨i, hi⟩
        induction i using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero] at hi
          omega
        | succ i =>
          simp only [Fin.cons_succ] at hi
          omega
      · rintro ⟨i, hi⟩
        have := i.2
        dsimp only at hi
        omega
      · intro i i' h
        exact Fin.ext (by dsimp only at h; omega)
    have xlen : ∀ i, x i < len := fun i => lt_of_le_of_lt (xr i).2 hbl
    refine hgood j hj (Or.inr ⟨fun i => g (x i), ⟨fun i i' h => ?_, fun i => ?_⟩, ?_⟩)
    · dsimp only at h
      rw [gget _ (xlen i), gget _ (xlen i')] at h
      exact xinj ((hn.getElem_inj_iff).1 h)
    · dsimp only
      rw [gget _ (xlen i)]
      exact hV _ (List.getElem_mem _)
    have hd1 := within j hj (b j) hmb le_rfl
    refine ⟨?_, ?_, ?_, fun i => ?_⟩
    · have h1 := dist_ctr_le hk0 (g (m j))
      have e : q j = big k (g (m j)) := by simp only [hq, if_neg (good_short j hj)]
      rw [← e, ← hl] at h1
      change dist (g (x 0)) _ < _
      rw [x0]
      linarith
    · change _ < dist (g (x 0)) (g (x 1))
      rw [x0, x1, ← hl]
      linarith
    · change dist (g (x 0)) (g (x 1)) < _
      rw [x0, x1, ← hl]
      linarith
    · change dist (g (x i.succ.succ)) (g (x 0)) + dist (g (x i.succ.succ)) (g (x 1))
        < dist (g (x 0)) (g (x 1)) + slack k
      rw [x0, x1]
      obtain ⟨h1, h2⟩ := xr i.succ.succ
      set v := x i.succ.succ
      have a1 := dist_le_Ico_sum_dist g h1
      have a2 := dist_le_Ico_sum_dist g h2
      have a3 := Finset.sum_Ico_consecutive (fun i => dist (g i) (g (i + 1))) h1 h2
      rw [dist_comm (g (m j))] at a1
      have a4 : (1 : ℝ) / l ^ 8 < slack k := by
        unfold slack
        rw [← hl]
        exact div_lt_div_of_pos_right (by norm_num) (by positivity)
      linarith
  -- the pieces are disjoint
  have bre : ∀ j ∈ G, ∀ i ≤ b j, (g i).re < 2 * l * j + 2 * l := by
    intro j hj i hi
    have hjJ := hG hj
    have h1 := short_re j hjJ (good_short j hj)
    rcases lt_or_ge i (m j) with h | h
    · have := mmin j hjJ i h
      linarith
    have h2 := within j hj i h hi
    have h3 : (g i).re - (g (m j)).re ≤ dist (g (m j)) (g i) := by
      rw [dist_comm, dist_eq_norm, ← Complex.sub_re]
      exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
    linarith
  have sep : ∀ i ∈ G, ∀ j ∈ G, i < j → b i ≤ m j := by
    intro i hi j hj hij
    by_contra h
    rw [not_le] at h
    have h1 := bre i hi (m j) h.le
    have h2 := (mspec j (hG hj)).1
    have h3 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * l by positivity)
    linarith
  have total := sum_excess g G m b (fun j hj => (bspec j hj).1) sep (len - 1)
    (fun j hj => by have := (bspec j hj).2.1; omega)
  rw [g0, gl] at total
  have hsum : (G.card : ℝ) * (1 / l ^ 8) ≤ ∑ j ∈ G,
      (∑ i ∈ Finset.Ico (m j) (b j), dist (g i) (g (i + 1)) - dist (g (m j)) (g (b j))) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ piece
  rw [pathLength_eq_sum]
  change _ ≤ ∑ i ∈ Finset.range (len - 1), dist (g i) (g (i + 1))
  linarith

end Fast
end ProximityRoutesKPZ
