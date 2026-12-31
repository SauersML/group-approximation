/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Defs

/-!
# A Poisson point process in the plane

Every unit square of the grid gets a Poisson number of mean `1` of independent uniform points,
independently of the other squares. The joint law of the numbers of points in disjoint bounded sets
is found by comparing characteristic functions.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped Nat NNReal ENNReal

namespace ProximityRoutesKPZ
namespace PoissonConstruction

/-- The uniform law on the unit square. -/
noncomputable def unif : Measure (ℝ × ℝ) :=
  (volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ico (0 : ℝ) 1))

instance : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := ⟨by simp⟩

instance : IsProbabilityMeasure unif := by unfold unif; infer_instance

/-- The point of the square `i` with coordinates `p`. -/
noncomputable def cellPoint (i : ℤ × ℤ) (p : ℝ × ℝ) : ℂ :=
  ⟨i.1 + Int.fract p.1, i.2 + Int.fract p.2⟩

/-- The square `i` of the grid. -/
def square (i : ℤ × ℤ) : Set ℂ := {z | ⌊z.re⌋ = i.1 ∧ ⌊z.im⌋ = i.2}

lemma cellPoint_mem (i : ℤ × ℤ) (p : ℝ × ℝ) : cellPoint i p ∈ square i := by
  simp [square, cellPoint]

lemma measurableSet_square (i : ℤ × ℤ) : MeasurableSet (square i) := by
  have h1 : Measurable fun z : ℂ => ⌊z.re⌋ := Int.measurable_floor.comp Complex.measurable_re
  have h2 : Measurable fun z : ℂ => ⌊z.im⌋ := Int.measurable_floor.comp Complex.measurable_im
  exact (h1 (measurableSet_singleton i.1)).inter (h2 (measurableSet_singleton i.2))

lemma measurable_cellPoint (i : ℤ × ℤ) : Measurable (cellPoint i) := by
  have h : cellPoint i = fun p => Complex.measurableEquivRealProd.symm
      ((i.1 : ℝ) + Int.fract p.1, (i.2 : ℝ) + Int.fract p.2) := rfl
  rw [h]
  exact Complex.measurableEquivRealProd.symm.measurable.comp
    (((measurable_fract.comp measurable_fst).const_add _).prodMk
      ((measurable_fract.comp measurable_snd).const_add _))

lemma map_cellPoint (i : ℤ × ℤ) : unif.map (cellPoint i) = volume.restrict (square i) := by
  set T : ℝ × ℝ → ℂ := fun p => Complex.measurableEquivRealProd.symm (p + ((i.1 : ℝ), (i.2 : ℝ)))
    with hT
  have hmp : MeasurePreserving T volume volume :=
    (Complex.volume_preserving_equiv_real_prod.symm _).comp
      (measurePreserving_add_right volume ((i.1 : ℝ), (i.2 : ℝ)))
  have hpre : T ⁻¹' square i = Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
    ext p
    have key : ∀ (x : ℝ) (n : ℤ), ⌊x + n⌋ = n ↔ x ∈ Ico (0 : ℝ) 1 := by
      intro x n
      rw [Int.floor_add_intCast, add_eq_right, Int.floor_eq_zero_iff]
    exact and_congr (key p.1 i.1) (key p.2 i.2)
  have hu : unif = volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) := by
    rw [unif, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hae : cellPoint i =ᵐ[unif] T := by
    rw [hu]
    refine (ae_restrict_iff' (measurableSet_Ico.prod measurableSet_Ico)).2
      (ae_of_all _ fun p hp => ?_)
    have h1 : Int.fract p.1 = p.1 := Int.fract_eq_self.2 hp.1
    have h2 : Int.fract p.2 = p.2 := Int.fract_eq_self.2 hp.2
    apply Complex.ext
    · change (i.1 : ℝ) + Int.fract p.1 = p.1 + i.1
      rw [h1, add_comm]
    · change (i.2 : ℝ) + Int.fract p.2 = p.2 + i.2
      rw [h2, add_comm]
  rw [Measure.map_congr hae, hu, ← hpre]
  exact (hmp.restrict_preimage (measurableSet_square i)).map_eq

/-- What one square holds: the number of its points and their coordinates. -/
abbrev Cell : Type := ℕ × (ℕ → ℝ × ℝ)

/-- The law of the content of one square. -/
noncomputable def cellLaw : Measure Cell :=
  (poissonMeasure 1).prod (Measure.infinitePi fun _ : ℕ => unif)

instance : IsProbabilityMeasure cellLaw := by unfold cellLaw; infer_instance

/-- The contents of all squares. -/
abbrev Config : Type := ℤ × ℤ → Cell

/-- Independent contents for all squares. -/
noncomputable def configLaw : Measure Config := Measure.infinitePi fun _ => cellLaw

instance : IsProbabilityMeasure configLaw := by unfold configLaw; infer_instance

/-- The random set of points. -/
def points (a : Config) : Set ℂ := {z | ∃ i, ∃ k < (a i).1, cellPoint i ((a i).2 k) = z}

/-- The points of one square which lie in `A`. -/
noncomputable def cellFin (A : Set ℂ) (i : ℤ × ℤ) (c : Cell) : Finset ℂ :=
  open Classical in
  ((Finset.range c.1).image fun k => cellPoint i (c.2 k)).filter (· ∈ A)

lemma mem_cellFin {A : Set ℂ} {i : ℤ × ℤ} {c : Cell} {z : ℂ} :
    z ∈ cellFin A i c ↔ (∃ k < c.1, cellPoint i (c.2 k) = z) ∧ z ∈ A := by
  simp [cellFin]

/-- Finitely many squares meet a bounded set. -/
lemma exists_squares {A : Set ℂ} (hA : Bornology.IsBounded A) :
    ∃ F : Finset (ℤ × ℤ), ∀ i p, cellPoint i p ∈ A → i ∈ F := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall 0
  set N : ℤ := ⌈R⌉ + 1
  refine ⟨Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N, fun i p hp => ?_⟩
  have hn : ‖cellPoint i p‖ ≤ R := by simpa using hR hp
  have key : ∀ (x : ℝ) (n : ℤ), ⌊x⌋ = n → |x| ≤ R → n ∈ Finset.Icc (-N) N := by
    intro x n hx hxR
    obtain ⟨h1, h2⟩ := abs_le.1 hxR
    have hc : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
    have hf1 : (n : ℝ) ≤ x := by rw [← hx]; exact Int.floor_le x
    have hf2 : x < n + 1 := by rw [← hx]; exact Int.lt_floor_add_one x
    have u : (n : ℝ) ≤ (N : ℝ) := by simp only [N]; push_cast; linarith
    have l : ((-N : ℤ) : ℝ) ≤ (n : ℝ) := by simp only [N]; push_cast; linarith
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast l, by exact_mod_cast u⟩
  refine Finset.mem_product.2 ⟨?_, ?_⟩
  · exact key _ _ (cellPoint_mem i p).1 ((Complex.abs_re_le_norm _).trans hn)
  · exact key _ _ (cellPoint_mem i p).2 ((Complex.abs_im_le_norm _).trans hn)

lemma inter_eq_biUnion {A : Set ℂ} {F : Finset (ℤ × ℤ)} (hF : ∀ i p, cellPoint i p ∈ A → i ∈ F)
    (a : Config) : points a ∩ A = ↑(F.biUnion fun i => cellFin A i (a i)) := by
  ext z
  simp only [points, mem_inter_iff, mem_setOf_eq, Finset.coe_biUnion, Finset.mem_coe, mem_iUnion,
    mem_cellFin, exists_prop]
  constructor
  · rintro ⟨⟨i, k, hk, rfl⟩, hz⟩
    exact ⟨i, hF _ _ hz, ⟨k, hk, rfl⟩, hz⟩
  · rintro ⟨i, _, ⟨k, hk, h⟩, hz⟩
    exact ⟨⟨i, k, hk, h⟩, hz⟩

lemma ncard_eq_sum {A : Set ℂ} {F : Finset (ℤ × ℤ)} (hF : ∀ i p, cellPoint i p ∈ A → i ∈ F)
    (a : Config) : (points a ∩ A).ncard = ∑ i ∈ F, (cellFin A i (a i)).card := by
  rw [inter_eq_biUnion hF, ncard_coe_finset, Finset.card_biUnion]
  intro i _ j _ hij
  refine Finset.disjoint_left.2 fun z hi hj => hij ?_
  obtain ⟨⟨k, _, rfl⟩, _⟩ := mem_cellFin.1 hi
  obtain ⟨⟨l, _, h⟩, _⟩ := mem_cellFin.1 hj
  have h1 := cellPoint_mem i ((a i).2 k)
  have h2 := cellPoint_mem j ((a j).2 l)
  rw [h] at h2
  exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)

lemma card_filter_image (f : ℕ → ℂ) (q : ℂ → Prop) [DecidablePred q] (n : ℕ) :
    (((Finset.range n).image f).filter q).card =
      ∑ k ∈ Finset.range n, if q (f k) ∧ ∀ l ∈ Finset.range k, f l ≠ f k then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.range_add_one, Finset.image_insert,
      Finset.filter_insert]
    by_cases hq : q (f n)
    · rw [if_pos hq]
      by_cases hm : f n ∈ (Finset.range n).image f
      · have hm' : f n ∈ ((Finset.range n).image f).filter q := Finset.mem_filter.2 ⟨hm, hq⟩
        have hn : ¬ (q (f n) ∧ ∀ l ∈ Finset.range n, f l ≠ f n) := by
          rintro ⟨_, h⟩
          obtain ⟨l, hl, e⟩ := Finset.mem_image.1 hm
          exact h l hl e
        rw [Finset.insert_eq_of_mem hm', if_neg hn, add_zero]
      · have hm' : f n ∉ ((Finset.range n).image f).filter q :=
          fun h => hm (Finset.mem_filter.1 h).1
        have hn : q (f n) ∧ ∀ l ∈ Finset.range n, f l ≠ f n :=
          ⟨hq, fun l hl e => hm (Finset.mem_image.2 ⟨l, hl, e⟩)⟩
        rw [Finset.card_insert_of_notMem hm', if_pos hn]
    · rw [if_neg hq, if_neg (fun h => hq h.1), add_zero]

lemma measurable_card_cellFin {A : Set ℂ} (hA : MeasurableSet A) (i : ℤ × ℤ) :
    Measurable fun c : Cell => (cellFin A i c).card := by
  classical
  refine measurable_from_prod_countable_right fun n => ?_
  have h : (fun p : ℕ → ℝ × ℝ => (cellFin A i (n, p)).card) = fun p => ∑ k ∈ Finset.range n,
      if cellPoint i (p k) ∈ A ∧ ∀ l ∈ Finset.range k, cellPoint i (p l) ≠ cellPoint i (p k)
      then 1 else 0 := by
    funext p
    change (((Finset.range n).image fun k => cellPoint i (p k)).filter (· ∈ A)).card = _
    rw [card_filter_image]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> rfl
  rw [h]
  refine Finset.measurable_sum _ fun k _ => ?_
  have key : ∀ S : Set (ℕ → ℝ × ℝ), MeasurableSet S → (∀ p, p ∈ S ↔ cellPoint i (p k) ∈ A ∧
      ∀ l ∈ Finset.range k, cellPoint i (p l) ≠ cellPoint i (p k)) →
      Measurable fun p : ℕ → ℝ × ℝ => if cellPoint i (p k) ∈ A ∧
        ∀ l ∈ Finset.range k, cellPoint i (p l) ≠ cellPoint i (p k) then 1 else 0 := by
    intro S hS hmem
    have e : (fun p : ℕ → ℝ × ℝ => if cellPoint i (p k) ∈ A ∧
        ∀ l ∈ Finset.range k, cellPoint i (p l) ≠ cellPoint i (p k) then 1 else 0)
        = S.indicator fun _ => (1 : ℕ) := by
      funext p
      rw [Set.indicator_apply]
      exact if_congr (hmem p).symm rfl rfl
    rw [e]
    exact measurable_const.indicator hS
  have hm : ∀ m, Measurable fun p : ℕ → ℝ × ℝ => cellPoint i (p m) :=
    fun m => (measurable_cellPoint i).comp (measurable_pi_apply m)
  have hrest : MeasurableSet {p : ℕ → ℝ × ℝ |
      ∀ l ∈ Finset.range k, cellPoint i (p l) ≠ cellPoint i (p k)} := by
    have e : {p : ℕ → ℝ × ℝ | ∀ l ∈ Finset.range k, cellPoint i (p l) ≠ cellPoint i (p k)} =
        ⋂ l ∈ Finset.range k, {p | cellPoint i (p l) = cellPoint i (p k)}ᶜ := by
      ext p; simp
    rw [e]
    exact Finset.measurableSet_biInter _ fun l _ => (measurableSet_eq_fun (hm l) (hm k)).compl
  convert key _ ((hm k hA).inter hrest) (fun _ => Iff.rfl)

lemma unif_fiber (i : ℤ × ℤ) (z : ℂ) : unif {p | cellPoint i p = z} = 0 := by
  have h := Measure.map_apply (μ := unif) (measurable_cellPoint i) (measurableSet_singleton z)
  rw [map_cellPoint] at h
  have h0 : volume.restrict (square i) {z} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le
  exact h.symm.trans h0

lemma ae_ne (i : ℤ × ℤ) {k l : ℕ} (hkl : k ≠ l) :
    ∀ᵐ p ∂(Measure.infinitePi fun _ : ℕ => unif), cellPoint i (p k) ≠ cellPoint i (p l) := by
  have hind : iIndepFun (fun (m : ℕ) (p : ℕ → ℝ × ℝ) => p m)
      (Measure.infinitePi fun _ : ℕ => unif) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => unif) (X := fun _ => id) (fun _ => measurable_id)
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply k).aemeasurable
    (measurable_pi_apply l).aemeasurable).1 (hind.indepFun hkl)
  rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => unif) k).map_eq,
    (measurePreserving_eval_infinitePi (fun _ : ℕ => unif) l).map_eq] at hmap
  set D : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {q | cellPoint i q.1 = cellPoint i q.2} with hD
  have hDm : MeasurableSet D := measurableSet_eq_fun
    ((measurable_cellPoint i).comp measurable_fst) ((measurable_cellPoint i).comp measurable_snd)
  have h0 : (unif.prod unif) D = 0 := by
    rw [Measure.prod_apply hDm]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x => ?_)
    have e : Prod.mk x ⁻¹' D = {y | cellPoint i y = cellPoint i x} := by
      ext y; exact eq_comm
    change unif (Prod.mk x ⁻¹' D) = 0
    rw [e]
    exact unif_fiber i _
  rw [← hmap, Measure.map_apply ((measurable_pi_apply k).prodMk (measurable_pi_apply l)) hDm] at h0
  exact measure_eq_zero_iff_ae_notMem.1 h0

lemma ae_injective (i : ℤ × ℤ) :
    ∀ᵐ c ∂cellLaw, Function.Injective fun k => cellPoint i (c.2 k) := by
  have h : ∀ᵐ p ∂(Measure.infinitePi fun _ : ℕ => unif),
      Function.Injective fun k => cellPoint i (p k) := by
    have : ∀ᵐ p ∂(Measure.infinitePi fun _ : ℕ => unif),
        ∀ k l : ℕ, k ≠ l → cellPoint i (p k) ≠ cellPoint i (p l) := by
      refine ae_all_iff.2 fun k => ae_all_iff.2 fun l => ?_
      by_cases hkl : k = l
      · exact ae_of_all _ fun _ h => (h hkl).elim
      · filter_upwards [ae_ne i hkl] with p hp _ using hp
    filter_upwards [this] with p hp k l e
    by_contra hkl
    exact hp k l hkl e
  exact (Measure.quasiMeasurePreserving_snd (μ := poissonMeasure 1)
    (ν := Measure.infinitePi fun _ : ℕ => unif)).ae h

lemma norm_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∏ i ∈ s, f i‖ ≤ 1 := by
  refine Finset.prod_induction f (fun z => ‖z‖ ≤ 1) (fun a b ha hb => ?_) (by simp) h
  rw [norm_mul]
  calc ‖a‖ * ‖b‖ ≤ 1 * 1 := mul_le_mul ha hb (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The product of `g` over the points of the square `i`. -/
noncomputable def cellProd (g : ℂ → ℂ) (i : ℤ × ℤ) (c : Cell) : ℂ :=
  ∏ k ∈ Finset.range c.1, g (cellPoint i (c.2 k))

lemma measurable_cellProd {g : ℂ → ℂ} (hg : Measurable g) (i : ℤ × ℤ) :
    Measurable (cellProd g i) := by
  refine measurable_from_prod_countable_right fun n => ?_
  change Measurable fun p : ℕ → ℝ × ℝ => ∏ k ∈ Finset.range n, g (cellPoint i (p k))
  exact Finset.measurable_prod _ fun k _ =>
    hg.comp ((measurable_cellPoint i).comp (measurable_pi_apply k))

lemma norm_cellProd_le {g : ℂ → ℂ} (hg1 : ∀ z, ‖g z‖ ≤ 1) (i : ℤ × ℤ) (c : Cell) :
    ‖cellProd g i c‖ ≤ 1 := by
  exact norm_prod_le_one _ _ fun _ _ => hg1 _

lemma integral_cellProd {g : ℂ → ℂ} (hg : Measurable g) (hg1 : ∀ z, ‖g z‖ ≤ 1) (i : ℤ × ℤ) :
    ∫ c, cellProd g i c ∂cellLaw = Complex.exp ((∫ x, g (cellPoint i x) ∂unif) - 1) := by
  set I := ∫ x, g (cellPoint i x) ∂unif with hI
  have hgi : Measurable fun x => g (cellPoint i x) := hg.comp (measurable_cellPoint i)
  have hint : Integrable (cellProd g i)
      ((poissonMeasure 1).prod (Measure.infinitePi fun _ : ℕ => unif)) :=
    Integrable.of_bound (measurable_cellProd hg i).aestronglyMeasurable 1
      (ae_of_all _ (norm_cellProd_le hg1 i))
  have hn : ∀ n : ℕ, ∫ p, cellProd g i (n, p) ∂(Measure.infinitePi fun _ : ℕ => unif) = I ^ n := by
    intro n
    set f : (Finset.range n → ℝ × ℝ) → ℂ := fun y => ∏ k, g (cellPoint i (y k)) with hf
    have hfm : Measurable f :=
      Finset.measurable_prod _ fun k _ => hgi.comp (measurable_pi_apply k)
    have e : ∀ p : ℕ → ℝ × ℝ, cellProd g i (n, p) = f ((Finset.range n).restrict p) := by
      intro p
      exact (Finset.prod_coe_sort (Finset.range n) fun k => g (cellPoint i (p k))).symm
    simp_rw [e]
    rw [integral_restrict_infinitePi (μ := fun _ : ℕ => unif) hfm.aestronglyMeasurable]
    rw [hf, integral_fintype_prod_eq_prod (fun (_ : Finset.range n) x => g (cellPoint i x))]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_range]
  rw [cellLaw, integral_prod _ hint]
  simp_rw [hn]
  rw [integral_poissonMeasure]
  have e : ∀ n : ℕ, (Real.exp (-((1 : ℝ≥0) : ℝ)) * ((1 : ℝ≥0) : ℝ) ^ n / (n)!) • I ^ n
      = Complex.exp (-1) * (I ^ n / (n)!) := by
    intro n
    rw [Complex.real_smul]
    push_cast
    rw [one_pow]
    ring
  simp_rw [e]
  rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp I).tsum_eq, ← Complex.exp_eq_exp_ℂ,
    ← Complex.exp_add]
  congr 1
  ring

lemma integral_prod_cellProd {g : ℂ → ℂ} (hg : Measurable g) (hg1 : ∀ z, ‖g z‖ ≤ 1)
    (F : Finset (ℤ × ℤ)) :
    ∫ a, ∏ i ∈ F, cellProd g i (a i) ∂configLaw =
      Complex.exp (∑ i ∈ F, ((∫ x, g (cellPoint i x) ∂unif) - 1)) := by
  set f : (F → Cell) → ℂ := fun y => ∏ i : F, cellProd g i (y i) with hf
  have hfm : Measurable f :=
    Finset.measurable_prod _ fun i _ => (measurable_cellProd hg _).comp (measurable_pi_apply i)
  have e : ∀ a : Config, ∏ i ∈ F, cellProd g i (a i) = f (F.restrict a) := by
    intro a
    exact (Finset.prod_coe_sort F fun i => cellProd g i (a i)).symm
  simp_rw [e]
  rw [configLaw, integral_restrict_infinitePi (μ := fun _ : ℤ × ℤ => cellLaw)
    hfm.aestronglyMeasurable]
  rw [hf, integral_fintype_prod_eq_prod (fun (i : F) c => cellProd g i c)]
  simp_rw [integral_cellProd hg hg1]
  rw [Complex.exp_sum]
  exact Finset.prod_coe_sort F fun i => Complex.exp ((∫ x, g (cellPoint i x) ∂unif) - 1)

section Law

variable {n : ℕ} (A : Fin n → Set ℂ) (t : Fin n → ℝ)

/-- The test function: `e ^ (i t_j)` on `A j` and `1` outside all the sets. -/
noncomputable def test (z : ℂ) : ℂ :=
  open Classical in
  ∏ j, if z ∈ A j then Complex.exp (t j * Complex.I) else 1

lemma measurable_test (hA : ∀ j, MeasurableSet (A j)) : Measurable (test A t) := by
  classical
  exact Finset.measurable_prod _ fun j _ => Measurable.ite (hA j) measurable_const measurable_const

lemma norm_test_le (z : ℂ) : ‖test A t z‖ ≤ 1 := by
  classical
  refine norm_prod_le_one _ _ fun j _ => ?_
  split
  · rw [Complex.norm_exp_ofReal_mul_I]
  · simp

lemma test_eq (hd : Pairwise (Function.onFun Disjoint A)) (z : ℂ) :
    test A t z = 1 + ∑ j, (A j).indicator (fun _ => Complex.exp (t j * Complex.I) - 1) z := by
  classical
  by_cases h : ∃ j, z ∈ A j
  · obtain ⟨j, hj⟩ := h
    have hne : ∀ l, l ≠ j → z ∉ A l := fun l hl hz => (hd hl).le_bot ⟨hz, hj⟩
    rw [test, Finset.prod_eq_single j (fun l _ hl => if_neg (hne l hl)) (by simp),
      Finset.sum_eq_single j (fun l _ hl => indicator_of_notMem (hne l hl) _) (by simp),
      if_pos hj, indicator_of_mem hj]
    ring
  · push Not at h
    rw [test, Finset.prod_eq_one (fun j _ => if_neg (h j)),
      Finset.sum_eq_zero (fun j _ => indicator_of_notMem (h j) _), add_zero]

lemma integral_test (hA : ∀ j, MeasurableSet (A j)) (hd : Pairwise (Function.onFun Disjoint A))
    (i : ℤ × ℤ) :
    (∫ x, test A t (cellPoint i x) ∂unif) - 1 =
      ∑ j, (volume.real (A j ∩ square i) : ℂ) * (Complex.exp (t j * Complex.I) - 1) := by
  have hfin : IsFiniteMeasure (volume.restrict (square i)) := by
    rw [← map_cellPoint]; infer_instance
  rw [← integral_map (measurable_cellPoint i).aemeasurable
    (measurable_test A t hA).aestronglyMeasurable, map_cellPoint]
  have hint : ∀ j, Integrable ((A j).indicator fun _ => Complex.exp (t j * Complex.I) - 1)
      (volume.restrict (square i)) := fun j => (integrable_const _).indicator (hA j)
  simp_rw [test_eq A t hd]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => hint j),
    integral_finsetSum _ fun j _ => hint j]
  have h1 : ∫ _ : ℂ, (1 : ℂ) ∂(volume.restrict (square i)) = 1 := by
    rw [← map_cellPoint, integral_const]
    have : IsProbabilityMeasure (unif.map (cellPoint i)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_cellPoint i).aemeasurable).2 inferInstance
    simp
  rw [h1, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const _ (hA j), measureReal_restrict_apply (hA j), Complex.real_smul]

lemma sum_volume_square {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    {F : Finset (ℤ × ℤ)} (hF : ∀ i p, cellPoint i p ∈ B → i ∈ F) :
    ∑ i ∈ F, volume.real (B ∩ square i) = volume.real B := by
  have hcover : B = ⋃ i ∈ F, B ∩ square i := by
    refine subset_antisymm (fun z hz => ?_) (iUnion₂_subset fun _ _ => inter_subset_left)
    have e : cellPoint (⌊z.re⌋, ⌊z.im⌋) (z.re, z.im) = z := by
      apply Complex.ext
      · exact Int.floor_add_fract z.re
      · exact Int.floor_add_fract z.im
    have hi := hF (⌊z.re⌋, ⌊z.im⌋) (z.re, z.im) (by rw [e]; exact hz)
    exact mem_iUnion₂.2 ⟨_, hi, hz, rfl, rfl⟩
  conv_rhs => rw [hcover]
  refine (measureReal_biUnion_finset (fun i _ j _ hij => ?_)
    (fun i _ => hB.inter (measurableSet_square i))
    (fun i _ => (measure_mono inter_subset_left |>.trans_lt hBb.measure_lt_top).ne)).symm
  refine Set.disjoint_left.2 fun z hi hj => hij ?_
  exact Prod.ext (hi.2.1.symm.trans hj.2.1) (hi.2.2.symm.trans hj.2.2)

/-- The joint characteristic function of the numbers of points. -/
lemma integral_exp_counts (hA : ∀ j, MeasurableSet (A j)) (hAb : ∀ j, Bornology.IsBounded (A j))
    (hd : Pairwise (Function.onFun Disjoint A)) :
    ∫ a, ∏ j, Complex.exp (t j * Complex.I) ^ (points a ∩ A j).ncard ∂configLaw =
      ∏ j, Complex.exp ((volume.real (A j) : ℂ) * (Complex.exp (t j * Complex.I) - 1)) := by
  classical
  choose F hF using fun j => exists_squares (hAb j)
  set G := Finset.univ.biUnion F with hG
  have hFG : ∀ j i p, cellPoint i p ∈ A j → i ∈ G := fun j i p h =>
    Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hF j i p h⟩
  have hae : ∀ᵐ a ∂configLaw, ∀ i, Function.Injective fun k => cellPoint i ((a i).2 k) := by
    refine ae_all_iff.2 fun i => ?_
    exact (measurePreserving_eval_infinitePi (fun _ : ℤ × ℤ => cellLaw) i).quasiMeasurePreserving.ae
      (ae_injective i)
  have e : (fun a => ∏ j, Complex.exp (t j * Complex.I) ^ (points a ∩ A j).ncard)
      =ᵐ[configLaw] fun a => ∏ i ∈ G, cellProd (test A t) i (a i) := by
    filter_upwards [hae] with a ha
    have hc : ∀ j i, (cellFin (A j) i (a i)).card =
        ((Finset.range (a i).1).filter fun k => cellPoint i ((a i).2 k) ∈ A j).card := by
      intro j i
      rw [cellFin, Finset.filter_image, Finset.card_image_of_injective _ (ha i)]
    have hp : ∀ i, cellProd (test A t) i (a i) =
        ∏ j, Complex.exp (t j * Complex.I) ^ (cellFin (A j) i (a i)).card := by
      intro i
      unfold cellProd test
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hc, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    simp_rw [hp]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [ncard_eq_sum (hFG j), Finset.prod_pow_eq_pow_sum]
  rw [integral_congr_ae e,
    integral_prod_cellProd (measurable_test A t hA) (norm_test_le A t), ← Complex.exp_sum]
  congr 1
  simp_rw [integral_test A t hA hd]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_volume_square (hA j) (hAb j) (hFG j)]

end Law

lemma measurable_ncard {A : Set ℂ} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    Measurable fun a => (points a ∩ A).ncard := by
  obtain ⟨F, hF⟩ := exists_squares hAb
  simp_rw [ncard_eq_sum hF]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_card_cellFin hA i).comp (measurable_pi_apply i)

lemma law_points (n : ℕ) (A : Fin n → Set ℂ) (hA : ∀ j, MeasurableSet (A j))
    (hAb : ∀ j, Bornology.IsBounded (A j)) (hd : Pairwise (Function.onFun Disjoint A))
    (k : Fin n → ℕ) :
    configLaw {a | ∀ j, (points a ∩ A j).ncard = k j} =
      ∏ j, poissonMeasure (volume.real (A j)).toNNReal {k j} := by
  set Y : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) :=
    fun m => WithLp.toLp 2 fun j => (m j : ℝ) with hY
  set N : Config → Fin n → ℕ := fun a j => (points a ∩ A j).ncard with hN
  set ν : Measure (Fin n → ℕ) :=
    Measure.pi fun j => poissonMeasure (volume.real (A j)).toNNReal with hν
  have hNm : Measurable N := Measurable.of_eval fun j => measurable_ncard (hA j) (hAb j)
  have hYm : Measurable Y := measurable_of_countable _
  have hYi : Function.Injective Y := by
    intro x y h
    funext j
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v j) h
    simpa [Y] using this
  have hcf : ∀ (t : EuclideanSpace ℝ (Fin n)) (m : Fin n → ℕ),
      Complex.exp ((inner ℝ (Y m) t : ℝ) * Complex.I) =
        ∏ j, Complex.exp (t j * Complex.I) ^ (m j) := by
    intro t m
    rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Complex.exp_natCast_mul]
    congr 1
    simp only [Y, RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  have hmap : configLaw.map (Y ∘ N) = ν.map Y := by
    apply Measure.ext_of_charFun
    funext t
    have hexp : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
        Complex.exp ((inner ℝ x t : ℝ) * Complex.I) := by fun_prop
    rw [charFun_apply, charFun_apply,
      integral_map (hYm.comp hNm).aemeasurable hexp.aestronglyMeasurable,
      integral_map hYm.aemeasurable hexp.aestronglyMeasurable]
    simp only [Function.comp_apply, hcf]
    rw [hN, integral_exp_counts A (fun j => t j) hA hAb hd, hν,
      integral_fintype_prod_eq_prod (fun (j : Fin n) (m : ℕ) => Complex.exp (t j * Complex.I) ^ m)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [integral_poissonMeasure]
    set r : ℝ := volume.real (A j) with hr
    have hr0 : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ measureReal_nonneg
    set z := Complex.exp (t j * Complex.I)
    have e : ∀ m : ℕ, (Real.exp (-(r.toNNReal : ℝ)) * (r.toNNReal : ℝ) ^ m / (m)!) • z ^ m
        = Complex.exp (-r) * (((r : ℂ) * z) ^ m / (m)!) := by
      intro m
      rw [Complex.real_smul, hr0, mul_pow]
      push_cast
      ring
    simp_rw [e]
    rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * z)).tsum_eq,
      ← Complex.exp_eq_exp_ℂ, ← Complex.exp_add]
    congr 1
    ring
  have h1 : configLaw {a | ∀ j, (points a ∩ A j).ncard = k j} = configLaw.map (Y ∘ N) {Y k} := by
    rw [Measure.map_apply (hYm.comp hNm) (measurableSet_singleton _)]
    congr 1
    ext a
    change (∀ j, N a j = k j) ↔ Y (N a) = Y k
    exact ⟨fun h => congrArg Y (funext h), fun h j => congrFun (hYi h) j⟩
  have h2 : ν.map Y {Y k} = ν {k} := by
    rw [Measure.map_apply hYm (measurableSet_singleton _)]
    congr 1
    ext m
    exact hYi.eq_iff
  rw [h1, hmap, h2, hν, Measure.pi_singleton]

theorem isPoisson : IsPoissonProcess configLaw points where
  locallyFinite a R := by
    obtain ⟨F, hF⟩ := exists_squares (A := Metric.closedBall (0 : ℂ) R) Metric.isBounded_closedBall
    rw [inter_eq_biUnion hF]
    exact Finset.finite_toSet _
  measurable_count _ hA hAb := measurable_ncard hA hAb
  law n A hA hAb hd k := by
    rw [law_points n A hA hAb hd k]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [poissonMeasure_singleton, Real.coe_toNNReal _ measureReal_nonneg]
    rfl

end PoissonConstruction
end ProximityRoutesKPZ
