/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Geometry
public import ProximityRoutesKPZ.Routes

/-!
# The route length is a random variable

For a random set of points with finitely many points in every disc and measurable numbers of points,
a statement `∃ w ∈ ω a, (a, w) ∈ G` with measurable `G` defines an event. It follows that adjacency
in every network covered, routes, and the length of shortest routes are measurable.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal ComplexConjugate

namespace ProximityRoutesKPZ
namespace Meas

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {ω : Ω → Set ℂ}

/-- A random set of points which is finite in every disc and whose counts are measurable. -/
structure RandomPoints (ω : Ω → Set ℂ) : Prop where
  locFin : ∀ (a : Ω) (R : ℝ), (ω a ∩ closedBall 0 R).Finite
  count : ∀ A : Set ℂ, MeasurableSet A → Bornology.IsBounded A →
    Measurable fun a => (ω a ∩ A).ncard

lemma RandomPoints.countable (h : RandomPoints ω) (a : Ω) : (ω a).Countable := by
  have e : ω a = ⋃ n : ℕ, ω a ∩ closedBall (0 : ℂ) n := by
    rw [← inter_iUnion, iUnion_closedBall_nat, inter_univ]
  rw [e]
  exact countable_iUnion fun n => (h.locFin a n).countable

/-- **Existential statements about the points are events.** -/
lemma RandomPoints.meas_exists (h : RandomPoints ω) {α : Type*} [MeasurableSpace α] {f : α → Ω}
    (hf : Measurable f) {G : Set (α × ℂ)} (hG : MeasurableSet G) :
    MeasurableSet {p | ∃ w ∈ ω (f p), (p, w) ∈ G} := by
  classical
  -- the points in the annulus `n`, kept only when there are `k` of them
  set An : ℕ → Set ℂ := fun n => closedBall 0 n \ ⋃ j < n, closedBall 0 (j : ℝ) with hAn
  have hAm : ∀ n, MeasurableSet (An n) := fun n => measurableSet_closedBall.diff
    (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => measurableSet_closedBall)
  have hAb : ∀ n, Bornology.IsBounded (An n) := fun n => isBounded_closedBall.subset sdiff_subset
  have hfin : ∀ (a : Ω) n, (ω a ∩ An n).Finite := fun a n =>
    (h.locFin a n).subset (inter_subset_inter_right _ sdiff_subset)
  set μ : ℕ → ℕ → α → Measure ℂ := fun n k p =>
    if (ω (f p) ∩ An n).ncard = k then Measure.count.restrict (ω (f p) ∩ An n) else 0 with hμ
  have hcount : ∀ (a : Ω) n (B : Set ℂ), MeasurableSet B →
      Measure.count.restrict (ω a ∩ An n) B = ((ω a ∩ (B ∩ An n)).ncard : ℝ≥0∞) := by
    intro a n B hB
    have e : B ∩ (ω a ∩ An n) = ω a ∩ (B ∩ An n) := by
      ext; simp only [mem_inter_iff]; tauto
    have hf' : (ω a ∩ (B ∩ An n)).Finite :=
      (hfin a n).subset (inter_subset_inter_right _ inter_subset_right)
    rw [Measure.restrict_apply hB, e, Measure.count_apply_finite _ hf',
      ncard_eq_toFinset_card _ hf']
  have hμm : ∀ n k, Measurable (μ n k) := by
    intro n k
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have e : (fun p => μ n k p B) = fun p => if (ω (f p) ∩ An n).ncard = k
        then ((ω (f p) ∩ (B ∩ An n)).ncard : ℝ≥0∞) else 0 := by
      funext p
      simp only [hμ]
      split_ifs
      · exact hcount _ _ _ hB
      · rfl
    rw [e]
    refine Measurable.ite ?_ ?_ measurable_const
    · exact ((h.count _ (hAm n) (hAb n)).comp hf) (measurableSet_singleton k)
    · exact (measurable_of_countable (fun j : ℕ => (j : ℝ≥0∞))).comp
        ((h.count _ (hB.inter (hAm n)) ((hAb n).subset inter_subset_right)).comp hf)
  set κ : ℕ × ℕ → Kernel α ℂ := fun q => ⟨μ q.1 q.2, hμm q.1 q.2⟩ with hκ
  have : ∀ q, IsFiniteKernel (κ q) := by
    intro q
    refine ⟨⟨(q.2 : ℝ≥0∞), ENNReal.natCast_lt_top _, fun p => ?_⟩⟩
    change μ q.1 q.2 p univ ≤ _
    simp only [hμ]
    split_ifs with hk
    · rw [hcount _ _ _ MeasurableSet.univ, univ_inter, hk]
    · simp
  set K : Kernel α ℂ := Kernel.sum κ with hK
  have key : ∀ p, K p (Prod.mk p ⁻¹' G) ≠ 0 ↔ ∃ w ∈ ω (f p), (p, w) ∈ G := by
    intro p
    have hGp : MeasurableSet (Prod.mk p ⁻¹' G) := measurable_prodMk_left hG
    rw [hK, Kernel.sum_apply' _ _ hGp, Ne, ENNReal.tsum_eq_zero, not_forall]
    constructor
    · rintro ⟨⟨n, k⟩, hq⟩
      change ¬ μ n k p (Prod.mk p ⁻¹' G) = 0 at hq
      simp only [hμ] at hq
      split_ifs at hq with hk
      · rw [hcount _ _ _ hGp, Nat.cast_eq_zero] at hq
        obtain ⟨w, hw, hwG, -⟩ := nonempty_of_ncard_ne_zero hq
        exact ⟨w, hw, hwG⟩
      · exact (hq (by simp)).elim
    · rintro ⟨w, hw, hwG⟩
      have hex : ∃ n : ℕ, w ∈ closedBall (0 : ℂ) n := by
        obtain ⟨n, hn⟩ := exists_nat_ge ‖w‖
        exact ⟨n, mem_closedBall_zero_iff.2 hn⟩
      set n := Nat.find hex with hn
      have hwA : w ∈ An n := by
        refine ⟨Nat.find_spec hex, fun hc => ?_⟩
        obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.1 hc
        exact Nat.find_min hex hj hwj
      refine ⟨(n, (ω (f p) ∩ An n).ncard), ?_⟩
      change ¬ μ n _ p (Prod.mk p ⁻¹' G) = 0
      simp only [hμ, if_true]
      rw [hcount _ _ _ hGp, Nat.cast_eq_zero]
      exact ncard_ne_zero_of_mem (show w ∈ ω (f p) ∩ (Prod.mk p ⁻¹' G ∩ An n) from
        ⟨hw, hwG, hwA⟩) ((hfin (f p) n).subset (inter_subset_inter_right _ inter_subset_right))
  have e : {p | ∃ w ∈ ω (f p), (p, w) ∈ G} = {p | K p (Prod.mk p ⁻¹' G) ≠ 0} := by
    ext p
    exact (key p).symm
  rw [e]
  exact (Kernel.measurable_kernel_prodMk_left hG (measurableSet_singleton (0 : ℝ≥0∞)).compl)

variable {F : Set ℂ}

/-- The same with finitely many added points. -/
lemma RandomPoints.meas_existsV (h : RandomPoints ω) (hF : F.Finite) {α : Type*}
    [MeasurableSpace α] {f : α → Ω} (hf : Measurable f) {G : Set (α × ℂ)} (hG : MeasurableSet G) :
    MeasurableSet {p | ∃ w ∈ ω (f p) ∪ F, (p, w) ∈ G} := by
  have e : {p | ∃ w ∈ ω (f p) ∪ F, (p, w) ∈ G}
      = {p | ∃ w ∈ ω (f p), (p, w) ∈ G} ∪ ⋃ w ∈ F, (fun p => (p, w)) ⁻¹' G := by
    ext p
    simp only [mem_setOf_eq, mem_union, mem_iUnion, mem_preimage, exists_prop, or_and_right,
      exists_or]
  rw [e]
  exact (h.meas_exists hf hG).union (MeasurableSet.biUnion hF.countable
    fun w _ => measurable_prodMk_right hG)

lemma RandomPoints.meas_forallV (h : RandomPoints ω) (hF : F.Finite) {α : Type*}
    [MeasurableSpace α] {f : α → Ω} (hf : Measurable f) {G : Set (α × ℂ)} (hG : MeasurableSet G) :
    MeasurableSet {p | ∀ w ∈ ω (f p) ∪ F, (p, w) ∈ G} := by
  have e : {p | ∀ w ∈ ω (f p) ∪ F, (p, w) ∈ G} = {p | ∃ w ∈ ω (f p) ∪ F, (p, w) ∈ Gᶜ}ᶜ := by
    ext p
    simp only [mem_setOf_eq, mem_compl_iff, not_exists, not_and, not_not]
  rw [e]
  exact (h.meas_existsV hF hf hG.compl).compl

/-- Existential statements about finitely many points are events. -/
lemma RandomPoints.meas_tuple (h : RandomPoints ω) (hF : F.Finite) (k : ℕ) :
    ∀ {α : Type u} [MeasurableSpace α] {f : α → Ω}, Measurable f →
      ∀ {G : Set (α × (Fin k → ℂ))}, MeasurableSet G →
        MeasurableSet {p | ∃ x : Fin k → ℂ, (∀ i, x i ∈ ω (f p) ∪ F) ∧ (p, x) ∈ G} := by
  induction k with
  | zero =>
    intro α _ f _ G hG
    have e : {p | ∃ x : Fin 0 → ℂ, (∀ i, x i ∈ ω (f p) ∪ F) ∧ (p, x) ∈ G}
        = (fun p => (p, (Fin.elim0 : Fin 0 → ℂ))) ⁻¹' G := by
      ext p
      constructor
      · rintro ⟨x, -, hx⟩
        have : x = Fin.elim0 := funext fun i => i.elim0
        rwa [this] at hx
      · exact fun hp => ⟨_, fun i => i.elim0, hp⟩
    rw [e]
    exact measurable_prodMk_right hG
  | succ k ih =>
    intro α _ f hf G hG
    set G' : Set ((α × ℂ) × (Fin k → ℂ)) := {q | (q.1.1, Fin.cons q.1.2 q.2) ∈ G} with hG'
    have hG'm : MeasurableSet G' := by
      refine hG.preimage ((measurable_fst.comp measurable_fst).prodMk
        (Measurable.of_eval fun i => ?_))
      induction i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        exact measurable_snd.comp measurable_fst
      | succ i =>
        simp only [Fin.cons_succ]
        exact (measurable_pi_apply i).comp measurable_snd
    have h1 := ih (α := α × ℂ) (f := fun q => f q.1) (hf.comp measurable_fst) hG'm
    have h2 := h.meas_existsV hF hf h1
    have e : {p | ∃ x : Fin (k + 1) → ℂ, (∀ i, x i ∈ ω (f p) ∪ F) ∧ (p, x) ∈ G}
        = {p | ∃ w ∈ ω (f p) ∪ F, (p, w) ∈ {q : α × ℂ |
            ∃ x : Fin k → ℂ, (∀ i, x i ∈ ω (f q.1) ∪ F) ∧ (q, x) ∈ G'}} := by
      ext p
      constructor
      · rintro ⟨x, hx, hxG⟩
        refine ⟨x 0, hx 0, Fin.tail x, fun i => hx i.succ, ?_⟩
        change (p, Fin.cons (x 0) (Fin.tail x)) ∈ G
        rwa [Fin.cons_self_tail]
      · rintro ⟨w, hw, x, hx, hxG⟩
        refine ⟨Fin.cons w x, fun i => ?_, hxG⟩
        induction i using Fin.cases with
        | zero => simpa using hw
        | succ i => simpa using hx i
    rw [e]
    exact h2

/-! ### Adjacency -/

lemma meas_template_adj (h : RandomPoints ω) (hF : F.Finite) {S : Set ℂ} (hS : IsOpen S)
    {α : Type*} [MeasurableSpace α] {f : α → Ω} (hf : Measurable f) {u v : α → ℂ}
    (hu : Measurable u) (hv : Measurable v) :
    MeasurableSet {p | templateAdj S (ω (f p) ∪ F) (u p) (v p)} := by
  set G : Set (α × ℂ) := {q | (q.2 - (u q.1 + v q.1) / 2) / ((v q.1 - u q.1) / 2) ∉ S} with hG
  have hGm : MeasurableSet G := by
    have hm : Measurable fun q : α × ℂ =>
        (q.2 - (u q.1 + v q.1) / 2) / ((v q.1 - u q.1) / 2) :=
      (measurable_snd.sub (((hu.comp measurable_fst).add (hv.comp measurable_fst)).div_const 2)).div
        (((hv.comp measurable_fst).sub (hu.comp measurable_fst)).div_const 2)
    exact (hS.measurableSet.preimage hm).compl
  have e : {p | templateAdj S (ω (f p) ∪ F) (u p) (v p)}
      = {p | u p = v p}ᶜ ∩ {p | ∀ w ∈ ω (f p) ∪ F, (p, w) ∈ G} := by
    ext p
    change (u p ≠ v p ∧ Disjoint (region S (u p) (v p)) (ω (f p) ∪ F)) ↔
      (u p ≠ v p ∧ ∀ w ∈ ω (f p) ∪ F, (p, w) ∈ G)
    refine and_congr_right fun hne => ?_
    have hd : (v p - u p) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.2 hne.symm) two_ne_zero
    rw [Set.disjoint_right]
    refine forall₂_congr fun w _ => not_congr ?_
    constructor
    · rintro ⟨z, hz, rfl⟩
      have : ((u p + v p) / 2 + (v p - u p) / 2 * z - (u p + v p) / 2) / ((v p - u p) / 2) = z := by
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hd]
      rwa [this]
    · intro hz
      refine ⟨_, hz, ?_⟩
      dsimp only
      rw [mul_div_cancel₀ _ hd, add_sub_cancel]
  rw [e]
  exact (measurableSet_eq_fun hu hv).compl.inter (h.meas_forallV hF hf hGm)

/-- The centre at parameter `t` on the perpendicular bisector. -/
noncomputable def centre (u v : ℂ) (t : ℝ) : ℂ := (u + v) / 2 + (t : ℂ) * (Complex.I * (v - u))

/-- The parameters whose disc through `u` and `v` does not hold `w`. -/
def allowed (u v w : ℂ) : Set ℝ :=
  {t | Complex.normSq (centre u v t - u) ≤ Complex.normSq (centre u v t - w)}

lemma dist_centre (u v : ℂ) (t : ℝ) : dist (centre u v t) u = dist (centre u v t) v := by
  rw [dist_eq_norm, dist_eq_norm]
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [centre, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

lemma exists_centre {u v o : ℂ} (huv : u ≠ v) (ho : dist o u = dist o v) :
    ∃ t : ℝ, o = centre u v t := by
  set p : ℂ := Complex.I * (v - u) with hp
  have hp0 : p ≠ 0 := mul_ne_zero Complex.I_ne_zero (sub_ne_zero.2 huv.symm)
  set z := (o - (u + v) / 2) / p with hz
  have hoz : o = (u + v) / 2 + z * p := by
    rw [hz, div_mul_cancel₀ _ hp0, add_sub_cancel]
  have him : z.im = 0 := by
    have h2 : Complex.normSq (o - u) = Complex.normSq (o - v) := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← dist_eq_norm, ← dist_eq_norm, ho]
    have e : Complex.normSq (o - u) - Complex.normSq (o - v)
        = -(2 * z.im * Complex.normSq (v - u)) := by
      rw [hoz]
      simp only [hp, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im]
      ring
    rw [h2, sub_self] at e
    have h3 : Complex.normSq (v - u) ≠ 0 :=
      (Complex.normSq_pos.2 (sub_ne_zero.2 huv.symm)).ne'
    have h4 : z.im * Complex.normSq (v - u) = 0 := by linarith
    exact (mul_eq_zero.1 h4).resolve_right h3
  refine ⟨z.re, ?_⟩
  have : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
  rw [centre, this]
  exact hoz

lemma convex_allowed (u v w : ℂ) : Convex ℝ (allowed u v w) := by
  set p : ℂ := Complex.I * (v - u) with hp
  set β : ℝ := 2 * (p.re * (w.re - u.re) + p.im * (w.im - u.im)) with hβ
  set γ : ℝ := Complex.normSq ((u + v) / 2 - w) - Complex.normSq ((u + v) / 2 - u) with hγ
  have e : allowed u v w = {t | β * t ≤ γ} := by
    ext t
    have key : Complex.normSq (centre u v t - w) - Complex.normSq (centre u v t - u)
        = γ - β * t := by
      simp only [centre, ← hp, hγ, hβ, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    change _ ≤ _ ↔ β * t ≤ γ
    constructor <;> intro h <;> linarith
  rw [e]
  exact convex_halfSpace_le (IsLinearMap.mk (fun x y => mul_add β x y)
    fun c x => by simp only [smul_eq_mul]; ring) γ

lemma continuous_centre : Continuous fun q : ℂ × ℂ × ℝ => centre q.1 q.2.1 q.2.2 := by
  unfold centre
  fun_prop

lemma isClosed_allowed (u v w : ℂ) : IsClosed (allowed u v w) := by
  refine isClosed_le ?_ ?_ <;> unfold centre <;> fun_prop

/-- Some allowed parameter in `[-n, n]` for two points at once is a closed condition. -/
lemma isClosed_pair (n : ℕ) : IsClosed {q : (ℂ × ℂ) × (ℂ × ℂ) |
    ∃ t ∈ Icc (-(n : ℝ)) n, t ∈ allowed q.1.1 q.1.2 q.2.1 ∧ t ∈ allowed q.1.1 q.1.2 q.2.2} := by
  set I := Icc (-(n : ℝ)) n with hI
  have : CompactSpace I := isCompact_iff_compactSpace.1 isCompact_Icc
  set Z : Set (((ℂ × ℂ) × (ℂ × ℂ)) × I) := {z |
    (z.2 : ℝ) ∈ allowed z.1.1.1 z.1.1.2 z.1.2.1 ∧
      (z.2 : ℝ) ∈ allowed z.1.1.1 z.1.1.2 z.1.2.2} with hZ
  have hZc : IsClosed Z := by
    refine IsClosed.inter (isClosed_le ?_ ?_) (isClosed_le ?_ ?_) <;> unfold centre <;> fun_prop
  have e : {q : (ℂ × ℂ) × (ℂ × ℂ) | ∃ t ∈ I, t ∈ allowed q.1.1 q.1.2 q.2.1 ∧
      t ∈ allowed q.1.1 q.1.2 q.2.2} = Prod.fst '' Z := by
    ext q
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨(q, ⟨t, ht⟩), h, rfl⟩
    · rintro ⟨⟨q', t⟩, h, rfl⟩
      exact ⟨t.1, t.2, h⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ hZc

/-- **Helly.** A disc through `u` and `v` without points exists when the parameters allowed by any
two points meet, inside a common bounded interval. -/
lemma delaunay_iff {V : Set ℂ} {u v : ℂ} (huv : u ≠ v) (hV : V.Nonempty) :
    delaunayAdj V u v ↔ ∃ n : ℕ, ∀ w ∈ V, ∀ w' ∈ V,
      ∃ t ∈ Icc (-(n : ℝ)) n, t ∈ allowed u v w ∧ t ∈ allowed u v w' := by
  have disc : ∀ t : ℝ, Disjoint (ball (centre u v t) (dist (centre u v t) u)) V ↔
      ∀ w ∈ V, t ∈ allowed u v w := by
    intro t
    rw [Set.disjoint_right]
    refine forall₂_congr fun w _ => ?_
    change ¬ dist w (centre u v t) < dist (centre u v t) u ↔ _ ≤ _
    rw [not_lt, dist_comm w, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      ← dist_eq_norm, ← dist_eq_norm, pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero]
  constructor
  · rintro ⟨-, o, ρ, h1, h2, h3⟩
    obtain ⟨t, rfl⟩ := exists_centre huv (h1.trans h2.symm)
    subst h1
    obtain ⟨n, hn⟩ := exists_nat_ge |t|
    have ht := (disc t).1 h3
    exact ⟨n, fun w hw w' hw' => ⟨t, abs_le.1 hn, ht w hw, ht w' hw'⟩⟩
  · rintro ⟨n, hn⟩
    set G : V → Set ℝ := fun w => allowed u v w ∩ Icc (-(n : ℝ)) n with hG
    have hne : (⋂ w, G w).Nonempty := by
      refine Convex.helly_theorem_compact' (𝕜 := ℝ) (F := G)
        (fun w => (convex_allowed _ _ _).inter (convex_Icc _ _))
        (fun w => isCompact_Icc.inter_left (isClosed_allowed _ _ _)) fun I hI => ?_
      have pair : ∀ w w' : V, I ⊆ {w, w'} → (⋂ i ∈ I, G i).Nonempty := by
        intro w w' hsub
        obtain ⟨t, ht, h1, h2⟩ := hn w.1 w.2 w'.1 w'.2
        refine ⟨t, mem_iInter₂.2 fun i hi => ?_⟩
        have := hsub hi
        rw [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact ⟨h1, ht⟩
        · exact ⟨h2, ht⟩
      rw [Module.finrank_self] at hI
      obtain ⟨w0, hw0⟩ := hV
      interval_cases hc : I.card
      · rw [Finset.card_eq_zero] at hc
        exact pair ⟨w0, hw0⟩ ⟨w0, hw0⟩ (by simp [hc])
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
        exact pair a a (by simp [ha])
      · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.1 hc
        exact pair a b (by rw [hab])
    obtain ⟨t, ht⟩ := hne
    rw [mem_iInter] at ht
    exact ⟨huv, centre u v t, _, rfl, (dist_centre u v t).symm,
      (disc t).2 fun w hw => (ht ⟨w, hw⟩).1⟩

lemma meas_delaunay_adj (h : RandomPoints ω) (hF : F.Finite) {α : Type*} [MeasurableSpace α]
    {f : α → Ω} (hf : Measurable f) {u v : α → ℂ} (hu : Measurable u) (hv : Measurable v) :
    MeasurableSet {p | delaunayAdj (ω (f p) ∪ F) (u p) (v p)} := by
  set Q : ℕ → Set (α × ℂ × ℂ) := fun n => {q | ∃ t ∈ Icc (-(n : ℝ)) n,
    t ∈ allowed (u q.1) (v q.1) q.2.1 ∧ t ∈ allowed (u q.1) (v q.1) q.2.2} with hQ
  have hQm : ∀ n, MeasurableSet (Q n) := by
    intro n
    exact (isClosed_pair n).measurableSet.preimage (f := fun q : α × ℂ × ℂ =>
      ((u q.1, v q.1), (q.2.1, q.2.2)))
      (((hu.comp measurable_fst).prodMk (hv.comp measurable_fst)).prodMk measurable_snd)
  -- all pairs of points
  have all : ∀ n, MeasurableSet {p | ∀ w ∈ ω (f p) ∪ F, ∀ w' ∈ ω (f p) ∪ F, (p, w, w') ∈ Q n} := by
    intro n
    set Q' : Set ((α × ℂ) × ℂ) := {z | (z.1.1, z.1.2, z.2) ∈ Q n} with hQ'
    have hQ'm : MeasurableSet Q' := (hQm n).preimage
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have h1 := h.meas_forallV hF (f := fun q : α × ℂ => f q.1) (hf.comp measurable_fst) hQ'm
    exact h.meas_forallV hF hf h1
  have nonempty : MeasurableSet {p | (ω (f p) ∪ F).Nonempty} := by
    have := h.meas_existsV hF hf (G := (univ : Set (α × ℂ))) MeasurableSet.univ
    simpa only [mem_univ, and_true, Set.Nonempty] using this
  have e : {p | delaunayAdj (ω (f p) ∪ F) (u p) (v p)}
      = {p | u p = v p}ᶜ ∩ ({p | (ω (f p) ∪ F).Nonempty}ᶜ ∪
        ⋃ n, {p | ∀ w ∈ ω (f p) ∪ F, ∀ w' ∈ ω (f p) ∪ F, (p, w, w') ∈ Q n}) := by
    ext p
    simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff, mem_union, mem_iUnion]
    by_cases huv : u p = v p
    · exact ⟨fun h => (h.1 huv).elim, fun h => (h.1 huv).elim⟩
    by_cases hne : (ω (f p) ∪ F).Nonempty
    · rw [delaunay_iff huv hne]
      exact ⟨fun h => ⟨huv, Or.inr h⟩, fun h => h.2.resolve_left fun h' => h' hne⟩
    · refine ⟨fun _ => ⟨huv, Or.inl hne⟩, fun _ => ?_⟩
      have e0 : ω (f p) ∪ F = ∅ := not_nonempty_iff_eq_empty.1 hne
      refine ⟨huv, centre (u p) (v p) 0, _, rfl, (dist_centre _ _ _).symm, ?_⟩
      rw [e0]
      exact disjoint_empty _
  rw [e]
  exact (measurableSet_eq_fun hu hv).compl.inter
    (nonempty.compl.union (MeasurableSet.iUnion all))

/-- Adjacency is measurable in every network covered. -/
lemma meas_adj (h : RandomPoints ω) (hF : F.Finite) {E : Set ℂ → ℂ → ℂ → Prop}
    (hE : IsNetworkRule E) {α : Type*} [MeasurableSpace α] {f : α → Ω} (hf : Measurable f)
    {u v : α → ℂ} (hu : Measurable u) (hv : Measurable v) :
    MeasurableSet {p | E (ω (f p) ∪ F) (u p) (v p)} := by
  rcases hE with ⟨S, hS, rfl⟩ | rfl
  · exact meas_template_adj h hF hS.isOpen hf hu hv
  · exact meas_delaunay_adj h hF hf hu hv

/-! ### Routes -/

lemma meas_pathLength : ∀ k : ℕ, Measurable fun x : Fin k → ℂ => pathLength (List.ofFn x)
  | 0 => by simp [pathLength]
  | 1 => by simp [pathLength]
  | k + 2 => by
    have e : (fun x : Fin (k + 2) → ℂ => pathLength (List.ofFn x))
        = fun x => dist (x 0) (x 1) + pathLength (List.ofFn fun i : Fin (k + 1) => x i.succ) := by
      funext x
      rw [List.ofFn_succ, List.ofFn_succ]
      rfl
    rw [e]
    exact ((measurable_pi_apply 0).dist (measurable_pi_apply 1)).add
      ((meas_pathLength (k + 1)).comp (Measurable.of_eval fun i => measurable_pi_apply i.succ))

/-- The events that some route exists, and that some route shorter than `b` exists. -/
theorem measurableSet_route (h : RandomPoints ω) {E : Set ℂ → ℂ → ℂ → Prop}
    (hE : IsNetworkRule E) (y z : ℂ) :
    (∀ b : ℝ, MeasurableSet {a | ∃ l,
        Connects E (ω a) (nearest (ω a) y) (nearest (ω a) z) l ∧ pathLength l < b}) ∧
      MeasurableSet {a | ∃ l, Connects E (ω a) (nearest (ω a) y) (nearest (ω a) z) l} := by
  classical
  have hF : (∅ : Set ℂ).Finite := finite_empty
  -- the events that some route of `k + 1` points exists, shorter than `b`
  have ev : ∀ (k : ℕ) (B : Set (Fin (k + 1) → ℂ)), MeasurableSet B →
      MeasurableSet {a | ∃ x : Fin (k + 1) → ℂ, (∀ i, x i ∈ ω a) ∧
        Connects E (ω a) (nearest (ω a) y) (nearest (ω a) z) (List.ofFn x) ∧ x ∈ B} := by
    intro k B hB
    have near : ∀ (i : Fin (k + 1)) (c : ℂ), MeasurableSet {q : Ω × (Fin (k + 1) → ℂ) |
        ∀ w ∈ ω q.1 ∪ ∅, dist c (q.2 i) ≤ dist c w} := by
      intro i c
      refine h.meas_forallV hF (f := fun q : Ω × (Fin (k + 1) → ℂ) => q.1) measurable_fst
        (G := {z | dist c (z.1.2 i) ≤ dist c z.2}) (measurableSet_le ?_ ?_)
      · exact measurable_const.dist
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
      · exact measurable_const.dist measurable_snd
    set G : Set (Ω × (Fin (k + 1) → ℂ)) :=
      (⋂ i : Fin k, {q | E (ω q.1 ∪ ∅) (q.2 i.castSucc) (q.2 i.succ)}) ∩
      {q | ∀ w ∈ ω q.1 ∪ ∅, dist y (q.2 0) ≤ dist y w} ∩
      {q | ∀ w ∈ ω q.1 ∪ ∅, dist z (q.2 (Fin.last k)) ≤ dist z w} ∩ (Prod.snd ⁻¹' B) with hG
    have hGm : MeasurableSet G := by
      refine (((MeasurableSet.iInter fun i => ?_).inter (near 0 y)).inter
        (near (Fin.last k) z)).inter (hB.preimage measurable_snd)
      exact meas_adj h hF hE (f := fun q : Ω × (Fin (k + 1) → ℂ) => q.1) measurable_fst
        ((measurable_pi_apply _).comp measurable_snd)
        ((measurable_pi_apply _).comp measurable_snd)
    have := h.meas_tuple hF (k + 1) (f := fun a : Ω => a) measurable_id hGm
    have e : {a | ∃ x : Fin (k + 1) → ℂ, (∀ i, x i ∈ ω a) ∧
        Connects E (ω a) (nearest (ω a) y) (nearest (ω a) z) (List.ofFn x) ∧ x ∈ B}
        = {a | ∃ x : Fin (k + 1) → ℂ, (∀ i, x i ∈ ω a ∪ ∅) ∧ (a, x) ∈ G} := by
      ext a
      refine exists_congr fun x => ?_
      rw [union_empty]
      refine and_congr_right fun hx => ?_
      have chain : (List.ofFn x).IsChain (E (ω a)) ↔
          ∀ i : Fin k, E (ω a) (x i.castSucc) (x i.succ) := by
        rw [List.isChain_iff_getElem]
        simp only [List.length_ofFn, List.getElem_ofFn]
        constructor
        · exact fun hc i => hc i.1 (by omega)
        · exact fun hc i hi => hc ⟨i, by omega⟩
      have hhead : (List.ofFn x).head? = some (x 0) := by rw [List.ofFn_succ]; rfl
      have hlast : (List.ofFn x).getLast? = some (x (Fin.last k)) := by
        rw [List.getLast?_eq_some_getLast (by simp), List.getLast_ofFn]
        rfl
      simp only [hG, mem_inter_iff, mem_iInter, mem_setOf_eq, mem_preimage, union_empty]
      constructor
      · rintro ⟨⟨-, hc, ⟨s, hs, hsh⟩, ⟨t, ht, htl⟩⟩, hxB⟩
        rw [hhead] at hsh
        rw [hlast] at htl
        cases hsh
        cases htl
        exact ⟨⟨⟨chain.1 hc, hs.2⟩, ht.2⟩, hxB⟩
      · rintro ⟨⟨⟨hc, hs⟩, ht⟩, hxB⟩
        refine ⟨⟨fun v hv => ?_, chain.2 hc, ⟨x 0, ⟨hx 0, hs⟩, hhead⟩,
          ⟨x (Fin.last k), ⟨hx _, ht⟩, hlast⟩⟩, hxB⟩
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
        exact hx i
    rw [e]
    exact this
  -- every route is a tuple
  have tup : ∀ (a : Ω) (l : List ℂ), Connects E (ω a) (nearest (ω a) y) (nearest (ω a) z) l →
      ∃ (k : ℕ) (x : Fin (k + 1) → ℂ), l = List.ofFn x ∧ ∀ i, x i ∈ ω a := by
    intro a l hl
    obtain ⟨s, -, hs⟩ := hl.head
    have hlen : l.length ≠ 0 := by
      intro h0
      rw [List.length_eq_zero_iff] at h0
      simp [h0] at hs
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hlen
    refine ⟨k, fun i => l[i.1]'(by omega), ?_, fun i => hl.mem _ (List.getElem_mem _)⟩
    refine List.ext_getElem (by simp [hk]) fun i h1 h2 => ?_
    exact (List.getElem_ofFn h2).symm
  set R : ℝ → Set Ω := fun b => ⋃ k : ℕ, {a | ∃ x : Fin (k + 1) → ℂ, (∀ i, x i ∈ ω a) ∧
    Connects E (ω a) (nearest (ω a) y) (nearest (ω a) z) (List.ofFn x) ∧
      x ∈ {x | pathLength (List.ofFn x) < b}} with hR
  set N : Set Ω := (⋃ k : ℕ, {a | ∃ x : Fin (k + 1) → ℂ, (∀ i, x i ∈ ω a) ∧
    Connects E (ω a) (nearest (ω a) y) (nearest (ω a) z) (List.ofFn x) ∧
      x ∈ (univ : Set (Fin (k + 1) → ℂ))})ᶜ with hN
  have hRm : ∀ b, MeasurableSet (R b) := fun b => MeasurableSet.iUnion fun k =>
    ev k _ (measurableSet_lt (meas_pathLength (k + 1)) measurable_const)
  have hNm : MeasurableSet N := (MeasurableSet.iUnion fun k => ev k _ MeasurableSet.univ).compl
  have eR : ∀ b, {a | ∃ l, Connects E (ω a) (nearest (ω a) y) (nearest (ω a) z) l ∧
      pathLength l < b} = R b := by
    intro b
    ext a
    constructor
    · rintro ⟨l, hl, hlt⟩
      obtain ⟨k, x, rfl, hx⟩ := tup a l hl
      exact mem_iUnion.2 ⟨k, x, hx, hl, hlt⟩
    · intro ha
      obtain ⟨k, x, -, hc, hlt⟩ := mem_iUnion.1 ha
      exact ⟨_, hc, hlt⟩
  have eN : {a | ∃ l, Connects E (ω a) (nearest (ω a) y) (nearest (ω a) z) l} = Nᶜ := by
    ext a
    rw [hN, compl_compl]
    constructor
    · rintro ⟨l, hl⟩
      obtain ⟨k, x, rfl, hx⟩ := tup a l hl
      exact mem_iUnion.2 ⟨k, x, hx, hl, mem_univ _⟩
    · intro ha
      obtain ⟨k, x, -, hc, -⟩ := mem_iUnion.1 ha
      exact ⟨_, hc⟩
  exact ⟨fun b => eR b ▸ hRm b, eN ▸ hNm.compl⟩

/-- **The length of a shortest route between the points nearest to two places is a random
variable.** -/
theorem measurable_routeDist (h : RandomPoints ω) {E : Set ℂ → ℂ → ℂ → Prop}
    (hE : IsNetworkRule E) (y z : ℂ) :
    Measurable fun a => routeDist E (ω a) (nearest (ω a) y) (nearest (ω a) z) := by
  classical
  refine measurable_of_Iio fun r => ?_
  have hF : (∅ : Set ℂ).Finite := finite_empty
  -- the events that some route of `k + 1` points exists, shorter than `b`
  have ev : ∀ (k : ℕ) (B : Set (Fin (k + 1) → ℂ)), MeasurableSet B →
      MeasurableSet {a | ∃ x : Fin (k + 1) → ℂ, (∀ i, x i ∈ ω a) ∧
        Connects E (ω a) (nearest (ω a) y) (nearest (ω a) z) (List.ofFn x) ∧ x ∈ B} := by
    intro k B hB
    have near : ∀ (i : Fin (k + 1)) (c : ℂ), MeasurableSet {q : Ω × (Fin (k + 1) → ℂ) |
        ∀ w ∈ ω q.1 ∪ ∅, dist c (q.2 i) ≤ dist c w} := by
      intro i c
      refine h.meas_forallV hF (f := fun q : Ω × (Fin (k + 1) → ℂ) => q.1) measurable_fst
        (G := {z | dist c (z.1.2 i) ≤ dist c z.2}) (measurableSet_le ?_ ?_)
      · exact measurable_const.dist
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
      · exact measurable_const.dist measurable_snd
    set G : Set (Ω × (Fin (k + 1) → ℂ)) :=
      (⋂ i : Fin k, {q | E (ω q.1 ∪ ∅) (q.2 i.castSucc) (q.2 i.succ)}) ∩
      {q | ∀ w ∈ ω q.1 ∪ ∅, dist y (q.2 0) ≤ dist y w} ∩
      {q | ∀ w ∈ ω q.1 ∪ ∅, dist z (q.2 (Fin.last k)) ≤ dist z w} ∩ (Prod.snd ⁻¹' B) with hG
    have hGm : MeasurableSet G := by
      refine (((MeasurableSet.iInter fun i => ?_).inter (near 0 y)).inter
        (near (Fin.last k) z)).inter (hB.preimage measurable_snd)
      exact meas_adj h hF hE (f := fun q : Ω × (Fin (k + 1) → ℂ) => q.1) measurable_fst
        ((measurable_pi_apply _).comp measurable_snd)
        ((measurable_pi_apply _).comp measurable_snd)
    have := h.meas_tuple hF (k + 1) (f := fun a : Ω => a) measurable_id hGm
    have e : {a | ∃ x : Fin (k + 1) → ℂ, (∀ i, x i ∈ ω a) ∧
        Connects E (ω a) (nearest (ω a) y) (nearest (ω a) z) (List.ofFn x) ∧ x ∈ B}
        = {a | ∃ x : Fin (k + 1) → ℂ, (∀ i, x i ∈ ω a ∪ ∅) ∧ (a, x) ∈ G} := by
      ext a
      refine exists_congr fun x => ?_
      rw [union_empty]
      refine and_congr_right fun hx => ?_
      have chain : (List.ofFn x).IsChain (E (ω a)) ↔
          ∀ i : Fin k, E (ω a) (x i.castSucc) (x i.succ) := by
        rw [List.isChain_iff_getElem]
        simp only [List.length_ofFn, List.getElem_ofFn]
        constructor
        · exact fun hc i => hc i.1 (by omega)
        · exact fun hc i hi => hc ⟨i, by omega⟩
      have hhead : (List.ofFn x).head? = some (x 0) := by rw [List.ofFn_succ]; rfl
      have hlast : (List.ofFn x).getLast? = some (x (Fin.last k)) := by
        rw [List.getLast?_eq_some_getLast (by simp), List.getLast_ofFn]
        rfl
      simp only [hG, mem_inter_iff, mem_iInter, mem_setOf_eq, mem_preimage, union_empty]
      constructor
      · rintro ⟨⟨-, hc, ⟨s, hs, hsh⟩, ⟨t, ht, htl⟩⟩, hxB⟩
        rw [hhead] at hsh
        rw [hlast] at htl
        cases hsh
        cases htl
        exact ⟨⟨⟨chain.1 hc, hs.2⟩, ht.2⟩, hxB⟩
      · rintro ⟨⟨⟨hc, hs⟩, ht⟩, hxB⟩
        refine ⟨⟨fun v hv => ?_, chain.2 hc, ⟨x 0, ⟨hx 0, hs⟩, hhead⟩,
          ⟨x (Fin.last k), ⟨hx _, ht⟩, hlast⟩⟩, hxB⟩
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
        exact hx i
    rw [e]
    exact this
  -- every route is a tuple
  have tup : ∀ (a : Ω) (l : List ℂ), Connects E (ω a) (nearest (ω a) y) (nearest (ω a) z) l →
      ∃ (k : ℕ) (x : Fin (k + 1) → ℂ), l = List.ofFn x ∧ ∀ i, x i ∈ ω a := by
    intro a l hl
    obtain ⟨s, -, hs⟩ := hl.head
    have hlen : l.length ≠ 0 := by
      intro h0
      rw [List.length_eq_zero_iff] at h0
      simp [h0] at hs
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hlen
    refine ⟨k, fun i => l[i.1]'(by omega), ?_, fun i => hl.mem _ (List.getElem_mem _)⟩
    refine List.ext_getElem (by simp [hk]) fun i h1 h2 => ?_
    exact (List.getElem_ofFn h2).symm
  set R : ℝ → Set Ω := fun b => ⋃ k : ℕ, {a | ∃ x : Fin (k + 1) → ℂ, (∀ i, x i ∈ ω a) ∧
    Connects E (ω a) (nearest (ω a) y) (nearest (ω a) z) (List.ofFn x) ∧
      x ∈ {x | pathLength (List.ofFn x) < b}} with hR
  set N : Set Ω := (⋃ k : ℕ, {a | ∃ x : Fin (k + 1) → ℂ, (∀ i, x i ∈ ω a) ∧
    Connects E (ω a) (nearest (ω a) y) (nearest (ω a) z) (List.ofFn x) ∧
      x ∈ (univ : Set (Fin (k + 1) → ℂ))})ᶜ with hN
  have hRm : ∀ b, MeasurableSet (R b) := fun b => MeasurableSet.iUnion fun k =>
    ev k _ (measurableSet_lt (meas_pathLength (k + 1)) measurable_const)
  have hNm : MeasurableSet N := (MeasurableSet.iUnion fun k => ev k _ MeasurableSet.univ).compl
  have e : (fun a => routeDist E (ω a) (nearest (ω a) y) (nearest (ω a) z)) ⁻¹' Iio r
      = R r ∪ (N ∩ {_a | 0 < r}) := by
    ext a
    set L := pathLength '' {l | Connects E (ω a) (nearest (ω a) y) (nearest (ω a) z) l} with hL
    have hbdd : BddBelow L := ⟨0, by rintro _ ⟨l, -, rfl⟩; exact pathLength_nonneg l⟩
    have hRa : a ∈ R r ↔ ∃ v ∈ L, v < r := by
      constructor
      · intro ha
        obtain ⟨k, x, -, hc, hlt⟩ := mem_iUnion.1 ha
        exact ⟨_, ⟨_, hc, rfl⟩, hlt⟩
      · rintro ⟨_, ⟨l, hl, rfl⟩, hlt⟩
        obtain ⟨k, x, rfl, hx⟩ := tup a l hl
        exact mem_iUnion.2 ⟨k, x, hx, hl, hlt⟩
    have hNa : a ∈ N ↔ L = ∅ := by
      constructor
      · intro ha
        refine eq_empty_of_forall_notMem ?_
        rintro _ ⟨l, hl, rfl⟩
        obtain ⟨k, x, rfl, hx⟩ := tup a l hl
        exact ha (mem_iUnion.2 ⟨k, x, hx, hl, mem_univ _⟩)
      · intro h0 ha
        obtain ⟨k, x, -, hc, -⟩ := mem_iUnion.1 ha
        have : pathLength (List.ofFn x) ∈ L := ⟨_, hc, rfl⟩
        rw [h0] at this
        exact this
    change sInf L < r ↔ a ∈ R r ∨ (a ∈ N ∧ 0 < r)
    rw [hRa, hNa]
    rcases eq_empty_or_nonempty L with h0 | hne
    · rw [h0, Real.sInf_empty]
      simp
    · rw [csInf_lt_iff hbdd hne]
      exact ⟨Or.inl, fun h => h.resolve_right fun h' => hne.ne_empty h'.1⟩
  rw [e]
  exact (hRm r).union (hNm.inter (MeasurableSet.const _))

end Meas
end ProximityRoutesKPZ
