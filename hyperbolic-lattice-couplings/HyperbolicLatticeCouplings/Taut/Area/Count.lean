/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Area.Statement
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Counting solutions

* The number of solutions of `Q ω y = z` with `y` in an open set is a measurable function of
  `(ω, z)`, if `Q` is measurable in `ω` and continuous in `y`. Indeed there are at least `m`
  solutions if and only if `z` is in the images of `m` disjoint small compact balls.
* If a set is cut into countably many pieces on each of which `Q` is injective, then the number of
  solutions is the number of pieces whose image contains `z`.
* The number with signs is the number of solutions with positive Jacobian minus the number of those
  with negative Jacobian.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal Topology

namespace HyperbolicLatticeCouplings.Lib.Taut.Area

section Balls

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- A countable family of small compact balls. -/
noncomputable def smallBall (i : ℕ × ℕ) : Set E :=
  Metric.closedBall (TopologicalSpace.denseSeq E i.1) (1 / ((i.2 : ℝ) + 1))

theorem isCompact_smallBall (i : ℕ × ℕ) : IsCompact (smallBall E i) :=
  isCompact_closedBall _ _

theorem exists_smallBall {V : Set E} (hV : IsOpen V) {x : E} (hx : x ∈ V) :
    ∃ i, x ∈ smallBall E i ∧ smallBall E i ⊆ V := by
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV x hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq E).exists_dist_lt x
    (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  refine ⟨(m, n), Metric.mem_closedBall.2 hm.le, fun y hy => hεV (Metric.mem_ball.2 ?_)⟩
  have h₁ : dist y (TopologicalSpace.denseSeq E m) ≤ 1 / ((n : ℝ) + 1) := Metric.mem_closedBall.1 hy
  have h₂ := dist_triangle_right y x (TopologicalSpace.denseSeq E m)
  linarith

/-- There are at least `m` solutions if and only if `m` disjoint small balls contain one each. -/
theorem le_count_iff {Q : E → E} {U : Set E} (hU : IsOpen U) {z : E} {m : ℕ} :
    (m : ℕ∞) ≤ count Q U z ↔ ∃ I : Fin m → ℕ × ℕ,
      (Pairwise (Disjoint on fun k => smallBall E (I k)) ∧
        ∀ k, smallBall E (I k) ⊆ U) ∧ ∀ k, ∃ y ∈ smallBall E (I k), Q y = z := by
  constructor
  · intro h
    obtain ⟨t, htS, htm⟩ := exists_subset_encard_eq h
    have htf : t.Finite := finite_of_encard_eq_coe htm
    obtain ⟨V, hV, hVd⟩ := htf.t2_separation
    have hex : ∀ x ∈ t, ∃ i, x ∈ smallBall E i ∧ smallBall E i ⊆ V x ∩ U := fun x hx =>
      exists_smallBall ((hV x).2.inter hU) ⟨(hV x).1, (htS hx).1⟩
    choose! i hi hiV using hex
    have hcard : htf.toFinset.card = m := by
      rw [htf.encard_eq_coe_toFinset_card] at htm
      exact_mod_cast htm
    let e := (Finset.equivFinOfCardEq hcard).symm
    have he : ∀ k, (e k : E) ∈ t := fun k => htf.mem_toFinset.1 (e k).2
    refine ⟨fun k => i (e k), ⟨fun k l hkl => ?_, fun k => (hiV _ (he k)).trans inter_subset_right⟩,
      fun k => ⟨e k, hi _ (he k), (htS (he k)).2⟩⟩
    have hd : Disjoint (V (e k)) (V (e l)) :=
      hVd (he k) (he l) fun h' => hkl (e.injective (Subtype.ext h'))
    exact hd.mono ((hiV _ (he k)).trans inter_subset_left)
      ((hiV _ (he l)).trans inter_subset_left)
  · rintro ⟨I, ⟨hd, hIU⟩, hy⟩
    choose y hy hyz using hy
    have hinj : Injective fun k => (⟨y k, hIU k (hy k), hyz k⟩ : ↥(U ∩ Q ⁻¹' {z})) := by
      intro k l hkl
      by_contra hne
      have h' : y k = y l := congrArg Subtype.val hkl
      exact Set.disjoint_left.1 (hd hne) (hy k) (by rw [h']; exact hy l)
    have h := ENat.card_le_card_of_injective hinj
    rwa [ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.card_coe_set_eq] at h

end Balls

/-- The distance of two continuous functions is continuous. -/
theorem continuousOn_dist {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] {f g : X → Y}
    {s : Set X} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => dist (f x) (g x)) s := fun x hx =>
  Filter.Tendsto.dist (hf x hx) (hg x hx)

section Measurable

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The image of a compact set under a map that depends measurably on `ω`. -/
theorem measurableSet_image_compact {K : Set E} {Q : Ω → E → E} (hK : IsCompact K)
    (hm : ∀ y ∈ K, Measurable fun ω => Q ω y) (hc : ∀ ω, ContinuousOn (Q ω) K) :
    MeasurableSet {p : Ω × E | ∃ y ∈ K, Q p.1 y = p.2} := by
  obtain ⟨D, hDK, hD, hKD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace K).exists_countable_dense_subset
  have h : {p : Ω × E | ∃ y ∈ K, Q p.1 y = p.2} =
      ⋂ n : ℕ, ⋃ y ∈ D, {p : Ω × E | dist (Q p.1 y) p.2 < 1 / ((n : ℝ) + 1)} := by
    ext ⟨ω, z⟩
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨y, hy, rfl⟩ n
      obtain ⟨δ, hδ, h⟩ := Metric.continuousOn_iff.1 (hc ω) y hy _
        (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
      obtain ⟨y', hy', hd⟩ := Metric.mem_closure_iff.1 (hKD hy) δ hδ
      exact ⟨y', hy', h y' (hDK hy') (by rwa [dist_comm])⟩
    · intro h
      obtain ⟨y₀, hy₀, -⟩ := h 0
      obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn ⟨y₀, hDK hy₀⟩
        (continuousOn_dist (hc ω) (continuousOn_const (c := z)))
      refine ⟨y, hy, dist_le_zero.1 (le_of_not_gt fun hpos => ?_)⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      obtain ⟨y', hy', hlt⟩ := h n
      exact absurd (isMinOn_iff.1 hmin y' (hDK hy')) (not_le.2 (hlt.trans hn))
  rw [h]
  exact .iInter fun n => .biUnion hD fun y hy =>
    measurableSet_lt (((hm y (hDK hy)).comp measurable_fst).dist measurable_snd) measurable_const

theorem countMeasurable (Ω E : Type*) [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : CountMeasurable Ω E := by
  intro U Q hU hm hc
  have h : ∀ m : ℕ, MeasurableSet {p : Ω × E | (m : ℕ∞) ≤ count (Q p.1) U p.2} := by
    intro m
    have hset : {p : Ω × E | (m : ℕ∞) ≤ count (Q p.1) U p.2} =
        ⋃ I : Fin m → ℕ × ℕ, ⋃ _ : (Pairwise (Disjoint on fun k => smallBall E (I k)) ∧
          ∀ k, smallBall E (I k) ⊆ U),
            ⋂ k, {p : Ω × E | ∃ y ∈ smallBall E (I k), Q p.1 y = p.2} := by
      ext p
      simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop, le_count_iff hU]
    rw [hset]
    exact .iUnion fun I => .iUnion fun hI => .iInter fun k =>
      measurableSet_image_compact (isCompact_smallBall _) (fun y hy => hm y (hI.2 k hy))
        fun ω => (hc ω).mono (hI.2 k)
  refine ENat.measurable_iff.2 fun m => ?_
  have hset : (fun p : Ω × E => count (Q p.1) U p.2) ⁻¹' {(m : ℕ∞)} =
      {p : Ω × E | (m : ℕ∞) ≤ count (Q p.1) U p.2} \
        {p : Ω × E | ((m + 1 : ℕ) : ℕ∞) ≤ count (Q p.1) U p.2} := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, mem_sdiff, mem_ofPred_eq, not_le, Nat.cast_add,
      Nat.cast_one, ENat.lt_natCast_add_one_iff]
    exact ⟨fun h' => ⟨h'.ge, h'.le⟩, fun h' => le_antisymm h'.2 h'.1⟩
  rw [hset]
  exact (h m).diff (h (m + 1))

end Measurable

/-- If a set is cut into pieces on which `Q` is injective, the number of solutions in it is the
number of pieces whose image contains `z`. -/
theorem encard_eq_tsum {X Y : Type*} {C : ℕ → Set X} {Q : X → Y} (hd : Pairwise (Disjoint on C))
    (hinj : ∀ n, InjOn Q (C n)) (z : Y) :
    (((⋃ n, C n) ∩ Q ⁻¹' {z}).encard : ℝ≥0∞) = ∑' n, (Q '' C n).indicator 1 z := by
  classical
  have h : ∀ n : {n | z ∈ Q '' C n}, ∃ y, y ∈ C n ∧ Q y = z := fun n => n.2
  choose φ hφ hφz using h
  have himg : (⋃ n, C n) ∩ Q ⁻¹' {z} = range φ := by
    ext y
    constructor
    · rintro ⟨hy, hyz⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 hy
      have hyz' : Q y = z := hyz
      exact ⟨⟨n, y, hn, hyz'⟩, hinj n (hφ ⟨n, y, hn, hyz'⟩) hn ((hφz _).trans hyz'.symm)⟩
    · rintro ⟨n, rfl⟩
      exact ⟨mem_iUnion.2 ⟨n, hφ n⟩, hφz n⟩
  have hφi : Injective φ := by
    intro n m hnm
    by_contra hne
    exact Set.disjoint_left.1 (hd fun h' => hne (Subtype.ext h')) (hφ n)
      (by rw [hnm]; exact hφ m)
  calc (((⋃ n, C n) ∩ Q ⁻¹' {z}).encard : ℝ≥0∞)
      = ({n | z ∈ Q '' C n}.encard : ℝ≥0∞) := by
        rw [himg, ← image_univ, hφi.encard_image, encard_univ, ENat.card_coe_set_eq]
    _ = ∑' _ : {n | z ∈ Q '' C n}, (1 : ℝ≥0∞) := (ENNReal.tsum_set_one _).symm
    _ = ∑' n, {n | z ∈ Q '' C n}.indicator (fun _ => (1 : ℝ≥0∞)) n :=
        tsum_subtype {n | z ∈ Q '' C n} fun _ => (1 : ℝ≥0∞)
    _ = ∑' n, (Q '' C n).indicator 1 z := tsum_congr fun n => by
        simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply]

section Signs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The part of `U` where the Jacobian is positive. -/
def positivePart (Q : E → E) (U : Set E) : Set E :=
  {y | y ∈ U ∧ 0 < (fderiv ℝ Q y).det}

/-- The part of `U` where the Jacobian is negative. -/
def negativePart (Q : E → E) (U : Set E) : Set E :=
  {y | y ∈ U ∧ (fderiv ℝ Q y).det < 0}

/-- The number with signs is a difference of two numbers. -/
theorem signedCount_eq (Q : E → E) (U : Set E) (z : E) :
    signedCount Q U z =
      if count Q (positivePart Q U) z < ⊤ ∧ count Q (negativePart Q U) z < ⊤ then
        ((count Q (positivePart Q U) z).toNat : ℤ) - (count Q (negativePart Q U) z).toNat
      else 0 := by
  classical
  rw [signedCount]
  split_ifs with h
  · have hp : (positivePart Q U ∩ Q ⁻¹' {z}).Finite := encard_lt_top_iff.1 h.1
    have hn : (negativePart Q U ∩ Q ⁻¹' {z}).Finite := encard_lt_top_iff.1 h.2
    have hs : (U ∩ Q ⁻¹' {z}) ∩ support (fun y => (SignType.sign (fderiv ℝ Q y).det : ℤ)) =
        ↑(hp.toFinset ∪ hn.toFinset) ∩
          support (fun y => (SignType.sign (fderiv ℝ Q y).det : ℤ)) := by
      ext y
      rw [Finset.coe_union, hp.coe_toFinset, hn.coe_toFinset]
      constructor
      · rintro ⟨⟨hU, hz⟩, hy⟩
        have hdet : (fderiv ℝ Q y).det ≠ 0 := fun h0 =>
          hy (by simp only [h0, sign_zero, SignType.coe_zero])
        rcases hdet.lt_or_gt with h' | h'
        · exact ⟨Or.inr ⟨⟨hU, h'⟩, hz⟩, hy⟩
        · exact ⟨Or.inl ⟨⟨hU, h'⟩, hz⟩, hy⟩
      · rintro ⟨⟨⟨hU, -⟩, hz⟩ | ⟨⟨hU, -⟩, hz⟩, hy⟩
        · exact ⟨⟨hU, hz⟩, hy⟩
        · exact ⟨⟨hU, hz⟩, hy⟩
    have hdisj : Disjoint hp.toFinset hn.toFinset := Finset.disjoint_left.2 fun y h₁ h₂ =>
      lt_asymm (hp.mem_toFinset.1 h₁).1.2 (hn.mem_toFinset.1 h₂).1.2
    have h₁ : ∑ y ∈ hp.toFinset, (SignType.sign (fderiv ℝ Q y).det : ℤ) = hp.toFinset.card := by
      rw [Finset.sum_eq_card_nsmul (b := (1 : ℤ)) fun y hy => by
        rw [sign_pos (hp.mem_toFinset.1 hy).1.2, SignType.coe_one]]
      simp
    have h₂ : ∑ y ∈ hn.toFinset, (SignType.sign (fderiv ℝ Q y).det : ℤ) = -hn.toFinset.card := by
      rw [Finset.sum_eq_card_nsmul (b := (-1 : ℤ)) fun y hy => by
        rw [sign_neg (hn.mem_toFinset.1 hy).1.2, SignType.coe_neg_one]]
      simp
    have e₁ : count Q (positivePart Q U) z = hp.toFinset.card := hp.encard_eq_coe_toFinset_card
    have e₂ : count Q (negativePart Q U) z = hn.toFinset.card := hn.encard_eq_coe_toFinset_card
    rw [finsum_mem_eq_sum_of_inter_support_eq _ hs, Finset.sum_union hdisj, h₁, h₂, e₁, e₂,
      ENat.toNat_natCast, ENat.toNat_natCast, sub_eq_add_neg]
  · refine finsum_mem_eq_zero_of_infinite fun hf =>
      h ⟨encard_lt_top_iff.2 (hf.subset ?_), encard_lt_top_iff.2 (hf.subset ?_)⟩
    · rintro y ⟨⟨hU, hy⟩, hz⟩
      refine ⟨⟨hU, hz⟩, ?_⟩
      change (SignType.sign (fderiv ℝ Q y).det : ℤ) ≠ 0
      rw [sign_pos hy, SignType.coe_one]
      exact one_ne_zero
    · rintro y ⟨⟨hU, hy⟩, hz⟩
      refine ⟨⟨hU, hz⟩, ?_⟩
      change (SignType.sign (fderiv ℝ Q y).det : ℤ) ≠ 0
      rw [sign_neg hy, SignType.coe_neg_one]
      exact neg_ne_zero.2 one_ne_zero

end Signs

end HyperbolicLatticeCouplings.Lib.Taut.Area
