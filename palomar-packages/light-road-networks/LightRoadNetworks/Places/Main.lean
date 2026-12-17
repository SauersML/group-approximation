/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LightRoadNetworks.Places.Statement
public import LightRoadNetworks.Places.Gaps
public import LightRoadNetworks.Places.Sums
public import LightRoadNetworks.Places.Trees

/-!
# Where roads are built: the proof

The places in `I` are of three kinds.

1. Places where `Γ` is not flat (`Thin` fails). The theorem of Jones and Okikiolu bounds the sum of their scales
   (`Setting.sum_le_of_not_thin`).
2. Flat places with a gap (`IsGap`): the pair has no point of `P` in the middle. Either a segment of about the same length
   crosses the gap, or the place is charged to the first larger scale at which `Γ` is not flat (`exists_sum_gaps`).
3. Places around failed pairs, where the bends of smaller scales have added up (`HopSystem.exists_failed`).

At all other places the pair has a point of the net in the middle, and one travels over this point
(`Setting.exists_split`).
-/

@[expose] public section

open Metric Set Filter Topology

namespace LightRoadNetworks.Places

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Tube.le {S : Set E} {v : E} {δ δ' : ℝ} (h : Tube S v δ) (hδ : δ ≤ δ') : Tube S v δ' :=
  ⟨h.norm_eq, fun x hx y hy ↦ (h.near x hx y hy).trans hδ⟩

theorem Tube.middle_of_pos {S : Set E} {v : E} {δ : ℝ} (h : Tube S v δ) {a p b : E} (ha : a ∈ S) (hp : p ∈ S)
    (hb : b ∈ S) (hδ : 0 ≤ δ) (hL : 1000 * δ ≤ dist a b) (hL0 : 0 < dist a b)
    (h1 : 1 / 5 * dist a b ^ 2 ≤ (inner ℝ (p - a) (b - a) : ℝ))
    (h2 : (inner ℝ (p - a) (b - a) : ℝ) ≤ 4 / 5 * dist a b ^ 2) (hpos : 0 < (inner ℝ v (b - a) : ℝ)) :
    19 / 100 * dist a b ≤ inner ℝ v (p - a) ∧ 19 / 100 * dist a b ≤ inner ℝ v (b - p) ∧
      dist a p ≤ 81 / 100 * dist a b ∧ dist p b ≤ 81 / 100 * dist a b := by
  have h3 := h.dist_le hb ha
  have h3' := h.abs_coord_le b a
  rw [abs_of_pos hpos, dist_comm b a] at h3 h3'
  have h4 := abs_le.1 (h.abs_inner_sub_le hp ha hb ha)
  have h5 : δ ^ 2 ≤ (dist a b / 1000) ^ 2 := pow_le_pow_left₀ hδ (by linarith) 2
  have hL2 : 0 < dist a b ^ 2 := pow_pos hL0 2
  have h6 : 199 / 1000 * dist a b ^ 2 ≤ (inner ℝ v (p - a) : ℝ) * inner ℝ v (b - a) := by linarith [h4.2]
  have h7 : (inner ℝ v (p - a) : ℝ) * inner ℝ v (b - a) ≤ 801 / 1000 * dist a b ^ 2 := by linarith [h4.1]
  have hs : 0 < (inner ℝ v (p - a) : ℝ) := pos_of_mul_pos_left (by linarith) hpos.le
  have h8 : 199 / 1000 * dist a b ≤ inner ℝ v (p - a) := by
    refine le_of_mul_le_mul_right ?_ hL0
    linarith [mul_le_mul_of_nonneg_left h3' hs.le]
  have h9 : (inner ℝ v (p - a) : ℝ) ≤ 803 / 1000 * dist a b := by
    refine le_of_mul_le_mul_right ?_ hL0
    have h10 : 999 / 1000 * dist a b ≤ inner ℝ v (b - a) := by linarith
    linarith [mul_le_mul_of_nonneg_left h10 hs.le]
  have e : (inner ℝ v (b - p) : ℝ) = inner ℝ v (b - a) - inner ℝ v (p - a) := by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have h11 := h.dist_le hp ha
  have h12 := h.dist_le hb hp
  have h13 : 0 < (inner ℝ v (b - p) : ℝ) := by linarith
  rw [abs_of_pos hs, dist_comm p a] at h11
  rw [abs_of_pos h13, dist_comm b p] at h12
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A point whose projection is in the middle between `a` and `b` is far from both. -/
theorem Tube.middle {S : Set E} {v : E} {δ : ℝ} (h : Tube S v δ) {a p b : E} (ha : a ∈ S) (hp : p ∈ S) (hb : b ∈ S)
    (hδ : 0 ≤ δ) (hL : 1000 * δ ≤ dist a b) (hL0 : 0 < dist a b)
    (h1 : 1 / 5 * dist a b ^ 2 ≤ (inner ℝ (p - a) (b - a) : ℝ))
    (h2 : (inner ℝ (p - a) (b - a) : ℝ) ≤ 4 / 5 * dist a b ^ 2) :
    19 / 100 * dist a b ≤ |(inner ℝ v (p - a) : ℝ)| ∧ 19 / 100 * dist a b ≤ |(inner ℝ v (b - p) : ℝ)| ∧
      0 < (inner ℝ v (p - a) * inner ℝ v (b - p) : ℝ) ∧
      dist a p ≤ 81 / 100 * dist a b ∧ dist p b ≤ 81 / 100 * dist a b := by
  have h3 := h.dist_le hb ha
  rw [dist_comm b a] at h3
  rcases lt_trichotomy (inner ℝ v (b - a) : ℝ) 0 with h4 | h4 | h4
  · have h5 : 0 < (inner ℝ (-v) (b - a) : ℝ) := by
      rw [inner_neg_left]
      linarith
    obtain ⟨h6, h7, h8, h9⟩ := h.neg.middle_of_pos ha hp hb hδ hL hL0 h1 h2 h5
    rw [inner_neg_left] at h6 h7
    refine ⟨h6.trans (neg_le_abs _), h7.trans (neg_le_abs _), mul_pos_of_neg_of_neg ?_ ?_, h8, h9⟩
    · linarith
    · linarith
  · rw [h4, abs_zero] at h3
    linarith
  · obtain ⟨h6, h7, h8, h9⟩ := h.middle_of_pos ha hp hb hδ hL hL0 h1 h2 h4
    exact ⟨h6.trans (le_abs_self _), h7.trans (le_abs_self _), mul_pos (by linarith) (by linarith), h8, h9⟩

/-- A point in the middle sees the two ends in opposite directions. -/
theorem Tube.inner_nonpos {S : Set E} {v : E} {δ L : ℝ} (h : Tube S v δ) {a p b : E} (ha : a ∈ S) (hp : p ∈ S)
    (hb : b ∈ S) (hδ : 0 ≤ δ) (hL : 1000 * δ ≤ L) (h1 : 19 / 100 * L ≤ |(inner ℝ v (p - a) : ℝ)|)
    (h2 : 19 / 100 * L ≤ |(inner ℝ v (b - p) : ℝ)|) (h3 : 0 < (inner ℝ v (p - a) * inner ℝ v (b - p) : ℝ)) :
    (inner ℝ (a - p) (b - p) : ℝ) ≤ 0 := by
  have h4 := abs_le.1 (h.abs_inner_sub_le ha hp hb hp)
  have e : (inner ℝ v (a - p) : ℝ) = -inner ℝ v (p - a) := by rw [← inner_neg_right, neg_sub]
  have h5 : 19 / 100 * L * (19 / 100 * L) ≤ (inner ℝ v (p - a) : ℝ) * inner ℝ v (b - p) := by
    rw [← abs_of_pos h3, abs_mul]
    exact mul_le_mul h1 h2 (by linarith) (abs_nonneg _)
  have h6 : δ ^ 2 ≤ (L / 1000) ^ 2 := pow_le_pow_left₀ hδ (by linarith) 2
  rw [e] at h4
  linarith [h4.2, sq_nonneg L]

/-- If `p` and `b` are on the same side of `a`, and `y` is not on the side of `b`, then `y` is not on the side of `p`. -/
theorem Tube.nonpos_of_same_side {S : Set E} {v : E} {δ : ℝ} (h : Tube S v δ) (hδ : 0 < δ) {a p b y : E} (ha : a ∈ S)
    (hp : p ∈ S) (hb : b ∈ S) (hy : y ∈ S) (hpa : 3 * δ ≤ dist p a) (hba : 3 * δ ≤ dist b a) (hya : 3 * δ ≤ dist y a)
    (h1 : 0 < (inner ℝ (p - a) (b - a) : ℝ)) (h2 : (inner ℝ (b - a) (y - a) : ℝ) ≤ 0) :
    (inner ℝ (p - a) (y - a) : ℝ) ≤ 0 := by
  by_contra! h3
  exact absurd (((h.same_side_iff hδ hp hb hy ha hpa hba hya).1 h1).1 h3) (not_lt.2 h2)

/-- The product at `b` in terms of the product at `a`. -/
theorem inner_other_end (a b p : E) :
    (inner ℝ (p - b) (a - b) : ℝ) = dist a b ^ 2 - inner ℝ (p - a) (b - a) := by
  have e1 : p - b = (p - a) - (b - a) := (sub_sub_sub_cancel_right _ _ _).symm
  have e2 : a - b = -(b - a) := (neg_sub _ _).symm
  rw [e1, e2, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm b a]
  ring

/-- A point `p` in the middle between `a` and `b`, all in a thin tube: it is far from both ends and sees them in opposite
directions. A point that is not on the side of `b` as seen from `a` is not on the side of `p` either, and the same at `b`. -/
theorem Tube.between {S : Set E} {v : E} {δ : ℝ} (h : Tube S v δ) (hδ : 0 < δ) {a p b : E} (ha : a ∈ S) (hp : p ∈ S)
    (hb : b ∈ S) (hL : 1000 * δ ≤ dist a b) (h1 : 1 / 5 * dist a b ^ 2 ≤ (inner ℝ (p - a) (b - a) : ℝ))
    (h2 : (inner ℝ (p - a) (b - a) : ℝ) ≤ 4 / 5 * dist a b ^ 2) :
    (19 / 100 * dist a b ≤ dist a p ∧ dist a p ≤ 81 / 100 * dist a b) ∧
      (19 / 100 * dist a b ≤ dist p b ∧ dist p b ≤ 81 / 100 * dist a b) ∧ (inner ℝ (a - p) (b - p) : ℝ) ≤ 0 ∧
      (∀ y ∈ S, 19 / 100 * dist a b ≤ dist a y → (inner ℝ (b - a) (y - a) : ℝ) ≤ 0 →
        (inner ℝ (p - a) (y - a) : ℝ) ≤ 0) ∧
      ∀ y ∈ S, 19 / 100 * dist a b ≤ dist b y → (inner ℝ (a - b) (y - b) : ℝ) ≤ 0 →
        (inner ℝ (p - b) (y - b) : ℝ) ≤ 0 := by
  have hL0 : 0 < dist a b := by linarith
  have hL2 : 0 < dist a b ^ 2 := pow_pos hL0 2
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.middle ha hp hb hδ.le hL hL0 h1 h2
  have hap : 19 / 100 * dist a b ≤ dist a p := by
    rw [dist_comm a p]
    exact g1.trans (h.abs_coord_le p a)
  have hpb : 19 / 100 * dist a b ≤ dist p b := by
    rw [dist_comm p b]
    exact g2.trans (h.abs_coord_le b p)
  have h3 : 0 < (inner ℝ (p - a) (b - a) : ℝ) := by linarith
  have h4 : 0 < (inner ℝ (p - b) (a - b) : ℝ) := by
    rw [inner_other_end]
    linarith
  have d1 : 3 * δ ≤ dist p a := by
    rw [dist_comm p a]
    linarith
  have d2 : 3 * δ ≤ dist a b := by linarith
  have d3 : 3 * δ ≤ dist b a := by rwa [dist_comm b a]
  have d4 : 3 * δ ≤ dist p b := by linarith
  refine ⟨⟨hap, g4⟩, ⟨hpb, g5⟩, h.inner_nonpos ha hp hb hδ.le hL g1 g2 g3, fun y hy h5 h6 ↦ ?_, fun y hy h5 h6 ↦ ?_⟩
  · have d5 : 3 * δ ≤ dist y a := by
      rw [dist_comm y a]
      linarith
    exact h.nonpos_of_same_side hδ ha hp hb hy d1 d3 d5 h3 h6
  · have d5 : 3 * δ ≤ dist y b := by
      rw [dist_comm y b]
      linarith
    exact h.nonpos_of_same_side hδ hb hp ha hy d4 d2 d5 h4 h6

/-- If `w` is moved to `p`, then the product at `a` changes by at most `dist w p * dist a b`. -/
theorem abs_inner_sub_inner_le (a b p w : E) :
    |(inner ℝ (p - a) (b - a) : ℝ) - inner ℝ (w - a) (b - a)| ≤ dist w p * dist a b := by
  rw [← inner_sub_left, sub_sub_sub_cancel_right]
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm p w, dist_comm b a]

theorem exists_unit {a b : E} (h : 0 < dist a b) : ∃ u : E, ‖u‖ = 1 := by
  refine ⟨‖a - b‖⁻¹ • (a - b), ?_⟩
  rw [dist_eq_norm] at h
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']

theorem sum_union_le {ι : Type*} [DecidableEq ι] (s t : Finset ι) {f : ι → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  rw [← Finset.sum_union_inter]
  linarith [Finset.sum_nonneg fun x (_ : x ∈ s ∩ t) ↦ hf x]

theorem sum_biUnion_le {ι κ : Type*} [DecidableEq ι] (s : Finset κ) (t : κ → Finset ι) {f : ι → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ k ∈ s, ∑ x ∈ t k, f x := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.biUnion_empty, Finset.sum_empty, Finset.sum_empty]
  · intro k s hk ih
    rw [Finset.biUnion_insert, Finset.sum_insert hk]
    linarith [sum_union_le (t k) (s.biUnion t) hf]

/-- The three kinds of places together: `a` and `b` are the sums for the first two kinds, and `f` is the sum over the failed
places. -/
theorem le_of_three_kinds {CJ M e C₁ C₃ a b f w : ℝ} (hM : 0 ≤ M) (he : 1 ≤ e) (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃)
    (ha : a ≤ 10000 * e * (CJ * M)) (hb : b ≤ C₁ * (M + 10000 * e * (CJ * M))) (hf : f ≤ 840 * (e * (CJ * M)))
    (hw : w ≤ b + a + C₃ * f) :
    w ≤ (22 + (10000 * |CJ| + C₁ * (1 + 10000 * |CJ|) + C₃ * (840 * |CJ|))) * e * M := by
  have he0 : 0 ≤ e := by linarith
  have h0 := mul_nonneg he0 hM
  have h1 : M ≤ e * M := le_mul_of_one_le_left hM he
  have h2 : e * (CJ * M) ≤ |CJ| * (e * M) := by
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self CJ) h0
    linarith
  have h3 := mul_le_mul_of_nonneg_left
    (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 10000))) hC₁
  have h4 := mul_le_mul_of_nonneg_left
    (hf.trans (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 840))) hC₃
  linarith

end General

variable {d n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- How far the union of the segments is from a line at the place `x`. -/
noncomputable def flatness (s t : Fin n → 𝔼) (x : ℤ × 𝔼) : ℝ :=
  beta (⋃ i, segment ℝ (s i) (t i)) x.2 (1000 * 2 ^ x.1) (2 ^ x.1)

/-- The union of the segments is flat at the place `x`. -/
def Thin (s t : Fin n → 𝔼) (ε : ℝ) (x : ℤ × 𝔼) : Prop := flatness s t x < √ε / 100

/-- There is no point of `P` in the middle between `a` and `b`, near the place `x`. -/
def IsGap (P : Finset 𝔼) (x : ℤ × 𝔼) (a b : 𝔼) : Prop :=
  ∀ w ∈ P, dist w x.2 ≤ 999 * 2 ^ x.1 → 1 / 4 * dist a b ^ 2 ≤ (inner ℝ (w - a) (b - a) : ℝ) →
    3 / 4 * dist a b ^ 2 < (inner ℝ (w - a) (b - a) : ℝ)

/-- The class of a pair. -/
noncomputable def cls (N : ℤ → Finset 𝔼) (m : ℤ) (a b : 𝔼) : ℤ :=
  Classical.epsilon fun j : ℤ ↦ IsPair N m j a b

/-- The hypotheses of the statement `PlacesForRoads`. -/
structure Setting (P : Finset 𝔼) (N : ℤ → Finset 𝔼) (s t : Fin n → 𝔼) (CJ ε : ℝ) (m : ℤ) (q : 𝔼 → 𝔼 → 𝔼) : Prop where
  net : IsNet P N
  left : ∀ i, s i ∈ P
  right : ∀ i, t i ∈ P
  cover : (P : Set 𝔼) ⊆ ⋃ i, segment ℝ (s i) (t i)
  conn : IsPreconnected (⋃ i, segment ℝ (s i) (t i))
  tri : ∀ i, ∀ v ∈ P, dist (s i) (t i) ≤ max (dist (s i) v) (dist v (t i))
  jones : ∀ F : Finset (ℤ × 𝔼), (∀ x ∈ F, x.2 ∈ N x.1) →
    ∑ x ∈ F, flatness s t x ^ 2 * 2 ^ x.1 ≤ CJ * ∑ i, dist (s i) (t i)
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 8000000
  m_le : (2 : ℝ) ^ (-m) ≤ ε / 8
  near_q : ∀ j x y, IsPair N m j x y → q x y ∈ N j ∧ dist x (q x y) ≤ 2 * 2 ^ j

theorem two_zpow_pos (j : ℤ) : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j

theorem isPair_cls {N : ℤ → Finset 𝔼} {m : ℤ} {a b : 𝔼} (h : ∃ j, IsPair N m j a b) :
    IsPair N m (cls N m a b) a b :=
  Classical.epsilon_spec h

theorem flatness_nonneg (s t : Fin n → 𝔼) (x : ℤ × 𝔼) : 0 ≤ flatness s t x :=
  Real.sInf_nonneg fun _ h ↦ h.1

theorem exists_tube_of_thin {s t : Fin n → 𝔼} {ε : ℝ} {u : 𝔼} (hu : ‖u‖ = 1) (hε : ε ≤ 1 / 8000000) {x : ℤ × 𝔼}
    (h : Thin s t ε x) :
    ∃ v, Tube ((⋃ i, segment ℝ (s i) (t i)) ∩ closedBall x.2 (1000 * 2 ^ x.1)) v (2 ^ x.1 / 1000) := by
  have hD := two_zpow_pos x.1
  obtain ⟨v, hv⟩ := exists_tube_of_beta_lt (q := x.2) (r := 1000 * 2 ^ x.1) (D := 2 ^ x.1) hu
    (mul_nonneg (by norm_num) hD.le) hD h
  have h1 : √ε ≤ 1 / 20 := Real.sqrt_le_iff.2 ⟨by norm_num, hε.trans (by norm_num)⟩
  have h2 := mul_le_mul_of_nonneg_right h1 hD.le
  exact ⟨v, hv.le (by linarith)⟩

namespace Setting

variable {P : Finset (EuclideanSpace ℝ (Fin d))} {N : ℤ → Finset (EuclideanSpace ℝ (Fin d))}
  {s t : Fin n → EuclideanSpace ℝ (Fin d)} {CJ ε : ℝ} {m : ℤ}
  {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **First kind.** The scales of the places where the set is not flat. -/
theorem sum_le_of_not_thin (S : Setting P N s t CJ ε m q) (F : Finset (ℤ × 𝔼)) (hF : ∀ x ∈ F, x.2 ∈ N x.1)
    (h : ∀ x ∈ F, ¬Thin s t ε x) :
    ∑ x ∈ F, (2 : ℝ) ^ x.1 ≤ 10000 * ε⁻¹ * (CJ * ∑ i, dist (s i) (t i)) := by
  have hε : 0 < ε⁻¹ := inv_pos.2 S.ε_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (S.jones F hF) (by linarith))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have h2 : √ε / 100 ≤ flatness s t x := not_lt.1 (h x hx)
  have h3 := pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg ε) (by norm_num)) h2 2
  rw [div_pow, Real.sq_sqrt S.ε_pos.le] at h3
  have h4 : ε⁻¹ * ε = 1 := inv_mul_cancel₀ S.ε_pos.ne'
  have h5 := mul_le_mul_of_nonneg_left h3 hε.le
  have h6 : 1 / 10000 ≤ ε⁻¹ * flatness s t x ^ 2 := by
    refine le_trans (le_of_eq ?_) h5
    rw [← mul_div_assoc, h4]
    norm_num
  have h7 := mul_le_mul_of_nonneg_right h6 (two_zpow_pos x.1).le
  linarith

/-- The pairs with their places, as a system of hops. -/
noncomputable def hopSystem (S : Setting P N s t CJ ε m q) : HopSystem 𝔼 where
  pair a b := ∃ j, IsPair N m j a b
  pts := (P : Set 𝔼)
  place a b := (cls N m a b, q a b)
  w x := flatness s t x ^ 2 * 2 ^ x.1
  K := 22
  ε := ε
  left_mem h := Finset.mem_coe.2 (S.net.subset _ (isPair_cls h).left_mem)
  right_mem h := Finset.mem_coe.2 (S.net.subset _ (isPair_cls h).right_mem)
  scale_le h := (isPair_cls h).le_dist
  lt_scale h := (isPair_cls h).dist_lt.trans_eq (two_zpow_add_one _)
  dist_place h := (S.near_q _ _ _ (isPair_cls h)).2
  w_nonneg x := mul_nonneg (sq_nonneg _) (two_zpow_pos x.1).le
  K_nonneg := by norm_num
  ε_pos := S.ε_pos
  small := by linarith [S.ε_le]

theorem exists_isPair (S : Setting P N s t CJ ε m q) {j : ℤ} {x y : 𝔼} (hx : x ∈ N (j - m)) (hy : y ∈ N (j - m))
    (h0 : 0 < dist x y) (h : dist x y < 2 ^ (j + 1)) : ∃ i, IsPair N m i x y := by
  obtain ⟨i, h1, h2⟩ := exists_mem_Ico_zpow h0 (one_lt_two (α := ℝ))
  have h3 : i < j + 1 := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 (h1.trans_lt h)
  have h4 := S.net.anti (i - m) (j - m) (by linarith)
  exact ⟨i, h4 hx, h4 hy, h1, h2⟩

/-- The detour over a point in the middle is of second order in the flatness. -/
theorem detour_le (hε : ε ≤ 1 / 8000000) {x : ℤ × 𝔼} (h : Thin s t ε x) {a p b : 𝔼}
    (ha : a ∈ (⋃ i, segment ℝ (s i) (t i)) ∩ closedBall x.2 (1000 * 2 ^ x.1))
    (hp : p ∈ (⋃ i, segment ℝ (s i) (t i)) ∩ closedBall x.2 (1000 * 2 ^ x.1))
    (hb : b ∈ (⋃ i, segment ℝ (s i) (t i)) ∩ closedBall x.2 (1000 * 2 ^ x.1)) (hab : (2 : ℝ) ^ x.1 ≤ dist a b)
    (h1 : 1 / 5 * dist a b ^ 2 ≤ (inner ℝ (p - a) (b - a) : ℝ))
    (h2 : (inner ℝ (p - a) (b - a) : ℝ) ≤ 4 / 5 * dist a b ^ 2) :
    dist a p + dist p b ≤ dist a b + 22 * (flatness s t x ^ 2 * 2 ^ x.1) := by
  have hD := two_zpow_pos x.1
  have hL0 : 0 < dist a b := by linarith
  by_contra! h3
  have hcont : Continuous fun c : ℝ ↦ dist a b + 22 * (c ^ 2 * 2 ^ x.1) :=
    continuous_const.add (continuous_const.mul ((continuous_id.pow 2).mul continuous_const))
  have h4 : ∀ᶠ c in 𝓝 (flatness s t x), dist a b + 22 * (c ^ 2 * 2 ^ x.1) < dist a p + dist p b :=
    (hcont.tendsto (flatness s t x)).eventually_lt_const h3
  have h5 : ∀ᶠ c in 𝓝[>] (flatness s t x), dist a b + 22 * (c ^ 2 * 2 ^ x.1) < dist a p + dist p b ∧
      c ∈ Ioo (flatness s t x) (√ε / 100) := by
    filter_upwards [h4.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT h] with c h6 h7
    exact ⟨h6, h7⟩
  obtain ⟨c, h6, h7, h8⟩ := h5.exists
  have hc : 0 < c := (flatness_nonneg s t x).trans_lt h7
  obtain ⟨u, hu⟩ := exists_unit hL0
  obtain ⟨v, hv⟩ := exists_tube_of_beta_lt (q := x.2) (r := 1000 * 2 ^ x.1) (D := 2 ^ x.1) hu
    (mul_nonneg (by norm_num) hD.le) hD h7
  have h9 : √ε ≤ 1 / 20 := Real.sqrt_le_iff.2 ⟨by norm_num, hε.trans (by norm_num)⟩
  have h10 : c * 2 ^ x.1 ≤ 1 / 2000 * 2 ^ x.1 := mul_le_mul_of_nonneg_right (by linarith) hD.le
  have h11 := mul_pos hc hD
  obtain ⟨g1, g2, g3, -, -⟩ := hv.middle ha hp hb (by linarith) (by linarith) hL0 h1 h2
  have h12 := hv.dist_add_dist_le ha hp hb (by linarith) g1 g2 g3
  have h13 : (2 * (c * 2 ^ x.1)) ^ 2 / (19 / 100 * dist a b) ≤ 22 * (c ^ 2 * 2 ^ x.1) := by
    refine (div_le_iff₀ (by linarith)).2 ?_
    have h14 : 0 ≤ c ^ 2 * 2 ^ x.1 := mul_nonneg (sq_nonneg c) hD.le
    have h15 := mul_le_mul_of_nonneg_left hab h14
    have h16 := mul_nonneg h14 hD.le
    linarith
  linarith

/-- If a pair has no gap, then there is a point of the fine net in the middle. -/
theorem exists_middle (S : Setting P N s t CJ ε m q) {j : ℤ} {a b c : 𝔼} (hj : IsPair N m j a b)
    (hgap : ¬IsGap P (j, c) a b) :
    ∃ p ∈ N (j - m), dist p c ≤ 1000 * 2 ^ j ∧ 1 / 5 * dist a b ^ 2 ≤ (inner ℝ (p - a) (b - a) : ℝ) ∧
      (inner ℝ (p - a) (b - a) : ℝ) ≤ 4 / 5 * dist a b ^ 2 := by
  obtain ⟨w, hw, h1, h2, h3⟩ : ∃ w ∈ P, dist w c ≤ 999 * 2 ^ j ∧
      1 / 4 * dist a b ^ 2 ≤ (inner ℝ (w - a) (b - a) : ℝ) ∧
      (inner ℝ (w - a) (b - a) : ℝ) ≤ 3 / 4 * dist a b ^ 2 := by
    by_contra! h
    exact hgap h
  have hD := two_zpow_pos j
  have hL := hj.le_dist
  obtain ⟨p, hp, hwp⟩ := S.net.dense (j - m) w hw
  have hwp' : dist w p ≤ 2 ^ j / 1000 := by
    have e : (2 : ℝ) ^ (j - m + 1) = 2 * (2 ^ j * 2 ^ (-m)) := by
      rw [two_zpow_add_one, sub_eq_add_neg, zpow_add₀ (two_ne_zero' ℝ)]
    have h4 := mul_le_mul_of_nonneg_left S.m_le hD.le
    have h5 := mul_le_mul_of_nonneg_left S.ε_le hD.le
    rw [e] at hwp
    linarith
  have h6 : |(inner ℝ (p - a) (b - a) : ℝ) - inner ℝ (w - a) (b - a)| ≤ 1 / 1000 * dist a b ^ 2 := by
    refine (abs_inner_sub_inner_le a b p w).trans ?_
    have h7 : dist w p * dist a b ≤ dist a b / 1000 * dist a b :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    linarith
  have h7 := abs_le.1 h6
  have hL2 : 0 ≤ dist a b ^ 2 := sq_nonneg _
  exact ⟨p, hp, by linarith [dist_triangle_left p c w], by linarith [h7.1], by linarith [h7.2]⟩

set_option maxHeartbeats 1000000 in
/-- At a flat place one can travel over a point of the net in the middle. -/
theorem exists_between (S : Setting P N s t CJ ε m q) {j : ℤ} {a b c : 𝔼} (hj : IsPair N m j a b)
    (hac : dist a c ≤ 2 * 2 ^ j) (hthin : Thin s t ε (j, c)) (hgap : ¬IsGap P (j, c) a b) :
    ∃ p ∈ N (j - m), (19 / 100 * dist a b ≤ dist a p ∧ dist a p ≤ 81 / 100 * dist a b) ∧
      (19 / 100 * dist a b ≤ dist p b ∧ dist p b ≤ 81 / 100 * dist a b) ∧
      dist a p + dist p b ≤ dist a b + 22 * (flatness s t (j, c) ^ 2 * 2 ^ j) ∧
      (inner ℝ (a - p) (b - p) : ℝ) ≤ 0 ∧
      (∀ y ∈ P, 19 / 100 * dist a b ≤ dist a y → dist a y ≤ dist a b →
        (inner ℝ (b - a) (y - a) : ℝ) ≤ 0 → (inner ℝ (p - a) (y - a) : ℝ) ≤ 0) ∧
      ∀ y ∈ P, 19 / 100 * dist a b ≤ dist b y → dist b y ≤ dist a b →
        (inner ℝ (a - b) (y - b) : ℝ) ≤ 0 → (inner ℝ (p - b) (y - b) : ℝ) ≤ 0 := by
  have hD := two_zpow_pos j
  have hL := hj.le_dist
  have hL' := hj.dist_lt
  rw [two_zpow_add_one] at hL'
  have hL0 : 0 < dist a b := by linarith
  obtain ⟨p, hp, h1, h2, h3⟩ := S.exists_middle hj hgap
  have hin : ∀ z ∈ P, dist z c ≤ 1000 * 2 ^ j →
      z ∈ (⋃ i, segment ℝ (s i) (t i)) ∩ closedBall c (1000 * 2 ^ j) :=
    fun z hz h4 ↦ ⟨S.cover (Finset.mem_coe.2 hz), mem_closedBall.2 h4⟩
  have hbc : dist b c ≤ 4 * 2 ^ j := by linarith [dist_triangle_left b c a]
  have haS := hin a (S.net.subset _ hj.left_mem) (by linarith)
  have hbS := hin b (S.net.subset _ hj.right_mem) (by linarith)
  have hpS := hin p (S.net.subset _ hp) h1
  obtain ⟨u, hu⟩ := exists_unit hL0
  obtain ⟨v, ht⟩ : ∃ v, Tube ((⋃ i, segment ℝ (s i) (t i)) ∩ closedBall c (1000 * 2 ^ j)) v (2 ^ j / 1000) :=
    exists_tube_of_thin (x := (j, c)) hu S.ε_le hthin
  have hδ : (0 : ℝ) < 2 ^ j / 1000 := by linarith
  have h4 : dist a p + dist p b ≤ dist a b + 22 * (flatness s t (j, c) ^ 2 * 2 ^ j) :=
    detour_le (x := (j, c)) S.ε_le hthin haS hpS hbS hL h2 h3
  obtain ⟨g1, g2, g3, g4, g5⟩ := ht.between hδ haS hpS hbS (by linarith) h2 h3
  refine ⟨p, hp, g1, g2, h4, g3, fun y hy h5 h6 h7 ↦ g4 y (hin y hy ?_) h5 h7,
    fun y hy h5 h6 h7 ↦ g5 y (hin y hy ?_) h5 h7⟩
  · linarith [dist_triangle_left y c a, h6]
  · linarith [dist_triangle_left y c b, h6]

/-- At a flat place the bend is small compared with the distance. -/
theorem flatness_sq_le (S : Setting P N s t CJ ε m q) {j : ℤ} {c : 𝔼} (hthin : Thin s t ε (j, c)) {L : ℝ}
    (hL : (2 : ℝ) ^ j ≤ L) : flatness s t (j, c) ^ 2 * 2 ^ j ≤ ε * L := by
  have hD := two_zpow_pos j
  have h1 : flatness s t (j, c) ≤ √ε / 100 := le_of_lt hthin
  have h2 : flatness s t (j, c) ^ 2 ≤ 1 / 10000 * ε := by
    refine (pow_le_pow_left₀ (flatness_nonneg s t (j, c)) h1 2).trans_eq ?_
    rw [div_pow, Real.sq_sqrt S.ε_pos.le]
    ring
  have h3 := mul_le_mul_of_nonneg_right h2 hD.le
  have h4 := mul_le_mul_of_nonneg_left hL S.ε_pos.le
  have h5 := mul_pos S.ε_pos hD
  linarith

/-- A pair at a flat place that has a point of `P` in the middle can be split. -/
theorem exists_split (S : Setting P N s t CJ ε m q) {a b : 𝔼} (hab : ∃ j, IsPair N m j a b)
    (hthin : Thin s t ε (cls N m a b, q a b)) (hgap : ¬IsGap P (cls N m a b, q a b) a b) :
    ∃ p, S.hopSystem.IsSplit a p b ∧ (∃ j, IsPair N m j a p) ∧ ∃ j, IsPair N m j p b := by
  have hj := isPair_cls hab
  obtain ⟨p, hp, ⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7, h8⟩ := S.exists_between hj (S.near_q _ a b hj).2 hthin hgap
  have hlt := hj.dist_lt
  have h0 : 0 < dist a b := (two_zpow_pos _).trans_le hj.le_dist
  have h9 := S.flatness_sq_le hthin hj.le_dist
  exact ⟨p, ⟨h1, h2, h3, h4, h5, h9, h6, fun y hy ↦ h7 y (Finset.mem_coe.1 hy),
    fun y hy ↦ h8 y (Finset.mem_coe.1 hy)⟩, S.exists_isPair hj.left_mem hp (by linarith) (by linarith),
    S.exists_isPair hp hj.right_mem (by linarith) (by linarith)⟩

/-- A tree of hops gives a route. -/
theorem exists_route (S : Setting P N s t CJ ε m q) {J : Set (ℤ × 𝔼)} {I : Finset (ℤ × 𝔼)} (hJ : ∀ x ∈ J, x ∈ I)
    {a b : 𝔼} {σ : Multiset (ℤ × 𝔼)} (h : S.hopSystem.HopTree J a b σ) :
    ∃ l, HopRoute N m q I a b l ∧ l ≤ dist a b + S.hopSystem.K * S.hopSystem.wt σ := by
  induction h with
  | @leaf a b hG h =>
    have hG' : ∃ j, IsPair N m j a b := hG
    have h' : (cls N m a b, q a b) ∈ J := h
    refine ⟨dist a b, .hop (isPair_cls hG') (hJ _ h'), ?_⟩
    rw [S.hopSystem.wt_zero]
    linarith
  | @node a p b σ τ _ _ hs _ _ _ _ ih₁ ih₂ =>
    obtain ⟨l, h1, h2⟩ := ih₁
    obtain ⟨l', h3, h4⟩ := ih₂
    refine ⟨l + l', .trans h1 h3, ?_⟩
    rw [S.hopSystem.K_mul_wt_node]
    linarith [hs.add_le]

end Setting

/-- A place of the second kind: flat, with a gap. -/
structure GapPlace (P : Finset (EuclideanSpace ℝ (Fin d))) (N : ℤ → Finset 𝔼) (s t : Fin n → 𝔼) (ε : ℝ) (x : ℤ × 𝔼) :
    Prop where
  mem : x.2 ∈ N x.1
  thin : Thin s t ε x
  gap : ∃ a ∈ P, ∃ b ∈ P, dist a x.2 ≤ 2 * 2 ^ x.1 ∧ (2 : ℝ) ^ x.1 ≤ dist a b ∧ dist a b ≤ 2 * 2 ^ x.1 ∧ IsGap P x a b

/-- The segment `[s i, t i]` is near the place `x` and has about the same scale. -/
def Crosses (s t : Fin n → 𝔼) (x : ℤ × 𝔼) (i : Fin n) : Prop :=
  3 / 10 * 2 ^ x.1 ≤ dist (s i) (t i) ∧ dist x.2 (s i) ≤ 25 * 2 ^ x.1

/-- The place `y` has the first larger scale at which the set is not flat near `x`. -/
def Star (N : ℤ → Finset 𝔼) (s t : Fin n → 𝔼) (ε : ℝ) (x y : ℤ × 𝔼) : Prop :=
  x.1 < y.1 ∧ y.2 ∈ N y.1 ∧ dist x.2 y.2 ≤ 2 * 2 ^ y.1 ∧ ¬Thin s t ε y ∧
    ∃ a b : 𝔼, b ∈ (⋃ i, segment ℝ (s i) (t i)) ∧ dist a x.2 ≤ 4 * 2 ^ x.1 ∧ dist b x.2 ≤ 4 * 2 ^ x.1 ∧
      ∀ k, x.1 ≤ k → k < y.1 → ∃ G, Parts (⋃ i, segment ℝ (s i) (t i)) x.2 (2 ^ k) G ∧ a ∈ G ∧ b ∉ G

theorem GapPlace.crosses_or_star {P : Finset 𝔼} {N : ℤ → Finset 𝔼} {s t : Fin n → 𝔼} {CJ ε : ℝ} {m : ℤ}
    {q : 𝔼 → 𝔼 → 𝔼} (S : Setting P N s t CJ ε m q) {x : ℤ × 𝔼} (hx : GapPlace P N s t ε x) :
    (∃ i, Crosses s t x i) ∨ ∃ y, Star N s t ε x y := by
  obtain ⟨a, ha, b, hb, haq, hab, hab', hgap⟩ := hx.gap
  have hD := two_zpow_pos x.1
  have hq := S.net.subset _ hx.mem
  obtain ⟨u, hu⟩ := exists_unit (lt_of_lt_of_le hD hab)
  rcases gap_cases (P := (P : Set 𝔼)) (fun i ↦ Finset.mem_coe.2 (S.left i)) (fun i ↦ Finset.mem_coe.2 (S.right i))
    S.cover (fun i w hw ↦ S.tri i w (Finset.mem_coe.1 hw)) hD (Finset.mem_coe.2 hq) (Finset.mem_coe.2 ha)
    (Finset.mem_coe.2 hb) haq hab hab' (exists_tube_of_thin hu S.ε_le hx.thin)
    (fun w hw ↦ hgap w (Finset.mem_coe.1 hw)) with ⟨i, h1, -, h2⟩ | ⟨G, h1, h2, h3⟩
  · exact Or.inl ⟨i, h1, h2⟩
  right
  have hbq : dist b x.2 ≤ 4 * 2 ^ x.1 := by linarith [dist_triangle_left b x.2 a]
  have hqΓ := S.cover (Finset.mem_coe.2 hq)
  have hbΓ := S.cover (Finset.mem_coe.2 hb)
  have hcomp := isCompact_iUnion_segment s t
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall x.2
  choose y hy hy' using fun i : ℤ ↦ S.net.dense i x.2 hq
  obtain ⟨i, h4, h5, h6⟩ := exists_not_flat hcomp.isClosed S.conn (fun z hz ↦ mem_closedBall.1 (hR hz)) hqΓ h1 h2 hbΓ
    h3 hbq (fun i ↦ Thin s t ε (i, y i)) (by
      intro i _ h
      obtain ⟨v, hv⟩ := exists_tube_of_thin hu S.ε_le h
      refine ⟨v, hv.mono fun z hz ↦ ⟨hz.1, mem_closedBall.2 ?_⟩⟩
      have h7 := mem_closedBall.1 hz.2
      have h8 := hy' i
      rw [two_zpow_add_one] at h8
      have h9 : dist z (y i) ≤ 1000 * 2 ^ i := by linarith [dist_triangle z x.2 (y i), two_zpow_pos i]
      exact h9)
  have h7 := hy' i
  rw [two_zpow_add_one] at h7
  exact ⟨(i, y i), h4, hy i, h7, h5, a, b, hbΓ, by linarith, hbq, h6⟩

variable (d) in
/-- The scales of the places whose gap is crossed by a segment. -/
theorem exists_sum_crosses : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (s t : Fin n → 𝔼) (F : Finset (ℤ × 𝔼)),
    (∀ x ∈ F, ∀ y ∈ F, x.1 = y.1 → x ≠ y → (2 : ℝ) ^ x.1 ≤ dist x.2 y.2) → (∀ x ∈ F, ∃ i, Crosses s t x i) →
      ∑ x ∈ F, (2 : ℝ) ^ x.1 ≤ C * ∑ i, dist (s i) (t i) := by
  classical
  obtain ⟨C, hC, h⟩ := exists_sum_le 𝔼 50
  refine ⟨4 * C, by linarith, fun n s t F hsep hF ↦ ?_⟩
  have hnn : ∀ x : ℤ × 𝔼, (0 : ℝ) ≤ 2 ^ x.1 := fun x ↦ (two_zpow_pos x.1).le
  have hsub : F ⊆ Finset.univ.biUnion fun i ↦ F.filter fun x ↦ Crosses s t x i := by
    intro x hx
    obtain ⟨i, hi⟩ := hF x hx
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨hx, hi⟩⟩
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hnn x) ?_
  refine le_trans (sum_biUnion_le _ _ hnn) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h0 : 0 ≤ dist (s i) (t i) := dist_nonneg
  have h1 := h (F.filter fun x ↦ Crosses s t x i) (10 / 3 * dist (s i) (t i)) (by linarith)
    (fun x hx y hy ↦ hsep x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1)
    (fun x hx y hy hxy ↦ by
      have h2 := (Finset.mem_filter.1 hx).2.2
      have h3 := (Finset.mem_filter.1 hy).2.2
      rw [← hxy] at h3
      have h4 : dist x.2 y.2 ≤ 50 * 2 ^ x.1 := by linarith [dist_triangle_right x.2 y.2 (s i)]
      exact h4)
    (fun x hx ↦ by linarith [(Finset.mem_filter.1 hx).2.1])
  linarith [mul_nonneg hC h0]

/-- Two places of the same class that are charged to the same place are close to each other. -/
theorem dist_le_of_star {P : Finset 𝔼} {N : ℤ → Finset 𝔼} {s t : Fin n → 𝔼} {CJ ε : ℝ} {m : ℤ} {q : 𝔼 → 𝔼 → 𝔼}
    (S : Setting P N s t CJ ε m q) {x x' y : ℤ × 𝔼} (hx : x.2 ∈ N x.1) (hx' : x'.2 ∈ N x'.1) (h : Star N s t ε x y)
    (h' : Star N s t ε x' y) (hxx : x.1 = x'.1) : dist x.2 x'.2 ≤ 25 * 2 ^ x.1 := by
  obtain ⟨h1, -, h2, -, a, b, h3, -, -, h4⟩ := h
  obtain ⟨-, -, h2', -, a', b', h3', h5, h6, h4'⟩ := h'
  rw [← hxx] at h4' h5 h6
  have h7 := S.cover (Finset.mem_coe.2 (S.net.subset _ hx))
  have h8 := S.cover (Finset.mem_coe.2 (S.net.subset _ hx'))
  rw [dist_comm]
  exact dist_le_of_not_flat S.conn h7 h8 h1 h4 h4' h3 h3' h5 h6 (by linarith [dist_triangle_right x'.2 x.2 y.2])

variable (d) in
/-- The scales of the places that are charged to a place where the set is not flat. -/
theorem exists_sum_star : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (P : Finset 𝔼) (N : ℤ → Finset 𝔼) (s t : Fin n → 𝔼) (CJ ε : ℝ)
    (m : ℤ) (q : 𝔼 → 𝔼 → 𝔼), Setting P N s t CJ ε m q → ∀ F : Finset (ℤ × 𝔼), (∀ x ∈ F, x.2 ∈ N x.1) →
      (∀ x ∈ F, ∃ y, Star N s t ε x y) →
        ∑ x ∈ F, (2 : ℝ) ^ x.1 ≤ C * (10000 * ε⁻¹ * (CJ * ∑ i, dist (s i) (t i))) := by
  classical
  obtain ⟨C, hC, h⟩ := exists_sum_le 𝔼 25
  refine ⟨C, hC, fun n P N s t CJ ε m q S F hF hstar ↦ ?_⟩
  choose! f hf using hstar
  have h1 : ∀ y ∈ F.image f, ∑ x ∈ F with f x = y, (2 : ℝ) ^ x.1 ≤ C * 2 ^ y.1 := by
    intro y _
    have h2 : ∀ x ∈ F.filter fun x ↦ f x = y, x ∈ F ∧ Star N s t ε x y := by
      intro x hx
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hx
      have h5 := hf x h3
      rw [h4] at h5
      exact ⟨h3, h5⟩
    exact h _ (2 ^ y.1) (two_zpow_pos y.1).le
      (fun x hx x' hx' ↦ S.net.le_dist (hF x (h2 x hx).1) (hF x' (h2 x' hx').1))
      (fun x hx x' hx' hxx ↦ dist_le_of_star S (hF x (h2 x hx).1) (hF x' (h2 x' hx').1) (h2 x hx).2 (h2 x' hx').2 hxx)
      fun x hx ↦ zpow_le_zpow_right₀ one_le_two (h2 x hx).2.1.le
  rw [← Finset.sum_fiberwise_of_maps_to fun x hx ↦ Finset.mem_image_of_mem f hx]
  refine le_trans (Finset.sum_le_sum h1) ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (S.sum_le_of_not_thin _ (fun y hy ↦ ?_) fun y hy ↦ ?_) hC
  · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hy
    rw [← hxy]
    exact (hf x hx).2.1
  · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hy
    rw [← hxy]
    exact (hf x hx).2.2.2.1

variable (d) in
/-- **Second kind.** The scales of the flat places with a gap. -/
theorem exists_sum_gaps : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (P : Finset 𝔼) (N : ℤ → Finset 𝔼) (s t : Fin n → 𝔼) (CJ ε : ℝ)
    (m : ℤ) (q : 𝔼 → 𝔼 → 𝔼), Setting P N s t CJ ε m q → ∀ F : Finset (ℤ × 𝔼), (∀ x ∈ F, GapPlace P N s t ε x) →
      ∑ x ∈ F, (2 : ℝ) ^ x.1 ≤
        C * (∑ i, dist (s i) (t i) + 10000 * ε⁻¹ * (CJ * ∑ i, dist (s i) (t i))) := by
  classical
  obtain ⟨C₁, hC₁, h₁⟩ := exists_sum_crosses d
  obtain ⟨C₂, hC₂, h₂⟩ := exists_sum_star d
  refine ⟨C₁ + C₂, by linarith, fun n P N s t CJ ε m q S F hF ↦ ?_⟩
  have h3 := h₁ n s t (F.filter fun x ↦ ∃ i, Crosses s t x i)
    (fun x hx y hy ↦ S.net.le_dist (hF x (Finset.mem_filter.1 hx).1).mem (hF y (Finset.mem_filter.1 hy).1).mem)
    fun x hx ↦ (Finset.mem_filter.1 hx).2
  have h4 := h₂ n P N s t CJ ε m q S (F.filter fun x ↦ ¬∃ i, Crosses s t x i)
    (fun x hx ↦ (hF x (Finset.mem_filter.1 hx).1).mem)
    fun x hx ↦ ((hF x (Finset.mem_filter.1 hx).1).crosses_or_star S).resolve_left (Finset.mem_filter.1 hx).2
  have h5 := Finset.sum_filter_add_sum_filter_not F (fun x ↦ ∃ i, Crosses s t x i) fun x ↦ (2 : ℝ) ^ x.1
  have hM : 0 ≤ ∑ i, dist (s i) (t i) := Finset.sum_nonneg fun i _ ↦ dist_nonneg
  have hJ : 0 ≤ CJ * ∑ i, dist (s i) (t i) := by
    have h6 := S.jones ∅ fun x hx ↦ absurd hx (Finset.notMem_empty x)
    rwa [Finset.sum_empty] at h6
  have hY : 0 ≤ 10000 * ε⁻¹ * (CJ * ∑ i, dist (s i) (t i)) :=
    mul_nonneg (mul_nonneg (by norm_num) (inv_pos.2 S.ε_pos).le) hJ
  linarith [mul_nonneg hC₁ hY, mul_nonneg hC₂ hM]

/-- The place `y` is in the neighbourhood of the place `x`: near `x`, and of one of the classes `x.1, ..., x.1 + 7`. -/
def Near (N : ℤ → Finset 𝔼) (x y : ℤ × 𝔼) : Prop :=
  x.1 ≤ y.1 ∧ y.1 ≤ x.1 + 7 ∧ y.2 ∈ N y.1 ∧ dist y.2 x.2 ≤ 1024 * 2 ^ x.1

theorem exists_finset_near (N : ℤ → Finset 𝔼) (x : ℤ × 𝔼) : ∃ V : Finset (ℤ × 𝔼), ∀ y, y ∈ V ↔ Near N x y := by
  classical
  refine ⟨(Finset.Icc x.1 (x.1 + 7)).biUnion fun i ↦
    ((N i).filter fun z ↦ dist z x.2 ≤ 1024 * 2 ^ x.1).image fun z ↦ (i, z), fun y ↦ ?_⟩
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi, h⟩
    obtain ⟨z, hz, h'⟩ := Finset.mem_image.1 h
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hz
    obtain ⟨h4, h5⟩ := Finset.mem_Icc.1 hi
    rw [← h']
    exact ⟨h4, h5, h2, h3⟩
  · rintro ⟨h2, h3, h4, h5⟩
    exact ⟨y.1, Finset.mem_Icc.2 ⟨h2, h3⟩, Finset.mem_image.2 ⟨y.2, Finset.mem_filter.2 ⟨h4, h5⟩, rfl⟩⟩

variable (d) in
/-- The scales in the neighbourhood of a place add up to at most a constant times the scale of this place. -/
theorem exists_sum_near : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Finset 𝔼) (N : ℤ → Finset 𝔼), IsNet P N →
    ∀ (x : ℤ × 𝔼) (V : Finset (ℤ × 𝔼)), (∀ y ∈ V, Near N x y) → ∑ y ∈ V, (2 : ℝ) ^ y.1 ≤ C * 2 ^ x.1 := by
  obtain ⟨C, hC, h⟩ := exists_sum_le 𝔼 2048
  refine ⟨128 * C, by linarith, fun P N hN x V hV ↦ ?_⟩
  have hD := two_zpow_pos x.1
  have h1 := h V (128 * 2 ^ x.1) (by linarith) (fun y hy z hz ↦ hN.le_dist (hV y hy).2.2.1 (hV z hz).2.2.1)
    (fun y hy z hz _ ↦ by
      have h2 : (2 : ℝ) ^ x.1 ≤ 2 ^ y.1 := zpow_le_zpow_right₀ one_le_two (hV y hy).1
      have h3 : dist y.2 z.2 ≤ 2048 * 2 ^ y.1 := by
        linarith [dist_triangle_right y.2 z.2 x.2, (hV y hy).2.2.2, (hV z hz).2.2.2]
      exact h3)
    (fun y hy ↦ by
      have h2 : (2 : ℝ) ^ y.1 ≤ 2 ^ (x.1 + 7) := zpow_le_zpow_right₀ one_le_two (hV y hy).2.1
      have h3 : (2 : ℝ) ^ (x.1 + 7) = 128 * 2 ^ x.1 := by
        rw [zpow_add₀ (two_ne_zero' ℝ), mul_comm]
        norm_num
      linarith)
  linarith

/-- The place `x` is the place of a pair, and it is not flat or has a gap. -/
def IsFirst (P : Finset 𝔼) (N : ℤ → Finset 𝔼) (s t : Fin n → 𝔼) (ε : ℝ) (m : ℤ) (q : 𝔼 → 𝔼 → 𝔼) (x : ℤ × 𝔼) : Prop :=
  (∃ a b, (∃ j, IsPair N m j a b) ∧ (cls N m a b, q a b) = x) ∧ (¬Thin s t ε x ∨ GapPlace P N s t ε x)

namespace Setting

variable {P : Finset (EuclideanSpace ℝ (Fin d))} {N : ℤ → Finset (EuclideanSpace ℝ (Fin d))}
  {s t : Fin n → EuclideanSpace ℝ (Fin d)} {CJ ε : ℝ} {m : ℤ}
  {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- There are only finitely many pairs. -/
theorem exists_pairs (S : Setting P N s t CJ ε m q) :
    ∃ T : Finset (𝔼 × 𝔼), ∀ u v, (∃ j, IsPair N m j u v) ↔ (u, v) ∈ T := by
  classical
  refine ⟨(P ×ˢ P).filter fun e ↦ ∃ j, IsPair N m j e.1 e.2,
    fun u v ↦ ⟨fun h ↦ ?_, fun h ↦ (Finset.mem_filter.1 h).2⟩⟩
  obtain ⟨j, hj⟩ := h
  exact Finset.mem_filter.2
    ⟨Finset.mem_product.2 ⟨S.net.subset _ hj.left_mem, S.net.subset _ hj.right_mem⟩, j, hj⟩

/-- There are only finitely many places of the first two kinds. -/
theorem exists_first (S : Setting P N s t CJ ε m q) :
    ∃ I₀ : Finset (ℤ × 𝔼), ∀ x, x ∈ I₀ ↔ IsFirst P N s t ε m q x := by
  classical
  obtain ⟨T, hT⟩ := S.exists_pairs
  refine ⟨(T.image fun e ↦ (cls N m e.1 e.2, q e.1 e.2)).filter fun x ↦ ¬Thin s t ε x ∨ GapPlace P N s t ε x,
    fun x ↦ ?_⟩
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨e, he, h⟩, h'⟩
    exact ⟨⟨e.1, e.2, (hT e.1 e.2).2 he, h⟩, h'⟩
  · rintro ⟨⟨a, b, h, h'⟩, h''⟩
    exact ⟨⟨(a, b), (hT a b).1 h, h'⟩, h''⟩

/-- A pair whose place is not of the first two kinds can be split. -/
theorem exists_split_of_not_first (S : Setting P N s t CJ ε m q) {a b : 𝔼} (hab : ∃ j, IsPair N m j a b)
    (h : ¬IsFirst P N s t ε m q (cls N m a b, q a b)) :
    ∃ p, S.hopSystem.IsSplit a p b ∧ (∃ j, IsPair N m j a p) ∧ ∃ j, IsPair N m j p b := by
  have h1 : ¬(¬Thin s t ε (cls N m a b, q a b) ∨ GapPlace P N s t ε (cls N m a b, q a b)) :=
    fun h2 ↦ h ⟨⟨a, b, hab, rfl⟩, h2⟩
  have hthin : Thin s t ε (cls N m a b, q a b) := by
    by_contra h2
    exact h1 (Or.inl h2)
  refine S.exists_split hab hthin fun hgap ↦ h1 (Or.inr ?_)
  have hj := isPair_cls hab
  have h3 := hj.dist_lt
  rw [two_zpow_add_one] at h3
  exact ⟨(S.near_q _ a b hj).1, hthin, a, S.net.subset _ hj.left_mem, b, S.net.subset _ hj.right_mem,
    (S.near_q _ a b hj).2, hj.le_dist, h3.le, hgap⟩

/-- **Third kind.** There are failed places, the sum of whose scales is bounded, such that all pairs have routes as soon as
roads are built at the places of the first two kinds and in the neighbourhoods of the failed places. -/
theorem exists_failed_places (S : Setting P N s t CJ ε m q) {I₀ : Finset (ℤ × 𝔼)} {U : ℤ × 𝔼 → Finset (ℤ × 𝔼)}
    (hI₀ : ∀ x, x ∈ I₀ ↔ IsFirst P N s t ε m q x) (hU : ∀ x y, y ∈ U x ↔ Near N x y) :
    ∃ Fl : Finset (ℤ × 𝔼), ε * ∑ x ∈ Fl, (2 : ℝ) ^ x.1 ≤ 840 * (CJ * ∑ i, dist (s i) (t i)) ∧
      ∀ I : Finset (ℤ × 𝔼), I₀ ⊆ I → (∀ x ∈ Fl, U x ⊆ I) → ∀ a b, (∃ j, IsPair N m j a b) →
        ∃ l, HopRoute N m q I a b l ∧ l ≤ dist a b + 22 * (ε * dist a b) := by
  obtain ⟨T, hT⟩ := S.exists_pairs
  have hT' : ∀ u v, S.hopSystem.pair u v ↔ (u, v) ∈ T := hT
  have hsplit : ∀ a b, S.hopSystem.pair a b → S.hopSystem.place a b ∉ (I₀ : Set (ℤ × 𝔼)) →
      ∃ p, S.hopSystem.IsSplit a p b ∧ S.hopSystem.pair a p ∧ S.hopSystem.pair p b := by
    intro a b hab h
    have hab' : ∃ j, IsPair N m j a b := hab
    exact S.exists_split_of_not_first hab' fun h1 ↦
      h (Finset.mem_coe.2 ((hI₀ (cls N m a b, q a b)).2 h1))
  have hnear : ∀ a b, S.hopSystem.pair a b → ∀ u v, S.hopSystem.pair u v →
      (S.hopSystem.place a b).1 ≤ (S.hopSystem.place u v).1 →
      (S.hopSystem.place u v).1 ≤ (S.hopSystem.place a b).1 + 7 →
      dist (S.hopSystem.place u v).2 (S.hopSystem.place a b).2 ≤ 1024 * 2 ^ (S.hopSystem.place a b).1 →
      S.hopSystem.place u v ∈ (U (S.hopSystem.place a b) : Set (ℤ × 𝔼)) := by
    intro a b _ u v huv h1 h2 h3
    have huv' : ∃ j, IsPair N m j u v := huv
    have h4 : (S.hopSystem.place u v).2 ∈ N (S.hopSystem.place u v).1 := (S.near_q _ u v (isPair_cls huv')).1
    exact Finset.mem_coe.2 ((hU _ _).2 ⟨h1, h2, h4, h3⟩)
  obtain ⟨Fl, Sf, -, h1, h2, h3⟩ := S.hopSystem.exists_failed T hT' (I₀ : Set (ℤ × 𝔼))
    (fun x ↦ (U x : Set (ℤ × 𝔼))) hsplit hnear
  have h4 : ε * ∑ x ∈ Fl, (2 : ℝ) ^ x.1 ≤ 840 * ∑ y ∈ Sf, flatness s t y ^ 2 * 2 ^ y.1 := h2
  have h5 : ∑ y ∈ Sf, flatness s t y ^ 2 * 2 ^ y.1 ≤ CJ * ∑ i, dist (s i) (t i) := by
    refine S.jones Sf fun y hy ↦ ?_
    obtain ⟨u, v, huv, h6⟩ := h1 y hy
    have huv' : ∃ j, IsPair N m j u v := huv
    rw [← h6]
    exact (S.near_q _ u v (isPair_cls huv')).1
  refine ⟨Fl, by linarith, fun I hI hUI a b hab ↦ ?_⟩
  obtain ⟨σ, h6, h7⟩ := h3 a b hab
  have hJ : ∀ z ∈ (I₀ : Set (ℤ × 𝔼)) ∪ ⋃ x ∈ Fl, (U x : Set (ℤ × 𝔼)), z ∈ I := by
    intro z hz
    rcases (mem_union _ _ _).1 hz with h8 | h8
    · exact hI (Finset.mem_coe.1 h8)
    · obtain ⟨w, hw, h9⟩ := mem_iUnion₂.1 h8
      exact hUI w hw (Finset.mem_coe.1 h9)
  obtain ⟨l, h8, h9⟩ := S.exists_route hJ h6
  refine ⟨l, h8, h9.trans ?_⟩
  have h10 : S.hopSystem.wt σ ≤ ε * dist a b := h7
  have h11 : S.hopSystem.K = 22 := rfl
  rw [h11]
  linarith

end Setting

/-- **Where roads are built.** -/
theorem _root_.LightRoadNetworks.placesForRoads : PlacesForRoads := by
  intro d CJ
  classical
  obtain ⟨C₁, hC₁, h₁⟩ := exists_sum_gaps d
  obtain ⟨C₃, hC₃, h₃⟩ := exists_sum_near d
  refine ⟨1 / 8000000, by norm_num, 22 + (10000 * |CJ| + C₁ * (1 + 10000 * |CJ|) + C₃ * (840 * |CJ|)), ?_⟩
  intro P N hN n s t hs ht hP hconn htri hJ ε m hε hε' hm q hq
  have S : Setting P N s t CJ ε m q := ⟨hN, hs, ht, hP, hconn, htri, hJ, hε, hε', hm, hq⟩
  have hnn : ∀ x : ℤ × EuclideanSpace ℝ (Fin d), (0 : ℝ) ≤ 2 ^ x.1 := fun x ↦ (two_zpow_pos x.1).le
  choose U hU using exists_finset_near N
  obtain ⟨I₀, hI₀⟩ := S.exists_first
  obtain ⟨Fl, h1, h2⟩ := S.exists_failed_places hI₀ hU
  have hmem : ∀ x ∈ I₀, x.2 ∈ N x.1 := by
    intro x hx
    obtain ⟨⟨a, b, hab, h3⟩, -⟩ := (hI₀ x).1 hx
    rw [← h3]
    exact (hq _ a b (isPair_cls hab)).1
  refine ⟨I₀ ∪ Fl.biUnion U, fun x hx ↦ ?_, ?_, fun j x y hxy ↦ ?_⟩
  · rcases Finset.mem_union.1 hx with h | h
    · exact hmem x h
    · obtain ⟨y, -, h3⟩ := Finset.mem_biUnion.1 h
      exact ((hU y x).1 h3).2.2.1
  · have k1 := S.sum_le_of_not_thin (I₀.filter fun x ↦ ¬Thin s t ε x)
      (fun x hx ↦ hmem x (Finset.mem_filter.1 hx).1) fun x hx ↦ (Finset.mem_filter.1 hx).2
    have k2 := h₁ n P N s t CJ ε m q S (I₀.filter fun x ↦ Thin s t ε x) fun x hx ↦
      ((hI₀ x).1 (Finset.mem_filter.1 hx).1).2.resolve_left (not_not.2 (Finset.mem_filter.1 hx).2)
    have k3 := Finset.sum_filter_add_sum_filter_not I₀ (fun x ↦ Thin s t ε x) fun x ↦ (2 : ℝ) ^ x.1
    have k4 := sum_union_le I₀ (Fl.biUnion U) hnn
    have k5 : ∑ x ∈ Fl.biUnion U, (2 : ℝ) ^ x.1 ≤ C₃ * ∑ x ∈ Fl, (2 : ℝ) ^ x.1 := by
      refine le_trans (sum_biUnion_le Fl U hnn) ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ ↦ h₃ P N hN x (U x) fun y hy ↦ (hU x y).1 hy
    have k6 : ∑ x ∈ Fl, (2 : ℝ) ^ x.1 ≤ 840 * (ε⁻¹ * (CJ * ∑ i, dist (s i) (t i))) := by
      have k7 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hε).le
      rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at k7
      linarith
    exact le_of_three_kinds (Finset.sum_nonneg fun i _ ↦ dist_nonneg) ((one_le_inv₀ hε).2 (by linarith)) hC₁ hC₃ k1 k2 k6
      (by linarith)
  · obtain ⟨l, h3, h4⟩ := h2 (I₀ ∪ Fl.biUnion U) (fun w hw ↦ Finset.mem_union_left _ hw)
      (fun z hz w hw ↦ Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, hz, hw⟩)) x y ⟨j, hxy⟩
    refine ⟨l, h3, h4.trans ?_⟩
    have h5 : 0 ≤ ε * dist x y := mul_nonneg hε.le dist_nonneg
    have h6 : 0 ≤ 10000 * |CJ| + C₁ * (1 + 10000 * |CJ|) + C₃ * (840 * |CJ|) := by
      linarith [abs_nonneg CJ, mul_nonneg hC₁ (abs_nonneg CJ), mul_nonneg hC₃ (abs_nonneg CJ)]
    linarith [mul_nonneg h6 h5]

end LightRoadNetworks.Places
