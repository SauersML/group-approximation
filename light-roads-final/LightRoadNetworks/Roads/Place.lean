/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LightRoadNetworks.Roads.Side
public import LightRoadNetworks.Report
/-!
# The roads at one place

At a place `q` of scale `D` there are finitely many pairs of points, all within `4 * D` of `q` and with distances between `D`
and `2 * D`. `exists_place_network` gives a finite set of segments that joins each pair by a way that is longer than the
straight line by at most `C * θ ^ 2 * D`. The total length is at most `C` times the sum over the stages of the length of a box
times the number of road boxes, plus a term for the segments that begin at the points themselves.
-/

@[expose] public section

namespace LightRoadNetworks

variable {d : ℕ}

#report in /-- There are finitely many road boxes. -/
theorem roadBoxes_finite (P V : Finset (EuclideanSpace ℝ (Fin d)))
    (frame : EuclideanSpace ℝ (Fin d) → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (o : Fin d)
    (φ h s D : ℝ) (q : EuclideanSpace ℝ (Fin d)) : (roadBoxes P V frame o φ h s D q).Finite := by
  classical
  refine ((V ×ˢ P).image fun x ↦ (x.1, boxIndex (frame x.1) o h s x.2)).finite_toSet.subset ?_
  rintro ⟨w, n⟩ ⟨hw, a, ha, b, hb, -, -, -, -, -, h⟩
  have hw' : w ∈ V := hw
  rcases h with h | h
  · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(w, a), Finset.mem_product.2 ⟨hw', ha⟩, Prod.ext rfl h.symm⟩)
  · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(w, b), Finset.mem_product.2 ⟨hw', hb⟩, Prod.ext rfl h.symm⟩)

#report in theorem card_image_le_roadBoxes {α : Type*} [DecidableEq (EuclideanSpace ℝ (Fin d) × (Fin d → ℤ))]
    (P V : Finset (EuclideanSpace ℝ (Fin d)))
    (frame : EuclideanSpace ℝ (Fin d) → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (o : Fin d)
    (φ h s D : ℝ) (q : EuclideanSpace ℝ (Fin d)) (T : Finset α) (f : α → EuclideanSpace ℝ (Fin d) × (Fin d → ℤ))
    (hf : ∀ p ∈ T, f p ∈ roadBoxes P V frame o φ h s D q) :
    ((T.image f).card : ℝ) ≤ ((roadBoxes P V frame o φ h s D q).ncard : ℝ) := by
  have h1 : (T.image f).card ≤ (roadBoxes P V frame o φ h s D q).ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun t ht ↦ ?_) (roadBoxes_finite P V frame o φ h s D q)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
    exact hf p hp
  exact_mod_cast h1

#report in /-- The boxes of the last stage are short: `2 ^ (-I)` is at most `2 * θ ^ 2`. -/
theorem half_pow_le {θ : ℝ} {I : ℕ} (hθ : 0 < θ) (hI : θ * (5 / 4) ^ I ≤ 1) (hI' : 4 / 5 ≤ θ * (5 / 4) ^ I) :
    (1 / 2 : ℝ) ^ I ≤ 2 * θ ^ 2 := by
  have h1 : (0 : ℝ) < (4 / 5) ^ I := by positivity
  have h2 : (5 / 4 : ℝ) ^ I * (4 / 5) ^ I = 1 := by
    rw [← mul_pow]
    norm_num
  have h3 : (4 / 5 : ℝ) ^ I ≤ 5 / 4 * θ := by
    have h4 := mul_le_mul_of_nonneg_right hI' h1.le
    rw [mul_assoc, h2, mul_one] at h4
    linarith
  have h5 : θ ≤ 1 := by
    have h6 : (1 : ℝ) ≤ (5 / 4) ^ I := one_le_pow₀ (by norm_num)
    have h7 := mul_le_mul_of_nonneg_left h6 hθ.le
    linarith
  have h8 : (1 / 2 : ℝ) ^ I ≤ ((4 / 5) ^ I) ^ 3 := by
    rw [← pow_mul, mul_comm I 3, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) I
  have h9 : ((4 / 5 : ℝ) ^ I) ^ 3 ≤ (5 / 4 * θ) ^ 3 := pow_le_pow_left₀ h1.le h3 3
  have h10 : (5 / 4 * θ) ^ 3 = 125 / 64 * θ ^ 2 * θ := by ring
  have h11 : 125 / 64 * θ ^ 2 * θ ≤ 125 / 64 * θ ^ 2 * 1 := mul_le_mul_of_nonneg_left h5 (by positivity)
  have h12 : 0 ≤ θ ^ 2 := sq_nonneg θ
  linarith

#report in /-- **The roads at one place.** -/
theorem exists_place_network (o : Fin d) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 16) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (θ D : ℝ) (I : ℕ), 0 < θ → 0 < D → θ * (5 / 4) ^ I ≤ 1 → 4 / 5 ≤ θ * (5 / 4) ^ I →
    ∀ V : ℕ → Finset (EuclideanSpace ℝ (Fin d)), (∀ i ≤ I, ∀ w ∈ V i, ‖w‖ = 1) →
    (∀ i ≤ I, Sep (V i) (θ * (5 / 4) ^ i)) →
    (∀ i ≤ I, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → ∃ w ∈ V i, ‖w - u‖ ≤ θ * (5 / 4) ^ i) →
    ∀ frame : EuclideanSpace ℝ (Fin d) → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
    (∀ w, ‖w‖ = 1 → frame w o = w) →
    ∀ (P A : Finset (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin d)), A ⊆ P →
    ∀ T : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
    (∀ p ∈ T, p.1 ∈ A ∧ p.2 ∈ A ∧ dist p.1 q ≤ 4 * D ∧ dist p.2 q ≤ 4 * D ∧ D ≤ dist p.1 p.2 ∧ dist p.1 p.2 < 2 * D) →
    ∃ S : Finset (Sym2 (EuclideanSpace ℝ (Fin d))),
      (∀ p ∈ T, HasWay S p.1 p.2 (dist p.1 p.2 + C * (θ ^ 2 * D))) ∧
      ∑ e ∈ S, edgeLength e ≤ C * (∑ i ∈ Finset.range (I + 1), c * D * (1 / 2) ^ i *
        ((roadBoxes P (V i) frame o (θ * (5 / 4) ^ i) (c * D * (1 / 2) ^ i) (θ * (5 / 4) ^ i * (c * D * (1 / 2) ^ i)) D
          q).ncard : ℝ) + c * D * (1 / 2) ^ I * ((A.filter fun y ↦ dist y q ≤ 16 * D).card : ℝ)) := by
  classical
  obtain ⟨C₀, hC₀, hside⟩ := exists_side o
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 + d := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (2 * (1 + 2 * d + 5 / c + 1) + 2) ^ d := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by linarith
  have hM0 : 0 ≤ M := by
    rw [hM]
    positivity
  refine ⟨2 * C₀ + 6 * C₀ * c + 4 * K ^ 2 * c ^ 2 + (8 + 2 * K + 2 / c) * M, by positivity, ?_⟩
  intro θ D I hθ hD hI hI' V hV1 hVs hVc frame hframe P A q hAP T hT
  have hH : 0 < c * D := mul_pos hc hD
  have hpos : ∀ p ∈ T, 0 < dist p.1 p.2 := fun p hp ↦ hD.trans_le (hT p hp).2.2.2.2.1
  have hne : ∀ p ∈ T, p.1 ≠ p.2 := fun p hp ↦ dist_pos.1 (hpos p hp)
  -- the direction of a pair, and its replacement in each stage
  let u : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (dist p.1 p.2)⁻¹ • (p.2 - p.1)
  have hu : ∀ p ∈ T, ‖u p‖ = 1 := fun p hp ↦ norm_direction (hne p hp)
  have hex : ∀ (i : ℕ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)), ∃ w : EuclideanSpace ℝ (Fin d),
      i ≤ I → p ∈ T → w ∈ V i ∧ ‖w - u p‖ ≤ θ * (5 / 4) ^ i := by
    intro i p
    by_cases h : i ≤ I ∧ p ∈ T
    · obtain ⟨w, hw, hw'⟩ := hVc i h.1 (u p) (hu p h.2)
      exact ⟨w, fun _ _ ↦ ⟨hw, hw'⟩⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose w hw using hex
  have hwV : ∀ i ≤ I, ∀ p ∈ T, w i p ∈ V i := fun i hi p hp ↦ (hw i p hi hp).1
  have hwu : ∀ i ≤ I, ∀ p ∈ T, ‖w i p - u p‖ ≤ θ * (5 / 4) ^ i := fun i hi p hp ↦ (hw i p hi hp).2
  have hw0 : ∀ p ∈ T, ‖w 0 p - u p‖ ≤ θ := by
    intro p hp
    have h := hwu 0 (Nat.zero_le I) p hp
    rwa [pow_zero, mul_one] at h
  have hθ1 : θ ≤ 1 := by
    have h6 : (1 : ℝ) ≤ (5 / 4) ^ I := one_le_pow₀ (by norm_num)
    have h7 := mul_le_mul_of_nonneg_left h6 hθ.le
    linarith
  have hw1 : ∀ p ∈ T, ‖w 0 p‖ = 1 := fun p hp ↦ hV1 0 (Nat.zero_le I) _ (hwV 0 (Nat.zero_le I) p hp)
  obtain ⟨S₁, hS₁, hL₁⟩ := hside θ (c * D) I hθ hH hI hI' V hV1 hVs frame hframe T Prod.fst u w hu hwV hwu 1 4
    (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨S₂, hS₂, hL₂⟩ := hside θ (c * D) I hθ hH hI hI' V hV1 hVs frame hframe T Prod.snd u w hu hwV hwu (-1) (-3)
    (Or.inr ⟨rfl, rfl⟩)
  -- the ends of the long segment in the middle
  let Z₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun p ↦
    boxPoint frame o 4 (c * D) (θ * (c * D)) (w 0 p, boxIndex (frame (w 0 p)) o (c * D) (θ * (c * D)) p.1)
  let Z₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun p ↦
    boxPoint frame o (-3) (c * D) (θ * (c * D)) (w 0 p, boxIndex (frame (w 0 p)) o (c * D) (θ * (c * D)) p.2)
  have hZ₁ : ∀ p ∈ T, ∃ (t : ℝ) (g : EuclideanSpace ℝ (Fin d)), Z₁ p = p.1 + t • ((1 : ℝ) • u p) + g ∧
      3 * (c * D) ≤ t ∧ t ≤ 4 * (c * D) ∧ ‖g‖ ≤ (4 + d) * (θ * (c * D)) := fun p hp ↦
    boxPoint_spec frame o hframe (Or.inl ⟨rfl, rfl⟩) hH hθ (hw1 p hp) (hw0 p hp)
  have hZ₂ : ∀ p ∈ T, ∃ (t : ℝ) (g : EuclideanSpace ℝ (Fin d)), Z₂ p = p.2 + t • ((-1 : ℝ) • u p) + g ∧
      3 * (c * D) ≤ t ∧ t ≤ 4 * (c * D) ∧ ‖g‖ ≤ (4 + d) * (θ * (c * D)) := fun p hp ↦
    boxPoint_spec frame o hframe (Or.inr ⟨rfl, rfl⟩) hH hθ (hw1 p hp) (hw0 p hp)
  let S₃ : Finset (Sym2 (EuclideanSpace ℝ (Fin d))) := T.image fun p ↦ s(Z₁ p, Z₂ p)
  have hcD : c * D ≤ 1 / 16 * D := mul_le_mul_of_nonneg_right hc1 hD.le
  have hhalf := half_pow_le hθ hI hI'
  refine ⟨S₁ ∪ S₂ ∪ S₃, ?_, ?_⟩
  · intro p hp
    obtain ⟨-, -, -, -, hp1, hp2⟩ := hT p hp
    obtain ⟨t, g, h1, h2, h3, h4⟩ := hZ₁ p hp
    obtain ⟨t', g', h1', h2', h3', h4'⟩ := hZ₂ p hp
    rw [← hK] at h4 h4'
    have hb : p.2 = p.1 + dist p.1 p.2 • u p := by
      change p.2 = p.1 + dist p.1 p.2 • ((dist p.1 p.2)⁻¹ • (p.2 - p.1))
      rw [smul_smul, mul_inv_cancel₀ (hpos p hp).ne', one_smul]
      abel
    have hZ₂' : Z₂ p = p.1 + (dist p.1 p.2 - t') • u p + g' := by
      have e : ∀ (a v g : EuclideanSpace ℝ (Fin d)) (r s : ℝ),
          a + r • v + s • ((-1 : ℝ) • v) + g = a + (r - s) • v + g := by
        intro a v g r s
        rw [smul_smul, mul_neg_one, neg_smul, sub_smul]
        abel
      rw [h1']
      nth_rewrite 1 [hb]
      exact e _ _ _ _ _
    rw [one_smul] at h1
    have h5 := dist_le_inner_add (hu p hp) (by linarith) h1 hZ₂' h4 h4'
    have h6 : 2 * (K * (θ * (c * D))) ^ 2 / (dist p.1 p.2 - t' - t) ≤ 4 * K ^ 2 * c ^ 2 * (θ ^ 2 * D) := by
      rw [div_le_iff₀ (by linarith)]
      have h7 : 0 ≤ 4 * K ^ 2 * c ^ 2 * (θ ^ 2 * D) := by positivity
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (show D / 2 ≤ dist p.1 p.2 - t' - t by linarith) h7)
      ring
    have h8 : HasWay (S₁ ∪ S₂ ∪ S₃) p.1 (Z₁ p) (inner ℝ ((1 : ℝ) • u p) (Z₁ p - p.1) +
        C₀ * (θ ^ 2 * (c * D) + c * D * (1 / 2) ^ I)) :=
      (hS₁ p hp).mono (Finset.subset_union_left.trans Finset.subset_union_left)
    have h9 : HasWay (S₁ ∪ S₂ ∪ S₃) p.2 (Z₂ p) (inner ℝ ((-1 : ℝ) • u p) (Z₂ p - p.2) +
        C₀ * (θ ^ 2 * (c * D) + c * D * (1 / 2) ^ I)) :=
      (hS₂ p hp).mono (Finset.subset_union_right.trans Finset.subset_union_left)
    have h10 : HasWay (S₁ ∪ S₂ ∪ S₃) (Z₁ p) (Z₂ p) (dist (Z₁ p) (Z₂ p)) :=
      HasWay.edge (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))
    refine ((h8.trans h10).trans h9.symm).le ?_
    have h11 : inner ℝ (u p) (Z₁ p - p.1) + inner ℝ (u p) (Z₂ p - Z₁ p) - inner ℝ (u p) (Z₂ p - p.2) =
        dist p.1 p.2 := by
      rw [← inner_add_right, ← inner_sub_right]
      have h12 : Z₁ p - p.1 + (Z₂ p - Z₁ p) - (Z₂ p - p.2) = p.2 - p.1 := by abel
      rw [h12]
      exact inner_direction (hne p hp)
    rw [one_smul, neg_smul, one_smul, inner_neg_left]
    have h13 : c * D * (1 / 2) ^ I ≤ c * D * (2 * θ ^ 2) := mul_le_mul_of_nonneg_left hhalf hH.le
    have h14 : C₀ * (θ ^ 2 * (c * D) + c * D * (1 / 2) ^ I) ≤ 3 * C₀ * c * (θ ^ 2 * D) := by
      refine (mul_le_mul_of_nonneg_left (show θ ^ 2 * (c * D) + c * D * (1 / 2) ^ I ≤
        θ ^ 2 * (c * D) + c * D * (2 * θ ^ 2) by linarith) hC₀).trans (le_of_eq ?_)
      ring
    have h15 : 0 ≤ (2 * C₀ + (8 + 2 * K + 2 / c) * M) * (θ ^ 2 * D) := by positivity
    have h16 : (2 * C₀ + 6 * C₀ * c + 4 * K ^ 2 * c ^ 2 + (8 + 2 * K + 2 / c) * M) * (θ ^ 2 * D) =
        2 * (3 * C₀ * c * (θ ^ 2 * D)) + 4 * K ^ 2 * c ^ 2 * (θ ^ 2 * D) +
          (2 * C₀ + (8 + 2 * K + 2 / c) * M) * (θ ^ 2 * D) := by ring
    rw [h16]
    linarith
  · -- the two sums that bound everything
    obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ, X = fun i ↦ c * D * (1 / 2) ^ i *
        ((roadBoxes P (V i) frame o (θ * (5 / 4) ^ i) (c * D * (1 / 2) ^ i) (θ * (5 / 4) ^ i * (c * D * (1 / 2) ^ i)) D
          q).ncard : ℝ) := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = c * D * (1 / 2) ^ I * ((A.filter fun y ↦ dist y q ≤ 16 * D).card : ℝ) := ⟨_, rfl⟩
    have hX0 : ∀ i, 0 ≤ X i := fun i ↦ by
      rw [hX]
      positivity
    have hY0 : 0 ≤ Y := by
      rw [hY]
      positivity
    have hbox : ∀ i ≤ I, ∀ p ∈ T, ∀ y : EuclideanSpace ℝ (Fin d), y = p.1 ∨ y = p.2 →
        (w i p, boxIndex (frame (w i p)) o (c * D * (1 / 2) ^ i) (θ * (5 / 4) ^ i * (c * D * (1 / 2) ^ i)) y) ∈
          roadBoxes P (V i) frame o (θ * (5 / 4) ^ i) (c * D * (1 / 2) ^ i) (θ * (5 / 4) ^ i * (c * D * (1 / 2) ^ i)) D
            q := by
      intro i hi p hp y hy
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT p hp
      refine ⟨hwV i hi p hp, p.1, hAP h1, p.2, hAP h2, h3, h4, h5, h6, hwu i hi p hp, ?_⟩
      rcases hy with hy | hy
      · exact Or.inl (by rw [hy])
      · exact Or.inr (by rw [hy])
    have hend : ∀ y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        (∀ p, y p = p.1 ∨ y p = p.2) →
        C₀ * (∑ i ∈ Finset.range (I + 1), c * D * (1 / 2) ^ i * ((T.image fun p ↦ (w i p, boxIndex (frame (w i p)) o
          (c * D * (1 / 2) ^ i) (θ * (5 / 4) ^ i * (c * D * (1 / 2) ^ i)) (y p))).card : ℝ) +
            c * D * (1 / 2) ^ I * ((T.image y).card : ℝ)) ≤ C₀ * (∑ i ∈ Finset.range (I + 1), X i + Y) := by
      intro y hy
      refine mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) ?_) hC₀
      · rw [hX]
        refine mul_le_mul_of_nonneg_left (card_image_le_roadBoxes P (V i) frame o _ _ _ D q T _ fun p hp ↦ ?_) (by positivity)
        exact hbox i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) p hp (y p) (hy p)
      · rw [hY]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : (T.image y).card ≤ (A.filter fun y ↦ dist y q ≤ 16 * D).card := by
          refine Finset.card_le_card fun z hz ↦ ?_
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
          obtain ⟨h1, h2, h3, h4, -, -⟩ := hT p hp
          rcases hy p with e | e <;> rw [e]
          · exact Finset.mem_filter.2 ⟨h1, by linarith⟩
          · exact Finset.mem_filter.2 ⟨h2, by linarith⟩
        exact_mod_cast h1
    have h1 := hL₁.trans (hend Prod.fst fun p ↦ Or.inl rfl)
    have h2 := hL₂.trans (hend Prod.snd fun p ↦ Or.inr rfl)
    -- the long segments
    have h3 : ∑ e ∈ S₃, edgeLength e ≤ (8 + 2 * K + 2 / c) * M * X 0 := by
      have h4 : ((T.image fun p ↦ s(Z₁ p, Z₂ p)).card : ℝ) ≤
          ((T.image fun p ↦ (w 0 p, boxIndex (frame (w 0 p)) o (c * D) (θ * (c * D)) p.1)).card : ℝ) * M := by
        refine card_image_pair_le T (fun p ↦ (w 0 p, boxIndex (frame (w 0 p)) o (c * D) (θ * (c * D)) p.1))
          (fun p ↦ (w 0 p, boxIndex (frame (w 0 p)) o (c * D) (θ * (c * D)) p.2))
          (fun t t' ↦ s(boxPoint frame o 4 (c * D) (θ * (c * D)) t, boxPoint frame o (-3) (c * D) (θ * (c * D)) t'))
          fun t ↦ ?_
        rw [hM]
        exact card_middle_le frame o hframe hc hD hθ hθ1
          (T.filter fun p ↦ (w 0 p, boxIndex (frame (w 0 p)) o (c * D) (θ * (c * D)) p.1) = t) Prod.fst Prod.snd (w 0)
          (fun p hp ↦ hw1 p (Finset.mem_filter.1 hp).1) (fun p hp ↦ (hT p (Finset.mem_filter.1 hp).1).2.2.2.2.1)
          (fun p hp ↦ (hT p (Finset.mem_filter.1 hp).1).2.2.2.2.2) (fun p hp ↦ hw0 p (Finset.mem_filter.1 hp).1) t
          (fun p hp ↦ (Finset.mem_filter.1 hp).2)
      have h5 : ((T.image fun p ↦ (w 0 p, boxIndex (frame (w 0 p)) o (c * D) (θ * (c * D)) p.1)).card : ℝ) ≤
          ((roadBoxes P (V 0) frame o (θ * (5 / 4) ^ 0) (c * D * (1 / 2) ^ 0) (θ * (5 / 4) ^ 0 * (c * D * (1 / 2) ^ 0)) D
            q).ncard : ℝ) := by
        refine card_image_le_roadBoxes P (V 0) frame o _ _ _ D q T _ fun p hp ↦ ?_
        have h6 := hbox 0 (Nat.zero_le I) p hp p.1 (Or.inl rfl)
        simp only [pow_zero, mul_one] at h6 ⊢
        exact h6
      have h7 := sum_image_le_mul T (fun p ↦ s(Z₁ p, Z₂ p)) edgeLength (L := (8 + 2 * K + 2 / c) * (c * D))
        (by positivity) (fun p hp ↦ by
          obtain ⟨-, -, -, -, -, hp2⟩ := hT p hp
          obtain ⟨t, g, h1, h2, h3, h4⟩ := hZ₁ p hp
          obtain ⟨t', g', h1', h2', h3', h4'⟩ := hZ₂ p hp
          rw [← hK] at h4 h4'
          have hv : ∀ σ : ℝ, |σ| = 1 → ‖σ • u p‖ = 1 := fun σ hσ ↦ by
            rw [norm_smul, hu p hp, mul_one, Real.norm_eq_abs, hσ]
          have h8 := dist_le_of_eq (z := p.1) (t := 0) (g := 0) (hv 1 abs_one) le_rfl (by linarith)
            (by rw [zero_smul, add_zero, add_zero]) h1
          have h9 := dist_le_of_eq (z := p.2) (t := 0) (g := 0) (hv (-1) (by rw [abs_neg, abs_one])) le_rfl (by linarith)
            (by rw [zero_smul, add_zero, add_zero]) h1'
          rw [norm_zero] at h8 h9
          have h10 : K * (θ * (c * D)) ≤ K * (c * D) := by
            refine mul_le_mul_of_nonneg_left ?_ hK0
            have h11 := mul_le_mul_of_nonneg_right hθ1 hH.le
            rwa [one_mul] at h11
          have h12 : (8 + 2 * K + 2 / c) * (c * D) = 8 * (c * D) + 2 * (K * (c * D)) + 2 * D := by
            have h14 : 2 / c * (c * D) = 2 * D := by
              rw [div_mul_eq_mul_div, div_eq_iff hc.ne']
              ring
            linear_combination h14
          have h13 := dist_triangle4 (Z₁ p) p.1 p.2 (Z₂ p)
          rw [dist_comm (Z₁ p) p.1] at h13
          rw [edgeLength_mk, h12]
          linarith) h4
      refine h7.trans ?_
      have h8 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ (8 + 2 * K + 2 / c) * M * (c * D) by positivity)
      rw [hX]
      simp only [pow_zero, mul_one] at h8 ⊢
      linarith
    have h4 : X 0 ≤ ∑ i ∈ Finset.range (I + 1), X i :=
      Finset.single_le_sum (fun i _ ↦ hX0 i) (Finset.mem_range.2 (Nat.succ_pos I))
    have h5 := sum_union_le_sum_add (S₁ ∪ S₂) S₃ edgeLength edgeLength_nonneg
    have h6 := sum_union_le_sum_add S₁ S₂ edgeLength edgeLength_nonneg
    have h7 : ∑ i ∈ Finset.range (I + 1), c * D * (1 / 2) ^ i *
        ((roadBoxes P (V i) frame o (θ * (5 / 4) ^ i) (c * D * (1 / 2) ^ i) (θ * (5 / 4) ^ i * (c * D * (1 / 2) ^ i)) D
          q).ncard : ℝ) = ∑ i ∈ Finset.range (I + 1), X i := by rw [hX]
    rw [h7, ← hY]
    obtain ⟨X', hX'⟩ : ∃ X' : ℝ, X' = ∑ i ∈ Finset.range (I + 1), X i := ⟨_, rfl⟩
    rw [← hX'] at h1 h2 h4 ⊢
    have hX'0 : 0 ≤ X' := (hX0 0).trans h4
    have h8 : 0 ≤ (8 + 2 * K + 2 / c) * M := by positivity
    have h9 := mul_le_mul_of_nonneg_left h4 h8
    have h10 : 0 ≤ (6 * C₀ * c + 4 * K ^ 2 * c ^ 2) * (X' + Y) := by positivity
    have h11 := mul_nonneg h8 hY0
    linarith

end LightRoadNetworks
