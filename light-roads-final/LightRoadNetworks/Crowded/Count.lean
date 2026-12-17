/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LightRoadNetworks.Crowded.Boxes
public import LightRoadNetworks.Crowded.Weights
public import LightRoadNetworks.Report
/-!
# Two bounds for the number of road boxes

Let `Y` be a finite set such that every point of `P` near the place `q` is within `s` of a point of `Y`, and let `p` be
weights on `Y` as in `exists_weights`, for the cubes of sides `2 ^ a * s`, where a cube of side `2 ^ a * s` may carry at most
`(2 ^ a) ^ (d - 1)`. Let `T` be the sum of the weights. The number of road boxes is at most a constant times
`φ ^ (-(d - 1)) * T`, because each direction needs few boxes, and also at most a constant times `T ^ 2`, because each pair
of full cubes needs few.
-/

@[expose] public section

namespace LightRoadNetworks

variable {d : ℕ}

/-- The number of the cube that contains `y`, in the tiling of space by half-open cubes of side `r`. -/
noncomputable def cubeIndex (r : ℝ) (y : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun i ↦ ⌊y i / r⌋

#report in /-- The cubes become larger from level to level. -/
theorem cubeIndex_mono {s : ℝ} {a b : ℕ} (hab : a ≤ b) {y z : EuclideanSpace ℝ (Fin d)}
    (h : cubeIndex (2 ^ a * s) y = cubeIndex (2 ^ a * s) z) : cubeIndex (2 ^ b * s) y = cubeIndex (2 ^ b * s) z := by
  have key : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      ⌊x i / (2 ^ b * s)⌋ = ⌊x i / (2 ^ a * s)⌋ / ((2 ^ (b - a) : ℕ) : ℤ) := by
    intro x i
    rw [← Int.floor_div_natCast]
    congr 1
    have h1 : (2 : ℝ) ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab]
    rw [h1, div_div]
    congr 1
    push_cast
    ring
  funext i
  have h2 : ⌊y i / (2 ^ a * s)⌋ = ⌊z i / (2 ^ a * s)⌋ := congrFun h i
  change ⌊y i / (2 ^ b * s)⌋ = ⌊z i / (2 ^ b * s)⌋
  rw [key y i, key z i, h2]

#report in /-- Two points of one cube are close. -/
theorem dist_le_of_cubeIndex {r : ℝ} (hr : 0 < r) {y z : EuclideanSpace ℝ (Fin d)} (h : cubeIndex r y = cubeIndex r z) :
    dist y z ≤ d * r := by
  refine (dist_le_sum_coord _ _).trans ((Finset.sum_le_card_nsmul _ _ r fun i _ ↦ ?_).trans (le_of_eq ?_))
  · have h2 : ⌊y i / r⌋ = ⌊z i / r⌋ := congrFun h i
    have h3 := Int.abs_sub_lt_one_of_floor_eq_floor h2
    rw [← sub_div, abs_div, abs_of_pos hr, div_lt_one hr] at h3
    exact h3.le
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

#report in /-- A small ball meets few cubes. -/
theorem card_image_cubeIndex_le {r R B : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hB : 2 * R / r + 2 ≤ B)
    (q : EuclideanSpace ℝ (Fin d)) (Z : Finset (EuclideanSpace ℝ (Fin d))) (hZ : ∀ y ∈ Z, dist y q ≤ R) :
    ((Z.image (cubeIndex r)).card : ℝ) ≤ B ^ d := by
  have hRr : 0 ≤ R / r := div_nonneg hR hr.le
  have hlo : ∀ y ∈ Z, ∀ i, q i / r - R / r ≤ y i / r := by
    intro y hy i
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hr.le
    linarith [(abs_le.1 ((abs_coord_sub_le y q i).trans (hZ y hy))).1]
  have hhi : ∀ y ∈ Z, ∀ i, y i / r ≤ q i / r + R / r := by
    intro y hy i
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hr.le
    linarith [(abs_le.1 ((abs_coord_sub_le y q i).trans (hZ y hy))).2]
  have h1 : ((Z.image (cubeIndex r)).card : ℝ) ≤ ∏ i, (q i / r + R / r - (q i / r - R / r) + 2) :=
    card_le_prod_int (Z.image (cubeIndex r)) (fun i ↦ q i / r - R / r) (fun i ↦ q i / r + R / r)
      (fun i ↦ (sub_le_self _ hRr).trans (le_add_of_nonneg_right hRr)) (fun z hz i ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
        exact Int.floor_le_floor (hlo y hy i)) (fun z hz i ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
        exact Int.floor_le_floor (hhi y hy i))
  have h2 : ∀ i : Fin d, q i / r + R / r - (q i / r - R / r) + 2 = 2 * R / r + 2 := fun i ↦ by ring
  refine h1.trans ((le_of_eq (Finset.prod_congr rfl fun i _ ↦ h2 i)).trans ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine pow_le_pow_left₀ ?_ hB d
  have h3 : 0 ≤ 2 * R / r := div_nonneg (by linarith) hr.le
  linarith

#report in /-- A bound for all finite parts of a set bounds its number of elements. -/
theorem ncard_le_of_forall_finset {α : Type*} {S : Set α} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ T : Finset α, (T : Set α) ⊆ S → (T.card : ℝ) ≤ B) : (S.ncard : ℝ) ≤ B := by
  rcases S.finite_or_infinite with hS | hS
  · rw [Set.ncard_eq_toFinset_card S hS]
    exact h hS.toFinset (by rw [hS.coe_toFinset])
  · rw [hS.ncard, Nat.cast_zero]
    exact hB

/-- The constant of the first count. -/
def firstCount (d : ℕ) : ℕ := 2 * d * 2 ^ d * (10 * d ^ 2 + 2) ^ (d - 1) * (8 * (d + 1) + 2) ^ d

/-- The constant of both counts. -/
def countConst (d : ℕ) : ℕ := firstCount d + firstCount d * (16 * d) ^ (d - 1) + 2 * pairConst d

section

variable {P V : Finset (EuclideanSpace ℝ (Fin d))} {φ D h s : ℝ} {o : Fin d}
  {frame : EuclideanSpace ℝ (Fin d) → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))}
  {q : EuclideanSpace ℝ (Fin d)} {R : Finset (EuclideanSpace ℝ (Fin d))} {κ : EuclideanSpace ℝ (Fin d) → ℕ}

#report in /-- The first count: for each direction few boxes. -/
theorem card_roadBoxes_le_first (hV : ∀ w ∈ V, ‖w‖ = 1) (hφ : 0 < φ) (hφ2 : φ < 2)
    (hsep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → φ ≤ dist v w) (hh : 0 < h) (hs0 : 0 < s)
    (hκ : ∀ r ∈ R, 2 ^ κ r * s ≤ 2 * h)
    (hR : ∀ a ∈ P, dist a q ≤ 4 * D → ∃ r ∈ R, dist a r ≤ (d + 1) * 2 ^ κ r * s)
    (T : Finset (EuclideanSpace ℝ (Fin d) × (Fin d → ℤ))) (hT : (T : Set _) ⊆ roadBoxes P V frame o φ h s D q) :
    (T.card : ℝ) ≤ firstCount d * (φ⁻¹) ^ (d - 1) * ∑ r ∈ R, ((2 : ℝ) ^ κ r) ^ (d - 1) := by
  classical
  have hd : 1 ≤ d := Nat.succ_le_of_lt (Fin.pos o)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let near : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × (Fin d → ℤ) → Prop := fun r t ↦
    ∃ e, dist e r ≤ (d + 1) * 2 ^ κ r * s ∧ t.2 = boxIndex (frame t.1) o h s e
  have h1 : T ⊆ R.biUnion fun r ↦ T.filter (near r) := by
    intro t ht
    obtain ⟨_, a, ha, b, hb, haq, hbq, _, _, _, hz⟩ := hT (Finset.mem_coe.2 ht)
    rcases hz with hz | hz
    · obtain ⟨r, hr, har⟩ := hR a ha haq
      exact Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_filter.2 ⟨ht, a, har, hz⟩⟩
    · obtain ⟨r, hr, hbr⟩ := hR b hb hbq
      exact Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_filter.2 ⟨ht, b, hbr, hz⟩⟩
  have h2 : ∀ r ∈ R, ((T.filter (near r)).card : ℝ) ≤
      firstCount d * (φ⁻¹) ^ (d - 1) * ((2 : ℝ) ^ κ r) ^ (d - 1) := by
    intro r hr
    have hx : (1 : ℝ) ≤ 2 ^ κ r := one_le_pow₀ (by norm_num)
    have hdx : (0 : ℝ) ≤ (d + 1) * 2 ^ κ r := by positivity
    have h3 : (((T.filter (near r)).image fun t ↦ t.1).card : ℝ) ≤ V.card := by
      have h4 : (T.filter (near r)).image (fun t ↦ t.1) ⊆ V := by
        intro w hw
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw
        obtain ⟨h5, _⟩ := hT (Finset.mem_coe.2 (Finset.mem_filter.1 ht).1)
        exact h5
      exact_mod_cast Finset.card_le_card h4
    have h5 : ∀ w ∈ (T.filter (near r)).image fun t ↦ t.1,
        (((T.filter (near r)).filter fun t ↦ t.1 = w).card : ℝ) ≤
          (8 * (d + 1) + 2) ^ d * ((2 : ℝ) ^ κ r) ^ (d - 1) := by
      intro w _
      have hinj : Set.InjOn (fun t : EuclideanSpace ℝ (Fin d) × (Fin d → ℤ) ↦ t.2)
          ((T.filter (near r)).filter fun t ↦ t.1 = w : Finset (EuclideanSpace ℝ (Fin d) × (Fin d → ℤ))) := by
        intro t ht t' ht' h2
        have g1 := (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).2
        have g2 := (Finset.mem_filter.1 (Finset.mem_coe.1 ht')).2
        exact Prod.ext (g1.trans g2.symm) h2
      rw [← Finset.card_image_of_injOn hinj]
      refine card_boxes_le (frame w) o hh hs0 r _ (A := 2 * (d + 1)) (B := (d + 1) * 2 ^ κ r) (by positivity) hdx
        (by positivity) (by linarith) (by linarith) fun z hz ↦ ?_
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨ht3, ht4⟩ := Finset.mem_filter.1 ht
      obtain ⟨e, he1, he2⟩ := (Finset.mem_filter.1 ht3).2
      have hin : ∀ i, |inner ℝ (frame w i) (e - r)| ≤ (d + 1) * 2 ^ κ r * s := by
        intro i
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [OrthonormalBasis.norm_eq_one, one_mul, ← dist_eq_norm]
        exact he1
      refine ⟨e, by rw [← ht4]; exact he2, (hin o).trans ?_, fun i _ ↦ hin i⟩
      have g1 := mul_le_mul_of_nonneg_left (hκ r hr) (by positivity : (0 : ℝ) ≤ d + 1)
      linarith
    refine (card_le_card_image_mul (T.filter (near r)) (fun t ↦ t.1) h5).trans ?_
    refine (mul_le_mul_of_nonneg_right (h3.trans (card_all_directions_le hd V hV hφ hφ2 hsep)) (by positivity)).trans
      (le_of_eq ?_)
    unfold firstCount
    push_cast
    ring
  have h6 : (T.card : ℝ) ≤ ∑ r ∈ R, ((T.filter (near r)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card h1).trans Finset.card_biUnion_le
  refine h6.trans ((Finset.sum_le_sum h2).trans (le_of_eq ?_))
  rw [Finset.mul_sum]

#report in /-- The second count: for each pair of full cubes few boxes. -/
theorem card_roadBoxes_le_second (hV : ∀ w ∈ V, ‖w‖ = 1) (hφ : 0 < φ) (hφ1 : φ ≤ 1 / (16 * d))
    (hsep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → φ ≤ dist v w) (hframe : ∀ w ∈ V, frame w o = w) (hD : 0 < D) (hh : 0 < h)
    (hhD : h ≤ D / (64 * d * (d + 1))) (hs : s = φ * h) (hκ : ∀ r ∈ R, 2 ^ κ r * s ≤ 2 * h)
    (hR : ∀ a ∈ P, dist a q ≤ 4 * D → ∃ r ∈ R, dist a r ≤ (d + 1) * 2 ^ κ r * s)
    (T : Finset (EuclideanSpace ℝ (Fin d) × (Fin d → ℤ))) (hT : (T : Set _) ⊆ roadBoxes P V frame o φ h s D q) :
    (T.card : ℝ) ≤ 2 * pairConst d * (∑ r ∈ R, ((2 : ℝ) ^ κ r) ^ (d - 1)) ^ 2 := by
  classical
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (Fin.pos o)
  have hd0 : (0 : ℝ) < d := by linarith
  have hs0 : 0 < s := by
    rw [hs]
    exact mul_pos hφ hh
  have hhD' : h * (64 * d * (d + 1)) ≤ D := (le_div_iff₀ (by positivity)).1 hhD
  have hhD1 : h ≤ D := by
    refine le_trans (le_mul_of_one_le_right hh.le ?_) hhD'
    nlinarith
  let near : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × (Fin d → ℤ) → Prop := fun σ r r' t ↦
    ∃ e e' : EuclideanSpace ℝ (Fin d), dist e r ≤ (d + 1) * 2 ^ κ r * s ∧ dist e' r' ≤ (d + 1) * 2 ^ κ r' * s ∧
      D ≤ dist e e' ∧ dist e e' ≤ 2 * D ∧ ‖σ • t.1 - (dist e e')⁻¹ • (e' - e)‖ ≤ φ ∧
      t.2 = boxIndex (frame t.1) o h s e
  have hκ' : ∀ r ∈ R, (d + 1) * 2 ^ κ r * s ≤ 2 * (d + 1) * h := by
    intro r hr
    have g1 := mul_le_mul_of_nonneg_left (hκ r hr) (by positivity : (0 : ℝ) ≤ d + 1)
    linarith
  -- one kind of ends
  have hone : ∀ σ : ℝ, |σ| = 1 → ((T.filter fun t ↦ ∃ r ∈ R, ∃ r' ∈ R, near σ r r' t).card : ℝ) ≤
      pairConst d * (∑ r ∈ R, ((2 : ℝ) ^ κ r) ^ (d - 1)) ^ 2 := by
    intro σ hσ
    have h1 : (T.filter fun t ↦ ∃ r ∈ R, ∃ r' ∈ R, near σ r r' t) ⊆
        R.biUnion fun r ↦ R.biUnion fun r' ↦ T.filter (near σ r r') := by
      intro t ht
      obtain ⟨ht1, r, hr, r', hr', ht2⟩ := Finset.mem_filter.1 ht
      exact Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_biUnion.2 ⟨r', hr', Finset.mem_filter.2 ⟨ht1, ht2⟩⟩⟩
    have h2 : ∀ r ∈ R, ∀ r' ∈ R, ((T.filter (near σ r r')).card : ℝ) ≤
        pairConst d * ((2 : ℝ) ^ κ r) ^ (d - 1) * ((2 : ℝ) ^ κ r') ^ (d - 1) := by
      intro r hr r' hr'
      refine card_pair_boxes_le hV hφ hφ1 hsep frame o hframe hD hh hhD1 hs r r' hσ (one_le_pow₀ (by norm_num))
        (one_le_pow₀ (by norm_num)) (by positivity) (by positivity) le_rfl le_rfl (hκ' r hr) ?_ _ fun t ht ↦ ?_
      · rw [le_div_iff₀ (by positivity)]
        have g1 := hκ' r hr
        have g2 := hκ' r' hr'
        have g3 : ((d + 1) * 2 ^ κ r * s + (d + 1) * 2 ^ κ r' * s) * (16 * d) ≤
            (2 * (d + 1) * h + 2 * (d + 1) * h) * (16 * d) :=
          mul_le_mul_of_nonneg_right (add_le_add g1 g2) (by positivity)
        refine g3.trans (le_trans (le_of_eq ?_) hhD')
        ring
      · obtain ⟨ht1, e, e', ht2⟩ := Finset.mem_filter.1 ht
        obtain ⟨htV, _⟩ := hT (Finset.mem_coe.2 ht1)
        exact ⟨htV, e, e', ht2⟩
    have h3 : ((T.filter fun t ↦ ∃ r ∈ R, ∃ r' ∈ R, near σ r r' t).card : ℝ) ≤
        ∑ r ∈ R, ∑ r' ∈ R, ((T.filter (near σ r r')).card : ℝ) := by
      have g1 := (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun r (_ : r ∈ R) ↦ Finset.card_biUnion_le))
      exact_mod_cast g1
    refine h3.trans ((Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum fun r' hr' ↦ h2 r hr r' hr').trans (le_of_eq ?_))
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r' _ ↦ mul_assoc _ _ _
  -- each box is at the first or at the second end of a pair
  have hall : T ⊆ (T.filter fun t ↦ ∃ r ∈ R, ∃ r' ∈ R, near 1 r r' t) ∪
      T.filter fun t ↦ ∃ r ∈ R, ∃ r' ∈ R, near (-1) r r' t := by
    intro t ht
    obtain ⟨_, a, ha, b, hb, haq, hbq, h1, h2, h3, hz⟩ := hT (Finset.mem_coe.2 ht)
    obtain ⟨r, hr, har⟩ := hR a ha haq
    obtain ⟨r', hr', hbr⟩ := hR b hb hbq
    rcases hz with hz | hz
    · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ht, r, hr, r', hr', a, b, har, hbr, h1, h2.le, ?_, hz⟩)
      rwa [one_smul]
    · refine Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨ht, r', hr', r, hr, b, a, hbr, har, ?_, ?_, ?_, hz⟩)
      · rwa [dist_comm]
      · rw [dist_comm]
        exact h2.le
      · have h4 : (-1 : ℝ) • t.1 - (dist b a)⁻¹ • (a - b) = -(t.1 - (dist a b)⁻¹ • (b - a)) := by
          rw [dist_comm b a, neg_one_smul, ← neg_sub b a, smul_neg]
          abel
        rw [h4, norm_neg]
        exact h3
  have h5 : (T.card : ℝ) ≤ ((T.filter fun t ↦ ∃ r ∈ R, ∃ r' ∈ R, near 1 r r' t).card : ℝ) +
      (T.filter fun t ↦ ∃ r ∈ R, ∃ r' ∈ R, near (-1) r r' t).card := by
    exact_mod_cast (Finset.card_le_card hall).trans (Finset.card_union_le _ _)
  have h6 := hone 1 abs_one
  have h7 := hone (-1) (by rw [abs_neg, abs_one])
  linarith

end

#report in /-- **Two bounds for the number of road boxes.** -/
theorem ncard_roadBoxes_le {P V : Finset (EuclideanSpace ℝ (Fin d))} (hV : ∀ w ∈ V, ‖w‖ = 1) {φ : ℝ} (hφ : 0 < φ)
    (hφ2 : φ < 2) (hsep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → φ ≤ dist v w)
    {frame : EuclideanSpace ℝ (Fin d) → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))} {o : Fin d}
    (hframe : ∀ w ∈ V, frame w o = w) {D h s : ℝ} (hD : 0 < D) (hh : 0 < h) (hhD : h ≤ D / (64 * d * (d + 1)))
    (hs : s = φ * h) {q : EuclideanSpace ℝ (Fin d)} {Y : Finset (EuclideanSpace ℝ (Fin d))}
    (hY : ∀ a ∈ P, dist a q ≤ 4 * D → ∃ y ∈ Y, dist a y ≤ s) {A : ℕ} (hA : 2 ^ A * s ≤ 2 * h)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {κ : EuclideanSpace ℝ (Fin d) → ℕ}
    (H : FullCells Y (fun a ↦ cubeIndex (2 ^ a * s)) (fun a ↦ ((2 : ℝ) ^ a) ^ (d - 1)) A p κ) :
    ((roadBoxes P V frame o φ h s D q).ncard : ℝ) ≤ countConst d * (φ⁻¹) ^ (d - 1) * ∑ y ∈ Y, p y ∧
      ((roadBoxes P V frame o φ h s D q).ncard : ℝ) ≤ countConst d * (∑ y ∈ Y, p y) ^ 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (Fin.pos o)
  have hs0 : 0 < s := by
    rw [hs]
    exact mul_pos hφ hh
  obtain ⟨R, hRY, hR, hRsum⟩ := H.exists_representatives
  have hκ : ∀ r ∈ R, 2 ^ κ r * s ≤ 2 * h := fun r hr ↦
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (H.level r (hRY hr))) hs0.le).trans hA
  have hR' : ∀ a ∈ P, dist a q ≤ 4 * D → ∃ r ∈ R, dist a r ≤ (d + 1) * 2 ^ κ r * s := by
    intro a ha haq
    obtain ⟨y, hy, hay⟩ := hY a ha haq
    obtain ⟨r, hr, _, hyr⟩ := hR y hy
    have hx : (1 : ℝ) ≤ 2 ^ κ r := one_le_pow₀ (by norm_num)
    have h1 := dist_le_of_cubeIndex (mul_pos (by positivity) hs0) hyr
    have h2 := dist_triangle a y r
    have h3 := le_mul_of_one_le_left hs0.le hx
    refine ⟨r, hr, ?_⟩
    linarith
  have hT0 : 0 ≤ ∑ y ∈ Y, p y := Finset.sum_nonneg fun y _ ↦ H.nonneg y
  have hR0 : 0 ≤ ∑ r ∈ R, ((2 : ℝ) ^ κ r) ^ (d - 1) := Finset.sum_nonneg fun r _ ↦ by positivity
  have hφi : 0 ≤ (φ⁻¹) ^ (d - 1) := pow_nonneg (inv_nonneg.2 hφ.le) _
  have hcc : (countConst d : ℝ) = firstCount d + firstCount d * (16 * d) ^ (d - 1) + 2 * pairConst d := by
    unfold countConst
    push_cast
    ring
  have hf0 : (0 : ℝ) ≤ firstCount d := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ pairConst d := Nat.cast_nonneg _
  have hf1 : (0 : ℝ) ≤ firstCount d * (16 * d) ^ (d - 1) := by positivity
  have h1 : ((roadBoxes P V frame o φ h s D q).ncard : ℝ) ≤ firstCount d * (φ⁻¹) ^ (d - 1) * ∑ y ∈ Y, p y :=
    ncard_le_of_forall_finset (mul_nonneg (mul_nonneg hf0 hφi) hT0) fun T hT ↦
      (card_roadBoxes_le_first hV hφ hφ2 hsep hh hs0 hκ hR' T hT).trans
        (mul_le_mul_of_nonneg_left hRsum (mul_nonneg hf0 hφi))
  refine ⟨h1.trans ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hφi) hT0
    rw [hcc]
    linarith
  · by_cases hφ1 : φ ≤ 1 / (16 * d)
    · have h2 : ((roadBoxes P V frame o φ h s D q).ncard : ℝ) ≤ 2 * pairConst d * (∑ y ∈ Y, p y) ^ 2 :=
        ncard_le_of_forall_finset (by positivity) fun T hT ↦
          (card_roadBoxes_le_second hV hφ hφ1 hsep hframe hD hh hhD hs hκ hR' T hT).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0 hRsum 2) (by positivity))
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      rw [hcc]
      linarith
    · -- few directions
      have h2 : φ⁻¹ ≤ 16 * d := by
        have h3 := (not_le.1 hφ1).le
        rw [inv_le_comm₀ hφ (by positivity), ← one_div]
        exact h3
      have h3 : (φ⁻¹) ^ (d - 1) ≤ (16 * d) ^ (d - 1) := pow_le_pow_left₀ (inv_nonneg.2 hφ.le) h2 _
      have h4 : ∑ y ∈ Y, p y ≤ (∑ y ∈ Y, p y) ^ 2 := by
        rcases Y.eq_empty_or_nonempty with h5 | ⟨y, hy⟩
        · rw [h5, Finset.sum_empty]
          norm_num
        · have h6 : (1 : ℝ) ≤ ∑ y ∈ Y, p y := by
            refine le_trans ?_ (H.cap_le_sum hy)
            exact one_le_pow₀ (one_le_pow₀ (by norm_num))
          rw [sq]
          exact le_mul_of_one_le_left hT0 h6
      calc ((roadBoxes P V frame o φ h s D q).ncard : ℝ) ≤ firstCount d * (φ⁻¹) ^ (d - 1) * ∑ y ∈ Y, p y := h1
        _ ≤ firstCount d * (16 * d) ^ (d - 1) * (∑ y ∈ Y, p y) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3 hf0) h4 hT0 hf1
        _ ≤ countConst d * (∑ y ∈ Y, p y) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [hcc]
            linarith

end LightRoadNetworks
