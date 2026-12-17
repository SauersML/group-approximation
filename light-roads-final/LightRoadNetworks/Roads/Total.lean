/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LightRoadNetworks.Paths
public import LightRoadNetworks.Roads.Flat
public import LightRoadNetworks.Roads.Exist
public import LightRoadNetworks.Roads.Extend
public import LightRoadNetworks.Roads.Sums
public import LightRoadNetworks.Report
/-!
# The network and its length

`exists_network`: for a small number `ε = θ ^ 2`, take the places that `PlacesForRoads` gives, build the roads at each of them,
and add up the lengths. At crowded places the length is paid for by `CrowdedPlaces`. At the others it is bounded by the flatness
of a shortest tree, and the theorem of Jones and Okikiolu bounds the sum.
-/

@[expose] public section

open Metric Set MeasureTheory

namespace LightRoadNetworks

#report in theorem sum_biUnion_le' {α β : Type*} [DecidableEq α] [DecidableEq β] (I : Finset α) (S : α → Finset β) (f : β → ℝ)
    (hf : ∀ e, 0 ≤ f e) : ∑ e ∈ I.biUnion S, f e ≤ ∑ x ∈ I, ∑ e ∈ S x, f e := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.biUnion_empty, Finset.sum_empty, Finset.sum_empty]
  | insert a I ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_sum_add _ _ f hf).trans (by linarith)

#report in /-- The depth that belongs to a width `v`. -/
theorem exists_depth {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    ∃ k : ℕ, 2 * (2 : ℝ) ^ (-(k : ℤ)) ≤ v ∧ v < 4 * (2 : ℝ) ^ (-(k : ℤ)) := by
  obtain ⟨z, h1, h2⟩ := exists_mem_Ico_zpow hv (one_lt_two : (1 : ℝ) < 2)
  have hz : z ≤ 0 := by
    by_contra hz
    have h3 : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ z := zpow_le_zpow_right₀ one_le_two (by linarith [not_le.1 hz])
    rw [zpow_one] at h3
    linarith
  refine ⟨(1 - z).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (by linarith)]
  have h3 : (2 : ℝ) ^ z = 2 * 2 ^ (-(1 - z)) := by
    have h4 : z = 1 + -(1 - z) := by ring
    nth_rewrite 1 [h4]
    rw [zpow_add₀ two_ne_zero, zpow_one]
  have h4 : (2 : ℝ) ^ (z + 1) = 4 * 2 ^ (-(1 - z)) := by
    rw [zpow_add_one₀ two_ne_zero, h3]
    ring
  rw [h3] at h1
  rw [h4] at h2
  exact ⟨h1, h2⟩

#report in /-- The fineness of the nets. -/
theorem exists_fine {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ m : ℕ, (2 : ℝ) ^ m * θ ^ 2 ≤ 16 ∧ (2 : ℝ) ^ (-(m : ℤ)) ≤ θ ^ 2 / 8 := by
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hθ3 : θ ^ 2 ≤ 1 := pow_le_one₀ hθ.le hθ1
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (show 1 ≤ 8 / θ ^ 2 by
    rw [le_div_iff₀ hθ2]
    linarith) (one_lt_two : (1 : ℝ) < 2)
  rw [le_div_iff₀ hθ2] at h1
  rw [div_lt_iff₀ hθ2] at h2
  refine ⟨n + 1, ?_, ?_⟩
  · rw [pow_succ (2 : ℝ) n]
    linarith
  · have h3 : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    rw [zpow_neg, zpow_natCast, inv_le_iff_one_le_mul₀ h3]
    linarith

#report in /-- The number of stages. -/
theorem exists_stages {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ I : ℕ, θ * (5 / 4) ^ I ≤ 1 ∧ 4 / 5 ≤ θ * (5 / 4) ^ I := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (show 1 ≤ 1 / θ by
    rw [le_div_iff₀ hθ]
    linarith) (show (1 : ℝ) < 5 / 4 by norm_num)
  rw [le_div_iff₀ hθ] at h1
  rw [div_lt_iff₀ hθ, pow_succ] at h2
  exact ⟨n, by linarith, by linarith⟩

#report in /-- **The network and its length**, for small `ε = θ ^ 2`. -/
theorem exists_network {d : ℕ} (hd : 3 ≤ d) (hJ : JonesOkikiolu) (hA : CrowdedPlaces) (hB : PlacesForRoads) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Finset (EuclideanSpace ℝ (Fin d)), P.Nontrivial →
      ∀ θ : ℝ, 0 < θ → θ ^ 2 ≤ ε₀ → ∃ S : Finset (Sym2 (EuclideanSpace ℝ (Fin d))),
        (∀ a ∈ P, ∀ b ∈ P, HasWay S a b ((1 + C * θ ^ 2) * dist a b)) ∧
        ∑ e ∈ S, edgeLength e ≤ C * ((θ ^ d)⁻¹ * mstLength P) := by
  classical
  let o : Fin d := ⟨0, lt_of_lt_of_le (by norm_num) hd⟩
  obtain ⟨CJ, hCJ⟩ := hJ d 1000
  obtain ⟨C₀, hC₀, ⟨CA₁, hA₁⟩, c₀, hc₀, hA₂⟩ := hA d hd
  obtain ⟨c, hc, hcc, hc1⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₀ ∧ c ≤ 1 / 16 :=
    ⟨min c₀ (1 / 16), lt_min hc₀ (by norm_num), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨CA₂, hA₂⟩ := hA₂ c hc hcc
  obtain ⟨ε₀, hε₀, CB, hB⟩ := hB d CJ
  obtain ⟨CF, hCF, hF⟩ := exists_flat_bound hd o hC₀
  obtain ⟨CP, hCP, hP⟩ := exists_place_network o hc hc1
  obtain ⟨CW, hCW⟩ : ∃ CW : ℝ, CW = CP + |CB| + CP * |CB| := ⟨_, rfl⟩
  obtain ⟨CS, hCS⟩ : ∃ CS : ℝ, CS = 4 * |CA₂| + CF * (|CB| + |CJ|) := ⟨_, rfl⟩
  obtain ⟨CL, hCL⟩ : ∃ CL : ℝ, CL = 32 * c * (96 * |CA₁| + C₀ * |CB|) := ⟨_, rfl⟩
  have hCW0 : 0 ≤ CW := by
    rw [hCW]
    positivity
  have hCS0 : 0 ≤ CS := by
    rw [hCS]
    positivity
  have hCL0 : 0 ≤ CL := by
    rw [hCL]
    positivity
  refine ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), 4 + 4 * CW + CP * (5 * CS + CL), by positivity, ?_⟩
  intro P hPn θ hθ hθε
  have hε : 0 < θ ^ 2 := by positivity
  have hε1 : θ ^ 2 ≤ 1 / 2 := hθε.trans (min_le_right _ _)
  have hθ1 : θ ≤ 1 := by
    by_contra h
    have h1 := one_lt_pow₀ (not_le.1 h) two_ne_zero
    linarith
  -- the tree, the nets, and all numbers
  obtain ⟨n, a, b, haP, hbP, hPΓ, hconn, htri, hlen⟩ := exists_segments P hPn
  obtain ⟨N, hN⟩ := exists_isNet P
  obtain ⟨m, hm, hm'⟩ := exists_fine hθ hθ1
  obtain ⟨J, hJ1, hJ2⟩ := exists_stages hθ hθ1
  obtain ⟨frame, hframe⟩ := exists_frames o
  have hφ0 : ∀ i : ℕ, 0 < θ * (5 / 4) ^ i := fun i ↦ by positivity
  choose V hV1 hVs hVc using fun i : ℕ ↦ exists_directions d (hφ0 i)
  obtain ⟨q, hq⟩ := exists_place hN (m : ℤ)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ i, dist (a i) (b i) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Finset.sum_nonneg fun i _ ↦ dist_nonneg
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Set (EuclideanSpace ℝ (Fin d)), Γ = ⋃ i, segment ℝ (a i) (b i) := ⟨_, rfl⟩
  have hΓc : IsCompact Γ := by
    rw [hΓ]
    exact isCompact_iUnion fun i ↦ isCompact_seg (a i) (b i)
  have hΓm : μH[1] Γ ≤ ENNReal.ofReal M := by
    rw [hΓ, hM]
    exact hausdorffMeasure_segments_le a b
  have hjones : ∀ F : Finset (ℤ × EuclideanSpace ℝ (Fin d)), (∀ x ∈ F, x.2 ∈ N x.1) →
      ∑ x ∈ F, beta (⋃ i, segment ℝ (a i) (b i)) x.2 (1000 * 2 ^ x.1) (2 ^ x.1) ^ 2 * 2 ^ x.1 ≤
        CJ * ∑ i, dist (a i) (b i) := fun F hF ↦
    hCJ n a b hconn F fun x hx y hy hxy hne ↦ hN.le_dist (hF x hx) (hF y hy) hxy hne
  obtain ⟨I, hI, hIsum, hIroute⟩ := hB P N hN n a b haP hbP hPΓ hconn htri hjones (θ ^ 2) (m : ℤ) hε
    (hθε.trans (min_le_left _ _)) hm' q hq
  have hIbeta := hjones I hI
  rw [← hM] at hIsum hIbeta hlen
  rw [← hΓ] at hIbeta hPΓ hconn
  have hΓcon : IsConnected Γ := by
    obtain ⟨p, hp⟩ := hPn.nonempty
    exact ⟨⟨p, hPΓ (Finset.mem_coe.2 hp)⟩, hconn⟩
  have hD : ∀ x : ℤ × EuclideanSpace ℝ (Fin d), (0 : ℝ) < 2 ^ x.1 := fun x ↦ by positivity
  -- the network at each place
  let T : ℤ × EuclideanSpace ℝ (Fin d) → Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := fun x ↦
    (N (x.1 - m) ×ˢ N (x.1 - m)).filter fun p ↦ IsPair N m x.1 p.1 p.2 ∧ q p.1 p.2 = x.2
  have hT : ∀ x, ∀ p ∈ T x, p.1 ∈ N (x.1 - m) ∧ p.2 ∈ N (x.1 - m) ∧ dist p.1 x.2 ≤ 4 * 2 ^ x.1 ∧
      dist p.2 x.2 ≤ 4 * 2 ^ x.1 ∧ 2 ^ x.1 ≤ dist p.1 p.2 ∧ dist p.1 p.2 < 2 * 2 ^ x.1 := by
    intro x p hp
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hp
    have h3 := (hq _ _ _ h1).2
    rw [h2] at h3
    have h4 := h1.dist_lt
    rw [zpow_add_one₀ two_ne_zero] at h4
    have h5 := dist_triangle_left p.2 x.2 p.1
    have h6 := hD x
    exact ⟨h1.left_mem, h1.right_mem, by linarith, by linarith, h1.le_dist, by linarith⟩
  choose S hS₁ hS₂ using fun x : ℤ × EuclideanSpace ℝ (Fin d) ↦ hP θ (2 ^ x.1) J hθ (hD x) hJ1 hJ2 V
    (fun i _ ↦ hV1 i) (fun i _ ↦ hVs i) (fun i _ ↦ hVc i) frame hframe P (N (x.1 - m)) x.2 (hN.subset _) (T x) (hT x)
  refine ⟨I.biUnion S, ?_, ?_⟩
  · -- the ways
    have hpairs : ∀ j x y, IsPair N m j x y → HasWay (I.biUnion S) x y ((1 + CW * θ ^ 2) * dist x y) := by
      intro j x y hxy
      obtain ⟨l, hl, hl'⟩ := hIroute j x y hxy
      have h1 : HasWay (I.biUnion S) x y ((1 + CP * θ ^ 2) * l) := by
        refine hl.hasWay fun j a b hab hI' ↦ ?_
        have h2 : (a, b) ∈ T (j, q a b) :=
          Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hab.left_mem, hab.right_mem⟩, hab, rfl⟩
        have h3 := (hS₁ (j, q a b) (a, b) h2).mono (Finset.subset_biUnion_of_mem S hI')
        refine h3.le ?_
        have h4 : CP * θ ^ 2 * 2 ^ j ≤ CP * θ ^ 2 * dist a b := mul_le_mul_of_nonneg_left hab.le_dist (by positivity)
        change dist a b + CP * (θ ^ 2 * 2 ^ j) ≤ _
        linarith
      refine h1.le ?_
      have h2 : (1 + CP * θ ^ 2) * l ≤ (1 + CP * θ ^ 2) * ((1 + CB * θ ^ 2) * dist x y) :=
        mul_le_mul_of_nonneg_left hl' (by positivity)
      have h3 : CB * θ ^ 2 * dist x y ≤ |CB| * θ ^ 2 * dist x y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self CB) hε.le) dist_nonneg
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + CP * θ ^ 2 by positivity)
      have h5 : 0 ≤ CP * |CB| * (θ ^ 2 * dist x y) := by positivity
      have h6 := mul_le_mul_of_nonneg_right (hε1.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) h5
      rw [hCW]
      linarith
    intro x hx y hy
    have h1 := hasWay_of_pairs hN hε hε1 hCW0 hm' hpairs hx hy
    refine h1.le (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    have h2 : 0 ≤ CP * (5 * CS + CL) * θ ^ 2 := by positivity
    linarith
  · -- the length
    have hpow : ∀ i : ℕ, (2 : ℝ) ^ (-(i : ℤ)) = (1 / 2) ^ i := fun i ↦ by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    have hsub : ∀ (x : ℤ × EuclideanSpace ℝ (Fin d)) (k : ℕ), (2 : ℝ) ^ (x.1 - k) = 2 ^ x.1 * 2 ^ (-(k : ℤ)) :=
      fun x k ↦ by rw [sub_eq_add_neg, zpow_add₀ two_ne_zero]
    -- the sums over the places
    have hsum1 : ∑ x ∈ I, (2 : ℝ) ^ x.1 ≤ |CB| * (θ ^ 2)⁻¹ * M := by
      refine hIsum.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self CB) ?_) hM0)
      positivity
    have hsum2 : ∑ x ∈ I, beta Γ x.2 (1000 * 2 ^ x.1) (2 ^ x.1) ^ 2 * (2 : ℝ) ^ x.1 ≤ |CJ| * M :=
      hIbeta.trans (mul_le_mul_of_nonneg_right (le_abs_self CJ) hM0)
    -- one stage
    have hstage : ∀ i ∈ Finset.range (J + 1), ∑ x ∈ I, c * 2 ^ x.1 * (1 / 2) ^ i *
        ((roadBoxes P (V i) frame o (θ * (5 / 4) ^ i) (c * 2 ^ x.1 * (1 / 2) ^ i)
          (θ * (5 / 4) ^ i * (c * 2 ^ x.1 * (1 / 2) ^ i)) (2 ^ x.1) x.2).ncard : ℝ) ≤
        CS * ((θ ^ d)⁻¹ * M) * (4 / 5) ^ i := by
      intro i hi
      have hφ1 : θ * (5 / 4) ^ i ≤ 1 := by
        refine le_trans ?_ hJ1
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) hθ.le
      have hhalf : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hhalf0 : (0 : ℝ) < (1 / 2) ^ i := by positivity
      have hci : c * (1 / 2) ^ i ≤ 1 := by
        have h1 := mul_le_mul hc1 hhalf hhalf0.le (by norm_num)
        linarith
      obtain ⟨k, hk, hk'⟩ := exists_depth (v := θ * (5 / 4) ^ i * (c * 2 ^ (-(i : ℤ)))) (by positivity) (by
        rw [hpow]
        have h1 := mul_le_mul hφ1 hci (by positivity) zero_le_one
        linarith)
      rw [hCS]
      refine stage_sum_le I (Crowded N C₀ k) _ (fun x ↦ (2 : ℝ) ^ x.1) hd hθ hθ1 i
        (fun x ↦ beta Γ x.2 (1000 * 2 ^ x.1) (2 ^ x.1)) hM0 (abs_nonneg CA₂) hCF (abs_nonneg CB) (abs_nonneg CJ)
        (fun x ↦ (hD x).le) ?_ ?_ hsum1 hsum2
      · have h1 := hA₂ P N hN Γ hΓc hΓcon hPΓ M hM0 hΓm i (θ * (5 / 4) ^ i) (hφ0 i) (by linarith) k hk hk' (V i) (hV1 i)
          (hVs i) frame o (fun w hw ↦ hframe w (hV1 i w hw)) (I.filter fun x ↦ Crowded N C₀ k x)
          (fun x hx ↦ ⟨hI x (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩)
        have h2 : ∀ x : ℤ × EuclideanSpace ℝ (Fin d), c * 2 ^ (-(i : ℤ)) * (2 : ℝ) ^ x.1 = c * 2 ^ x.1 * (1 / 2) ^ i :=
          fun x ↦ by
            rw [hpow]
            ring
        simp only [h2] at h1
        refine h1.trans ?_
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self CA₂) ?_) ?_)
          hM0
        · positivity
        · have h3 := hφ0 i
          positivity
      · intro x hx hcr
        have h1 : c * 2 ^ x.1 * (1 / 2) ^ i = 2 ^ x.1 * (c * (1 / 2) ^ i) := by ring
        have h2 : θ * (5 / 4) ^ i * (c * 2 ^ x.1 * (1 / 2) ^ i) =
            2 ^ x.1 * (θ * (5 / 4) ^ i * (c * 2 ^ (-(i : ℤ)))) := by
          rw [hpow]
          ring
        refine hF P N hN Γ hPΓ (c * 2 ^ x.1 * (1 / 2) ^ i) (θ * (5 / 4) ^ i) x k ?_ ?_ (hφ0 i) hφ1 ?_ ?_ (V i) (hV1 i)
          (hVs i) frame hframe hcr
        · have h3 := hD x
          positivity
        · rw [h1]
          exact mul_le_of_le_one_right (hD x).le hci
        · rw [h2, hsub]
          have h3 := mul_le_mul_of_nonneg_left hk (hD x).le
          linarith
        · rw [h2, hsub]
          have h3 := mul_lt_mul_of_pos_left hk' (hD x)
          linarith
    -- the segments that begin at the net points
    have hlast : ∑ x ∈ I, c * 2 ^ x.1 * (1 / 2) ^ J *
        (((N (x.1 - m)).filter fun y ↦ dist y x.2 ≤ 16 * 2 ^ x.1).card : ℝ) ≤ CL * ((θ ^ d)⁻¹ * M) := by
      rw [hCL]
      refine last_sum_le I (Crowded N C₀ m) _ (fun x ↦ (2 : ℝ) ^ x.1) hd hθ hθ1 m hm
        (fun x ↦ (netCount N (x.1 - m) x : ℝ)) (fun x ↦ (2 : ℝ) ^ (x.1 - m)) hM0 (abs_nonneg CA₁) hC₀.le hc.le
        (half_pow_le hθ hJ1 hJ2) (fun x ↦ Nat.cast_nonneg _) (fun x ↦ by positivity) (fun x ↦ ?_) (fun x ↦ rfl) ?_ ?_ hsum1
        (abs_nonneg CB)
      · change (2 : ℝ) ^ x.1 = 2 ^ m * 2 ^ (x.1 - m)
        rw [hsub, zpow_neg, zpow_natCast, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero m two_ne_zero), mul_one]
      · have h1 := hA₁ P N hN Γ hΓc hΓcon hPΓ M hM0 hΓm m (I.filter fun x ↦ Crowded N C₀ m x)
          (fun x hx ↦ ⟨hI x (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩)
        refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self CA₁) ?_) hM0)
        positivity
      · intro x _ hcr
        exact not_lt.1 hcr
    -- all together
    have hall : ∑ e ∈ I.biUnion S, edgeLength e ≤ CP * (5 * CS * ((θ ^ d)⁻¹ * M) + CL * ((θ ^ d)⁻¹ * M)) := by
      refine (sum_biUnion_le' I S edgeLength edgeLength_nonneg).trans ((Finset.sum_le_sum fun x _ ↦ hS₂ x).trans ?_)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ hlast) hCP
      refine (Finset.sum_le_sum hstage).trans ?_
      rw [← Finset.mul_sum]
      have h1 : 0 ≤ CS * ((θ ^ d)⁻¹ * M) := by positivity
      have h2 := mul_le_mul_of_nonneg_left (sum_pow_le (J + 1)) h1
      linarith
    refine hall.trans ?_
    have h1 : (θ ^ d)⁻¹ * M ≤ (θ ^ d)⁻¹ * mstLength P := mul_le_mul_of_nonneg_left hlen (by positivity)
    have h2 : 0 ≤ (θ ^ d)⁻¹ * M := by positivity
    have h3 : 0 ≤ CP * (5 * CS + CL) := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 h3
    have h5 : 0 ≤ (4 + 4 * CW) * ((θ ^ d)⁻¹ * mstLength P) := mul_nonneg (by positivity) (h2.trans h1)
    linarith

end LightRoadNetworks
