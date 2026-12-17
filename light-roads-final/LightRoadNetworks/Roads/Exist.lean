/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LightRoadNetworks.Nets
public import LightRoadNetworks.Report
/-!
# Nets, finite sets of directions, and bases

* `exists_isNet`: every finite set has a decreasing sequence of nets.
* `exists_directions`: for each `φ > 0` there is a finite set of unit vectors with mutual distances at least `φ` such that
  every unit vector is within `φ` of one of them.
* `exists_frames`: each unit vector `w` is the vector with the number `o` of an orthonormal basis.
-/

@[expose] public section

open Metric Set

namespace LightRoadNetworks

#report in /-- A finite set has a subset with mutual distances at least `r` that comes closer than `r` to every point. -/
theorem exists_sep_subset {X : Type*} [MetricSpace X] (S : Finset X) {r : ℝ} (hr : 0 < r) :
    ∃ N ⊆ S, Sep N r ∧ ∀ x ∈ S, ∃ y ∈ N, dist x y < r := by
  classical
  obtain ⟨N, hN, hmax⟩ := Finset.exists_max_image (S.powerset.filter fun N ↦ Sep N r) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset S, fun x hx ↦ absurd hx (Finset.notMem_empty x)⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hN
  have h1' := Finset.mem_powerset.1 h1
  refine ⟨N, h1', h2, fun x hx ↦ ?_⟩
  by_contra hcon
  have h3 : ∀ y ∈ N, r ≤ dist x y := fun y hy ↦ not_lt.1 fun h ↦ hcon ⟨y, hy, h⟩
  have hxN : x ∉ N := fun h ↦ by
    have h4 := h3 x h
    rw [dist_self] at h4
    linarith
  have h5 : Sep (insert x N) r := by
    intro y hy z hz hyz
    rcases Finset.mem_insert.1 hy with rfl | hy' <;> rcases Finset.mem_insert.1 hz with rfl | hz'
    · exact absurd rfl hyz
    · exact h3 z hz'
    · rw [dist_comm]
      exact h3 y hy'
    · exact h2 y hy' z hz' hyz
  have h6 := hmax (insert x N) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hx h1'), h5⟩)
  rw [Finset.card_insert_of_notMem hxN] at h6
  exact absurd h6 (Nat.not_succ_le_self _)

#report in /-- Different points of a finite set have a distance of at least some power of two. -/
theorem exists_zpow_le_dist {X : Type*} [MetricSpace X] (P : Finset X) : ∃ j₀ : ℤ, Sep P ((2 : ℝ) ^ j₀) := by
  classical
  rcases P.offDiag.eq_empty_or_nonempty with h | h
  · refine ⟨0, fun x hx y hy hxy ↦ ?_⟩
    have h1 : (x, y) ∈ P.offDiag := Finset.mem_offDiag.2 ⟨hx, hy, hxy⟩
    rw [h] at h1
    exact absurd h1 (Finset.notMem_empty _)
  · obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image P.offDiag (fun p ↦ dist p.1 p.2) h
    obtain ⟨-, -, hne⟩ := Finset.mem_offDiag.1 hp
    obtain ⟨j₀, h1, -⟩ := exists_mem_Ico_zpow (dist_pos.2 hne) one_lt_two
    exact ⟨j₀, fun x hx y hy hxy ↦ h1.trans (hmin (x, y) (Finset.mem_offDiag.2 ⟨hx, hy, hxy⟩))⟩

variable {d : ℕ}

#report in /-- **Every finite set has a decreasing sequence of nets.** -/
theorem exists_isNet (P : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ N : ℤ → Finset (EuclideanSpace ℝ (Fin d)), IsNet P N := by
  classical
  obtain ⟨j₀, hj₀⟩ := exists_zpow_le_dist P
  have hex : ∀ (S : Finset (EuclideanSpace ℝ (Fin d))) (n : ℕ), ∃ N ⊆ S, Sep N ((2 : ℝ) ^ (j₀ + n)) ∧
      ∀ x ∈ S, ∃ y ∈ N, dist x y < 2 ^ (j₀ + n) := fun S n ↦ exists_sep_subset S (by positivity)
  choose f hf1 hf2 hf3 using hex
  let M : ℕ → Finset (EuclideanSpace ℝ (Fin d)) := fun n ↦
    Nat.rec (motive := fun _ ↦ Finset (EuclideanSpace ℝ (Fin d))) P (fun n S ↦ f S (n + 1)) n
  have hM0 : M 0 = P := rfl
  have hMs : ∀ n, M (n + 1) = f (M n) (n + 1) := fun n ↦ rfl
  have hanti : Antitone M := antitone_nat_of_succ_le fun n ↦ by
    rw [hMs]
    exact hf1 _ _
  have hsub : ∀ n, M n ⊆ P := fun n ↦ hanti (Nat.zero_le n)
  have hsep : ∀ n : ℕ, Sep (M n) ((2 : ℝ) ^ (j₀ + n)) := by
    intro n
    cases n with
    | zero =>
      rw [hM0, Nat.cast_zero, add_zero]
      exact hj₀
    | succ n =>
      rw [hMs]
      exact hf2 _ _
  have hpow : ∀ j : ℤ, (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := fun j ↦ by
    rw [zpow_add_one₀ two_ne_zero, mul_comm]
  have hdense : ∀ n : ℕ, ∀ x ∈ P, ∃ y ∈ M n, dist x y ≤ 2 ^ (j₀ + n + 1) - 2 ^ (j₀ + 1) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      refine ⟨x, hx, ?_⟩
      rw [dist_self, Nat.cast_zero, add_zero, sub_self]
    | succ n ih =>
      intro x hx
      obtain ⟨y, hy, h1⟩ := ih x hx
      obtain ⟨z, hz, h2⟩ := hf3 (M n) (n + 1) y hy
      refine ⟨z, hz, ?_⟩
      have h3 : j₀ + ((n + 1 : ℕ) : ℤ) = j₀ + n + 1 := by
        push_cast
        ring
      rw [h3] at h2 ⊢
      rw [hpow (j₀ + n + 1)]
      have h4 := dist_triangle x y z
      linarith
  refine ⟨fun j ↦ M (j - j₀).toNat, fun j ↦ hsub _, fun i j hij ↦ hanti (Int.toNat_le_toNat (by linarith)),
    ⟨j₀, fun j hj ↦ ?_⟩, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [Int.toNat_of_nonpos (by linarith), hM0]
  · rcases le_total j₀ j with hj | hj
    · have h1 := hsep (j - j₀).toNat
      rw [Int.toNat_of_nonneg (by linarith), add_sub_cancel] at h1
      exact h1
    · change Sep (M (j - j₀).toNat) _
      rw [Int.toNat_of_nonpos (by linarith), hM0]
      exact fun x hx y hy hxy ↦ (zpow_le_zpow_right₀ one_le_two hj).trans (hj₀ x hx y hy hxy)
  · intro x hx
    rcases le_total j₀ j with hj | hj
    · obtain ⟨y, hy, h1⟩ := hdense (j - j₀).toNat x hx
      rw [Int.toNat_of_nonneg (by linarith), add_sub_cancel] at h1
      have h2 : (0 : ℝ) < 2 ^ (j₀ + 1) := by positivity
      exact ⟨y, hy, by linarith⟩
    · refine ⟨x, ?_, ?_⟩
      · rw [Int.toNat_of_nonpos (by linarith), hM0]
        exact hx
      · rw [dist_self]
        positivity

#report in /-- **A finite set of directions.** -/
theorem exists_directions (d : ℕ) {φ : ℝ} (hφ : 0 < φ) : ∃ V : Finset (EuclideanSpace ℝ (Fin d)),
    (∀ w ∈ V, ‖w‖ = 1) ∧ Sep V φ ∧ ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → ∃ w ∈ V, ‖w - u‖ ≤ φ := by
  classical
  by_contra hcon
  -- otherwise there are such sets with any number of points
  have key : ∀ n : ℕ, ∃ V : Finset (EuclideanSpace ℝ (Fin d)), (∀ w ∈ V, ‖w‖ = 1) ∧ Sep V φ ∧ V.card = n := by
    intro n
    induction n with
    | zero => exact ⟨∅, fun w hw ↦ absurd hw (Finset.notMem_empty w), fun w hw ↦ absurd hw (Finset.notMem_empty w), rfl⟩
    | succ n ih =>
      obtain ⟨V, h1, h2, h3⟩ := ih
      have h4 : ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧ ∀ w ∈ V, φ < ‖w - u‖ := by
        by_contra h5
        refine hcon ⟨V, h1, h2, fun u hu ↦ ?_⟩
        by_contra h6
        exact h5 ⟨u, hu, fun w hw ↦ not_le.1 fun h7 ↦ h6 ⟨w, hw, h7⟩⟩
      obtain ⟨u, hu, h5⟩ := h4
      have h6 : u ∉ V := fun h ↦ by
        have h7 := h5 u h
        rw [sub_self, norm_zero] at h7
        linarith
      refine ⟨insert u V, fun w hw ↦ ?_, fun y hy z hz hyz ↦ ?_, by rw [Finset.card_insert_of_notMem h6, h3]⟩
      · rcases Finset.mem_insert.1 hw with rfl | hw'
        · exact hu
        · exact h1 w hw'
      · rcases Finset.mem_insert.1 hy with rfl | hy' <;> rcases Finset.mem_insert.1 hz with rfl | hz'
        · exact absurd rfl hyz
        · rw [dist_comm, dist_eq_norm]
          exact (h5 z hz').le
        · rw [dist_eq_norm]
          exact (h5 y hy').le
        · exact h2 y hy' z hz' hyz
  obtain ⟨C, hC⟩ := exists_card_le_of_sep (EuclideanSpace ℝ (Fin d)) φ⁻¹
  obtain ⟨V, h1, h2, h3⟩ := key (C + 1)
  have h4 := hC φ hφ 0 V (fun w hw ↦ by rw [dist_zero_right, h1 w hw, inv_mul_cancel₀ hφ.ne']) h2
  rw [h3] at h4
  exact absurd h4 (Nat.not_succ_le_self C)

#report in /-- **Bases that contain a given unit vector.** -/
theorem exists_frames (o : Fin d) :
    ∃ frame : EuclideanSpace ℝ (Fin d) → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      ∀ w, ‖w‖ = 1 → frame w o = w := by
  have key : ∀ w : EuclideanSpace ℝ (Fin d), ∃ b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      ‖w‖ = 1 → b o = w := by
    intro w
    by_cases hw : ‖w‖ = 1
    · have h1 : Orthonormal ℝ (({o} : Set (Fin d)).domRestrict fun _ ↦ w) := by
        refine ⟨fun i ↦ hw, fun i i' hii' ↦ ?_⟩
        have h2 : (i : Fin d) = o := i.2
        have h3 : (i' : Fin d) = o := i'.2
        exact absurd (Subtype.ext (h2.trans h3.symm)) hii'
      obtain ⟨b, hb⟩ := h1.exists_orthonormalBasis_extension_of_card_eq (by
        rw [finrank_euclideanSpace_fin, Fintype.card_fin])
      exact ⟨b, fun _ ↦ hb o (Set.mem_singleton o)⟩
    · exact ⟨EuclideanSpace.basisFun (Fin d) ℝ, fun h ↦ absurd h hw⟩
  choose frame hframe using key
  exact ⟨frame, hframe⟩

end LightRoadNetworks
