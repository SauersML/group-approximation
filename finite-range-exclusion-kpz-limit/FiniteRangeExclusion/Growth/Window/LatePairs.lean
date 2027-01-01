/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.LateLoss

/-!
# Window moves do not matter at late times, for finitely many heights in equilibrium

Heights are measured in units of `R`, distances in units of `R ^ 2` and times in units of `R ^ 3`.

`Reads A R s F`: the function `F` reads one height at the time `s * R ^ 3`, at a site within `A * R ^ 2`, by
an increasing function of width `A * R` around the mean height, with steps of at most `A / R`.
`ReadsAll A R s Γ l G`: the functions in the list `l` and the last function `G` are of this kind, and the
times between them are the numbers in `Γ`, in units of `R ^ 3`.

`exists_pairLoss`: for fixed `A` and `Γ`, the sum of the losses of all pairs (`pairLoss`) is at most
`η * R` for every `η > 0`, for all large `R` and on all large rings.  Each pair is `exists_ring_loss`, on
the scale of its own distance in time.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Growth.Window

/-- `F` reads one height at the time `s * R ^ 3`, on the scale `R`. -/
def Reads (A R s : ℝ) (F : Front → ℝ) : Prop :=
  ∃ (x : ℤ) (f : ℤ → ℝ), |(x : ℝ)| ≤ A * R ^ 2 ∧ Slope (s * R ^ 3 / 2) (A * R) (A / R) f ∧
    F = fun h ↦ f (h x)

/-- The functions of a chain, each at its time, on the scale `R`. -/
def ReadsAll (A R : ℝ) : ℝ → List ℝ → List ((Front → ℝ) × ℝ) → (Front → ℝ) → Prop
  | s, [], l, G => l = [] ∧ Reads A R s G
  | s, γ :: Γ, l, G => ∃ (F : Front → ℝ) (l' : List ((Front → ℝ) × ℝ)),
      l = (F, γ * R ^ 3) :: l' ∧ Reads A R s F ∧ ReadsAll A R (s + γ) Γ l' G

/-- At time `0` nothing is lost. -/
theorem lossAt_zero {X : Type*} (ν : X → ℝ) (R Q : Sign.Op X) (U V : X → ℝ) :
    lossAt ν R Q 0 U V = 0 := by
  refine (tsum_congr fun h ↦ ?_).trans tsum_zero
  rw [flow_zero_left, flow_zero_left, sub_self, mul_zero, mul_zero]

/-- **One pair**, at a fixed distance `σ` in time. -/
theorem exists_pair_loss (m : ℕ) {k : ℝ} (hk : 0 ≤ k) {A : ℝ} (hA : 0 < A) {σ : ℝ} (hσ : 0 ≤ σ)
    {η : ℝ} (hη : 0 < η) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ (s : ℝ) (F G : Front → ℝ), Reads A R s F → Reads A R (s + σ) G →
      ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N →
        (shapes N)⁻¹ * lossAt (fun _ : RingHeight N ↦ 1) (grow N)
          (grow N + k • total N (meanMat m - 1)) (σ * R ^ 3) (fun h ↦ F (unroll h))
            (fun h ↦ G (unroll h)) ≤ η * R := by
  rcases hσ.eq_or_lt with h | h
  · refine ⟨1, le_rfl, fun R hR s F G _ _ ↦ ⟨0, fun N _ _ _ ↦ ?_⟩⟩
    rw [← h, zero_mul, lossAt_zero, mul_zero]
    exact mul_nonneg hη.le (zero_le_one.trans hR)
  -- the scale of this distance in time
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 3 = σ := by
    have e : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by norm_num
    refine ⟨σ ^ (1 / 3 : ℝ), Real.rpow_pos_of_pos h _, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hσ, e, Real.rpow_one]
  have r1 : r⁻¹ * r = 1 := inv_mul_cancel₀ r0.ne'
  have i0 : 0 < r⁻¹ := inv_pos.2 r0
  have j0 : 0 < r⁻¹ ^ 2 := pow_pos i0 2
  obtain ⟨B, hB⟩ : ∃ B, B = A * (r⁻¹ ^ 2 + r⁻¹ + r) := ⟨_, rfl⟩
  have B1 : A * r⁻¹ ^ 2 ≤ B := by
    rw [hB]
    exact mul_le_mul_of_nonneg_left (by linarith) hA.le
  have B2 : A * r⁻¹ ≤ B := by
    rw [hB]
    exact mul_le_mul_of_nonneg_left (by linarith) hA.le
  have B3 : A * r ≤ B := by
    rw [hB]
    exact mul_le_mul_of_nonneg_left (by linarith) hA.le
  have B0 : 0 < B := (mul_pos hA r0).trans_le B3
  obtain ⟨ρ₀, h1, h2⟩ := exists_ring_loss m hk B0 (div_pos hη r0)
  refine ⟨max 1 (ρ₀ * r⁻¹), le_max_left _ _, fun R hR s F G hF hG ↦ ?_⟩
  obtain ⟨x, f, hx, hf, rfl⟩ := hF
  obtain ⟨z, g, hz, hg, rfl⟩ := hG
  have R0 : 0 < R := one_pos.trans_le ((le_max_left _ _).trans hR)
  have hρ : ρ₀ ≤ r * R := by
    have h3 := mul_le_mul_of_nonneg_left ((le_max_right 1 (ρ₀ * r⁻¹)).trans hR) r0.le
    have e : r * (ρ₀ * r⁻¹) = ρ₀ := by linear_combination ρ₀ * r1
    rwa [e] at h3
  have ρ0 : 0 < r * R := mul_pos r0 R0
  have sites : ∀ y : ℤ, |(y : ℝ)| ≤ A * R ^ 2 → |(y : ℝ)| ≤ B * (r * R) ^ 2 := fun y hy ↦ by
    have h3 := mul_le_mul_of_nonneg_right B1 (sq_nonneg (r * R))
    have e : A * r⁻¹ ^ 2 * (r * R) ^ 2 = A * R ^ 2 := by
      linear_combination A * R ^ 2 * (r⁻¹ * r + 1) * r1
    rw [e] at h3
    exact hy.trans h3
  have width : A * R ≤ B * (r * R) := by
    have h3 := mul_le_mul_of_nonneg_right B2 ρ0.le
    have e : A * r⁻¹ * (r * R) = A * R := by linear_combination A * R * r1
    rwa [e] at h3
  have steps : A / R ≤ B / (r * R) := by
    rw [le_div_iff₀ ρ0]
    have e : A / R * (r * R) = A * r := by
      have R1 : R⁻¹ * R = 1 := inv_mul_cancel₀ R0.ne'
      linear_combination A * r * R1
    rwa [e]
  have cube : (r * R) ^ 3 = σ * R ^ 3 := by rw [mul_pow, hr]
  have hf' : Slope (s * R ^ 3 / 2) (B * (r * R)) (B / (r * R)) f := hf.widen (by
    rwa [sub_self, abs_zero, zero_add]) steps
  have hg' : Slope (s * R ^ 3 / 2 + (r * R) ^ 3 / 2) (B * (r * R)) (B / (r * R)) g := hg.widen (by
    have e : (s + σ) * R ^ 3 / 2 - (s * R ^ 3 / 2 + (r * R) ^ 3 / 2) = 0 := by
      rw [cube]
      ring
    rwa [e, abs_zero, zero_add]) steps
  obtain ⟨N₀, h3⟩ := h2 (r * R) hρ x z (sites x hx) (sites z hz) _ f g hf' hg'
  refine ⟨N₀, fun N _ hN he ↦ ?_⟩
  have h4 := h3 N hN he
  have e : η / r * (r * R) = η * R := by linear_combination η * R * r1
  rwa [cube, e] at h4

/-- The loss of the first function with all later ones. -/
theorem exists_later_loss (m : ℕ) {k : ℝ} (hk : 0 ≤ k) {A : ℝ} (hA : 0 < A) : ∀ (Γ : List ℝ) {σ : ℝ},
    0 ≤ σ → (∀ γ ∈ Γ, 0 ≤ γ) → ∀ {η : ℝ}, 0 < η → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀,
      ∀ (s : ℝ) (F : Front → ℝ) (l : List ((Front → ℝ) × ℝ)) (G : Front → ℝ), Reads A R s F →
        ReadsAll A R (s + σ) Γ l G → ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N →
          (shapes N)⁻¹ * ((later (fun h ↦ G (unroll h)) (pull N l)).map fun p ↦
            lossAt (fun _ : RingHeight N ↦ 1) (grow N) (grow N + k • total N (meanMat m - 1))
              (σ * R ^ 3 + p.2) (fun h ↦ F (unroll h)) p.1).sum ≤ η * R := by
  intro Γ
  induction Γ with
  | nil =>
    intro σ hσ _ η hη
    obtain ⟨R₀, h1, h2⟩ := exists_pair_loss m hk hA hσ hη
    refine ⟨R₀, h1, fun R hR s F l G hF hG ↦ ?_⟩
    obtain ⟨rfl, hG⟩ := hG
    obtain ⟨N₀, h3⟩ := h2 R hR s F G hF hG
    refine ⟨N₀, fun N _ hN he ↦ ?_⟩
    have h4 := h3 N hN he
    change (shapes N)⁻¹ * (lossAt (fun _ : RingHeight N ↦ 1) (grow N)
      (grow N + k • total N (meanMat m - 1)) (σ * R ^ 3 + 0) (fun h ↦ F (unroll h))
        (fun h ↦ G (unroll h)) + 0) ≤ η * R
    rwa [add_zero, add_zero]
  | cons γ Γ ih =>
    intro σ hσ hΓ η hη
    have hγ := hΓ γ List.mem_cons_self
    obtain ⟨R₁, h1, h2⟩ := exists_pair_loss m hk hA hσ (half_pos hη)
    obtain ⟨R₂, -, h3⟩ := ih (add_nonneg hσ hγ) (fun γ' h ↦ hΓ γ' (List.mem_cons_of_mem γ h))
      (half_pos hη)
    refine ⟨max R₁ R₂, h1.trans (le_max_left _ _), fun R hR s F l G hF hG ↦ ?_⟩
    obtain ⟨F₁, l', rfl, hF₁, hG⟩ := hG
    rw [add_assoc] at hG
    obtain ⟨N₁, h4⟩ := h2 R ((le_max_left _ _).trans hR) s F F₁ hF hF₁
    obtain ⟨N₂, h5⟩ := h3 R ((le_max_right _ _).trans hR) s F l' G hF hG
    refine ⟨max N₁ N₂, fun N _ hN he ↦ ?_⟩
    have h6 := h4 N ((le_max_left _ _).trans hN) he
    have h7 := h5 N ((le_max_right _ _).trans hN) he
    change (shapes N)⁻¹ * (lossAt (fun _ : RingHeight N ↦ 1) (grow N)
      (grow N + k • total N (meanMat m - 1)) (σ * R ^ 3 + 0) (fun h ↦ F (unroll h))
        (fun h ↦ F₁ (unroll h)) +
      (((later (fun h ↦ G (unroll h)) (pull N l')).map fun p ↦ (p.1, γ * R ^ 3 + p.2)).map fun p ↦
        lossAt (fun _ : RingHeight N ↦ 1) (grow N) (grow N + k • total N (meanMat m - 1))
          (σ * R ^ 3 + p.2) (fun h ↦ F (unroll h)) p.1).sum) ≤ η * R
    have e : ((later (fun h ↦ G (unroll h)) (pull N l')).map fun p ↦ (p.1, γ * R ^ 3 + p.2)).map
        (fun p ↦ lossAt (fun _ : RingHeight N ↦ 1) (grow N) (grow N + k • total N (meanMat m - 1))
          (σ * R ^ 3 + p.2) (fun h ↦ F (unroll h)) p.1) =
        (later (fun h ↦ G (unroll h)) (pull N l')).map fun p ↦
          lossAt (fun _ : RingHeight N ↦ 1) (grow N) (grow N + k • total N (meanMat m - 1))
            ((σ + γ) * R ^ 3 + p.2) (fun h ↦ F (unroll h)) p.1 := by
      rw [List.map_map]
      refine List.map_congr_left fun p _ ↦ ?_
      have e1 : σ * R ^ 3 + (γ * R ^ 3 + p.2) = (σ + γ) * R ^ 3 + p.2 := by ring
      exact congrArg (fun t ↦ lossAt (fun _ : RingHeight N ↦ 1) (grow N)
        (grow N + k • total N (meanMat m - 1)) t (fun h ↦ F (unroll h)) p.1) e1
    rw [e, add_zero, mul_add]
    linarith

/-- **All pairs of a chain at late times.** -/
theorem exists_pairLoss (m : ℕ) {k : ℝ} (hk : 0 ≤ k) {A : ℝ} (hA : 0 < A) : ∀ (Γ : List ℝ),
    (∀ γ ∈ Γ, 0 ≤ γ) → ∀ {η : ℝ}, 0 < η → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀,
      ∀ (s : ℝ) (l : List ((Front → ℝ) × ℝ)) (G : Front → ℝ), ReadsAll A R s Γ l G →
        ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N →
          (shapes N)⁻¹ * pairLoss (fun _ : RingHeight N ↦ 1) (grow N)
            (grow N + k • total N (meanMat m - 1)) (fun h ↦ G (unroll h)) (pull N l) ≤ η * R := by
  intro Γ
  induction Γ with
  | nil =>
    intro _ η hη
    refine ⟨1, le_rfl, fun R hR s l G hG ↦ ⟨0, fun N _ _ _ ↦ ?_⟩⟩
    obtain ⟨rfl, -⟩ := hG
    change (shapes N)⁻¹ * 0 ≤ η * R
    rw [mul_zero]
    exact mul_nonneg hη.le (zero_le_one.trans hR)
  | cons γ Γ ih =>
    intro hΓ η hη
    have hΓ' : ∀ γ' ∈ Γ, 0 ≤ γ' := fun γ' h ↦ hΓ γ' (List.mem_cons_of_mem γ h)
    obtain ⟨R₁, h1, h2⟩ := exists_later_loss m hk hA Γ (hΓ γ List.mem_cons_self) hΓ' (half_pos hη)
    obtain ⟨R₂, -, h3⟩ := ih hΓ' (half_pos hη)
    refine ⟨max R₁ R₂, h1.trans (le_max_left _ _), fun R hR s l G hG ↦ ?_⟩
    obtain ⟨F, l', rfl, hF, hG⟩ := hG
    obtain ⟨N₁, h4⟩ := h2 R ((le_max_left _ _).trans hR) s F l' G hF hG
    obtain ⟨N₂, h5⟩ := h3 R ((le_max_right _ _).trans hR) (s + γ) l' G hG
    refine ⟨max N₁ N₂, fun N _ hN he ↦ ?_⟩
    have h6 := h4 N ((le_max_left _ _).trans hN) he
    have h7 := h5 N ((le_max_right _ _).trans hN) he
    change (shapes N)⁻¹ * (((later (fun h ↦ G (unroll h)) (pull N l')).map fun p ↦
      lossAt (fun _ : RingHeight N ↦ 1) (grow N) (grow N + k • total N (meanMat m - 1))
        (γ * R ^ 3 + p.2) (fun h ↦ F (unroll h)) p.1).sum +
      pairLoss (fun _ : RingHeight N ↦ 1) (grow N) (grow N + k • total N (meanMat m - 1))
        (fun h ↦ G (unroll h)) (pull N l')) ≤ η * R
    rw [mul_add]
    linarith

end FiniteRangeExclusion.Growth.Window
