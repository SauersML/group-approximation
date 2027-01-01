/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.LateMean
public import FiniteRangeExclusion.Growth.Window.LateTail

/-!
# Exclusion of finite range and growth have the same late heights

Let `p` be a jump law of finite range with positive drift whose symmetrised law is irreducible.
`ring_heights_agree`: `ring_means_agree` holds for all bounded Lipschitz functions, not only for those with
bounded support.  So this covers products of cosines and sines, that is, the joint characteristic function of
finitely many heights, minus their means and divided by `R`.  No limit is assumed, neither for the
exclusion process nor for the totally asymmetric process.

The functions are cut off at a large height `W`.  What this changes is at most the probability of a large
height (`abs_ringMean_cut_le`).  For the totally asymmetric process this is small by `exists_growth_tail`.
Then it is small for `p` as well, since the means of one cut-off function are nearly the same.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth

namespace Rings

variable {Ω I : Type*} [Fintype I] {R : Rings Ω I}

/-- **Changing the functions in a product.**  The functions `p.2` and `p.2 * κ` differ where `κ` is not `1`. -/
theorem abs_later_cons_sub_le (hR : R.Nonneg) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t) {f κ L L' : Ω → ℝ}
    {n : ℕ} (hf : ∀ x, |f x| ≤ B) (hκ : ∀ x, 0 ≤ κ x ∧ κ x ≤ 1) (hL : ∀ x, |L x| ≤ B ^ n)
    (hL' : ∀ x, |L' x| ≤ B ^ n) {D : Ω → ℝ} (hD : R.Tame D) (h : ∀ x, |L x - L' x| ≤ D x) (x : Ω) :
    |R.semi t (fun y ↦ f y * L y) x - R.semi t (fun y ↦ f y * κ y * L' y) x| ≤
      B ^ (n + 1) * (1 - R.semi t κ x) + B * R.semi t D x := by
  have hBn : 0 ≤ B ^ n := pow_nonneg hB n
  have b1 : ∀ y, |f y * L y| ≤ B * B ^ n := fun y ↦ by
    rw [abs_mul]
    exact mul_le_mul (hf y) (hL y) (abs_nonneg _) hB
  have b2 : ∀ y, |f y * κ y * L' y| ≤ B * B ^ n := fun y ↦ by
    rw [abs_mul, abs_mul, abs_of_nonneg (hκ y).1]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (hκ y).2).trans (hf y)) (hL' y)
      (abs_nonneg _) hB
  have t1 := tame_of_bounded (R := R) b1
  have t2 := tame_of_bounded (R := R) b2
  have tκ : R.Tame κ := tame_of_bounded (M := 1) fun y ↦
    abs_le.2 ⟨by linarith [(hκ y).1], (hκ y).2⟩
  -- the bound as one function
  have tb : R.Tame fun y ↦ B * D y + (-(B ^ (n + 1)) * κ y + B ^ (n + 1)) :=
    hD.mul_add (tκ.mul_add (tame_const _) _) _
  have eb : R.semi t (fun y ↦ B * D y + (-(B ^ (n + 1)) * κ y + B ^ (n + 1))) x =
      B ^ (n + 1) * (1 - R.semi t κ x) + B * R.semi t D x := by
    rw [semi_mul_add hD (tκ.mul_add (tame_const _) _), semi_mul_add tκ (tame_const _), semi_const]
    ring
  have key : ∀ y, |f y * L y - f y * κ y * L' y| ≤
      B * D y + (-(B ^ (n + 1)) * κ y + B ^ (n + 1)) := by
    intro y
    have e : f y * L y - f y * κ y * L' y =
        f y * κ y * (L y - L' y) + f y * (1 - κ y) * L y := by ring
    have k0 := (hκ y).1
    have k1 : 0 ≤ 1 - κ y := sub_nonneg.2 (hκ y).2
    have h1 : |f y * κ y * (L y - L' y)| ≤ B * D y := by
      rw [abs_mul, abs_mul, abs_of_nonneg k0]
      exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (hκ y).2).trans (hf y)) (h y)
        (abs_nonneg _) hB
    have h2 : |f y * (1 - κ y) * L y| ≤ B * (1 - κ y) * B ^ n := by
      rw [abs_mul, abs_mul, abs_of_nonneg k1]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hf y) k1) (hL y) (abs_nonneg _)
        (mul_nonneg hB k1)
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    ring
  rw [← eb]
  refine abs_le.2 ⟨?_, ?_⟩
  · have h1 : R.semi t (fun y ↦ f y * κ y * L' y) x ≤ R.semi t (fun y ↦ 1 * (f y * L y) +
        (B * D y + (-(B ^ (n + 1)) * κ y + B ^ (n + 1)))) x :=
      semi_le_semi hR ht t2 (t1.mul_add tb 1) (fun y ↦ by linarith [(abs_le.1 (key y)).1]) x
    rw [semi_mul_add t1 tb] at h1
    linarith
  · have h1 : R.semi t (fun y ↦ f y * L y) x ≤ R.semi t (fun y ↦ 1 * (f y * κ y * L' y) +
        (B * D y + (-(B ^ (n + 1)) * κ y + B ^ (n + 1)))) x :=
      semi_le_semi hR ht t1 (t2.mul_add tb 1) (fun y ↦ by linarith [(abs_le.1 (key y)).2]) x
    rw [semi_mul_add t2 tb] at h1
    linarith

end Rings

namespace Window

/-- The same looks through `κ` times their functions. -/
noncomputable def cutLooks (κ : ℝ → ℝ) (P : List Look) : List Look :=
  P.map fun r ↦ ⟨r.wait, r.site, fun u ↦ r.test u * κ u⟩

/-- For each look of `P` a single look through `κ`, at the same site and time. -/
def singles (κ : ℝ → ℝ) : ℝ → List Look → List Look
  | _, [] => []
  | s, r :: P => ⟨s + r.wait, r.site, κ⟩ :: singles κ (s + r.wait) P

theorem mem_singles {κ : ℝ → ℝ} : ∀ {P : List Look} {s : ℝ}, 0 ≤ s → (∀ r ∈ P, 0 ≤ r.wait) →
    ∀ e ∈ singles κ s P, 0 ≤ e.wait ∧ e.test = κ ∧ ∃ r ∈ P, e.site = r.site := by
  intro P
  induction P with
  | nil => exact fun {_} _ _ e he ↦ absurd he List.not_mem_nil
  | cons r P ih =>
    intro s hs hP e he
    have h1 : 0 ≤ s + r.wait := add_nonneg hs (hP r List.mem_cons_self)
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨h1, rfl, r, List.mem_cons_self, rfl⟩
    · obtain ⟨h2, h3, r', h4, h5⟩ := ih h1 (fun r' h ↦ hP r' (List.mem_cons_of_mem r h)) e he
      exact ⟨h2, h3, r', List.mem_cons_of_mem r h4, h5⟩

section Cut

variable {N : ℕ} [NeZero N]

/-- The mean of a single look from one start. -/
noncomputable def oneMean (N : ℕ) [NeZero N] (q : ℤ →₀ ℝ) (R : ℝ) (e : Look) (h : RingHeight N) : ℝ :=
  (exclusionRings N q).semi (e.wait * R ^ 3) (fun g ↦ e.value R e.wait (unroll g)) h

/-- **Cutting the functions off**, for one start.  Here the looks begin at the time `s * R ^ 3` and the start
is at time `0`. -/
theorem semi_cut_le {q : ℤ →₀ ℝ} (hq : ∀ v, 0 ≤ q v) {B : ℝ} (hB : 1 ≤ B) {κ : ℝ → ℝ}
    (hκ : ∀ u, 0 ≤ κ u ∧ κ u ≤ 1) {R : ℝ} (hR : 0 ≤ R) :
    ∀ (P : List Look) (s : ℝ), 0 ≤ s → (∀ r ∈ P, 0 ≤ r.wait ∧ ∀ u, |r.test u| ≤ B) →
      ∃ D : RingHeight N → ℝ, (exclusionRings N q).Tame D ∧
        (∀ h, |(exclusionRings N q).later (plan N R s P) 1 h -
          (exclusionRings N q).later (plan N R s (cutLooks κ P)) 1 h| ≤ D h) ∧
        ∀ h, (exclusionRings N q).semi (s * R ^ 3) D h ≤
          B ^ P.length * ((singles κ s P).map fun e ↦ 1 - oneMean N q R e h).sum := by
  have B0 : 0 ≤ B := zero_le_one.trans hB
  have hR' := exclusionRings_nonneg (N := N) hq
  have R3 : 0 ≤ R ^ 3 := pow_nonneg hR 3
  have bounds : ∀ (P : List Look) (s : ℝ), (∀ r ∈ P, 0 ≤ r.wait ∧ ∀ u, |r.test u| ≤ B) →
      ∀ h : RingHeight N, |(exclusionRings N q).later (plan N R s P) 1 h| ≤ B ^ P.length := by
    intro P s hP h
    have h1 := Rings.abs_later_le hR' (B := B) (plan N R s P) (fun p hp ↦ by
      obtain ⟨r, hr, s', rfl⟩ := mem_plan hp
      exact ⟨mul_nonneg (hP r hr).1 R3, fun g ↦ (hP r hr).2 _⟩) h
    rwa [length_plan] at h1
  intro P
  induction P with
  | nil =>
    intro s hs _
    refine ⟨fun _ ↦ 0, Rings.tame_const 0, fun h ↦ ?_, fun h ↦ ?_⟩
    · change |(1 : ℝ) - 1| ≤ 0
      rw [sub_self, abs_zero]
    · rw [Rings.semi_const]
      change (0 : ℝ) ≤ B ^ 0 * 0
      rw [mul_zero]
  | cons r P ih =>
    intro s hs hP
    obtain ⟨w0, hr⟩ := hP r List.mem_cons_self
    have hP' : ∀ r' ∈ P, 0 ≤ r'.wait ∧ ∀ u, |r'.test u| ≤ B := fun r' h ↦
      hP r' (List.mem_cons_of_mem r h)
    have s1 : 0 ≤ s + r.wait := add_nonneg hs w0
    obtain ⟨D, tD, h1, h2⟩ := ih (s + r.wait) s1 hP'
    have cut : ∀ r' ∈ cutLooks κ P, 0 ≤ r'.wait ∧ ∀ u, |r'.test u| ≤ B := by
      intro r' h
      obtain ⟨r'', h3, rfl⟩ := List.mem_map.1 h
      refine ⟨(hP' r'' h3).1, fun u ↦ ?_⟩
      change |r''.test u * κ u| ≤ B
      rw [abs_mul, abs_of_nonneg (hκ u).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hκ u).2).trans ((hP' r'' h3).2 u)
    obtain ⟨t, ht⟩ : ∃ t, t = r.wait * R ^ 3 := ⟨_, rfl⟩
    have t0 : 0 ≤ t := by
      rw [ht]
      exact mul_nonneg w0 R3
    obtain ⟨k, hk⟩ : ∃ k : RingHeight N → ℝ, k = fun g ↦
      (⟨s + r.wait, r.site, κ⟩ : Look).value R (s + r.wait) (unroll g) := ⟨_, rfl⟩
    have k01 : ∀ g, 0 ≤ k g ∧ k g ≤ 1 := fun g ↦ by
      rw [hk]
      exact hκ _
    have tk : (exclusionRings N q).Tame k := Rings.tame_of_bounded (M := 1) fun g ↦
      abs_le.2 ⟨by linarith [(k01 g).1], (k01 g).2⟩
    have len : (cutLooks κ P).length = P.length := List.length_map _
    have h3 := Rings.abs_later_cons_sub_le (R := exclusionRings N q) hR' B0 t0 (n := P.length)
      (f := fun g ↦ r.value R (s + r.wait) (unroll g)) (κ := k)
      (L := (exclusionRings N q).later (plan N R (s + r.wait) P) 1)
      (L' := (exclusionRings N q).later (plan N R (s + r.wait) (cutLooks κ P)) 1)
      (fun g ↦ hr _) k01 (bounds P _ hP') (fun g ↦ by
        rw [← len]
        exact bounds _ _ cut g) tD h1
    -- the bound at the time of the look before
    have tb : (exclusionRings N q).Tame fun g ↦
        -(B ^ (P.length + 1)) * (exclusionRings N q).semi t k g +
          (B * (exclusionRings N q).semi t D g + B ^ (P.length + 1)) :=
      (tk.semi t).mul_add ((tD.semi t).mul_add (Rings.tame_const _) _) _
    refine ⟨fun g ↦ -(B ^ (P.length + 1)) * (exclusionRings N q).semi t k g +
      (B * (exclusionRings N q).semi t D g + B ^ (P.length + 1)), tb, fun h ↦ ?_, fun h ↦ ?_⟩
    · have e1 : (exclusionRings N q).later (plan N R s (r :: P)) 1 h =
          (exclusionRings N q).semi t (fun g ↦ r.value R (s + r.wait) (unroll g) *
            (exclusionRings N q).later (plan N R (s + r.wait) P) 1 g) h := by
        rw [ht]
        rfl
      have e2 : (exclusionRings N q).later (plan N R s (cutLooks κ (r :: P))) 1 h =
          (exclusionRings N q).semi t (fun g ↦ r.value R (s + r.wait) (unroll g) * k g *
            (exclusionRings N q).later (plan N R (s + r.wait) (cutLooks κ P)) 1 g) h := by
        rw [ht, hk]
        rfl
      rw [e1, e2]
      refine (h3 h).trans (le_of_eq ?_)
      change B ^ (P.length + 1) * (1 - (exclusionRings N q).semi t k h) +
        B * (exclusionRings N q).semi t D h = -(B ^ (P.length + 1)) * (exclusionRings N q).semi t k h +
          (B * (exclusionRings N q).semi t D h + B ^ (P.length + 1))
      ring
    · have time : s * R ^ 3 + t = (s + r.wait) * R ^ 3 := by
        rw [ht]
        ring
      rw [Rings.semi_mul_add (tk.semi t) ((tD.semi t).mul_add (Rings.tame_const _) _),
        Rings.semi_mul_add (tD.semi t) (Rings.tame_const _), Rings.semi_const,
        ← Rings.semi_add tk, ← Rings.semi_add tD, time]
      have h4 := h2 h
      have e3 : (exclusionRings N q).semi ((s + r.wait) * R ^ 3) k h =
          oneMean N q R ⟨s + r.wait, r.site, κ⟩ h := by
        rw [hk]
        rfl
      have e4 : ((singles κ s (r :: P)).map fun e ↦ 1 - oneMean N q R e h).sum =
          1 - oneMean N q R ⟨s + r.wait, r.site, κ⟩ h +
            ((singles κ (s + r.wait) P).map fun e ↦ 1 - oneMean N q R e h).sum := by
        change (((⟨s + r.wait, r.site, κ⟩ : Look) :: singles κ (s + r.wait) P).map fun e ↦
          1 - oneMean N q R e h).sum = _
        rw [List.map_cons, List.sum_cons]
      rw [e3, e4, List.length_cons]
      have h5 := mul_le_mul_of_nonneg_left h4 B0
      have e5 : B ^ (P.length + 1) = B * B ^ P.length := pow_succ' B P.length
      rw [e5]
      linarith

theorem ringMean_single (q : ℤ →₀ ℝ) (R : ℝ) (e : Look) : ringMean N q R [e] =
    (shapes N)⁻¹ * ∑' h : RingHeight N, if h.1 0 = 0 then oneMean N q R e h else 0 := by
  have e1 : (fun g : RingHeight N ↦ e.value R (0 + e.wait) (unroll g) *
      (exclusionRings N q).later [] 1 g) = fun g ↦ e.value R e.wait (unroll g) := by
    funext g
    rw [zero_add]
    exact mul_one _
  have e2 : ∀ h : RingHeight N, (exclusionRings N q).later (plan N R 0 [e]) 1 h = oneMean N q R e h := by
    intro h
    rw [oneMean, ← e1]
    rfl
  unfold ringMean
  exact congrArg ((shapes N)⁻¹ * ·) (tsum_congr fun h ↦ by rw [e2])

/-- The mean over all starts of a sum over a list. -/
theorem ring_list_sum (he : Even N) (l : List Look) (u : Look → RingHeight N → ℝ) :
    (shapes N)⁻¹ * ∑' h : RingHeight N, (if h.1 0 = 0 then (l.map fun e ↦ 1 - u e h).sum else 0) =
      (l.map fun e ↦ 1 - (shapes N)⁻¹ * ∑' h : RingHeight N, if h.1 0 = 0 then u e h else 0).sum := by
  have s0 := (shapes_pos he).ne'
  induction l with
  | nil =>
    change (shapes N)⁻¹ * ∑' h : RingHeight N, (if h.1 0 = 0 then (0 : ℝ) else 0) = 0
    simp only [ite_self, tsum_zero, mul_zero]
  | cons e l ih =>
    have h1 : ∀ h : RingHeight N,
        (if h.1 0 = 0 then ((e :: l).map fun e ↦ 1 - u e h).sum else 0) =
          ((if h.1 0 = 0 then (1 : ℝ) else 0) - if h.1 0 = 0 then u e h else 0) +
            if h.1 0 = 0 then (l.map fun e ↦ 1 - u e h).sum else 0 := by
      intro h
      rw [List.map_cons, List.sum_cons]
      split_ifs
      · rfl
      · rw [sub_zero, add_zero]
    rw [tsum_congr h1, ((summable_zero _).sub (summable_zero _)).tsum_add (summable_zero _),
      (summable_zero _).tsum_sub (summable_zero _), tsum_shapes, mul_add, ih, mul_sub,
      inv_mul_cancel₀ s0, List.map_cons, List.sum_cons]

/-- **Cutting the functions off** changes the mean of the product by at most the means of single looks
at what is cut off. -/
theorem abs_ringMean_cut_le (he : Even N) {q : ℤ →₀ ℝ} (hq : ∀ v, 0 ≤ q v) {B : ℝ} (hB : 1 ≤ B)
    {κ : ℝ → ℝ} (hκ : ∀ u, 0 ≤ κ u ∧ κ u ≤ 1) {R : ℝ} (hR : 0 ≤ R) {P : List Look}
    (hP : ∀ r ∈ P, 0 ≤ r.wait ∧ ∀ u, |r.test u| ≤ B) :
    |ringMean N q R P - ringMean N q R (cutLooks κ P)| ≤
      B ^ P.length * ((singles κ 0 P).map fun e ↦ 1 - ringMean N q R [e]).sum := by
  obtain ⟨D, tD, h1, h2⟩ := semi_cut_le (N := N) hq hB hκ hR P 0 le_rfl hP
  have s0 := shapes_pos he
  have h3 : ∀ h, D h ≤ B ^ P.length * ((singles κ 0 P).map fun e ↦ 1 - oneMean N q R e h).sum := by
    intro h
    have h4 := h2 h
    rwa [zero_mul, Rings.semi_zero tD] at h4
  have e1 : (singles κ 0 P).map (fun e ↦ 1 - ringMean N q R [e]) = (singles κ 0 P).map fun e ↦
      1 - (shapes N)⁻¹ * ∑' h : RingHeight N, if h.1 0 = 0 then oneMean N q R e h else 0 :=
    List.map_congr_left fun e _ ↦ by rw [ringMean_single]
  rw [e1, ← ring_list_sum he, ringMean, ringMean, ← mul_sub,
    ← (summable_zero _).tsum_sub (summable_zero _), abs_mul, abs_of_pos (inv_pos.2 s0), mul_left_comm,
    ← tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 s0.le)
  have s1 := (summable_zero (N := N) fun h ↦
    ((singles κ 0 P).map fun e ↦ 1 - oneMean N q R e h).sum).mul_left (B ^ P.length)
  refine (Real.norm_eq_abs _).symm.trans_le (tsum_of_norm_bounded s1.hasSum fun h ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases h0 : h.1 0 = 0
  · rw [if_pos h0, if_pos h0, if_pos h0]
    exact (h1 h).trans (h3 h)
  · rw [if_neg h0, if_neg h0, if_neg h0, sub_zero, abs_zero, mul_zero]

end Cut

/-! ### The cut-off -/

/-- A Lipschitz function that is `1` on `[-W, W]` and `0` outside `[-2 W, 2 W]`. -/
noncomputable def plateau (W u : ℝ) : ℝ :=
  min 1 (2 * tent (2 * W) u)

theorem plateau_mem (W u : ℝ) : 0 ≤ plateau W u ∧ plateau W u ≤ 1 :=
  ⟨le_min zero_le_one (mul_nonneg zero_le_two (tent_nonneg _ _)), min_le_left _ _⟩

theorem plateau_zero {W u : ℝ} (hW : 0 < W) (hu : 2 * W ≤ |u|) : plateau W u = 0 := by
  rw [plateau, tent_zero (by positivity) hu, mul_zero, min_eq_right zero_le_one]

theorem plateau_near {W : ℝ} (hW : 0 < W) (u : ℝ) : 1 - plateau W u ≤ (u / W) ^ 2 := by
  rcases le_total |u| W with h | h
  · have h1 := half_le_tent (δ := 2 * W) (u := u) (by positivity) (by linarith)
    rw [plateau, min_eq_left (by linarith), sub_self]
    exact sq_nonneg _
  · have h1 : 1 ≤ |u / W| := by
      rw [abs_div, abs_of_pos hW]
      exact (one_le_div hW).2 h
    have h2 : 1 ≤ (u / W) ^ 2 := by
      rw [← sq_abs]
      exact one_le_pow₀ h1
    linarith [(plateau_mem W u).1]

theorem plateau_lipschitz {W : ℝ} (hW : 0 < W) (u v : ℝ) :
    |plateau W u - plateau W v| ≤ 1 / W * |u - v| := by
  have h1 := tent_lipschitz (δ := 2 * W) (by positivity) u v
  have h2 : |plateau W u - plateau W v| ≤ |2 * tent (2 * W) u - 2 * tent (2 * W) v| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ le_rfl)
    rw [sub_self, abs_zero]
    exact abs_nonneg _
  refine h2.trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left h1 zero_le_two).trans (le_of_eq ?_)
  have h3 : 2 * (1 / (2 * W)) = 1 / W := by
    rw [one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  rw [← mul_assoc, h3]

/-- Finitely many statements that hold from some scale on hold together. -/
theorem list_eventually {α : Type*} {Q : α → ℝ → ℕ → Prop} : ∀ l : List α,
    (∀ e ∈ l, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ N₀ : ℕ, ∀ N ≥ N₀, Q e R N) →
      ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ e ∈ l, Q e R N := by
  intro l
  induction l with
  | nil => exact fun _ ↦ ⟨0, fun _ _ ↦ ⟨0, fun _ _ e he ↦ absurd he List.not_mem_nil⟩⟩
  | cons a l ih =>
    intro h
    obtain ⟨R₁, h1⟩ := h a List.mem_cons_self
    obtain ⟨R₂, h2⟩ := ih fun e he ↦ h e (List.mem_cons_of_mem a he)
    refine ⟨max R₁ R₂, fun R hR ↦ ?_⟩
    obtain ⟨N₁, h3⟩ := h1 R ((le_max_left _ _).trans hR)
    obtain ⟨N₂, h4⟩ := h2 R ((le_max_right _ _).trans hR)
    refine ⟨max N₁ N₂, fun N hN e he ↦ ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact h3 N ((le_max_left _ _).trans hN)
    · exact h4 N ((le_max_right _ _).trans hN) e he

/-! ### Bounded functions -/

/-- **Exclusion of finite range has the late heights of the totally asymmetric process**, on rings.

`P` is a list of looks at the height, at times of the order `R ^ 3` and at sites at a distance of at most
`A * R ^ 2`, each through a function that is bounded by `B` and Lipschitz with the constant `Λ`.  The scale
`R₀` depends on the list `P` and on `ε`, and the size `N₀` on `R` as well. -/
theorem ring_heights_agree {p : ℤ →₀ ℝ} (hp : ∀ v, 0 ≤ p v) (hd : 0 < Loops.drift p)
    (hirr : Loops.SymmIrreducible p) {A B Λ : ℝ} {P : List Look} (hP : ∀ r ∈ P, r.Tame B Λ)
    (hA : ∀ r ∈ P, ∀ R, 1 ≤ R → |((r.site R : ℤ) : ℝ)| ≤ A * R ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N →
      |ringMean N ((Loops.drift p)⁻¹ • p) R P - ringMean N (Finsupp.single 1 1) R P| ≤ ε := by
  have hq : ∀ v, 0 ≤ ((Loops.drift p)⁻¹ • p) v := fun v ↦ by
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hd.le) (hp v)
  obtain ⟨B', hB'⟩ : ∃ B', B' = max B 1 := ⟨_, rfl⟩
  have B1 : 1 ≤ B' := by
    rw [hB']
    exact le_max_right _ _
  have bound : ∀ r ∈ P, 0 ≤ r.wait ∧ ∀ u, |r.test u| ≤ B' := fun r hr ↦
    ⟨(hP r hr).wait_nonneg, fun u ↦ ((hP r hr).bound u).trans (by
      rw [hB']
      exact le_max_left _ _)⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = B' ^ P.length * (P.length + 1) := ⟨_, rfl⟩
  have K0 : 0 < K := by
    rw [hK]
    exact mul_pos (pow_pos (one_pos.trans_le B1) _) (by positivity)
  have length_singles : ∀ (κ : ℝ → ℝ) (P : List Look) (s : ℝ), (singles κ s P).length = P.length := by
    intro κ P
    induction P with
    | nil => exact fun _ ↦ rfl
    | cons r P ih => exact fun s ↦ congrArg (· + 1) (ih (s + r.wait))
  -- a bound for the second moments of all looks
  have tails : ∃ V : ℝ, 0 ≤ V ∧ ∀ (W : ℝ), 0 < W → ∀ η > 0, ∀ e ∈ singles (plateau W) 0 P,
      ∃ R₁ : ℝ, ∀ R ≥ R₁, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ [NeZero N], Even N →
        1 - ringMean N (Finsupp.single 1 1) R [e] ≤ V / W ^ 2 + η := by
    have h1 : ∀ (P' : List Look) (s : ℝ), 0 ≤ s → (∀ r ∈ P', 0 ≤ r.wait) →
        (∀ r ∈ P', ∀ R, 1 ≤ R → |((r.site R : ℤ) : ℝ)| ≤ A * R ^ 2) →
        ∃ V : ℝ, 0 ≤ V ∧ ∀ (W : ℝ), 0 < W → ∀ η > 0, ∀ e ∈ singles (plateau W) s P',
          ∃ R₁ : ℝ, ∀ R ≥ R₁, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ [NeZero N], Even N →
            1 - ringMean N (Finsupp.single 1 1) R [e] ≤ V / W ^ 2 + η := by
      intro P'
      induction P' with
      | nil => exact fun _ _ _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ e he ↦ absurd he List.not_mem_nil⟩
      | cons r P' ih =>
        intro s hs w hA'
        have s1 : 0 ≤ s + r.wait := add_nonneg hs (w r List.mem_cons_self)
        obtain ⟨V₁, V0, h2⟩ := ih (s + r.wait) s1 (fun r' h ↦ w r' (List.mem_cons_of_mem r h))
          fun r' h ↦ hA' r' (List.mem_cons_of_mem r h)
        obtain ⟨V₂, V0', R₁, -, h3⟩ := exists_growth_tail s1 (hA' r List.mem_cons_self)
        refine ⟨V₁ + V₂, add_nonneg V0 V0', fun W hW η hη e he ↦ ?_⟩
        have W2 : 0 < W ^ 2 := pow_pos hW 2
        rcases List.mem_cons.1 he with rfl | he
        · refine ⟨R₁, fun R hR ↦ ?_⟩
          obtain ⟨N₀, h4⟩ := h3 W (plateau W) hW (plateau_mem W) (plateau_near hW) η hη R hR
          refine ⟨N₀, fun N hN _ heN ↦ (h4 N hN heN).trans ?_⟩
          have h5 : V₂ / W ^ 2 ≤ (V₁ + V₂) / W ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) W2.le
          linarith
        · obtain ⟨R₂, h4⟩ := h2 W hW η hη e he
          refine ⟨R₂, fun R hR ↦ ?_⟩
          obtain ⟨N₀, h5⟩ := h4 R hR
          refine ⟨N₀, fun N hN _ heN ↦ (h5 N hN heN).trans ?_⟩
          have h6 : V₁ / W ^ 2 ≤ (V₁ + V₂) / W ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) W2.le
          linarith
    exact h1 P 0 le_rfl (fun r hr ↦ (hP r hr).wait_nonneg) hA
  obtain ⟨V, V0, tail⟩ := tails
  -- the height where the functions are cut off
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ε / (12 * K) := ⟨_, rfl⟩
  have η0 : 0 < η := by
    rw [hη]
    positivity
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = max 1 (V / η) := ⟨_, rfl⟩
  have W1 : 1 ≤ W := by
    rw [hW]
    exact le_max_left _ _
  have W0 : 0 < W := one_pos.trans_le W1
  have VW : V / W ^ 2 ≤ η := by
    have h1 : V / η ≤ W := by
      rw [hW]
      exact le_max_right _ _
    have h2 := (div_le_iff₀ η0).1 h1
    have h3 : W ≤ W ^ 2 := by
      rw [sq]
      exact le_mul_of_one_le_left W0.le W1
    exact (div_le_iff₀ (pow_pos W0 2)).2
      ((h2.trans (mul_le_mul_of_nonneg_right h3 η0.le)).trans (le_of_eq (mul_comm _ _)))
  -- the functions with bounded support
  obtain ⟨A', hA'⟩ : ∃ A', A' = max (max A 1) (2 * W) := ⟨_, rfl⟩
  have A1 : 1 ≤ A' := by
    rw [hA']
    exact (le_max_right A 1).trans (le_max_left _ _)
  have A2 : A ≤ A' := by
    rw [hA']
    exact (le_max_left A 1).trans (le_max_left _ _)
  have A3 : 2 * W ≤ A' := by
    rw [hA']
    exact le_max_right _ _
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ', Λ' = |Λ| + B' * (1 / W) := ⟨_, rfl⟩
  have B0 : 0 < B' := one_pos.trans_le B1
  have Λ0 : 0 < Λ' := by
    rw [hΛ']
    positivity
  have Λ1 : 1 / W ≤ Λ' := by
    have h1 : 1 * (1 / W) ≤ B' * (1 / W) := mul_le_mul_of_nonneg_right B1 (by positivity)
    rw [hΛ']
    linarith [abs_nonneg Λ]
  have fits : ∀ r ∈ cutLooks (plateau W) P, r.Fits A' Λ' := by
    intro r hr
    obtain ⟨r', h1, rfl⟩ := List.mem_map.1 hr
    refine ⟨(hP r' h1).wait_nonneg, fun R hR ↦ (hA r' h1 R hR).trans
      (mul_le_mul_of_nonneg_right A2 (sq_nonneg R)), fun u v ↦ ?_, fun u hu ↦ ?_⟩
    · change |r'.test u * plateau W u - r'.test v * plateau W v| ≤ Λ' * |u - v|
      have e : r'.test u * plateau W u - r'.test v * plateau W v =
          (r'.test u - r'.test v) * plateau W u + r'.test v * (plateau W u - plateau W v) := by ring
      have h2 : |r'.test u - r'.test v| ≤ |Λ| * |u - v| := ((hP r' h1).lipschitz u v).trans
        (mul_le_mul_of_nonneg_right (le_abs_self Λ) (abs_nonneg _))
      have h3 := mul_le_mul ((bound r' h1).2 v) (plateau_lipschitz W0 u v) (abs_nonneg _) B0.le
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (plateau_mem W u).1, hΛ']
      have h4 := (mul_le_of_le_one_right (abs_nonneg (r'.test u - r'.test v)) (plateau_mem W u).2).trans h2
      linarith
    · change r'.test u * plateau W u = 0
      rw [plateau_zero W0 (A3.trans hu), mul_zero]
  obtain ⟨R₁, h1, main⟩ := ring_means_agree hp hd hirr A1 Λ0 fits (half_pos hε)
  -- the single looks
  have fit1 : ∀ e ∈ singles (plateau W) 0 P, ∀ r ∈ [e], r.Fits A' Λ' := by
    intro e he r hr
    rw [List.mem_singleton.1 hr]
    obtain ⟨h2, h3, r', h4, h5⟩ := mem_singles le_rfl (fun r hr ↦ (hP r hr).wait_nonneg) e he
    refine ⟨h2, fun R hR ↦ ?_, fun u v ↦ ?_, fun u hu ↦ ?_⟩
    · rw [h5]
      exact (hA r' h4 R hR).trans (mul_le_mul_of_nonneg_right A2 (sq_nonneg R))
    · rw [h3]
      exact (plateau_lipschitz W0 u v).trans (mul_le_mul_of_nonneg_right Λ1 (abs_nonneg _))
    · rw [h3]
      exact plateau_zero W0 (A3.trans hu)
  obtain ⟨R₂, single⟩ := list_eventually (Q := fun e R N ↦ ∀ [NeZero N], Even N →
      1 - ringMean N (Finsupp.single 1 1) R [e] ≤ V / W ^ 2 + η ∧
        |ringMean N ((Loops.drift p)⁻¹ • p) R [e] - ringMean N (Finsupp.single 1 1) R [e]| ≤ η)
    (singles (plateau W) 0 P) (fun e he ↦ by
      obtain ⟨R₃, h2⟩ := tail W W0 η η0 e he
      obtain ⟨R₄, -, h3⟩ := ring_means_agree hp hd hirr A1 Λ0 (fit1 e he) η0
      refine ⟨max R₃ R₄, fun R hR ↦ ?_⟩
      obtain ⟨N₁, h4⟩ := h2 R ((le_max_left _ _).trans hR)
      obtain ⟨N₂, h5⟩ := h3 R ((le_max_right _ _).trans hR)
      exact ⟨max N₁ N₂, fun N hN _ heN ↦ ⟨h4 N ((le_max_left _ _).trans hN) heN,
        h5 N ((le_max_right _ _).trans hN) heN⟩⟩)
  refine ⟨max R₁ R₂, h1.trans (le_max_left _ _), fun R hR ↦ ?_⟩
  have R1 : 1 ≤ R := (h1.trans (le_max_left _ _)).trans hR
  have R0 : 0 ≤ R := zero_le_one.trans R1
  obtain ⟨N₁, h2⟩ := main R ((le_max_left _ _).trans hR)
  obtain ⟨N₂, h3⟩ := single R ((le_max_right _ _).trans hR)
  refine ⟨max N₁ N₂, fun N _ hN heN ↦ ?_⟩
  have m0 := h2 N ((le_max_left _ _).trans hN) heN
  have small : ∀ e ∈ singles (plateau W) 0 P,
      1 - ringMean N (Finsupp.single 1 1) R [e] ≤ V / W ^ 2 + η ∧
        |ringMean N ((Loops.drift p)⁻¹ • p) R [e] - ringMean N (Finsupp.single 1 1) R [e]| ≤ η :=
    fun e he ↦ h3 N ((le_max_right _ _).trans hN) e he heN
  have cutBound : ∀ q : ℤ →₀ ℝ, (∀ v, 0 ≤ q v) →
      (∀ e ∈ singles (plateau W) 0 P, 1 - ringMean N q R [e] ≤ 2 * η + η) →
        |ringMean N q R P - ringMean N q R (cutLooks (plateau W) P)| ≤ ε / 4 := by
    intro q hq' h4
    refine (abs_ringMean_cut_le heN hq' B1 (plateau_mem W) R0 bound).trans ?_
    have h5 : ((singles (plateau W) 0 P).map fun e ↦ 1 - ringMean N q R [e]).sum ≤
        P.length * (3 * η) := by
      have h6 := List.sum_le_card_nsmul ((singles (plateau W) 0 P).map fun e ↦ 1 - ringMean N q R [e])
        (3 * η) fun y hy ↦ by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
          linarith [h4 e he]
      rwa [List.length_map, length_singles, nsmul_eq_mul] at h6
    have h7 : (P.length : ℝ) * (3 * η) ≤ (P.length + 1) * (3 * η) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h8 := mul_le_mul_of_nonneg_left (h5.trans h7) (pow_nonneg B0.le P.length)
    refine h8.trans (le_of_eq ?_)
    have e1 : ε / (12 * K) * (12 * K) = ε := div_mul_cancel₀ _ (by positivity)
    rw [← hη] at e1
    have e2 : B' ^ P.length * ((P.length + 1) * (3 * η)) = 3 * (η * K) := by
      rw [hK]
      ring
    rw [e2]
    linarith
  have c1 := cutBound _ hq fun e he ↦ by
    obtain ⟨g1, g2⟩ := small e he
    linarith [(abs_le.1 g2).1]
  have c2 := cutBound (Finsupp.single 1 1) single_nonneg fun e he ↦ by
    linarith [(small e he).1]
  -- the three parts
  have c1' := abs_le.1 c1
  have c2' := abs_le.1 c2
  have m0' := abs_le.1 m0
  exact abs_le.2 ⟨by linarith [c1'.1, c2'.2, m0'.1], by linarith [c1'.2, c2'.1, m0'.2]⟩

end Window

end FiniteRangeExclusion.Growth
