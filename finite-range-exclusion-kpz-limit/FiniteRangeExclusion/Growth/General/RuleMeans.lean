/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.General.RuleConverge
public import FiniteRangeExclusion.Growth.Window.OnLine

/-!
# Means of looks for any rule on a ring
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter Topology
namespace FiniteRangeExclusion.Growth.Window.Local

open FiniteRangeExclusion.Growth.Window.Line (Sees)

variable {N : ℕ}

/-- The mean of a product of looks for a rule on the ring `ZMod N`. -/
noncomputable def meanOf (N : ℕ) [NeZero N] {I : Type} [Fintype I] (A : Rings (RingHeight N) I)
    (R : ℝ) (P : List Look) : ℝ :=
  (shapes N)⁻¹ * ∑' h : RingHeight N, if h.1 0 = 0 then A.later (plan N R 0 P) 1 h else 0

theorem ringMean_eq (N : ℕ) [NeZero N] (q : ℤ →₀ ℝ) (R : ℝ) (P : List Look) :
    ringMean N q R P = meanOf N (exclusionRings N q) R P := rfl

theorem exclusion_lift {N : ℕ} (q : ℤ →₀ ℝ) (e : ZMod N × q.support) (g : RingHeight N) (c : ℤ)
    (hc : Even c) : (exclusionRings N q).move e (lifted c hc g) =
      lifted c hc ((exclusionRings N q).move e g) :=
  jumpPath_lifted e.1 e.2.1 c hc g

theorem window_lift {N m : ℕ} (K : Matrix (Steps m) (Steps m) ℝ) (e : ZMod N × Steps m × Steps m)
    (g : RingHeight N) (c : ℤ) (hc : Even c) :
    (windowRings N K).move e (lifted c hc g) = lifted c hc ((windowRings N K).move e g) := by
  have st : stepsAt m e.1 (lifted c hc g) = stepsAt m e.1 g := by
    funext k
    unfold stepsAt Loops.steps Loops.Up
    refine decide_eq_decide.2 ?_
    rw [lifted_apply, lifted_apply]
    omega
  have pt : Loops.put e.1 e.2.2 (lifted c hc g).1 =
      fun j => Loops.put e.1 e.2.2 g.1 j + c := by
    funext j
    unfold Loops.put
    split_ifs <;> rw [lifted_apply] <;> ring
  change (if stepsAt m e.1 (lifted c hc g) = e.2.1 then insertPath e.1 e.2.2 (lifted c hc g)
    else lifted c hc g) = lifted c hc (if stepsAt m e.1 g = e.2.1 then
      insertPath e.1 e.2.2 g else g)
  rw [st]
  split_ifs with h
  swap
  · rfl
  unfold insertPath
  have ih : Loops.IsHeight (Loops.put e.1 e.2.2 (lifted c hc g).1) ↔
      Loops.IsHeight (Loops.put e.1 e.2.2 g.1) := by
    refine ⟨fun a => ?_, fun a => ?_⟩
    · exact isHeight_of_add (c := -c) hc.neg (fun i => by
        rw [congrFun pt i]; ring) a
    · exact isHeight_of_add (c := c) hc (fun i => congrFun pt i) a
  by_cases d : SameEnds (stepsAt m e.1 g) e.2.2 ∧ Loops.IsHeight (Loops.put e.1 e.2.2 g.1)
  · rw [dif_pos (⟨st.symm ▸ d.1, ih.2 d.2⟩ : _ ∧ _), dif_pos d]
    refine Subtype.ext (funext fun j => ?_)
    rw [lifted_apply]
    exact congrFun pt j
  · rw [dif_neg (fun a => d ⟨st ▸ a.1, ih.1 a.2⟩), dif_neg d]

section

variable [NeZero N]

/-- Raising or lowering the start to the height `0` changes little if the start is near `0`. -/
theorem later_grounded {I : Type} [Fintype I] {A : Rings (RingHeight N) I} (hq : A.Nonneg)
    (hl : ∀ (e : I) (g : RingHeight N) (c : ℤ) (hc : Even c),
    A.move e (lifted c hc g) = lifted c hc (A.move e g)) {B Λ : ℝ} (hB : 1 ≤ B) (hΛ : 0 ≤ Λ)
    {P : List Look} (hP : ∀ r ∈ P, r.Tame B Λ) {R : ℝ} (hR : 0 < R) (s : ℝ) (h : RingHeight N) :
    |(A).later (plan N R s P) 1 (grounded h) -
      (A).later (plan N R s P) 1 h| ≤
        P.length * B ^ P.length * (Λ * (|((h.1 0 : ℤ) : ℝ)| / R)) := by
  have h1 := Rings.abs_later_shift_le (R := A) hq
    (σ := fun g ↦ lifted (-h.1 0) h.2.1.neg g)
    (fun e g ↦ hl e g (-h.1 0) h.2.1.neg) hB
    (δ := Λ * (|(((-h.1 0 : ℤ)) : ℝ)| / R))
    (mul_nonneg hΛ (div_nonneg (abs_nonneg _) hR.le)) (plan N R s P) (fun p hp ↦ by
      obtain ⟨r, hr, s', rfl⟩ := mem_plan hp
      have h2 := hP r hr
      exact ⟨mul_nonneg h2.wait_nonneg (pow_nonneg hR.le 3), fun g ↦
        ⟨h2.bound _, h2.value_lifted hR s' _ _ g⟩⟩) h
  rw [length_plan, Int.cast_neg, abs_neg] at h1
  exact h1

/-- **From sums over all starts to means.**  The function `a` of the height at `0` vanishes outside
`[-δ R, δ R]`, and `μ` is the sum of its values at the even numbers. -/
theorem meanOf_sub_le (he : Even N) {I : Type} [Fintype I] {A : Rings (RingHeight N) I} {I' : Type} [Fintype I']
    {A' : Rings (RingHeight N) I'} (hq : A.Nonneg) (hq' : A'.Nonneg)
    (hl : ∀ (e : I) (g : RingHeight N) (c : ℤ) (hc : Even c),
    A.move e (lifted c hc g) = lifted c hc (A.move e g))
    (hl' : ∀ (e : I') (g : RingHeight N) (c : ℤ) (hc : Even c),
      A'.move e (lifted c hc g) = lifted c hc (A'.move e g))
    {B Λ : ℝ} (hB : 1 ≤ B) (hΛ : 0 ≤ Λ) {P : List Look} (hP : ∀ r ∈ P, r.Tame B Λ) {R δ : ℝ}
    (hR : 0 < R) {D : ℕ} (hD : δ * R ≤ D) {a : ℤ → ℝ} (a0 : ∀ v, 0 ≤ a v)
    (ha : ∀ v : ℤ, δ * R < |(v : ℝ)| → a v = 0) {μ Y : ℝ}
    (hμ : μ = ∑ v ∈ Icc (-(D : ℤ)) D, if Even v then a v else 0)
    (hY : |∑' h : RingHeight N, a (h.1 0) * (A).later (plan N R 0 P) 1 h -
      ∑' h : RingHeight N, a (h.1 0) * (A').later (plan N R 0 P) 1 h| ≤
        Y * shapes N) :
    μ * |meanOf N A R P - meanOf N A' R P| ≤
      Y + μ * (2 * (P.length * B ^ P.length * (Λ * δ))) := by
  obtain ⟨E, hE⟩ : ∃ E, E = (A).later (plan N R 0 P) 1 := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E', E' = (A').later (plan N R 0 P) 1 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = P.length * B ^ P.length := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by
    rw [hC]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hB) _)
  have s0 := shapes_pos he
  have haD : ∀ v : ℤ, (D : ℤ) < |v| → a v = 0 := fun v hv ↦ ha v (hD.trans_lt (by
    have h1 : ((D : ℤ) : ℝ) < ((|v| : ℤ) : ℝ) := Int.cast_lt.2 hv
    rwa [Int.cast_natCast, Int.cast_abs] at h1))
  have near := fun h : RingHeight N ↦ later_grounded (N := N) hq hl hB hΛ hP hR 0 h
  have near' := fun h : RingHeight N ↦ later_grounded (N := N) hq' hl' hB hΛ hP hR 0 h
  rw [← hE, ← hE'] at hY
  rw [← hE, ← hC] at near
  rw [← hE', ← hC] at near'
  have sum : ∀ b : RingHeight N → ℝ, Summable fun h ↦ a (h.1 0) * b h := fun b ↦
    LocalClimb.summable_of_high fun h hh ↦ by rw [haD _ hh, zero_mul]
  -- the sum of the grounded means is a product
  have h1 := hasSum_by_height haD (b := fun h : RingHeight N ↦ E (grounded h) - E' (grounded h))
    fun c hc h ↦ by rw [grounded_lifted]
  have h2 : ∑' h : RingHeight N, (if h.1 0 = 0 then E (grounded h) - E' (grounded h) else 0) =
      shapes N * (meanOf N A R P - meanOf N A' R P) := by
    have e : ∀ h : RingHeight N, (if h.1 0 = 0 then E (grounded h) - E' (grounded h) else 0) =
        (if h.1 0 = 0 then E h else 0) - if h.1 0 = 0 then E' h else 0 := by
      intro h
      by_cases h0 : h.1 0 = 0
      · rw [if_pos h0, if_pos h0, if_pos h0, grounded_of_zero h0]
      · rw [if_neg h0, if_neg h0, if_neg h0, sub_zero]
    rw [tsum_congr e, (summable_zero E).tsum_sub (summable_zero E'), meanOf, meanOf, ← hE, ← hE',
      ← mul_sub, ← mul_assoc, mul_inv_cancel₀ s0.ne', one_mul]
  rw [h2, ← hμ] at h1
  -- the sum of `a`
  have h3 := hasSum_by_height haD (b := fun _ : RingHeight N ↦ (1 : ℝ)) fun _ _ _ ↦ rfl
  rw [tsum_shapes, ← hμ] at h3
  -- the difference
  have h4 : ∀ h : RingHeight N, ‖a (h.1 0) * (E h - E' h) - a (h.1 0) * (E (grounded h) - E' (grounded h))‖ ≤
      a (h.1 0) * 1 * (2 * (C * (Λ * δ))) := by
    intro h
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (a0 _), mul_one]
    by_cases hh : δ * R < |((h.1 0 : ℤ) : ℝ)|
    · rw [ha _ hh, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (a0 _)
      have g1 : |((h.1 0 : ℤ) : ℝ)| / R ≤ δ := (div_le_iff₀ hR).2 (not_lt.1 hh)
      have g2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g1 hΛ) C0
      have g3 := abs_le.1 ((near h).trans g2)
      have g4 := abs_le.1 ((near' h).trans g2)
      exact abs_le.2 ⟨by linarith [g3.1, g3.2, g4.1, g4.2], by linarith [g3.1, g3.2, g4.1, g4.2]⟩
  have h5 := tsum_of_norm_bounded (h3.mul_right (2 * (C * (Λ * δ)))) h4
  rw [(sum _).tsum_sub (sum _), h1.tsum_eq, Real.norm_eq_abs] at h5
  have h6 : ∑' h : RingHeight N, a (h.1 0) * (E h - E' h) =
      ∑' h : RingHeight N, a (h.1 0) * E h - ∑' h : RingHeight N, a (h.1 0) * E' h := by
    rw [← (sum E).tsum_sub (sum E')]
    exact tsum_congr fun h ↦ mul_sub _ _ _
  rw [h6] at h5
  have μ0 : 0 ≤ μ := by
    rw [hμ]
    refine sum_nonneg fun v _ ↦ ?_
    split_ifs
    · exact a0 v
    · exact le_rfl
  have h7 : |μ * (shapes N * (meanOf N A R P - meanOf N A' R P))| ≤
      Y * shapes N + μ * shapes N * (2 * (C * (Λ * δ))) := by
    have g3 := abs_le.1 h5
    have g4 := abs_le.1 hY
    exact abs_le.2 ⟨by linarith [g3.1, g3.2, g4.1, g4.2], by linarith [g3.1, g3.2, g4.1, g4.2]⟩
  rw [abs_mul, abs_mul, abs_of_nonneg μ0, abs_of_pos s0] at h7
  rw [← hC]
  refine le_of_mul_le_mul_right ?_ s0
  linarith

/-- The mean of a single look from one start. -/
noncomputable def oneOf (N : ℕ) [NeZero N] {I : Type} [Fintype I] (A : Rings (RingHeight N) I)
    (R : ℝ) (e : Look) (h : RingHeight N) : ℝ :=
  A.semi (e.wait * R ^ 3) (fun g ↦ e.value R e.wait (unroll g)) h

/-- **Cutting the functions off**, for one start.  Here the looks begin at the time `s * R ^ 3` and the start
is at time `0`. -/
theorem semi_cut_le {I : Type} [Fintype I] {A : Rings (RingHeight N) I} (hq : A.Nonneg) {B : ℝ} (hB : 1 ≤ B) {κ : ℝ → ℝ}
    (hκ : ∀ u, 0 ≤ κ u ∧ κ u ≤ 1) {R : ℝ} (hR : 0 ≤ R) :
    ∀ (P : List Look) (s : ℝ), 0 ≤ s → (∀ r ∈ P, 0 ≤ r.wait ∧ ∀ u, |r.test u| ≤ B) →
      ∃ D : RingHeight N → ℝ, (A).Tame D ∧
        (∀ h, |(A).later (plan N R s P) 1 h -
          (A).later (plan N R s (cutLooks κ P)) 1 h| ≤ D h) ∧
        ∀ h, (A).semi (s * R ^ 3) D h ≤
          B ^ P.length * ((singles κ s P).map fun e ↦ 1 - oneOf N A R e h).sum := by
  have B0 : 0 ≤ B := zero_le_one.trans hB
  have hR' := hq
  have R3 : 0 ≤ R ^ 3 := pow_nonneg hR 3
  have bounds : ∀ (P : List Look) (s : ℝ), (∀ r ∈ P, 0 ≤ r.wait ∧ ∀ u, |r.test u| ≤ B) →
      ∀ h : RingHeight N, |(A).later (plan N R s P) 1 h| ≤ B ^ P.length := by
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
    have tk : (A).Tame k := Rings.tame_of_bounded (M := 1) fun g ↦
      abs_le.2 ⟨by linarith [(k01 g).1], (k01 g).2⟩
    have len : (cutLooks κ P).length = P.length := List.length_map _
    have h3 := Rings.abs_later_cons_sub_le (R := A) hR' B0 t0 (n := P.length)
      (f := fun g ↦ r.value R (s + r.wait) (unroll g)) (κ := k)
      (L := (A).later (plan N R (s + r.wait) P) 1)
      (L' := (A).later (plan N R (s + r.wait) (cutLooks κ P)) 1)
      (fun g ↦ hr _) k01 (bounds P _ hP') (fun g ↦ by
        rw [← len]
        exact bounds _ _ cut g) tD h1
    -- the bound at the time of the look before
    have tb : (A).Tame fun g ↦
        -(B ^ (P.length + 1)) * (A).semi t k g +
          (B * (A).semi t D g + B ^ (P.length + 1)) :=
      (tk.semi t).mul_add ((tD.semi t).mul_add (Rings.tame_const _) _) _
    refine ⟨fun g ↦ -(B ^ (P.length + 1)) * (A).semi t k g +
      (B * (A).semi t D g + B ^ (P.length + 1)), tb, fun h ↦ ?_, fun h ↦ ?_⟩
    · have e1 : (A).later (plan N R s (r :: P)) 1 h =
          (A).semi t (fun g ↦ r.value R (s + r.wait) (unroll g) *
            (A).later (plan N R (s + r.wait) P) 1 g) h := by
        rw [ht]
        rfl
      have e2 : (A).later (plan N R s (cutLooks κ (r :: P))) 1 h =
          (A).semi t (fun g ↦ r.value R (s + r.wait) (unroll g) * k g *
            (A).later (plan N R (s + r.wait) (cutLooks κ P)) 1 g) h := by
        rw [ht, hk]
        rfl
      rw [e1, e2]
      refine (h3 h).trans (le_of_eq ?_)
      change B ^ (P.length + 1) * (1 - (A).semi t k h) +
        B * (A).semi t D h = -(B ^ (P.length + 1)) * (A).semi t k h +
          (B * (A).semi t D h + B ^ (P.length + 1))
      ring
    · have time : s * R ^ 3 + t = (s + r.wait) * R ^ 3 := by
        rw [ht]
        ring
      rw [Rings.semi_mul_add (tk.semi t) ((tD.semi t).mul_add (Rings.tame_const _) _),
        Rings.semi_mul_add (tD.semi t) (Rings.tame_const _), Rings.semi_const,
        ← Rings.semi_add tk, ← Rings.semi_add tD, time]
      have h4 := h2 h
      have e3 : (A).semi ((s + r.wait) * R ^ 3) k h =
          oneOf N A R ⟨s + r.wait, r.site, κ⟩ h := by
        rw [hk]
        rfl
      have e4 : ((singles κ s (r :: P)).map fun e ↦ 1 - oneOf N A R e h).sum =
          1 - oneOf N A R ⟨s + r.wait, r.site, κ⟩ h +
            ((singles κ (s + r.wait) P).map fun e ↦ 1 - oneOf N A R e h).sum := by
        change (((⟨s + r.wait, r.site, κ⟩ : Look) :: singles κ (s + r.wait) P).map fun e ↦
          1 - oneOf N A R e h).sum = _
        rw [List.map_cons, List.sum_cons]
      rw [e3, e4, List.length_cons]
      have h5 := mul_le_mul_of_nonneg_left h4 B0
      have e5 : B ^ (P.length + 1) = B * B ^ P.length := pow_succ' B P.length
      rw [e5]
      linarith

theorem meanOf_single {I : Type} [Fintype I] {A : Rings (RingHeight N) I} (R : ℝ) (e : Look) : meanOf N A R [e] =
    (shapes N)⁻¹ * ∑' h : RingHeight N, if h.1 0 = 0 then oneOf N A R e h else 0 := by
  have e1 : (fun g : RingHeight N ↦ e.value R (0 + e.wait) (unroll g) *
      (A).later [] 1 g) = fun g ↦ e.value R e.wait (unroll g) := by
    funext g
    rw [zero_add]
    exact mul_one _
  have e2 : ∀ h : RingHeight N, (A).later (plan N R 0 [e]) 1 h = oneOf N A R e h := by
    intro h
    unfold oneOf
    rw [← e1]
    rfl
  unfold meanOf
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
theorem abs_meanOf_cut_le (he : Even N) {I : Type} [Fintype I] {A : Rings (RingHeight N) I} (hq : A.Nonneg) {B : ℝ} (hB : 1 ≤ B)
    {κ : ℝ → ℝ} (hκ : ∀ u, 0 ≤ κ u ∧ κ u ≤ 1) {R : ℝ} (hR : 0 ≤ R) {P : List Look}
    (hP : ∀ r ∈ P, 0 ≤ r.wait ∧ ∀ u, |r.test u| ≤ B) :
    |meanOf N A R P - meanOf N A R (cutLooks κ P)| ≤
      B ^ P.length * ((singles κ 0 P).map fun e ↦ 1 - meanOf N A R [e]).sum := by
  obtain ⟨D, tD, h1, h2⟩ := semi_cut_le (N := N) (A := A) hq hB hκ hR P 0 le_rfl hP
  have s0 := shapes_pos he
  have h3 : ∀ h, D h ≤ B ^ P.length * ((singles κ 0 P).map fun e ↦ 1 - oneOf N A R e h).sum := by
    intro h
    have h4 := h2 h
    rwa [zero_mul, Rings.semi_zero tD] at h4
  have e1 : (singles κ 0 P).map (fun e ↦ 1 - meanOf N A R [e]) = (singles κ 0 P).map fun e ↦
      1 - (shapes N)⁻¹ * ∑' h : RingHeight N, if h.1 0 = 0 then oneOf N A R e h else 0 :=
    List.map_congr_left fun e _ ↦ by rw [meanOf_single]
  rw [e1, ← ring_list_sum he, meanOf, meanOf, ← mul_sub,
    ← (summable_zero _).tsum_sub (summable_zero _), abs_mul, abs_of_pos (inv_pos.2 s0), mul_left_comm,
    ← tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 s0.le)
  have s1 := (summable_zero (N := N) fun h ↦
    ((singles κ 0 P).map fun e ↦ 1 - oneOf N A R e h).sum).mul_left (B ^ P.length)
  refine (Real.norm_eq_abs _).symm.trans_le (tsum_of_norm_bounded s1.hasSum fun h ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases h0 : h.1 0 = 0
  · rw [if_pos h0, if_pos h0, if_pos h0]
    exact (h1 h).trans (h3 h)
  · rw [if_neg h0, if_neg h0, if_neg h0, sub_zero, abs_zero, mul_zero]

end

theorem exists_pairsG {A Λ : ℝ} (hA : 1 ≤ A) (hΛ : 0 < Λ) {R : ℝ} (hR : 1 ≤ R) :
    ∀ (P : List Look) (r : Look) (s : ℝ), r.Fits A Λ → (∀ r' ∈ P, r'.Fits A Λ) →
      ∃ (L : List ((Front → ℝ) × (Front → ℝ) × ℝ)) (G G' : Front → ℝ),
        ReadsPairs A R s (P.map Look.wait) L G G' ∧
          ∀ (N : ℕ) [NeZero N] (I : Type) [Fintype I] (Q : Rings (RingHeight N) I), Q.Nonneg →
            ∀ h : RingHeight N,
            (2 * Λ * A) ^ (P.length + 1) * Sign.chain Q.gen
              (pull N (differences L)) (fun h ↦ G (unroll h) - G' (unroll h)) h =
                r.value R s (unroll h) * Q.later (plan N R s P) 1 h := by
  intro P
  induction P with
  | nil =>
    intro r s hr _
    obtain ⟨F, F', h1, h2⟩ := hr.exists_split hA hΛ hR s
    refine ⟨[], F, F', ⟨rfl, h1⟩, fun N _ I _ Q _ h ↦ ?_⟩
    change (2 * Λ * A) ^ (0 + 1) * (F (unroll h) - F' (unroll h)) = r.value R s (unroll h) * 1
    rw [zero_add, pow_one, mul_one, h2]
  | cons r' P ih =>
    intro r s hr hP
    obtain ⟨F, F', h1, h2⟩ := hr.exists_split hA hΛ hR s
    obtain ⟨L, G, G', h3, h4⟩ := ih r' (s + r'.wait) (hP r' List.mem_cons_self)
      fun r'' h ↦ hP r'' (List.mem_cons_of_mem r' h)
    refine ⟨(F, F', r'.wait * R ^ 3) :: L, G, G', ⟨F, F', L, rfl, h1, h3⟩, fun N _ I _ Q hq h ↦ ?_⟩
    have waits : ∀ γ ∈ P.map Look.wait, 0 ≤ γ := by
      intro γ hγ
      obtain ⟨r'', h5, rfl⟩ := List.mem_map.1 hγ
      exact (hP r'' (List.mem_cons_of_mem r' h5)).wait_nonneg
    have bG : Q.Tame fun h : RingHeight N ↦ G (unroll h) - G' (unroll h) := by
      obtain ⟨s', h5⟩ := h3.last
      exact Rings.tame_of_bounded fun h ↦ h5.abs_sub_le (unroll h)
    have bL : ∀ e ∈ pull N (differences ((F, F', r'.wait * R ^ 3) :: L)), Sign.Bdd e.1 := by
      intro e he
      obtain ⟨e1, h5, rfl⟩ := List.mem_map.1 he
      obtain ⟨e2, h6, rfl⟩ := List.mem_map.1 h5
      rcases List.mem_cons.1 h6 with rfl | h6
      · exact ⟨1, fun h ↦ h1.abs_sub_le (unroll h)⟩
      · obtain ⟨⟨s', h7⟩, -⟩ := h3.mem (zero_le_one.trans hR) waits e2 h6
        exact ⟨1, fun h ↦ h7.abs_sub_le (unroll h)⟩
    have h5 := Rings.chain_cons bG (fun h : RingHeight N ↦ F (unroll h) - F' (unroll h), r'.wait * R ^ 3)
      (pull N (differences L)) (fun e he ↦ bL e (List.mem_cons_of_mem _ he)) h
    have h6 : (fun g : RingHeight N ↦ (2 * Λ * A) ^ (P.length + 1) *
        Sign.chain Q.gen (pull N (differences L))
          (fun h ↦ G (unroll h) - G' (unroll h)) g) =
        fun g ↦ r'.value R (s + r'.wait) (unroll g) *
          Q.later (plan N R (s + r'.wait) P) 1 g := funext (h4 N I Q hq)
    have h7 := Rings.semi_mul_left Q (r'.wait * R ^ 3) ((2 * Λ * A) ^ (P.length + 1))
      (Sign.chain Q.gen (pull N (differences L))
        fun h ↦ G (unroll h) - G' (unroll h)) h
    rw [h6] at h7
    have h8 : Q.later (plan N R s (r' :: P)) 1 h =
        Q.semi (r'.wait * R ^ 3) (fun g ↦ r'.value R (s + r'.wait) (unroll g) *
          Q.later (plan N R (s + r'.wait) P) 1 g) h := rfl
    rw [h8, h7, ← h2 (unroll h), List.length_cons, pow_succ]
    refine (congrArg ((2 * Λ * A) ^ (P.length + 1) * (2 * Λ * A) * ·) h5).trans ?_
    ring

/-- **A product of looks is a chain** of functions of finitely many heights. -/
theorem exists_linksG {B R : ℝ} (hR : 0 ≤ R) {S : Finset ℤ} : ∀ (P : List Look) (r : Look) (s : ℝ),
    (∀ r' ∈ r :: P, (0 ≤ r'.wait ∧ ∀ u, |r'.test u| ≤ B) ∧ r'.site R ∈ S) →
      ∃ (l : List ((Front → ℝ) × ℝ)) (G : Front → ℝ), ((∀ f, |G f| ≤ B) ∧ Sees S G) ∧
        (∀ g ∈ l, ((∀ f, |g.1 f| ≤ B) ∧ Sees S g.1) ∧ 0 ≤ g.2) ∧
          ∀ (N : ℕ) [NeZero N] (I : Type) [Fintype I] (Q : Rings (RingHeight N) I),
            ∀ h : RingHeight N,
            Sign.chain Q.gen (pull N l) (fun h ↦ G (unroll h)) h =
              r.value R s (unroll h) * Q.later (plan N R s P) 1 h := by
  have one : ∀ (r : Look) (s : ℝ), (∀ u, |r.test u| ≤ B) → r.site R ∈ S →
      (∀ f, |r.value R s f| ≤ B) ∧ Sees S (r.value R s) := fun r s h1 h2 ↦
    ⟨fun f ↦ h1 _, fun f g e ↦
      congrArg (fun z : ℤ ↦ r.test (((z : ℝ) - s * R ^ 3 / 2) / R)) (e (r.site R) h2)⟩
  intro P
  induction P with
  | nil =>
    intro r s hP
    obtain ⟨⟨-, h1⟩, h2⟩ := hP r List.mem_cons_self
    refine ⟨[], r.value R s, one r s h1 h2, fun g hg ↦ absurd hg List.not_mem_nil, fun N _ I _ Q h ↦ ?_⟩
    change r.value R s (unroll h) = r.value R s (unroll h) * 1
    rw [mul_one]
  | cons r' P ih =>
    intro r s hP
    obtain ⟨⟨-, h1⟩, h2⟩ := hP r List.mem_cons_self
    obtain ⟨⟨w', -⟩, -⟩ := hP r' (List.mem_cons_of_mem r List.mem_cons_self)
    obtain ⟨l, G, h3, h4, h5⟩ := ih r' (s + r'.wait) fun r'' h ↦ hP r'' (List.mem_cons_of_mem r h)
    refine ⟨(r.value R s, r'.wait * R ^ 3) :: l, G, h3, fun g hg ↦ ?_, fun N _ I _ Q h ↦ ?_⟩
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact ⟨one r s h1 h2, mul_nonneg w' (pow_nonneg hR 3)⟩
      · exact h4 g hg
    · have h6 := Rings.chain_cons (R := Q) (G := fun h : RingHeight N ↦ G (unroll h))
        (Rings.tame_of_bounded fun h ↦ h3.1 (unroll h))
        (fun h : RingHeight N ↦ r.value R s (unroll h), r'.wait * R ^ 3) (pull N l) (fun e he ↦ by
          obtain ⟨g, hg, rfl⟩ := List.mem_map.1 he
          exact ⟨B, fun h ↦ (h4 g hg).1.1 (unroll h)⟩) h
      have h7 : Sign.chain Q.gen (pull N l) (fun h ↦ G (unroll h)) =
          fun g ↦ r'.value R (s + r'.wait) (unroll g) *
            Q.later (plan N R (s + r'.wait) P) 1 g := funext (h5 N I Q)
      rw [h7] at h6
      exact h6


end FiniteRangeExclusion.Growth.Window.Local
