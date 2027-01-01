/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.PlanarWalk
public import ProximityRoutesKPZ.Ch2.Directions

/-!
# Chapter 2, §5: the shape at all dyadic scales

The shape lemma, and short edges, at every scale `2^k ≥ ρ₀` around every lattice point within
`4^k` of a given point, outside an event of probability `C exp (-c ρ₀^(1/30))`. And the abstract
argument for stable directions.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Cut
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ} {μ α : ℝ}

/-! ### Stable directions along a list of points -/

/-- **Stable directions.** If the points `p i₀, …, p i₁` make short steps, and any two of them at
distance of order `d` from `z` are nearly on a straight line from `z`, in their order, then every
far point is seen from `z` nearly in the direction of the last one. -/
lemma chain_directions {p : ℕ → ℂ} {z : ℂ} {i0 i1 : ℕ} {D0 B : ℝ} (hB : 0 ≤ B) (hD0 : 1 ≤ D0)
    (small : ∀ d : ℝ, D0 ≤ d → B * d ^ (24 / 25 : ℝ) ≤ d)
    (hex : ∀ i j, i0 ≤ i → i ≤ j → j ≤ i1 → ∀ d : ℝ, D0 ≤ d → d ≤ ‖p i - z‖ →
      ‖p i - z‖ ≤ 3 * d → ‖p j - z‖ ≤ 3 * d →
        ‖p i - z‖ + ‖p j - p i‖ ≤ ‖p j - z‖ + B * d ^ (24 / 25 : ℝ))
    (hstep : ∀ i, i0 ≤ i → i < i1 → ∀ d : ℝ, D0 ≤ d → ‖p i - z‖ ≤ 2 * d →
      ‖p (i + 1) - p i‖ ≤ d / 2) :
    ∀ i, i0 ≤ i → i ≤ i1 → D0 ≤ ‖p i - z‖ →
      ‖udir (p i - z) - udir (p i1 - z)‖
        ≤ √(2 * B) / (1 - 2 ^ (-(1 / 50) : ℝ)) * ‖p i - z‖ ^ (-(1 / 50) : ℝ) := by
  set ρ : ℝ := 2 ^ (-(1 / 50) : ℝ) with hρ
  have hρ0 : 0 ≤ ρ := rpow_nonneg zero_le_two _
  have hρ1 : ρ < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  set A : ℝ := √(2 * B) / (1 - ρ) with hA
  have hA0 : 0 ≤ A := div_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hAe : √(2 * B) + A * ρ = A := by
    have h1 : A * (1 - ρ) = √(2 * B) := div_mul_cancel₀ _ (by linarith : (1 - ρ) ≠ 0)
    rw [← h1]; ring
  have main : ∀ m i, i1 - i = m → i0 ≤ i → i ≤ i1 → D0 ≤ ‖p i - z‖ →
      ‖udir (p i - z) - udir (p i1 - z)‖ ≤ A * ‖p i - z‖ ^ (-(1 / 50) : ℝ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hm hi0 hi1 hd
      set d : ℝ := ‖p i - z‖ with hdd
      have d0 : 0 < d := lt_of_lt_of_le one_pos (hD0.trans hd)
      have dr : 0 ≤ d ^ (-(1 / 50) : ℝ) := rpow_nonneg d0.le _
      have near : ∀ j, i ≤ j → j ≤ i1 → ‖p j - z‖ ≤ 3 * d →
          p j - z ≠ 0 ∧ ‖udir (p i - z) - udir (p j - z)‖ ≤ √(2 * B) * d ^ (-(1 / 50) : ℝ) := by
        intro j hij hj1 hj
        have h := hex i j hi0 hij hj1 d hd le_rfl (by linarith) hj
        rw [← hdd] at h
        have tri : d - ‖p j - z‖ ≤ ‖p j - p i‖ := by
          have := norm_sub_norm_le (p i - z) (p j - z)
          rwa [sub_sub_sub_cancel_right, norm_sub_rev (p i) (p j), ← hdd] at this
        have sm := small d hd
        have pos : p j - z ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at h tri
          linarith
        refine ⟨pos, norm_udir_le_rpow (a := p i - z) (b := p j - z) hB d0 le_rfl pos ?_⟩
        rw [sub_sub_sub_cancel_right, ← hdd]
        exact h
      by_cases hf : ‖p i1 - z‖ ≤ 3 * d
      · refine (near i1 hi1 le_rfl hf).2.trans (mul_le_mul_of_nonneg_right ?_ dr)
        have : 0 ≤ A * ρ := mul_nonneg hA0 hρ0
        linarith
      rw [not_le] at hf
      classical
      have ex : ∃ j, i ≤ j ∧ 2 * d ≤ ‖p j - z‖ := ⟨i1, hi1, by linarith⟩
      set j := Nat.find ex with hj
      obtain ⟨hij, hfar⟩ := Nat.find_spec ex
      rw [← hj] at hij hfar
      have hj1 : j ≤ i1 := Nat.find_min' ex ⟨hi1, by linarith⟩
      have hij' : i < j := by
        rcases eq_or_lt_of_le hij with h | h
        · rw [← h, ← hdd] at hfar
          linarith
        · exact h
      have prev : ‖p (j - 1) - z‖ < 2 * d := by
        have := Nat.find_min ex (show j - 1 < Nat.find ex by omega)
        rw [not_and, not_le] at this
        exact this (by omega)
      have st := hstep (j - 1) (by omega) (by omega) d hd prev.le
      rw [show j - 1 + 1 = j by omega] at st
      have hj3 : ‖p j - z‖ ≤ 3 * d := by
        have := norm_sub_le_norm_sub_add_norm_sub (p j) (p (j - 1)) z
        linarith
      obtain ⟨-, h1⟩ := near j hij hj1 hj3
      have h2 := ih (i1 - j) (by omega) j rfl (by omega) hj1 (by linarith)
      have h3 : ‖p j - z‖ ^ (-(1 / 50) : ℝ) ≤ ρ * d ^ (-(1 / 50) : ℝ) := by
        rw [hρ, ← mul_rpow zero_le_two d0.le]
        exact rpow_le_rpow_of_nonpos (by positivity) hfar (by norm_num)
      have t := norm_sub_le_norm_sub_add_norm_sub (udir (p i - z)) (udir (p j - z))
        (udir (p i1 - z))
      refine t.trans ((add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left h3 hA0))).trans_eq ?_)
      conv_rhs => rw [← hAe]
      ring
  intro i hi0 hi1 hd
  exact main _ i rfl hi0 hi1 hd

/-! ### The events at one scale -/

/-- The side of the box used at scale `ρ`. -/
noncomputable def boxSide (C1 ρ : ℝ) : ℕ := ⌈2 * C1 * ρ⌉₊ + 10

/-- At scale `ρ` around `c`: short edges and the shape. -/
structure Low (E : Set ℂ → ℂ → ℂ → Prop) (V : Set ℂ) (μ C1 : ℝ) (c : ℂ) (ρ : ℝ) : Prop where
  occ : AllOcc V c (boxSide C1 ρ) (ρ ^ (1 / 10 : ℝ))
  shape : ∀ u ∈ V, ∀ v ∈ V, dist u c ≤ 2 * C1 * ρ → dist v c ≤ 2 * C1 * ρ →
    |cst E μ V u v - dist u v| ≤ ρ ^ (9 / 10 : ℝ)

/-- At scale `ρ` around `c`: the cut map has short walks. -/
def Up (M : Map) (C1 A : ℝ) (c : ℂ) (ρ : ℝ) : Prop :=
  ∀ u v, OnMap M u → OnMap M v → dist u c ≤ C1 * ρ → dist v c ≤ C1 * ρ →
    Cheap M u v (dist u v + A * ρ ^ (24 / 25 : ℝ))

/-- The scales which are large enough. -/
structure Big (C1 ρ : ℝ) : Prop where
  one : 1 ≤ ρ
  ten : 10 ≤ ρ ^ (1 / 10 : ℝ)
  side : 8 * ρ ^ (1 / 10 : ℝ) + 20 ≤ C1 * ρ
  err : ρ ^ (9 / 10 : ℝ) + 16 * ρ ^ (1 / 10 : ℝ) ≤ ρ ^ (24 / 25 : ℝ)

lemma eventually_big {C1 : ℝ} (hC1 : 1 ≤ C1) : ∀ᶠ ρ : ℝ in atTop, Big C1 ρ := by
  have p : ∀ e : ℝ, 0 < e → ∀ B : ℝ, ∀ᶠ r : ℝ in atTop, B ≤ r ^ e := fun e he B =>
    (tendsto_rpow_atTop he).eventually_ge_atTop B
  filter_upwards [eventually_ge_atTop (28 : ℝ), p (1 / 10) (by norm_num) 10,
    p (9 / 10) (by norm_num) 28, p (3 / 50) (by norm_num) 17] with ρ h1 h2 h3 h4
  have r0 : 0 < ρ := by linarith
  have r1 : 1 ≤ ρ := by linarith
  have a : ρ ^ (1 / 10 : ℝ) * ρ ^ (9 / 10 : ℝ) = ρ := by
    rw [← rpow_add r0]
    norm_num
  have b0 : 0 ≤ ρ ^ (1 / 10 : ℝ) := rpow_nonneg r0.le _
  refine ⟨r1, h2, ?_, ?_⟩
  · have h5 : ρ ^ (1 / 10 : ℝ) * 28 ≤ ρ :=
      (mul_le_mul_of_nonneg_left h3 b0).trans_eq a
    have h6 : ρ ≤ C1 * ρ := le_mul_of_one_le_left r0.le hC1
    linarith
  · have h5 : ρ ^ (1 / 10 : ℝ) ≤ ρ ^ (9 / 10 : ℝ) :=
      rpow_le_rpow_of_exponent_le r1 (by norm_num)
    have h6 : ρ ^ (24 / 25 : ℝ) = ρ ^ (3 / 50 : ℝ) * ρ ^ (9 / 10 : ℝ) := by
      rw [← rpow_add r0]
      norm_num
    have h7 := mul_le_mul_of_nonneg_right h4 (rpow_nonneg r0.le (9 / 10))
    rw [h6]
    linarith

variable {C1 ρ : ℝ} {c : ℂ}

lemma le_boxSide (C1 ρ : ℝ) : 2 * C1 * ρ + 10 ≤ boxSide C1 ρ := by
  have := Nat.le_ceil (2 * C1 * ρ)
  unfold boxSide
  push_cast
  linarith

lemma Low.step (h : Low E V μ C1 c ρ) (hE : IsNetworkRule E) (hb : Big C1 ρ) (hC1 : 1 ≤ C1)
    {p q : ℂ} (on : On E V p q) (hp : dist p c ≤ C1 * ρ) : dist p q ≤ 8 * ρ ^ (1 / 10 : ℝ) := by
  have h0 : 0 ≤ C1 * ρ := mul_nonneg (zero_le_one.trans hC1) (zero_le_one.trans hb.one)
  have := le_boxSide C1 ρ
  exact on_step hE hb.ten h.occ on (by linarith [show 2 * C1 * ρ = 2 * (C1 * ρ) by ring])

lemma Low.lower (h : Low E V μ C1 c ρ) (hV : GeneralPosition V) (hE : IsNetworkRule E)
    (hμ : 1 ≤ μ) (hb : Big C1 ρ) (hC1 : 1 ≤ C1) {l : List ℂ} {x y : ℂ}
    (chain : l.IsChain (On E V)) (hx : l.head? = some x) (hy : l.getLast? = some y)
    (hxx : On E V x x) (hyy : On E V y y) (xc' : dist x c ≤ C1 * ρ) (yc : dist y c ≤ C1 * ρ) :
    dist x y - ρ ^ (24 / 25 : ℝ) ≤ pathLength l / μ := by
  have h0 : 0 ≤ C1 * ρ := mul_nonneg (zero_le_one.trans hC1) (zero_le_one.trans hb.one)
  have e2 : 2 * C1 * ρ = 2 * (C1 * ρ) := by ring
  have bs := le_boxSide C1 ρ
  have b9 : 0 ≤ ρ ^ (9 / 10 : ℝ) := rpow_nonneg (zero_le_one.trans hb.one) _
  have := walk_lower (R := C1 * ρ) (R' := 2 * C1 * ρ) hV hE hb.ten hμ b9 h.occ
    (by linarith) (by linarith [hb.side]) h.shape chain hx hy hxx hyy xc' yc
  linarith [hb.err]

/-- **The shape and short edges at one scale.** -/
lemma exists_low (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ) (hα : 0 < α)
    (hα3 : α ≤ 1 / 3) (μ : ℝ) (hμ : 1 ≤ μ) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ω : Ω → Set ℂ) (hω : IsPoissonProcess P ω)
    (hr : ∃ Cr : ℝ, 0 < Cr ∧ ∀ s t : ℝ, 1 ≤ s → s ≤ t →
      Rq (fun n : ℕ => qdev E μ P ω n) α t
        ≤ Cr * (t / s) ^ (7 / 10 : ℝ) * Rq (fun n : ℕ => qdev E μ P ω n) α s)
    (C1 : ℝ) (hC1 : 1 ≤ C1) :
    ∃ C c r0 : ℝ, 0 < C ∧ 0 < c ∧ ∀ r : ℝ, r0 ≤ r → ∀ x0 : ℂ,
      P {a | ¬ Low E (ω a) μ C1 x0 r} ≤ ENNReal.ofReal (C * exp (-c * r ^ (1 / 30 : ℝ))) := by
  obtain ⟨Cs, cs, rs, hCs, hcs, hshape⟩ :=
    exists_shape.{u} E hE α hα hα3 μ hμ Ω P ω hω hr (2 * C1) (by linarith)
  set c' : ℝ := min cs 1 with hc'
  have hc'0 : 0 < c' := lt_min hcs one_pos
  have hC10 : 0 < C1 := one_pos.trans_le hC1
  have big : ∀ᶠ r : ℝ in atTop, 11 ≤ r ∧ rs ≤ r ∧ Big C1 r ∧
      (r ^ (1 / 5 : ℝ)) ^ (10 : ℝ) * exp (-(c' / 2) * r ^ (1 / 5 : ℝ)) ≤ 1 := by
    have h3 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 10 (c' / 2) (half_pos hc'0)).comp
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num))
    filter_upwards [eventually_ge_atTop (11 : ℝ), eventually_ge_atTop rs, eventually_big hC1,
      h3.eventually_le_const one_pos] with r h1 h2 h4 h5
    exact ⟨h1, h2, h4, h5⟩
  obtain ⟨r0, hr0⟩ := eventually_atTop.1 big
  set D : ℝ := 41 ^ 2 * (9 * C1 + 12) ^ 2 + Cs with hD
  have hD0 : 0 < D := by positivity
  refine ⟨D, c' / 2, r0, hD0, half_pos hc'0, fun r hrr x0 => ?_⟩
  obtain ⟨hr11, hrs, hb, hexp⟩ := hr0 r hrr
  have hr1 : 1 ≤ r := hb.one
  have hr00 : 0 < r := one_pos.trans_le hr1
  set m : ℕ := boxSide C1 r with hm
  have hmhi : (2 * m + 1 : ℝ) ≤ (9 * C1 + 12) * r := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 2 * C1 * r by positivity)).le
    have h2 : (m : ℝ) = (⌈2 * C1 * r⌉₊ : ℝ) + 10 := by rw [hm, boxSide]; push_cast; ring
    have h3 : 0 ≤ C1 * r := by positivity
    have e1 : 2 * C1 * r = 2 * (C1 * r) := by ring
    have e2 : (9 * C1 + 12) * r = 9 * (C1 * r) + 12 * r := by ring
    linarith
  set e : ℝ := exp (-c' * r ^ (1 / 5 : ℝ)) with he
  have he0 : 0 ≤ e := (exp_pos _).le
  have P1 : P {a | ¬ AllOcc (ω a) x0 m (r ^ (1 / 10 : ℝ))}
      ≤ ENNReal.ofReal (41 ^ 2 * (9 * C1 + 12) ^ 2 * r ^ 2 * e) := by
    refine (measure_not_allOcc hω x0 m (by linarith [hb.ten])).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h1 := pow_le_pow_left₀ (by positivity) hmhi 2
    have h2 : exp (-(r ^ (1 / 10 : ℝ)) ^ 2) ≤ e := by
      rw [he, neg_mul]
      refine exp_le_exp.2 (neg_le_neg ?_)
      have e1 : (r ^ (1 / 10 : ℝ)) ^ 2 = r ^ (1 / 5 : ℝ) := by
        rw [← rpow_natCast, ← rpow_mul hr00.le]
        norm_num
      rw [e1]
      exact mul_le_of_le_one_left (rpow_nonneg hr00.le _) (min_le_right _ _)
    refine (mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
      (by positivity)).trans_eq ?_
    ring
  have P2 : P {a | ¬ ∀ u ∈ ω a, ∀ v ∈ ω a, dist u x0 ≤ 2 * C1 * r → dist v x0 ≤ 2 * C1 * r →
      |cst E μ (ω a) u v - dist u v| ≤ r ^ (9 / 10 : ℝ)} ≤ ENNReal.ofReal (Cs * e) := by
    refine (hshape r hrs x0).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hCs.le))
    rw [he, neg_mul, neg_mul]
    exact exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (rpow_nonneg hr00.le _)))
  have sub : {a | ¬ Low E (ω a) μ C1 x0 r} ⊆ {a | ¬ AllOcc (ω a) x0 m (r ^ (1 / 10 : ℝ))} ∪
      {a | ¬ ∀ u ∈ ω a, ∀ v ∈ ω a, dist u x0 ≤ 2 * C1 * r → dist v x0 ≤ 2 * C1 * r →
        |cst E μ (ω a) u v - dist u v| ≤ r ^ (9 / 10 : ℝ)} := by
    intro a ha
    by_contra hcon
    rw [mem_union, not_or] at hcon
    exact ha ⟨not_not.1 hcon.1, not_not.1 hcon.2⟩
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ((add_le_add P1 P2).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set e2 : ℝ := exp (-(c' / 2) * r ^ (1 / 5 : ℝ)) with he2
  have e20 : 0 ≤ e2 := (exp_pos _).le
  have ee : e = e2 * e2 := by
    rw [he, he2, ← exp_add]
    congr 1
    ring
  have r10 : (r ^ (1 / 5 : ℝ)) ^ (10 : ℝ) = r ^ 2 := by
    rw [← rpow_mul hr00.le, ← rpow_natCast]
    norm_num
  rw [r10] at hexp
  have key : r ^ 2 * e ≤ e2 := by
    rw [ee, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hexp e20).trans_eq (one_mul _)
  have k0 : e ≤ e2 := (le_mul_of_one_le_left he0 (one_le_pow₀ hr1)).trans key
  have last : e2 ≤ exp (-(c' / 2) * r ^ (1 / 30 : ℝ)) := by
    rw [he2, neg_mul, neg_mul]
    exact exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hr1 (by norm_num)) (half_pos hc'0).le))
  have t1 := mul_le_mul_of_nonneg_left key
    (show 0 ≤ 41 ^ 2 * (9 * C1 + 12) ^ 2 by positivity)
  have t2 := mul_le_mul_of_nonneg_left k0 hCs.le
  have t3 := mul_le_mul_of_nonneg_left last hD0.le
  refine le_trans ?_ t3
  rw [hD]
  linarith

/-! ### All scales -/

/-- The lattice points around `o`. -/
noncomputable def netpt (o : ℂ) (i : ℤ × ℤ) : ℂ := o + ⟨i.1, i.2⟩

lemma netpt_zero (o : ℂ) : netpt o (0, 0) = o := by
  have : (⟨((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) = 0 := by
    apply Complex.ext <;> simp
  rw [netpt, this, add_zero]

lemma zero_mem_sqr (m : ℕ) : ((0, 0) : ℤ × ℤ) ∈ sqr m := by
  simp [sqr]

lemma exists_netpt {o z : ℂ} {m : ℕ} (h : ‖z - o‖ + 1 ≤ m) :
    ∃ i ∈ sqr m, dist (netpt o i) z ≤ 2 := by
  set w := z - o with hw
  refine ⟨(⌊w.re⌋, ⌊w.im⌋), ?_, ?_⟩
  · have hr := abs_le.1 (Complex.abs_re_le_norm w)
    have hi := abs_le.1 (Complex.abs_im_le_norm w)
    have a1 := Int.floor_le w.re
    have a2 := Int.lt_floor_add_one w.re
    have b1 := Int.floor_le w.im
    have b2 := Int.lt_floor_add_one w.im
    refine mem_sqr ?_ ?_ ?_ ?_ <;> dsimp only <;> linarith [hr.1, hr.2, hi.1, hi.2]
  · have e : netpt o (⌊w.re⌋, ⌊w.im⌋) - z = ⟨⌊w.re⌋ - w.re, ⌊w.im⌋ - w.im⟩ := by
      apply Complex.ext <;> simp [netpt, hw] <;> ring
    rw [dist_eq_norm, e]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have a1 := Int.floor_le w.re
    have a2 := Int.lt_floor_add_one w.re
    have b1 := Int.floor_le w.im
    have b2 := Int.lt_floor_add_one w.im
    have h1 : |(⌊w.re⌋ : ℝ) - w.re| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |(⌊w.im⌋ : ℝ) - w.im| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    change |(⌊w.re⌋ : ℝ) - w.re| + |(⌊w.im⌋ : ℝ) - w.im| ≤ 2
    linarith

lemma exists_dyadic {d : ℝ} (hd : 1 ≤ d) : ∃ k : ℕ, d ≤ 2 ^ k ∧ (2 : ℝ) ^ k ≤ 2 * d := by
  classical
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt d (one_lt_two (α := ℝ))
  have ex : ∃ k : ℕ, d ≤ 2 ^ k := ⟨n, hn.le⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  rcases h : Nat.find ex with _ | k
  · rw [pow_zero]
    linarith
  · have := Nat.find_min ex (show k < Nat.find ex by omega)
    rw [not_le] at this
    rw [pow_succ]
    linarith

/-- **Union over all scales.** -/
lemma exists_union_scales {C c r0 : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ C' ρ1 : ℝ, 0 < C' ∧ 1 ≤ ρ1 ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      (B : ℕ → ℂ → Set Ω), (∀ k : ℕ, r0 ≤ (2 : ℝ) ^ k → ∀ x : ℂ,
        P (B k x) ≤ ENNReal.ofReal (C * exp (-c * ((2 : ℝ) ^ k) ^ (1 / 30 : ℝ)))) →
      ∀ ρ0 : ℝ, ρ1 ≤ ρ0 → ∀ o : ℂ,
        P (⋃ (k : ℕ) (_ : ρ0 ≤ (2 : ℝ) ^ k), ⋃ i ∈ sqr (4 ^ k + 4), B k (netpt o i))
          ≤ ENNReal.ofReal (C' * exp (-(c / 2) * ρ0 ^ (1 / 30 : ℝ))) := by
  have big : ∀ᶠ r : ℝ in atTop, 1 ≤ r ∧ r0 ≤ r ∧
      (r ^ (1 / 30 : ℝ)) ^ (150 : ℝ) * exp (-(c / 2) * r ^ (1 / 30 : ℝ)) ≤ 1 := by
    have h3 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 150 (c / 2) (half_pos hc)).comp
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 30 by norm_num))
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop r0,
      h3.eventually_le_const one_pos] with r h1 h2 h4
    exact ⟨h1, h2, h4⟩
  obtain ⟨r1, hr1⟩ := eventually_atTop.1 big
  refine ⟨242 * C, max r1 1, by positivity, le_max_right _ _, fun Ω _ P B hB ρ0 hρ o => ?_⟩
  set e0 : ℝ := exp (-(c / 2) * ρ0 ^ (1 / 30 : ℝ)) with he0
  have e00 : 0 ≤ e0 := (exp_pos _).le
  have term : ∀ k : ℕ,
      P (⋃ (_ : ρ0 ≤ (2 : ℝ) ^ k), ⋃ i ∈ sqr (4 ^ k + 4), B k (netpt o i))
        ≤ ENNReal.ofReal (121 * C * e0 * (1 / 2) ^ k) := by
    intro k
    by_cases hk : ρ0 ≤ (2 : ℝ) ^ k
    swap
    · simp [hk]
    simp only [hk, iUnion_true]
    set r : ℝ := 2 ^ k with hr
    obtain ⟨h1, h2, h3⟩ := hr1 r (((le_max_left _ _).trans hρ).trans hk)
    have r00 : 0 < r := one_pos.trans_le h1
    set e1 : ℝ := exp (-(c / 2) * r ^ (1 / 30 : ℝ)) with he1
    have e10 : 0 ≤ e1 := (exp_pos _).le
    have ee : exp (-c * r ^ (1 / 30 : ℝ)) = e1 * e1 := by
      rw [he1, ← exp_add]
      congr 1
      ring
    have e1e0 : e1 ≤ e0 := by
      rw [he1, he0, neg_mul, neg_mul]
      refine exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (half_pos hc).le))
      exact rpow_le_rpow (le_trans zero_le_one ((le_max_right _ _).trans hρ)) hk (by norm_num)
    have r5 : (r ^ (1 / 30 : ℝ)) ^ (150 : ℝ) = r ^ 5 := by
      rw [← rpow_mul r00.le, ← rpow_natCast]
      norm_num
    rw [r5] at h3
    have hcard : (((sqr (4 ^ k + 4)).card : ℕ) : ℝ) ≤ 121 * r ^ 4 := by
      rw [card_sqr]
      push_cast
      have e4 : (4 : ℝ) ^ k = r ^ 2 := by
        rw [hr, ← pow_mul, mul_comm, pow_mul]
        norm_num
      have r2 : 1 ≤ r ^ 2 := one_le_pow₀ h1
      rw [e4]
      have h4 := pow_le_pow_left₀ (by positivity)
        (show 2 * (r ^ 2 + 4) + 1 ≤ 11 * r ^ 2 by linarith) 2
      exact h4.trans_eq (by ring)
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => hB k h2 (netpt o i)).trans ?_)
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← hr]
    refine ENNReal.ofReal_le_ofReal ?_
    have half : (1 / 2 : ℝ) ^ k = r⁻¹ := by
      rw [hr, one_div, inv_pow]
    rw [half, ← div_eq_mul_inv, le_div_iff₀ r00, ee]
    have key : r ^ 5 * e1 ≤ 1 := h3
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard
      (show 0 ≤ C * (e1 * e1) by positivity)) r00.le) ?_
    have : 121 * r ^ 4 * (C * (e1 * e1)) * r = 121 * C * (r ^ 5 * e1) * e1 := by ring
    rw [this]
    refine mul_le_mul ?_ e1e0 e10 (by positivity)
    exact (mul_le_mul_of_nonneg_left key (by positivity)).trans_eq (mul_one _)
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum term).trans ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end Ch2
end ProximityRoutesKPZ
