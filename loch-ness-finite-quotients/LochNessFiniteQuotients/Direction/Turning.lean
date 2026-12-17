/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Circles
public import LochNessFiniteQuotients.Interlace.Lines

/-!
# The direction of a crossing, by matrices

Let `l` be a line with the generator `x`, and let `y` and the generator `z` of a line `m` cross `l`.
The coordinates `A` and `B` of `Interlace.Coords` give the two ends of such an element on the two
sides of `x`, in a scale in which `x` moves both by `1`. So `B - A` says how far an element is
turned around `x`, and `(B - A) z - (B - A) y` is the twist from `y` to `z`, with a sign.

`exists_sign`: if `y` and `z` cross, then the lines see this sign. Let the end `y⁺` lie above `l`.
Then the twist from `y` to `z` has a fixed sign, which depends on `l` only, if and only if `y⁺` and
`x⁺` lie on the same side of `m`.

The way to it: the side of an end is the sign of an entry of a matrix (`exists_above_iff`). In the
frame of `x` the fixed points of `y` and `z` are explicit, and this entry is a product of two
differences of them (`conj_lower_ends`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter

namespace LochNessFiniteQuotients

namespace Line

variable {F P : Type*} [TopologicalSpace P] [Group F] [MulAction F P] [ContinuousConstSMul F P]
  [ProperlyDiscontinuousSMul F P]

/-- A chart in which the generator of `l` is the shift sees the sides of all ends, up to one sign
that is the same for all of them. -/
theorem exists_above_iff_chart (l : Line F P) {Ψ : P ≃ₜ ℝ × ℝ}
    (hΨ : ∀ x, Ψ (l.gen • x) = ((Ψ x).1 + 1, (Ψ x).2)) :
    ∃ s : ℝ, |s| = 1 ∧ ∀ g, NoPower g l.gen →
      (l.Above g ↔ ∀ x, ∀ᶠ i : ℕ in atTop, 0 < s * (Ψ (g ^ i • x)).2) := by
  obtain ⟨c, h | h⟩ := exists_far_sign (l := ofChart l.chart l.gen l.chart_gen)
    (m := ofChart Ψ l.gen hΨ) rfl
  · have h1 : ∀ x, c < l.height x → 0 < 1 * (Ψ x).2 := fun x hx => by
      have h3 : 0 < (Ψ x).2 := h.1 x hx
      linarith
    have h2 : ∀ x, c < -l.height x → 1 * (Ψ x).2 < 0 := fun x hx => by
      have h3 : (Ψ x).2 < 0 := h.2 x hx
      linarith
    exact ⟨1, abs_one, fun g hg =>
      (l.above_iff_of_sign (f := fun x => 1 * (Ψ x).2) (c := c) h1 h2 hg).1⟩
  · have h1 : ∀ x, c < l.height x → 0 < -1 * (Ψ x).2 := fun x hx => by
      have h3 : (Ψ x).2 < 0 := h.1 x hx
      linarith
    have h2 : ∀ x, c < -l.height x → -1 * (Ψ x).2 < 0 := fun x hx => by
      have h3 : 0 < (Ψ x).2 := h.2 x hx
      linarith
    exact ⟨-1, by rw [abs_neg, abs_one], fun g hg =>
      (l.above_iff_of_sign (f := fun x => -1 * (Ψ x).2) (c := c) h1 h2 hg).1⟩

end Line

namespace Interlace

open Matrix PingPong

/-! ### Signs of products -/

theorem iff_iff_mul_pos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : ((0 < a ↔ 0 < b) ↔ 0 < a * b) := by
  rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2
  · exact iff_of_true (iff_of_false (lt_asymm h1) (lt_asymm h2)) (mul_pos_of_neg_of_neg h1 h2)
  · exact iff_of_false (fun h => lt_asymm h1 (h.2 h2)) (lt_asymm (mul_neg_of_neg_of_pos h1 h2))
  · exact iff_of_false (fun h => lt_asymm h2 (h.1 h1)) (lt_asymm (mul_neg_of_pos_of_neg h1 h2))
  · exact iff_of_true (iff_of_true h1 h2) (mul_pos h1 h2)

theorem pos_iff_of_mul_pos {p q s : ℝ} (h : 0 < p * q) : 0 < p * s ↔ 0 < q * s := by
  rcases mul_pos_iff.1 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact (mul_sign hp).2.trans (mul_sign hq).2.symm
  · have h1 := (mul_sign (y := -s) (neg_pos.2 hp)).2
    have h2 := (mul_sign (y := -s) (neg_pos.2 hq)).2
    rw [neg_mul_neg] at h1 h2
    exact h1.trans h2.symm

/-- The entry is positive on one side and negative on the other. Here `-(b' * c)` and `a' * c` are
the two possible values of `d`. -/
theorem sign_real {a b a' b' c d z s : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (hz : z ≠ 0) (hc : c ≠ 0) (hd : d = -(b' * c) ∨ d = a' * c)
    (h : (a < a' ∧ b' < b ∧ 0 < s) ∨ (a' < a ∧ b < b' ∧ s < 0)) :
    0 < z * ((d + b * c) * (d - a * c)) * z ↔ 0 < c * d * s := by
  have hcz : 0 < (z * c) ^ 2 := sq_pos' (mul_ne_zero hz hc)
  have hc2 : 0 < c ^ 2 := sq_pos' hc
  rcases hd with rfl | rfl <;> rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have p1 := mul_pos hcz (mul_pos (sub_pos.2 h2) (add_pos hb' ha))
    have p2 := mul_pos hc2 (mul_pos hb' h3)
    have e1 : z * ((-(b' * c) + b * c) * (-(b' * c) - a * c)) * z =
        -((z * c) ^ 2 * ((b - b') * (b' + a))) := by ring
    have e2 : c * -(b' * c) * s = -(c ^ 2 * (b' * s)) := by ring
    rw [e1, e2]
    exact iff_of_false (lt_asymm (neg_neg_of_pos p1)) (lt_asymm (neg_neg_of_pos p2))
  · have p1 := mul_pos hcz (mul_pos (sub_pos.2 h2) (add_pos hb' ha))
    have p2 := mul_pos hc2 (mul_pos hb' (neg_pos.2 h3))
    have e1 : z * ((-(b' * c) + b * c) * (-(b' * c) - a * c)) * z =
        (z * c) ^ 2 * ((b' - b) * (b' + a)) := by ring
    have e2 : c * -(b' * c) * s = c ^ 2 * (b' * -s) := by ring
    rw [e1, e2]
    exact iff_of_true p1 p2
  · have p1 := mul_pos hcz (mul_pos (add_pos ha' hb) (sub_pos.2 h1))
    have p2 := mul_pos hc2 (mul_pos ha' h3)
    have e1 : z * ((a' * c + b * c) * (a' * c - a * c)) * z =
        (z * c) ^ 2 * ((a' + b) * (a' - a)) := by ring
    have e2 : c * (a' * c) * s = c ^ 2 * (a' * s) := by ring
    rw [e1, e2]
    exact iff_of_true p1 p2
  · have p1 := mul_pos hcz (mul_pos (add_pos ha' hb) (sub_pos.2 h1))
    have p2 := mul_pos hc2 (mul_pos ha' (neg_pos.2 h3))
    have e1 : z * ((a' * c + b * c) * (a' * c - a * c)) * z =
        -((z * c) ^ 2 * ((a' + b) * (a - a'))) := by ring
    have e2 : c * (a' * c) * s = -(c ^ 2 * (a' * -s)) := by ring
    rw [e1, e2]
    exact iff_of_false (lt_asymm (neg_neg_of_pos p1)) (lt_asymm (neg_neg_of_pos p2))

theorem lt_of_log_div_lt {L a b : ℝ} (hL : 0 < L) (hb : 0 < b)
    (h : Real.log a / L < Real.log b / L) : a < b := by
  by_contra h1
  have h2 := div_le_div_of_nonneg_right (Real.log_le_log hb (not_lt.1 h1)) hL.le
  exact absurd h (not_lt.2 h2)

/-! ### The entry on the lower left of a conjugate -/

theorem conj_lower (g Z : SpecialLinearGroup (Fin 2) ℝ) :
    (MulAut.conj g Z).1 1 0 = Z.1 1 0 * g.1 1 1 ^ 2 +
      (Z.1 0 0 - Z.1 1 1) * (g.1 1 0 * g.1 1 1) - Z.1 0 1 * g.1 1 0 ^ 2 := by
  have i00 : (g⁻¹).1 0 0 = g.1 1 1 := by rw [inv_val]; rfl
  have i10 : (g⁻¹).1 1 0 = -g.1 1 0 := by rw [inv_val]; rfl
  have h : (MulAut.conj g Z).1 = g.1 * Z.1 * (g⁻¹).1 := by
    rw [MulAut.conj_apply]
    rfl
  rw [h]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, i00, i10]
  ring

/-- The entry is a product of two linear forms, which belong to the two fixed points of `Z`. -/
theorem conj_lower_ends (g : SpecialLinearGroup (Fin 2) ℝ) {Z : SpecialLinearGroup (Fin 2) ℝ}
    (hZ : 0 < Z.1 0 1 * Z.1 1 0) : (MulAut.conj g Z).1 1 0 =
      Z.1 1 0 * ((g.1 1 1 + rt Z.1 * g.1 1 0) * (g.1 1 1 - lf Z.1 * g.1 1 0)) := by
  obtain ⟨-, -, e1, e2⟩ := ends_spec hZ
  rw [conj_lower, e2]
  linear_combination -(g.1 1 0 ^ 2) * e1

theorem conj_lower_dg (g : SpecialLinearGroup (Fin 2) ℝ) (u : ℝˣ) :
    (MulAut.conj g (dg u)).1 1 0 = g.1 1 0 * g.1 1 1 * ((u : ℝ) - (u : ℝ)⁻¹) := by
  rw [MulAut.conj_apply]
  exact (conj_by u g).2.1

/-- **The sign in the frame of `x`.** Let `Y` and `Z` cross the diagonal matrix of `u` and each
other, and let `g` be a frame of `Y`. The entry on the lower left of `Z` has the same sign in both
frames if and only if the twist from `Y` to `Z` has the sign of `g 1 0 * g 1 1`. -/
theorem frame_sign {u v : ℝˣ} (hu : 1 < (u : ℝ) ^ 2) {g Y Z : SpecialLinearGroup (Fin 2) ℝ}
    (e : MulAut.conj g Y = dg v) (hY : 0 < Y.1 0 1 * Y.1 1 0) (hZ : 0 < Z.1 0 1 * Z.1 1 0)
    (hg : g.1 1 0 ≠ 0)
    (hc : ((coordsDg hu).A Z - (coordsDg hu).A Y) * ((coordsDg hu).B Z - (coordsDg hu).B Y) < 0) :
    0 < (MulAut.conj g Z).1 1 0 * Z.1 1 0 ↔ 0 < g.1 1 0 * g.1 1 1 *
      ((coordsDg hu).B Z - (coordsDg hu).A Z - ((coordsDg hu).B Y - (coordsDg hu).A Y)) := by
  obtain ⟨a0, b0, -, -⟩ := ends_spec hZ
  obtain ⟨a0', b0', -, -⟩ := ends_spec hY
  have hL : 0 < Real.log ((u : ℝ) ^ 2) := Real.log_pos hu
  have hz : Z.1 1 0 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hZ
    exact lt_irrefl _ hZ
  have hy : Y.1 1 0 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hY
    exact lt_irrefl _ hY
  -- `g 1 1 / g 1 0` is one of the two fixed points of `Y`
  have hd : g.1 1 1 = -(rt Y.1 * g.1 1 0) ∨ g.1 1 1 = lf Y.1 * g.1 1 0 := by
    have pY := conj_lower_ends g hY
    rw [e, dg_10] at pY
    rcases mul_eq_zero.1 ((mul_eq_zero.1 pY.symm).resolve_left hy) with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rw [conj_lower_ends g hZ]
  refine sign_real a0 b0 a0' b0' hz hg hd ?_
  have hA : ∀ M : SpecialLinearGroup (Fin 2) ℝ,
      (coordsDg hu).A M = Real.log (lf M.1) / Real.log ((u : ℝ) ^ 2) := fun _ => rfl
  have hB : ∀ M : SpecialLinearGroup (Fin 2) ℝ,
      (coordsDg hu).B M = Real.log (rt M.1) / Real.log ((u : ℝ) ^ 2) := fun _ => rfl
  rcases mul_neg_iff.1 hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inr ⟨lt_of_log_div_lt hL a0 ?_, lt_of_log_div_lt hL b0' ?_, by linarith⟩
    · rw [← hA, ← hA]
      linarith
    · rw [← hB, ← hB]
      linarith
  · refine Or.inl ⟨lt_of_log_div_lt hL a0' ?_, lt_of_log_div_lt hL b0 ?_, by linarith⟩
    · rw [← hA, ← hA]
      linarith
    · rw [← hB, ← hB]
      linarith

/-! ### The side of an end is the sign of an entry -/

/-- **The side of an end.** For a line `m` with a hyperbolic generator there is one factor `κ`, so
that for every `g`, in a frame `h` of `g`, the end `g⁺` lies above `m` if and only if `κ` times the
entry on the lower left of the matrix of `m` is positive. -/
theorem exists_above_iff (m : Line surfaceGroup Plane)
    (hm : 4 < tr (toReal (mat m.gen)) ^ 2) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ (g : surfaceGroup) (h : SpecialLinearGroup (Fin 2) ℝ) (v : ℝˣ),
      NoPower g m.gen → 1 < (v : ℝ) ^ 2 → MulAut.conj h (toReal (mat g)) = dg v →
        (m.Above g ↔ 0 < κ * (MulAut.conj h (toReal (mat m.gen))).1 1 0) := by
  obtain ⟨Ψ, k, hk, h1, h2⟩ := exists_chart_hyp (acts_mat m.gen) (amat_lower_ne_zero hm)
    (by rw [tr_amat]; exact hm)
  obtain ⟨s, hs, hA⟩ := m.exists_above_iff_chart (Ψ := Ψ) h1
  have hs0 : s ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hs
    exact zero_ne_one hs
  refine ⟨s * k, mul_ne_zero hs0 hk, fun g h v hg hv e => ?_⟩
  -- the frame for the maps of the plane
  obtain ⟨h', hh'⟩ : ∃ h' : SpecialLinearGroup (Fin 2) ℝ,
      ∀ A, MulAut.conj h' (MulAut.conj shift A) = MulAut.conj h A := by
    refine ⟨h * shift⁻¹, fun A => ?_⟩
    simp only [MulAut.conj_apply]
    group
  have e1 : MulAut.conj h' (amat g) = dg v := (hh' (toReal (mat g))).trans e
  have e2 : MulAut.conj h' (amat m.gen) = MulAut.conj h (toReal (mat m.gen)) :=
    hh' (toReal (mat m.gen))
  have far := fun C z => m.eventually_far_chart (Ψ := Ψ) h1 hg C z
  have hR := fun z => (conj_pt_pos h' z).1
  have up := fun z n => hgt_pow (acts_mat g) e1 (amat m.gen) z n
  rw [hA g hg]
  rw [e2] at up
  generalize (v : ℝ) ^ 2 = K at hv up
  generalize (MulAut.conj h (toReal (mat m.gen))).1 = M at up ⊢
  obtain ⟨R, hR'⟩ : ∃ R : Plane → Matrix (Fin 2) (Fin 2) ℝ, ∀ z, h'.1 * pt z * (h'⁻¹).1 = R z :=
    ⟨_, fun _ => rfl⟩
  simp only [hR'] at up hR
  have val : ∀ (z : Plane) (n : ℕ), s * (Ψ (g ^ n • z)).2 =
      s * k * (M 0 0 * R z 0 0 + M 1 1 * R z 1 1) + s * k * (M 1 0 * R z 0 1) * K ^ n +
        s * k * (M 0 1 * R z 1 0) * (K ^ n)⁻¹ := by
    intro z n
    rw [pow_smul_eq, h2, up]
    ring
  constructor
  · intro H
    obtain ⟨p, -⟩ : ∃ p : Plane, p = p := ⟨⟨(0, 1), one_pos⟩, rfl⟩
    have h3 := H p
    have h4 : ∀ C, ∀ᶠ n : ℕ in atTop, C < |s * (Ψ (g ^ n • p)).2| := by
      intro C
      filter_upwards [far C p] with n hn
      rwa [abs_mul, hs, one_mul]
    simp only [val] at h3 h4
    have h5 := pos_of_growth hv _ _ h3 h4
    have h6 : s * k * (M 1 0 * R p 0 1) = R p 0 1 * (s * k * M 1 0) := by ring
    rw [h6] at h5
    exact (mul_sign (hR p)).2.1 h5
  · intro H z
    simp only [val]
    refine growth hv ?_ _ _ 0
    have h6 : s * k * (M 1 0 * R z 0 1) = s * k * M 1 0 * R z 0 1 := by ring
    rw [h6]
    exact mul_pos H (hR z)

/-! ### The sign of a twist -/

/-- **The lines see the sign of the twist.** For a line `l` with a hyperbolic generator `x` there
are coordinates and a sign `σ` with the following property. Let `y` and the generator `z` of a line
`m` cross `x` and each other, and let `y⁺` lie above `l`. Then `y⁺` and `x⁺` lie on the same side of
`m` if and only if `σ` times the twist from `y` to `z` is positive. -/
theorem exists_sign (l : Line surfaceGroup Plane) (hl : 4 < tr (toReal (mat l.gen)) ^ 2) :
    ∃ (C : Coords (toReal (mat l.gen))) (σ : ℝ), σ ≠ 0 ∧
      ∀ (y : surfaceGroup) (m : Line surfaceGroup Plane), (∀ n : ℤ, y ^ n = 1 → n = 0) →
        Cr mat l.gen y → Cr mat l.gen m.gen → Cr mat m.gen y → l.Above y →
          ((m.Above y ↔ m.Above l.gen) ↔
            0 < σ * (C.B (toReal (mat m.gen)) - C.A (toReal (mat m.gen)) -
              (C.B (toReal (mat y)) - C.A (toReal (mat y))))) := by
  obtain ⟨h₀, u, hu, e₀⟩ := exists_frame (lower_ne_zero hl) hl
  obtain ⟨κ, hκ, K⟩ := exists_above_iff l hl
  refine ⟨(coordsDg hu).ofConj h₀ e₀, κ * ((u : ℝ) - (u : ℝ)⁻¹), mul_ne_zero hκ (sub_inv_ne hu),
    fun y m ty k1 k2 k3 ha => ?_⟩
  have tl : ∀ n : ℤ, l.gen ^ n = 1 → n = 0 := fun n => l.gen_zpow_eq_one
  have tm : ∀ n : ℤ, m.gen ^ n = 1 → n = 0 := fun n => m.gen_zpow_eq_one
  have hy : 4 < tr (toReal (mat y)) ^ 2 := Cross.four_lt k1.symm
  have hm : 4 < tr (toReal (mat m.gen)) ^ 2 := Cross.four_lt k3
  obtain ⟨h₁, v, hv, e₁⟩ := exists_frame (lower_ne_zero hy) hy
  obtain ⟨κ', hκ', K'⟩ := exists_above_iff m hm
  have f1 := K y h₁ v (Cr.indep isRep_mat tl ty k1).symm.noPower hv e₁
  have f2 := K' y h₁ v (Cr.indep isRep_mat tm ty k3).symm.noPower hv e₁
  have f3 := K' l.gen h₀ u (Cr.indep isRep_mat tl tm k2).noPower hu e₀
  -- everything in the frame of `l`
  obtain ⟨g, hg⟩ : ∃ g : SpecialLinearGroup (Fin 2) ℝ,
      ∀ A, MulAut.conj h₁ A = MulAut.conj g (MulAut.conj h₀ A) := by
    refine ⟨h₁ * h₀⁻¹, fun A => ?_⟩
    simp only [MulAut.conj_apply]
    group
  have c1 : Cross (dg u) (MulAut.conj h₀ (toReal (mat y))) := by
    rw [← e₀]
    exact (cross_conj h₀).2 k1
  have c2 : Cross (dg u) (MulAut.conj h₀ (toReal (mat m.gen))) := by
    rw [← e₀]
    exact (cross_conj h₀).2 k2
  have c3 : Cross (MulAut.conj h₀ (toReal (mat y))) (MulAut.conj h₀ (toReal (mat m.gen))) :=
    (cross_conj h₀).2 k3.symm
  rw [hg, e₀, conj_lower_dg] at f1
  rw [hg] at f2 e₁
  change (m.Above y ↔ m.Above l.gen) ↔ 0 < κ * ((u : ℝ) - (u : ℝ)⁻¹) *
    ((coordsDg hu).B (MulAut.conj h₀ (toReal (mat m.gen))) -
      (coordsDg hu).A (MulAut.conj h₀ (toReal (mat m.gen))) -
        ((coordsDg hu).B (MulAut.conj h₀ (toReal (mat y))) -
          (coordsDg hu).A (MulAut.conj h₀ (toReal (mat y)))))
  generalize MulAut.conj h₀ (toReal (mat y)) = Y at c1 c3 e₁ ⊢
  generalize MulAut.conj h₀ (toReal (mat m.gen)) = Z at c2 c3 f2 f3 ⊢
  have hc : ((coordsDg hu).A Z - (coordsDg hu).A Y) *
      ((coordsDg hu).B Z - (coordsDg hu).B Y) < 0 := by
    have h2 := ((coordsDg hu).cross_iff c1 c2 0).1
      (by rw [zpow_zero, one_mul, inv_one, mul_one]; exact c3)
    rw [Int.cast_zero, zero_sub, zero_sub, neg_mul_neg] at h2
    exact h2
  have hpos := f1.1 ha
  have hg0 : g.1 1 0 ≠ 0 := fun h0 => by
    rw [h0, zero_mul, zero_mul, mul_zero] at hpos
    exact lt_irrefl _ hpos
  -- the entries of the matrix of `m` are not zero
  have hZ := (cross_dg hu).1 c2
  have z0 : Z.1 1 0 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hZ
    exact lt_irrefl _ hZ
  have w0 : (MulAut.conj g Z).1 1 0 ≠ 0 := by
    have h1 : Cross (dg v) (MulAut.conj g Z) := by
      rw [← e₁]
      exact (cross_conj g).2 c3
    have h2 := (cross_dg hv).1 h1
    intro h0
    rw [h0, mul_zero] at h2
    exact lt_irrefl _ h2
  have h3 : (m.Above y ↔ m.Above l.gen) ↔ 0 < (MulAut.conj g Z).1 1 0 * Z.1 1 0 := by
    rw [f2, f3, iff_iff_mul_pos (mul_ne_zero hκ' w0) (mul_ne_zero hκ' z0)]
    have h4 : κ' * (MulAut.conj g Z).1 1 0 * (κ' * Z.1 1 0) =
        κ' ^ 2 * ((MulAut.conj g Z).1 1 0 * Z.1 1 0) := by ring
    rw [h4]
    exact (mul_sign (sq_pos' hκ')).2
  rw [h3, frame_sign hu e₁ ((cross_dg hu).1 c1) hZ hg0 hc]
  refine pos_iff_of_mul_pos ?_
  have h5 : g.1 1 0 * g.1 1 1 * (κ * ((u : ℝ) - (u : ℝ)⁻¹)) =
      κ * (g.1 1 0 * g.1 1 1 * ((u : ℝ) - (u : ℝ)⁻¹)) := by ring
  rw [h5]
  exact hpos

/-- **A turning number for the elements that cross a line.** For a line `l` with a hyperbolic
generator `x` there is a function `S` with two properties. The number `S z - S y` is the twist
number of `y` and `z` at `x`, up to an error of 1 and up to the sign. And the lines see its sign, as
in `exists_sign`. -/
theorem exists_turning (l : Line surfaceGroup Plane) (hl : 4 < tr (toReal (mat l.gen)) ^ 2) :
    ∃ S : surfaceGroup → ℝ,
      (∀ y z, Cr mat l.gen y → Cr mat l.gen z →
        (∀ N : ℕ, N + 1 ≤ tw mat l.gen y z → (N : ℝ) < |S z - S y|) ∧
          |S z - S y| ≤ tw mat l.gen y z + 1) ∧
      ∀ (y : surfaceGroup) (m : Line surfaceGroup Plane), (∀ n : ℤ, y ^ n = 1 → n = 0) →
        Cr mat l.gen y → Cr mat l.gen m.gen → Cr mat m.gen y → l.Above y →
          ((m.Above y ↔ m.Above l.gen) ↔ 0 < S m.gen - S y) := by
  obtain ⟨C, σ, hσ, H⟩ := exists_sign l hl
  obtain ⟨s, hs, hsσ⟩ : ∃ s : ℝ, |s| = 1 ∧ 0 < σ * s := by
    rcases lt_or_gt_of_ne hσ with h | h
    · exact ⟨-1, by rw [abs_neg, abs_one], by linarith⟩
    · exact ⟨1, abs_one, by linarith⟩
  refine ⟨fun g => s * (C.B (toReal (mat g)) - C.A (toReal (mat g))), fun y z k1 k2 => ?_,
    fun y m ty k1 k2 k3 ha => (H y m ty k1 k2 k3 ha).trans ?_⟩
  · have e1 : |s * (C.B (toReal (mat z)) - C.A (toReal (mat z))) -
        s * (C.B (toReal (mat y)) - C.A (toReal (mat y)))| =
        |C.B (toReal (mat z)) - C.B (toReal (mat y)) -
          (C.A (toReal (mat z)) - C.A (toReal (mat y)))| := by
      have e2 : s * (C.B (toReal (mat z)) - C.A (toReal (mat z))) -
          s * (C.B (toReal (mat y)) - C.A (toReal (mat y))) =
          s * (C.B (toReal (mat z)) - C.B (toReal (mat y)) -
            (C.A (toReal (mat z)) - C.A (toReal (mat y)))) := by ring
      rw [e2, abs_mul, hs, one_mul]
    change (∀ N : ℕ, N + 1 ≤ tw mat l.gen y z → (N : ℝ) <
      |s * (C.B (toReal (mat z)) - C.A (toReal (mat z))) -
        s * (C.B (toReal (mat y)) - C.A (toReal (mat y)))|) ∧
      |s * (C.B (toReal (mat z)) - C.A (toReal (mat z))) -
        s * (C.B (toReal (mat y)) - C.A (toReal (mat y)))| ≤ tw mat l.gen y z + 1
    rw [e1, isRep_mat.tw_eq, C.twistNo_eq k1 k2]
    refine ⟨fun N hN => lt_of_ncard_between hN, ?_⟩
    obtain ⟨i, h1, h2, h3, h4⟩ := exists_floor (C.A (toReal (mat z)) - C.A (toReal (mat y)))
      (C.B (toReal (mat z)) - C.B (toReal (mat y)))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · change _ ↔ 0 < s * (C.B (toReal (mat m.gen)) - C.A (toReal (mat m.gen))) -
      s * (C.B (toReal (mat y)) - C.A (toReal (mat y)))
    rw [← mul_sub]
    exact pos_iff_of_mul_pos hsσ

end Interlace

end LochNessFiniteQuotients

end
