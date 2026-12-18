/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.Growth.Rings.Moving
public import KExclusionFlux.KExclusion.Felt
public import KExclusionFlux.KExclusion.Means

/-!
# Rings away from the characteristic line are hardly ever felt

`meanInfluence K s q r y z h` is the mean raise at the place `z` at the time `q + r` that is due to
an additional ring of the bond `y` at the time `q`, for the start `h`.  Let `e` be a second start
that has at every place at most as many particles as `h`, or at every place at least as many.  Let
both see the same rings.  If the additional ring is felt, then the height at `z` has gained on the
height at `y` at least as much from the start `h` as from the start `e` (`Felt`).  If the means say
the opposite, by at least `ρ`, then one of the four heights is far from its mean.  So

`meanInfluence K s q r y z h * ρ ^ n ≤ 4 ^ n * (sum of the four n-th moments)`

(`meanInfluence_mul_pow_le`).  `moment K s n t z h` is the mean of the `n`-th power of the distance
of the height at `z` from its mean, at the time `t`.
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.KExclusion

open Growth Growth.Rings

variable {K : ℝ} {s : Finset ℤ} {h e : ℤ → ℝ}

/-- The mean of the `n`-th power of the distance between the height at `z` and its mean, at the time
`t` for the start `h`. -/
noncomputable def moment (K : ℝ) (s : Finset ℤ) (n : ℕ) (t : ℝ) (z : ℤ) (h : ℤ → ℝ) : ℝ :=
  (box K s).semi t (fun g ↦ |g z - meanHeight K s t z h| ^ n) h

/-- By how much an additional ring of the bond `y` at the time `q` raises the height at `z` at the
time `q + r`, in the mean. -/
noncomputable def meanInfluence (K : ℝ) (s : Finset ℤ) (q r : ℝ) (y z : ℤ) (h : ℤ → ℝ) : ℝ :=
  (box K s).semi q (fun g ↦ meanHeight K s r z (ringAt K y g) - meanHeight K s r z g) h

theorem tame_height_pow (K : ℝ) (s : Finset ℤ) (z : ℤ) (a : ℝ) (n : ℕ) :
    (box K s).Tame fun g ↦ |g z - a| ^ n := by
  intro h
  obtain ⟨C, B, hC, hB, h1⟩ := tame_height K s z h
  refine ⟨(C + |a|) ^ n, max B 1 ^ n, by positivity, by positivity, fun l ↦ ?_⟩
  have h2 : 1 ≤ max B 1 ^ l.length := one_le_pow₀ (le_max_right _ _)
  have h3 : B ^ l.length ≤ max B 1 ^ l.length := pow_le_pow_left₀ hB (le_max_left _ _) _
  have h4 : |(box K s).run h l z - a| ≤ (C + |a|) * max B 1 ^ l.length := by
    have h5 := (h1 l).trans (mul_le_mul_of_nonneg_left h3 hC)
    have h6 := le_mul_of_one_le_right (abs_nonneg a) h2
    have h7 := abs_sub_le_add ((box K s).run h l z) a
    rw [add_mul]
    linarith
  have h5 := pow_le_pow_left₀ (abs_nonneg _) h4 n
  rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) n), ← pow_mul, mul_comm n, pow_mul, ← mul_pow]
  exact h5

theorem add_pow_le_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) ^ n ≤ 2 ^ n * (a ^ n + b ^ n) := by
  have h1 : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → (a + b) ^ n ≤ 2 ^ n * (a ^ n + b ^ n) := by
    intro a b ha hab
    calc (a + b) ^ n ≤ (2 * b) ^ n :=
          pow_le_pow_left₀ (add_nonneg ha (ha.trans hab)) (by linarith) n
      _ = 2 ^ n * b ^ n := mul_pow _ _ _
      _ ≤ 2 ^ n * (a ^ n + b ^ n) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg ha n)) (by positivity)
  rcases le_total a b with hab | hab
  · exact h1 ha hab
  · rw [add_comm a b, add_comm (a ^ n)]
    exact h1 hb hab

theorem pow_le_four_pow {ρ a b c d : ℝ} (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h : ρ ≤ a + b + (c + d)) (n : ℕ) :
    ρ ^ n ≤ 4 ^ n * (a ^ n + c ^ n + (b ^ n + d ^ n)) := by
  have h1 := pow_le_pow_left₀ hρ h n
  have h2 := add_pow_le_two_pow (add_nonneg ha hb) (add_nonneg hc hd) n
  have h3 := add_le_add (add_pow_le_two_pow ha hb n) (add_pow_le_two_pow hc hd n)
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ n)
  refine h1.trans (h2.trans (h4.trans (le_of_eq ?_)))
  have h5 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
    rw [← mul_pow]
    norm_num
  rw [h5]
  ring

/-- A ring raises a later height by at most one. -/
theorem after_ringAt_le (K : ℝ) (l : List ℤ) (y : ℤ) (h : ℤ → ℝ) (z : ℤ) :
    after K l (ringAt K y h) z ≤ after K l h z + 1 := by
  have h1 : ringAt K y h ≤ fun x ↦ h x + 1 := by
    intro x
    have h2 : ringAt K y h x ≤ h x + 1 := by
      refine (ringAt_le K y h x).trans ?_
      split_ifs <;> linarith
    exact h2
  have h3 := after_mono (K := K) l h1 z
  rw [after_add_const] at h3
  exact h3

/-- One state and one list of later rings: a felt ring takes one of the four heights at least a
quarter of `ρ` away from the numbers `a₁`, `a₂`, `a₃`, `a₄`. -/
theorem raise_mul_pow_le {ρ a₁ a₂ a₃ a₄ : ℝ} (hρ : 0 ≤ ρ) (ha : a₁ - a₂ - (a₃ - a₄) ≤ -ρ)
    (hd : (Monotone fun x ↦ h x - e x) ∨ Monotone fun x ↦ e x - h x) (l : List ℤ) (y z : ℤ)
    (n : ℕ) :
    (after K l (ringAt K y h) z - after K l h z) * ρ ^ n ≤
      4 ^ n * (|after K l h z - a₁| ^ n + |after K l e z - a₃| ^ n +
        (|h y - a₂| ^ n + |e y - a₄| ^ n)) := by
  have hr : 0 ≤ 4 ^ n * (|after K l h z - a₁| ^ n + |after K l e z - a₃| ^ n +
      (|h y - a₂| ^ n + |e y - a₄| ^ n)) := by positivity
  rcases le_or_gt (after K l (ringAt K y h) z) (after K l h z) with hf | hf
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hf) (pow_nonneg hρ n)).trans hr
  · have h1 : after K l e z - e y ≤ after K l h z - h y :=
      hd.elim (fun h1 ↦ felt_of_fewer h1 hf) fun h1 ↦ felt_of_more h1 hf
    have h2 := after_ringAt_le K l y h z
    have h3 : (after K l (ringAt K y h) z - after K l h z) * ρ ^ n ≤ ρ ^ n :=
      mul_le_of_le_one_left (pow_nonneg hρ n) (by linarith)
    refine h3.trans (pow_le_four_pow hρ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
      (abs_nonneg _) ?_ n)
    have h4 := le_abs_self (after K l h z - a₁)
    have h5 := neg_abs_le (h y - a₂)
    have h6 := neg_abs_le (after K l e z - a₃)
    have h7 := le_abs_self (e y - a₄)
    linarith

/-- One state at the time `q`, and the mean over the later rings. -/
theorem meanHeight_ringAt_sub_mul_pow_le {ρ a₁ a₂ a₃ a₄ : ℝ} (hρ : 0 ≤ ρ)
    (ha : a₁ - a₂ - (a₃ - a₄) ≤ -ρ)
    (hd : (Monotone fun x ↦ h x - e x) ∨ Monotone fun x ↦ e x - h x) {r : ℝ} (hr : 0 ≤ r)
    (y z : ℤ) (n : ℕ) :
    (meanHeight K s r z (ringAt K y h) - meanHeight K s r z h) * ρ ^ n ≤
      4 ^ n * ((box K s).semi r (fun g ↦ |g z - a₁| ^ n) h + |h y - a₂| ^ n +
        ((box K s).semi r (fun g ↦ |g z - a₃| ^ n) e + |e y - a₄| ^ n)) := by
  have h1 := (((tame_height K s z).summable r (ringAt K y h)).hasSum.sub
    ((tame_height K s z).summable r h).hasSum).mul_right (ρ ^ n)
  have h2 := ((((tame_height_pow K s z a₁ n).summable r h).hasSum.add
    ((tame_height_pow K s z a₃ n).summable r e).hasSum).add
    ((hasSum_weight (box K s) r).mul_right (|h y - a₂| ^ n + |e y - a₄| ^ n))).mul_left (4 ^ n)
  have h3 : ∀ l : List s,
      ((box K s).weight r l * (box K s).run (ringAt K y h) l z -
        (box K s).weight r l * (box K s).run h l z) * ρ ^ n ≤
      4 ^ n * ((box K s).weight r l * |(box K s).run h l z - a₁| ^ n +
        (box K s).weight r l * |(box K s).run e l z - a₃| ^ n +
        (box K s).weight r l * (|h y - a₂| ^ n + |e y - a₄| ^ n)) := by
    intro l
    have h4 := mul_le_mul_of_nonneg_left (raise_mul_pow_le (K := K) hρ ha hd
      (l.map Subtype.val) y z n) (weight_nonneg (box_nonneg K s) hr l)
    rw [run_box, run_box, run_box]
    linarith
  refine (hasSum_le h3 h1 h2).trans (le_of_eq ?_)
  rw [one_mul]
  change 4 ^ n * ((box K s).semi r (fun g ↦ |g z - a₁| ^ n) h +
    (box K s).semi r (fun g ↦ |g z - a₃| ^ n) e + (|h y - a₂| ^ n + |e y - a₄| ^ n)) = _
  ring

theorem tame_meanHeight_ringAt (K : ℝ) (s : Finset ℤ) (r : ℝ) {y : ℤ} (hy : y ∈ s) (z : ℤ) :
    (box K s).Tame fun g ↦ meanHeight K s r z (ringAt K y g) - meanHeight K s r z g := by
  have h1 : (box K s).Tame (meanHeight K s r z) := (tame_height K s z).semi r
  exact EvenlyTame.tame (𝓕 := pure ()) (a := ())
    (w := fun _ g ↦ meanHeight K s r z (ringAt K y g) - meanHeight K s r z g)
    (fun x ↦ ((h1.evenly _ x).move ⟨y, hy⟩).sub (h1.evenly _ x)) le_rfl

/-- **The mean influence of a ring, away from the characteristic line.**  The second start `e` has
everywhere at most as many particles as `h`, or everywhere at least as many.  From the start `e` the
height at `z` gains in the mean at least `ρ` more on the height at `y` than from the start `h`. -/
theorem meanInfluence_mul_pow_le {q r ρ : ℝ} {y z : ℤ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hy : y ∈ s) (hd : (Monotone fun x ↦ h x - e x) ∨ Monotone fun x ↦ e x - h x)
    (hm : meanHeight K s (q + r) z h - meanHeight K s q y h -
      (meanHeight K s (q + r) z e - meanHeight K s q y e) ≤ -ρ) (n : ℕ) :
    meanInfluence K s q r y z h * ρ ^ n ≤
      4 ^ n * (moment K s n (q + r) z h + moment K s n q y h +
        (moment K s n (q + r) z e + moment K s n q y e)) := by
  obtain ⟨F, hF⟩ : ∃ F : (ℤ → ℝ) → (ℤ → ℝ) → ℝ, F = fun h₀ g ↦
    (box K s).semi r (fun g ↦ |g z - meanHeight K s (q + r) z h₀| ^ n) g +
      |g y - meanHeight K s q y h₀| ^ n := ⟨_, rfl⟩
  have hFx : ∀ h₀ g, F h₀ g = (box K s).semi r
      (fun g ↦ |g z - meanHeight K s (q + r) z h₀| ^ n) g + |g y - meanHeight K s q y h₀| ^ n :=
    fun h₀ g ↦ by rw [hF]
  have hT : ∀ h₀, (box K s).Tame (F h₀) := fun h₀ ↦ by
    rw [hF]
    exact Variance.tame_add ((tame_height_pow K s z _ n).semi r) (tame_height_pow K s y _ n)
  have hS : ∀ h₀, (box K s).semi q (F h₀) h₀ =
      moment K s n (q + r) z h₀ + moment K s n q y h₀ := fun h₀ ↦ by
    rw [hF, Variance.semi_add_fun ((tame_height_pow K s z _ n).semi r) (tame_height_pow K s y _ n),
      ← congrFun (semi_add (tame_height_pow K s z _ n) q r) h₀]
    rfl
  have h1 := ((tame_meanHeight_ringAt K s r hy z).summable q h).hasSum.mul_right (ρ ^ n)
  have h2 := (((hT h).summable q h).hasSum.add ((hT e).summable q e).hasSum).mul_left (4 ^ n)
  have h3 : ∀ l : List s,
      (box K s).weight q l * (meanHeight K s r z (ringAt K y ((box K s).run h l)) -
        meanHeight K s r z ((box K s).run h l)) * ρ ^ n ≤
      4 ^ n * ((box K s).weight q l * F h ((box K s).run h l) +
        (box K s).weight q l * F e ((box K s).run e l)) := by
    intro l
    have hd' : (Monotone fun x ↦ (box K s).run h l x - (box K s).run e l x) ∨
        Monotone fun x ↦ (box K s).run e l x - (box K s).run h l x := by
      rw [run_box, run_box]
      exact hd.imp (fun h4 ↦ after_sub_mono h4 K _) fun h4 ↦ after_sub_mono h4 K _
    have h4 := mul_le_mul_of_nonneg_left
      (meanHeight_ringAt_sub_mul_pow_le (K := K) (s := s) hρ hm hd' hr y z n)
      (weight_nonneg (box_nonneg K s) hq l)
    rw [hFx, hFx]
    linarith
  have h5 := hasSum_le h3 h1 h2
  rw [← hS, ← hS]
  exact h5

end KExclusionFlux.KExclusion
