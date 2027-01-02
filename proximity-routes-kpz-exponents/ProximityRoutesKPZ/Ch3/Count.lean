/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch3.Lemma11Contacts

/-!
# Chapter 3: the number of contacts with values in an interval

Lemma 1.1 puts all such contacts in one disc, whose radius is a power of the tolerance and of the
length of the interval. So their number is at most a power of these.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence

namespace ProximityRoutesKPZ
namespace Ch3

open Cut

/-- Cells whose centres are within `D` of one of them are at most `(2D+1)²`. -/
lemma card_cells {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ} {D : ℝ} (D0 : 0 ≤ D)
    (h : ∀ q ∈ Q, dist (xc q) (xc q₀) ≤ D) : (Q.card : ℝ) ≤ (2 * D + 1) ^ 2 := by
  set m : ℤ := ⌊D⌋ with hm
  have m0 : 0 ≤ m := Int.floor_nonneg.2 D0
  have coord : ∀ a b : ℤ, |(a : ℝ) - b| ≤ D → a ∈ Finset.Icc (b - m) (b + m) := by
    intro a b hab
    have e : ((|a - b| : ℤ) : ℝ) = |(a : ℝ) - b| := by push_cast; rfl
    have k : |a - b| ≤ m := Int.le_floor.2 (by rw [e]; exact hab)
    obtain ⟨k1, k2⟩ := abs_le.1 k
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have sub : Q ⊆ Finset.Icc (q₀.1 - m) (q₀.1 + m) ×ˢ Finset.Icc (q₀.2 - m) (q₀.2 + m) := by
    intro q hq
    have d := h q hq
    rw [dist_eq_norm] at d
    have r := (Complex.abs_re_le_norm (xc q - xc q₀)).trans d
    have i := (Complex.abs_im_le_norm (xc q - xc q₀)).trans d
    rw [Complex.sub_re] at r
    rw [Complex.sub_im] at i
    refine Finset.mem_product.2 ⟨coord _ _ ?_, coord _ _ ?_⟩
    · have e : (xc q).re - (xc q₀).re = (q.1 : ℝ) - q₀.1 := by
        change ((q.1 : ℝ) + 1 / 2) - ((q₀.1 : ℝ) + 1 / 2) = _
        ring
      rwa [e] at r
    · have e : (xc q).im - (xc q₀).im = (q.2 : ℝ) - q₀.2 := by
        change ((q.2 : ℝ) + 1 / 2) - ((q₀.2 : ℝ) + 1 / 2) = _
        ring
      rwa [e] at i
  have c := Finset.card_le_card sub
  have side : ∀ b : ℤ, (Finset.Icc (b - m) (b + m)).card = (2 * m + 1).toNat := by
    intro b
    rw [Int.card_Icc]
    congr 1
    ring
  rw [Finset.card_product, side, side] at c
  have e : (((2 * m + 1).toNat : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
    have z : (((2 * m + 1).toNat : ℕ) : ℤ) = 2 * m + 1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast z
  have c' : (Q.card : ℝ) ≤ (((2 * m + 1).toNat : ℕ) : ℝ) * (((2 * m + 1).toNat : ℕ) : ℝ) := by
    exact_mod_cast c
  rw [e] at c'
  have le : (m : ℝ) ≤ D := Int.floor_le D
  have m0' : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m0
  rw [sq]
  exact c'.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))

/-- The gap of the window is a power of its radius. -/
lemma gap_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, gap L ≤ C * sa L ^ 35 := by
  set A : ℝ := 400 * 4 ^ 10 with hA
  have A1 : 1 ≤ A := by rw [hA]; norm_num
  refine ⟨(A * 2 ^ 173) ^ 5, by positivity, fun L => ?_⟩
  have w : sa (wide L) ≤ A * 2 ^ 173 * sa L ^ 7 := by
    have e1 : sa (wide L) = A * 2 ^ 173 * (2 ^ L) ^ 7 := by
      rw [sa_eq, ← hA, ← pow_mul, mul_assoc A, ← pow_add]
      unfold wide
      congr 2
      omega
    have l : (2 : ℝ) ^ L ≤ sa L := by
      rw [sa_eq, ← hA]
      exact le_mul_of_one_le_left (by positivity) A1
    rw [e1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l 7) (by positivity)
  have w0 : 0 ≤ sa (wide L) := by linarith [sa_big (wide L)]
  have p := pow_le_pow_left₀ w0 w 5
  rw [mul_pow, ← pow_mul] at p
  have g : gap L ≤ sa (wide L) ^ 5 := by
    unfold gap
    linarith [pow_nonneg w0 5]
  exact g.trans p

/-- There is a scale just above any large radius. -/
lemma exists_scale (L : ℕ) {X : ℝ} (hX : sa L ≤ X) :
    ∃ J : ℕ, L ≤ J ∧ X < sa J ∧ sa J ≤ 2 * X := by
  have ex : ∃ J : ℕ, X < sa J := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt X (one_lt_two (α := ℝ))
    refine ⟨J, hJ.trans_le ?_⟩
    rw [sa_eq]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  classical
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex, ?_⟩
  · refine (Nat.le_find_iff _ _).2 fun n hn => not_lt.2 ?_
    exact (sa_mono hn.le).trans hX
  · have s := Nat.find_spec ex
    rcases h : Nat.find ex with _ | k
    · rw [h] at s
      exact absurd s (not_lt.2 ((sa_mono (Nat.zero_le L)).trans hX))
    · have m := Nat.find_min ex (show k < Nat.find ex by omega)
      rw [not_lt] at m
      have e : sa (k + 1) = 2 * sa k := by
        rw [sa_eq, sa_eq, pow_succ]
        ring
      rw [e]
      linarith

/-- The tolerance of the contacts at the scale `L`. -/
noncomputable def tol (L : ℕ) : ℝ := (sa L ^ 7) ^ 6

/-- **The number of contacts** with values in an interval of length `t` is at most a power of the
radius of the scale and of `t`. -/
theorem count_contacts (μ : ℝ) (μ1 : 1 ≤ μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : Map), M.μ = μ → Connected M → ∀ (S : Sources), S.o₁.re = 0 →
      S.o₂.re = 0 → ∀ (L : ℕ) (Q : Finset (ℤ × ℤ)) (x : ℤ × ℤ → ℂ) (τ t : ℝ), 0 ≤ t →
      (∀ q ∈ Q, Regular M L q ∧ Contact M S (xc q) (sa L ^ 7) (tol L) ∧
        Site M S (xc q) L (tol L) (x q) ∧ pot M S (x q) ∈ Icc τ (τ + t)) →
      (Q.card : ℝ) ≤ C * (sa L ^ 42 + t) ^ 10 := by
  obtain ⟨Cg, Cg0, hg⟩ := gap_le
  set B : ℝ := 1 + μ * (4 + Cg) with hB
  have μ0 : 0 < μ := one_pos.trans_le μ1
  have B1 : 1 ≤ B := by
    have := mul_nonneg μ0.le (show (0 : ℝ) ≤ 4 + Cg by linarith)
    linarith
  set E : ℝ := 2 * (1 + 290 / 100 * B + μ * (B + 16 / 5 * B ^ 5)) + 1 with hE
  have E0 : 0 < E := by
    have : 0 ≤ μ * (B + 16 / 5 * B ^ 5) := mul_nonneg μ0.le (by positivity)
    linarith
  refine ⟨E ^ 2, pow_pos E0 2, ?_⟩
  intro M eμ conn S s1 s2 L Q x τ t t0 hQ
  have a6 := sa_big L
  have a1 : 1 ≤ sa L := by linarith
  set Y : ℝ := sa L ^ 42 + t with hY
  have p7 : sa L ^ 7 ≤ sa L ^ 42 := pow_le_pow_right₀ a1 (by norm_num)
  have p35 : sa L ^ 35 ≤ sa L ^ 42 := pow_le_pow_right₀ a1 (by norm_num)
  have p1 : sa L ≤ sa L ^ 42 := le_self_pow₀ a1 (by norm_num)
  have Y2 : 2 ≤ Y := by linarith
  have Y1 : 1 ≤ Y := by linarith
  have tl : tol L = sa L ^ 42 := by
    unfold tol
    rw [← pow_mul]
  rcases Q.eq_empty_or_nonempty with e | ⟨q₀, hq₀⟩
  · rw [e, Finset.card_empty, Nat.cast_zero]
    positivity
  have gp0 := gap_nonneg L
  have gl : gap L ≤ Cg * Y :=
    (hg L).trans (mul_le_mul_of_nonneg_left (by linarith) Cg0)
  set X : ℝ := B * Y with hX
  have inner : sa L ^ 42 + t + gap L + 2 ≤ (2 + Cg) * Y := by linarith
  have XL : sa L ^ 7 + μ * (sa L ^ 42 + t + gap L + 2) ≤ X := by
    have m := mul_le_mul_of_nonneg_left inner μ0.le
    have k : sa L ^ 7 ≤ Y := by linarith
    have n : 0 ≤ μ * Y := mul_nonneg μ0.le (by linarith)
    have : X = Y + μ * ((2 + Cg) * Y) + 2 * (μ * Y) := by rw [hX, hB]; ring
    linarith
  have aX : sa L ≤ X := by
    have : Y ≤ X := le_mul_of_one_le_left (by linarith) B1
    linarith
  obtain ⟨J, LJ, XJ, JX⟩ := exists_scale L aX
  have a6J := sa_big J
  set D : ℝ := sa L ^ 7 + 145 / 100 * sa J + μ * (t + tol L + gap L + 1 + sa J ^ 5 / 10) with hD
  have D0 : 0 ≤ D := by
    have u : 0 ≤ sa L ^ 7 := pow_nonneg (by linarith) _
    have v : 0 ≤ sa J ^ 5 := pow_nonneg (by linarith) _
    have w : 0 ≤ μ * (t + tol L + gap L + 1 + sa J ^ 5 / 10) :=
      mul_nonneg μ0.le (by rw [tl]; linarith)
    linarith
  have near : ∀ q ∈ Q, dist (xc q) (xc q₀) ≤ D := by
    intro q hq
    obtain ⟨r, c, s, v⟩ := hQ q hq
    obtain ⟨r0, c0, s0, v0⟩ := hQ q₀ hq₀
    obtain ⟨y1, y2, ty⟩ := exists_types c
    obtain ⟨z1, z2, tz⟩ := exists_types c0
    have rJ : ∀ p : ℤ × ℤ, Regular M L p → Regular M J p := fun p h =>
      ⟨h.valid, h.rule, h.general, h.locFin, Explore.reg_mono h.locFin LJ h.reg, h.centre,
        h.price.trans (sa_mono LJ)⟩
    have Δ : |pot M S (x q) - pot M S (x q₀)| ≤ t := by
      rw [abs_le]
      exact ⟨by linarith [v.1, v0.2], by linarith [v.2, v0.1]⟩
    have g0 : 0 ≤ tol L := by rw [tl]; linarith
    have big : sa L ^ 7 + M.μ * (tol L + |pot M S (x q) - pot M S (x q₀)| + gap L + 2) < sa J := by
      have m := mul_le_mul_of_nonneg_left
        (show tol L + |pot M S (x q) - pot M S (x q₀)| + gap L + 2
          ≤ sa L ^ 42 + t + gap L + 2 by rw [tl]; linarith) μ0.le
      rw [eμ]
      linarith
    refine (contacts_close r r0 (rJ q r) (rJ q₀ r0) conn s1 s2 g0 s s0 ty tz big).trans ?_
    rw [eμ, hD]
    have m := mul_le_mul_of_nonneg_left
      (show |pot M S (x q) - pot M S (x q₀)| + tol L + gap L + 1 + sa J ^ 5 / 10
        ≤ t + tol L + gap L + 1 + sa J ^ 5 / 10 by linarith) μ0.le
    linarith
  -- the radius is a power of `Y`
  have Y5 : Y ≤ Y ^ 5 := le_self_pow₀ Y1 (by norm_num)
  have J5 : sa J ^ 5 ≤ 32 * B ^ 5 * Y ^ 5 := by
    have p := pow_le_pow_left₀ (show 0 ≤ sa J by linarith) JX 5
    have e : (2 * X) ^ 5 = 32 * B ^ 5 * Y ^ 5 := by rw [hX]; ring
    linarith
  have DY : D ≤ (1 + 290 / 100 * B + μ * (B + 16 / 5 * B ^ 5)) * Y ^ 5 := by
    have k : sa L ^ 7 ≤ Y ^ 5 := by linarith
    have j1 : 145 / 100 * sa J ≤ 290 / 100 * B * Y ^ 5 := by
      have m := mul_le_mul_of_nonneg_left Y5 (show (0 : ℝ) ≤ B by linarith)
      have e : X = B * Y := hX
      linarith
    have s : t + tol L + gap L + 1 ≤ B * Y ^ 5 := by
      have e1 : t + tol L + gap L + 1 ≤ (2 + Cg) * Y := by rw [tl]; linarith
      have e2 : 2 + Cg ≤ B := by
        have := le_mul_of_one_le_left (show (0 : ℝ) ≤ 4 + Cg by linarith) μ1
        linarith
      exact e1.trans (mul_le_mul e2 Y5 (by linarith) (by linarith))
    have s' : t + tol L + gap L + 1 + sa J ^ 5 / 10 ≤ (B + 16 / 5 * B ^ 5) * Y ^ 5 := by
      have e : (B + 16 / 5 * B ^ 5) * Y ^ 5 = B * Y ^ 5 + 32 * B ^ 5 * Y ^ 5 / 10 := by ring
      linarith
    have m := mul_le_mul_of_nonneg_left s' μ0.le
    have e : (1 + 290 / 100 * B + μ * (B + 16 / 5 * B ^ 5)) * Y ^ 5
        = Y ^ 5 + 290 / 100 * B * Y ^ 5 + μ * ((B + 16 / 5 * B ^ 5) * Y ^ 5) := by ring
    linarith
  have fin : 2 * D + 1 ≤ E * Y ^ 5 := by
    have one : 1 ≤ Y ^ 5 := one_le_pow₀ Y1
    have e : E * Y ^ 5
        = 2 * ((1 + 290 / 100 * B + μ * (B + 16 / 5 * B ^ 5)) * Y ^ 5) + Y ^ 5 := by
      rw [hE]
      ring
    linarith
  refine (card_cells D0 near).trans ?_
  have p := pow_le_pow_left₀ (show 0 ≤ 2 * D + 1 by linarith) fin 2
  have e : (E * Y ^ 5) ^ 2 = E ^ 2 * Y ^ 10 := by ring
  rwa [e] at p

end Ch3
end ProximityRoutesKPZ
