/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Frame.ByStart

/-!
# The squeeze start by start, at several times

`StartByStart` compares the rule with window moves and the exclusion process at one time.  Here the
functions `F₁, ..., Fₙ` are read at the beginnings of `n` intervals of time and `G` at the end.  On
each interval the rule is exchanged for the exclusion process; the function that follows is
increasing, so `StartByStart` applies to it.  What went before does no harm: the square of a mean
is at most the mean of the square, and a growth rule only multiplies the weights.

* `apart`: how far two rules are apart along a list, summed over its end pieces.
* `SeveralTimes`, `severalTimes_of`: with window moves and without, the means are close from most
  starts, if this is so for two exclusion processes with different asymmetries. -/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace FiniteRangeExclusion.Growth

/-! ### Means of differences and of squares -/

section Means

variable {Ω I : Type*} [Fintype I] {R : Rings Ω I} {t : ℝ} {f g : Ω → ℝ}

theorem semi_sub_semi (hf : R.Tame f) (hg : R.Tame g) (t : ℝ) (x : Ω) :
    R.semi t f x - R.semi t g x = R.semi t (fun y ↦ f y - g y) x := by
  have h := ((hf.summable t x).hasSum.sub (hg.summable t x).hasSum).tsum_eq
  refine h.symm.trans (tsum_congr fun l ↦ ?_)
  ring

/-- The square of the mean is at most the mean of the square. -/
theorem sq_semi_le (hR : R.Nonneg) (ht : 0 ≤ t) {M : ℝ} (hf : ∀ y, |f y| ≤ M) (x : Ω) :
    R.semi t f x ^ 2 ≤ R.semi t (fun y ↦ f y ^ 2) x := by
  obtain ⟨z, hz⟩ : ∃ z, z = R.semi t f x := ⟨_, rfl⟩
  have tf : R.Tame f := Rings.tame_of_bounded hf
  have t2 : R.Tame fun y ↦ f y ^ 2 := Rings.tame_of_bounded (M := M ^ 2) fun y ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf y) 2
  have h1 := Rings.semi_le_semi hR ht (tf.affine (-z ^ 2) (2 * z)) t2
    (fun y ↦ show -z ^ 2 + 2 * z * f y ≤ f y ^ 2 by linarith [sq_nonneg (f y - z)]) x
  rw [Rings.semi_affine tf, ← hz] at h1
  rw [← hz]
  linarith

/-- The absolute value of the mean is at most the mean of the absolute value. -/
theorem abs_semi_le_semi_abs (hR : R.Nonneg) (ht : 0 ≤ t) {M : ℝ} (hf : ∀ y, |f y| ≤ M) (x : Ω) :
    |R.semi t f x| ≤ R.semi t (fun y ↦ |f y|) x := by
  have tf : R.Tame f := Rings.tame_of_bounded hf
  have ta : R.Tame fun y ↦ |f y| := Rings.tame_of_bounded (M := M) fun y ↦ by
    rw [abs_abs]
    exact hf y
  refine abs_le.2 ⟨?_, Rings.semi_le_semi hR ht tf ta (fun y ↦ le_abs_self _) x⟩
  have h1 := Rings.semi_le_semi hR ht (ta.affine 0 (-1)) tf
    (fun y ↦ show 0 + -1 * |f y| ≤ f y by linarith [neg_abs_le (f y)]) x
  rw [Rings.semi_affine ta] at h1
  linarith

end Means

/-! ### Sums over all starts -/

section Sums

variable {N m : ℕ} {a b c k s t : ℝ}

theorem abs_sub_le_one {X Y : Front → ℝ} (hX : Corner.InUnit X) (hY : Corner.InUnit Y)
    (h : Front) : |X h - Y h| ≤ 1 :=
  abs_le.2 ⟨by linarith [(hX h).1, (hY h).2], by linarith [(hX h).2, (hY h).1]⟩

theorem summable_sq_sub {X Y : Front → ℝ} (hX : Corner.InUnit X) (hY : Corner.InUnit Y)
    (h : Summable fun h ↦ boxWeight N a b h * |X h - Y h|) :
    Summable fun h ↦ boxWeight N a b h * (X h - Y h) ^ 2 := by
  have hw : ∀ h, 0 ≤ boxWeight N a b h := Corner.boxWeight_nonneg N a b
  refine Summable.of_nonneg_of_le (fun g ↦ mul_nonneg (hw g) (sq_nonneg _)) (fun g ↦ ?_) h
  refine mul_le_mul_of_nonneg_left ?_ (hw g)
  calc (X g - Y g) ^ 2 = |X g - Y g| * |X g - Y g| := by rw [← pow_two, sq_abs]
    _ ≤ |X g - Y g| * 1 := mul_le_mul_of_nonneg_left (abs_sub_le_one hX hY g) (abs_nonneg _)
    _ = |X g - Y g| := mul_one _

theorem exp_split (a b s t : ℝ) : Real.exp (cornerRate a b * s) * Real.exp (cornerRate a b * t) =
    Real.exp (cornerRate a b * (s + t)) := by
  rw [← Real.exp_add, mul_add]

/-- **One interval, squares.**  `Y` and `X` are what follows, for the exclusion process and for the
rule with window moves; `F` is read at the beginning. -/
theorem step_sq (hA : AdjointRule) (hN : 0 < N) (hc : 0 ≤ c) (hk : 0 ≤ k) (ht : 0 ≤ t) (s : ℝ)
    {F X Y V : Front → ℝ} (hF : Corner.InUnit F) (hX : Corner.InUnit X) (hY : Corner.InUnit Y)
    (h1 : Summable fun h ↦ boxWeight N a b h * |Y h - X h|)
    (h2 : Summable fun h ↦ boxWeight N a b h * (V h - (grow N m a b c k).semi t Y h) ^ 2) :
    Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h *
        (F h * V h - F h * (grow N m a b c k).semi t X h) ^ 2 ≤
      2 * (Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h *
        (F h * (V h - (grow N m a b c k).semi t Y h) ^ 2)) +
      2 * (Real.exp (cornerRate a b * (s + t)) *
        ∑' h, boxWeight N a b h * (Y h - X h) ^ 2) := by
  have hw : ∀ h, 0 ≤ boxWeight N a b h := Corner.boxWeight_nonneg N a b
  have hR : (grow N m a b c k).Nonneg := boxRule_nonneg (add_nonneg zero_le_one hc) hc hk
  have h2' : Summable fun h ↦ boxWeight N a b h *
      (F h * (V h - (grow N m a b c k).semi t Y h) ^ 2) :=
    Summable.of_nonneg_of_le (fun h ↦ mul_nonneg (hw h) (mul_nonneg (hF h).1 (sq_nonneg _)))
      (fun h ↦ mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (hF h).2) (hw h)) h2
  have h3 := hasSum_semi_of_nonneg (m := m) (k := k) hA hN hc hk ht
    (H := fun h ↦ (Y h - X h) ^ 2) (fun h ↦ ⟨sq_nonneg _, by
      have i := pow_le_one₀ (n := 2) (abs_nonneg _) (abs_sub_le_one hY hX h)
      rwa [sq_abs] at i⟩) (summable_sq_sub hY hX h1)
  have h4 := (h2'.hasSum.mul_left 2).add (h3.mul_left 2)
  have h5 : ∀ h, boxWeight N a b h * (F h * V h - F h * (grow N m a b c k).semi t X h) ^ 2 ≤
      2 * (boxWeight N a b h * (F h * (V h - (grow N m a b c k).semi t Y h) ^ 2)) +
        2 * (boxWeight N a b h * (grow N m a b c k).semi t (fun h ↦ (Y h - X h) ^ 2) h) := by
    intro h
    obtain ⟨y, hy⟩ : ∃ y, y = (grow N m a b c k).semi t Y h := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x, x = (grow N m a b c k).semi t X h := ⟨_, rfl⟩
    have i1 : (y - x) ^ 2 ≤ (grow N m a b c k).semi t (fun h ↦ (Y h - X h) ^ 2) h := by
      rw [hy, hx, semi_sub_semi (R := grow N m a b c k) hY.tame hX.tame]
      exact sq_semi_le hR ht (abs_sub_le_one hY hX) h
    have i2 : F h ^ 2 ≤ F h := pow_le_of_le_one (hF h).1 (hF h).2 two_ne_zero
    have i3 : (V h - x) ^ 2 ≤ 2 * (V h - y) ^ 2 + 2 * (y - x) ^ 2 := by
      linarith [sq_nonneg (V h - y - (y - x))]
    have i4 : (F h * V h - F h * x) ^ 2 ≤ 2 * (F h * (V h - y) ^ 2) + 2 * (y - x) ^ 2 :=
      calc (F h * V h - F h * x) ^ 2 = F h ^ 2 * (V h - x) ^ 2 := by ring
        _ ≤ F h ^ 2 * (2 * (V h - y) ^ 2 + 2 * (y - x) ^ 2) :=
            mul_le_mul_of_nonneg_left i3 (sq_nonneg _)
        _ = F h ^ 2 * (2 * (V h - y) ^ 2) + F h ^ 2 * (2 * (y - x) ^ 2) := mul_add _ _ _
        _ ≤ F h * (2 * (V h - y) ^ 2) + 1 * (2 * (y - x) ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_right i2 (by positivity))
              (mul_le_mul_of_nonneg_right (i2.trans (hF h).2) (by positivity))
        _ = 2 * (F h * (V h - y) ^ 2) + 2 * (y - x) ^ 2 := by ring
    rw [← hx, ← hy]
    calc boxWeight N a b h * (F h * V h - F h * x) ^ 2
        ≤ boxWeight N a b h * (2 * (F h * (V h - y) ^ 2) +
            2 * (grow N m a b c k).semi t (fun h ↦ (Y h - X h) ^ 2) h) :=
          mul_le_mul_of_nonneg_left (by linarith) (hw h)
      _ = _ := by ring
  have h6 : Summable fun h ↦ boxWeight N a b h *
      (F h * V h - F h * (grow N m a b c k).semi t X h) ^ 2 :=
    Summable.of_nonneg_of_le (fun h ↦ mul_nonneg (hw h) (sq_nonneg _)) h5 h4.summable
  have h7 := mul_le_mul_of_nonneg_left (hasSum_le h5 h6.hasSum h4)
    (Real.exp_pos (cornerRate a b * s)).le
  refine h7.trans (le_of_eq ?_)
  rw [← exp_split]
  ring

/-- **One interval, absolute values.**  `Y` and `Y'` are what follows, for two processes. -/
theorem step_abs (hA : AdjointRule) (hN : 0 < N) (hc : 0 ≤ c) (hk : 0 ≤ k) (ht : 0 ≤ t) (s : ℝ)
    {F Y Y' V : Front → ℝ} (hF : Corner.InUnit F) (hY : Corner.InUnit Y) (hY' : Corner.InUnit Y')
    (h1 : Summable fun h ↦ boxWeight N a b h * |Y h - Y' h|)
    (h2 : Summable fun h ↦ boxWeight N a b h * (F h * |V h - (grow N m a b c k).semi t Y' h|)) :
    Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h *
        (F h * |V h - (grow N m a b c k).semi t Y h|) ≤
      Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h *
        (F h * |V h - (grow N m a b c k).semi t Y' h|) +
      Real.exp (cornerRate a b * (s + t)) * ∑' h, boxWeight N a b h * |Y h - Y' h| := by
  have hw : ∀ h, 0 ≤ boxWeight N a b h := Corner.boxWeight_nonneg N a b
  have hR : (grow N m a b c k).Nonneg := boxRule_nonneg (add_nonneg zero_le_one hc) hc hk
  have h3 := hasSum_semi_of_nonneg (m := m) (k := k) hA hN hc hk ht
    (H := fun h ↦ |Y h - Y' h|) (fun h ↦ ⟨abs_nonneg _, abs_sub_le_one hY hY' h⟩) h1
  have h4 := h2.hasSum.add h3
  have h5 : ∀ h, boxWeight N a b h * (F h * |V h - (grow N m a b c k).semi t Y h|) ≤
      boxWeight N a b h * (F h * |V h - (grow N m a b c k).semi t Y' h|) +
        boxWeight N a b h * (grow N m a b c k).semi t (fun h ↦ |Y h - Y' h|) h := by
    intro h
    have i1 : |(grow N m a b c k).semi t Y h - (grow N m a b c k).semi t Y' h| ≤
        (grow N m a b c k).semi t (fun h ↦ |Y h - Y' h|) h := by
      rw [semi_sub_semi (R := grow N m a b c k) hY.tame hY'.tame]
      exact abs_semi_le_semi_abs hR ht (abs_sub_le_one hY hY') h
    have i2 := abs_sub_le (V h) ((grow N m a b c k).semi t Y' h) ((grow N m a b c k).semi t Y h)
    rw [abs_sub_comm ((grow N m a b c k).semi t Y' h)] at i2
    have i3 := mul_le_mul_of_nonneg_left i2 (hF h).1
    have i4 := mul_le_of_le_one_left (abs_nonneg ((grow N m a b c k).semi t Y h -
      (grow N m a b c k).semi t Y' h)) (hF h).2
    rw [mul_add] at i3
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (hw h)
  have h6 : Summable fun h ↦ boxWeight N a b h *
      (F h * |V h - (grow N m a b c k).semi t Y h|) :=
    Summable.of_nonneg_of_le
      (fun h ↦ mul_nonneg (hw h) (mul_nonneg (hF h).1 (abs_nonneg _))) h5 h4.summable
  have h7 := mul_le_mul_of_nonneg_left (hasSum_le h5 h6.hasSum h4)
    (Real.exp_pos (cornerRate a b * s)).le
  refine h7.trans (le_of_eq ?_)
  rw [← exp_split]
  ring

end Sums

/-! ### Along the list -/

/-- How far two rules are apart along a list of functions and times: the sum over the end pieces of
the list of the integral of `F * |difference of the means|`, where `F` is the function at the
beginning of the end piece, each with the growth of the weights up to its time. -/
noncomputable def apart (N : ℕ) (a b : ℝ) {I : Type*} [Fintype I] (R R' : Rings Front I)
    (G : Front → ℝ) : ℝ → List ((Front → ℝ) × ℝ) → ℝ
  | _, [] => 0
  | s, (F, t) :: l => Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h *
      (F h * |R.semi t (chain R l G) h - R'.semi t (chain R' l G) h|) + apart N a b R R' G (s + t) l

/-- **Start by start, at several times.**  The means of `F₁ (start) * F₂ (after t₁) * ⋯ * G (at the
end)` under the rule with window moves and under the exclusion process differ, in the square mean
over all starts, by at most a constant times the distance of two exclusion processes, up to a small
multiple of the mass of `G` at the end.  All functions go to `0` on the side where the weight of the
starts grows: for `b < a` they increase, for `a < b` they decrease. -/
def SeveralTimes : Prop :=
  ∀ (m n : ℕ) (c k ε : ℝ), 0 ≤ c → 0 ≤ k → 0 < ε → ∃ c' : ℝ, c ≤ c' ∧
    ∀ t₀ D η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (a b M : ℝ) (l : List ((Front → ℝ) × ℝ))
      (G : Front → ℝ), |a| ≤ 1 / 4 → |b| ≤ 1 / 4 → 0 ≤ M → l.length ≤ n →
      (∀ p ∈ l, 1 ≤ p.2 ∧ p.2 ≤ t₀ ∧ Cut D a b p.1) → Cut D a b G →
      ∑' h, ENNReal.ofReal (boxWeight N a b h * G h) ≤ ENNReal.ofReal M →
      ∑' h, boxWeight N a b h *
          (chain (grow N m a b c 0) l G h - chain (grow N m a b c k) l G h) ^ 2 ≤
        4 ^ n * apart N a b (grow N m a b c 0) (grow N m a b c' 0) G 0 l +
          ε * (Real.exp (cornerRate a b * (l.map Prod.snd).sum) * M) + η

theorem apart_nonneg (N : ℕ) (a b : ℝ) {I : Type*} [Fintype I] (R R' : Rings Front I)
    (G : Front → ℝ) : ∀ (l : List ((Front → ℝ) × ℝ)) (s : ℝ),
      (∀ p ∈ l, Corner.InUnit p.1) → 0 ≤ apart N a b R R' G s l
  | [], _, _ => le_rfl
  | (_, _) :: l, _, h => add_nonneg (mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun g ↦
      mul_nonneg (Corner.boxWeight_nonneg N a b g)
        (mul_nonneg (h _ List.mem_cons_self g).1 (abs_nonneg _))))
      (apart_nonneg N a b R R' G l _ fun p hp ↦ h p (List.mem_cons_of_mem _ hp))

theorem chain_inUnit {I : Type*} [Fintype I] {R : Rings Front I} (hR : R.Nonneg) {G : Front → ℝ}
    (hG : Corner.InUnit G) : ∀ l : List ((Front → ℝ) × ℝ),
      (∀ p ∈ l, 0 ≤ p.2 ∧ Corner.InUnit p.1) → Corner.InUnit (chain R l G)
  | [], _ => hG
  | (_, _) :: l, h => (h _ List.mem_cons_self).2.mul
      ((chain_inUnit hR hG l fun p hp ↦ h p (List.mem_cons_of_mem _ hp)).semi hR
        (h _ List.mem_cons_self).1)

/-- The mass of the function at the beginning is at most that of `G` at the end, with the growth of
the weights in between. -/
theorem mass_chain (hA : AdjointRule) {N m : ℕ} {a b c k : ℝ} (hN : 0 < N) (hc : 0 ≤ c)
    (hk : 0 ≤ k) {G : Front → ℝ} (hG : Corner.InUnit G) : ∀ l : List ((Front → ℝ) × ℝ),
      (∀ p ∈ l, 0 ≤ p.2 ∧ Corner.InUnit p.1) →
      boxMass N a b (chain (grow N m a b c k) l G) ≤
        ENNReal.ofReal (Real.exp (cornerRate a b * (l.map Prod.snd).sum)) * boxMass N a b G
  | [], _ => by
    have e : boxMass N a b G = ENNReal.ofReal (Real.exp (cornerRate a b *
        (([] : List ((Front → ℝ) × ℝ)).map Prod.snd).sum)) * boxMass N a b G := by
      rw [List.map_nil, List.sum_nil, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    exact le_of_eq e
  | (F, t) :: l, h => by
    obtain ⟨ht, hF⟩ := h (F, t) List.mem_cons_self
    have hl : ∀ p ∈ l, 0 ≤ p.2 ∧ Corner.InUnit p.1 := fun p hp ↦ h p (List.mem_cons_of_mem _ hp)
    have hc1 : 0 ≤ 1 + c := add_nonneg zero_le_one hc
    have hR : (grow N m a b c k).Nonneg := boxRule_nonneg hc1 hc hk
    have u := chain_inUnit hR hG l hl
    have e1 : (1 + c - c) * cornerRate a b * t = cornerRate a b * t := by ring
    have e2 : (((F, t) :: l).map Prod.snd).sum = t + (l.map Prod.snd).sum := by
      rw [List.map_cons, List.sum_cons]
    have h1 : boxMass N a b (chain (grow N m a b c k) ((F, t) :: l) G) ≤
        boxMass N a b ((grow N m a b c k).semi t (chain (grow N m a b c k) l G)) :=
      Corner.boxMass_mono fun g ↦ mul_le_of_le_one_left (u.semi hR ht g).1 (hF g).2
    have h2 := Corner.mass_semi_le hA (N := N) (m := m) (a := a) (b := b) hN hc1 hc hk ht u
    rw [e1] at h2
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ ENNReal.ofReal (Real.exp (cornerRate a b * t)) *
          (ENNReal.ofReal (Real.exp (cornerRate a b * (l.map Prod.snd).sum)) * boxMass N a b G) :=
        mul_le_mul' le_rfl (mass_chain hA hN hc hk hG l hl)
      _ = _ := by
        rw [e2, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]

/-- The functions that occur along a list are cut off in the same way, uniformly in the box. -/
theorem chain_cut (hK : KeepsRising) (m : ℕ) (r D t₀ : ℝ) : ∀ n : ℕ, ∃ D' : ℝ, D ≤ D' ∧
    ∀ (N : ℕ) (a b c k : ℝ) (l : List ((Front → ℝ) × ℝ)) (G : Front → ℝ), |a| ≤ 1 → |b| ≤ 1 →
      0 ≤ c → 1 + c ≤ r → 0 ≤ k → k ≤ r → l.length ≤ n →
      (∀ p ∈ l, 1 ≤ p.2 ∧ p.2 ≤ t₀ ∧ Cut D a b p.1) → Cut D a b G →
      Cut D' a b (chain (grow N m a b c k) l G)
  | 0 => ⟨D, le_rfl, fun N a b c k l G _ _ _ _ _ _ hl _ hG ↦ by
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)]
      exact hG⟩
  | n + 1 => by
    obtain ⟨D₁, h1, h2⟩ := chain_cut hK m r D t₀ n
    obtain ⟨D₂, h3, h4⟩ := cut_semi hK m r D₁ t₀
    have h5 : D₂ ≤ 2 * |D₂| := by linarith [le_abs_self D₂, abs_nonneg D₂]
    refine ⟨2 * |D₂|, (h1.trans h3).trans h5, ?_⟩
    intro N a b c k l G ha hb hc hcr hk hkr hl hp hG
    rcases l with _ | ⟨⟨F, t⟩, l⟩
    · exact hG.weaken ((h1.trans h3).trans h5)
    · obtain ⟨ht1, htt, hF⟩ := hp (F, t) List.mem_cons_self
      exact (hF.weaken (h1.trans h3)).mul (h4 N a b c k t _ ha hb hc hcr hk hkr
        (zero_le_one.trans ht1) htt (h2 N a b c k l G ha hb hc hcr hk hkr
          (Nat.le_of_succ_le_succ hl) (fun p hp' ↦ hp p (List.mem_cons_of_mem _ hp')) hG))

/-- The difference of two functions that are cut off is summable over all starts. -/
theorem Cut.summable_abs_sub (hC : Converges) {N : ℕ} {a b D D' : ℝ} (hab : |a - b| ≤ 1 / 2)
    {X Y : Front → ℝ} (hX : Cut D a b X) (hY : Cut D' a b Y) :
    Summable fun h ↦ boxWeight N a b h * |X h - Y h| := by
  rcases hX with ⟨h1, hX⟩ | ⟨h1, hX⟩ <;> rcases hY with ⟨h2, hY⟩ | ⟨h2, hY⟩
  · exact Growth.summable_abs_sub hC hab hX hY
  · exact absurd h1 (lt_asymm h2)
  · exact absurd h1 (lt_asymm h2)
  · refine (Growth.summable_abs_sub (N := N) hC hab hY hX).congr fun h ↦ ?_
    rw [sub_sub_sub_cancel_left]

/-- **Start by start at several times**, from the case of one time. -/
theorem severalTimes_of (hK : KeepsRising) (hC : Converges) (hA : AdjointRule)
    (hS : StartByStart) : SeveralTimes := by
  intro m n c k ε hc hk hε
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  obtain ⟨c', hcc, h1⟩ := hS m c k (ε / 4 ^ n) hc hk (by positivity)
  have hc0 : 0 ≤ c' := hc.trans hcc
  refine ⟨c', hcc, fun t₀ D η hη ↦ ?_⟩
  obtain ⟨D₁, hD, h2⟩ := chain_cut hK m (1 + c' + k) D t₀ n
  obtain ⟨D₂, _, h3⟩ := cut_semi hK m (1 + c' + k) D₁ t₀
  obtain ⟨N₁, h5⟩ := h1 t₀ D₁ (η / (4 ^ n * Real.exp (n * |t₀|))) (by positivity)
  refine ⟨max N₁ 1, fun N hN a b M l G ha hb hM hln hl hG hmass ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN0 : 0 < N := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hN)
  have ha1 : |a| ≤ 1 := ha.trans (by norm_num)
  have hb1 : |b| ≤ 1 := hb.trans (by norm_num)
  have hab : |a - b| ≤ 1 / 2 := by
    have i1 := abs_le.1 ha
    have i2 := abs_le.1 hb
    exact abs_le.2 ⟨by linarith [i1.1, i2.2], by linarith [i1.2, i2.1]⟩
  have hrate : |cornerRate a b| ≤ 1 := by
    have i1 := Real.abs_tanh_lt_one a
    have i2 := Real.abs_tanh_lt_one b
    rw [abs_lt] at i1 i2
    rw [cornerRate]
    exact abs_le.2 ⟨by linarith [i1.1, i2.2], by linarith [i1.2, i2.1]⟩
  have hw : ∀ h, 0 ≤ boxWeight N a b h := Corner.boxWeight_nonneg N a b
  -- the error of one interval
  obtain ⟨S, hS'⟩ : ∃ S, S = (l.map Prod.snd).sum := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = ε / 4 ^ n * (Real.exp (cornerRate a b * S) * M) +
    η / (4 ^ n * Real.exp (n * |t₀|)) * Real.exp (n * |t₀|) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    positivity
  have key : ∀ (l : List ((Front → ℝ) × ℝ)) (s : ℝ), 0 ≤ s → l.length ≤ n →
      s + l.length * |t₀| ≤ n * |t₀| → s + (l.map Prod.snd).sum = S →
      (∀ p ∈ l, 1 ≤ p.2 ∧ p.2 ≤ t₀ ∧ Cut D a b p.1) →
      Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h *
          (chain (grow N m a b c 0) l G h - chain (grow N m a b c k) l G h) ^ 2 ≤
        4 ^ l.length * (apart N a b (grow N m a b c 0) (grow N m a b c' 0) G s l + E) ∧
      Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h *
          |chain (grow N m a b c 0) l G h - chain (grow N m a b c' 0) l G h| ≤
        apart N a b (grow N m a b c 0) (grow N m a b c' 0) G s l := by
    intro l
    induction l with
    | nil =>
      intro s _ _ _ _ _
      constructor
      · have e : ∀ h, boxWeight N a b h * (G h - G h) ^ 2 = 0 := fun h ↦ by ring
        change Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h * (G h - G h) ^ 2 ≤
          4 ^ 0 * (0 + E)
        rw [tsum_congr e, tsum_zero, mul_zero, pow_zero, one_mul, zero_add]
        exact hE0
      · have e : ∀ h, boxWeight N a b h * |G h - G h| = 0 := fun h ↦ by
          rw [sub_self, abs_zero, mul_zero]
        change Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h * |G h - G h| ≤ 0
        rw [tsum_congr e, tsum_zero, mul_zero]
    | cons p l ih =>
      obtain ⟨F, t⟩ := p
      intro s hs hlen hsum htot hp
      obtain ⟨ht1, htt, hF⟩ := hp (F, t) List.mem_cons_self
      have ht0 : 0 ≤ t := zero_le_one.trans ht1
      have hp' : ∀ p ∈ l, 1 ≤ p.2 ∧ p.2 ≤ t₀ ∧ Cut D a b p.1 := fun p hp1 ↦
        hp p (List.mem_cons_of_mem _ hp1)
      have hlen' : l.length ≤ n := (Nat.le_succ _).trans hlen
      have hsum' : s + t + l.length * |t₀| ≤ n * |t₀| := by
        have i1 : (((F, t) :: l).length : ℝ) = l.length + 1 := by
          rw [List.length_cons, Nat.cast_add_one]
        rw [i1, add_mul, one_mul] at hsum
        linarith [le_abs_self t₀]
      have htot' : s + t + (l.map Prod.snd).sum = S := by
        rw [List.map_cons, List.sum_cons] at htot
        rw [add_assoc]
        exact htot
      obtain ⟨ih1, ih2⟩ := ih (s + t) (add_nonneg hs ht0) hlen' hsum' htot' hp'
      -- what follows this interval, for the three rules
      obtain ⟨X, hX⟩ : ∃ X, X = chain (grow N m a b c k) l G := ⟨_, rfl⟩
      obtain ⟨Y, hY⟩ : ∃ Y, Y = chain (grow N m a b c 0) l G := ⟨_, rfl⟩
      obtain ⟨Y', hY'⟩ : ∃ Y', Y' = chain (grow N m a b c' 0) l G := ⟨_, rfl⟩
      have rX : Cut D₁ a b X := by
        rw [hX]
        exact h2 N a b c k l G ha1 hb1 hc (by linarith) hk (by linarith) hlen' hp' hG
      have rY : Cut D₁ a b Y := by
        rw [hY]
        exact h2 N a b c 0 l G ha1 hb1 hc (by linarith) le_rfl (by linarith) hlen' hp' hG
      have rY' : Cut D₁ a b Y' := by
        rw [hY']
        exact h2 N a b c' 0 l G ha1 hb1 hc0 (by linarith) le_rfl (by linarith) hlen' hp' hG
      have rV : ∀ {γ κ : ℝ} {Z : Front → ℝ}, 0 ≤ γ → γ ≤ c' → 0 ≤ κ → κ ≤ k → Cut D₁ a b Z →
          Cut D₂ a b ((grow N m a b γ κ).semi t Z) := fun {γ κ Z} i1 i2 i3 i4 hZ ↦
        h3 N a b γ κ t Z ha1 hb1 i1 (by linarith) i3 (by linarith) ht0 htt hZ
      -- the mass of what follows
      have mass : boxMass N a b Y ≤
          ENNReal.ofReal (Real.exp (cornerRate a b * (l.map Prod.snd).sum) * M) := by
        rw [hY, ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact (mass_chain hA hN0 hc le_rfl hG.inUnit l fun p hp1 ↦
          ⟨zero_le_one.trans (hp' p hp1).1, (hp' p hp1).2.2.inUnit⟩).trans
            (mul_le_mul' le_rfl hmass)
      have one := h5 N hN1 a b t (Real.exp (cornerRate a b * (l.map Prod.snd).sum) * M) F Y ha hb
        ht1 htt (by positivity) (hF.weaken hD) rY mass
      have one' := mul_le_mul_of_nonneg_left one (Real.exp_pos (cornerRate a b * s)).le
      have price : Real.exp (cornerRate a b * s) * (ε / 4 ^ n * (Real.exp (cornerRate a b * t) *
            (Real.exp (cornerRate a b * (l.map Prod.snd).sum) * M)) +
          η / (4 ^ n * Real.exp (n * |t₀|))) ≤ E := by
        have i1 : Real.exp (cornerRate a b * s) * Real.exp (cornerRate a b * t) *
            Real.exp (cornerRate a b * (l.map Prod.snd).sum) = Real.exp (cornerRate a b * S) := by
          rw [exp_split, exp_split, htot']
        have i2 : Real.exp (cornerRate a b * s) ≤ Real.exp (n * |t₀|) := by
          refine Real.exp_le_exp.2 ?_
          have i3 : cornerRate a b * s ≤ 1 * s :=
            mul_le_mul_of_nonneg_right ((le_abs_self _).trans hrate) hs
          have i4 : 0 ≤ (((F, t) :: l).length : ℝ) * |t₀| := by positivity
          linarith
        have i5 : 0 ≤ η / (4 ^ n * Real.exp (n * |t₀|)) := by positivity
        calc _ = ε / 4 ^ n * (Real.exp (cornerRate a b * s) * Real.exp (cornerRate a b * t) *
                Real.exp (cornerRate a b * (l.map Prod.snd).sum) * M) +
              η / (4 ^ n * Real.exp (n * |t₀|)) * Real.exp (cornerRate a b * s) := by ring
          _ ≤ E := by
            rw [i1, hE]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left i2 i5)
      have uF := hF.inUnit
      have sY' : Summable fun h ↦ boxWeight N a b h * (F h *
          |(grow N m a b c 0).semi t Y h - (grow N m a b c' 0).semi t Y' h|) :=
        Summable.of_nonneg_of_le
          (fun h ↦ mul_nonneg (hw h) (mul_nonneg (uF h).1 (abs_nonneg _)))
          (fun h ↦ mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (abs_nonneg _) (uF h).2) (hw h))
          (Cut.summable_abs_sub hC hab (rV hc hcc le_rfl hk rY) (rV hc0 le_rfl le_rfl hk rY'))
      have sq := step_sq (m := m) (k := k) hA hN0 hc hk ht0 s (V := (grow N m a b c 0).semi t Y)
        uF rX.inUnit rY.inUnit (Cut.summable_abs_sub hC hab rY rX)
        (summable_sq_sub (rV hc hcc le_rfl hk rY).inUnit (rV hc hcc hk le_rfl rY).inUnit
          (Cut.summable_abs_sub hC hab (rV hc hcc le_rfl hk rY) (rV hc hcc hk le_rfl rY)))
      have ab := step_abs (m := m) (k := 0) hA hN0 hc0 le_rfl ht0 s
        (V := (grow N m a b c 0).semi t Y) uF rY.inUnit rY'.inUnit
        (Cut.summable_abs_sub hC hab rY rY') sY'
      have a0 := apart_nonneg N a b (grow N m a b c 0) (grow N m a b c' 0) G l (s + t)
        fun p hp1 ↦ (hp' p hp1).2.2.inUnit
      have g0 : 0 ≤ Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h * (F h *
          |(grow N m a b c 0).semi t Y h - (grow N m a b c' 0).semi t Y' h|) :=
        mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun h ↦
          mul_nonneg (hw h) (mul_nonneg (uF h).1 (abs_nonneg _)))
      rw [← hX, ← hY] at ih1
      rw [← hY, ← hY'] at ih2
      have p1 : (1 : ℝ) ≤ 4 ^ l.length := one_le_pow₀ (by norm_num)
      constructor
      · change Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h *
            (F h * (grow N m a b c 0).semi t (chain (grow N m a b c 0) l G) h -
              F h * (grow N m a b c k).semi t (chain (grow N m a b c k) l G) h) ^ 2 ≤
          4 ^ (l.length + 1) * (Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h * (F h *
            |(grow N m a b c 0).semi t (chain (grow N m a b c 0) l G) h -
              (grow N m a b c' 0).semi t (chain (grow N m a b c' 0) l G) h|) +
            apart N a b (grow N m a b c 0) (grow N m a b c' 0) G (s + t) l + E)
        rw [← hX, ← hY, ← hY', pow_succ]
        linarith [mul_nonneg (sub_nonneg.2 p1) g0, mul_nonneg (sub_nonneg.2 p1) a0,
          mul_nonneg (sub_nonneg.2 p1) hE0]
      · change Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h *
            |F h * (grow N m a b c 0).semi t (chain (grow N m a b c 0) l G) h -
              F h * (grow N m a b c' 0).semi t (chain (grow N m a b c' 0) l G) h| ≤
          Real.exp (cornerRate a b * s) * ∑' h, boxWeight N a b h * (F h *
            |(grow N m a b c 0).semi t (chain (grow N m a b c 0) l G) h -
              (grow N m a b c' 0).semi t (chain (grow N m a b c' 0) l G) h|) +
            apart N a b (grow N m a b c 0) (grow N m a b c' 0) G (s + t) l
        rw [← hY, ← hY']
        refine le_add_of_le_of_nonneg (le_of_eq ?_) a0
        congr 1
        refine tsum_congr fun h ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (uF h).1]
  have first := (key l 0 le_rfl hln (by
    rw [zero_add]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hln) (abs_nonneg _))
    (by rw [zero_add, hS']) hl).1
  rw [mul_zero, Real.exp_zero, one_mul] at first
  have a0 := apart_nonneg N a b (grow N m a b c 0) (grow N m a b c' 0) G l 0
    fun p hp ↦ (hl p hp).2.2.inUnit
  have p1 : (4 : ℝ) ^ l.length ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hln
  have eE : 4 ^ n * E = ε * (Real.exp (cornerRate a b * S) * M) + η := by
    have i2 : (4 : ℝ) ^ n * Real.exp (n * |t₀|) ≠ 0 := (mul_pos h4 (Real.exp_pos _)).ne'
    calc 4 ^ n * E = ε / 4 ^ n * 4 ^ n * (Real.exp (cornerRate a b * S) * M) +
          η / (4 ^ n * Real.exp (n * |t₀|)) * (4 ^ n * Real.exp (n * |t₀|)) := by
            rw [hE]
            ring
      _ = _ := by rw [div_mul_cancel₀ _ h4.ne', div_mul_cancel₀ _ i2]
  rw [← hS']
  calc _ ≤ _ := first
    _ ≤ 4 ^ n * (apart N a b (grow N m a b c 0) (grow N m a b c' 0) G 0 l + E) :=
        mul_le_mul_of_nonneg_right p1 (add_nonneg a0 hE0)
    _ = _ := by rw [mul_add, eE, add_assoc]

end FiniteRangeExclusion.Growth
