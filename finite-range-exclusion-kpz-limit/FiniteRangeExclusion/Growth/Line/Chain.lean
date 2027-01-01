/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Frame.Defs
public import FiniteRangeExclusion.Growth.Line.Continuation
public import FiniteRangeExclusion.Growth.Rings.Order

/-!
# Several times in a box: the derivative in the last interval of time

`chain R l G` is the mean of a product of functions at several times.  Here it is a function of the
length `t` of the last interval, and `G` is the function at the end.

* `chain_append`, `chain_append_zero`: the last interval, and what is left of it for `t = 0`.
* `abs_chain_le`, `chain_comb`: `chain R l` is a bounded linear map.
* `hasDerivWithinAt_chain`: the derivative in `t` puts the generator before `G`.
-/

@[expose] public section

set_option autoImplicit false

open Set

namespace FiniteRangeExclusion.Growth.Line

variable {I : Type*} [Fintype I] {R : Rings Front I}

theorem gen_bounded (R : Rings Front I) {F : Front → ℝ} {B : ℝ} (hF : ∀ h, |F h| ≤ B) :
    ∃ B', ∀ h, |R.gen F h| ≤ B' := by
  refine ⟨∑ i, |R.rate i| * (B + B), fun h ↦ ?_⟩
  rw [Rings.gen_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((Rings.abs_sub_le_add _ _).trans (add_le_add (hF _) (hF _))) (abs_nonneg _)

theorem semi_comb {f₁ f₂ f₃ : Front → ℝ} (h₁ : R.Tame f₁) (h₂ : R.Tame f₂) (h₃ : R.Tame f₃)
    (r t : ℝ) (h : Front) : R.semi t (fun g ↦ f₁ g - f₂ g - r * f₃ g) h =
      R.semi t f₁ h - R.semi t f₂ h - r * R.semi t f₃ h := by
  have e := (((h₁.summable t h).hasSum.sub (h₂.summable t h).hasSum).sub
    ((h₃.summable t h).hasSum.mul_left r)).tsum_eq
  refine Eq.trans (tsum_congr fun l ↦ ?_) e
  change R.weight t l * (f₁ (R.run h l) - f₂ (R.run h l) - r * f₃ (R.run h l)) =
    R.weight t l * f₁ (R.run h l) - R.weight t l * f₂ (R.run h l) -
      r * (R.weight t l * f₃ (R.run h l))
  ring

theorem chain_append (R : Rings Front I) (l : List ((Front → ℝ) × ℝ)) (F G : Front → ℝ) (t : ℝ) :
    chain R (l ++ [(F, t)]) G = chain R l fun h ↦ F h * R.semi t G h := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    obtain ⟨F', s⟩ := g
    change (fun h ↦ F' h * R.semi s (chain R (l ++ [(F, t)]) G) h) = _
    rw [ih]
    rfl

theorem chain_append_zero {G : Front → ℝ} (hG : R.Tame G) (l : List ((Front → ℝ) × ℝ))
    (F : Front → ℝ) : chain R (l ++ [(F, 0)]) G = chain R l fun h ↦ F h * G h := by
  rw [chain_append, Rings.semi_zero hG]

theorem abs_chain_le (hR : R.Nonneg) {B : ℝ} : ∀ (l : List ((Front → ℝ) × ℝ)),
    (∀ g ∈ l, (∀ h, |g.1 h| ≤ B) ∧ 0 ≤ g.2) → ∀ {G : Front → ℝ} {C : ℝ}, (∀ h, |G h| ≤ C) →
      ∀ h, |chain R l G h| ≤ B ^ l.length * C
  | [], _, G, C, hG, h => by
    rw [List.length_nil, pow_zero, one_mul]
    exact hG h
  | (F, t) :: l, hl, G, C, hG, h => by
    obtain ⟨h1, h2⟩ := hl (F, t) List.mem_cons_self
    have h3 := Rings.abs_semi_le hR h2
      (abs_chain_le hR l (fun g hg ↦ hl g (List.mem_cons_of_mem _ hg)) hG) h
    change |F h * R.semi t (chain R l G) h| ≤ _
    rw [abs_mul, List.length_cons, pow_succ', mul_assoc]
    exact mul_le_mul (h1 h) h3 (abs_nonneg _) ((abs_nonneg _).trans (h1 h))

theorem chain_comb (hR : R.Nonneg) {B : ℝ} {G₁ G₂ G₃ : Front → ℝ} {C₁ C₂ C₃ : ℝ}
    (h₁ : ∀ h, |G₁ h| ≤ C₁) (h₂ : ∀ h, |G₂ h| ≤ C₂) (h₃ : ∀ h, |G₃ h| ≤ C₃) (r : ℝ) :
    ∀ l : List ((Front → ℝ) × ℝ), (∀ g ∈ l, (∀ h, |g.1 h| ≤ B) ∧ 0 ≤ g.2) →
      chain R l (fun h ↦ G₁ h - G₂ h - r * G₃ h) =
        fun h ↦ chain R l G₁ h - chain R l G₂ h - r * chain R l G₃ h
  | [], _ => rfl
  | (F, t) :: l, hl => by
    have hl' : ∀ g ∈ l, (∀ h, |g.1 h| ≤ B) ∧ 0 ≤ g.2 := fun g hg ↦
      hl g (List.mem_cons_of_mem _ hg)
    funext h
    change F h * R.semi t (chain R l fun h ↦ G₁ h - G₂ h - r * G₃ h) h =
      F h * R.semi t (chain R l G₁) h - F h * R.semi t (chain R l G₂) h -
        r * (F h * R.semi t (chain R l G₃) h)
    rw [chain_comb hR h₁ h₂ h₃ r l hl',
      semi_comb (Rings.tame_of_bounded (abs_chain_le hR l hl' h₁))
        (Rings.tame_of_bounded (abs_chain_le hR l hl' h₂))
        (Rings.tame_of_bounded (abs_chain_le hR l hl' h₃))]
    ring

/-- **The derivative in the last interval of time.** -/
theorem hasDerivWithinAt_chain (hR : R.Nonneg) {B C : ℝ} {l : List ((Front → ℝ) × ℝ)}
    (hl : ∀ g ∈ l, (∀ h, |g.1 h| ≤ B) ∧ 0 ≤ g.2) (hB : 0 ≤ B) {F G : Front → ℝ}
    (hF : ∀ h, |F h| ≤ B) (hG : ∀ h, |G h| ≤ C) (h₀ : Front) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ chain R (l ++ [(F, s)]) G h₀) (chain R (l ++ [(F, t)]) (R.gen G) h₀)
      (Ici 0) t := by
  obtain ⟨C₁, h1⟩ := gen_bounded R hG
  obtain ⟨C₂, h2⟩ := gen_bounded R h1
  refine hasDerivWithinAt_of_quadratic (K := B ^ l.length * (B * C₂)) fun s hs ↦ ?_
  -- the bound in the last interval, for all heights at its beginning
  have h3 : ∀ h, |R.semi s G h - R.semi t G h - (s - t) * R.semi t (R.gen G) h| ≤
      C₂ * |s - t| ^ 2 := fun h ↦
    abs_sub_sub_le (f := fun r ↦ R.semi r G h) (f' := fun r ↦ R.semi r (R.gen G) h)
      (f'' := fun r ↦ R.semi r (R.gen (R.gen G)) h)
      (fun r _ ↦ (Rings.hasDerivAt_semi (Rings.tame_of_bounded hG) r h).hasDerivWithinAt)
      (fun r _ ↦ (Rings.hasDerivAt_semi (Rings.tame_of_bounded h1) r h).hasDerivWithinAt)
      (fun r hr ↦ Rings.abs_semi_le hR hr h2 h) ht hs
  have h4 : ∀ {r : ℝ} {H : Front → ℝ} {D : ℝ}, 0 ≤ r → (∀ h, |H h| ≤ D) →
      ∀ h, |F h * R.semi r H h| ≤ B * D := fun hr hH h ↦ by
    rw [abs_mul]
    exact mul_le_mul (hF h) (Rings.abs_semi_le hR hr hH h) (abs_nonneg _) hB
  have h5 : ∀ h, |F h * R.semi s G h - F h * R.semi t G h -
      (s - t) * (F h * R.semi t (R.gen G) h)| ≤ B * (C₂ * |s - t| ^ 2) := fun h ↦ by
    have e : F h * R.semi s G h - F h * R.semi t G h - (s - t) * (F h * R.semi t (R.gen G) h) =
        F h * (R.semi s G h - R.semi t G h - (s - t) * R.semi t (R.gen G) h) := by ring
    rw [e, abs_mul]
    exact mul_le_mul (hF h) (h3 h) (abs_nonneg _) hB
  have h6 := abs_chain_le hR l hl h5 h₀
  rw [chain_comb hR (h4 hs hG) (h4 ht hG) (h4 ht h1) (s - t) l hl] at h6
  rw [chain_append, chain_append, chain_append]
  calc _ ≤ B ^ l.length * (B * (C₂ * |s - t| ^ 2)) := h6
    _ = B ^ l.length * (B * C₂) * |s - t| ^ 2 := by ring

end FiniteRangeExclusion.Growth.Line
