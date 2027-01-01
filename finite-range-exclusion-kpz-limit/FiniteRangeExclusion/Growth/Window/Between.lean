/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Sign.Interpolate
public import FiniteRangeExclusion.Growth.Sign.Main

/-!
# Comparison of two rules that keep order

Let the rule `R` and the adjoint `Q'` of the rule `Q` keep order.  If the form of `R - Q` is
nonnegative on increasing nonnegative functions, then `J` for `Q` is at most `J` for `R`, for one time
or several (`J_le_J`).  Proof: run `R` up to a time and `Q` afterwards, and move this time.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Window

open Sign (Op Bdd flow Dual Factor chain J)

variable {X : Type*} {ν a : X → ℝ}

/-- The adjoint semigroup, applied to a difference of two functions near the reference function. -/
theorem tsum_mul_flow_sub {Q Q' : Op X} (hQ : Dual ν Q Q') (hQa : Summable fun h ↦ ν h * Q a h)
    (t : ℝ) {B f g : X → ℝ} (hB : Bdd B) (hf : Summable fun h ↦ ν h * (f h - a h))
    (hg : Summable fun h ↦ ν h * (g h - a h)) :
    ∑' h, ν h * (B h * (flow Q t f h - flow Q t g h)) =
      ∑' h, ν h * (flow Q' t B h * (f h - g h)) := by
  obtain ⟨S, hS⟩ := Sign.exists_lift hQ.sum hQa
  let ef : Sign.Pairs X := (1, Sign.toL1 _ hf)
  let eg : Sign.Pairs X := (1, Sign.toL1 _ hg)
  have hf' : Sign.Rep ν a ef f := Sign.rep_near hf
  have hg' : Sign.Rep ν a eg g := Sign.rep_near hg
  have h1 : (ef - eg).1 = 0 := sub_self (1 : ℝ)
  have h2 : Sign.Rep ν a (ef - eg) fun h ↦ f h - g h := by
    intro h
    have h3 := hf' h
    have h4 := hg' h
    change ν h * (f h - g h) = (ef.1 - eg.1) * (ν h * a h) + (ef.2 h - eg.2 h)
    rw [mul_sub, h3, h4]
    ring
  have h3 := Sign.tsum_mul_flow hQ hS hB t h1 h2
  have h4 : ∀ h, (NormedSpace.exp (t • S) (ef - eg)).2 h =
      ν h * (flow Q t f h - flow Q t g h) := by
    intro h
    have h5 := hS.rep_exp t hf' h
    have h6 := hS.rep_exp t hg' h
    have h7 : (NormedSpace.exp (t • S) ef).1 = 1 := hS.fst_exp t ef
    have h8 : (NormedSpace.exp (t • S) eg).1 = 1 := hS.fst_exp t eg
    rw [map_sub]
    change (NormedSpace.exp (t • S) ef).2 h - (NormedSpace.exp (t • S) eg).2 h = _
    rw [mul_sub, h5, h6, h7, h8]
    ring
  have h5 : ∀ h, (ef - eg).2 h = ν h * (f h - g h) := by
    intro h
    have h6 := h2 h
    rw [h1, zero_mul, zero_add] at h6
    exact h6.symm
  simp only [h4, h5] at h3
  refine Eq.trans (tsum_congr fun h ↦ mul_left_comm _ _ _)
    (h3.trans (tsum_congr fun h ↦ mul_left_comm _ _ _))

/-- Bounded, increasing and nonnegative. -/
def Rises [Preorder X] (F : X → ℝ) : Prop := Bdd F ∧ Monotone F ∧ ∀ h, 0 ≤ F h

theorem Rises.flow [Preorder X] {R : Op X} (hR : Sign.KeepsOrder R) {F : X → ℝ} (hF : Rises F)
    {t : ℝ} (ht : 0 ≤ t) : Rises (Sign.flow R t F) :=
  ⟨hR.bdd t ht F hF.1, hR.mono t ht F hF.1 hF.2.1, hR.nonneg t ht F hF.1 hF.2.2⟩

theorem Rises.mul [Preorder X] {F G : X → ℝ} (hF : Rises F) (hG : Rises G) : Rises (F * G) :=
  ⟨hF.1.mul hG.1, fun x y hxy ↦ mul_le_mul (hF.2.1 hxy) (hG.2.1 hxy) (hG.2.2 x) (hF.2.2 y),
    fun h ↦ mul_nonneg (hF.2.2 h) (hG.2.2 h)⟩

section Compare

variable [Preorder X] {R R' Q Q' : Op X}

/-- **One interval of time.** -/
theorem tsum_flow_sub_nonneg (hR : Dual ν R R') (hQ : Dual ν Q Q')
    (hRa : Summable fun h ↦ ν h * R a h) (hQa : Summable fun h ↦ ν h * Q a h)
    (oR : Sign.KeepsOrder R) (oQ : Sign.KeepsOrder Q')
    (hd : ∀ F G : X → ℝ, Rises F → Rises G → (Summable fun h ↦ ν h * (G h - a h)) →
      0 ≤ ∑' h, ν h * (F h * (R G h - Q G h)))
    {B G : X → ℝ} (hB : Rises B) (hG : Rises G) (hGa : Summable fun h ↦ ν h * (G h - a h)) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ ∑' h, ν h * (B h * (flow R t G h - flow Q t G h)) := by
  rw [(Sign.interpolation hR hQ hRa hQa t hB.1 hGa).2]
  refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
  exact hd _ _ (hB.flow oQ (sub_nonneg.2 hs.2)) (hG.flow oR hs.1) (Sign.near_flow hR hRa s hGa)

/-- **Comparison of two rules**, for one time or several. -/
theorem J_le_J (hR : Dual ν R R') (hQ : Dual ν Q Q')
    (hRa : Summable fun h ↦ ν h * R a h) (hQa : Summable fun h ↦ ν h * Q a h)
    (oR : Sign.KeepsOrder R) (oQ : Sign.KeepsOrder Q')
    (hd : ∀ F G : X → ℝ, Rises F → Rises G → (Summable fun h ↦ ν h * (G h - a h)) →
      0 ≤ ∑' h, ν h * (F h * (R G h - Q G h)))
    {l : List ((X → ℝ) × ℝ)} (hl : ∀ p ∈ l, Factor ν a p.1 ∧ Rises p.1 ∧ 0 ≤ p.2) {G : X → ℝ}
    (hG : Rises G) (hGa : Summable fun h ↦ ν h * (G h - a h)) : J ν a Q l G ≤ J ν a R l G := by
  -- the weight `B` collects what lies before the present interval of time
  have key : ∀ l : List ((X → ℝ) × ℝ), (∀ p ∈ l, Factor ν a p.1 ∧ Rises p.1 ∧ 0 ≤ p.2) →
      ∀ B : X → ℝ, Rises B → Rises (chain R l G) ∧
        0 ≤ ∑' h, ν h * (B h * (chain R l G h - chain Q l G h)) := by
    intro l
    induction l with
    | nil =>
      intro _ B _
      refine ⟨hG, le_of_eq (Eq.symm ?_)⟩
      change ∑' h, ν h * (B h * (G h - G h)) = 0
      simp only [sub_self, mul_zero, tsum_zero]
    | cons p l ih =>
      intro hl B hB
      obtain ⟨H, t⟩ := p
      have hl' : ∀ p ∈ l, Factor ν a p.1 ∧ Rises p.1 ∧ 0 ≤ p.2 := fun p hp ↦
        hl p (List.mem_cons_of_mem _ hp)
      obtain ⟨-, hH, ht⟩ : Factor ν a H ∧ Rises H ∧ 0 ≤ t := hl (H, t) List.mem_cons_self
      have hBH : Rises (B * H) := hB.mul hH
      have cR := (ih hl' B hB).1
      have nR := Sign.summable_chain hR hRa hGa l fun p hp ↦ (hl' p hp).1
      have nQ := Sign.summable_chain hQ hQa hGa l fun p hp ↦ (hl' p hp).1
      refine ⟨hH.mul (cR.flow oR ht), ?_⟩
      have h1 := tsum_flow_sub_nonneg hR hQ hRa hQa oR oQ hd hBH cR nR ht
      have h2 := (ih hl' (flow Q' t (B * H)) (hBH.flow oQ ht)).2
      rw [← tsum_mul_flow_sub hQ hQa t hBH.1 nR nQ] at h2
      have s1 := Sign.near_flow hR hRa t nR
      have s2 := Sign.near_flow hQ hQa t nR
      have s3 := Sign.near_flow hQ hQa t nQ
      have d1 : Summable fun h ↦ ν h * (flow R t (chain R l G) h - flow Q t (chain R l G) h) :=
        (s1.sub s2).congr fun h ↦ by ring
      have d2 : Summable fun h ↦ ν h * (flow Q t (chain R l G) h - flow Q t (chain Q l G) h) :=
        (s2.sub s3).congr fun h ↦ by ring
      have h3 := add_nonneg h1 h2
      rw [← (Sign.summable_bdd_mul hBH.1 d1).tsum_add (Sign.summable_bdd_mul hBH.1 d2)] at h3
      refine h3.trans (le_of_eq (tsum_congr fun h ↦ ?_))
      change ν h * (B h * H h * (flow R t (chain R l G) h - flow Q t (chain R l G) h)) +
          ν h * (B h * H h * (flow Q t (chain R l G) h - flow Q t (chain Q l G) h)) =
        ν h * (B h * (H h * flow R t (chain R l G) h - H h * flow Q t (chain Q l G) h))
      ring
  have one : Rises (1 : X → ℝ) := ⟨Sign.bdd_one, fun _ _ _ ↦ le_rfl, fun _ ↦ zero_le_one⟩
  have h1 := (key l hl 1 one).2
  have nR := Sign.summable_chain hR hRa hGa l fun p hp ↦ (hl p hp).1
  have nQ := Sign.summable_chain hQ hQa hGa l fun p hp ↦ (hl p hp).1
  have h2 : J ν a R l G - J ν a Q l G =
      ∑' h, ν h * ((1 : X → ℝ) h * (chain R l G h - chain Q l G h)) := by
    rw [J, J, ← nR.tsum_sub nQ]
    refine tsum_congr fun h ↦ ?_
    rw [Pi.one_apply]
    ring
  rw [← h2] at h1
  exact sub_nonneg.1 h1

end Compare

end FiniteRangeExclusion.Growth.Window
