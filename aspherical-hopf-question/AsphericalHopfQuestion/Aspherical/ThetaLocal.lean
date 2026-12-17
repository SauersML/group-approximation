/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Height

/-!
# `Theta` is locally path connected

* `tw c`: multiply the complex number of each pair by a number, and leave the other coordinates. The rotations `rot` are
  of this kind. If the pairs that change stay near the middle, then the ball is kept (`tw_mem_Ball`).
* `locallyPathConnected_Theta`: the cone over the sphere is a real vector space, by the fan. A neighbourhood of `Theta`
  in it retracts to `Theta`, by a formula (`press`): cut the coordinates at `1`, then change the norms of the `om y` that
  are less than `5/16` so that the smallest becomes `1/4`. So `Theta` is locally path connected.
* `locallyPathConnected_of_cover`: so is every covering space of it.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology

noncomputable section

/-- The total space of a covering of a locally path connected space is locally path connected. -/
theorem locallyPathConnected_of_cover {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {p : E → X} (cov : IsCoveringMap p) : LocallyPathConnectedSpace E := by
  choose q hq _ using cov.isLocalHomeomorph
  letI : ChartedSpace X E :=
    { atlas := Set.range q
      chartAt := q
      mem_chart_source := hq
      chart_mem_atlas := fun e ↦ ⟨e, rfl⟩ }
  exact ChartedSpace.locallyPathConnectedSpace (H := X) (M := E)

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I)

/-! ## 1. Multiplying the pairs -/

/-- Multiply the complex number of the pair of `y` by `c y`, for all `y`; leave the other coordinates. -/
def tw (c : V → ℂ) (x : S.U → ℝ) : S.U → ℝ :=
  Function.extend S.ι (fun e ↦ coord (c e.1 * S.om e.1 x) e.2) x

theorem tw_pair (c : V → ℂ) (x : S.U → ℝ) (y : V) (b : Bool) :
    S.tw c x (S.ι (y, b)) = coord (c y * S.om y x) b :=
  S.ι.injective.extend_apply _ _ (y, b)

theorem tw_of_ne (c : V → ℂ) (x : S.U → ℝ) {v : S.U} (h : ∀ e, S.ι e ≠ v) : S.tw c x v = x v :=
  Function.extend_apply' _ _ _ fun ⟨e, he⟩ ↦ h e he

theorem om_tw (c : V → ℂ) (x : S.U → ℝ) (y : V) : S.om y (S.tw c x) = c y * S.om y x := by
  apply Complex.ext
  · rw [om_re, tw_pair, tw_pair, coord_tt, coord_ff]
    ring
  · rw [om_im, tw_pair, tw_pair, coord_tt, coord_ff]
    ring

theorem tw_of_one {c : V → ℂ} (x : S.U → ℝ) {y : V} (h : c y = 1) (b : Bool) :
    S.tw c x (S.ι (y, b)) = x (S.ι (y, b)) := by
  rw [tw_pair, h, one_mul, coord_om_eq]

theorem tw_one {c : V → ℂ} (x : S.U → ℝ) (h : ∀ y, c y = 1) : S.tw c x = x := by
  funext v
  rcases S.pair_or v with ⟨y, b, rfl⟩ | hv
  · exact S.tw_of_one x (h y) b
  · exact S.tw_of_ne c x hv

/-- If the pairs that change stay near the middle, then the support stays the same. -/
theorem tw_eq_zero_iff {c : V → ℂ} {x : S.U → ℝ}
    (hc : ∀ y, c y = 1 ∨ ‖S.om y x‖ ≤ 1 / 2 ∧ ‖c y * S.om y x‖ ≤ 1 / 2) (v : S.U) :
    S.tw c x v = 0 ↔ x v = 0 := by
  rcases S.pair_or v with ⟨y, b, rfl⟩ | hv
  · rcases hc y with h | ⟨h1, h2⟩
    · rw [S.tw_of_one x h b]
    · rw [← S.om_tw c x y] at h2
      exact ⟨fun h ↦ absurd h (S.om_near h2 b).1.ne', fun h ↦ absurd h (S.om_near h1 b).1.ne'⟩
  · rw [S.tw_of_ne c x hv]

theorem tw_mem_Ball {c : V → ℂ} {x : S.U → ℝ} (hx : x ∈ S.Ball)
    (hc : ∀ y, c y = 1 ∨ ‖S.om y x‖ ≤ 1 / 2 ∧ ‖c y * S.om y x‖ ≤ 1 / 2) : S.tw c x ∈ S.Ball := by
  obtain ⟨⟨h0, hcl⟩, h1⟩ := hx
  have key : ∀ v, 0 ≤ S.tw c x v ∧ S.tw c x v ≤ 1 := by
    intro v
    rcases S.pair_or v with ⟨y, b, rfl⟩ | hv
    · rcases hc y with h | ⟨-, h2⟩
      · rw [S.tw_of_one x h b]
        exact ⟨h0 _, h1 _⟩
      · rw [← S.om_tw c x y] at h2
        exact ⟨(S.om_near h2 b).1.le, (S.om_near h2 b).2.le⟩
    · rw [S.tw_of_ne c x hv]
      exact ⟨h0 _, h1 _⟩
  refine ⟨⟨fun v ↦ (key v).1, fun v w hvw hadj ↦ ?_⟩, fun v ↦ (key v).2⟩
  rw [S.tw_eq_zero_iff hc, S.tw_eq_zero_iff hc]
  exact hcl v w hvw hadj

theorem continuous_tw {A : Type*} [TopologicalSpace A] {f : A → V → ℂ} {g : A → S.U → ℝ}
    (hf : ∀ y, Continuous fun a ↦ f a y) (hg : Continuous g) : Continuous fun a ↦ S.tw (f a) (g a) := by
  refine continuous_pi fun v ↦ ?_
  rcases S.pair_or v with ⟨y, b, rfl⟩ | hv
  · have e : (fun a ↦ S.tw (f a) (g a) (S.ι (y, b))) = fun a ↦ coord (f a y * S.om y (g a)) b :=
      funext fun a ↦ S.tw_pair _ _ y b
    rw [e]
    exact (coord_continuous b).comp ((hf y).mul ((S.om_continuous y).comp hg))
  · have e : (fun a ↦ S.tw (f a) (g a) v) = fun a ↦ g a v := funext fun a ↦ S.tw_of_ne _ _ hv
    rw [e]
    exact (continuous_apply v).comp hg

theorem norm_om_pos (y : V) (x : S.Theta) : 0 < ‖S.om y x.1‖ := lt_of_lt_of_le (by norm_num) (x.2.2.1 y)

/-- Cut the coordinates at `1`. -/
def cut (x : S.U → ℝ) (v : S.U) : ℝ := min (x v) 1

theorem cut_mem {x : S.U → ℝ} (hx : x ∈ CliqueCone S.H) : S.cut x ∈ S.Ball := by
  have h : ∀ v, x v = 0 → S.cut x v = 0 := fun v hv ↦ by
    rw [cut, hv]
    exact min_eq_left zero_le_one
  exact ⟨⟨fun v ↦ le_min (hx.1 v) zero_le_one, fun v w hvw hadj ↦ (hx.2 v w hvw hadj).imp (h v) (h w)⟩,
    fun v ↦ min_le_right _ _⟩

theorem cut_of_mem {x : S.U → ℝ} (hx : x ∈ S.Ball) : S.cut x = x := funext fun v ↦ min_eq_left (hx.2 v)

theorem continuous_cut : Continuous S.cut := continuous_pi fun v ↦ (continuous_apply v).min continuous_const

/-! ## 2. The smallest norm of a pair -/

variable [Fintype V] [Nonempty V]

/-- The smallest of the `‖om y‖`. -/
def low (x : S.U → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty fun y ↦ ‖S.om y x‖

theorem low_le (x : S.U → ℝ) (y : V) : S.low x ≤ ‖S.om y x‖ :=
  Finset.inf'_le (fun y ↦ ‖S.om y x‖) (Finset.mem_univ y)

theorem exists_low (x : S.U → ℝ) : ∃ y, S.low x = ‖S.om y x‖ := by
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun y ↦ ‖S.om y x‖
  exact ⟨y, hy⟩

theorem continuous_low : Continuous S.low :=
  Continuous.finset_inf'_apply Finset.univ_nonempty fun y _ ↦ (S.om_continuous y).norm

theorem low_of_mem {x : S.U → ℝ} (hx : x ∈ S.Theta) : S.low x = 1 / 4 := by
  obtain ⟨y, hy⟩ := hx.2.2
  obtain ⟨z, hz⟩ := S.exists_low x
  exact le_antisymm ((S.low_le x y).trans hy.le) (by rw [hz]; exact hx.2.1 z)

/-- The new norm of a pair with the norm `t < 5/16`, if the smallest norm is `m`. -/
def newNorm (m t : ℝ) : ℝ := t + max 0 (5 / 16 - t) * (1 - 1 / 16 / (5 / 16 - m))

theorem newNorm_far {m t : ℝ} (h : 5 / 16 ≤ t) : newNorm m t = t := by
  rw [newNorm, max_eq_left (by linarith), zero_mul, add_zero]

theorem newNorm_near {m t : ℝ} (hm : m < 5 / 16) (h1 : m ≤ t) (h2 : t < 5 / 16) :
    1 / 4 ≤ newNorm m t ∧ newNorm m t ≤ 5 / 16 := by
  have h3 : 0 < 5 / 16 - m := by linarith
  have h4 : 0 ≤ (5 / 16 - t) / (5 / 16 - m) := div_nonneg (by linarith) h3.le
  have h5 : (5 / 16 - t) / (5 / 16 - m) ≤ 1 := (div_le_one h3).2 (by linarith)
  have h6 : newNorm m t = 5 / 16 - (5 / 16 - t) / (5 / 16 - m) / 16 := by
    rw [newNorm, max_eq_right (by linarith)]
    ring
  rw [h6]
  constructor <;> linarith

theorem newNorm_self {m : ℝ} (hm : m < 5 / 16) : newNorm m m = 1 / 4 := by
  have h3 : 5 / 16 - m ≠ 0 := (sub_pos.2 hm).ne'
  have h4 : (5 / 16 - m) * (1 / 16 / (5 / 16 - m)) = 1 / 16 := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ h3]
  rw [newNorm, max_eq_right (sub_pos.2 hm).le, mul_sub, mul_one, h4]
  ring

theorem newNorm_quarter (t : ℝ) : newNorm (1 / 4) t = t := by
  rw [newNorm]
  norm_num

/-- The factor for the pair of `y`. -/
def factor (x : S.U → ℝ) (y : V) : ℂ := ((newNorm (S.low x) ‖S.om y x‖ / ‖S.om y x‖ : ℝ) : ℂ)

theorem norm_factor {x : S.U → ℝ} (h0 : 0 < S.low x) (h1 : S.low x < 5 / 16) (y : V) :
    ‖S.factor x y * S.om y x‖ = newNorm (S.low x) ‖S.om y x‖ := by
  have ht : 0 < ‖S.om y x‖ := h0.trans_le (S.low_le x y)
  have hn : 0 ≤ newNorm (S.low x) ‖S.om y x‖ := by
    rcases lt_or_ge ‖S.om y x‖ (5 / 16) with h | h
    · linarith [(newNorm_near h1 (S.low_le x y) h).1]
    · rw [newNorm_far h]
      exact ht.le
  rw [factor, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hn ht.le), div_mul_cancel₀ _ ht.ne']

theorem factor_far {x : S.U → ℝ} (h0 : 0 < S.low x) {y : V} (h : 5 / 16 ≤ ‖S.om y x‖) : S.factor x y = 1 := by
  have ht : 0 < ‖S.om y x‖ := h0.trans_le (S.low_le x y)
  rw [factor, newNorm_far h, div_self ht.ne', Complex.ofReal_one]

/-- Change the norms of the pairs so that the smallest is `1/4`. -/
def press (x : S.U → ℝ) : S.U → ℝ := S.tw (S.factor x) x

theorem press_mem {x : S.U → ℝ} (hx : x ∈ S.Ball) (h0 : 0 < S.low x) (h1 : S.low x < 5 / 16) :
    S.press x ∈ S.Theta := by
  refine ⟨S.tw_mem_Ball hx fun y ↦ ?_, fun y ↦ ?_, ?_⟩
  · rcases lt_or_ge ‖S.om y x‖ (5 / 16) with h | h
    · refine Or.inr ⟨by linarith, ?_⟩
      rw [S.norm_factor h0 h1]
      linarith [(newNorm_near h1 (S.low_le x y) h).2]
    · exact Or.inl (S.factor_far h0 h)
  · rw [press, S.om_tw, S.norm_factor h0 h1]
    rcases lt_or_ge ‖S.om y x‖ (5 / 16) with h | h
    · exact (newNorm_near h1 (S.low_le x y) h).1
    · rw [newNorm_far h]
      linarith
  · obtain ⟨y, hy⟩ := S.exists_low x
    refine ⟨y, ?_⟩
    rw [press, S.om_tw, S.norm_factor h0 h1, ← hy]
    exact newNorm_self h1

theorem press_of_mem {x : S.U → ℝ} (hx : x ∈ S.Theta) : S.press x = x := by
  refine S.tw_one x fun y ↦ ?_
  have ht : 0 < ‖S.om y x‖ := lt_of_lt_of_le (by norm_num) (hx.2.1 y)
  rw [factor, S.low_of_mem hx, newNorm_quarter, div_self ht.ne', Complex.ofReal_one]

/-! ## 3. The retraction -/

/-- The neighbourhood of `Theta` in the cone. -/
def Coll : Set (CliqueCone S.H) := {x | 0 < S.low (S.cut x) ∧ S.low (S.cut x) < 5 / 16}

theorem isOpen_Coll : IsOpen S.Coll := by
  have h : Continuous fun x : CliqueCone S.H ↦ S.low (S.cut x) :=
    S.continuous_low.comp (S.continuous_cut.comp continuous_subtypeVal)
  exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

/-- The retraction to `Theta`. -/
def toTheta (x : S.Coll) : S.Theta := ⟨S.press (S.cut x.1), S.press_mem (S.cut_mem x.1.2) x.2.1 x.2.2⟩

/-- `Theta` lies in the neighbourhood. -/
def ofTheta (x : S.Theta) : S.Coll := ⟨⟨x.1, x.2.1.1⟩, by
  have h : S.low (S.cut x.1) = 1 / 4 := by rw [S.cut_of_mem x.2.1, S.low_of_mem x.2]
  constructor
  · change 0 < S.low (S.cut x.1)
    rw [h]
    norm_num
  · change S.low (S.cut x.1) < 5 / 16
    rw [h]
    norm_num⟩

theorem toTheta_ofTheta (x : S.Theta) : S.toTheta (S.ofTheta x) = x := by
  refine Subtype.ext ?_
  change S.press (S.cut x.1) = x.1
  rw [S.cut_of_mem x.2.1, S.press_of_mem x.2]

theorem continuous_toTheta : Continuous S.toTheta := by
  have hc : Continuous fun x : S.Coll ↦ S.cut x.1 :=
    S.continuous_cut.comp (continuous_subtypeVal.comp continuous_subtypeVal)
  have hl : Continuous fun x : S.Coll ↦ S.low (S.cut x.1) := S.continuous_low.comp hc
  have hf : ∀ y, Continuous fun x : S.Coll ↦ S.factor (S.cut x.1) y := fun y ↦ by
    have ho : Continuous fun x : S.Coll ↦ ‖S.om y (S.cut x.1)‖ := ((S.om_continuous y).comp hc).norm
    have hn : Continuous fun x : S.Coll ↦ newNorm (S.low (S.cut x.1)) ‖S.om y (S.cut x.1)‖ :=
      ho.add ((continuous_const.max (continuous_const.sub ho)).mul (continuous_const.sub
        (continuous_const.div (continuous_const.sub hl) fun x ↦ (sub_pos.2 x.2.2).ne')))
    exact Complex.continuous_ofReal.comp (hn.div ho fun x ↦ (x.2.1.trans_le (S.low_le _ y)).ne')
  exact (S.continuous_tw hf hc).subtype_mk _

/-- **`Theta` is locally path connected.** -/
theorem locallyPathConnected_Theta : LocallyPathConnectedSpace S.Theta := by
  haveI : LocallyPathConnectedSpace (CliqueCone S.H) :=
    (IsHomeomorph.isOpenEmbedding S.fan).locallyPathConnectedSpace
  haveI : LocallyPathConnectedSpace S.Coll := S.isOpen_Coll.locallyPathConnectedSpace
  have h : Continuous S.ofTheta := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  exact (IsQuotientMap.of_inverse h S.continuous_toTheta S.toTheta_ofTheta).locallyPathConnectedSpace

end Sphere

end

end AsphericalHopfQuestion.Aspherical
