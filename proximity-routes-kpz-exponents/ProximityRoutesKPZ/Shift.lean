/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.CutMeas
public import ProximityRoutesKPZ.Law

/-!
# Vertical shifts of the cut map, and the integral over the delay

The network rules commute with translations, so the cut map of the shifted points is the shifted
cut map. Hence the cost from a source to the right face has the same law for all sources on the
left face. With the formula for the integral of the smaller of two arrival times over the delay,
this turns a bound for the change of the best value into a bound for second moments
(end of the proof of Proposition 8.1 of chapter 1).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped ComplexConjugate

namespace ProximityRoutesKPZ
namespace Cut

universe u

/-! ### Translations -/

lemma adj_translate_of {E : Set ℂ → ℂ → ℂ → Prop} (hE : IsNetworkRule E) {V : Set ℂ} {x y : ℂ}
    (v : ℂ) (h : E V x y) : E ((fun z => z + v) '' V) (x + v) (y + v) := by
  have ne : ∀ {x y : ℂ}, x ≠ y → x + v ≠ y + v := fun h e => h (add_right_cancel e)
  rcases hE with ⟨S, -, rfl⟩ | rfl
  · refine ⟨ne h.1, disjoint_left.2 ?_⟩
    rintro w hw ⟨z, hz, rfl⟩
    refine disjoint_left.1 h.2 ?_ hz
    unfold region at hw ⊢
    obtain ⟨s, hs, e⟩ := hw
    have e' : (x + v + (y + v)) / 2 + (y + v - (x + v)) / 2 * s = z + v := e
    refine ⟨s, hs, add_right_cancel (b := v) ?_⟩
    change (x + y) / 2 + (y - x) / 2 * s + v = z + v
    rw [← e']
    ring
  · obtain ⟨n, o, ρ, h1, h2, h3⟩ := h
    refine ⟨ne n, o + v, ρ, by rwa [dist_add_right], by rwa [dist_add_right],
      disjoint_left.2 ?_⟩
    rintro w hw ⟨z, hz, rfl⟩
    refine disjoint_left.1 h3 ?_ hz
    rwa [mem_ball, dist_add_right] at hw

lemma image_add_neg (V : Set ℂ) (v : ℂ) :
    (fun z => z + -v) '' ((fun z => z + v) '' V) = V := by
  rw [image_image]
  simp

lemma adj_translate {E : Set ℂ → ℂ → ℂ → Prop} (hE : IsNetworkRule E) (V : Set ℂ) (x y v : ℂ) :
    E ((fun z => z + v) '' V) (x + v) (y + v) ↔ E V x y := by
  refine ⟨fun h => ?_, adj_translate_of hE v⟩
  have := adj_translate_of hE (-v) h
  rwa [image_add_neg, add_neg_cancel_right, add_neg_cancel_right] at this

/-- The cut map of the shifted points. -/
def shift (M : Map) (v : ℂ) : Map := { M with V := (fun z => z + v) '' M.V }

variable {M : Map} {v : ℂ}

lemma shift_neg (M : Map) (v : ℂ) : shift (shift M v) (-v) = M := by
  unfold shift
  simp only [image_add_neg]

lemma strip_shift (hv : v.re = 0) {p : ℂ} : p + v ∈ strip (shift M v) ↔ p ∈ strip M := by
  change (0 ≤ (p + v).re ∧ (p + v).re ≤ M.n) ↔ (0 ≤ p.re ∧ p.re ≤ M.n)
  rw [Complex.add_re, hv, add_zero]

lemma mem_segment_add (a b p v : ℂ) :
    p + v ∈ segment ℝ (a + v) (b + v) ↔ p ∈ segment ℝ a b := by
  rw [add_comm a, add_comm b, add_comm p]
  exact mem_segment_translate ℝ v

lemma onEdge_shift (hE : IsNetworkRule M.E) {p q : ℂ} (h : OnEdge M p q) :
    OnEdge (shift M v) (p + v) (q + v) := by
  obtain ⟨a, b, ha, hb, e, hp, hq⟩ := h
  exact ⟨a + v, b + v, mem_image_of_mem _ ha, mem_image_of_mem _ hb,
    (adj_translate hE M.V a b v).2 e, (mem_segment_add _ _ _ _).2 hp,
    (mem_segment_add _ _ _ _).2 hq⟩

lemma onEdge_shift_iff (hE : IsNetworkRule M.E) {p q : ℂ} :
    OnEdge (shift M v) (p + v) (q + v) ↔ OnEdge M p q := by
  refine ⟨fun h => ?_, onEdge_shift hE⟩
  have := onEdge_shift (M := shift M v) (v := -v) hE h
  rwa [shift_neg, add_neg_cancel_right, add_neg_cancel_right] at this

lemma step_shift (hE : IsNetworkRule M.E) (hv : v.re = 0) {p q : ℂ} (h : Step M p q) :
    Step (shift M v) (p + v) (q + v) := by
  refine ⟨(strip_shift hv).2 h.1, (strip_shift hv).2 h.2.1, h.2.2.imp (onEdge_shift hE)
    fun f => ?_⟩
  unfold OnFace at f ⊢
  simp only [Complex.add_re, hv, add_zero]
  exact f

lemma stepCost_shift (hE : IsNetworkRule M.E) (p q : ℂ) :
    stepCost (shift M v) (p + v) (q + v) = stepCost M p q := by
  unfold stepCost
  rw [dist_add_right]
  by_cases h : OnEdge M p q
  · rw [if_pos h, if_pos ((onEdge_shift_iff hE).2 h)]
    rfl
  · rw [if_neg h, if_neg fun c => h ((onEdge_shift_iff hE).1 c)]
    rfl

lemma cost_shift (hE : IsNetworkRule M.E) : ∀ l : List ℂ,
    cost (shift M v) (l.map fun z => z + v) = cost M l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := cost_shift hE (b :: l)
    simp only [List.map_cons, cost] at ih ⊢
    rw [ih, stepCost_shift hE]

lemma walk_shift (hE : IsNetworkRule M.E) (hv : v.re = 0) {x y : ℂ} {l : List ℂ}
    (h : Walk M x y l) : Walk (shift M v) (x + v) (y + v) (l.map fun z => z + v) := by
  refine ⟨?_, by rw [List.head?_map, h.head]; rfl, by rw [List.getLast?_map, h.last]; rfl⟩
  rw [List.isChain_map]
  exact h.chain.imp fun _ _ s => step_shift hE hv s

lemma image_cost_shift (hE : IsNetworkRule M.E) (hv : v.re = 0) (x y : ℂ) :
    cost (shift M v) '' {l | Walk (shift M v) (x + v) (y + v) l}
      = cost M '' {l | Walk M x y l} := by
  apply Subset.antisymm
  · rintro _ ⟨l, hl, rfl⟩
    have w := walk_shift (M := shift M v) (v := -v) hE (by simpa using hv) hl
    rw [shift_neg, add_neg_cancel_right, add_neg_cancel_right] at w
    refine ⟨_, w, ?_⟩
    have := cost_shift (M := shift M v) (v := -v) hE l
    rwa [shift_neg] at this
  · rintro _ ⟨l, hl, rfl⟩
    exact ⟨_, walk_shift hE hv hl, cost_shift hE l⟩

lemma d_shift (hE : IsNetworkRule M.E) (hv : v.re = 0) (x y : ℂ) :
    d (shift M v) (x + v) (y + v) = d M x y := by
  unfold d
  rw [image_cost_shift hE hv]

/-- **The cost to the right face moves along.** -/
lemma toRight_shift (hE : IsNetworkRule M.E) (hv : v.re = 0) (x : ℂ) :
    toRight (shift M v) (x + v) = toRight M x := by
  unfold toRight
  congr 1
  apply Subset.antisymm
  · rintro _ ⟨y, ⟨ys, ye⟩, rfl⟩
    have e : y = (y - v) + v := (sub_add_cancel y v).symm
    have s : y - v ∈ strip M := (strip_shift (M := M) hv).1 (e ▸ ys)
    have r : (y - v).re = M.n := by
      rw [Complex.sub_re, hv, sub_zero]
      exact ye
    refine ⟨y - v, ⟨s, r⟩, ?_⟩
    have := d_shift hE hv x (y - v)
    rw [← e] at this
    exact this.symm
  · rintro _ ⟨y, ⟨ys, ye⟩, rfl⟩
    refine ⟨y + v, ⟨(strip_shift hv).2 ys, ?_⟩, d_shift hE hv x y⟩
    rw [Complex.add_re, hv, add_zero]
    exact ye

/-! ### The law of the cost from a source -/

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ω : Ω → Set ℂ} {E : Set ℂ → ℂ → ℂ → Prop} {n μ K : ℝ}

/-- **All sources on the left face have the same law of the cost to the right face.** -/
lemma lintegral_toRight_shift (h : IsPoissonProcess P ω) (hE : IsNetworkRule E)
    (hv : Valid ⟨E, ∅, n, μ, K⟩) {o v : ℂ} (ho : o.re = 0) (vr : v.re = 0)
    (F : ℝ → ENNReal) (hF : Measurable F) :
    ∫⁻ a, F (toRight ⟨E, ω a, n, μ, K⟩ (o + v)) ∂P
      = ∫⁻ a, F (toRight ⟨E, ω a, n, μ, K⟩ o) ∂P := by
  have h' := Law.translate h (-v)
  have e' : ∀ a, (fun z => z - -v) '' ω a = (fun z => z + v) '' ω a := by
    intro a
    simp only [sub_neg_eq_add]
  simp only [e'] at h'
  have ov : (o + v).re = 0 := by rw [Complex.add_re, ho, vr, add_zero]
  have face : ∀ x : ℂ, x.re = 0 → 0 ≤ x.re ∧ x.re ≤ n :=
    fun x hx => ⟨hx.ge, hx.le.trans hv.n_nonneg⟩
  -- the measurable version, a function of the set of points
  set G : ℂ → Law.Config → ℝ :=
    fun x V => level ⟨E, V.1, n, μ, K⟩ (rightFace n) x 0 with hG
  have Gm : ∀ x : ℂ, x.re = 0 → Measurable (G x) := by
    intro x hx
    exact measurable_level (ω := fun V : Law.Config.{0} => V.1) Law.randomPoints hE hv
      (isClosed_rightFace n) measurable_id measurable_const measurable_const fun _ => face x hx
  have Ge : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {ω' : Ω' → Set ℂ} (h₀ : IsPoissonProcess P' ω') (x : ℂ), x.re = 0 →
        ∀ᵐ a ∂P', G x (Law.conf h₀ a) = toRight ⟨E, ω' a, n, μ, K⟩ x := by
    intro Ω' _ P' _ ω' h₀ x hx
    filter_upwards [ae_connected h₀ hE hv] with a conn
    have valid : Valid ⟨E, ω' a, n, μ, K⟩ := ⟨hv.one_le_μ, hv.one_le_K, hv.n_nonneg⟩
    refine level_right valid fun y ys ye => conn x y ⟨face x hx, Or.inr (Or.inl hx)⟩
      ⟨ys, Or.inr (Or.inr ye)⟩
  have law : ∫⁻ a, F (G (o + v) (Law.conf h' a)) ∂P = ∫⁻ a, F (G (o + v) (Law.conf h a)) ∂P := by
    have m : Measurable fun V => F (G (o + v) V) := hF.comp (Gm _ ov)
    rw [← lintegral_map m (Law.measurable_conf h'), ← lintegral_map m (Law.measurable_conf h),
      Law.map_conf_eq h' h]
  have left : ∫⁻ a, F (G (o + v) (Law.conf h' a)) ∂P
      = ∫⁻ a, F (toRight ⟨E, ω a, n, μ, K⟩ o) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [Ge h' (o + v) ov] with a ha
    have s : toRight ⟨E, (fun z => z + v) '' ω a, n, μ, K⟩ (o + v)
        = toRight ⟨E, ω a, n, μ, K⟩ o :=
      toRight_shift (M := ⟨E, ω a, n, μ, K⟩) hE vr o
    rw [ha, s]
  have right : ∫⁻ a, F (G (o + v) (Law.conf h a)) ∂P
      = ∫⁻ a, F (toRight ⟨E, ω a, n, μ, K⟩ (o + v)) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [Ge h (o + v) ov] with a ha
    rw [ha]
  rw [← right, ← law, left]

/-! ### The integral over the delay -/

/-- The integral of the smaller of the two arrival times over the delay. -/
lemma integral_min_delay (x y B : ℝ) (hB : |x - y| ≤ B) :
    ∫ c in (-B)..B, min x (y + c) = 2 * B * x - (x - y + B) ^ 2 / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hB
  have B0 : 0 ≤ B := (abs_nonneg _).trans hB
  have cont : Continuous fun c => min x (y + c) :=
    continuous_const.min (continuous_const.add continuous_id)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := x - y)
    (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _)]
  have low : ∫ c in (-B)..(x - y), min x (y + c) = ∫ c in (-B)..(x - y), (y + c) := by
    refine intervalIntegral.integral_congr fun c hc => ?_
    rw [uIcc_of_le h1] at hc
    exact min_eq_right (by linarith [hc.2])
  have high : ∫ c in (x - y)..B, min x (y + c) = ∫ _ in (x - y)..B, x := by
    refine intervalIntegral.integral_congr fun c hc => ?_
    rw [uIcc_of_le h2] at hc
    exact min_eq_left (by linarith [hc.1])
  rw [low, high, intervalIntegral.integral_add
    (continuous_const.intervalIntegrable _ _) (by
      exact continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

end Cut
end ProximityRoutesKPZ
