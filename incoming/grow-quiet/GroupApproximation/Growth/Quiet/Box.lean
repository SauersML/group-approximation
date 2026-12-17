import GroupApproximation.Growth.Compare.Box
import GroupApproximation.Growth.Quiet.SmallTail

/-!
# The block around a window in a box

The clocks of the box act on intervals of at most `m` sites, and each site belongs to few of them.  So
the bounds on a line hold in the box, uniformly in the size of the box and in the two slopes.  Only the
rates of the clocks matter here, so the rule may act on any set of states.

* `exists_shortTime`: in a short time each site is touched on average at most `16 ^ (-m)` times.
* `smallTail_box`: long blocks, and blocks with many rings, are rare.
* `ringProb_end_le`: the block of a window in the middle half reaches an end of the box with
  probability at most `2 * 16 ^ (-N / 2)`.
-/

set_option autoImplicit false

open Filter Topology
open scoped ENNReal NNReal Nat

namespace GroupApproximation.Growth.Quiet

open Compare

/-! ## Far sites on a line -/

/-- The block reaches `r` sites beyond the window with probability at most `2 * 16 ^ (-r)`. -/
theorem ringProb_far_le {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] {adj : V → V → Prop}
    {supp : I → Finset V} {e : V → ℤ} {ρ : I → ℝ≥0} {m : ℕ} (he : Function.Injective e) (hm : 0 < m)
    (hadj : ∀ u v, adj u v → e v = e u + 1 ∨ e v = e u - 1)
    (hdiam : ∀ i, ∀ u ∈ supp i, ∀ v ∈ supp i, e v < e u + m)
    (hρ : ∀ v, ∑ i, (if v ∈ supp i then ρ i else 0) ≤ (1 / 16) ^ m) {W : Finset V} {z : ℤ}
    (hW : ∀ v ∈ W, z < e v ∧ e v ≤ z + m) (r : ℕ) :
    ringProb ρ (fun l ↦ ∃ v ∈ block adj supp W l, e v ≤ z - r ∨ z + m + r < e v) ≤
      ((2 * (1 / 16) ^ r : ℝ≥0) : ℝ≥0∞) := by
  calc _ ≤ ringMean ρ (fun l ↦ ind (∀ s : ℕ, s < r → HitAt supp e l (z - r + 1 + s)) +
          ind (∀ s : ℕ, s < r → HitAt supp e l (z + m + 1 + s))) := by
        rw [ringProb_eq]
        refine ringMean_mono fun l ↦ ?_
        by_cases h : ∃ v ∈ block adj supp W l, e v ≤ z - r ∨ z + m + r < e v
        · rw [ind_pos h]
          obtain ⟨v, hv, h1 | h1⟩ := h
          · have h2 : ∀ s : ℕ, s < r → HitAt supp e l (z - r + 1 + s) := fun s hs ↦
              (hitAt_of_mem_block hadj hW hv).1 _ (by omega) (by omega)
            exact (ind_pos h2).ge.trans le_self_add
          · have h2 : ∀ s : ℕ, s < r → HitAt supp e l (z + m + 1 + s) := fun s hs ↦
              (hitAt_of_mem_block hadj hW hv).2 _ (by omega) (by omega)
            exact (ind_pos h2).ge.trans le_add_self
        · rw [ind_neg h]
          exact zero_le
    _ = ringProb ρ (fun l ↦ ∀ s : ℕ, s < r → HitAt supp e l (z - r + 1 + s)) +
          ringProb ρ (fun l ↦ ∀ s : ℕ, s < r → HitAt supp e l (z + m + 1 + s)) :=
        ringMean_add _ _ _
    _ ≤ (((1 / 16) ^ r : ℝ≥0) : ℝ≥0∞) + (((1 / 16) ^ r : ℝ≥0) : ℝ≥0∞) :=
        add_le_add (ringProb_hitAt_le he hm hdiam hρ _ r) (ringProb_hitAt_le he hm hdiam hρ _ r)
    _ = ((2 * (1 / 16) ^ r : ℝ≥0) : ℝ≥0∞) := by rw [← ENNReal.coe_add, two_mul]

/-! ## How often a site of the box is touched -/

theorem stepUp_le_one (a : ℝ) : stepUp a ≤ 1 := by
  rw [stepUp, Real.cosh_eq, div_le_one (by positivity)]
  have h := Real.exp_pos (-a)
  linarith

/-- If at most `n` of the clocks have the property `P`, and each rings at most `c` times. -/
theorem sum_clocks_le {J : Type*} [Fintype J] (P : J → Prop) [DecidablePred P] (f : J → ℝ≥0)
    (c : ℝ≥0) (n : ℕ) (hf : ∀ j, f j ≤ c) (hP : ∀ s : Finset J, (∀ j ∈ s, P j) → s.card ≤ n) :
    ∑ j, (if P j then f j else 0) ≤ n * c := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_le_card_nsmul _ _ c fun j _ ↦ hf j).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul' (Nat.cast_le.2 (hP _ fun j hj ↦ (Finset.mem_filter.1 hj).2)) le_rfl

variable {Ω : Type*} {N m : ℕ}

/-- The clocks that touch a given site ring on average at most `d * (5 * (p + q) + m * k)` times. -/
theorem sum_support_le (R : Rings Ω (BoxClock N m)) (a b : ℝ) (p q k d : ℝ≥0)
    (hR : R.rate = (boxRule N m a b p q k).rate) (v : Site N) :
    ∑ i, (if v ∈ support N m i then hits R d i else 0) ≤ d * (5 * (p + q) + m * k) := by
  have e : hits R d = hits (boxRule N m a b p q k) d :=
    funext fun i ↦ congrArg (fun r : BoxClock N m → ℝ ↦ Real.toNNReal ((d : ℝ) * r i)) hR
  rw [e]
  -- one site
  have hone : ∀ s : Finset (Inner N), (∀ y ∈ s, y.1 - 1 < v.1 ∧ v.1 ≤ y.1) → s.card ≤ 1 := by
    intro s hs
    refine Finset.card_le_one.2 fun x hx y hy ↦ Subtype.ext ?_
    have h1 := hs x hx
    have h2 := hs y hy
    omega
  have b1 : ∑ y : Inner N, (if v ∈ support N m (Sum.inl (Sum.inl y)) then
      hits (boxRule N m a b p q k) d (Sum.inl (Sum.inl y)) else 0) ≤ (1 : ℕ) * (d * p) := by
    refine sum_clocks_le _ _ _ 1 (fun y ↦ ?_) fun s hs ↦ hone s fun y hy ↦ mem_support.1 (hs y hy)
    change Real.toNNReal ((d : ℝ) * (p : ℝ)) ≤ d * p
    exact le_of_eq (by rw [← NNReal.coe_mul, Real.toNNReal_coe])
  have b2 : ∑ y : Inner N, (if v ∈ support N m (Sum.inl (Sum.inr y)) then
      hits (boxRule N m a b p q k) d (Sum.inl (Sum.inr y)) else 0) ≤ (1 : ℕ) * (d * q) := by
    refine sum_clocks_le _ _ _ 1 (fun y ↦ ?_) fun s hs ↦ hone s fun y hy ↦ mem_support.1 (hs y hy)
    change Real.toNNReal ((d : ℝ) * (q : ℝ)) ≤ d * q
    exact le_of_eq (by rw [← NNReal.coe_mul, Real.toNNReal_coe])
  -- the ends
  have hend : ∀ (s : Bool) (x y : ℝ), x ≤ 1 → y ≤ 1 →
      Real.toNNReal ((d : ℝ) * if s then (p : ℝ) * x else (q : ℝ) * y) ≤ d * (p + q) := by
    intro s x y hx hy
    rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_mul, NNReal.coe_add]
    refine mul_le_mul_of_nonneg_left ?_ d.coe_nonneg
    have h1 := mul_le_of_le_one_right p.coe_nonneg hx
    have h2 := mul_le_of_le_one_right q.coe_nonneg hy
    have h3 := p.coe_nonneg
    have h4 := q.coe_nonneg
    split_ifs
    · linarith
    · linarith
  have htwo : ∀ s : Finset Bool, s.card ≤ 2 := fun s ↦
    (Finset.card_le_univ s).trans Fintype.card_bool.le
  have b3 : ∑ s : Bool, (if v ∈ support N m (Sum.inr (Sum.inl (Sum.inl s))) then
      hits (boxRule N m a b p q k) d (Sum.inr (Sum.inl (Sum.inl s))) else 0) ≤
        (2 : ℕ) * (d * (p + q)) :=
    sum_clocks_le _ _ _ 2 (fun s ↦ hend s (stepUp (-a)) (stepUp a) (stepUp_le_one _)
      (stepUp_le_one _)) fun s _ ↦ htwo s
  have b4 : ∑ s : Bool, (if v ∈ support N m (Sum.inr (Sum.inl (Sum.inr s))) then
      hits (boxRule N m a b p q k) d (Sum.inr (Sum.inl (Sum.inr s))) else 0) ≤
        (2 : ℕ) * (d * (p + q)) :=
    sum_clocks_le _ _ _ 2 (fun s ↦ hend s (stepUp b) (stepUp (-b)) (stepUp_le_one _)
      (stepUp_le_one _)) fun s _ ↦ htwo s
  -- the windows
  have b5 : ∑ w : Place N m × Equiv.Perm (Fin (m + 1)), (if v ∈ support N m (Sum.inr (Sum.inr w)) then
      hits (boxRule N m a b p q k) d (Sum.inr (Sum.inr w)) else 0) ≤
        ((m * (m + 1)! : ℕ) : ℝ≥0) * (d * (k / ((m + 1)! : ℝ≥0))) := by
    refine sum_clocks_le _ _ _ _ (fun w ↦ ?_) fun s hs ↦ ?_
    · change Real.toNNReal ((d : ℝ) * ((k : ℝ) / ((m + 1)! : ℝ))) ≤ _
      refine Real.toNNReal_le_iff_le_coe.2 (le_of_eq ?_)
      rw [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
    · have h1 : s.card ≤ ((Finset.Ico (v.1 - m) v.1) ×ˢ
          (Finset.univ : Finset (Equiv.Perm (Fin (m + 1))))).card := by
        refine Finset.card_le_card_of_injOn (fun w ↦ (w.1.1, w.2)) (fun w hw ↦ ?_) ?_
        · have h2 : w.1.1 < v.1 ∧ v.1 ≤ w.1.1 + m := mem_support.1 (hs w (Finset.mem_coe.1 hw))
          have h3 : v.1 - m ≤ w.1.1 := by omega
          exact Finset.mem_coe.2 (Finset.mem_product.2
            ⟨Finset.mem_Ico.2 ⟨h3, h2.1⟩, Finset.mem_univ _⟩)
        · intro w _ w' _ h
          have h3 : (w.1.1, w.2) = (w'.1.1, w'.2) := h
          exact Prod.ext (Subtype.ext (congrArg Prod.fst h3)) (congrArg Prod.snd h3)
      rw [Finset.card_product, Int.card_Ico, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin] at h1
      refine h1.trans (Nat.mul_le_mul_right _ ?_)
      omega
  have hF : ((m + 1)! : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have e5 : ((m * (m + 1)! : ℕ) : ℝ≥0) * (d * (k / ((m + 1)! : ℝ≥0))) = m * (d * k) := by
    have h1 : ((m + 1)! : ℝ≥0) * (k / ((m + 1)! : ℝ≥0)) = k := by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hF]
    calc _ = (m : ℝ≥0) * (d * (((m + 1)! : ℝ≥0) * (k / ((m + 1)! : ℝ≥0)))) := by
          rw [Nat.cast_mul]
          ring
      _ = _ := by rw [h1]
  rw [e5] at b5
  simp only [Fintype.sum_sum_type]
  refine (add_le_add (add_le_add b1 b2) (add_le_add (add_le_add b3 b4) b5)).trans (le_of_eq ?_)
  push_cast
  ring

/-- In a short time each site is touched on average at most `16 ^ (-m)` times, for all sizes of the
box and all slopes at once. -/
theorem exists_shortTime (m : ℕ) {p q k : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {Ω : Type*} (N : ℕ) (R : Rings Ω (BoxClock N m)) (a b δ : ℝ),
      R.rate = (boxRule N m a b p q k).rate → 0 ≤ δ → δ ≤ δ₀ → ∀ v : Site N,
        ∑ i, (if v ∈ support N m i then hits R δ i else 0) ≤ (1 / 16) ^ m := by
  lift p to ℝ≥0 using hp
  lift q to ℝ≥0 using hq
  lift k to ℝ≥0 using hk
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, c = 5 * (p + q) + m * k := ⟨_, rfl⟩
  have hc1 : 0 < c + 1 := lt_of_lt_of_le one_pos le_add_self
  have h16 : (0 : ℝ≥0) < (1 / 16) ^ m := pow_pos (NNReal.coe_pos.1 (by norm_num)) m
  refine ⟨(((1 / 16) ^ m / (c + 1) : ℝ≥0) : ℝ), NNReal.coe_pos.2 (div_pos h16 hc1), ?_⟩
  intro Ω N R a b δ hR hδ hδ₀ v
  lift δ to ℝ≥0 using hδ
  refine (sum_support_le R a b p q k δ hR v).trans ?_
  rw [← hc]
  calc δ * c ≤ (1 / 16) ^ m / (c + 1) * (c + 1) :=
        mul_le_mul' (NNReal.coe_le_coe.1 hδ₀) le_self_add
    _ = (1 / 16) ^ m := div_mul_cancel₀ _ hc1.ne'

/-! ## The block in the box -/

theorem support_nonempty (hN : 0 < N) (hm : 0 < m) (i : BoxClock N m) : (support N m i).Nonempty := by
  have h1 := reachOf_bounds hN hm i
  exact ⟨⟨(reachOf N m i).2, Finset.mem_Icc.2 (by omega)⟩, mem_support.2 ⟨h1.2.1, le_rfl⟩⟩

theorem support_diam (hN : 0 < N) (hm : 0 < m) (i : BoxClock N m) :
    ∀ u ∈ support N m i, ∀ v ∈ support N m i, v.1 < u.1 + m := by
  intro u hu v hv
  have h1 := reachOf_bounds hN hm i
  have h2 := mem_support.1 hu
  have h3 := mem_support.1 hv
  omega

/-- **The tails of the block in the box**, for the windows `{x + 1, ..., x + m}` in the middle half.
The bound does not depend on the size of the box, the slopes, the rates or the admissible blocks. -/
theorem smallTail_box (m : ℕ) (hm : 0 < m) (A : ℝ≥0) :
    ∃ η : ℕ → ℝ≥0, Tendsto η atTop (𝓝 0) ∧
      ∀ {Ω : Type*} (N : ℕ) (R : Rings Ω (BoxClock N m)) (δ : ℝ) (adm : Finset (Site N) → Prop)
        (M : ℕ → ℝ≥0∞), 0 < N →
        (∀ v : Site N, ∑ i, (if v ∈ support N m i then hits R δ i else 0) ≤ (1 / 16) ^ m) →
        (∀ n, M n ≤ A * 2 ^ n) → ∀ K,
          SmallTail (Near (N := N)) R (support N m) adm
            (fun x : Place N m ↦ sites N x.1 (x.1 + m)) δ M K (η K) := by
  obtain ⟨η, hη, h⟩ := smallTail_line m hm A
  refine ⟨η, hη, fun N R δ adm M hN hδ hM K ↦ ?_⟩
  exact h (fun v : Site N ↦ v.1) (Near (N := N)) R (support N m) adm
    (fun x : Place N m ↦ sites N x.1 (x.1 + m)) (fun x ↦ x.1) δ M Subtype.val_injective
    (fun _ _ h1 ↦ h1) (support_nonempty hN hm) (support_diam hN hm) Subtype.val_injective
    (fun _ _ h1 ↦ mem_sites.1 h1) hM hδ K

/-- The block of a window in the middle half reaches an end of the box with small probability. -/
theorem ringProb_end_le (hN : 0 < N) (hm : 0 < m) {R : Rings Ω (BoxClock N m)} {δ : ℝ}
    (hδ : ∀ v : Site N, ∑ i, (if v ∈ support N m i then hits R δ i else 0) ≤ (1 / 16) ^ m)
    (x : Place N m) :
    ringProb (hits R δ) (fun l ↦
        ∃ v ∈ block (Near (N := N)) (support N m) (sites N x.1 (x.1 + m)) l,
          v.1 = -(N : ℤ) ∨ v.1 = N) ≤ ((2 * (1 / 16) ^ (N / 2) : ℝ≥0) : ℝ≥0∞) := by
  have hx := Finset.mem_Icc.1 x.2
  refine le_trans (ringProb_mono fun l ↦ ?_) (ringProb_far_le (e := fun v : Site N ↦ v.1)
    Subtype.val_injective hm (fun _ _ h1 ↦ h1) (support_diam hN hm) hδ
    (W := sites N x.1 (x.1 + m)) (z := x.1) (fun _ h1 ↦ mem_sites.1 h1) (N / 2))
  rintro ⟨v, hv, h1⟩
  exact ⟨v, hv, by omega⟩

end GroupApproximation.Growth.Quiet
