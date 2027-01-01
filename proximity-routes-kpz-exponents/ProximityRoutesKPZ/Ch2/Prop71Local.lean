/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Routes
public import ProximityRoutesKPZ.Void
public import ProximityRoutesKPZ.Fence
public import ProximityRoutesKPZ.Geometry
public import ProximityRoutesKPZ.Ch2.Shape
public import ProximityRoutesKPZ.Ch2.Prop71Site
public import ProximityRoutesKPZ.Ch2.Prop71Path

/-!
# Bad places are rare

A place is bad if the network near it is not dense, or does not have the limit shape, or if few
fillings of the highway give a good configuration. Each of these depends on the points near the
place, and each is rare. So a long walk on the grid meets few bad places.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric ProbabilityTheory Filter Real
open scoped Nat ENNReal Topology

namespace ProximityRoutesKPZ
namespace P71

variable {E : Set ℂ → ℂ → ℂ → Prop} {V W : Set ℂ} {u v z : ℂ}

/-! ### Edges in dense regions -/

/-- Removing points keeps edges. -/
lemma edge_mono (hE : IsNetworkRule E) (hWV : W ⊆ V) (h : E V u v) : E W u v := by
  rcases hE with ⟨T, _, rfl⟩ | rfl
  · exact ⟨h.1, h.2.mono_right hWV⟩
  · obtain ⟨hne, o, ρ, h1, h2, hd⟩ := h
    exact ⟨hne, o, ρ, h1, h2, hd.mono_right hWV⟩

/-- An edge which passes through a dense region is short. -/
lemma short_of_seg (hE : IsNetworkRule E) {R0 D : ℝ} (hD : 0 < D)
    (dense : ∀ c, dist c z ≤ R0 → ∃ a ∈ V, dist a c < D / 4) {p : ℂ} (hp : p ∈ segment ℝ u v)
    (hpz : dist p z ≤ R0 - D) (huv : E V u v) : dist u v < D := by
  by_contra hc
  rw [not_lt] at hc
  have hd : 0 < dist u v := hD.trans_le hc
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨τ, ⟨τ0, τ1⟩, rfl⟩ := hp
  set k : ℝ := D / 2 / dist u v with hk
  have k0 : 0 ≤ k := by positivity
  have k2 : k ≤ 1 / 2 := by rw [hk, div_le_iff₀ hd]; linarith
  have kd : k * dist u v = D / 2 := div_mul_cancel₀ _ hd.ne'
  set σ : ℝ := max k (min τ (1 - k)) with hσ
  have s1 : k ≤ σ := le_max_left _ _
  have s2 : σ ≤ 1 - k := max_le (by linarith) (min_le_right _ _)
  have s3 : |σ - τ| ≤ k := by
    rw [abs_le]
    rcases le_total τ k with h | h
    · have : σ = k := max_eq_left ((min_le_left _ _).trans h)
      constructor <;> linarith
    rcases le_total τ (1 - k) with h' | h'
    · have : σ = τ := by rw [hσ, min_eq_left h', max_eq_right h]
      constructor <;> linarith
    · have : σ = 1 - k := by rw [hσ, min_eq_right h', max_eq_right (by linarith)]
      constructor <;> linarith
  set q : ℂ := AffineMap.lineMap u v σ with hq
  have qseg : q ∈ segment ℝ u v := by
    rw [segment_eq_image_lineMap]
    exact ⟨σ, ⟨k0.trans s1, s2.trans (by linarith)⟩, rfl⟩
  have qu : D / 2 ≤ dist q u := by
    rw [hq, dist_lineMap_left, Real.norm_of_nonneg (k0.trans s1), ← kd]
    exact mul_le_mul_of_nonneg_right s1 dist_nonneg
  have qv : D / 2 ≤ dist q v := by
    rw [hq, dist_lineMap_right, Real.norm_of_nonneg (by linarith), ← kd]
    exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  have qp : dist q (AffineMap.lineMap u v τ) ≤ D / 2 := by
    rw [hq, dist_lineMap_lineMap, Real.dist_eq, ← kd]
    exact mul_le_mul_of_nonneg_right s3 dist_nonneg
  obtain ⟨c, hc1, hc2⟩ := Fence.empty_near hE huv qseg (t := D / 2) (by linarith) qu qv
  have cz : dist c z ≤ R0 := by
    have := dist_triangle4 c q (AffineMap.lineMap u v τ) z
    linarith
  obtain ⟨a, ha, had⟩ := dense c cz
  exact disjoint_left.1 hc2 (mem_ball.2 (by linarith)) ha

/-- In a dense region, an edge of the restricted set is an edge of the whole set. -/
lemma restrict_edge (hE : IsNetworkRule E) {R0 D R : ℝ} (hD : 0 < D)
    (dense : ∀ c, dist c z ≤ R0 → ∃ a ∈ V, dist a c < D / 4) (hR : R0 + 2 * D ≤ R)
    (hu : dist u z ≤ R0 - D) (h : E (V ∩ closedBall z R) u v) : E V u v := by
  have dW : ∀ c, dist c z ≤ R0 → ∃ a ∈ V ∩ closedBall z R, dist a c < D / 4 := by
    intro c hc
    obtain ⟨a, ha, had⟩ := dense c hc
    refine ⟨a, ⟨ha, mem_closedBall.2 ?_⟩, had⟩
    have := dist_triangle a c z
    linarith
  have short : dist u v < D := short_of_seg hE hD dW (left_mem_segment ℝ u v) hu h
  have back : ∀ p, p ∈ V → dist p u < D → p ∈ V ∩ closedBall z R := by
    intro p hp hpu
    refine ⟨hp, mem_closedBall.2 ?_⟩
    have := dist_triangle p u z
    linarith
  rcases hE with ⟨T, hT, rfl⟩ | rfl
  · obtain ⟨hne, hdisj⟩ := h
    refine ⟨hne, disjoint_left.2 fun p hp hpV => ?_⟩
    have lune := region_subset_lune hT hne hp
    have l1 := mem_ball.1 lune.1
    exact disjoint_left.1 hdisj hp (back p hpV (l1.trans short))
  · obtain ⟨hne, o, ρ, h1, h2, hdisj⟩ := h
    refine ⟨hne, o, ρ, h1, h2, disjoint_left.2 fun p hp hpV => ?_⟩
    have small : ρ < D / 4 := by
      by_contra hc
      rw [not_lt] at hc
      have ρ0 : 0 < ρ := lt_of_lt_of_le (by linarith) hc
      set t : ℝ := D / 4 / ρ with ht
      have t0 : 0 ≤ t := by positivity
      have t1 : t ≤ 1 := by rw [ht, div_le_one ρ0]; exact hc
      have tρ : t * ρ = D / 4 := div_mul_cancel₀ _ ρ0.ne'
      set q : ℂ := AffineMap.lineMap u o t with hq
      have uo : dist u o = ρ := by rw [dist_comm]; exact h1
      have qu : dist q u = D / 4 := by
        rw [hq, dist_lineMap_left, Real.norm_of_nonneg t0, uo, tρ]
      have qo : dist q o = ρ - D / 4 := by
        rw [hq, dist_lineMap_right, Real.norm_of_nonneg (by linarith), uo, sub_mul, one_mul, tρ]
      have qz : dist q z ≤ R0 := by
        have := dist_triangle q u z
        linarith
      obtain ⟨a, ha, had⟩ := dW q qz
      refine disjoint_left.1 hdisj (mem_ball.2 ?_) ha
      have := dist_triangle a q o
      linarith
    have : dist p u < D := by
      have := dist_triangle p o u
      rw [h1] at this
      have := mem_ball.1 hp
      linarith
    exact disjoint_left.1 hdisj hp (back p hpV this)

/-- The nearest point to a point of the set is that point. -/
lemma nearest_self (hu : u ∈ V) : nearest V u = {u} := by
  refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 ⟨hu, fun a _ => by
    rw [dist_self]; exact dist_nonneg⟩)
  have := hx.2 u hu
  rw [dist_self] at this
  exact (dist_le_zero.1 this).symm

lemma routeDist_le {s t : Set ℂ} {l : List ℂ} (h : Connects E V s t l) :
    routeDist E V s t ≤ pathLength l :=
  csInf_le ⟨0, by rintro _ ⟨l, -, rfl⟩; exact pathLength_nonneg l⟩ ⟨l, h, rfl⟩

lemma connects_singleton {l : List ℂ} (h1 : ∀ a ∈ l, a ∈ V) (h2 : l.IsChain (E V))
    (h3 : l.head? = some u) (h4 : l.getLast? = some v) : Connects E V {u} {v} l :=
  ⟨h1, h2, ⟨u, rfl, h3⟩, ⟨v, rfl, h4⟩⟩

/-! ### The limit shape near a place -/

/-- The restriction to the ball which matters for a place. -/
noncomputable def near' (V : Set ℂ) (z : ℂ) (μ : ℝ) (r : ℕ) : Set ℂ := V ∩ closedBall z (20 * μ * r)

/-- The shape of the network fails near `z`. -/
noncomputable def BadW (E : Set ℂ → ℂ → ℂ → Prop) (μ δ : ℝ) (r : ℕ) (z : ℂ) (W : Set ℂ) : Prop :=
  ∃ u ∈ W, ∃ v ∈ W, dist u z ≤ 3 * r ∧ dist v z ≤ 3 * r ∧
    δ * μ * r < |routeDist E W {u} {v} - μ * dist u v|

/-- Every disc of radius `D / 4` near `z` holds a point. -/
noncomputable def Dense12 (V : Set ℂ) (z : ℂ) (μ : ℝ) (r : ℕ) : Prop :=
  ∀ c, dist c z ≤ 12 * μ * r → ∃ a ∈ V, dist a c < Dr r / 4

variable {μ δ : ℝ} {r : ℕ}

lemma finite_near' (hV : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite) (z : ℂ) (μ : ℝ) (r : ℕ) :
    (near' V z μ r).Finite := by
  refine (hV (‖z‖ + 20 * μ * r)).subset fun a ha => ⟨ha.1, mem_closedBall_zero_iff.2 ?_⟩
  have := mem_closedBall.1 ha.2
  rw [dist_eq_norm] at this
  have := norm_le_norm_add_norm_sub' a z
  linarith

/-- A route of length at most `7 μ r` from near `z` stays near `z`. -/
lemma stays {l : List ℂ} (hμ : 1 ≤ μ) (hu : dist u z ≤ 3 * r) (h : l.head? = some u)
    (hl : pathLength l ≤ 8 * μ * r) : ∀ a ∈ l, dist a z ≤ 11 * μ * r := by
  intro a ha
  have h1 := dist_le_pathLength_of_mem l u a h ha
  have h2 := dist_triangle a u z
  rw [dist_comm a u] at h2
  have : 3 * (r : ℝ) ≤ 3 * μ * r := by
    have := mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    linarith
  linarith

/-- A short route of `V` is a route of the restricted set. -/
lemma to_near (hE : IsNetworkRule E) (hμ : 1 ≤ μ) {l : List ℂ} (hu : dist u z ≤ 3 * r)
    (hm : ∀ a ∈ l, a ∈ V) (hc : l.IsChain (E V)) (h3 : l.head? = some u)
    (h4 : l.getLast? = some v) (hl : pathLength l ≤ 8 * μ * r) :
    Connects E (near' V z μ r) {u} {v} l := by
  refine connects_singleton (fun a ha => ⟨hm a ha, mem_closedBall.2 ?_⟩)
    (hc.imp fun _ _ h => edge_mono hE inter_subset_left h) h3 h4
  have := stays hμ hu h3 hl a ha
  have : 0 ≤ μ * r := mul_nonneg (zero_le_one.trans hμ) (Nat.cast_nonneg r)
  linarith

/-- A short route of the restricted set is a route of `V`, if `V` is dense. -/
lemma of_near (hE : IsNetworkRule E) (hμ : 1 ≤ μ) (L : Large r) (hd : Dense12 V z μ r)
    {l : List ℂ} (hu : dist u z ≤ 3 * r) (h : Connects E (near' V z μ r) {u} {v} l)
    (hl : pathLength l ≤ 8 * μ * r) : Connects E V {u} {v} l := by
  have h3 : l.head? = some u := by
    obtain ⟨x, hx, h⟩ := h.head
    rwa [mem_singleton_iff.1 hx] at h
  have h4 : l.getLast? = some v := by
    obtain ⟨x, hx, h⟩ := h.last
    rwa [mem_singleton_iff.1 hx] at h
  have D0 : 0 < Dr r := by linarith [L.D]
  have rμ : (r : ℝ) ≤ μ * r := le_mul_of_one_le_left (Nat.cast_nonneg r) hμ
  have Dr100 := L.Dsmall
  refine connects_singleton (fun a ha => (h.mem a ha).1) ?_ h3 h4
  refine h.chain.imp_of_mem_imp fun a b ha _ hab => ?_
  refine restrict_edge hE (R0 := 12 * μ * r) (D := Dr r) (R := 20 * μ * r) D0 hd ?_ ?_ hab
  · linarith
  · have := stays hμ hu h3 hl a ha
    linarith

/-- If the shape holds near `z`, there is a route of about the right length... -/
lemma upper_of_good (hE : IsNetworkRule E) (hμ : 1 ≤ μ) (hδ : δ ≤ 1 / 2) (L : Large r)
    (hV : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite) (hd : Dense12 V z μ r)
    (hg : ¬ BadW E μ δ r z (near' V z μ r)) (hu : u ∈ V) (hv : v ∈ V)
    (huz : dist u z ≤ 3 * r) (hvz : dist v z ≤ 3 * r) :
    ∃ l : List ℂ, l.IsChain (E V) ∧ (∀ a ∈ l, a ∈ V) ∧ l.head? = some u ∧
      l.getLast? = some v ∧ pathLength l ≤ μ * dist u v + δ * μ * r + 1 := by
  have r1 := L.r1
  have rμ : (r : ℝ) ≤ μ * r := le_mul_of_one_le_left (Nat.cast_nonneg r) hμ
  have mem : ∀ a ∈ V, dist a z ≤ 3 * r → a ∈ near' V z μ r := fun a ha h =>
    ⟨ha, mem_closedBall.2 (by linarith)⟩
  have uW := mem u hu huz
  have vW := mem v hv hvz
  have sh : |routeDist E (near' V z μ r) {u} {v} - μ * dist u v| ≤ δ * μ * r := by
    by_contra h
    exact hg ⟨u, uW, v, vW, huz, hvz, not_le.1 h⟩
  rw [abs_le] at sh
  have ne0 : {l | Connects E (near' V z μ r) {u} {v} l}.Nonempty :=
    exists_route_of_finite hE (finite_near' hV z μ r) uW vW
  have ne := ne0.image pathLength
  obtain ⟨_, ⟨l, hl, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt ne
    (show routeDist E (near' V z μ r) {u} {v} < routeDist E (near' V z μ r) {u} {v} + 1 by
      linarith)
  have duv : dist u v ≤ 6 * r := by
    have := dist_triangle_right u v z
    linarith
  have le : pathLength l ≤ μ * dist u v + δ * μ * r + 1 := by linarith [sh.2]
  have le8 : pathLength l ≤ 8 * μ * r := by
    have a : μ * dist u v ≤ μ * (6 * r) := mul_le_mul_of_nonneg_left duv (by linarith)
    have b : δ * μ * r ≤ 1 / 2 * (μ * r) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hδ (by linarith)
    have c : (1 : ℝ) ≤ μ * r := r1.trans rμ
    linarith
  have c := of_near hE hμ L hd huz hl le8
  refine ⟨l, c.chain, c.mem, ?_, ?_, le⟩
  · obtain ⟨x, hx, h⟩ := c.head
    rwa [mem_singleton_iff.1 hx] at h
  · obtain ⟨x, hx, h⟩ := c.last
    rwa [mem_singleton_iff.1 hx] at h

/-- ... and no route is much shorter. -/
lemma lower_of_good (hE : IsNetworkRule E) (hμ : 1 ≤ μ) (hδ : 0 ≤ δ)
    (hg : ¬ BadW E μ δ r z (near' V z μ r)) {l : List ℂ} (hc : l.IsChain (E V))
    (hm : ∀ a ∈ l, a ∈ V) (h3 : l.head? = some u) (h4 : l.getLast? = some v)
    (huz : dist u z ≤ 3 * r) (hvz : dist v z ≤ 3 * r) :
    μ * dist u v - δ * μ * r ≤ pathLength l := by
  have μ0 : 0 ≤ μ := zero_le_one.trans hμ
  have p0 : 0 ≤ δ * μ * r := mul_nonneg (mul_nonneg hδ μ0) (Nat.cast_nonneg r)
  have duv : dist u v ≤ 6 * r := by
    have := dist_triangle_right u v z
    linarith
  have a : μ * dist u v ≤ μ * (6 * r) := mul_le_mul_of_nonneg_left duv μ0
  by_cases hl : pathLength l ≤ 8 * μ * r
  swap
  · have : 0 ≤ μ * r := mul_nonneg μ0 (Nat.cast_nonneg r)
    rw [not_le] at hl
    linarith
  have c := to_near hE hμ huz hm hc h3 h4 hl
  have uW : u ∈ near' V z μ r := c.mem u (List.mem_of_mem_head? h3)
  have vW : v ∈ near' V z μ r := c.mem v (List.mem_of_mem_getLast? h4)
  have sh : |routeDist E (near' V z μ r) {u} {v} - μ * dist u v| ≤ δ * μ * r := by
    by_contra h
    exact hg ⟨u, uW, v, vW, huz, hvz, not_le.1 h⟩
  rw [abs_le] at sh
  linarith [sh.1, routeDist_le c]

/-! ### The probability of a failure of the shape -/

/-- The number of grid steps. -/
noncomputable def ng (μ : ℝ) (r : ℕ) : ℕ := ⌈208 * μ * r / Dr r⌉₊ + 1

/-- The grid condition which makes the region dense. -/
noncomputable def Grid12 (z : ℂ) (μ : ℝ) (r : ℕ) : Set Law.Config :=
  {V | ∀ k ∈ box (ng μ r), (V.1 ∩ ball (gp (Dr r / 16) z k) (Dr r / 16)).ncard ≠ 0}

lemma measurableSet_Grid12 (z : ℂ) (μ : ℝ) (r : ℕ) : MeasurableSet (Grid12 z μ r) := by
  have e : Grid12 z μ r = ⋂ k ∈ box (ng μ r), {V : Law.Config |
      (V.1 ∩ ball (gp (Dr r / 16) z k) (Dr r / 16)).ncard ∈ ({0}ᶜ : Set ℕ)} := by
    ext V
    simp [Grid12]
  rw [e]
  exact Finset.measurableSet_biInter _ fun k _ =>
    measurableSet_count measurableSet_ball isBounded_ball _

lemma dense_of_Grid12 {V : Law.Config} (hμ : 1 ≤ μ) (L : Large r) (h : V ∈ Grid12 z μ r) :
    Dense12 V.1 z μ r := by
  intro c hc
  have D0 : 0 < Dr r := by linarith [L.D]
  have hn : 12 * μ * r / (Dr r / 16) + 1 ≤ (ng μ r : ℝ) := by
    unfold ng
    push_cast
    have := Nat.le_ceil (208 * μ * r / Dr r)
    have e : 12 * μ * r / (Dr r / 16) = 192 * μ * r / Dr r := by
      rw [div_div_eq_mul_div]
      ring
    have : 192 * μ * r / Dr r ≤ 208 * μ * r / Dr r := by
      refine div_le_div_of_nonneg_right ?_ D0.le
      have : 0 ≤ μ * r := mul_nonneg (by linarith) (Nat.cast_nonneg r)
      linarith
    linarith
  obtain ⟨k, hk, hd⟩ := exists_gp (s := Dr r / 16) (by linarith) hn hc
  obtain ⟨a, ha⟩ := nonempty_of_ncard_ne_zero (h k hk)
  refine ⟨a, ha.1, ?_⟩
  have := dist_triangle_right a c (gp (Dr r / 16) z k)
  have := mem_ball.1 ha.2
  linarith

variable {Q : Measure Law.Config} [IsProbabilityMeasure Q]

lemma prob_Grid12 (hQ : IsPoissonProcess Q fun V : Law.Config => V.1) (hμ : 1 ≤ μ) (L : Large r)
    (z : ℂ) : Q (Grid12 z μ r)ᶜ ≤ ENNReal.ofReal (36 * μ ^ 2 / r) := by
  have D0 := L.D
  have r1 := L.r1
  have r0 : (0 : ℝ) < r := by linarith
  have one : ∀ k, Q {V : Law.Config |
      (V.1 ∩ ball (gp (Dr r / 16) z k) (Dr r / 16)).ncard = 0}
        ≤ ENNReal.ofReal ((1 / r : ℝ) ^ 3) := by
    intro k
    rw [measure_void hQ (A := ball (gp (Dr r / 16) z k) (Dr r / 16)) measurableSet_ball
      isBounded_ball]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← inv_cube L]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [volume_ball_toReal _ (by linarith),
      ENNReal.toReal_ofReal (mul_nonneg pi_pos.le (sq_nonneg _))]
    have h3 := pi_gt_three
    have a : 3 * Dr r ≤ 3 * (Dr r / 16) ^ 2 := by nlinarith
    exact a.trans (mul_le_mul_of_nonneg_right h3.le (sq_nonneg _))
  have sub : (Grid12 z μ r)ᶜ ⊆ ⋃ k ∈ box (ng μ r), {V : Law.Config |
      (V.1 ∩ ball (gp (Dr r / 16) z k) (Dr r / 16)).ncard = 0} := by
    intro V hV
    simp only [Grid12, mem_compl_iff, mem_setOf_eq, not_forall, not_not] at hV
    obtain ⟨k, hk, h⟩ := hV
    exact mem_iUnion₂.2 ⟨k, hk, h⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun k _ => one k).trans ?_
  rw [Finset.sum_const, card_box, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have μr : 1 ≤ μ * r := one_le_mul_of_one_le_of_one_le hμ r1
  have hn : (ng μ r : ℝ) ≤ 208 * μ * r / Dr r + 2 := by
    unfold ng
    push_cast
    have := (Nat.ceil_lt_add_one (show 0 ≤ 208 * μ * r / Dr r by
      exact div_nonneg (by linarith) (by linarith))).le
    linarith
  have h2 : 208 * μ * r / Dr r ≤ μ * r / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left D0 (show 0 ≤ μ * r by linarith)
    linarith
  have h3 : ((2 * ng μ r + 1 : ℕ) : ℝ) ≤ 6 * (μ * r) := by
    push_cast; linarith
  have h4 : (((2 * ng μ r + 1) ^ 2 : ℕ) : ℝ) ≤ (6 * (μ * r)) ^ 2 := by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
  refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

/-- The restricted shape fails with small probability, and the failure is a local event. -/
lemma exists_badShape (hQ : IsPoissonProcess Q fun V : Law.Config => V.1) (hE : IsNetworkRule E)
    (hμ : 1 ≤ μ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (L : Large r)
    (h9 : (r : ℝ) ^ (9 / 10 : ℝ) ≤ δ * r) (z : ℂ) {β : ℝ≥0∞}
    (hshape : Q {V : Law.Config | ¬ ∀ u ∈ V.1, ∀ v ∈ V.1, dist u z ≤ 3 * r → dist v z ≤ 3 * r →
        |Ch2.cst E μ V.1 u v - dist u v| ≤ (r : ℝ) ^ (9 / 10 : ℝ)} ≤ β) :
    ∃ t : Set Law.Config, MeasurableSet t ∧
      Dep (closedBall z (20 * μ * r)) (· ∈ t) ∧
      (∀ V : Law.Config, BadW E μ δ r z (near' V.1 z μ r) → V ∈ t) ∧
      Q t ≤ ENNReal.ofReal (36 * μ ^ 2 / r) + β := by
  set s : Set Law.Config := {V | BadW E μ δ r z (near' V.1 z μ r)} with hs
  have ds : Dep (closedBall z (20 * μ * r)) (· ∈ s) := by
    intro V W e
    change BadW E μ δ r z (near' V.1 z μ r) = BadW E μ δ r z (near' W.1 z μ r)
    unfold near'
    rw [e]
  set N : Set Law.Config := {V | ¬ ∀ u ∈ V.1, ∀ v ∈ V.1, ∃ l, Connects E V.1 {u} {v} l ∧
    pathLength l = routeDist E V.1 {u} {v}} with hN
  have N0 : Q N = 0 := by
    refine ae_iff.1 ?_
    filter_upwards [hQ.ae_exists_shortest hE] with V hV u hu v hv
    have := hV ∅ finite_empty {u} {v} (finite_singleton u) (by simpa using hu)
      (by simpa using hv) (singleton_nonempty u) (singleton_nonempty v)
    rwa [union_empty] at this
  set s' : Set Law.Config := (Grid12 z μ r)ᶜ ∪ {V : Law.Config | ¬ ∀ u ∈ V.1, ∀ v ∈ V.1,
      dist u z ≤ 3 * r → dist v z ≤ 3 * r →
        |Ch2.cst E μ V.1 u v - dist u v| ≤ (r : ℝ) ^ (9 / 10 : ℝ)} ∪ N with hs'
  have sub : s ⊆ s' := by
    intro V hV
    by_contra hc
    rw [hs'] at hc
    simp only [mem_union, not_or] at hc
    obtain ⟨⟨hg, hsh⟩, hN'⟩ := hc
    have hg' : V ∈ Grid12 z μ r := not_not.1 hg
    have hd := dense_of_Grid12 hμ L hg'
    have hsh' := not_not.1 hsh
    have hr' := not_not.1 hN'
    obtain ⟨u, hu, v, hv, huz, hvz, hbad⟩ := hV
    have μ0 : 0 < μ := one_pos.trans_le hμ
    have h1 := hsh' u hu.1 v hv.1 huz hvz
    rw [Ch2.cst, Rate.T, nearest_self hu.1, nearest_self hv.1] at h1
    have h2 : |routeDist E V.1 {u} {v} - μ * dist u v| ≤ δ * μ * r := by
      have e : routeDist E V.1 {u} {v} - μ * dist u v
          = μ * (routeDist E V.1 {u} {v} / μ - dist u v) := by field_simp
      rw [e, abs_mul, abs_of_pos μ0, show δ * μ * r = μ * (δ * r) by ring]
      exact mul_le_mul_of_nonneg_left (h1.trans h9) μ0.le
    have rμ : (r : ℝ) ≤ μ * r := le_mul_of_one_le_left (Nat.cast_nonneg r) hμ
    have duv : dist u v ≤ 6 * r := by
      have := dist_triangle_right u v z
      linarith
    have dμ : μ * dist u v ≤ μ * (6 * r) := mul_le_mul_of_nonneg_left duv μ0.le
    have δμ : δ * μ * r ≤ 1 / 2 * (μ * r) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hδ (by linarith [L.r1])
    have le7 : routeDist E V.1 {u} {v} ≤ 7 * μ * r := by
      have := (abs_le.1 h2).2
      have := L.r1
      linarith
    have eq : routeDist E (near' V.1 z μ r) {u} {v} = routeDist E V.1 {u} {v} := by
      obtain ⟨l, hl, hlen⟩ := hr' u hu.1 v hv.1
      have h3 : l.head? = some u := by
        obtain ⟨x, hx, h⟩ := hl.head
        rwa [mem_singleton_iff.1 hx] at h
      have h4 : l.getLast? = some v := by
        obtain ⟨x, hx, h⟩ := hl.last
        rwa [mem_singleton_iff.1 hx] at h
      have c := to_near hE hμ huz hl.mem hl.chain h3 h4 (by
        have := L.r1
        linarith)
      refine le_antisymm (hlen ▸ routeDist_le c) (le_csInf ⟨_, l, c, rfl⟩ ?_)
      rintro _ ⟨l', hl', rfl⟩
      by_cases h : pathLength l' ≤ 8 * μ * r
      · exact routeDist_le (of_near hE hμ L hd huz hl' h)
      · have := L.r1
        rw [not_le] at h
        linarith
    rw [eq] at hbad
    exact absurd h2 (not_le.2 hbad)
  obtain ⟨t, tm, dt, st, tle⟩ := exists_local hQ (B := closedBall z (20 * μ * r))
    measurableSet_closedBall ds (sub.trans (subset_toMeasurable Q s'))
    (measurableSet_toMeasurable Q s')
  refine ⟨t, tm, dt, fun V hV => st hV, tle.trans ?_⟩
  rw [measure_toMeasurable, hs']
  refine (measure_union_le _ _).trans ?_
  rw [N0, add_zero]
  exact (measure_union_le _ _).trans (add_le_add (prob_Grid12 hQ hμ L z) hshape)

/-! ### Locality of the good event -/

lemma dep_Gset (z : ℂ) {r : ℕ} (L : Large r) : Dep (closedBall z (20 * r)) (· ∈ Gset z r) := by
  have D0 := L.D
  have r1 := L.r1
  have pr4 := L.pr_ge
  have Dp : Dr r ≤ pr r := (le_self_pow₀ (by linarith) (by norm_num)).trans pr4
  have p0 : (20000 : ℝ) ≤ pr r := by linarith
  have prr := L.psmall
  have gpd : ∀ (s : ℝ), 0 ≤ s → ∀ (n : ℕ), ∀ k ∈ box n, dist (gp s z k) z ≤ 3 / 2 * (s * n) := by
    intro s s0 n k hk
    rw [box, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hk
    have one : ∀ j : ℤ, -(n : ℤ) ≤ j → j ≤ n → |s * (j : ℝ)| ≤ s * n := by
      intro j h1 h2
      rw [abs_mul, abs_of_nonneg s0]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) s0
      · exact_mod_cast h1
      · exact_mod_cast h2
    have e : gp s z k - z = ⟨s * k.1, s * k.2⟩ := by
      rw [gp, add_sub_cancel_left]
    rw [dist_eq_norm, e]
    have a := one k.1 hk.1.1 hk.1.2
    have b := one k.2 hk.2.1 hk.2.2
    have n0 : 0 ≤ s * (n : ℝ) := mul_nonneg s0 (Nat.cast_nonneg _)
    have a2 : (s * (k.1 : ℝ)) ^ 2 ≤ (s * n) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) a 2
    have b2 : (s * (k.2 : ℝ)) ^ 2 ≤ (s * n) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [Complex.norm_def, Real.sqrt_le_left (by positivity), Complex.normSq_apply]
    change (s * (k.1 : ℝ)) * (s * (k.1 : ℝ)) + (s * (k.2 : ℝ)) * (s * (k.2 : ℝ)) ≤ _
    nlinarith
  intro V W e
  have loc : ∀ A : Set ℂ, A ⊆ closedBall z (20 * r) → V.1 ∩ A = W.1 ∩ A := fun A hA =>
    dep_inter hA e
  -- the dense condition
  have d1 : (V ∈ Dense' z r) = (W ∈ Dense' z r) := by
    refine propext (forall₂_congr fun k hk => ?_)
    rw [loc _ fun p hp => mem_closedBall.2 ?_]
    have h1 := gpd (Dr r / 16) (by linarith) (nd r) k hk
    have h2 : (nd r : ℝ) ≤ 200 * r / Dr r + 1 := (Nat.ceil_lt_add_one (div_nonneg (by linarith)
      (by linarith))).le
    have h3 : Dr r / 16 * (nd r : ℝ) ≤ Dr r / 16 * (200 * r / Dr r + 1) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have e1 : Dr r / 16 * (200 * r / Dr r + 1) = 200 * r / 16 + Dr r / 16 := by
      have : Dr r ≠ 0 := by linarith
      field_simp
    have := dist_triangle p (gp (Dr r / 16) z k) z
    have := mem_ball.1 hp.1
    have := L.Dsmall
    linarith
  -- the count condition
  have d2 : (V ∈ Count' z r) = (W ∈ Count' z r) := by
    refine propext (forall₂_congr fun k hk => ?_)
    rw [loc _ fun p hp => mem_closedBall.2 ?_]
    have h1 := gpd (pr r) (by linarith) (nc r) k hk
    have h2 : (nc r : ℝ) ≤ 3 * r / pr r + 2 := by
      unfold nc
      have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 3 * r / pr r by
        exact div_nonneg (by linarith) (by linarith))).le
      push_cast
      linarith
    have h3 : pr r * (nc r : ℝ) ≤ pr r * (3 * r / pr r + 2) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have e1 : pr r * (3 * r / pr r + 2) = 3 * r + 2 * pr r := by
      have : pr r ≠ 0 := by linarith
      field_simp
    have := dist_triangle p (gp (pr r) z k) z
    have := mem_closedBall.1 hp.1
    linarith
  -- the chain condition
  have d3 : (V ∈ Chain' z r) = (W ∈ Chain' z r) := by
    have key : ∀ V W : Law.Config, V.1 ∩ closedBall z (20 * r) = W.1 ∩ closedBall z (20 * r) →
        V ∈ Chain' z r → W ∈ Chain' z r := by
      rintro V W e ⟨y, a, hinj, hy, h0, ha, hai, had, hanti⟩
      have hp : 3 * (r : ℝ) + 12 * Dr r * mr r + 6 * Dr r ≤ 20 * r := by
        have e1 : pr r = 12 * Dr r * mr r + 30 * Dr r := by unfold pr; ring
        linarith
      have step : ∀ i : Fin (mr r), dist (y i.castSucc) (a i) ≤ 6 * Dr r := by
        intro i
        rcases ha i with h | h
        · rw [h, dist_self]; linarith
        · exact h.2.le
      have far : ∀ i : Fin (mr r + 1), dist (y i) z ≤ 3 * r + 12 * Dr r * i := by
        intro i
        induction i using Fin.induction with
        | zero => simpa [dist_comm] using h0
        | succ i ih =>
          have h1 := step i
          have h2 := had i
          have := dist_triangle4 (y i.succ) (a i) (y i.castSucc) z
          rw [dist_comm (y i.succ) (a i), dist_comm (a i) (y i.castSucc)] at this
          rw [Fin.val_castSucc] at ih
          rw [Fin.val_succ]
          push_cast
          linarith
      have inb : ∀ i : Fin (mr r + 1), dist (y i) z ≤ 20 * r := by
        intro i
        have : (i : ℝ) ≤ mr r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
        have := mul_le_mul_of_nonneg_left this (show 0 ≤ 12 * Dr r by linarith)
        have := far i
        linarith
      have ina : ∀ i : Fin (mr r), dist (a i) z ≤ 20 * r := by
        intro i
        have : (i : ℝ) ≤ mr r := by exact_mod_cast i.2.le
        have := mul_le_mul_of_nonneg_left this (show 0 ≤ 12 * Dr r by linarith)
        have h1 := far i.castSucc
        rw [Fin.val_castSucc] at h1
        have := step i
        have := dist_triangle (a i) (y i.castSucc) z
        rw [dist_comm (a i) (y i.castSucc)] at this
        linarith
      have tr : ∀ p, dist p z ≤ 20 * r → (p ∈ V.1 ↔ p ∈ W.1) := by
        intro p hp
        have h := Set.ext_iff.1 e p
        exact ⟨fun h' => (h.1 ⟨h', mem_closedBall.2 hp⟩).1,
          fun h' => (h.2 ⟨h', mem_closedBall.2 hp⟩).1⟩
      have trH : ∀ i, a i ∈ W.1 ∩ corridor z r ↔ a i ∈ V.1 ∩ corridor z r := fun i =>
        and_congr_left' (tr _ (ina i)).symm
      refine ⟨y, a, hinj, fun i => ⟨(tr _ (inb i)).1 (hy i).1, fun h => (hy i).2
        ⟨(tr _ (inb i)).2 h.1, h.2⟩⟩, h0, fun i => ?_, fun i j hi h => hai i j ((trH i).1 hi) h,
        had, hanti⟩
      rcases ha i with h | h
      · exact Or.inl h
      · exact Or.inr ⟨(trH i).2 h.1, h.2⟩
    exact propext ⟨key V W e, key W V e.symm⟩
  change ((V ∈ Dense' z r ∧ V ∈ Count' z r) ∧ ¬ V ∈ Chain' z r)
    = ((W ∈ Dense' z r ∧ W ∈ Count' z r) ∧ ¬ W ∈ Chain' z r)
  rw [d1, d2, d3]

/-! ### Long walks meet few bad places -/

/-- The event that some walk with distinct sites meets many bad places. -/
noncomputable def Wbad {α : Type*} (bad : ℤ × ℤ → Set α) (M N0 N1 K : ℕ) : Set α :=
  ⋃ N ∈ Finset.Icc N0 N1, ⋃ q ∈ box K,
    ⋃ w ∈ Fintype.piFinset (fun _ : Fin N => box (M + 1)),
      {a | (∀ j < N, ∀ k < N, walk (q, w) j = walk (q, w) k → j = k) ∧
        ∃ T ⊆ Finset.range N, N / (400 * M ^ 2) ≤ T.card ∧ ∀ k ∈ T, a ∈ bad (walk (q, w) k)}

/-- The chance of a bad place which makes long walks meet few of them. -/
noncomputable def cw (M : ℕ) : ℝ := 1 / (4 * (2 * M + 3) ^ 2)

lemma measure_Wbad {α : Type*} [MeasurableSpace α] {μ : Measure α} (bad : ℤ × ℤ → Set α)
    (M R : ℕ) (hind : ∀ T : Finset (ℤ × ℤ),
      (T : Set (ℤ × ℤ)).Pairwise (fun a b => ¬ Grid.Near R a b) →
        μ (⋂ q ∈ T, bad q)
          ≤ ENNReal.ofReal (cw M ^ (400 * M ^ 2 * (2 * R + 1) ^ 2)) ^ T.card)
    (hM : 0 < M) (N0 N1 K : ℕ) :
    μ (Wbad bad M N0 N1 K) ≤ ENNReal.ofReal (((N1 : ℝ) + 1) * (2 * K + 1) ^ 2
      * ((cw M ^ (400 * M ^ 2 * (2 * R + 1) ^ 2))⁻¹ * (1 / 2) ^ N0)) := by
  set J := 400 * M ^ 2 * (2 * R + 1) ^ 2 with hJ
  have J0 : 0 < J := by positivity
  have c0 : 0 < cw M := by unfold cw; positivity
  have c1 : cw M ≤ 1 := by
    unfold cw
    have : (1 : ℝ) ≤ (2 * M + 3) ^ 2 := one_le_pow₀ (by
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      linarith)
    rw [div_le_one (by positivity)]
    linarith
  set p : ℝ≥0∞ := ENNReal.ofReal (cw M ^ J) with hp
  have p1 : p ≤ 1 := ENNReal.ofReal_le_one.2 (pow_le_one₀ c0.le c1)
  set B : ℝ := (cw M ^ J)⁻¹ * (1 / 2) ^ N0 with hB
  have B0 : 0 ≤ B := by
    have := pow_pos c0 J
    positivity
  have one : ∀ N ∈ Finset.Icc N0 N1, ∀ q ∈ box K,
      μ (⋃ w ∈ Fintype.piFinset (fun _ : Fin N => box (M + 1)),
        {a | (∀ j < N, ∀ k < N, walk (q, w) j = walk (q, w) k → j = k) ∧
          ∃ T ⊆ Finset.range N, N / (400 * M ^ 2) ≤ T.card ∧ ∀ k ∈ T, a ∈ bad (walk (q, w) k)})
        ≤ ENNReal.ofReal B := by
    intro N hN q _
    have each : ∀ w ∈ Fintype.piFinset (fun _ : Fin N => box (M + 1)),
        μ {a | (∀ j < N, ∀ k < N, walk (q, w) j = walk (q, w) k → j = k) ∧
          ∃ T ⊆ Finset.range N, N / (400 * M ^ 2) ≤ T.card ∧ ∀ k ∈ T, a ∈ bad (walk (q, w) k)}
          ≤ ENNReal.ofReal (2 ^ N * cw M ^ (J * (N / J))) := by
      intro w _
      by_cases hv : ∀ j < N, ∀ k < N, walk (q, w) j = walk (q, w) k → j = k
      swap
      · refine le_of_eq_of_le (measure_mono_null (t := ∅) ?_ measure_empty) zero_le
        exact fun a ha => (hv ha.1).elim
      refine le_trans (measure_mono ?_)
        ((measure_many_bad bad p p1 R hind (walk (q, w)) hv (N / (400 * M ^ 2))).trans
          (le_of_eq ?_))
      · exact fun a ha => ha.2
      rw [Nat.div_div_eq_div_mul, ← hJ, hp,
        ENNReal.ofReal_mul (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) N),
        ENNReal.ofReal_pow (zero_le_two : (0 : ℝ) ≤ 2) N, ENNReal.ofReal_ofNat, pow_mul (cw M) J (N / J),
        ENNReal.ofReal_pow (pow_nonneg c0.le J) (N / J)]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum each).trans ?_)
    rw [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, card_box, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : cw M ^ (J * (N / J)) ≤ (cw M ^ J)⁻¹ * cw M ^ N := by
      rw [inv_mul_eq_div, le_div_iff₀ (pow_pos c0 J), ← pow_add]
      refine pow_le_pow_of_le_one c0.le c1 ?_
      have h1 := Nat.div_add_mod N J
      have h2 := Nat.mod_lt N J0
      omega
    have e2 : (((2 * (M + 1) + 1) ^ 2) ^ N : ℕ) * (2 ^ N * cw M ^ N : ℝ) = (1 / 2) ^ N := by
      push_cast
      rw [← mul_pow, ← mul_pow]
      congr 1
      unfold cw
      have : (2 * (M : ℝ) + 3) ≠ 0 := by positivity
      field_simp
      ring
    have e3 : ((1 : ℝ) / 2) ^ N ≤ (1 / 2) ^ N0 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_Icc.1 hN).1
    have inv0 : 0 ≤ (cw M ^ J)⁻¹ := inv_nonneg.2 (pow_nonneg c0.le _)
    calc ((((2 * (M + 1) + 1) ^ 2) ^ N : ℕ) : ℝ) * (2 ^ N * cw M ^ (J * (N / J)))
        ≤ ((((2 * (M + 1) + 1) ^ 2) ^ N : ℕ) : ℝ) * (2 ^ N * ((cw M ^ J)⁻¹ * cw M ^ N)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 (by positivity))
            (Nat.cast_nonneg _)
      _ = (cw M ^ J)⁻¹ * ((((2 * (M + 1) + 1) ^ 2) ^ N : ℕ) * (2 ^ N * cw M ^ N : ℝ)) := by ring
      _ = (cw M ^ J)⁻¹ * (1 / 2) ^ N := by rw [e2]
      _ ≤ B := mul_le_mul_of_nonneg_left e3 inv0
  unfold Wbad
  refine (measure_biUnion_finset_le _ _).trans ?_
  have two : ∀ N ∈ Finset.Icc N0 N1, μ (⋃ q ∈ box K,
      ⋃ w ∈ Fintype.piFinset (fun _ : Fin N => box (M + 1)),
        {a | (∀ j < N, ∀ k < N, walk (q, w) j = walk (q, w) k → j = k) ∧
          ∃ T ⊆ Finset.range N, N / (400 * M ^ 2) ≤ T.card ∧ ∀ k ∈ T, a ∈ bad (walk (q, w) k)})
        ≤ ENNReal.ofReal ((2 * K + 1) ^ 2 * B) := by
    intro N hN
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (one N hN)).trans
      (le_of_eq ?_))
    rw [Finset.sum_const, card_box, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    push_cast
    rfl
  refine (Finset.sum_le_sum two).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : ((N1 + 1 - N0 : ℕ) : ℝ) ≤ (N1 : ℝ) + 1 := by
    have : ((N1 + 1 - N0 : ℕ) : ℝ) ≤ ((N1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
    simpa using this
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right this (mul_nonneg (sq_nonneg _) B0)

end P71
end ProximityRoutesKPZ
