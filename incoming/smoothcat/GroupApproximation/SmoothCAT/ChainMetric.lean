import GroupApproximation.SmoothCAT.MetricParts
import GroupApproximation.SmoothCAT.Geodesics

/-!
# Metrics of lengths on a space with cells

Let `P` be a compact metric space, let `cell x y` say that `x` and `y` lie in a common cell, and let
`len x y` be their distance in this cell. `IsCellular cell len` collects what is needed: nearby points
lie in a common cell, `len` is comparable with the given metric, and a segment in a cell can be
divided.

* `exists_chainMetric`: if `P` is connected, the infimum of the lengths of chains is a metric with the
  same topology.
* `exists_cutChainMetric`: the same for the metric cut off at `π`, without connectedness.
* `IsChainMetric.isGeodesicSpace`, `IsCutChainMetric.seg`: in these metrics points are joined by
  segments.
-/

open Filter
open scoped Topology

namespace SmoothCAT

/-! ### Chains -/

section Chain

variable {P : Type*} {cell : P → P → Prop} {len : P → P → ℝ}

theorem Chain.single {x y : P} (h : cell x y) : Chain cell len x y (len x y) := by
  have k := Chain.cons (len := len) h (Chain.nil y)
  rwa [add_zero] at k

theorem Chain.append {x y w : P} {a b : ℝ} (h : Chain cell len x y a) (k : Chain cell len y w b) :
    Chain cell len x w (a + b) := by
  induction h with
  | nil x => rwa [zero_add]
  | cons h1 _ ih =>
    rw [add_assoc]
    exact Chain.cons h1 (ih k)

theorem Chain.reverse (hs : ∀ x y, cell x y → cell y x) (hl : ∀ x y, len x y = len y x) {x y : P}
    {a : ℝ} (h : Chain cell len x y a) : Chain cell len y x a := by
  induction h with
  | nil x => exact Chain.nil x
  | @cons x y w a h1 _ ih =>
    have k := ih.append (Chain.single (len := len) (hs _ _ h1))
    rwa [hl y x, add_comm] at k

/-- A chain can be divided at each length. -/
theorem Chain.divide (hd : ∀ x y, cell x y → ∀ s ∈ Set.Icc 0 (len x y), ∃ p, cell x p ∧ cell p y ∧
    len x p = s ∧ len p y = len x y - s) {x y : P} {a : ℝ} (h : Chain cell len x y a) :
    ∀ s ∈ Set.Icc 0 a, ∃ p, Chain cell len x p s ∧ Chain cell len p y (a - s) := by
  induction h with
  | nil x =>
    intro s hs
    have e : s = 0 := le_antisymm hs.2 hs.1
    rw [e, sub_zero]
    exact ⟨x, Chain.nil x, Chain.nil x⟩
  | @cons x y w a h1 h2 ih =>
    intro s hs
    rcases le_total s (len x y) with h | h
    · obtain ⟨p, p1, p2, p3, p4⟩ := hd x y h1 s ⟨hs.1, h⟩
      refine ⟨p, ?_, ?_⟩
      · rw [← p3]
        exact Chain.single p1
      · have k := Chain.cons (len := len) p2 h2
        rw [p4] at k
        have e : len x y + a - s = len x y - s + a := by ring
        rw [e]
        exact k
    · obtain ⟨p, p1, p2⟩ := ih (s - len x y) ⟨sub_nonneg.2 h, by linarith [hs.2]⟩
      refine ⟨p, ?_, ?_⟩
      · have k := Chain.cons (len := len) h1 p1
        have e : len x y + (s - len x y) = s := by ring
        rwa [e] at k
      · have e : len x y + a - s = a - (s - len x y) := by ring
        rw [e]
        exact p2

end Chain

/-! ### Segments -/

section Segments

variable {P : Type*} [d : MetricSpace P] [CompactSpace P] {cell : P → P → Prop} {len : P → P → ℝ}

omit [CompactSpace P] in
theorem IsChainMetric.dist_le (h : IsChainMetric d cell len) {x y : P} {a : ℝ}
    (k : Chain cell len x y a) : dist x y ≤ a := by
  induction k with
  | nil x => exact (dist_self x).le
  | cons h1 _ ih => exact (dist_triangle _ _ _).trans (add_le_add (h.le _ _ h1) ih)

omit [CompactSpace P] in
theorem IsCutChainMetric.dist_le (h : IsCutChainMetric d cell len) {x y : P} {a : ℝ}
    (k : Chain cell len x y a) : dist x y ≤ a := by
  induction k with
  | nil x => exact (dist_self x).le
  | cons h1 _ ih => exact (dist_triangle _ _ _).trans (add_le_add (h.le _ _ h1) ih)

theorem IsChainMetric.isGeodesicSpace (h : IsChainMetric d cell len)
    (hd : ∀ x y, cell x y → ∀ s ∈ Set.Icc 0 (len x y), ∃ p, cell x p ∧ cell p y ∧
      len x p = s ∧ len p y = len x y - s) : IsGeodesicSpace P := by
  refine isGeodesicSpace_of_seg fun x y s hs => exists_between_of_approx fun ε hε => ?_
  obtain ⟨b, hb, k⟩ := h.chain x y (dist x y + ε) (lt_add_of_pos_right _ hε)
  obtain ⟨p, p1, p2⟩ := k.divide hd s ⟨hs.1, hs.2.trans (h.dist_le k)⟩
  exact ⟨p, (h.dist_le p1).trans (by linarith), (h.dist_le p2).trans (by linarith)⟩

theorem IsCutChainMetric.seg (h : IsCutChainMetric d cell len)
    (hd : ∀ x y, cell x y → ∀ s ∈ Set.Icc 0 (len x y), ∃ p, cell x p ∧ cell p y ∧
      len x p = s ∧ len p y = len x y - s) {x y : P} (hxy : dist x y < Real.pi) :
    ∀ s ∈ Set.Icc 0 (dist x y), ∃ p, dist x p = s ∧ dist p y = dist x y - s := by
  refine fun s hs => exists_between_of_approx fun ε hε => ?_
  obtain ⟨b, hb, k⟩ := h.chain x y hxy (dist x y + ε) (lt_add_of_pos_right _ hε)
  obtain ⟨p, p1, p2⟩ := k.divide hd s ⟨hs.1, hs.2.trans (h.dist_le k)⟩
  exact ⟨p, (h.dist_le p1).trans (by linarith), (h.dist_le p2).trans (by linarith)⟩

end Segments

/-! ### Existence -/

section Existence

variable {P : Type*} [T : MetricSpace P]

/-- A metric given by sets of possible lengths. -/
theorem exists_metric_of_sets (S : P → P → Set ℝ) (ne : ∀ x y, (S x y).Nonempty)
    (zero : ∀ x, (0 : ℝ) ∈ S x x) (symm : ∀ x y, S x y ⊆ S y x)
    (add : ∀ x y w, ∀ a ∈ S x y, ∀ b ∈ S y w, ∃ e ∈ S x w, e ≤ a + b) {c : ℝ} (hc : 0 < c)
    (lower : ∀ x y, ∀ a ∈ S x y, c * dist x y ≤ a)
    (near : ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, dist x y < δ → ∃ a ∈ S x y, a < ε) :
    ∃ d : MetricSpace P, (∀ x y, @dist P d.toDist x y = sInf (S x y)) ∧
      d.toUniformSpace.toTopologicalSpace = T.toUniformSpace.toTopologicalSpace := by
  have bdd : ∀ x y, BddBelow (S x y) := fun x y =>
    ⟨0, fun a ha => (mul_nonneg hc.le dist_nonneg).trans (lower x y a ha)⟩
  have low : ∀ x y, c * dist x y ≤ sInf (S x y) := fun x y => le_csInf (ne x y) (lower x y)
  have low' : ∀ x y, 0 ≤ sInf (S x y) := fun x y => (mul_nonneg hc.le dist_nonneg).trans (low x y)
  refine ⟨MetricSpace.ofDistTopology (fun x y => sInf (S x y))
    (fun x => le_antisymm (csInf_le (bdd x x) (zero x)) (low' x x))
    (fun x y => by
      have e : S x y = S y x := Set.Subset.antisymm (symm x y) (symm y x)
      show sInf (S x y) = sInf (S y x)
      rw [e])
    (fun x y w => ?_) (fun s => ?_) (fun x y h => ?_), fun _ _ => rfl, rfl⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨a, ha, ha'⟩ := exists_lt_of_csInf_lt (ne x y) (lt_add_of_pos_right (sInf (S x y))
      (half_pos hε))
    obtain ⟨b, hb, hb'⟩ := exists_lt_of_csInf_lt (ne y w) (lt_add_of_pos_right (sInf (S y w))
      (half_pos hε))
    obtain ⟨e, he, he'⟩ := add x y w a ha b hb
    have k := csInf_le (bdd x w) he
    show sInf (S x w) ≤ sInf (S x y) + sInf (S y w) + ε
    linarith
  · rw [Metric.isOpen_iff]
    refine forall₂_congr fun x _ => ⟨?_, ?_⟩
    · rintro ⟨ε, hε, h⟩
      refine ⟨c * ε, mul_pos hc hε, fun y hy => h ?_⟩
      rw [Metric.mem_ball, dist_comm]
      exact lt_of_mul_lt_mul_left ((low x y).trans_lt hy) hc.le
    · rintro ⟨ε, hε, h⟩
      obtain ⟨δ, hδ, k⟩ := near x ε hε
      refine ⟨δ, hδ, fun y hy => h y ?_⟩
      rw [Metric.mem_ball, dist_comm] at hy
      obtain ⟨a, ha, ha'⟩ := k y hy
      exact (csInf_le (bdd x y) ha).trans_lt ha'
  · have k := low x y
    have h' : sInf (S x y) = 0 := h
    rw [h'] at k
    have k' : dist x y ≤ 0 := by
      by_contra hn
      push Not at hn
      exact absurd (mul_pos hc hn) (not_lt.2 k)
    exact dist_le_zero.1 k'

/-- What is needed of the cells and of the distances in the cells. -/
structure IsCellular (cell : P → P → Prop) (len : P → P → ℝ) : Prop where
  symm : ∀ x y, cell x y → cell y x
  len_symm : ∀ x y, len x y = len y x
  /-- Points near `x` lie in a common cell with `x`. -/
  near : ∀ x, ∃ ε > 0, ∀ y, dist x y < ε → cell x y
  lower : ∃ c > 0, ∀ x y, cell x y → c * dist x y ≤ len x y
  upper : ∃ c > 0, ∀ x y, cell x y → len x y ≤ c * dist x y

variable {cell : P → P → Prop} {len : P → P → ℝ}

theorem Chain.lower {c : ℝ} (hc : 0 < c) (h : ∀ x y, cell x y → c * dist x y ≤ len x y) {x y : P}
    {a : ℝ} (k : Chain cell len x y a) : c * dist x y ≤ a := by
  induction k with
  | nil x => rw [dist_self, mul_zero]
  | @cons x y w a h1 _ ih =>
    calc c * dist x w ≤ c * (dist x y + dist y w) :=
          mul_le_mul_of_nonneg_left (dist_triangle x y w) hc.le
      _ = c * dist x y + c * dist y w := mul_add _ _ _
      _ ≤ len x y + a := add_le_add (h x y h1) ih

theorem IsCellular.near_chain (h : IsCellular cell len) (x : P) :
    ∀ ε > 0, ∃ δ > 0, ∀ y, dist x y < δ → ∃ a, Chain cell len x y a ∧ a < ε := by
  intro ε hε
  obtain ⟨δ, hδ, k⟩ := h.near x
  obtain ⟨c, hc, u⟩ := h.upper
  refine ⟨min δ (ε / c), lt_min hδ (div_pos hε hc), fun y hy => ?_⟩
  have k1 := k y (hy.trans_le (min_le_left _ _))
  have k2 := (lt_div_iff₀ hc).1 (hy.trans_le (min_le_right _ _))
  refine ⟨len x y, Chain.single k1, (u x y k1).trans_lt ?_⟩
  rwa [mul_comm]

theorem IsCellular.exists_chain [PreconnectedSpace P] (h : IsCellular cell len) (x y : P) :
    ∃ a, Chain cell len x y a := by
  have o : IsClopen {y | ∃ a, Chain cell len x y a} := by
    constructor
    · rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro y hy
      obtain ⟨ε, hε, k⟩ := h.near y
      refine ⟨ε, hε, fun w hw hw' => hy ?_⟩
      obtain ⟨a, ha⟩ := hw'
      rw [Metric.mem_ball, dist_comm] at hw
      exact ⟨_, ha.append (Chain.single (h.symm _ _ (k w hw)))⟩
    · rw [Metric.isOpen_iff]
      rintro y ⟨a, ha⟩
      obtain ⟨ε, hε, k⟩ := h.near y
      refine ⟨ε, hε, fun w hw => ?_⟩
      rw [Metric.mem_ball, dist_comm] at hw
      exact ⟨_, ha.append (Chain.single (k w hw))⟩
  have e := o.eq_univ ⟨x, 0, Chain.nil x⟩
  have k : y ∈ {y | ∃ a, Chain cell len x y a} := by
    rw [e]
    exact Set.mem_univ y
  exact k

/-- The metric of lengths of a connected space with cells. -/
theorem exists_chainMetric [PreconnectedSpace P] (h : IsCellular cell len) :
    ∃ d : MetricSpace P, IsChainMetric d cell len ∧
      d.toUniformSpace.toTopologicalSpace = T.toUniformSpace.toTopologicalSpace := by
  obtain ⟨c, hc, l⟩ := h.lower
  have nonneg : ∀ x y, BddBelow {a | Chain cell len x y a} := fun x y =>
    ⟨0, fun a ha => (mul_nonneg hc.le dist_nonneg).trans (Chain.lower hc l ha)⟩
  have ne : ∀ x y, {a | Chain cell len x y a}.Nonempty := fun x y => h.exists_chain x y
  obtain ⟨d, d1, d2⟩ := exists_metric_of_sets (fun x y => {a | Chain cell len x y a})
    ne (fun x => Chain.nil x) (fun x y a ha => Chain.reverse h.symm h.len_symm ha)
    (fun x y w a ha b hb => ⟨a + b, Chain.append ha hb, le_rfl⟩) hc
    (fun x y a ha => Chain.lower hc l ha)
    h.near_chain
  refine ⟨d, ⟨fun x y k => ?_, fun x y a ha => ?_⟩, d2⟩
  · rw [d1]
    exact csInf_le (nonneg x y) (Chain.single k)
  · rw [d1] at ha
    obtain ⟨b, hb, hb'⟩ := exists_lt_of_csInf_lt (ne x y) ha
    exact ⟨b, hb', hb⟩

/-- The metric of lengths of a compact space with cells, cut off at `π`. -/
theorem exists_cutChainMetric [CompactSpace P] (h : IsCellular cell len) :
    ∃ d : MetricSpace P, IsCutChainMetric d cell len ∧
      d.toUniformSpace.toTopologicalSpace = T.toUniformSpace.toTopologicalSpace := by
  obtain ⟨c, hc, l⟩ := h.lower
  obtain ⟨D, hD⟩ : ∃ D, ∀ x y : P, dist x y ≤ D := by
    obtain ⟨D, k⟩ := Metric.isBounded_iff.1 (isCompact_univ (X := P)).isBounded
    exact ⟨D, fun x y => k (Set.mem_univ x) (Set.mem_univ y)⟩
  -- a constant for which `π` is not too short
  obtain ⟨c', hc', c1, c2⟩ : ∃ c' > 0, c' ≤ c ∧ ∀ x y : P, c' * dist x y ≤ Real.pi := by
    have D1 : 0 < |D| + 1 := by positivity
    refine ⟨min c (Real.pi / (|D| + 1)), lt_min hc (div_pos Real.pi_pos D1), min_le_left _ _,
      fun x y => ?_⟩
    calc min c (Real.pi / (|D| + 1)) * dist x y ≤ Real.pi / (|D| + 1) * (|D| + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith [hD x y, le_abs_self D]) dist_nonneg
            (div_pos Real.pi_pos D1).le
      _ = Real.pi := div_mul_cancel₀ _ D1.ne'
  have l' : ∀ x y, cell x y → c' * dist x y ≤ len x y := fun x y k =>
    (mul_le_mul_of_nonneg_right c1 dist_nonneg).trans (l x y k)
  have low : ∀ x y, ∀ a ∈ insert Real.pi {a | Chain cell len x y a}, c' * dist x y ≤ a := by
    rintro x y a (rfl | ha)
    · exact c2 x y
    · exact Chain.lower hc' l' ha
  have bdd : ∀ x y, BddBelow (insert Real.pi {a | Chain cell len x y a}) := fun x y =>
    ⟨0, fun a ha => (mul_nonneg hc'.le dist_nonneg).trans (low x y a ha)⟩
  have pos : ∀ x y, ∀ a ∈ insert Real.pi {a | Chain cell len x y a}, 0 ≤ a := fun x y a ha =>
    (mul_nonneg hc'.le dist_nonneg).trans (low x y a ha)
  obtain ⟨d, d1, d2⟩ := exists_metric_of_sets
    (fun x y => insert Real.pi {a | Chain cell len x y a}) (fun x y => Set.insert_nonempty _ _)
    (fun x => Or.inr (Chain.nil x))
    (fun x y a ha => Or.imp id (fun k => Chain.reverse h.symm h.len_symm k) ha)
    (fun x y w a ha b hb => by
      have a0 := pos x y a ha
      have b0 := pos y w b hb
      rcases ha with rfl | ha
      · exact ⟨Real.pi, Or.inl rfl, by linarith⟩
      · rcases hb with rfl | hb
        · exact ⟨Real.pi, Or.inl rfl, by linarith⟩
        · exact ⟨a + b, Or.inr (Chain.append ha hb), le_rfl⟩) hc' low
    (fun x ε hε => by
      obtain ⟨δ, hδ, k⟩ := h.near_chain x ε hε
      refine ⟨δ, hδ, fun y hy => ?_⟩
      obtain ⟨a, ha, ha'⟩ := k y hy
      exact ⟨a, Or.inr ha, ha'⟩)
  refine ⟨d, ⟨fun x y k => ?_, fun x y => ?_, fun x y hxy a ha => ?_⟩, d2⟩
  · rw [d1]
    exact csInf_le (bdd x y) (Or.inr (Chain.single k))
  · rw [d1]
    exact csInf_le (bdd x y) (Or.inl rfl)
  · rw [d1] at ha hxy
    obtain ⟨b, hb, hb'⟩ := exists_lt_of_csInf_lt (Set.insert_nonempty _ _) (lt_min ha hxy)
    rcases hb with rfl | hb
    · exact absurd (hb'.trans_le (min_le_right _ _)) (lt_irrefl _)
    · exact ⟨b, hb'.trans_le (min_le_left _ _), hb⟩

end Existence

end SmoothCAT
