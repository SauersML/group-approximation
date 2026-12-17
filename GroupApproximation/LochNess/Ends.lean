import GroupApproximation.LochNess.Strip

/-!
# Lines in a plane, and the sides of their ends

A group `F` acts properly discontinuously on a plane `P`. A `Line` is a lift of a simple closed
curve: it is given by a chart of the whole plane that makes the lift straight, and by the generator
`gen` of its stabilizer, which becomes the translation by `(1, 0)`. No curves and no covering theory
occur here.

An end is `g^+` for `g` in `F`. It lies above a line if `g ^ i • x` is above it for all large `i`.
A line crosses `g` if `g^+` and `(g⁻¹)^+` lie on different sides.

* `one_end`: a closed half-plane is connected near infinity. All the other statements use only this
  fact of planar topology.
* `same_side`: if a line `z` meets a closed half-plane in a compact set, all ends in this half-plane
  are on the same side of `z`.
* `above_or_below`: an end has a side, if it has no power in common with the line.
* `crosses_comm`: crossing is symmetric.
* `crosses_congr`: it depends only on the stabilizer of the line whether the line crosses `g`.
* `crosses_iff_chart`: every chart of the plane in which `gen` is the translation by `(1, 0)` sees
  whether the line crosses `g`, even if translates of `ℝ × 0` meet `ℝ × 0`.
-/

noncomputable section

namespace GroupApproximation.LochNess

open Set Topology Filter

variable (F P : Type*) [TopologicalSpace P] [Group F] [MulAction F P]

/-- A lift of a simple closed curve: a chart of the plane that makes the curve straight and the
generator `gen` of its stabilizer a unit translation. All other translates are disjoint from it. -/
structure Line where
  /-- The chart of the whole plane. The line is `ℝ × 0`. -/
  chart : P ≃ₜ ℝ × ℝ
  /-- The generator of the stabilizer. -/
  gen : F
  chart_gen : ∀ x, chart (gen • x) = ((chart x).1 + 1, (chart x).2)
  disjoint : ∀ g : F, g ∉ Subgroup.zpowers gen → ∀ x, (chart x).2 = 0 → (chart (g • x)).2 ≠ 0

variable {F P}

/-- `g` and `h` have no common power, and both have infinite order. -/
def Indep (g h : F) : Prop := ∀ i j : ℤ, g ^ i = h ^ j → i = 0 ∧ j = 0

theorem Indep.symm {g h : F} (H : Indep g h) : Indep h g := fun i j e => (H j i e.symm).symm

theorem Indep.inv_left {g h : F} (H : Indep g h) : Indep g⁻¹ h := fun i j e => by
  have h1 := H (-i) j (by rw [zpow_neg, ← inv_zpow]; exact e)
  exact ⟨neg_eq_zero.1 h1.1, h1.2⟩

/-- Two points of a plane lie in a compact connected set. -/
theorem exists_segment {P : Type*} [TopologicalSpace P] (Ψ : P ≃ₜ ℝ × ℝ) (x y : P) :
    ∃ K : Set P, IsCompact K ∧ IsPreconnected K ∧ x ∈ K ∧ y ∈ K := by
  have hγ : Continuous fun s : ℝ => Ψ.symm ((1 - s) • Ψ x + s • Ψ y) := Ψ.symm.continuous.comp
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have h0 : Ψ.symm ((1 - (0 : ℝ)) • Ψ x + (0 : ℝ) • Ψ y) = x := by
    rw [sub_zero, one_smul, zero_smul, add_zero, Ψ.symm_apply_apply]
  have h1 : Ψ.symm ((1 - (1 : ℝ)) • Ψ x + (1 : ℝ) • Ψ y) = y := by
    rw [sub_self, one_smul, zero_smul, zero_add, Ψ.symm_apply_apply]
  exact ⟨(fun s : ℝ => Ψ.symm ((1 - s) • Ψ x + s • Ψ y)) '' Icc 0 1, isCompact_Icc.image hγ,
    isPreconnected_Icc.image _ hγ.continuousOn, ⟨0, left_mem_Icc.2 zero_le_one, h0⟩,
    ⟨1, right_mem_Icc.2 zero_le_one, h1⟩⟩

/-- Large natural numbers avoid a finite set of integers. -/
theorem eventually_notMem_of_finite {s : Set ℤ} (hs : s.Finite) :
    ∀ᶠ i : ℕ in atTop, (i : ℤ) ∉ s := by
  obtain ⟨b, hb⟩ := hs.bddAbove
  filter_upwards [eventually_gt_atTop b.toNat] with i hi h
  have h1 : (i : ℤ) ≤ b := hb h
  omega

/-- The powers of an element of infinite order carry a point out of every compact set. -/
theorem eventually_notMem [ProperlyDiscontinuousSMul F P] {g : F} (hg : ∀ i : ℤ, g ^ i = 1 → i = 0)
    {K : Set P} (hK : IsCompact K) (x : P) : ∀ᶠ i : ℕ in atTop, g ^ i • x ∉ K := by
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := F)
    (isCompact_singleton (x := x)) hK
  have h1 : {i : ℤ | g ^ i • x ∈ K}.Finite := by
    refine Set.Finite.of_finite_image (f := fun i : ℤ => g ^ i) (hfin.subset ?_) ?_
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨g ^ i • x, ⟨x, rfl, rfl⟩, hi⟩
    · intro i _ j _ hij
      have h2 : g ^ i = g ^ j := hij
      have h3 : g ^ (i - j) = 1 := by rw [zpow_sub, h2, mul_inv_cancel]
      exact sub_eq_zero.1 (hg _ h3)
  filter_upwards [eventually_notMem_of_finite h1] with i hi h
  refine hi ?_
  rwa [zpow_natCast]

namespace Line

variable (l : Line F P)

/-- The signed height over the line. -/
def height (x : P) : ℝ := (l.chart x).2

theorem continuous_height : Continuous l.height := continuous_snd.comp l.chart.continuous

theorem height_zpow (n : ℤ) (x : P) : l.height (l.gen ^ n • x) = l.height x := by
  have h := congrArg Prod.snd (chart_zpow l.chart l.chart_gen n x)
  exact h

theorem height_of_mem {h : F} (hh : h ∈ Subgroup.zpowers l.gen) (x : P) :
    l.height (h • x) = l.height x := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh
  exact l.height_zpow k x

/-- The generator of a line has infinite order. -/
theorem gen_zpow_eq_one {n : ℤ} (h : l.gen ^ n = 1) : n = 0 := by
  have h1 := congrArg Prod.fst (chart_zpow l.chart l.chart_gen n (l.chart.symm 0))
  rw [h, one_smul, l.chart.apply_symm_apply] at h1
  have h2 : (0 : ℝ) = 0 + n := h1
  rw [zero_add] at h2
  exact_mod_cast h2.symm

/-- The end `g^+` lies above the line. -/
def Above (g : F) : Prop := ∀ x, ∀ᶠ i : ℕ in atTop, 0 < l.height (g ^ i • x)

/-- The end `g^+` lies below the line. -/
def Below (g : F) : Prop := ∀ x, ∀ᶠ i : ℕ in atTop, l.height (g ^ i • x) < 0

/-- The two ends of `g` are on different sides of the line. -/
def Crosses (g : F) : Prop := (l.Above g ∧ l.Below g⁻¹) ∨ (l.Below g ∧ l.Above g⁻¹)

/-- The same line with above and below exchanged. -/
def flip : Line F P where
  chart := l.chart.trans ((Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ))
  gen := l.gen
  chart_gen x := by
    have h := l.chart_gen x
    change ((l.chart (l.gen • x)).1, -(l.chart (l.gen • x)).2) = ((l.chart x).1 + 1, -(l.chart x).2)
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun v : ℝ × ℝ => -v.2) h
    exact Prod.ext h1 h2
  disjoint g hg x hx := by
    have h1 : -(l.chart x).2 = 0 := hx
    change -(l.chart (g • x)).2 ≠ 0
    exact neg_ne_zero.2 (l.disjoint g hg x (neg_eq_zero.1 h1))

theorem height_flip (x : P) : l.flip.height x = -l.height x := rfl

theorem height_flip_eq_zero {l : Line F P} {x : P} : l.flip.height x = 0 ↔ l.height x = 0 := by
  rw [height_flip, neg_eq_zero]

theorem height_flip_pos {l : Line F P} {x : P} : 0 < l.flip.height x ↔ l.height x < 0 := by
  rw [height_flip, neg_pos]

theorem height_flip_neg {l : Line F P} {x : P} : l.flip.height x < 0 ↔ 0 < l.height x := by
  rw [height_flip, neg_lt_zero]

theorem above_flip {g : F} : l.flip.Above g ↔ l.Below g := by
  constructor
  · intro h x
    filter_upwards [h x] with i hi
    rw [height_flip] at hi
    exact neg_pos.1 hi
  · intro h x
    filter_upwards [h x] with i hi
    rw [height_flip]
    exact neg_pos.2 hi

theorem below_flip {g : F} : l.flip.Below g ↔ l.Above g := by
  constructor
  · intro h x
    filter_upwards [h x] with i hi
    exact height_flip_neg.1 hi
  · intro h x
    filter_upwards [h x] with i hi
    exact height_flip_neg.2 hi

theorem crosses_flip {g : F} : l.flip.Crosses g ↔ l.Crosses g := by
  unfold Crosses
  rw [above_flip, below_flip, below_flip, above_flip]
  exact or_comm

/-- A connected set that misses the line lies on one side. -/
theorem pos_of_preconnected {C : Set P} (hC : IsPreconnected C) (h0 : ∀ x ∈ C, l.height x ≠ 0)
    {x y : P} (hx : x ∈ C) (hy : y ∈ C) (h : 0 < l.height x) : 0 < l.height y := by
  by_contra h1
  have h2 : (0 : ℝ) ∈ l.height '' C :=
    (hC.image l.height l.continuous_height.continuousOn).ordConnected.out ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩
      ⟨not_lt.1 h1, h.le⟩
  obtain ⟨z, hz, hz0⟩ := h2
  exact h0 z hz hz0

theorem pos_smul [ContinuousConstSMul F P] {C : Set P} (hC : IsPreconnected C) {h : F}
    (h0 : ∀ x ∈ C, 0 < |l.height (h • x)|) {x y : P} (hx : x ∈ C) (hy : y ∈ C)
    (hp : 0 < l.height (h • x)) : 0 < l.height (h • y) := by
  refine l.pos_of_preconnected (C := (fun z => h • z) '' C)
    (hC.image _ (continuous_const_smul h).continuousOn) ?_ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hp
  rintro _ ⟨z, hz, rfl⟩
  exact abs_pos.1 (h0 z hz)

/-- **3a.** If no nonzero power of `g` is a power of the generator, only finitely many powers of `g`
carry some point of a given compact set into a given strip around the line. -/
theorem finite_near [ProperlyDiscontinuousSMul F P] {g : F}
    (hg : ∀ i j : ℤ, g ^ i = l.gen ^ j → i = 0) {K : Set P} (hK : IsCompact K) (c : ℝ) :
    {i : ℤ | ∃ x ∈ K, |l.height (g ^ i • x)| ≤ c}.Finite := by
  classical
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := F) hK
    (isCompact_piece l.chart c)
  have h1 : ∀ i : ℤ, ∃ n : ℤ, (∃ x ∈ K, |l.height (g ^ i • x)| ≤ c) →
      ((fun x => (l.gen ^ n * g ^ i) • x) '' K ∩
        l.chart.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (-c) c)).Nonempty := by
    intro i
    by_cases h : ∃ x ∈ K, |l.height (g ^ i • x)| ≤ c
    · obtain ⟨x, hx, hxc⟩ := h
      obtain ⟨n, hn⟩ := exists_shift l.chart_gen hxc
      exact ⟨n, fun _ => ⟨l.gen ^ n • g ^ i • x, ⟨x, hx, mul_smul _ _ _⟩, hn⟩⟩
    · exact ⟨0, fun h2 => absurd h2 h⟩
  choose n hn using h1
  refine Set.Finite.of_finite_image (f := fun i => l.gen ^ n i * g ^ i) (hfin.subset ?_) ?_
  · rintro _ ⟨i, hi, rfl⟩
    exact hn i hi
  · intro i _ j _ hij
    have h2 : l.gen ^ n i * g ^ i = l.gen ^ n j * g ^ j := hij
    have h3 : g ^ (i - j) = l.gen ^ (-n i + n j) := by
      rw [zpow_sub, zpow_add, zpow_neg, mul_inv_eq_iff_eq_mul, mul_assoc, ← h2,
        inv_mul_cancel_left]
    exact sub_eq_zero.1 (hg _ _ h3)

theorem eventually_far [ProperlyDiscontinuousSMul F P] {g : F}
    (hg : ∀ i j : ℤ, g ^ i = l.gen ^ j → i = 0) {K : Set P} (hK : IsCompact K) (c : ℝ) :
    ∀ᶠ i : ℕ in atTop, ∀ x ∈ K, c < |l.height (g ^ i • x)| := by
  filter_upwards [eventually_notMem_of_finite (l.finite_near hg hK c)] with i hi x hx
  by_contra h
  refine hi ⟨x, hx, ?_⟩
  rw [zpow_natCast]
  exact not_lt.1 h

section Sides

variable [ContinuousConstSMul F P] [ProperlyDiscontinuousSMul F P]

/-- An end that is above the line again and again is above the line. -/
theorem above_of_frequently {g : F} (hg : ∀ i j : ℤ, g ^ i = l.gen ^ j → i = 0) {x : P}
    (h : ∃ᶠ i : ℕ in atTop, 0 < l.height (g ^ i • x)) : l.Above g := by
  obtain ⟨K, hK, hKc, h0, h1⟩ := exists_segment l.chart x (g • x)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (l.eventually_far hg hK 0)
  obtain ⟨m, hm, hpos⟩ := frequently_atTop.1 h N
  have h2 : ∀ i, m ≤ i → 0 < l.height (g ^ i • x) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact hpos
    | succ i hi ih =>
      have h3 := l.pos_smul hKc (hN i (hm.trans hi)) h0 h1 ih
      rwa [← mul_smul, ← pow_succ] at h3
  intro y
  obtain ⟨K', hK', hKc', h0', h1'⟩ := exists_segment l.chart x y
  filter_upwards [l.eventually_far hg hK' 0, eventually_ge_atTop m] with i h4 h5
  exact l.pos_smul hKc' h4 h0' h1' (h2 i h5)

/-- **3a. An end has a side.** -/
theorem above_or_below {g : F} (hg : ∀ i j : ℤ, g ^ i = l.gen ^ j → i = 0) :
    l.Above g ∨ l.Below g := by
  by_cases h : ∃ᶠ i : ℕ in atTop, 0 < l.height (g ^ i • l.chart.symm 0)
  · exact Or.inl (l.above_of_frequently hg h)
  · right
    have h1 : ∀ᶠ i : ℕ in atTop, 0 < l.flip.height (g ^ i • l.chart.symm 0) := by
      filter_upwards [not_frequently.1 h,
        l.eventually_far hg (isCompact_singleton (x := l.chart.symm 0)) 0] with i h2 h3
      have h4 := abs_pos.1 (h3 _ (mem_singleton _))
      rw [height_flip]
      exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h2) h4)
    exact l.above_flip.1 (l.flip.above_of_frequently hg h1.frequently)

/-- An end above the line takes every compact connected set above the line. -/
theorem Above.eventually_pos {l : Line F P} {g : F} (h : l.Above g)
    (hg : ∀ i j : ℤ, g ^ i = l.gen ^ j → i = 0) {K : Set P} (hK : IsCompact K)
    (hKc : IsPreconnected K) : ∀ᶠ i : ℕ in atTop, ∀ x ∈ K, 0 < l.height (g ^ i • x) := by
  rcases K.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · refine Eventually.of_forall fun i x hx => ?_
    rw [h0] at hx
    exact absurd hx (notMem_empty x)
  · filter_upwards [h x₀, l.eventually_far hg hK 0] with i h1 h2 x hx
    exact l.pos_smul hKc h2 hx₀ hx h1

end Sides

/-- **One end.** The closed half-plane below a line is connected near infinity. -/
theorem one_end {K : Set P} (hK : IsCompact K) :
    ∃ K' : Set P, IsCompact K' ∧ ∀ x y, l.height x ≤ 0 → l.height y ≤ 0 → x ∉ K' → y ∉ K' →
      ∃ C : Set P, IsPreconnected C ∧ x ∈ C ∧ y ∈ C ∧ ∀ z ∈ C, l.height z ≤ 0 ∧ z ∉ K := by
  obtain ⟨R₀, hR₀⟩ := hK.exists_bound_of_continuousOn l.chart.continuous.continuousOn
  obtain ⟨R, hR, hR'⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, |(l.chart x).1| ≤ R ∧ |(l.chart x).2| ≤ R :=
    ⟨max R₀ 0, le_max_right _ _, fun x hx =>
      ⟨((norm_fst_le (l.chart x)).trans (hR₀ x hx)).trans (le_max_left _ _),
        ((norm_snd_le (l.chart x)).trans (hR₀ x hx)).trans (le_max_left _ _)⟩⟩
  -- the half-plane outside the square: a left, a lower and a right part
  have hA : IsPreconnected (Iio (-R) ×ˢ Iic (0 : ℝ)) := isPreconnected_Iio.prod isPreconnected_Iic
  have hB : IsPreconnected ((univ : Set ℝ) ×ˢ Iio (-R)) :=
    isPreconnected_univ.prod isPreconnected_Iio
  have hD : IsPreconnected (Ioi R ×ˢ Iic (0 : ℝ)) := isPreconnected_Ioi.prod isPreconnected_Iic
  have e1 : -R - 1 < -R := by linarith
  have e2 : -R - 1 ≤ 0 := by linarith
  have e3 : R < R + 1 := by linarith
  have p1 : ((-R - 1, -R - 1) : ℝ × ℝ) ∈ Iio (-R) ×ˢ Iic (0 : ℝ) := ⟨e1, e2⟩
  have p2 : ((-R - 1, -R - 1) : ℝ × ℝ) ∈ (univ : Set ℝ) ×ˢ Iio (-R) := ⟨mem_univ _, e1⟩
  have p3 : ((R + 1, -R - 1) : ℝ × ℝ) ∈ (univ : Set ℝ) ×ˢ Iio (-R) := ⟨mem_univ _, e1⟩
  have p4 : ((R + 1, -R - 1) : ℝ × ℝ) ∈ Ioi R ×ˢ Iic (0 : ℝ) := ⟨e3, e2⟩
  have p5 : ((R + 1, -R - 1) : ℝ × ℝ) ∈
      Iio (-R) ×ˢ Iic (0 : ℝ) ∪ (univ : Set ℝ) ×ˢ Iio (-R) := Or.inr p3
  have hAB := IsPreconnected.union _ p1 p2 hA hB
  have hABD := IsPreconnected.union _ p5 p4 hAB hD
  have key : ∀ x, l.height x ≤ 0 → x ∉ l.chart.symm '' (Icc (-R) R ×ˢ Icc (-R) R) →
      l.chart x ∈ (Iio (-R) ×ˢ Iic (0 : ℝ) ∪ univ ×ˢ Iio (-R)) ∪ Ioi R ×ˢ Iic (0 : ℝ) := by
    intro x hx hxK
    by_cases h1 : (l.chart x).1 < -R
    · exact Or.inl (Or.inl ⟨h1, hx⟩)
    by_cases h2 : R < (l.chart x).1
    · exact Or.inr ⟨h2, hx⟩
    by_cases h3 : (l.chart x).2 < -R
    · exact Or.inl (Or.inr ⟨mem_univ _, h3⟩)
    exact (hxK ⟨l.chart x, ⟨⟨not_lt.1 h1, not_lt.1 h2⟩, not_lt.1 h3, le_trans hx hR⟩,
      l.chart.symm_apply_apply x⟩).elim
  refine ⟨l.chart.symm '' (Icc (-R) R ×ˢ Icc (-R) R),
    (isCompact_Icc.prod isCompact_Icc).image l.chart.symm.continuous, fun x y hx hy hxK hyK => ?_⟩
  refine ⟨l.chart.symm '' ((Iio (-R) ×ˢ Iic (0 : ℝ) ∪ univ ×ˢ Iio (-R)) ∪ Ioi R ×ˢ Iic (0 : ℝ)),
    hABD.image _ l.chart.symm.continuous.continuousOn,
    ⟨l.chart x, key x hx hxK, l.chart.symm_apply_apply x⟩,
    ⟨l.chart y, key y hy hyK, l.chart.symm_apply_apply y⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hh : l.height (l.chart.symm u) = u.2 := congrArg Prod.snd (l.chart.apply_symm_apply u)
  rw [hh]
  constructor
  · rcases hu with (hu | hu) | hu
    · exact hu.2
    · have h1 : u.2 < -R := hu.2
      linarith
    · exact hu.2
  · intro huK
    have h1 := hR' _ huK
    rw [l.chart.apply_symm_apply] at h1
    have h2 := abs_le.1 h1.1
    have h3 := abs_le.1 h1.2
    rcases hu with (hu | hu) | hu
    · have h4 : u.1 < -R := hu.1
      linarith
    · have h4 : u.2 < -R := hu.2
      linarith
    · have h4 : R < u.1 := hu.1
      linarith

/-- **(P).** If the line `z` meets the closed half-plane below `l` in a compact set, two sequences
that go to infinity in this half-plane are at last on the same side of `z`. -/
theorem same_side (z : Line F P) {K : Set P} (hK : IsCompact K)
    (hz : ∀ x, z.height x = 0 → l.height x ≤ 0 → x ∈ K) {a b : ℕ → P}
    (ha : ∀ K' : Set P, IsCompact K' → ∀ᶠ i in atTop, a i ∉ K')
    (hb : ∀ K' : Set P, IsCompact K' → ∀ᶠ i in atTop, b i ∉ K')
    (ha' : ∀ᶠ i in atTop, l.height (a i) ≤ 0) (hb' : ∀ᶠ i in atTop, l.height (b i) ≤ 0)
    (h : ∃ᶠ i in atTop, 0 < z.height (a i)) : ∀ᶠ j in atTop, 0 < z.height (b j) := by
  obtain ⟨K', hK', hj⟩ := l.one_end hK
  obtain ⟨i, hi, hi1, hi2⟩ := (h.and_eventually ((ha K' hK').and ha')).exists
  filter_upwards [hb K' hK', hb'] with j h1 h2
  obtain ⟨C, hC, hx, hy, hCK⟩ := hj _ _ hi2 h2 hi1 h1
  exact z.pos_of_preconnected hC
    (fun w hw h0 => (hCK w hw).2 (hz w h0 (hCK w hw).1)) hx hy hi

section Crossing

variable [ContinuousConstSMul F P] [ProperlyDiscontinuousSMul F P]

/-- If both ends of the line `z` are above `l`, then `z` meets the closed half-plane below `l` in a
compact set. -/
theorem exists_compact_inter {l z : Line F P}
    (hi : ∀ i j : ℤ, z.gen ^ i = l.gen ^ j → i = 0) (h1 : l.Above z.gen) (h2 : l.Above z.gen⁻¹) :
    ∃ K : Set P, IsCompact K ∧ ∀ x, z.height x = 0 → l.height x ≤ 0 → x ∈ K := by
  have hD := isCompact_piece z.chart 0
  have hDc : IsPreconnected (z.chart.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (-0) 0)) :=
    (isPreconnected_Icc.prod isPreconnected_Icc).image _ z.chart.symm.continuous.continuousOn
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    (h1.eventually_pos hi hD hDc)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (h2.eventually_pos (fun i j e => neg_eq_zero.1 (hi (-i) j (by rw [← inv_zpow', e]))) hD hDc)
  refine ⟨⋃ i ∈ Icc (-(N₂ : ℤ)) N₁, (fun x => z.gen ^ i • x) ''
      (z.chart.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (-0) 0)),
    (finite_Icc _ _).isCompact_biUnion fun i _ => hD.image (continuous_const_smul _), ?_⟩
  intro x hx hxl
  have hx' : |(z.chart x).2| ≤ 0 := by
    have h3 : (z.chart x).2 = 0 := hx
    rw [h3, abs_zero]
  obtain ⟨n, hn⟩ := exists_shift z.chart_gen hx'
  have h3 : z.gen ^ (-n) • z.gen ^ n • x = x := by rw [zpow_neg, inv_smul_smul]
  refine mem_iUnion₂.2 ⟨-n, ⟨?_, ?_⟩, z.gen ^ n • x, hn, h3⟩
  · by_contra h4
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
    have h5 := hN₂ k (by omega) _ hn
    rw [← zpow_natCast, inv_zpow', ← hk, h3] at h5
    linarith
  · by_contra h4
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    have h5 := hN₁ k (by omega) _ hn
    rw [← zpow_natCast, ← hk, h3] at h5
    linarith

/-- If both ends of `l` are above `m`, then `l` does not cross `m`. -/
theorem not_crosses {l m : Line F P} (hi : Indep l.gen m.gen) (h1 : m.Above l.gen)
    (h2 : m.Above l.gen⁻¹) : ¬ l.Crosses m.gen := by
  intro hc
  obtain ⟨K, hK, hz⟩ := exists_compact_inter (fun i j e => (hi i j e).1) h1 h2
  have hy : m.height (m.chart.symm 0) = 0 := congrArg Prod.snd (m.chart.apply_symm_apply 0)
  have ha : ∀ K' : Set P, IsCompact K' → ∀ᶠ i : ℕ in atTop, m.gen ^ i • m.chart.symm 0 ∉ K' :=
    fun K' hK' => eventually_notMem (fun i h => m.gen_zpow_eq_one h) hK' _
  have hb : ∀ K' : Set P, IsCompact K' → ∀ᶠ i : ℕ in atTop, m.gen⁻¹ ^ i • m.chart.symm 0 ∉ K' :=
    fun K' hK' => eventually_notMem (fun i h => m.gen_zpow_eq_one (by
      rwa [inv_zpow, inv_eq_one] at h)) hK' _
  have ha' : ∀ᶠ i : ℕ in atTop, m.height (m.gen ^ i • m.chart.symm 0) ≤ 0 :=
    Eventually.of_forall fun i => by rw [← zpow_natCast, m.height_zpow, hy]
  have hb' : ∀ᶠ i : ℕ in atTop, m.height (m.gen⁻¹ ^ i • m.chart.symm 0) ≤ 0 :=
    Eventually.of_forall fun i => by rw [← zpow_natCast, inv_zpow', m.height_zpow, hy]
  rcases hc with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have h5 := m.same_side l hK hz ha hb ha' hb' (h3 (m.chart.symm 0)).frequently
    obtain ⟨i, h6, h7⟩ := (h5.and (h4 (m.chart.symm 0))).exists
    exact lt_asymm h6 h7
  · have h5 := m.same_side l hK hz hb ha hb' ha' (h4 (m.chart.symm 0)).frequently
    obtain ⟨i, h6, h7⟩ := (h5.and (h3 (m.chart.symm 0))).exists
    exact lt_asymm h6 h7

theorem Crosses.symm {l m : Line F P} (hi : Indep l.gen m.gen) (hc : l.Crosses m.gen) :
    m.Crosses l.gen := by
  rcases m.above_or_below (g := l.gen) (fun i j e => (hi i j e).1) with h1 | h1 <;>
    rcases m.above_or_below (g := l.gen⁻¹) (fun i j e => (hi.inv_left i j e).1) with h2 | h2
  · exact absurd hc (not_crosses hi h1 h2)
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact absurd hc (not_crosses (m := m.flip) hi (m.above_flip.2 h1) (m.above_flip.2 h2))

/-- **3b. Crossing is symmetric.** -/
theorem crosses_comm {l m : Line F P} (hi : Indep l.gen m.gen) :
    l.Crosses m.gen ↔ m.Crosses l.gen :=
  ⟨fun h => h.symm hi, fun h => h.symm hi.symm⟩

end Crossing

section Congr

/-- For two lines with the same stabilizer, the height over one is bounded on each strip around the
other. -/
theorem exists_height_le {l m : Line F P} (h : m.gen ∈ Subgroup.zpowers l.gen) (d : ℝ) :
    ∃ c : ℝ, ∀ x, |m.height x| ≤ d → |l.height x| ≤ c := by
  obtain ⟨c, hc⟩ := (isCompact_piece m.chart d).exists_bound_of_continuousOn
    l.continuous_height.continuousOn
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := exists_shift m.chart_gen hx
  have h1 := hc _ hn
  rwa [l.height_of_mem (Subgroup.zpow_mem _ h n), Real.norm_eq_abs] at h1

/-- If `m` stays in a strip around `l`, the half-plane above this strip lies on one side of `m`. -/
theorem far_side {l m : Line F P} {c : ℝ} (hc : ∀ x, m.height x = 0 → |l.height x| ≤ c) :
    (∀ x, c < l.height x → 0 < m.height x) ∨ ∀ x, c < l.height x → m.height x < 0 := by
  have hC : IsPreconnected (l.chart.symm '' (univ ×ˢ Ioi c)) :=
    (isPreconnected_univ.prod isPreconnected_Ioi).image _ l.chart.symm.continuous.continuousOn
  have hm : ∀ x, c < l.height x → x ∈ l.chart.symm '' (univ ×ˢ Ioi c) := fun x hx =>
    ⟨l.chart x, ⟨mem_univ _, hx⟩, l.chart.symm_apply_apply x⟩
  have h0 : ∀ x ∈ l.chart.symm '' (univ ×ˢ Ioi c), m.height x ≠ 0 := by
    rintro _ ⟨u, hu, rfl⟩ h1
    have h2 := hc _ h1
    have h3 : l.height (l.chart.symm u) = u.2 := congrArg Prod.snd (l.chart.apply_symm_apply u)
    have h4 : c < u.2 := hu.2
    rw [h3] at h2
    exact absurd ((le_abs_self _).trans h2) (not_le.2 h4)
  by_cases h : ∃ x, c < l.height x ∧ 0 < m.height x
  · obtain ⟨x, hx, hx'⟩ := h
    exact Or.inl fun y hy => m.pos_of_preconnected hC h0 (hm x hx) (hm y hy) hx'
  · refine Or.inr fun y hy => lt_of_le_of_ne (not_lt.1 fun h1 => h ⟨y, hy, h1⟩) (h0 y (hm y hy))

/-- The two far half-planes of `l` do not both lie above `m`. -/
theorem not_both_above {l m : Line F P} (h : l.gen ∈ Subgroup.zpowers m.gen) {c : ℝ}
    (h1 : ∀ x, c < l.height x → 0 < m.height x) (h2 : ∀ x, c < -l.height x → 0 < m.height x) :
    False := by
  obtain ⟨d, hd⟩ := exists_height_le (l := m) (m := l) h c
  have h3 : m.height (m.chart.symm (0, -(|d| + 1))) = -(|d| + 1) :=
    congrArg Prod.snd (m.chart.apply_symm_apply (0, -(|d| + 1)))
  have h4 : ¬ 0 < m.height (m.chart.symm (0, -(|d| + 1))) := by
    rw [h3]
    linarith [abs_nonneg d]
  have h6 : ¬ c < l.height (m.chart.symm (0, -(|d| + 1))) := fun h => h4 (h1 _ h)
  have h7 : ¬ c < -l.height (m.chart.symm (0, -(|d| + 1))) := fun h => h4 (h2 _ h)
  have h8 : 0 < |d| + 1 := by linarith [abs_nonneg d]
  have h5 := hd _ (abs_le.2 ⟨by linarith [not_lt.1 h7], not_lt.1 h6⟩)
  rw [h3, abs_neg, abs_of_pos h8] at h5
  linarith [le_abs_self d]

/-- Far away from `l` the two sides of `l` are the two sides of `m`, perhaps exchanged. -/
theorem exists_far_sign {l m : Line F P} (h : Subgroup.zpowers l.gen = Subgroup.zpowers m.gen) :
    ∃ c : ℝ, ((∀ x, c < l.height x → 0 < m.height x) ∧ ∀ x, c < -l.height x → m.height x < 0) ∨
      ((∀ x, c < l.height x → m.height x < 0) ∧ ∀ x, c < -l.height x → 0 < m.height x) := by
  have hml : m.gen ∈ Subgroup.zpowers l.gen := by
    rw [h]
    exact Subgroup.mem_zpowers m.gen
  have hlm : l.gen ∈ Subgroup.zpowers m.gen := by
    rw [← h]
    exact Subgroup.mem_zpowers l.gen
  obtain ⟨c, hc0⟩ := exists_height_le hml 0
  have hc1 : ∀ x, m.height x = 0 → |l.height x| ≤ c := fun x hx =>
    hc0 x (by rw [hx, abs_zero])
  have hc2 : ∀ x, m.height x = 0 → |l.flip.height x| ≤ c := fun x hx => by
    rw [height_flip, abs_neg]
    exact hc1 x hx
  refine ⟨c, ?_⟩
  rcases far_side hc1 with h1 | h1 <;> rcases far_side hc2 with h2 | h2
  · exact (not_both_above hlm h1 h2).elim
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · refine (not_both_above (m := m.flip) (c := c) hlm (fun x hx => ?_) fun x hx => ?_).elim
    · rw [height_flip]
      exact neg_pos.2 (h1 x hx)
    · rw [height_flip]
      exact neg_pos.2 (h2 x hx)

/-- A chart in which `w` is the shift, as a line for the group that `w` generates. For `F` it need
not be a line, because translates of `ℝ × 0` may meet `ℝ × 0`. -/
def ofChart (Ψ : P ≃ₜ ℝ × ℝ) (w : F) (hΨ : ∀ x, Ψ (w • x) = ((Ψ x).1 + 1, (Ψ x).2)) :
    Line (Subgroup.zpowers w) P where
  chart := Ψ
  gen := ⟨w, Subgroup.mem_zpowers w⟩
  chart_gen := hΨ
  disjoint g hg := by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 g.2
    exact absurd (Subgroup.mem_zpowers_iff.2 ⟨n, Subtype.ext hn⟩) hg

variable [ContinuousConstSMul F P] [ProperlyDiscontinuousSMul F P]

/-- If the sign of `f` far away from `l` is the side of `l`, then `f` sees the side of every end. -/
theorem above_iff_of_sign (l : Line F P) {f : P → ℝ} {c : ℝ} (h1 : ∀ x, c < l.height x → 0 < f x)
    (h2 : ∀ x, c < -l.height x → f x < 0) {k : F} (hk : ∀ i j : ℤ, k ^ i = l.gen ^ j → i = 0) :
    (l.Above k ↔ ∀ x, ∀ᶠ i : ℕ in atTop, 0 < f (k ^ i • x)) ∧
      (l.Below k ↔ ∀ x, ∀ᶠ i : ℕ in atTop, f (k ^ i • x) < 0) := by
  have up : l.Above k → ∀ x, ∀ᶠ i : ℕ in atTop, 0 < f (k ^ i • x) := by
    intro hka x
    filter_upwards [hka x, l.eventually_far hk (isCompact_singleton (x := x)) c] with i h3 h4
    have h5 := h4 x (mem_singleton x)
    rw [abs_of_pos h3] at h5
    exact h1 _ h5
  have dn : l.Below k → ∀ x, ∀ᶠ i : ℕ in atTop, f (k ^ i • x) < 0 := by
    intro hka x
    filter_upwards [hka x, l.eventually_far hk (isCompact_singleton (x := x)) c] with i h3 h4
    have h5 := h4 x (mem_singleton x)
    rw [abs_of_neg h3] at h5
    exact h2 _ h5
  refine ⟨⟨up, fun H => ?_⟩, ⟨dn, fun H => ?_⟩⟩
  · rcases l.above_or_below hk with h | h
    · exact h
    · obtain ⟨i, h3, h4⟩ := ((H (l.chart.symm 0)).and (dn h (l.chart.symm 0))).exists
      exact absurd h3 (lt_asymm h4)
  · rcases l.above_or_below hk with h | h
    · obtain ⟨i, h3, h4⟩ := ((H (l.chart.symm 0)).and (up h (l.chart.symm 0))).exists
      exact absurd h3 (lt_asymm h4)
    · exact h

/-- If the sign of `f` far away from `l` is the side of `l`, perhaps exchanged, then `f` sees
whether `l` crosses `g`. -/
theorem crosses_iff_of_sign (l : Line F P) {f : P → ℝ} {c : ℝ}
    (h : ((∀ x, c < l.height x → 0 < f x) ∧ ∀ x, c < -l.height x → f x < 0) ∨
      ((∀ x, c < l.height x → f x < 0) ∧ ∀ x, c < -l.height x → 0 < f x)) {g : F}
    (hg : Indep g l.gen) :
    l.Crosses g ↔
      ((∀ x, ∀ᶠ i : ℕ in atTop, 0 < f (g ^ i • x)) ∧ ∀ x, ∀ᶠ i : ℕ in atTop, f (g⁻¹ ^ i • x) < 0) ∨
      ((∀ x, ∀ᶠ i : ℕ in atTop, f (g ^ i • x) < 0) ∧
        ∀ x, ∀ᶠ i : ℕ in atTop, 0 < f (g⁻¹ ^ i • x)) := by
  have k1 : ∀ i j : ℤ, g ^ i = l.gen ^ j → i = 0 := fun i j e => (hg i j e).1
  have k2 : ∀ i j : ℤ, g⁻¹ ^ i = l.gen ^ j → i = 0 := fun i j e => (hg.inv_left i j e).1
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have a1 := l.above_iff_of_sign h1 h2 k1
    have a2 := l.above_iff_of_sign h1 h2 k2
    exact or_congr (and_congr a1.1 a2.2) (and_congr a1.2 a2.1)
  · have h1' : ∀ x, c < -l.flip.height x → f x < 0 := fun x hx =>
      h1 x (by rwa [height_flip, neg_neg] at hx)
    have a1 := l.flip.above_iff_of_sign h2 h1' k1
    have a2 := l.flip.above_iff_of_sign h2 h1' k2
    exact l.crosses_flip.symm.trans (or_congr (and_congr a1.1 a2.2) (and_congr a1.2 a2.1))

/-- **3b. The stabilizer decides which elements a line crosses.** -/
theorem crosses_congr {l m : Line F P} (h : Subgroup.zpowers l.gen = Subgroup.zpowers m.gen) {g : F}
    (hg : Indep g l.gen) : l.Crosses g ↔ m.Crosses g := by
  obtain ⟨c, hc⟩ := exists_far_sign h
  exact l.crosses_iff_of_sign hc hg

variable {Ψ : P ≃ₜ ℝ × ℝ} (hΨ : ∀ x, Ψ (l.gen • x) = ((Ψ x).1 + 1, (Ψ x).2))
include hΨ

/-- **Every chart in which the generator of `l` is the shift sees which elements cross `l`.** -/
theorem crosses_iff_chart {g : F} (hg : Indep g l.gen) :
    l.Crosses g ↔
      ((∀ x, ∀ᶠ i : ℕ in atTop, 0 < (Ψ (g ^ i • x)).2) ∧
        ∀ x, ∀ᶠ i : ℕ in atTop, (Ψ (g⁻¹ ^ i • x)).2 < 0) ∨
      ((∀ x, ∀ᶠ i : ℕ in atTop, (Ψ (g ^ i • x)).2 < 0) ∧
        ∀ x, ∀ᶠ i : ℕ in atTop, 0 < (Ψ (g⁻¹ ^ i • x)).2) := by
  obtain ⟨c, hc⟩ := exists_far_sign (l := ofChart l.chart l.gen l.chart_gen)
    (m := ofChart Ψ l.gen hΨ) rfl
  exact l.crosses_iff_of_sign (f := fun x => (Ψ x).2) (c := c) hc hg

omit [ContinuousConstSMul F P] in
/-- Such a chart also sees that the powers of `g` leave every strip. -/
theorem eventually_far_chart {g : F} (hg : ∀ i j : ℤ, g ^ i = l.gen ^ j → i = 0) (d : ℝ) (x : P) :
    ∀ᶠ i : ℕ in atTop, d < |(Ψ (g ^ i • x)).2| := by
  obtain ⟨c, hc⟩ := exists_height_le (l := ofChart l.chart l.gen l.chart_gen)
    (m := ofChart Ψ l.gen hΨ) (Subgroup.mem_zpowers _) d
  filter_upwards [l.eventually_far hg (isCompact_singleton (x := x)) c] with i hi
  by_contra h
  have h1 : |l.height (g ^ i • x)| ≤ c := hc (g ^ i • x) (not_lt.1 h)
  exact absurd h1 (not_le.2 (hi x (mem_singleton x)))

end Congr

section Translate

variable [ContinuousConstSMul F P]

/-- The translate of a line by an element of the group. -/
def translate (g : F) : Line F P where
  chart := (Homeomorph.smul g⁻¹).trans l.chart
  gen := g * l.gen * g⁻¹
  chart_gen x := by
    have h : g⁻¹ • (g * l.gen * g⁻¹) • x = l.gen • g⁻¹ • x := by
      rw [mul_smul, mul_smul, inv_smul_smul]
    exact (congrArg l.chart h).trans (l.chart_gen (g⁻¹ • x))
  disjoint h hh x hx := by
    have h1 : g⁻¹ * h * g ∉ Subgroup.zpowers l.gen := by
      intro h2
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h2
      refine hh (Subgroup.mem_zpowers_iff.2 ⟨n, ?_⟩)
      rw [conj_zpow, hn]
      group
    have h3 := l.disjoint _ h1 (g⁻¹ • x) hx
    rw [← mul_smul, mul_inv_cancel_right, mul_smul] at h3
    exact h3

theorem gen_translate (g : F) : (l.translate g).gen = g * l.gen * g⁻¹ := rfl

theorem height_translate (g : F) (x : P) : (l.translate g).height x = l.height (g⁻¹ • x) := rfl

omit [TopologicalSpace P] [ContinuousConstSMul F P] in
theorem conj_pow_smul (g h : F) (i : ℕ) (x : P) :
    (g⁻¹ * h * g) ^ i • x = g⁻¹ • h ^ i • g • x := by
  have h1 := conj_pow (i := i) (a := g⁻¹) (b := h)
  rw [inv_inv] at h1
  rw [h1, mul_smul, mul_smul]

theorem above_translate {g h : F} : (l.translate g).Above h ↔ l.Above (g⁻¹ * h * g) := by
  constructor
  · intro H x
    filter_upwards [H (g • x)] with i hi
    rw [conj_pow_smul]
    exact hi
  · intro H x
    filter_upwards [H (g⁻¹ • x)] with i hi
    rw [conj_pow_smul, smul_inv_smul] at hi
    exact hi

theorem below_translate {g h : F} : (l.translate g).Below h ↔ l.Below (g⁻¹ * h * g) := by
  constructor
  · intro H x
    filter_upwards [H (g • x)] with i hi
    rw [conj_pow_smul]
    exact hi
  · intro H x
    filter_upwards [H (g⁻¹ • x)] with i hi
    rw [conj_pow_smul, smul_inv_smul] at hi
    exact hi

theorem crosses_translate {g h : F} : (l.translate g).Crosses h ↔ l.Crosses (g⁻¹ * h * g) := by
  have h1 : (g⁻¹ * h * g)⁻¹ = g⁻¹ * h⁻¹ * g := by group
  unfold Crosses
  rw [above_translate, below_translate, above_translate, below_translate, h1]

end Translate

end Line

end GroupApproximation.LochNess

end
