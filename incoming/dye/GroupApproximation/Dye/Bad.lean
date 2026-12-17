import GroupApproximation.Dye.Cocycles
import GroupApproximation.Dye.Counting

/-!
# The bad sets

Let a link between the odometer and a transformation `T` with types be given.  Colour `x` at every
level `i` by the type `L i x` of its image.  Three things may go wrong with the tile of `x` of size
`2 ^ n`:

* `Short n D`: some step of the odometer along the tile is a step of length at least `D` for `T`;
* `Mixed n i t`: the runs of level `i` around `x` are those of the number `t + 1` or later ones,
  hence much longer than the tile, but the tile has more than one type of level `i`;
* `Crowded n i k`: the tile lies in the type `k` of level `i + 1`, whose runs are much shorter than
  the tile, but some type of level `i` fills more than twice its share.

Their measures are small if `n` lies between two consecutive run lengths
(`measureReal_mixed_le`, `measureReal_crowded_le`).
-/

open Filter Finset MeasureTheory
open scoped NNReal

namespace NoQuantitativeDye

/-! ## Measurability of sets with finite quantifiers and counts -/

section Measurability

variable {Z : Type*} [MeasurableSpace Z] {P : ℕ → Z → Prop}

theorem measurableSet_exists_lt (n : ℕ) (h : ∀ q, MeasurableSet {z | P q z}) :
    MeasurableSet {z | ∃ q < n, P q z} := by
  have h1 : {z | ∃ q < n, P q z} = ⋃ q, ⋃ (_ : q < n), {z | P q z} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
  rw [h1]
  exact MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ h q

theorem measurableSet_forall_lt (n : ℕ) (h : ∀ q, MeasurableSet {z | P q z}) :
    MeasurableSet {z | ∀ q < n, P q z} := by
  have h1 : {z | ∀ q < n, P q z} = ⋂ q, ⋂ (_ : q < n), {z | P q z} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
  rw [h1]
  exact MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ h q

theorem measurable_cnt (n : ℕ) (h : ∀ q, MeasurableSet {z | P q z}) :
    Measurable fun z ↦ cnt n fun q ↦ P q z := by
  classical
  have h1 : (fun z ↦ cnt n fun q ↦ P q z) = fun z ↦ ∑ q ∈ range n, if P q z then 1 else 0 := by
    funext z
    rw [cnt_eq_card, card_filter]
  rw [h1]
  exact Finset.measurable_fun_sum _ fun q _ ↦
    Measurable.ite (h q) measurable_const measurable_const

/-- A condition on the value of a measurable function with values in a countable discrete space. -/
theorem measurableSet_discrete {κ : Type*} [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {f : Z → κ} (hf : Measurable f) (p : κ → Prop) : MeasurableSet {z | p (f z)} :=
  hf (MeasurableSet.of_discrete (s := {a | p a}))

end Measurability

/-- An integer translation that does not leave the tile. -/
theorem base_add_int {n s : ℕ} {x : ℤ_[2]} {a : ℤ} (ha : a.natAbs ≤ s) (h1 : s ≤ pos n x)
    (h2 : pos n x + s < 2 ^ n) : base n (x + a) = base n x := by
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = pos n x + a := ⟨(pos n x + a).toNat, by omega⟩
  have h3 : x + (a : ℤ_[2]) = base n x + p := by
    have h4 : ((p : ℤ) : ℤ_[2]) = ((pos n x + a : ℤ) : ℤ_[2]) := by rw [hp]
    push_cast at h4
    rw [h4, ← add_assoc, base_add_pos]
  rw [h3, base_add_of_base (pos_base n x) (by omega)]

namespace Link

variable {R : ℕ → ℕ} {φ : ℝ≥0 → ℝ≥0} {M : TypeModel R} (E : Link φ M)

/-- Almost every point is nice, together with the first points of its tiles. -/
theorem ae_nice_base (n : ℕ) : ∀ᵐ x ∂haar, E.Nice x ∧ E.Nice (base n x) := by
  filter_upwards [E.ae_nice, ae_add_int E.ae_nice] with x h1 h2
  refine ⟨h1, ?_⟩
  have h3 := h2 (-(pos n x : ℤ))
  have h4 : x + ((-(pos n x : ℤ) : ℤ) : ℤ_[2]) = base n x := by
    unfold base
    push_cast
    ring
  rwa [h4] at h3

/-! ## Tiles with a long step -/

/-- Some step along the tile of size `2 ^ n` is a step of length at least `D` for `T`. -/
def Short (n D : ℕ) : Set ℤ_[2] :=
  {x | ∃ q < 2 ^ n, D ≤ (E.β (base n x + (q : ℕ))).natAbs}

theorem measurableSet_short (n D : ℕ) : MeasurableSet (E.Short n D) :=
  measurableSet_exists_lt _ fun q ↦ measurableSet_discrete
    (E.measurable_β.comp ((measurable_base n).add_const (q : ℤ_[2]))) fun a ↦ D ≤ a.natAbs

theorem measureReal_short_le (n D : ℕ) :
    haar.real (E.Short n D) ≤ 2 ^ n * haar.real {x | D ≤ (E.β x).natAbs} := by
  refine haar_le_of_tiles n (E.measurableSet_short n D)
    (measurableSet_discrete E.measurable_β fun a ↦ D ≤ a.natAbs) (by positivity)
    (Eventually.of_forall fun z hz ↦ ?_)
  by_cases h : ∃ q < 2 ^ n, D ≤ (E.β (z + (q : ℕ))).natAbs
  · obtain ⟨q, hq, hD⟩ := h
    have h1 : 1 ≤ cnt (2 ^ n) fun q ↦ z + (q : ℤ_[2]) ∈ {x | D ≤ (E.β x).natAbs} :=
      cnt_pos hq hD
    have h2 := cnt_le (2 ^ n) fun q ↦ z + (q : ℤ_[2]) ∈ E.Short n D
    have h3 := h2.trans (Nat.le_mul_of_pos_right (2 ^ n) h1)
    exact_mod_cast h3
  · have h1 : cnt (2 ^ n) (fun q ↦ z + (q : ℤ_[2]) ∈ E.Short n D) = 0 := by
      refine cnt_of_forall_not fun q hq hmem ↦ h ?_
      obtain ⟨q', hq', hD⟩ := hmem
      rw [base_add_of_base hz hq] at hD
      exact ⟨q', hq', hD⟩
    rw [h1, Nat.cast_zero]
    positivity

/-! ## Tiles with several types although the runs are long -/

/-- The run of level `i` that contains the image of `x` has a number larger than `t`, but the tile
of size `2 ^ n` has a point of another type. -/
def Mixed (n i t : ℕ) : Set ℤ_[2] :=
  {x | t < 2 ^ (i + 1) + E.L (i + 1) x ∧ ∃ q < 2 ^ n, E.L i (base n x + (q : ℕ)) ≠ E.L i x}

theorem measurable_L_base (n i q : ℕ) : Measurable fun x ↦ E.L i (base n x + (q : ℕ)) :=
  (E.measurable_L i).comp ((measurable_base n).add_const (q : ℤ_[2]))

theorem measurableSet_mixed (n i t : ℕ) : MeasurableSet (E.Mixed n i t) := by
  refine MeasurableSet.inter
    (measurableSet_discrete (E.measurable_L (i + 1)) fun a ↦ t < 2 ^ (i + 1) + a)
    (measurableSet_exists_lt _ fun q ↦ ?_)
  exact (measurableSet_eq_fun (E.measurable_L_base n i q) (E.measurable_L i)).compl

theorem measureReal_mixed_le (hR : StrictMono R) (n i t D : ℕ) :
    haar.real (E.Mixed n i t) ≤ 2 ^ n * haar.real {x | D ≤ (E.β x).natAbs} +
      2 ^ (i + 1) * (2 * (2 ^ n * D) / 2 ^ R (t + 1)) := by
  -- the points whose image is close to an end of a run of type `k`
  let V : ℕ → Set M.Y := fun k ↦
    {y | t < 2 ^ (i + 1) + k ∧ (pos (R (2 ^ (i + 1) + k)) (M.π y) < 2 ^ n * D ∨
      2 ^ R (2 ^ (i + 1) + k) ≤ pos (R (2 ^ (i + 1) + k)) (M.π y) + 2 ^ n * D)}
  have hVm : ∀ k, MeasurableSet (V k) := fun k ↦
    measurableSet_discrete ((measurable_pos (R (2 ^ (i + 1) + k))).comp M.measurable_π)
      fun p ↦ t < 2 ^ (i + 1) + k ∧ (p < 2 ^ n * D ∨ 2 ^ R (2 ^ (i + 1) + k) ≤ p + 2 ^ n * D)
  have hV : ∀ k, M.ν.real (V k) ≤ 2 * (2 ^ n * D) / 2 ^ R (t + 1) := by
    intro k
    by_cases hk : t < 2 ^ (i + 1) + k
    · set r := R (2 ^ (i + 1) + k) with hr
      have h1 := measureReal_pos_lt_le M.mp M.measurable_π M.π_T r (2 ^ n * D)
      have h2 := measureReal_le_pos_add_le M.mp M.measurable_π M.π_T r (2 ^ n * D)
      have h3 : M.ν.real (V k) ≤ M.ν.real ({y | pos r (M.π y) < 2 ^ n * D} ∪
          {y | 2 ^ r ≤ pos r (M.π y) + 2 ^ n * D}) :=
        measureReal_mono fun y hy ↦ hy.2
      have h4 := measureReal_union_le (μ := M.ν) {y | pos r (M.π y) < 2 ^ n * D}
        {y | 2 ^ r ≤ pos r (M.π y) + 2 ^ n * D}
      have h5 : ((2 ^ n * D : ℕ) : ℝ) / 2 ^ r ≤ ((2 ^ n * D : ℕ) : ℝ) / 2 ^ R (t + 1) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact pow_le_pow_right₀ one_le_two (hR.monotone hk)
      have h6 : (2 * (2 ^ n * D) / 2 ^ R (t + 1) : ℝ) =
          ((2 ^ n * D : ℕ) : ℝ) / 2 ^ R (t + 1) + ((2 ^ n * D : ℕ) : ℝ) / 2 ^ R (t + 1) := by
        push_cast
        ring
      rw [h6]
      linarith
    · have h1 : V k = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦ hk hy.1
      rw [h1, measureReal_empty]
      positivity
  have hsub : ∀ᵐ x ∂haar, x ∈ E.Mixed n i t →
      x ∈ E.Short n D ∪ ⋃ k ∈ range (2 ^ (i + 1)), E.F ⁻¹' V k := by
    filter_upwards [E.ae_nice_base n] with x hx hmem
    obtain ⟨hnice, hbase⟩ := hx
    obtain ⟨ht, q, hq, hne⟩ := hmem
    by_cases hshort : x ∈ E.Short n D
    · exact Or.inl hshort
    refine Or.inr (Set.mem_iUnion₂.2 ⟨E.L (i + 1) x, mem_range.2 (E.L_lt _ x), ht, ?_⟩)
    by_contra hcon
    rw [not_or, not_lt, not_le] at hcon
    have hβ : ∀ q < 2 ^ n, (E.β (base n x + (q : ℕ))).natAbs ≤ D := fun q hq ↦ by
      by_contra h
      exact hshort ⟨q, hq, (not_le.1 h).le⟩
    obtain ⟨b, hb, hF⟩ := hbase.exists_zpow hβ (pos_lt n x) hq
    rw [base_add_pos] at hF
    refine hne ?_
    change M.typ i (E.F (base n x + (q : ℕ))) = M.typ i (E.F x)
    rw [hF]
    exact hnice.good.typ_zpow_eq hR hb hcon.1 hcon.2
  calc haar.real (E.Mixed n i t)
      ≤ haar.real (E.Short n D ∪ ⋃ k ∈ range (2 ^ (i + 1)), E.F ⁻¹' V k) :=
        measureReal_le_of_ae hsub
    _ ≤ haar.real (E.Short n D) + haar.real (⋃ k ∈ range (2 ^ (i + 1)), E.F ⁻¹' V k) :=
        measureReal_union_le _ _
    _ ≤ 2 ^ n * haar.real {x | D ≤ (E.β x).natAbs} +
          2 ^ (i + 1) * (2 * (2 ^ n * D) / 2 ^ R (t + 1)) := by
        refine add_le_add (E.measureReal_short_le n D) ?_
        refine (measureReal_biUnion_finset_le _ _).trans ?_
        have h1 : ∀ k ∈ range (2 ^ (i + 1)), haar.real (E.F ⁻¹' V k) ≤
            2 * (2 ^ n * D) / 2 ^ R (t + 1) := fun k _ ↦ by
          rw [E.F_mp.measureReal_preimage (hVm k).nullMeasurableSet]
          exact hV k
        refine (sum_le_sum h1).trans_eq ?_
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-! ## Tiles with too many points of one type although the runs are short -/

/-- The image of `x` has the type `k` at level `i + 1`, and a full period of the types of level `i`
starting there leaves the block or the tile of size `2 ^ n`. -/
def Leaves (n i k : ℕ) : Set ℤ_[2] :=
  {x | E.L (i + 1) x = k ∧
    (2 ^ R (2 ^ (i + 1 + 1)) ≤
        pos (R (2 ^ (i + 1 + 1))) (M.π (E.F x)) + 2 ^ (R (2 ^ (i + 1) + k) + i) ∨
      ∃ a < 2 ^ (R (2 ^ (i + 1) + k) + i), base n (E.move ((a : ℕ) : ℤ) x) ≠ base n x)}

/-- All points of the tile have the type `k` at level `i + 1`, and some type of level `i` fills more
than twice its share of the tile. -/
def Crowded (n i k : ℕ) : Set ℤ_[2] :=
  {x | (∀ q < 2 ^ n, E.L (i + 1) (base n x + (q : ℕ)) = k) ∧
    ∃ l < 2 ^ i, 2 * 2 ^ n < 2 ^ i * cnt (2 ^ n) fun q ↦ E.L i (base n x + (q : ℕ)) = l}

theorem measurableSet_leaves (n i k : ℕ) : MeasurableSet (E.Leaves n i k) := by
  refine MeasurableSet.inter (measurableSet_discrete (E.measurable_L (i + 1)) fun a ↦ a = k)
    (MeasurableSet.union ?_ (measurableSet_exists_lt _ fun a ↦ ?_))
  · exact measurableSet_discrete ((measurable_pos (R (2 ^ (i + 1 + 1)))).comp
      (M.measurable_π.comp E.F_mp.measurable))
      fun p ↦ 2 ^ R (2 ^ (i + 1 + 1)) ≤ p + 2 ^ (R (2 ^ (i + 1) + k) + i)
  · exact (measurableSet_eq_fun ((measurable_base n).comp (E.measurePreserving_move _).measurable)
      (measurable_base n)).compl

theorem measurableSet_crowded (n i k : ℕ) : MeasurableSet (E.Crowded n i k) := by
  refine MeasurableSet.inter
    (measurableSet_forall_lt _ fun q ↦
      measurableSet_discrete (E.measurable_L_base n (i + 1) q) fun a ↦ a = k)
    (measurableSet_exists_lt (P := fun l x ↦ 2 * 2 ^ n < 2 ^ i * cnt (2 ^ n) fun q ↦
      E.L i (base n x + (q : ℕ)) = l) _ fun l ↦ ?_)
  exact measurableSet_discrete (measurable_cnt (2 ^ n) fun q ↦
    measurableSet_discrete (E.measurable_L_base n i q) fun a ↦ a = l)
    fun c ↦ 2 * 2 ^ n < 2 ^ i * c

theorem measureReal_leaves_le (n i k s : ℕ) :
    haar.real (E.Leaves n i k) ≤
      2 ^ (R (2 ^ (i + 1) + k) + i) / 2 ^ R (2 ^ (i + 1 + 1)) +
        2 ^ (R (2 ^ (i + 1) + k) + i) *
          (2 * s / 2 ^ n + haar.real {x | s ≤ (E.α x).natAbs}) := by
  set P := 2 ^ (R (2 ^ (i + 1) + k) + i) with hP
  set b := R (2 ^ (i + 1 + 1)) with hb
  -- the points that may leave their tile in one step
  let X : Set ℤ_[2] := ({x | pos n x < s} ∪ {x | 2 ^ n ≤ pos n x + s}) ∪
    {x | s ≤ (E.α x).natAbs}
  have hXm : MeasurableSet X :=
    ((measurableSet_discrete (measurable_pos n) fun p ↦ p < s).union
      (measurableSet_discrete (measurable_pos n) fun p ↦ 2 ^ n ≤ p + s)).union
      (measurableSet_discrete E.measurable_α fun a ↦ s ≤ a.natAbs)
  have hX : haar.real X ≤ 2 * s / 2 ^ n + haar.real {x | s ≤ (E.α x).natAbs} := by
    have h1 := measureReal_pos_lt_le measurePreserving_odometer (π := id) measurable_id
      odometer_apply n s
    have h2 := measureReal_le_pos_add_le measurePreserving_odometer (π := id) measurable_id
      odometer_apply n s
    simp only [id_eq] at h1 h2
    have h3 := measureReal_union_le (μ := haar) ({x | pos n x < s} ∪ {x | 2 ^ n ≤ pos n x + s})
      {x | s ≤ (E.α x).natAbs}
    have h4 := measureReal_union_le (μ := haar) {x | pos n x < s} {x | 2 ^ n ≤ pos n x + s}
    have h5 : (2 * s / 2 ^ n : ℝ) = s / 2 ^ n + s / 2 ^ n := by ring
    rw [h5]
    refine h3.trans ?_
    linarith
  have hY : MeasurableSet {y | 2 ^ b ≤ pos b (M.π y) + P} :=
    measurableSet_discrete ((measurable_pos b).comp M.measurable_π) fun p ↦ 2 ^ b ≤ p + P
  have hsub : ∀ᵐ x ∂haar, x ∈ E.Leaves n i k →
      x ∈ E.F ⁻¹' {y | 2 ^ b ≤ pos b (M.π y) + P} ∪
        ⋃ a ∈ range P, E.move ((a : ℕ) : ℤ) ⁻¹' X := by
    filter_upwards [E.ae_nice, E.ae_nice_move] with x hx hmove hmem
    rcases hmem.2 with h | h
    · exact Or.inl h
    refine Or.inr ?_
    by_contra hcon
    have hin : ∀ a < P, E.move ((a : ℕ) : ℤ) x ∉ X := fun a ha hmemX ↦
      hcon (Set.mem_iUnion₂.2 ⟨a, mem_range.2 ha, hmemX⟩)
    -- so the orbit stays in the tile
    have hstay : ∀ a < P, base n (E.move ((a : ℕ) : ℤ) x) = base n x := by
      intro a
      induction a with
      | zero =>
        intro _
        rw [Nat.cast_zero, hx.move_zero]
      | succ a ih =>
        intro ha
        have ha' : a < P := by omega
        have h1 := hin a ha'
        have h2 : ¬ pos n (E.move ((a : ℕ) : ℤ) x) < s := fun h ↦ h1 (Or.inl (Or.inl h))
        have h3 : ¬ 2 ^ n ≤ pos n (E.move ((a : ℕ) : ℤ) x) + s := fun h ↦
          h1 (Or.inl (Or.inr h))
        have h4 : ¬ s ≤ (E.α (E.move ((a : ℕ) : ℤ) x)).natAbs := fun h ↦ h1 (Or.inr h)
        rw [Nat.cast_succ, hx.move_succ (hmove a),
          base_add_int (not_le.1 h4).le (not_lt.1 h2) (not_le.1 h3), ih ha']
    obtain ⟨a, ha, hne⟩ := h
    exact hne (hstay a ha)
  calc haar.real (E.Leaves n i k)
      ≤ haar.real (E.F ⁻¹' {y | 2 ^ b ≤ pos b (M.π y) + P} ∪
          ⋃ a ∈ range P, E.move ((a : ℕ) : ℤ) ⁻¹' X) := measureReal_le_of_ae hsub
    _ ≤ haar.real (E.F ⁻¹' {y | 2 ^ b ≤ pos b (M.π y) + P}) +
          haar.real (⋃ a ∈ range P, E.move ((a : ℕ) : ℤ) ⁻¹' X) := measureReal_union_le _ _
    _ ≤ (P : ℝ) / 2 ^ b + P * (2 * s / 2 ^ n + haar.real {x | s ≤ (E.α x).natAbs}) := by
        refine add_le_add ?_ ?_
        · rw [E.F_mp.measureReal_preimage hY.nullMeasurableSet]
          exact measureReal_le_pos_add_le M.mp M.measurable_π M.π_T b P
        · refine (measureReal_biUnion_finset_le _ _).trans ?_
          have h1 : ∀ a ∈ range P, haar.real (E.move ((a : ℕ) : ℤ) ⁻¹' X) ≤
              2 * s / 2 ^ n + haar.real {x | s ≤ (E.α x).natAbs} := fun a _ ↦ by
            rw [(E.measurePreserving_move _).measureReal_preimage hXm.nullMeasurableSet]
            exact hX
          refine (sum_le_sum h1).trans_eq ?_
          rw [sum_const, card_range, nsmul_eq_mul]
    _ = _ := by simp only [hP, Nat.cast_pow, Nat.cast_ofNat]

variable {E}

/-- The counting: along a tile inside the type `k` every type of level `i` fills its share, up to
the points from which a period leaves the tile or the block. -/
theorem Nice.cnt_le {z : ℤ_[2]} (hz : E.Nice z) (hR : StrictMono R) {n i k l : ℕ}
    (hz0 : pos n z = 0) (hk : ∀ q < 2 ^ n, E.L (i + 1) (z + (q : ℕ)) = k) (hl : l < 2 ^ i) :
    2 ^ i * cnt (2 ^ n) (fun q ↦ E.L i (z + (q : ℕ)) = l) ≤
      2 ^ n + 2 ^ i * cnt (2 ^ n) fun q ↦ z + (q : ℤ_[2]) ∈ E.Leaves n i k := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, r = R (2 ^ (i + 1) + k) := ⟨_, rfl⟩
  let f : ℕ → M.Y := fun q ↦ E.F (z + (q : ℕ))
  have hGf : ∀ q, E.G (f q) = z + (q : ℕ) := fun q ↦ (hz.add_natCast q).G_F_self
  have hinj : Set.InjOn f (range (2 ^ n) : Finset ℕ) := fun q _ q' _ h ↦ by
    have h1 : z + (q : ℤ_[2]) = z + (q' : ℤ_[2]) := by rw [← hGf q, ← hGf q', h]
    exact_mod_cast add_left_cancel h1
  let Q : Finset M.Y := (range (2 ^ n)).image f
  have hcard : ∀ (A : Set M.Y) [DecidablePred fun y ↦ y ∈ A],
      #{y ∈ Q | y ∈ A} = cnt (2 ^ n) fun q ↦ f q ∈ A := fun A _ ↦ by
    rw [filter_image, card_image_of_injOn (hinj.mono (coe_subset.2 (filter_subset _ _)))]
    exact (cnt_eq_card _ _).symm
  have hQ : #Q = 2 ^ n := by rw [card_image_of_injOn hinj, card_range]
  have key := mul_card_label_le M.T.toEquiv Q {y | M.typ i y = l} {y | E.G y ∈ E.Leaves n i k}
    (2 ^ (r + i)) (2 ^ r) ?_ ?_
  · rw [hcard, hcard, hQ] at key
    have h1 : cnt (2 ^ n) (fun q ↦ f q ∈ {y | E.G y ∈ E.Leaves n i k}) =
        cnt (2 ^ n) fun q ↦ z + (q : ℤ_[2]) ∈ E.Leaves n i k :=
      cnt_congr fun q _ ↦ by rw [Set.mem_setOf_eq, hGf]
    rw [h1, pow_add] at key
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos r)
    calc 2 ^ r * (2 ^ i * cnt (2 ^ n) fun q ↦ E.L i (z + (q : ℕ)) = l)
        = 2 ^ r * 2 ^ i * cnt (2 ^ n) fun q ↦ f q ∈ {y | M.typ i y = l} :=
          (mul_assoc _ _ _).symm
      _ ≤ _ := key
      _ = _ := by ring
  -- outside `Leaves` a period stays in the tile
  · intro y hy hyM a ha
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
    have hq' := mem_range.1 hq
    have hnice := hz.add_natCast q
    have hmem : z + (q : ℤ_[2]) ∉ E.Leaves n i k := fun h ↦ hyM (by
      rw [Set.mem_setOf_eq, hGf]
      exact h)
    have h1 : base n (E.move ((a : ℕ) : ℤ) (z + (q : ℕ))) = z := by
      by_contra hne
      rw [hr] at ha
      refine hmem ⟨hk q hq', Or.inr ⟨a, ha, ?_⟩⟩
      rwa [base_add_of_base hz0 hq']
    refine mem_image.2 ⟨pos n (E.move ((a : ℕ) : ℤ) (z + (q : ℕ))), mem_range.2 (pos_lt _ _), ?_⟩
    have h2 := base_add_pos n (E.move ((a : ℕ) : ℤ) (z + (q : ℕ)))
    rw [h1] at h2
    change E.F (z + (pos n (E.move ((a : ℕ) : ℤ) (z + (q : ℕ))) : ℕ)) = _
    rw [h2, hnice.F_G, zpow_natCast]
  -- and sees every type equally often
  · intro y hy hyM
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
    have hq' := mem_range.1 hq
    have hnice := hz.add_natCast q
    have hmem : z + (q : ℤ_[2]) ∉ E.Leaves n i k := fun h ↦ hyM (by
      rw [Set.mem_setOf_eq, hGf]
      exact h)
    have hkq : M.typ (i + 1) (f q) = k := hk q hq'
    have h1 : pos (R (2 ^ (i + 1 + 1))) (M.π (f q)) + 2 ^ (r + i) ≤ 2 ^ R (2 ^ (i + 1 + 1)) := by
      by_contra hcon
      rw [hr] at hcon
      exact hmem ⟨hk q hq', Or.inl (not_le.1 hcon).le⟩
    have h2 := hnice.good.cnt_typ hR (i := i) hl (by
      change pos (R (2 ^ (i + 1 + 1))) (M.π (f q)) + 2 ^ (R (2 ^ (i + 1) + M.typ (i + 1) (f q)) + i)
        ≤ 2 ^ R (2 ^ (i + 1 + 1))
      rw [hkq, ← hr]
      exact h1)
    change cnt (2 ^ (R (2 ^ (i + 1) + M.typ (i + 1) (f q)) + i))
      (fun q' ↦ M.typ i (M.T^[q'] (f q)) = l) = 2 ^ R (2 ^ (i + 1) + M.typ (i + 1) (f q)) at h2
    rw [hkq, ← hr, cnt_eq_card] at h2
    rw [← h2]
    refine congrArg card (filter_congr fun a _ ↦ ?_)
    rw [Set.mem_setOf_eq, ← zpow_natCast, coe_zpow_natCast]

variable (E)

theorem measureReal_crowded_le (hR : StrictMono R) (n i k : ℕ) :
    haar.real (E.Crowded n i k) ≤ 2 ^ i * haar.real (E.Leaves n i k) := by
  refine haar_le_of_tiles n (E.measurableSet_crowded n i k) (E.measurableSet_leaves n i k)
    (by positivity) (E.ae_nice.mono fun z hz hz0 ↦ ?_)
  by_cases h : ∃ q < 2 ^ n, z + ((q : ℕ) : ℤ_[2]) ∈ E.Crowded n i k
  · obtain ⟨q, hq, hk, l, hl, hlt⟩ := h
    rw [base_add_of_base hz0 hq] at hk hlt
    have h1 := hz.cnt_le hR hz0 hk hl
    have h2 := cnt_le (2 ^ n) fun q ↦ z + (q : ℤ_[2]) ∈ E.Crowded n i k
    have h3 : cnt (2 ^ n) (fun q ↦ z + (q : ℤ_[2]) ∈ E.Crowded n i k) ≤
        2 ^ i * cnt (2 ^ n) fun q ↦ z + (q : ℤ_[2]) ∈ E.Leaves n i k := by omega
    exact_mod_cast h3
  · have h1 : cnt (2 ^ n) (fun q ↦ z + (q : ℤ_[2]) ∈ E.Crowded n i k) = 0 :=
      cnt_of_forall_not fun q hq hmem ↦ h ⟨q, hq, hmem⟩
    rw [h1, Nat.cast_zero]
    positivity

end Link

end NoQuantitativeDye
