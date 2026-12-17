import EndlessLoops.Mesh.CoinLaw
import EndlessLoops.Mesh.LineStatements

/-!
# The coins of a round with at most one ring

Every ring has one of two directions, and the coin of a tick shows `true` if the edge of this tick
rings during its round in the direction of this tick. So a round with at most one ring in the cube
shows this ring at exactly one tick, and a round without a ring shows nothing.

The clocks are measures with whole numbers as values. The one step that needs an argument is that
such a measure gives mass `0` to an edge during a set of times without a ring:

* `mass_eq_zero`: a finite measure on `ℝ` with whole numbers as values and without atoms is `0`.
  Each point has a neighbourhood of mass less than one, so of mass `0`.
* `ring_mass_zero`, `ring_mass_le_one`: the mass of an edge during a set of times with no ring, and
  with at most one ring.
* `coinsInARound`: the statement `CoinsInARound`.
-/

namespace EndlessLoops

open MeasureTheory OAI.Heisenberg
open scoped ENNReal

/-! ### Measures with whole numbers as values -/

lemma eq_zero_of_lt_one {a : ℝ≥0∞} {i : ℕ} (h : a = i) (hlt : a < 1) : a = 0 := by
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · rw [h, h0, Nat.cast_zero]
  · refine absurd hlt (not_lt.2 ?_)
    rw [h]
    exact Nat.one_le_cast.2 (Nat.succ_le_of_lt h0)

/-- A finite measure on the line with whole numbers as values and without atoms is zero. -/
lemma mass_eq_zero (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hint : ∀ U : Set ℝ, MeasurableSet U → ∃ i : ℕ, μ U = i) (hatom : ∀ x, μ {x} = 0) :
    μ Set.univ = 0 := by
  refine measure_null_of_locally_null _ fun x _ => ?_
  have h1 : μ {x} < 1 := by
    rw [hatom x]
    exact zero_lt_one
  obtain ⟨U, hxU, hU, hlt⟩ := Set.exists_isOpen_lt_of_lt {x} 1 h1
  obtain ⟨i, hi⟩ := hint U hU.measurableSet
  exact ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hxU (Set.mem_singleton x))),
    eq_zero_of_lt_one hi hlt⟩

/-! ### Rings of one edge during a set of times -/

section Rings

variable {d : ℕ} {β : ℝ} [Fact (0 < β)]

/-- The circle embeds into the line, measurably. -/
lemma exists_circle_embedding (β : ℝ) [Fact (0 < β)] :
    ∃ g : AddCircle β → ℝ, Measurable g ∧ Function.Injective g :=
  ⟨fun θ => (AddCircle.measurableEquivIoc β 0 θ : ℝ),
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc β 0).measurable,
    fun _ _ h => (AddCircle.measurableEquivIoc β 0).injective (Subtype.ext h)⟩

/-- An edge without a ring at the times of `R` has mass `0` there. -/
theorem ring_mass_zero {ν : Measure (ElboimSly.RingSpace d β)} (hν : ElboimSly.Good ν)
    (e : ElboimSly.Edge d) {R : Set (AddCircle β)} (hR : MeasurableSet R)
    (h : ∀ θ ∈ R, θ ∉ ElboimSly.ringSet ν e) : ν ({e} ×ˢ R) = 0 := by
  obtain ⟨g, hg, hginj⟩ := exists_circle_embedding β
  have hS : MeasurableSet (({e} : Set (ElboimSly.Edge d)) ×ˢ R) :=
    (measurableSet_singleton e).prod hR
  have hf : Measurable fun p : ElboimSly.RingSpace d β => g p.2 := hg.comp measurable_snd
  have hfin : ν ({e} ×ˢ R) < ⊤ :=
    lt_of_le_of_lt (measure_mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ R))) (hν.2.1 e)
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure ℝ, ∀ U : Set ℝ, MeasurableSet U →
      μ U = ν ((fun p : ElboimSly.RingSpace d β => g p.2) ⁻¹' U ∩ {e} ×ˢ R) := by
    refine ⟨(ν.restrict ({e} ×ˢ R)).map fun p : ElboimSly.RingSpace d β => g p.2, fun U hU => ?_⟩
    rw [Measure.map_apply hf hU, Measure.restrict_apply (hf hU)]
  have hle : ∀ U : Set ℝ,
      ν ((fun p : ElboimSly.RingSpace d β => g p.2) ⁻¹' U ∩ {e} ×ˢ R) < ⊤ := fun U =>
    lt_of_le_of_lt (measure_mono Set.inter_subset_right) hfin
  have hμfin : IsFiniteMeasure μ := ⟨by
    rw [hμ _ MeasurableSet.univ]
    exact hle _⟩
  have hint : ∀ U : Set ℝ, MeasurableSet U → ∃ i : ℕ, μ U = i := by
    intro U hU
    rw [hμ U hU]
    rcases hν.1 _ ((hf hU).inter hS) with htop | hi
    · exact absurd htop (hle U).ne
    · exact hi
  have hatom : ∀ x, μ {x} = 0 := by
    intro x
    obtain ⟨i, hi⟩ := hint {x} (measurableSet_singleton x)
    refine eq_zero_of_lt_one hi (not_le.1 fun h1 => ?_)
    rw [hμ _ (measurableSet_singleton x)] at h1
    obtain ⟨⟨e₁, θ⟩, hp⟩ := nonempty_of_measure_ne_zero (zero_lt_one.trans_le h1).ne'
    have hθ : θ ∈ R := hp.2.2
    have hθx : g θ = x := hp.1
    have hsub : (fun p : ElboimSly.RingSpace d β => g p.2) ⁻¹' {x} ∩ {e} ×ˢ R ⊆ {(e, θ)} := by
      rintro ⟨e₂, θ'⟩ hq
      have h2 : e₂ = e := hq.2.1
      have h3 : g θ' = x := hq.1
      exact Set.mem_singleton_iff.2 (Prod.ext h2 (hginj (h3.trans hθx.symm)))
    have h4 : (1 : ℝ≥0∞) ≤ ν {(e, θ)} := h1.trans (measure_mono hsub)
    exact h θ hθ h4
  have huniv := mass_eq_zero μ hint hatom
  rw [hμ _ MeasurableSet.univ, Set.preimage_univ, Set.univ_inter] at huniv
  exact huniv

/-- An edge that rings at most once at the times of `R` has mass at most one there. -/
theorem ring_mass_le_one {ν : Measure (ElboimSly.RingSpace d β)} (hν : ElboimSly.Good ν)
    (e : ElboimSly.Edge d) {R : Set (AddCircle β)} (hR : MeasurableSet R)
    (h : ∀ θ ∈ R, ∀ θ' ∈ R, θ ∈ ElboimSly.ringSet ν e → θ' ∈ ElboimSly.ringSet ν e → θ = θ') :
    ν ({e} ×ˢ R) ≤ 1 := by
  by_cases hne : ∃ θ ∈ R, θ ∈ ElboimSly.ringSet ν e
  · obtain ⟨θ, hθ, hr⟩ := hne
    have h0 : ν ({e} ×ˢ (R ∩ {θ}ᶜ)) = 0 :=
      ring_mass_zero hν e (hR.inter (measurableSet_singleton θ).compl)
        fun θ' h' hr' => h'.2 (Set.mem_singleton_iff.2 (h θ' h'.1 θ hθ hr' hr))
    have hsub : ({e} : Set (ElboimSly.Edge d)) ×ˢ R ⊆ {(e, θ)} ∪ {e} ×ˢ (R ∩ {θ}ᶜ) := by
      rintro ⟨e₁, θ'⟩ hq
      have h1 : e₁ = e := hq.1
      by_cases h2 : θ' = θ
      · exact Or.inl (Set.mem_singleton_iff.2 (Prod.ext h1 h2))
      · exact Or.inr (Set.mk_mem_prod hq.1 ⟨hq.2, fun h3 => h2 (Set.mem_singleton_iff.1 h3)⟩)
    calc ν ({e} ×ˢ R) ≤ ν ({(e, θ)} ∪ {e} ×ˢ (R ∩ {θ}ᶜ)) := measure_mono hsub
      _ ≤ ν {(e, θ)} + ν ({e} ×ˢ (R ∩ {θ}ᶜ)) := measure_union_le _ _
      _ = ν {(e, θ)} := by rw [h0, add_zero]
      _ ≤ 1 := hν.2.2.1.1 e θ
  · rw [ring_mass_zero hν e hR fun θ hθ hr => hne ⟨θ, hθ, hr⟩]
    exact zero_le_one

end Rings

/-- Without the directions, the mass of a set is the sum of its masses in both directions. -/
lemma map_snd_apply_add {Y : Type*} [MeasurableSpace Y] (m : Measure (Bool × Y)) {A : Set Y}
    (hA : MeasurableSet A) (b : Bool) :
    (m.map Prod.snd) A = m ({b} ×ˢ A) + m ({(!b)} ×ˢ A) := by
  have h : (Prod.snd : Bool × Y → Y) ⁻¹' A = {b} ×ˢ A ∪ {(!b)} ×ˢ A := by
    ext ⟨c, y⟩
    cases b <;> cases c <;> simp
  have hd : Disjoint (({b} : Set Bool) ×ˢ A) ({(!b)} ×ˢ A) := by
    refine Set.disjoint_left.2 ?_
    rintro ⟨c, y⟩ h1 h2
    have h3 : c = b := h1.1
    have h4 : c = !b := h2.1
    have h5 : ∀ a : Bool, a ≠ !a := by decide
    exact h5 b (h3.symm.trans h4)
  rw [Measure.map_apply measurable_snd hA, h,
    measure_union hd ((measurableSet_singleton _).prod hA)]

/-! ### Both directions of an edge, and their ticks -/

section Directions

variable {d n : ℕ}

/-- The same edge in the other direction. -/
def revEdge (e : DirEdge d n) : DirEdge d n :=
  ⟨(e.val.2, e.val.1), Geometry.step_symm e.property⟩

lemma gridEdge_revEdge (e : DirEdge d n) : gridEdge (revEdge e) = gridEdge e := by
  have h : s(e.val.2.1.val, e.val.1.1.val) = s(e.val.1.1.val, e.val.2.1.val) := Sym2.eq_swap
  exact Subtype.ext h

lemma direction_revEdge (e : DirEdge d n) : direction (revEdge e) = !direction e := by
  change decide (∑ i, e.val.2.1.val i < ∑ i, e.val.1.1.val i) =
    !decide (∑ i, e.val.1.1.val i < ∑ i, e.val.2.1.val i)
  rcases lt_or_gt_of_ne (sum_ne_of_step e.property) with h | h
  · have h1 : ¬ ∑ i, e.val.2.1.val i < ∑ i, e.val.1.1.val i := lt_asymm h
    simp only [h, h1, decide_true, decide_false, Bool.not_true]
  · have h0 : ∑ i, e.val.2.1.val i < ∑ i, e.val.1.1.val i := h
    have h1 : ¬ ∑ i, e.val.1.1.val i < ∑ i, e.val.2.1.val i := lt_asymm h0
    simp only [h0, h1, decide_true, decide_false, Bool.not_false]

/-- Every edge of the cube occurs with both directions. -/
lemma exists_dirEdge (e : DirEdge d n) (b : Bool) :
    ∃ f : DirEdge d n, gridEdge f = gridEdge e ∧ direction f = b := by
  have key : ∀ a c : Bool, a ≠ c → (!a) = c := by decide
  by_cases h : direction e = b
  · exact ⟨e, rfl, h⟩
  · exact ⟨revEdge e, gridEdge_revEdge e, (direction_revEdge e).trans (key _ _ h)⟩

/-- Every directed edge has a tick in every round. -/
lemma exists_tick {k j : ℕ} (hj : j ≤ k) (e : DirEdge d n) :
    ∃ t : Tick d n k, t.val / edgeCount d n = j ∧ tickEdge t = e := by
  have hE : 0 < edgeCount d n := NeZero.pos (edgeCount d n)
  have hi := ((edgeAt d n).symm e).isLt
  have hlt : j * edgeCount d n + ((edgeAt d n).symm e).val < lastTick d n k + 1 := by
    rw [lastTick_succ]
    calc j * edgeCount d n + ((edgeAt d n).symm e).val
        < j * edgeCount d n + edgeCount d n := Nat.add_lt_add_left hi _
      _ = (j + 1) * edgeCount d n := (Nat.succ_mul _ _).symm
      _ ≤ (k + 1) * edgeCount d n := Nat.mul_le_mul_right _ (Nat.succ_le_succ hj)
  refine ⟨⟨_, hlt⟩, ?_, ?_⟩
  · change (j * edgeCount d n + ((edgeAt d n).symm e).val) / edgeCount d n = j
    rw [Nat.add_comm (j * edgeCount d n), Nat.add_mul_div_right _ _ hE, Nat.div_eq_of_lt hi,
      Nat.zero_add]
  · have h : Fin.ofNat (edgeCount d n) (j * edgeCount d n + ((edgeAt d n).symm e).val) =
        (edgeAt d n).symm e := by
      refine Fin.ext ?_
      change (j * edgeCount d n + ((edgeAt d n).symm e).val) % edgeCount d n = _
      rw [Nat.add_comm (j * edgeCount d n), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    exact (congrArg (edgeAt d n) h).trans ((edgeAt d n).apply_symm_apply e)

end Directions

/-! ### The coins of a round -/

open scoped Classical in
lemma coins_eq_true_iff {d n k : ℕ} {β : ℝ} {m : Measure (Bool × ElboimSly.RingSpace (d+1) β)}
    {t : Tick d n k} : coins d n k β m t = true ↔ 1 ≤ m (tickSet d n k β t) := by
  simp [coins]

/-- **In a round with at most one ring in the cube the coins show exactly this ring, once.** -/
theorem coinsInARound (d : ℕ) : CoinsInARound d := by
  intro β _ m hν n k hint j hj hone
  have hR : MeasurableSet (round β k j) := measurableSet_round hj
  have hsum : ∀ (e : DirEdge d n) (b : Bool),
      (m.map Prod.snd) ({gridEdge e} ×ˢ round β k j) =
        m ({b} ×ˢ ({gridEdge e} ×ˢ round β k j)) +
          m ({(!b)} ×ˢ ({gridEdge e} ×ˢ round β k j)) := fun e b =>
    map_snd_apply_add m ((measurableSet_singleton _).prod hR) b
  have htick : ∀ t : Tick d n k, t.val / edgeCount d n = j → tickSet d n k β t =
      {direction (tickEdge t)} ×ˢ ({gridEdge (tickEdge t)} ×ˢ round β k j) := by
    intro t ht
    rw [tickSet_eq, ht]
  -- A coin with `true` shows a ring of its edge in this round.
  have hring : ∀ t : Tick d n k, t.val / edgeCount d n = j → coins d n k β m t = true →
      ∃ θ ∈ round β k j, θ ∈ ElboimSly.ringSet (m.map Prod.snd) (gridEdge (tickEdge t)) := by
    intro t ht hc
    by_contra hno
    have h0 := ring_mass_zero hν (gridEdge (tickEdge t)) hR fun θ hθ hr => hno ⟨θ, hθ, hr⟩
    have h1 := coins_eq_true_iff.1 hc
    rw [htick t ht] at h1
    rw [hsum _ (direction (tickEdge t))] at h0
    have h2 : (1 : ℝ≥0∞) ≤ 0 := h1.trans (le_self_add.trans h0.le)
    exact absurd h2 (not_le.2 zero_lt_one)
  constructor
  · intro hno t ht
    cases hc : coins d n k β m t with
    | false => rfl
    | true =>
      obtain ⟨θ, hθ, hr⟩ := hring t ht hc
      exact absurd hr (hno _ θ hθ)
  · intro e θ hθ hr
    -- The ring has one of the two directions.
    have hex : ∃ b : Bool, 1 ≤ m ({b} ×ˢ ({gridEdge e} ×ˢ round β k j)) := by
      by_contra hno
      have hz : ∀ b : Bool, m ({b} ×ˢ ({gridEdge e} ×ˢ round β k j)) = 0 := by
        intro b
        obtain ⟨f, hf1, hf2⟩ := exists_dirEdge e b
        obtain ⟨t, ht, htf⟩ := exists_tick hj f
        obtain ⟨i, hi⟩ := hint t
        rw [htick t ht, htf, hf1, hf2] at hi
        exact eq_zero_of_lt_one hi (not_le.1 fun h => hno ⟨b, h⟩)
      have h1 : (1 : ℝ≥0∞) ≤ (m.map Prod.snd) {(gridEdge e, θ)} := hr
      have hsub : ({(gridEdge e, θ)} : Set (ElboimSly.RingSpace (d+1) β)) ⊆
          {gridEdge e} ×ˢ round β k j :=
        Set.singleton_subset_iff.2 (Set.mk_mem_prod (Set.mem_singleton _) hθ)
      have h2 := h1.trans (measure_mono hsub)
      rw [hsum e true, hz true, hz (!true), add_zero] at h2
      exact absurd h2 (not_le.2 zero_lt_one)
    obtain ⟨b, hb⟩ := hex
    obtain ⟨f, hf1, hf2⟩ := exists_dirEdge e b
    obtain ⟨t₀, ht₀, htf⟩ := exists_tick hj f
    have hs₀ : tickSet d n k β t₀ = {b} ×ˢ ({gridEdge e} ×ˢ round β k j) := by
      rw [htick t₀ ht₀, htf, hf1, hf2]
    refine ⟨t₀, ht₀, coins_eq_true_iff.2 (by rw [hs₀]; exact hb),
      (congrArg gridEdge htf).trans hf1, ?_⟩
    -- A second coin with `true` would show a second ring.
    intro t ht hc
    obtain ⟨θ', hθ', hr'⟩ := hring t ht hc
    have hE : gridEdge (tickEdge t) = gridEdge e := (hone _ e θ' hθ' θ hθ hr' hr).2
    have hle : (m.map Prod.snd) ({gridEdge e} ×ˢ round β k j) ≤ 1 :=
      ring_mass_le_one hν _ hR fun θ₁ h₁ θ₂ h₂ hr₁ hr₂ => (hone e e θ₁ h₁ θ₂ h₂ hr₁ hr₂).1
    have h1 := coins_eq_true_iff.1 hc
    rw [htick t ht, hE] at h1
    have hdir : direction (tickEdge t) = b := by
      by_contra hne
      have key : ∀ a c : Bool, a ≠ c → a = !c := by decide
      rw [key _ _ hne] at h1
      rw [hsum e b] at hle
      have h2 : (1 : ℝ≥0∞) + 1 ≤ 1 := (add_le_add hb h1).trans hle
      exact absurd h2 (not_le.2 (ENNReal.lt_add_right ENNReal.one_ne_top one_ne_zero))
    have hedge : tickEdge t = tickEdge t₀ := by
      rw [htf]
      exact dirEdge_ext (hdir.trans hf2.symm) (hE.trans hf1.symm)
    exact tick_ext hedge (ht.trans ht₀.symm)

end EndlessLoops
