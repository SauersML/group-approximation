import GroupApproximation.Dye.Matching
import GroupApproximation.Dye.TwoWalks

/-!
# From one level to the next

Let `F` be a matching of the odometer with the walk of `T`, and let `d` be divisible by the size
`2 ^ U` of a tile.  If the images of `x` and `x + d` have the same type of level `i`, then mostly
they have the same type of level `i + 1` (`Matching.agree_le`).  For suppose that these types `f`
and `f'` are different.  Mostly the tile of `x` is mapped into one phase of a block of type `f`, and
that of `x + d` into one phase of a block of type `f'`.  These phases have at most three types in
common.  And no type is frequent in a tile: with a point the next `2 ^ (R + k)` points of the walk
are mostly in the same tile (`Matching.exists_shift`), and there the types of the phase are
uniformly distributed (`Matching.cnt_typ_le`).
-/

open Filter Finset MeasureTheory
open scoped ENNReal NNReal

namespace NoQuantitativeDye

/-- A translation that stays in the tile. -/
theorem base_add_int_of_mem {n : ℕ} {x : ℤ_[2]} {a : ℤ} (h0 : 0 ≤ (pos n x : ℤ) + a)
    (h1 : (pos n x : ℤ) + a < (2 ^ n : ℕ)) : base n (x + a) = base n x := by
  obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le h0
  have h2 : x + (a : ℤ_[2]) = base n x + (v : ℕ) := by
    have h3 : ((v : ℤ) : ℤ_[2]) = pos n x + a := by
      rw [← hv]
      push_cast
      rfl
    rw [Int.cast_natCast] at h3
    unfold base
    rw [h3]
    ring
  rw [h2]
  exact base_add_of_base (pos_base n x) (by omega)

/-- At most `|a|` of `2 ^ n` consecutive points leave their tile if one adds `a`. -/
theorem card_base_ne_le (n : ℕ) (y : ℤ_[2]) (a : ℤ) {_ : DecidablePred fun o : ℕ ↦
    base n (y + (o : ℕ) + a) ≠ base n (y + (o : ℕ))} :
    #{o ∈ range (2 ^ n) | base n (y + (o : ℕ) + a) ≠ base n (y + (o : ℕ))} ≤ a.natAbs := by
  refine (card_le_card_of_injOn (fun o ↦ pos n (y + (o : ℕ))) (fun o ho ↦ ?_) ?_).trans
    (card_leave_le (2 ^ n) a)
  · refine mem_filter.2 ⟨mem_range.2 (pos_lt n _), fun h ↦ ?_⟩
    exact (mem_filter.1 ho).2 (base_add_int_of_mem h.1 h.2)
  · intro o ho o' ho' hoo
    have h1 := mem_range.1 (mem_filter.1 ho).1
    have h2 := mem_range.1 (mem_filter.1 ho').1
    simp only [pos_add_natCast] at hoo
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ hoo) h1 h2

namespace Matching

variable {φ : ℝ≥0 → ℝ≥0}

section Exit

variable {h : ℕ → ℕ} {w : Walk h} (E : Matching φ w)

/-- The points from which one step of the walk leads to another tile. -/
def Exit (U : ℕ) : Set ℤ_[2] := {x | base U (E.next x) ≠ base U x}

theorem measurable_iterate (a : ℕ) : Measurable (E.next^[a]) :=
  (E.measurePreserving_iterate a).measurable

theorem measurableSet_exit (U : ℕ) : MeasurableSet (E.Exit U) :=
  (measurableSet_eq_fun ((measurable_base U).comp (E.measurable_iterate 1))
    (measurable_base U)).compl

/-- **For some offset of the tiles, few points leave their tile.** -/
theorem exists_shift (hφ : IsRate φ) {U n P : ℕ} (hU : 2 ^ (n + P) ≤ φ (2 ^ U)) :
    ∃ o : ℤ_[2], 2 ^ P * haar.real ((E.shift o).Exit U) ≤ E.A * (1 / 2) ^ n := by
  classical
  let X : ℕ → Set ℤ_[2] := fun o ↦
    {y | base U (y + (o : ℕ) + E.α y) ≠ base U (y + (o : ℕ))}
  have hXm : ∀ o, MeasurableSet (X o) := fun o ↦
    (measurableSet_eq_fun ((measurable_base U).comp ((measurable_id.add_const _).add
      ((Measurable.of_discrete (f := fun n : ℤ ↦ (n : ℤ_[2]))).comp E.measurable_α)))
      ((measurable_base U).comp (measurable_id.add_const _))).compl
  -- the sum over all offsets
  have hpt : ∀ y, (∑ o ∈ range (2 ^ U), (X o).indicator (fun _ ↦ (1 : ℝ≥0∞)) y) * φ (2 ^ U) ≤
      ((2 ^ U : ℝ≥0) : ℝ≥0∞) * φ (E.α y).natAbs := by
    intro y
    have h1 : ∑ o ∈ range (2 ^ U), (X o).indicator (fun _ ↦ (1 : ℝ≥0∞)) y =
        ((#{o ∈ range (2 ^ U) | y ∈ X o} : ℕ) : ℝ≥0∞) := by
      simp only [Set.indicator_apply, sum_boole]
    have h2 : #{o ∈ range (2 ^ U) | y ∈ X o} ≤ (E.α y).natAbs := card_base_ne_le U y (E.α y)
    have h3 : #{o ∈ range (2 ^ U) | y ∈ X o} ≤ 2 ^ U :=
      (card_filter_le _ _).trans_eq (card_range _)
    rw [h1]
    generalize #{o ∈ range (2 ^ U) | y ∈ X o} = r at h2 h3 ⊢
    have h4 : (r : ℝ≥0) * φ (2 ^ U) ≤ 2 ^ U * φ (E.α y).natAbs := by
      have h5 : (r : ℝ≥0) ≤ (E.α y).natAbs := Nat.cast_le.2 h2
      have h6 : (r : ℝ≥0) ≤ 2 ^ U := by exact_mod_cast h3
      rcases le_total ((E.α y).natAbs : ℝ≥0) (2 ^ U) with h7 | h7
      · exact (mul_le_mul_left h5 _).trans (hφ.mul_le_mul h7)
      · exact mul_le_mul' h6 (hφ.mono h7)
    exact_mod_cast h4
  have hsum : (∑ o ∈ range (2 ^ U), haar (X o)) * φ (2 ^ U) ≤ ((2 ^ U * E.A : ℝ≥0) : ℝ≥0∞) := by
    have h1 : ∑ o ∈ range (2 ^ U), haar (X o) =
        ∫⁻ y, ∑ o ∈ range (2 ^ U), (X o).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂haar := by
      rw [lintegral_finsetSum _ fun o _ ↦ measurable_const.indicator (hXm o)]
      refine sum_congr rfl fun o _ ↦ ?_
      rw [lintegral_indicator_const (hXm o), one_mul]
    rw [h1, ← lintegral_mul_const' _ _ ENNReal.coe_ne_top]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ENNReal.coe_mul]
    exact mul_le_mul_right E.lintegral_α_le _
  -- so one of the offsets is good
  have hsum' : ∑ o ∈ range (2 ^ U), haar.real (X o) * φ (2 ^ U) ≤
      ∑ _o ∈ range (2 ^ U), (E.A : ℝ) := by
    have h1 := ENNReal.toReal_mono ENNReal.coe_ne_top hsum
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun o _ ↦ measure_ne_top haar (X o),
      ENNReal.coe_toReal, ENNReal.coe_toReal, sum_mul] at h1
    rw [sum_const, card_range, nsmul_eq_mul]
    refine h1.trans_eq ?_
    push_cast
    rfl
  obtain ⟨o, -, ho⟩ := exists_le_of_sum_le (nonempty_range_iff.2 (Nat.two_pow_pos U).ne') hsum'
  refine ⟨(o : ℕ), ?_⟩
  have h2 : (E.shift (o : ℕ)).Exit U = (fun x ↦ x + -((o : ℕ) : ℤ_[2])) ⁻¹' X o := by
    ext x
    change base U (x + (E.α (x + -((o : ℕ) : ℤ_[2])) : ℤ_[2])) ≠ base U x ↔
      base U (x + -((o : ℕ) : ℤ_[2]) + (o : ℕ) + E.α (x + -((o : ℕ) : ℤ_[2]))) ≠
        base U (x + -((o : ℕ) : ℤ_[2]) + (o : ℕ))
    rw [neg_add_cancel_right]
  rw [h2, (measurePreserving_add (-((o : ℕ) : ℤ_[2]))).measureReal_preimage
    (hXm o).nullMeasurableSet]
  have h3 : (2 : ℝ) ^ (n + P) ≤ φ (2 ^ U) := by exact_mod_cast hU
  have h4 := (mul_le_mul_of_nonneg_left h3 (measureReal_nonneg (μ := haar) (s := X o))).trans ho
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine h4.trans_eq' ?_
  rw [pow_add]
  ring

/-- The points from which the walk leaves the tile in less than `2 ^ P` steps. -/
def Leaky (P U : ℕ) : Set ℤ_[2] := {x | ∃ a < 2 ^ P, base U (E.next^[a] x) ≠ base U x}

theorem measurableSet_leaky (P U : ℕ) : MeasurableSet (E.Leaky P U) := by
  have h1 : E.Leaky P U = ⋃ a, ⋃ (_ : a < 2 ^ P), {x | base U (E.next^[a] x) = base U x}ᶜ := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    exact Iff.rfl
  rw [h1]
  exact MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun _ ↦
    (measurableSet_eq_fun ((measurable_base U).comp (E.measurable_iterate a))
      (measurable_base U)).compl

theorem measureReal_leaky_le (P U : ℕ) :
    haar.real (E.Leaky P U) ≤ 2 ^ P * haar.real (E.Exit U) := by
  have h1 : E.Leaky P U ⊆ ⋃ a ∈ range (2 ^ P), E.next^[a] ⁻¹' E.Exit U := by
    rintro x ⟨a, ha, hx⟩
    by_contra hcon
    refine hx ?_
    have h2 : ∀ b < 2 ^ P, base U (E.next (E.next^[b] x)) = base U (E.next^[b] x) := by
      intro b hb
      by_contra h3
      exact hcon (Set.mem_iUnion₂.2 ⟨b, mem_range.2 hb, h3⟩)
    clear hx hcon
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [Function.iterate_succ_apply', h2 a (by omega), ih (by omega)]
  refine (measureReal_mono h1).trans ((measureReal_biUnion_finset_le _ _).trans_eq ?_)
  rw [sum_congr rfl fun a _ ↦ (E.measurePreserving_iterate a).measureReal_preimage
    (E.measurableSet_exit U).nullMeasurableSet, sum_const, card_range, nsmul_eq_mul]
  push_cast
  rfl

end Exit

/-! ## Types in a tile -/

variable (c : Scales φ) (E : Matching φ c.shortOrder.walk)

theorem typeAt_mod (i f v : ℕ) :
    c.typeAt i f v % 2 ^ (i + 5) = v / 2 ^ c.R i % 2 ^ (i + 5) := by
  unfold Scales.typeAt
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem typeAt_div (i f v : ℕ) : c.typeAt i f v / 2 ^ (i + 5) =
    pattern i f (v / 2 ^ c.R i % 2 ^ (i + 5)) (v / 2 ^ c.m i) := by
  unfold Scales.typeAt
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), zero_add]

variable {c E}

/-- **No type is frequent in a tile.**  The tile of `z` is mapped into one block of level `i + 1`,
of type `f`. -/
theorem Nice.cnt_typ_le {z : ℤ_[2]} (hz : E.Nice z) {i U f l : ℕ} (h0 : pos U z = 0)
    (ha : ∀ q < 2 ^ U, AgreeFrom (c.h (i + 1)) (E.F z) (E.F (z + (q : ℕ))))
    (hf : ∀ q < 2 ^ U, c.typ (i + 1) (E.F (z + (q : ℕ))) = f) :
    cnt (2 ^ U) (fun q ↦ c.typ i (E.F (z + (q : ℕ))) = l ∧
      z + (q : ℕ) ∉ E.Leaky (c.R i + (i + 5)) U) * 2 ^ (i + 5) ≤ 2 ^ U := by
  classical
  set P := c.R i + (i + 5)
  set V : ℕ → ℕ := fun q ↦ c.place (i + 1) (E.F (z + (q : ℕ))) with hV
  rw [cnt_eq_card]
  set S : Finset ℕ := {q ∈ range (2 ^ U) | c.typ i (E.F (z + (q : ℕ))) = l ∧
    z + (q : ℕ) ∉ E.Leaky P U} with hS
  -- the points of the tile that one reaches from `z + q`
  have hstep : ∀ q ∈ S, ∀ a < 2 ^ P, V (pos U (E.next^[a] (z + (q : ℕ)))) = V q + a := by
    intro q hq a ha'
    obtain ⟨h1, -, h2⟩ := mem_filter.1 hq
    have h3 := mem_range.1 h1
    have h4 : base U (E.next^[a] (z + (q : ℕ))) = z := by
      by_contra h5
      exact h2 ⟨a, ha', fun h6 ↦ h5 (h6.trans (base_add_of_base h0 h3))⟩
    have h5 : z + ((pos U (E.next^[a] (z + (q : ℕ))) : ℕ) : ℤ_[2]) =
        E.next^[a] (z + (q : ℕ)) := by
      conv_lhs => rw [← h4]
      rw [h4]
      conv_rhs => rw [← base_add_pos U (E.next^[a] (z + (q : ℕ))), h4]
    have h6 := hz.rel_iterate (q : ℤ) a
    rw [Int.cast_natCast, ← h5] at h6
    have h7 := h6.at_level ((ha q h3).symm.trans (ha _ (pos_lt U _)))
    have h8 : ((V (pos U (E.next^[a] (z + (q : ℕ)))) : ℕ) : ℤ) = V q + a := h7
    exact_mod_cast h8
  have hmod : ∀ q ∈ S, V q % (2 ^ c.R i * 2 ^ (i + 5)) =
      V q % 2 ^ c.R i + 2 ^ c.R i * (l % 2 ^ (i + 5)) := by
    intro q hq
    obtain ⟨h1, h2, -⟩ := mem_filter.1 hq
    rw [Nat.mod_mul, ← h2, c.typ_eq_typeAt, typeAt_mod]
  have hcard : #(S ×ˢ range (2 ^ P)) ≤ #(range (2 ^ U) ×ˢ range (2 ^ c.R i)) := by
    refine card_le_card_of_injOn
      (fun x ↦ (pos U (E.next^[x.2] (z + (x.1 : ℕ))), V x.1 % 2 ^ c.R i)) (fun x _ ↦ ?_) ?_
    · exact mem_product.2
        ⟨mem_range.2 (pos_lt U _), mem_range.2 (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
    · rintro ⟨q, a⟩ hx ⟨q', a'⟩ hx' hxx
      obtain ⟨h1, h2⟩ := mem_product.1 hx
      obtain ⟨h3, h4⟩ := mem_product.1 hx'
      have h2' := mem_range.1 h2
      have h4' := mem_range.1 h4
      have h5 := congrArg Prod.fst hxx
      have h6 := congrArg Prod.snd hxx
      simp only at h1 h2' h3 h4' h5 h6
      have h7 := hstep q h1 a h2'
      have h8 := hstep q' h3 a' h4'
      rw [h5, h8] at h7
      have h9 : V q' ≡ V q [MOD 2 ^ P] := by
        unfold Nat.ModEq
        rw [pow_add, hmod q h1, hmod q' h3, h6]
      have h10 : a' = a :=
        Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel h9 (congrArg (· % 2 ^ P) h7)) h4' h2'
      subst h10
      have h11 : V q = V q' := by omega
      have h12 := mem_range.1 (mem_filter.1 h1).1
      have h13 := mem_range.1 (mem_filter.1 h3).1
      have h14 : E.F (z + ((q : ℤ) : ℤ_[2])) = E.F (z + ((q' : ℤ) : ℤ_[2])) := by
        rw [Int.cast_natCast, Int.cast_natCast]
        exact c.shortOrder.walk.eq_of_p_eq ((ha q h12).symm.trans (ha q' h13)) h11
      have h15 : q = q' := by exact_mod_cast hz.injective _ _ h14
      rw [h15]
  rw [card_product, card_product, card_range, card_range, card_range, pow_add] at hcard
  have h1 : 2 ^ c.R i * (#S * 2 ^ (i + 5)) ≤ 2 ^ c.R i * 2 ^ U := by
    calc 2 ^ c.R i * (#S * 2 ^ (i + 5)) = #S * (2 ^ c.R i * 2 ^ (i + 5)) := by ring
      _ ≤ 2 ^ U * 2 ^ c.R i := hcard
      _ = 2 ^ c.R i * 2 ^ U := by ring
  exact Nat.le_of_mul_le_mul_left h1 (Nat.two_pow_pos _)

/-! ## The step -/

variable (c E)

/-- The points `x` such that the images of `x` and `x + d` have the same type of level `i`. -/
def Agree (i : ℕ) (d : ℤ_[2]) : Set ℤ_[2] :=
  {x | c.typ i (E.F x) = c.typ i (E.F (x + d))}

theorem measurable_typ (i : ℕ) : Measurable fun x ↦ c.typ i (E.F x) :=
  (c.typing.measurable_typ i).comp E.measurePreserving_F.measurable

theorem measurableSet_agree (i : ℕ) (d : ℤ_[2]) : MeasurableSet (E.Agree c i d) :=
  measurableSet_eq_fun (E.measurable_typ c i)
    ((E.measurable_typ c i).comp (measurePreserving_add d).measurable)

theorem measureReal_agree_shift (o d : ℤ_[2]) (i : ℕ) :
    haar.real ((E.shift o).Agree c i d) = haar.real (E.Agree c i d) := by
  have h1 : (E.shift o).Agree c i d = (fun x ↦ x + -o) ⁻¹' E.Agree c i d := by
    ext x
    change c.typ i (E.F (x + -o)) = c.typ i (E.F (x + d + -o)) ↔
      c.typ i (E.F (x + -o)) = c.typ i (E.F (x + -o + d))
    rw [add_right_comm]
  rw [h1]
  exact (measurePreserving_add (-o)).measureReal_preimage
    (E.measurableSet_agree c i d).nullMeasurableSet

/-- The points where the types of level `i` agree by accident. -/
def Accident (i : ℕ) (d : ℤ_[2]) : Set ℤ_[2] :=
  E.Agree c i d \ (E.Agree c (i + 1) d ∪ (E.Bad (c.U i) (c.m i) (i + 1) ∪
    ((fun x ↦ x + d) ⁻¹' E.Bad (c.U i) (c.m i) (i + 1) ∪ E.Leaky (c.R i + (i + 5)) (c.U i))))

theorem measurableSet_accident (i : ℕ) (d : ℤ_[2]) : MeasurableSet (E.Accident c i d) :=
  (E.measurableSet_agree c i d).diff ((E.measurableSet_agree c (i + 1) d).union
    ((E.measurableSet_bad _ _ _).union (((measurePreserving_add d).measurable
      (E.measurableSet_bad _ _ _)).union (E.measurableSet_leaky _ _))))

variable {c E}

theorem Nice.cnt_accident_le {z : ℤ_[2]} (hz : E.Nice z) {i : ℕ} (h0 : pos (c.U i) z = 0)
    {d : ℤ_[2]} (hd : pos (c.U i) d = 0) :
    cnt (2 ^ c.U i) (fun q ↦ z + (q : ℕ) ∈ E.Accident c i d) * 2 ^ (i + 5) ≤ 3 * 2 ^ c.U i := by
  classical
  by_cases hex : ∃ q < 2 ^ c.U i, z + (q : ℕ) ∈ E.Accident c i d
  swap
  · rw [cnt_of_forall_not fun q hq h ↦ hex ⟨q, hq, h⟩, zero_mul]
    exact Nat.zero_le _
  obtain ⟨p, hp, -, hx⟩ := hex
  simp only [Set.mem_union, not_or] at hx
  obtain ⟨hne, hb, hb', -⟩ := hx
  have hbase : base (c.U i) (z + (p : ℕ)) = z := base_add_of_base h0 hp
  have hbase' : base (c.U i) (z + (p : ℕ) + d) = z + d := by
    rw [base_add_of_pos_eq_zero _ hd, hbase]
  -- the two blocks and the two phases
  set f := c.typ (i + 1) (E.F (z + (p : ℕ))) with hfdef
  set f' := c.typ (i + 1) (E.F (z + (p : ℕ) + d)) with hfdef'
  set t := c.place (i + 1) (E.F (z + (p : ℕ))) / 2 ^ c.m i with htdef
  set t' := c.place (i + 1) (E.F (z + (p : ℕ) + d)) / 2 ^ c.m i with htdef'
  have hgood : ∀ q < 2 ^ c.U i, AgreeFrom (c.h (i + 1)) (E.F (z + (p : ℕ))) (E.F (z + (q : ℕ))) ∧
      c.place (i + 1) (E.F (z + (q : ℕ))) / 2 ^ c.m i = t := by
    intro q hq
    by_contra hcon
    refine hb ⟨q, hq, ?_⟩
    rw [hbase]
    exact hcon
  have hgood' : ∀ q < 2 ^ c.U i,
      AgreeFrom (c.h (i + 1)) (E.F (z + (p : ℕ) + d)) (E.F (z + d + (q : ℕ))) ∧
      c.place (i + 1) (E.F (z + d + (q : ℕ))) / 2 ^ c.m i = t' := by
    intro q hq
    by_contra hcon
    refine hb' ⟨q, hq, ?_⟩
    change ¬ (AgreeFrom (c.h (i + 1)) (E.F (z + (p : ℕ) + d))
      (E.F (base (c.U i) (z + (p : ℕ) + d) + (q : ℕ))) ∧
      c.place (i + 1) (E.F (base (c.U i) (z + (p : ℕ) + d) + (q : ℕ))) / 2 ^ c.m i = t')
    rw [hbase']
    exact hcon
  have hf : ∀ q < 2 ^ c.U i, c.typ (i + 1) (E.F (z + (q : ℕ))) = f := fun q hq ↦
    (c.typing.typ_eq (i + 1) _ _ (hgood q hq).1).symm
  have hf' : ∀ q < 2 ^ c.U i, c.typ (i + 1) (E.F (z + d + (q : ℕ))) = f' := fun q hq ↦
    (c.typing.typ_eq (i + 1) _ _ (hgood' q hq).1).symm
  have hlt : ∀ y, c.typ (i + 1) y < 2 ^ (2 * (i + 5) + 2) := fun y ↦ by
    have h1 := c.typ_lt (i + 1) y
    rwa [show 2 * (i + 1 + 5) = 2 * (i + 5) + 2 by ring] at h1
  -- the common types
  set A : Finset ℕ := {a ∈ range (2 ^ (i + 5)) | pattern i f a t = pattern i f' a t'}
  have hA : #A ≤ 3 := card_pattern_eq_le i (hlt _) (hlt _) hne (c.place_div_lt i _)
    (c.place_div_lt i _)
  let S : ℕ → Finset ℕ := fun a ↦ {q ∈ range (2 ^ c.U i) |
    c.typ i (E.F (z + (q : ℕ))) = a + 2 ^ (i + 5) * pattern i f a t ∧
      z + (q : ℕ) ∉ E.Leaky (c.R i + (i + 5)) (c.U i)}
  have hsub : cnt (2 ^ c.U i) (fun q ↦ z + (q : ℕ) ∈ E.Accident c i d) ≤ #(A.biUnion S) := by
    refine cnt_le_card fun q hq hqA ↦ ?_
    obtain ⟨h1, h2⟩ := hqA
    simp only [Set.mem_union, not_or] at h2
    have h3 : c.typ i (E.F (z + (q : ℕ))) = c.typ i (E.F (z + d + (q : ℕ))) := by
      have h4 : c.typ i (E.F (z + (q : ℕ))) = c.typ i (E.F (z + (q : ℕ) + d)) := h1
      rwa [add_right_comm] at h4
    have h5 := c.typ_eq_typeAt i (E.F (z + (q : ℕ)))
    have h6 := c.typ_eq_typeAt i (E.F (z + d + (q : ℕ)))
    rw [hf q hq] at h5
    rw [hf' q hq] at h6
    have h7 : c.typeAt i f (c.place (i + 1) (E.F (z + (q : ℕ)))) =
        c.typeAt i f' (c.place (i + 1) (E.F (z + d + (q : ℕ)))) := by rw [← h5, ← h6, h3]
    have h8 := congrArg (· % 2 ^ (i + 5)) h7
    have h9 := congrArg (· / 2 ^ (i + 5)) h7
    simp only [typeAt_mod, typeAt_div] at h8 h9
    rw [← h8, (hgood q hq).2, (hgood' q hq).2] at h9
    set a := c.place (i + 1) (E.F (z + (q : ℕ))) / 2 ^ c.R i % 2 ^ (i + 5) with ha
    refine mem_biUnion.2 ⟨a, mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ (Nat.two_pow_pos _)), h9⟩,
      mem_filter.2 ⟨mem_range.2 hq, ?_, h2.2.2.2⟩⟩
    rw [h5]
    unfold Scales.typeAt
    rw [(hgood q hq).2]
  have hS : ∀ a ∈ A, #(S a) * 2 ^ (i + 5) ≤ 2 ^ c.U i := by
    intro a _
    have h1 := hz.cnt_typ_le (i := i) (f := f) (l := a + 2 ^ (i + 5) * pattern i f a t) h0
      (fun q hq ↦ ?_) hf
    · rwa [cnt_eq_card] at h1
    · have h2 := (hgood 0 (Nat.two_pow_pos _)).1
      rw [Nat.cast_zero, add_zero] at h2
      exact h2.symm.trans (hgood q hq).1
  calc cnt (2 ^ c.U i) (fun q ↦ z + (q : ℕ) ∈ E.Accident c i d) * 2 ^ (i + 5)
      ≤ (∑ a ∈ A, #(S a)) * 2 ^ (i + 5) := Nat.mul_le_mul_right _ (hsub.trans card_biUnion_le)
    _ = ∑ a ∈ A, #(S a) * 2 ^ (i + 5) := sum_mul _ _ _
    _ ≤ ∑ _a ∈ A, 2 ^ c.U i := sum_le_sum hS
    _ = #A * 2 ^ c.U i := by rw [sum_const, smul_eq_mul]
    _ ≤ 3 * 2 ^ c.U i := Nat.mul_le_mul_right _ hA

variable (c E)

theorem measureReal_accident_le (i : ℕ) {d : ℤ_[2]} (hd : pos (c.U i) d = 0) :
    haar.real (E.Accident c i d) ≤ 3 * (1 / 2) ^ (i + 5) := by
  have h1 := haar_le_of_tiles (c.U i) (E' := Set.univ) (E.measurableSet_accident c i d)
    MeasurableSet.univ (c := 3 * (1 / 2) ^ (i + 5)) (by positivity) ?_
  · rwa [probReal_univ, mul_one] at h1
  · filter_upwards [E.ae_nice] with z hz h0
    have h2 := hz.cnt_accident_le h0 hd
    rw [cnt_of_forall (P := fun q ↦ z + (q : ℕ) ∈ (Set.univ : Set ℤ_[2])) fun _ _ ↦ Set.mem_univ _,
      one_div, inv_pow, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact_mod_cast h2

/-- **From one level to the next.** -/
theorem agree_le (hφ : IsRate φ) (i : ℕ) {d : ℤ_[2]} (hd : pos (c.U i) d = 0) :
    haar.real (E.Agree c i d) ≤ haar.real (E.Agree c (i + 1) d) + 3 * (1 / 2) ^ (i + 5) +
      (5 * E.A + 4) * (1 / 2) ^ (i + 1) := by
  obtain ⟨o, ho⟩ := E.exists_shift hφ (n := i + 1) (P := c.R i + (i + 5)) (U := c.U i) (by
    have h1 := c.dear_R i
    rwa [show i + 1 + (i + 5) + c.R i = i + 1 + (c.R i + (i + 5)) by ring] at h1)
  rw [← E.measureReal_agree_shift c o d i, ← E.measureReal_agree_shift c o d (i + 1)]
  have hA : (E.shift o).A = E.A := rfl
  rw [← hA] at ho ⊢
  generalize E.shift o = E' at ho ⊢
  have hm := c.S'_le i
  have h1 := E'.measureReal_bad_le hφ (U := c.U i) (m := c.m i) (n := i + 1) (j := i + 1)
    (by rw [c.h_succ]; exact Nat.le_add_right _ _) (by omega) (c.dear_U i)
  have h2 := (measurePreserving_add d).measureReal_preimage
    (E'.measurableSet_bad (c.U i) (c.m i) (i + 1)).nullMeasurableSet
  have h3 := (E'.measureReal_leaky_le (c.R i + (i + 5)) (c.U i)).trans ho
  have h4 := E'.measureReal_accident_le c i hd
  have h5 : E'.Agree c i d ⊆ E'.Accident c i d ∪ (E'.Agree c (i + 1) d ∪
      (E'.Bad (c.U i) (c.m i) (i + 1) ∪ ((fun x ↦ x + d) ⁻¹' E'.Bad (c.U i) (c.m i) (i + 1) ∪
        E'.Leaky (c.R i + (i + 5)) (c.U i)))) := fun x hx ↦ by
    by_cases h6 : x ∈ E'.Agree c (i + 1) d ∪ (E'.Bad (c.U i) (c.m i) (i + 1) ∪
      ((fun x ↦ x + d) ⁻¹' E'.Bad (c.U i) (c.m i) (i + 1) ∪ E'.Leaky (c.R i + (i + 5)) (c.U i)))
    · exact Or.inr h6
    · exact Or.inl ⟨hx, h6⟩
  have h6 := measureReal_mono (μ := haar) h5
  have h7 := measureReal_union_le (μ := haar) (E'.Accident c i d) (E'.Agree c (i + 1) d ∪
    (E'.Bad (c.U i) (c.m i) (i + 1) ∪ ((fun x ↦ x + d) ⁻¹' E'.Bad (c.U i) (c.m i) (i + 1) ∪
      E'.Leaky (c.R i + (i + 5)) (c.U i))))
  have h8 := measureReal_union_le (μ := haar) (E'.Agree c (i + 1) d)
    (E'.Bad (c.U i) (c.m i) (i + 1) ∪ ((fun x ↦ x + d) ⁻¹' E'.Bad (c.U i) (c.m i) (i + 1) ∪
      E'.Leaky (c.R i + (i + 5)) (c.U i)))
  have h9 := measureReal_union_le (μ := haar) (E'.Bad (c.U i) (c.m i) (i + 1))
    ((fun x ↦ x + d) ⁻¹' E'.Bad (c.U i) (c.m i) (i + 1) ∪ E'.Leaky (c.R i + (i + 5)) (c.U i))
  have h10 := measureReal_union_le (μ := haar)
    ((fun x ↦ x + d) ⁻¹' E'.Bad (c.U i) (c.m i) (i + 1)) (E'.Leaky (c.R i + (i + 5)) (c.U i))
  rw [h2] at h10
  have h11 : (5 * E'.A + 4 : ℝ) * (1 / 2) ^ (i + 1) = (2 * E'.A + 2) * (1 / 2) ^ (i + 1) +
      ((2 * E'.A + 2) * (1 / 2) ^ (i + 1) + E'.A * (1 / 2) ^ (i + 1)) := by ring
  rw [h11]
  linarith

end Matching

end NoQuantitativeDye
