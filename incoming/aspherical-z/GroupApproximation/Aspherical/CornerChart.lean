import GroupApproximation.Aspherical.LocalChart
import GroupApproximation.Aspherical.Mirrors

/-!
# The reflected space has no corners

Let `K` be a set of functions `x : G → ℝ` with values `≥ 0` that is kept by all changes that make the support smaller and do
not touch the coordinates in `[1/5, 4/5]` (`Stable`). Let `x₀` be a point of the boundary `‖x‖ = 1` of `K`, and `s` the
finite set of the cells `r` whose mirror `mir r x = 0` (`Mirrors.lean`) contains `x₀`. The part `‖x‖ ≤ 1` of `K` is
reflected in these mirrors only (`Refl K s`): a point of the reflected space is a point `x` with a number `a r = ± mir r x`
for each cell `r` in `s`. The other mirrors do not matter near `x₀`; `looks_reflect` in `LocalChart.lean` deals with them.

`looks_corner`: at the point `x₀` with all `a r = 0` the reflected space looks like `K` itself near `x₀`. Nothing is assumed
about `K` as a space. So if `K` is locally `ℝ^n`, then so is the reflected space at this point.

*The formula.* For numbers `a r`, `r ∈ s`, let `adj x a` be the point with largest value
`1 - min a`, in which the weights of the cells of `s` are `mean + (mean a - a r)`, and all other weights are those of `x`.
If all `a r ≥ 0`, this is the point with the mirror functions `a r`. But the formula makes sense also for negative `a r`,
and then it gives the points of `K` beyond the boundary. The inverse reads off `sg x r`, a formula for the mirror functions
that makes sense beyond the boundary too.
-/

namespace GroupApproximation.Aspherical

noncomputable section

namespace Corner

variable {s : Type*} [Fintype s] [Nonempty s]

theorem avg_sub (e : s → ℝ) (c : ℝ) : avg (fun i => c - e i) = c - avg e := by
  unfold avg
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ (card_pos (s := s)).ne']

theorem bot_sub (e : s → ℝ) (c : ℝ) : bot (fun i => c - e i) = c - top e := by
  apply le_antisymm
  · obtain ⟨i, h⟩ := exists_top e
    rw [h]
    exact bot_le (fun i => c - e i) i
  · exact Finset.le_inf' _ _ fun i _ => sub_le_sub_left (le_top e i) c

theorem bot_zero : bot (fun _ : s => (0 : ℝ)) = 0 := by
  obtain ⟨_, h⟩ := exists_bot fun _ : s => (0 : ℝ)
  exact h

omit [Nonempty s] in
theorem avg_zero : avg (fun _ : s => (0 : ℝ)) = 0 := by
  unfold avg
  rw [Finset.sum_const_zero, zero_div]

theorem avg_pos {e : s → ℝ} (h : ∀ i, 0 < e i) : 0 < avg e :=
  div_pos (Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty) card_pos

end Corner

namespace HalfCube

open Corner

variable {G : Type*} [Fintype G]

/-- A set of functions with values `≥ 0`, kept by all changes that make the support smaller and do not touch the
coordinates in `[1/5, 4/5]`. -/
structure Stable (K : Set (G → ℝ)) : Prop where
  nonneg : ∀ x ∈ K, ∀ v, 0 ≤ x v
  shrink : ∀ x ∈ K, ∀ x' : G → ℝ, (∀ v, 0 ≤ x' v) → (∀ v, x v = 0 → x' v = 0) →
    (∀ v, 1 / 5 ≤ x v → x v ≤ 4 / 5 → x' v = x v) → x' ∈ K

variable [Nonempty G] (s : Finset (Cell G)) [Nonempty s]

/-! ## The formulas -/

/-- The mean of the weights of the cells of `s`. -/
def avgs (x : G → ℝ) : ℝ := avg fun r : s => cellWt r.1 x

/-- The largest weight of a cell of `s`. -/
def tops (x : G → ℝ) : ℝ := top fun r : s => cellWt r.1 x

/-- The mirror functions of the cells of `s`, by a formula that makes sense beyond the boundary too. -/
def sg (x : G → ℝ) (r : s) : ℝ := (tops s x + (1 - ‖x‖)) - cellWt r.1 x

open Classical in
/-- The new weights: on `s` they are given by `a`, and the others stay. -/
def wts (x : G → ℝ) (a : s → ℝ) (r : Cell G) : ℝ :=
  if h : r ∈ s then (avgs s x + avg a) - a ⟨r, h⟩ else cellWt r x

omit [Nonempty s] in
theorem wts_mem (x : G → ℝ) (a : s → ℝ) (r : s) : wts s x a r.1 = (avgs s x + avg a) - a r := dif_pos r.2

omit [Nonempty s] in
theorem wts_not (x : G → ℝ) (a : s → ℝ) {r : Cell G} (h : r ∉ s) : wts s x a r = cellWt r x := dif_neg h

variable [DecidableEq G]

/-- The point with the mirror functions `a`, made from `x`. -/
def adj (x : G → ℝ) (a : s → ℝ) : G → ℝ := unstretch (1 - bot a) (move (stretch x) (wts s x a))

/-! ## Where the formulas are good -/

/-- `x` is near the boundary, all cells of `s` have positive weight, and no other cell has the largest weight. -/
structure Near (x : G → ℝ) : Prop where
  big : 9 / 10 < ‖x‖
  pos : ∀ r : s, 0 < cellWt r.1 x
  small : ∀ r : {r // r ∉ s}, cellWt r.1 x < tops s x

/-- The numbers `a` are small enough for `x`. -/
def Fits (x : G → ℝ) (a : s → ℝ) : Prop := 9 / 10 < 1 - bot a ∧ ∀ r, 0 < (avgs s x + avg a) - a r

omit [DecidableEq G] in
theorem mir_eq_sg {x : G → ℝ} (h : Near s x) (r : s) : mir r.1 x = sg s x r := by
  have h1 : ⨆ r', cellWt r' x = tops s x := by
    haveI : Nonempty (Cell G) := ⟨r.1⟩
    apply le_antisymm
    · refine ciSup_le fun r' => ?_
      by_cases h' : r' ∈ s
      · exact Corner.le_top (fun r : s => cellWt r.1 x) ⟨r', h'⟩
      · exact (h.small ⟨r', h'⟩).le
    · obtain ⟨r', h'⟩ := exists_top fun r : s => cellWt r.1 x
      unfold tops
      rw [h']
      exact cellWt_le_iSup r'.1 x
  unfold mir sg
  rw [h1]
  ring

theorem sum_wts (x : G → ℝ) (a : s → ℝ) : ∑ r, wts s x a r = ∑ r, cellWt r x := by
  have h1 : ∑ r ∈ s, wts s x a r = ∑ r ∈ s, cellWt r x := by
    rw [← Finset.sum_coe_sort s fun r => wts s x a r, ← Finset.sum_coe_sort s fun r => cellWt r x]
    have h2 := sum_avg_sub a
    have h3 : ∑ r : s, (avgs s x - cellWt r.1 x) = 0 := sum_avg_sub fun r : s => cellWt r.1 x
    rw [Finset.sum_sub_distrib] at h3
    calc ∑ r : s, wts s x a r.1 = ∑ r : s, (avgs s x + (avg a - a r)) :=
          Finset.sum_congr rfl fun r _ => by
            rw [wts_mem]
            ring
      _ = ∑ r : s, cellWt r.1 x := by
          rw [Finset.sum_add_distrib, h2]
          linarith
  have h2 : ∑ r ∈ sᶜ, wts s x a r = ∑ r ∈ sᶜ, cellWt r x :=
    Finset.sum_congr rfl fun r hr => wts_not s x a (Finset.mem_compl.1 hr)
  rw [← Finset.sum_add_sum_compl s, ← Finset.sum_add_sum_compl s fun r => cellWt r x, h1, h2]

theorem adm_wts {x : G → ℝ} (h0 : ∀ v, 0 ≤ x v) (hN : Near s x) {a : s → ℝ} (ha : Fits s x a) :
    Adm (stretch x) (wts s x a) where
  nonneg r := by
    by_cases h : r ∈ s
    · rw [wts_mem s x a ⟨r, h⟩]
      exact (ha.2 _).le
    · rw [wts_not s x a h]
      exact cellWt_nonneg r x
  sum_one := by
    rw [sum_wts]
    exact sum_cellWt h0 hN.big.le
  supp r hr := by
    show 0 < cellWt r x
    by_cases h : r ∈ s
    · exact hN.pos ⟨r, h⟩
    · rw [wts_not s x a h] at hr
      exact lt_of_le_of_ne (cellWt_nonneg r x) (Ne.symm hr)

/-! ## What the formula does -/

section Adj

variable {s} {x : G → ℝ} {a : s → ℝ}

theorem move_one (h0 : ∀ v, 0 ≤ x v) (hN : Near s x) (ha : Fits s x a) :
    ∃ v, move (stretch x) (wts s x a) v = 1 := by
  obtain ⟨v, hv⟩ := stretch_one h0 hN.big.le
  exact ⟨v, move_of_one (stretch_inCube h0 hN.big.le) (adm_wts s h0 hN ha) hv⟩

theorem move_inCube (h0 : ∀ v, 0 ≤ x v) (hN : Near s x) (ha : Fits s x a) :
    InCube (move (stretch x) (wts s x a)) :=
  move_unit (stretch_inCube h0 hN.big.le) (adm_wts s h0 hN ha)

theorem norm_adj (h0 : ∀ v, 0 ≤ x v) (hN : Near s x) (ha : Fits s x a) : ‖adj s x a‖ = 1 - bot a :=
  norm_unstretch (move_inCube h0 hN ha) (move_one h0 hN ha) ha.1.le

theorem stretch_adj (h0 : ∀ v, 0 ≤ x v) (hN : Near s x) (ha : Fits s x a) :
    stretch (adj s x a) = move (stretch x) (wts s x a) :=
  stretch_unstretch (move_inCube h0 hN ha) (move_one h0 hN ha) ha.1.le

/-- The new point has the new weights. -/
theorem cellWt_adj (h0 : ∀ v, 0 ≤ x v) (hN : Near s x) (ha : Fits s x a) (r : Cell G) :
    cellWt r (adj s x a) = wts s x a r := by
  unfold cellWt
  rw [stretch_adj h0 hN ha]
  exact wt_move (stretch_inCube h0 hN.big.le) (adm_wts s h0 hN ha) r

theorem cells_adj (h0 : ∀ v, 0 ≤ x v) (hN : Near s x) (ha : Fits s x a) :
    (fun r : s => cellWt r.1 (adj s x a)) = fun r => (avgs s x + avg a) - a r :=
  funext fun r => by rw [cellWt_adj h0 hN ha, wts_mem]

theorem avgs_adj (h0 : ∀ v, 0 ≤ x v) (hN : Near s x) (ha : Fits s x a) : avgs s (adj s x a) = avgs s x := by
  show avg (fun r : s => cellWt r.1 (adj s x a)) = avgs s x
  rw [cells_adj h0 hN ha, avg_sub]
  ring

/-- **The new point has the mirror functions `a`.** -/
theorem sg_adj (h0 : ∀ v, 0 ≤ x v) (hN : Near s x) (ha : Fits s x a) : sg s (adj s x a) = a := by
  have h1 : tops s (adj s x a) = (avgs s x + avg a) - bot a := by
    show top (fun r : s => cellWt r.1 (adj s x a)) = _
    rw [cells_adj h0 hN ha, top_sub]
  funext r
  unfold sg
  rw [h1, norm_adj h0 hN ha, cellWt_adj h0 hN ha, wts_mem]
  ring

/-- Two steps are one step. -/
theorem adj_adj (h0 : ∀ v, 0 ≤ x v) (hN : Near s x) (ha : Fits s x a) (a' : s → ℝ) :
    adj s (adj s x a) a' = adj s x a' := by
  have h1 : wts s (adj s x a) a' = wts s x a' := by
    funext r
    by_cases h : r ∈ s
    · rw [wts_mem s _ a' ⟨r, h⟩, wts_mem s _ a' ⟨r, h⟩, avgs_adj h0 hN ha]
    · rw [wts_not s _ a' h, wts_not s _ a' h, cellWt_adj h0 hN ha, wts_not s x a h]
  show unstretch (1 - bot a') (move (stretch (adj s x a)) (wts s (adj s x a) a')) = _
  rw [h1, stretch_adj h0 hN ha, move_move (stretch_inCube h0 hN.big.le) (adm_wts s h0 hN ha)]
  rfl

/-- A point is made from itself by its own mirror functions. -/
theorem adj_sg (h0 : ∀ v, 0 ≤ x v) (hN : Near s x) : adj s x (sg s x) = x := by
  have h1 : bot (sg s x) = 1 - ‖x‖ := by
    show bot (fun r : s => (tops s x + (1 - ‖x‖)) - cellWt r.1 x) = _
    rw [bot_sub]
    show (tops s x + (1 - ‖x‖)) - tops s x = _
    ring
  have h2 : avg (sg s x) = (tops s x + (1 - ‖x‖)) - avgs s x := avg_sub (fun r : s => cellWt r.1 x) _
  have h3 : wts s x (sg s x) = fun r => wt r (sc (stretch x)) := by
    funext r
    show wts s x (sg s x) r = cellWt r x
    by_cases h : r ∈ s
    · rw [wts_mem s x _ ⟨r, h⟩, h2]
      unfold sg
      ring
    · exact wts_not s x _ h
  unfold adj
  rw [h1, h3, move_self (stretch_inCube h0 hN.big.le), sub_sub_cancel, unstretch_stretch hN.big.le]

theorem adj_mem {K : Set (G → ℝ)} (hK : Stable K) (hx : x ∈ K) (hN : Near s x) (ha : Fits s x a) : adj s x a ∈ K := by
  have h0 := hK.nonneg x hx
  have hb := hN.big.le
  have hc := stretch_inCube h0 hb
  have hw := adm_wts s h0 hN ha
  refine hK.shrink x hx _ (unstretch_nonneg (move_inCube h0 hN ha) ha.1.le) (fun v hv => ?_) fun v h1 h2 => ?_
  · have h2 : x v ≤ 4 / 5 := by
      rw [hv]
      norm_num
    have h1 : stretch x v = 0 := (stretch_low hb h2).trans hv
    have h3 : un (1 - bot a) 0 = 0 := un_low (by norm_num)
    show un (1 - bot a) (move (stretch x) (wts s x a) v) = 0
    rw [move_of_zero hc hw h1, h3]
  · have h3 : stretch x v = x v := stretch_low hb h2
    have h4 : scale (stretch x v) = 2 := by
      rw [h3]
      exact scale_mid h1 h2
    show un (1 - bot a) (move (stretch x) (wts s x a) v) = x v
    rw [move_of_two hc hw h4, h3, un_low h2]

end Adj

/-! ## Continuity -/

omit [Nonempty s] [DecidableEq G] in
theorem continuous_cells : Continuous fun x : G → ℝ => fun r : s => cellWt r.1 x :=
  continuous_pi fun r => continuous_cellWt r.1

omit [Nonempty s] [DecidableEq G] in
theorem continuous_avgs : Continuous (avgs s) := continuous_avg.comp (continuous_cells s)

omit [DecidableEq G] in
theorem continuous_tops : Continuous (tops s) := continuous_top.comp (continuous_cells s)

omit [DecidableEq G] in
theorem continuous_sg : Continuous (sg s) :=
  continuous_pi fun r => ((continuous_tops s).add (continuous_const.sub continuous_norm)).sub (continuous_cellWt r.1)

omit [Nonempty s] [DecidableEq G] in
theorem continuous_wts : Continuous fun p : (G → ℝ) × (s → ℝ) => wts s p.1 p.2 := by
  refine continuous_pi fun r => ?_
  by_cases h : r ∈ s
  · have e : (fun p : (G → ℝ) × (s → ℝ) => wts s p.1 p.2 r) = fun p => (avgs s p.1 + avg p.2) - p.2 ⟨r, h⟩ :=
      funext fun p => wts_mem s p.1 p.2 ⟨r, h⟩
    rw [e]
    exact (((continuous_avgs s).comp continuous_fst).add (continuous_avg.comp continuous_snd)).sub
      ((continuous_apply _).comp continuous_snd)
  · have e : (fun p : (G → ℝ) × (s → ℝ) => wts s p.1 p.2 r) = fun p => cellWt r p.1 :=
      funext fun p => wts_not s p.1 p.2 h
    rw [e]
    exact (continuous_cellWt r).comp continuous_fst

theorem continuous_adj : Continuous fun p : (G → ℝ) × (s → ℝ) => adj s p.1 p.2 := by
  have h1 : Continuous fun p : (G → ℝ) × (s → ℝ) => move (stretch p.1) (wts s p.1 p.2) :=
    continuous_move.comp ((continuous_stretch.comp continuous_fst).prodMk (continuous_wts s))
  have h2 : Continuous fun p : (G → ℝ) × (s → ℝ) => (1 - bot p.2 : ℝ) :=
    continuous_const.sub (continuous_bot.comp continuous_snd)
  exact continuous_unstretch.comp (h2.prodMk h1)

omit [DecidableEq G] in
theorem isOpen_near : IsOpen {x : G → ℝ | Near s x} := by
  have e : {x : G → ℝ | Near s x} = {x | 9 / 10 < ‖x‖} ∩ ((⋂ r : s, {x | 0 < cellWt r.1 x}) ∩
      ⋂ r : {r // r ∉ s}, {x | cellWt r.1 x < tops s x}) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨h.big, h.pos, h.small⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  exact (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_iInter_of_finite fun r => isOpen_lt continuous_const (continuous_cellWt _)).inter
      (isOpen_iInter_of_finite fun r => isOpen_lt (continuous_cellWt _) (continuous_tops s)))

omit [DecidableEq G] in
theorem isOpen_fits : IsOpen {p : (G → ℝ) × (s → ℝ) | Fits s p.1 p.2} := by
  have e : {p : (G → ℝ) × (s → ℝ) | Fits s p.1 p.2} = {p | 9 / 10 < 1 - bot p.2} ∩
      ⋂ r : s, {p | 0 < (avgs s p.1 + avg p.2) - p.2 r} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    exact Iff.rfl
  rw [e]
  exact (isOpen_lt continuous_const
    (continuous_const.sub (Corner.continuous_bot.comp continuous_snd))).inter
      (isOpen_iInter_of_finite fun r => isOpen_lt continuous_const
        ((((continuous_avgs s).comp continuous_fst).add (continuous_avg.comp continuous_snd)).sub
          ((continuous_apply r).comp continuous_snd)))

/-! ## The chart -/

/-- The part `‖x‖ ≤ 1` of `K`, reflected in the mirrors of the cells in `s`. -/
def Refl (K : Set (G → ℝ)) (s : Finset (Cell G)) : Set ((G → ℝ) × (s → ℝ)) :=
  {p | p.1 ∈ K ∧ ‖p.1‖ ≤ 1 ∧ ∀ r : s, |p.2 r| = mir r.1 p.1}

/-- **At a corner the reflected space looks like `K` beyond the boundary.** -/
theorem looks_corner {K : Set (G → ℝ)} (hK : Stable K) {x₀ : G → ℝ} (hx : x₀ ∈ K) (h1 : ‖x₀‖ = 1)
    (hs : ∀ r, r ∈ s ↔ mir r x₀ = 0) (p : Refl K s) (hp : p.1 = (x₀, 0)) : Looks p (⟨x₀, hx⟩ : K) := by
  have h0 := hK.nonneg x₀ hx
  have hb : (9 / 10 : ℝ) < ‖x₀‖ := by
    rw [h1]
    norm_num
  have hsup : ∀ r : s, cellWt r.1 x₀ = ⨆ r', cellWt r' x₀ := fun r =>
    ((mir_eq_zero_iff h1.le r.1).1 ((hs r.1).1 r.2)).2
  have htop : tops s x₀ = ⨆ r', cellWt r' x₀ := by
    obtain ⟨r, hr⟩ := exists_top fun r : s => cellWt r.1 x₀
    exact hr.trans (hsup r)
  have hN : Near s x₀ := by
    refine ⟨hb, fun r => ?_, fun r => ?_⟩
    · rw [hsup r]
      exact iSup_pos h0 hb.le
    · rw [htop]
      refine lt_of_le_of_ne (cellWt_le_iSup r.1 x₀) fun h => r.2 ?_
      exact (hs r.1).2 ((mir_eq_zero_iff h1.le r.1).2 ⟨h1, h⟩)
  have hsg : sg s x₀ = 0 := by
    funext r
    rw [← mir_eq_sg s hN r]
    exact (hs r.1).1 r.2
  have hF : Fits s x₀ 0 := by
    have hb0 : bot (0 : s → ℝ) = 0 := bot_zero
    have ha0 : avg (0 : s → ℝ) = 0 := avg_zero
    refine ⟨?_, fun r => ?_⟩
    · rw [hb0]
      norm_num
    · rw [ha0, Pi.zero_apply, sub_zero, add_zero]
      exact avg_pos hN.pos
  have habs : Continuous fun a : s → ℝ => fun r => |a r| :=
    continuous_pi fun r => continuous_abs.comp (continuous_apply r)
  have habs0 : (fun r => |(0 : s → ℝ) r|) = 0 := funext fun r => abs_zero
  have cf : Continuous fun q : (G → ℝ) × (s → ℝ) => adj s q.1 q.2 := continuous_adj s
  have cg : Continuous fun y : G → ℝ => (adj s y fun r => |sg s y r|, sg s y) :=
    (cf.comp (continuous_id.prodMk (habs.comp (continuous_sg s)))).prodMk (continuous_sg s)
  refine Looks.ofSets (A := Refl K s) (B := K)
    (U := {q | Near s q.1} ∩ ({q | Fits s q.1 q.2} ∩ {q | Fits s q.1 fun r => |q.2 r|}))
    (V := {y | Near s y} ∩ {y | Fits s y fun r => |sg s y r|})
    (f := fun q => adj s q.1 q.2) (g := fun y => (adj s y fun r => |sg s y r|, sg s y))
    ?_ ?_ cf.continuousOn cg.continuousOn ?_ ?_ ?_ ?_ p ?_ ⟨x₀, hx⟩ ?_ ?_
  · exact ((isOpen_near s).preimage continuous_fst).inter ((isOpen_fits s).inter
      ((isOpen_fits s).preimage (continuous_fst.prodMk (habs.comp continuous_snd))))
  · exact (isOpen_near s).inter
      ((isOpen_fits s).preimage (continuous_id.prodMk (habs.comp (continuous_sg s))))
  · rintro ⟨x, a⟩ ⟨hxK, _⟩ ⟨hxN, hxa, _⟩ _
    have hxK' : x ∈ K := hxK
    have hxN' : Near s x := hxN
    have hxa' : Fits s x a := hxa
    exact adj_mem hK hxK' hxN' hxa'
  · rintro y hyK ⟨hyN, hya⟩ ⟨hzN, _, _⟩
    have hyN' : Near s y := hyN
    have hya' : Fits s y fun r => |sg s y r| := hya
    have hzN' : Near s (adj s y fun r => |sg s y r|) := hzN
    have hy0 := hK.nonneg y hyK
    refine ⟨adj_mem hK hyK hyN' hya', ?_, fun r => ?_⟩
    · have h2 : 0 ≤ bot fun r => |sg s y r| := Finset.le_inf' _ _ fun r _ => abs_nonneg _
      have h3 := norm_adj hy0 hyN' hya'
      show ‖adj s y fun r => |sg s y r|‖ ≤ 1
      linarith
    have h2 := mir_eq_sg s hzN' r
    have h3 := congrFun (sg_adj hy0 hyN' hya') r
    exact (h2.trans h3).symm
  · rintro ⟨x, a⟩ ⟨hxK, _, hxm⟩ ⟨hxN, hxa, _⟩ _
    have hx0 : ∀ v, 0 ≤ x v := hK.nonneg x hxK
    have hxN' : Near s x := hxN
    have hxa' : Fits s x a := hxa
    have h2 : (fun r => |a r|) = sg s x := funext fun r => (hxm r).trans (mir_eq_sg s hxN' r)
    have h3 : sg s (adj s x a) = a := sg_adj hx0 hxN' hxa'
    refine Prod.ext ?_ h3
    show adj s (adj s x a) (fun r => |sg s (adj s x a) r|) = x
    rw [h3, adj_adj hx0 hxN' hxa', h2, adj_sg hx0 hxN']
  · rintro y hyK ⟨hyN, hya⟩ _
    have hy0 := hK.nonneg y hyK
    have hyN' : Near s y := hyN
    have hya' : Fits s y fun r => |sg s y r| := hya
    show adj s (adj s y fun r => |sg s y r|) (sg s y) = y
    rw [adj_adj hy0 hyN' hya', adj_sg hy0 hyN']
  · rw [hp]
    refine ⟨hN, hF, ?_⟩
    show Fits s x₀ fun r => |(0 : s → ℝ) r|
    rw [habs0]
    exact hF
  · rw [hp]
    show adj s x₀ 0 = x₀
    rw [← hsg]
    exact adj_sg h0 hN
  · refine ⟨hN, ?_⟩
    show Fits s x₀ fun r => |sg s x₀ r|
    rw [hsg, habs0]
    exact hF

omit [Nonempty s] [DecidableEq G] in
/-- **Inside, without mirrors, the reflected space looks like `K`.** -/
theorem looks_inside {K : Set (G → ℝ)} {x₀ : G → ℝ} (hx : x₀ ∈ K) (h1 : ‖x₀‖ < 1) (hs : IsEmpty s) (p : Refl K s)
    (hp : p.1.1 = x₀) : Looks p (⟨x₀, hx⟩ : K) := by
  refine Looks.ofSets (A := Refl K s) (B := K) (U := Set.univ) (V := {x | ‖x‖ < 1}) (f := fun q => q.1)
    (g := fun x => (x, 0)) isOpen_univ (isOpen_lt continuous_norm continuous_const) continuous_fst.continuousOn
    (continuous_id.prodMk continuous_const).continuousOn ?_ ?_ ?_ ?_ p (Set.mem_univ _) ⟨x₀, hx⟩ hp h1
  · rintro q ⟨h2, _⟩ _ _
    exact h2
  · rintro x h2 h3 _
    have h3' : ‖x‖ < 1 := h3
    exact ⟨h2, h3'.le, fun r => hs.elim r⟩
  · rintro ⟨x, a⟩ _ _ _
    exact Prod.ext rfl (funext fun r => hs.elim r)
  · intro x _ _ _
    rfl

end HalfCube

end

end GroupApproximation.Aspherical
