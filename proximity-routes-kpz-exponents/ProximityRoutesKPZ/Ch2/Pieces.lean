/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Upper

/-!
# Chapter 2, §2: the pieces of a route between the cuts

The cut `i` is the line at distance `i a` from `x` across the direction `e`, divided into cells of
length `W`. `Xp` is `a` minus the cost of a piece which leads from the cell `j` of one cut to the
cell `j'` of the next, localized. `decompose`: a route from `x` to `x + k a e` gives cells with
`k a - cost ≤ ∑ Xp + error at the two ends`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Grid ProximityRoutesKPZ.Good ProximityRoutesKPZ.Cells
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {ω : Ω → Set ℂ}
  {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ}

/-- The road from `u` to `v` passes within distance one of `z`. -/
def Near (z u v : ℂ) : Prop :=
  ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ dist (u + (((q : ℝ)) : ℂ) * (v - u)) z < 1

lemma near_of {z u v : ℂ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : dist (u + (t : ℂ) * (v - u)) z < 1) : Near z u v := by
  have hc : Continuous fun s : ℝ => dist (u + (s : ℂ) * (v - u)) z := by fun_prop
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (isOpen_lt hc continuous_const) t h
  have hlt : max 0 (t - δ) < min 1 (t + δ) :=
    max_lt (lt_min one_pos (by linarith)) (lt_min (by linarith) (by linarith))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have h0 : (0 : ℝ) ≤ q := (le_max_left _ _).trans hq1.le
  have h1 : (q : ℝ) ≤ 1 := hq2.le.trans (min_le_left _ _)
  refine ⟨q, by exact_mod_cast h0, by exact_mod_cast h1, hb ?_⟩
  rw [mem_ball, Real.dist_eq, abs_lt]
  have h2 := (le_max_right _ _).trans_lt hq1
  have h3 := hq2.trans_le (min_le_right _ _)
  constructor <;> linarith

lemma near_point {z u v : ℂ} (h : Near z u v) : ∃ p ∈ segment ℝ u v, dist p z ≤ 1 := by
  obtain ⟨q, h0, h1, h⟩ := h
  refine ⟨_, ?_, h.le⟩
  rw [segment_eq_image']
  exact ⟨(q : ℝ), ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩, by simp [Complex.real_smul]⟩

/-- The vertices with a road near a cell of `G`, and, if `fl`, the points nearest to `w`. -/
def SrcSet (E : Set ℂ → ℂ → ℂ → Prop) (V : Set ℂ) (G : Set (ℤ × ℤ)) (fl : Prop) (w : ℂ) : Set ℂ :=
  {u | u ∈ V ∧ ((∃ c ∈ G, ∃ v ∈ V, E V u v ∧ Near (xc c) u v) ∨ (fl ∧ u ∈ nearest V w))}

/-- The length of a shortest route from `S` to `T`, truncated at `M`. -/
noncomputable def Dc (E : Set ℂ → ℂ → ℂ → Prop) (V S T : Set ℂ) (M : ℝ) : ℝ :=
  sInf (insert M (pathLength '' {l | Connects E V S T l}))

lemma Dc_bdd {S T : Set ℂ} {M : ℝ} (hM : 0 ≤ M) :
    BddBelow (insert M (pathLength '' {l | Connects E V S T l})) :=
  ⟨0, by
    rintro _ (rfl | ⟨l, -, rfl⟩)
    exacts [hM, pathLength_nonneg l]⟩

lemma Dc_le {S T : Set ℂ} {M : ℝ} (hM : 0 ≤ M) : Dc E V S T M ≤ M :=
  csInf_le (Dc_bdd hM) (mem_insert _ _)

lemma Dc_nonneg {S T : Set ℂ} {M : ℝ} (hM : 0 ≤ M) : 0 ≤ Dc E V S T M :=
  le_csInf ⟨M, mem_insert _ _⟩ (by
    rintro _ (rfl | ⟨l, -, rfl⟩)
    exacts [hM, pathLength_nonneg l])

lemma Dc_le_length {S T : Set ℂ} {M : ℝ} (hM : 0 ≤ M) {l : List ℂ} (h : Connects E V S T l) :
    Dc E V S T M ≤ pathLength l :=
  csInf_le (Dc_bdd hM) (mem_insert_of_mem _ ⟨l, h, rfl⟩)

/-! ### Measurability -/

lemma measurableSet_srcSet (h : Meas.RandomPoints ω) (hE : IsNetworkRule E) (G : Set (ℤ × ℤ))
    (fl : Prop) (w : ℂ) {α : Type*} [MeasurableSpace α] {f : α → Ω} (hf : Measurable f)
    {u : α → ℂ} (hu : Measurable u) :
    MeasurableSet {p | u p ∈ SrcSet E (ω (f p)) G fl w} := by
  have hF : (∅ : Set ℂ).Finite := finite_empty
  have mem : MeasurableSet {p | u p ∈ ω (f p)} := by
    have h1 := h.meas_existsV hF hf (G := {z : α × ℂ | z.2 = u z.1})
      (measurableSet_eq_fun measurable_snd (hu.comp measurable_fst))
    simpa only [union_empty, mem_setOf_eq, exists_eq_right] using h1
  have road : ∀ c : ℤ × ℤ, MeasurableSet
      {p | ∃ v ∈ ω (f p), E (ω (f p)) (u p) v ∧ Near (xc c) (u p) v} := by
    intro c
    have hG : MeasurableSet {z : α × ℂ | E (ω (f z.1)) (u z.1) z.2 ∧ Near (xc c) (u z.1) z.2} := by
      rw [setOf_and]
      refine MeasurableSet.inter ?_ ?_
      · have h2 := Meas.meas_adj h hF hE (f := fun z : α × ℂ => f z.1) (hf.comp measurable_fst)
          (u := fun z => u z.1) (v := fun z => z.2) (hu.comp measurable_fst) measurable_snd
        simpa only [union_empty] using h2
      · have e : {z : α × ℂ | Near (xc c) (u z.1) z.2} = ⋃ q : ℚ, {z | 0 ≤ q ∧ q ≤ 1 ∧
            dist (u z.1 + (((q : ℝ)) : ℂ) * (z.2 - u z.1)) (xc c) < 1} := by
          ext z
          simp only [Near, mem_setOf_eq, mem_iUnion]
        change MeasurableSet {z : α × ℂ | Near (xc c) (u z.1) z.2}
        rw [e]
        refine MeasurableSet.iUnion fun q => ?_
        rw [setOf_and, setOf_and]
        refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)
        have m1 : Measurable fun z : α × ℂ => u z.1 := hu.comp measurable_fst
        exact measurableSet_lt ((m1.add ((measurable_snd.sub m1).const_mul _)).dist
          measurable_const) measurable_const
    have h1 := h.meas_existsV hF hf hG
    simpa only [union_empty, mem_setOf_eq] using h1
  have near : MeasurableSet {p | u p ∈ nearest (ω (f p)) w} := by
    have h1 := h.meas_forallV hF hf (G := {z : α × ℂ | dist w (u z.1) ≤ dist w z.2})
      (measurableSet_le (measurable_const.dist (hu.comp measurable_fst))
        (measurable_const.dist measurable_snd))
    simp only [union_empty, mem_setOf_eq] at h1
    exact mem.inter h1
  have e : {p | u p ∈ SrcSet E (ω (f p)) G fl w} = {p | u p ∈ ω (f p)} ∩
      ((⋃ c ∈ G, {p | ∃ v ∈ ω (f p), E (ω (f p)) (u p) v ∧ Near (xc c) (u p) v}) ∪
        ({_p | fl} ∩ {p | u p ∈ nearest (ω (f p)) w})) := by
    ext p
    simp only [SrcSet, mem_setOf_eq, mem_inter_iff, mem_union, mem_iUnion, exists_prop]
  rw [e]
  exact mem.inter ((MeasurableSet.biUnion (to_countable G) fun c _ => road c).union
    ((MeasurableSet.const _).inter near))

set_option maxHeartbeats 1600000 in
lemma measurable_Dc (h : Meas.RandomPoints ω) (hE : IsNetworkRule E) (S T : Ω → Set ℂ)
    (hS : ∀ {α : Type u} [MeasurableSpace α] (f : α → Ω), Measurable f → ∀ u : α → ℂ,
      Measurable u → MeasurableSet {p | u p ∈ S (f p)})
    (hT : ∀ {α : Type u} [MeasurableSpace α] (f : α → Ω), Measurable f → ∀ u : α → ℂ,
      Measurable u → MeasurableSet {p | u p ∈ T (f p)}) {M : ℝ} (hM : 0 ≤ M) :
    Measurable fun a => Dc E (ω a) (S a) (T a) M := by
  classical
  refine measurable_of_Iio fun r => ?_
  have hF : (∅ : Set ℂ).Finite := finite_empty
  have ev : ∀ k : ℕ, MeasurableSet {a | ∃ x : Fin (k + 1) → ℂ, (∀ i, x i ∈ ω a) ∧
      Connects E (ω a) (S a) (T a) (List.ofFn x) ∧ pathLength (List.ofFn x) < r} := by
    intro k
    set G : Set (Ω × (Fin (k + 1) → ℂ)) :=
      (⋂ i : Fin k, {q | E (ω q.1 ∪ ∅) (q.2 i.castSucc) (q.2 i.succ)}) ∩
      {q | q.2 0 ∈ S q.1} ∩ {q | q.2 (Fin.last k) ∈ T q.1} ∩
      (Prod.snd ⁻¹' {x | pathLength (List.ofFn x) < r}) with hG
    have hGm : MeasurableSet G := by
      refine (((MeasurableSet.iInter fun i => ?_).inter
        (hS (α := Ω × (Fin (k + 1) → ℂ)) (fun q => q.1) measurable_fst (fun q => q.2 0)
          ((measurable_pi_apply 0).comp measurable_snd))).inter
        (hT (α := Ω × (Fin (k + 1) → ℂ)) (fun q => q.1) measurable_fst (fun q => q.2 (Fin.last k))
          ((measurable_pi_apply _).comp measurable_snd))).inter
        ((measurableSet_lt (Meas.meas_pathLength (k + 1)) measurable_const).preimage measurable_snd)
      exact Meas.meas_adj h hF hE (f := fun q : Ω × (Fin (k + 1) → ℂ) => q.1) measurable_fst
        ((measurable_pi_apply _).comp measurable_snd)
        ((measurable_pi_apply _).comp measurable_snd)
    have := h.meas_tuple hF (k + 1) (f := fun a : Ω => a) measurable_id hGm
    have e : {a | ∃ x : Fin (k + 1) → ℂ, (∀ i, x i ∈ ω a) ∧
        Connects E (ω a) (S a) (T a) (List.ofFn x) ∧ pathLength (List.ofFn x) < r}
        = {a | ∃ x : Fin (k + 1) → ℂ, (∀ i, x i ∈ ω a ∪ ∅) ∧ (a, x) ∈ G} := by
      ext a
      refine exists_congr fun x => ?_
      rw [union_empty]
      refine and_congr_right fun hx => ?_
      have chain : (List.ofFn x).IsChain (E (ω a)) ↔
          ∀ i : Fin k, E (ω a) (x i.castSucc) (x i.succ) := by
        rw [List.isChain_iff_getElem]
        simp only [List.length_ofFn, List.getElem_ofFn]
        constructor
        · exact fun hc i => hc i.1 (by omega)
        · exact fun hc i hi => hc ⟨i, by omega⟩
      have hhead : (List.ofFn x).head? = some (x 0) := by rw [List.ofFn_succ]; rfl
      have hlast : (List.ofFn x).getLast? = some (x (Fin.last k)) := by
        rw [List.getLast?_eq_some_getLast (by simp), List.getLast_ofFn]
        rfl
      simp only [hG, mem_inter_iff, mem_iInter, mem_setOf_eq, mem_preimage, union_empty]
      constructor
      · rintro ⟨⟨-, hc, ⟨s, hs, hsh⟩, ⟨t, ht, htl⟩⟩, hlt⟩
        rw [hhead] at hsh
        rw [hlast] at htl
        cases hsh
        cases htl
        exact ⟨⟨⟨chain.1 hc, hs⟩, ht⟩, hlt⟩
      · rintro ⟨⟨⟨hc, hs⟩, ht⟩, hlt⟩
        refine ⟨⟨fun v hv => ?_, chain.2 hc, ⟨x 0, hs, hhead⟩,
          ⟨x (Fin.last k), ht, hlast⟩⟩, hlt⟩
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
        exact hx i
    rw [e]
    exact this
  have e : (fun a => Dc E (ω a) (S a) (T a) M) ⁻¹' Iio r = {_a | M < r} ∪ ⋃ k : ℕ,
      {a | ∃ x : Fin (k + 1) → ℂ, (∀ i, x i ∈ ω a) ∧
        Connects E (ω a) (S a) (T a) (List.ofFn x) ∧ pathLength (List.ofFn x) < r} := by
    ext a
    change Dc E (ω a) (S a) (T a) M < r ↔ M < r ∨ _
    unfold Dc
    rw [csInf_lt_iff (Dc_bdd hM) ⟨M, mem_insert _ _⟩, mem_iUnion]
    constructor
    · rintro ⟨b, rfl | ⟨l, hl, rfl⟩, hb⟩
      · exact Or.inl hb
      refine Or.inr ?_
      obtain ⟨s, -, hs⟩ := hl.head
      have hlen : l.length ≠ 0 := by
        intro h0
        rw [List.length_eq_zero_iff] at h0
        simp [h0] at hs
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hlen
      have el : List.ofFn (fun i : Fin (k + 1) => l[i.1]'(by omega)) = l := by
        refine List.ext_getElem (by simp [hk]) fun i h1 h2 => ?_
        exact List.getElem_ofFn h1
      refine ⟨k, fun i => l[i.1]'(by omega), fun i => hl.mem _ (List.getElem_mem _), ?_⟩
      rw [el]
      exact ⟨hl, hb⟩
    · rintro (h | ⟨k, x, -, hc, hlt⟩)
      exacts [⟨M, mem_insert _ _, h⟩, ⟨_, mem_insert_of_mem _ ⟨_, hc, rfl⟩, hlt⟩]
  rw [e]
  exact (MeasurableSet.const _).union (MeasurableSet.iUnion ev)

/-! ### The cuts and the pieces -/

/-- The centre of the cell `j` of the cut `i`. -/
noncomputable def cen (x e : ℂ) (a W : ℝ) (i : ℕ) (j : ℤ) : ℂ := x + e * ⟨i * a, j * W⟩

/-- The unit cells which meet the cell `j` of the cut `i`. -/
def Gset (x e : ℂ) (a W : ℝ) (i : ℕ) (j : ℤ) : Set (ℤ × ℤ) :=
  {c | ∃ h : ℝ, |h - j * W| ≤ W / 2 ∧ dist (xc c) (x + e * ⟨i * a, h⟩) ≤ 1}

/-- The vertices from which a piece starts or at which it ends. -/
noncomputable def Ends (E : Set ℂ → ℂ → ℂ → Prop) (V : Set ℂ) (x e : ℂ) (a W : ℝ) (k i : ℕ) (j : ℤ) : Set ℂ :=
  SrcSet E V (Gset x e a W i j) ((i = 0 ∨ i = k) ∧ j = 0) (cen x e a W i 0)

/-- The part of the length of a piece which its two cells force. -/
noncomputable def far (W a : ℝ) (j j' : ℤ) : ℝ := (|((j' - j : ℤ) : ℝ)| - 1) * W - a

open scoped Classical in
/-- `a` minus the cost of a piece from the cell `j` of the cut `i` to the cell `j'` of the next. -/
noncomputable def Xp (E : Set ℂ → ℂ → ℂ → Prop) (V : Set ℂ) (x e : ℂ) (a W μ B : ℝ) (k n i : ℕ)
    (j j' : ℤ) : ℝ :=
  if AllOcc V (cen x e a W i j) n a then
    a - max (Dc E V (Ends E V x e a W k i j) (Ends E V x e a W k (i + 1) j') (μ * (B * a)))
      (far W a j j') / μ
  else a - far W a j j' / μ

lemma Xp_le_far {x e : ℂ} {a W μ B : ℝ} {k n i : ℕ} {j j' : ℤ} (hμ : 0 < μ) :
    Xp E V x e a W μ B k n i j j' ≤ a - far W a j j' / μ := by
  unfold Xp
  split
  · exact sub_le_sub_left (div_le_div_of_nonneg_right (le_max_right _ _) hμ.le) _
  · exact le_rfl

/-- A piece which is short gives a large `Xp`. -/
lemma le_Xp {x e : ℂ} {a W μ B lam : ℝ} {k n i : ℕ} {j j' : ℤ} (hμ : 0 < μ) (hB : 0 ≤ μ * (B * a))
    {l : List ℂ} (hl : Connects E V (Ends E V x e a W k i j) (Ends E V x e a W k (i + 1) j') l)
    (h1 : pathLength l ≤ lam) (h2 : far W a j j' ≤ lam) :
    a - lam / μ ≤ Xp E V x e a W μ B k n i j j' := by
  unfold Xp
  split
  · exact sub_le_sub_left (div_le_div_of_nonneg_right
      (max_le ((Dc_le_length hB hl).trans h1) h2) hμ.le) _
  · exact sub_le_sub_left (div_le_div_of_nonneg_right h2 hμ.le) _

/-- A piece can be paid for by the part of the length which its cells force. -/
lemma Xp_ge {x e : ℂ} {a W μ B : ℝ} {k n i : ℕ} {j j' : ℤ} (hμ : 0 < μ) (hB : 0 ≤ B) (ha : 0 ≤ a) :
    a ≤ Xp E V x e a W μ B k n i j j' + B * a + max (far W a j j') 0 / μ := by
  have hM : 0 ≤ μ * (B * a) := mul_nonneg hμ.le (mul_nonneg hB ha)
  have h0 : 0 ≤ max (far W a j j') 0 / μ := div_nonneg (le_max_right _ _) hμ.le
  have h1 : far W a j j' / μ ≤ max (far W a j j') 0 / μ :=
    div_le_div_of_nonneg_right (le_max_left _ _) hμ.le
  have hBa : 0 ≤ B * a := mul_nonneg hB ha
  unfold Xp
  split
  · have h2 : max (Dc E V (Ends E V x e a W k i j) (Ends E V x e a W k (i + 1) j') (μ * (B * a)))
        (far W a j j') ≤ μ * (B * a) + max (far W a j j') 0 :=
      max_le ((Dc_le hM).trans (le_add_of_nonneg_right (le_max_right _ _)))
        ((le_max_left _ _).trans (le_add_of_nonneg_left hM))
    have h3 := div_le_div_of_nonneg_right h2 hμ.le
    rw [add_div, mul_div_cancel_left₀ _ hμ.ne'] at h3
    linarith
  · linarith

/-! ### Cutting a route -/

lemma pathLength_eq_sum (d : ℂ) : ∀ l : List ℂ,
    pathLength l = ∑ n ∈ Finset.range (l.length - 1), dist (l.getD n d) (l.getD (n + 1) d)
  | [] => by simp [pathLength]
  | [_] => by simp [pathLength]
  | a :: b :: l => by
    have ih := pathLength_eq_sum d (b :: l)
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    rw [Finset.sum_range_succ', pathLength, ih, add_comm]
    simp

/-- The part of a route between two of its vertices. -/
lemma sub_route {l : List ℂ} {s t S T : Set ℂ} (d : ℂ) (hl : Connects E V s t l) {α β : ℕ}
    (hαβ : α ≤ β) (hβ : β < l.length) (hS : l.getD α d ∈ S) (hT : l.getD β d ∈ T) :
    ∃ m, Connects E V S T m ∧
      pathLength m = ∑ n ∈ Finset.Ico α β, dist (l.getD n d) (l.getD (n + 1) d) := by
  set m := (l.drop α).take (β - α + 1) with hm
  have hlen : m.length = β - α + 1 := by
    rw [hm, List.length_take, List.length_drop]
    omega
  have hget : ∀ n, n ≤ β - α → m.getD n d = l.getD (α + n) d := by
    intro n hn
    rw [hm, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
      if_pos (by omega), List.getElem?_drop]
  have hsub : ∀ v ∈ m, v ∈ l := fun v hv => List.mem_of_mem_drop (List.mem_of_mem_take hv)
  refine ⟨m, ⟨fun v hv => hl.mem v (hsub v hv), ?_, ⟨_, hS, ?_⟩, ⟨_, hT, ?_⟩⟩, ?_⟩
  · exact (hl.chain.drop α).take _
  · have h0 : 0 < m.length := by omega
    have e := hget 0 (Nat.zero_le _)
    rw [Nat.add_zero, List.getD_eq_getElem _ _ h0] at e
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0, e]
  · have h0 : β - α < m.length := by omega
    have e := hget (β - α) le_rfl
    rw [Nat.add_sub_cancel' hαβ, List.getD_eq_getElem _ _ h0] at e
    rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel, List.getElem?_eq_getElem h0, e]
  · rw [pathLength_eq_sum d, hlen, Nat.add_sub_cancel, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun n hn => ?_
    have := Finset.mem_range.1 hn
    rw [hget n (by omega), hget (n + 1) (by omega), Nat.add_assoc]

/-- A road through a point of a cut puts both its ends among the ends of the cell. -/
lemma mem_Ends (hE : IsNetworkRule E) {x e : ℂ} (he : ‖e‖ = 1) {a W : ℝ} {k i : ℕ} {j : ℤ}
    {u v : ℂ} (hu : u ∈ V) (hv : v ∈ V) (huv : E V u v) {t h : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hp : u + (t : ℂ) * (v - u) = x + e * ⟨i * a, h⟩) (hh : |h - j * W| ≤ W / 2) :
    u ∈ Ends E V x e a W k i j ∧ v ∈ Ends E V x e a W k i j := by
  set p : ℂ := u + (t : ℂ) * (v - u) with hpd
  set c : ℤ × ℤ := (⌊p.re⌋, ⌊p.im⌋) with hc
  have hdc : dist p (xc c) < 1 := by
    have key : ∀ r : ℝ, |r - ((⌊r⌋ : ℝ) + 1 / 2)| ≤ 1 / 2 := by
      intro r
      have h1 := Int.floor_le r
      have h2 := Int.lt_floor_add_one r
      rw [abs_le]
      constructor <;> linarith
    have h1 : ‖p - xc c‖ ^ 2 ≤ 1 / 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have e1 : (p - xc c).re = p.re - ((⌊p.re⌋ : ℝ) + 1 / 2) := by simp [hc, xc]
      have e2 : (p - xc c).im = p.im - ((⌊p.im⌋ : ℝ) + 1 / 2) := by simp [hc, xc]
      rw [e1, e2]
      have k1 := pow_le_pow_left₀ (abs_nonneg _) (key p.re) 2
      have k2 := pow_le_pow_left₀ (abs_nonneg _) (key p.im) 2
      rw [sq_abs] at k1 k2
      nlinarith
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (p - xc c)]
  have hcG : c ∈ Gset x e a W i j := by
    refine ⟨h, hh, ?_⟩
    rw [← hp, dist_comm]
    exact hdc.le
  have n1 : Near (xc c) u v := near_of ht0 ht1 hdc
  have n2 : Near (xc c) v u := by
    refine near_of (t := 1 - t) (by linarith) (by linarith) ?_
    have e1 : v + (((1 - t : ℝ)) : ℂ) * (u - v) = p := by
      rw [hpd]; push_cast; ring
    rw [e1]
    exact hdc
  exact ⟨⟨hu, Or.inl ⟨c, hcG, v, hv, huv, n1⟩⟩,
    ⟨hv, Or.inl ⟨c, hcG, u, hu, Rate.adj_symm hE huv, n2⟩⟩⟩

/-- A vertex of the route just after its first crossing of the cut `i`, near the height `j W`. -/
def CutVertex (x e : ℂ) (a W : ℝ) (l : List ℂ) (i : ℕ) (j : ℤ) : Prop :=
  ∃ q, q + 1 < l.length ∧ (∀ q' ≤ q, ((starRingEnd ℂ) e * (l.getD q' 0 - x)).re < i * a) ∧
    (i : ℝ) * a ≤ ((starRingEnd ℂ) e * (l.getD (q + 1) 0 - x)).re ∧
    |((starRingEnd ℂ) e * (l.getD (q + 1) 0 - x)).im|
      ≤ (|(j : ℝ)| + 1 / 2) * W + dist (l.getD q 0) (l.getD (q + 1) 0)

set_option maxHeartbeats 1600000 in
/-- **A route from `x` to `x + k a e` gives cells on the cuts** with
`k a - cost ≤ ∑ Xp + (error at the ends)`. -/
lemma decompose_cuts (hE : IsNetworkRule E) {x e : ℂ} (he : ‖e‖ = 1) {a W μ B : ℝ} (ha : 0 < a)
    (hW : 0 < W) (hμ : 1 ≤ μ) (hB : 1 ≤ B) {k n : ℕ} (hk : 1 ≤ k) {l : List ℂ}
    (hl : Connects E V (nearest V x) (nearest V (cen x e a W k 0)) l) {d0 d1 : ℝ}
    (h0 : ∀ u ∈ nearest V x, dist x u ≤ d0)
    (h1 : ∀ u ∈ nearest V (cen x e a W k 0), dist (cen x e a W k 0) u ≤ d1) :
    ∃ j : ℕ → ℤ, j 0 = 0 ∧ j k = 0 ∧
      (k : ℝ) * a - pathLength l / μ
        ≤ (∑ i ∈ Finset.range k, Xp E V x e a W μ B k n i (j i) (j (i + 1)))
          + (9 * B + 1) * (d0 + d1) ∧
      (d0 < a / 2 → d1 < a / 2 → ∀ i, 1 ≤ i → i < k → CutVertex x e a W l i (j i)) := by
  classical
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hMa : 0 ≤ μ * (B * a) := mul_nonneg hμ0.le (mul_nonneg hB0 ha.le)
  set y : ℂ := cen x e a W k 0 with hy
  obtain ⟨u0, hu0, hhead⟩ := hl.head
  obtain ⟨um, hum, hlast⟩ := hl.last
  have hlne : 0 < l.length := by
    rcases l with _ | ⟨b, l⟩
    · simp at hhead
    · simp
  set m : ℕ := l.length - 1 with hm
  have hml : m < l.length := by omega
  set v : ℕ → ℂ := fun p => l.getD p 0 with hv
  have hv0 : v 0 = u0 := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlne] at hhead
    change l.getD 0 0 = u0
    rw [List.getD_eq_getElem _ _ hlne]
    exact Option.some.inj hhead
  have hvm : v m = um := by
    rw [List.getLast?_eq_getElem?, ← hm, List.getElem?_eq_getElem hml] at hlast
    change l.getD m 0 = um
    rw [List.getD_eq_getElem _ _ hml]
    exact Option.some.inj hlast
  have hmemV : ∀ p ≤ m, v p ∈ V := by
    intro p hp
    have hpl : p < l.length := by omega
    change l.getD p 0 ∈ V
    rw [List.getD_eq_getElem _ _ hpl]
    exact hl.mem _ (List.getElem_mem _)
  have hadj : ∀ p < m, E V (v p) (v (p + 1)) := by
    intro p hp
    have hp1 : p + 1 < l.length := by omega
    change E V (l.getD p 0) (l.getD (p + 1) 0)
    rw [List.getD_eq_getElem _ _ (by omega : p < l.length), List.getD_eq_getElem _ _ hp1]
    exact (List.isChain_iff_getElem.1 hl.chain) p hp1
  set δ : ℕ → ℝ := fun p => dist (v p) (v (p + 1)) with hδ
  have hδ0 : ∀ p, 0 ≤ δ p := fun p => dist_nonneg
  set S : ℕ → ℝ := fun p => ∑ q ∈ Finset.range p, δ q with hS
  have hS0 : ∀ p, 0 ≤ S p := fun p => Finset.sum_nonneg fun q _ => hδ0 q
  have hSmono : Monotone S := fun p q hpq =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hpq) fun r _ _ => hδ0 r
  have hlen : pathLength l = S m := pathLength_eq_sum 0 l
  have hIco : ∀ p q, p ≤ q → ∑ r ∈ Finset.Ico p q, δ r = S q - S p := fun p q h =>
    Finset.sum_Ico_eq_sub _ h
  have hdS : ∀ p, dist (v 0) (v p) ≤ S p := fun p => dist_le_range_sum_dist v p
  -- coordinates
  set ce : ℂ → ℂ := fun z => (starRingEnd ℂ) e * (z - x) with hce
  set r : ℂ → ℝ := fun z => (ce z).re with hr
  set g : ℂ → ℝ := fun z => (ce z).im with hg
  have hee : e * (starRingEnd ℂ) e = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
    simp
  have hback : ∀ z, x + e * ce z = z := by
    intro z
    simp only [hce]
    rw [← mul_assoc, hee, one_mul, add_sub_cancel]
  have hce_dist : ∀ z w : ℂ, ‖ce z - ce w‖ = dist z w := by
    intro z w
    simp only [hce]
    rw [← mul_sub, norm_mul, Complex.norm_conj, he, one_mul, sub_sub_sub_cancel_right,
      dist_eq_norm]
  have hrd : ∀ z w, |r z - r w| ≤ dist z w := fun z w => by
    rw [← hce_dist]
    exact Complex.abs_re_le_norm (ce z - ce w)
  have hgd : ∀ z w, |g z - g w| ≤ dist z w := fun z w => by
    rw [← hce_dist]
    exact Complex.abs_im_le_norm (ce z - ce w)
  have hcex : ce x = 0 := by simp [hce]
  have hcey : ce y = ⟨k * a, 0⟩ := by
    have e1 : (⟨(k : ℝ) * a, ((0 : ℤ) : ℝ) * W⟩ : ℂ) = ⟨k * a, 0⟩ := by
      apply Complex.ext <;> simp
    simp only [hce, hy, cen]
    rw [add_sub_cancel_left, ← mul_assoc, mul_comm ((starRingEnd ℂ) e), hee, one_mul, e1]
  have rx : r x = 0 := by simp [hr, hcex]
  have gx : g x = 0 := by simp [hg, hcex]
  have ry : r y = k * a := by simp [hr, hcey]
  have gy : g y = 0 := by simp [hg, hcey]
  have d00 : dist x (v 0) ≤ d0 := by rw [hv0]; exact h0 u0 hu0
  have d11 : dist y (v m) ≤ d1 := by rw [hvm]; exact h1 um hum
  have hd00 : 0 ≤ d0 := dist_nonneg.trans d00
  have hd11 : 0 ≤ d1 := dist_nonneg.trans d11
  have rv0 : r (v 0) ≤ d0 := by
    have h2 := (le_abs_self _).trans (hrd (v 0) x)
    rw [rx, sub_zero, dist_comm] at h2
    exact h2.trans d00
  have rvm : (k : ℝ) * a - d1 ≤ r (v m) := by
    have h2 := (le_abs_self _).trans (hrd y (v m))
    rw [ry] at h2
    linarith
  -- the crossing of a cut
  have cross : ∀ i : ℕ, r (v 0) < i * a → (i : ℝ) * a ≤ r (v m) →
      ∃ (p : ℕ) (t : ℝ), p < m ∧ 0 ≤ t ∧ t ≤ 1 ∧ r (v p) < i * a ∧
        (∀ q ≤ p, r (v q) < i * a) ∧ (i : ℝ) * a ≤ r (v (p + 1)) ∧
        r (v p + (t : ℂ) * (v (p + 1) - v p)) = i * a := by
    intro i hlo hhi
    have hex : ∃ q, (i : ℝ) * a ≤ r (v q) := ⟨m, hhi⟩
    set q := Nat.find hex with hq
    have hqm : q ≤ m := Nat.find_min' hex hhi
    have hq0 : q ≠ 0 := by
      intro h
      have := Nat.find_spec hex
      rw [← hq, h] at this
      linarith
    have hbefore : ∀ s ≤ q - 1, r (v s) < i * a := fun s hs =>
      not_le.1 (Nat.find_min hex (show s < q by omega))
    have hp1 : q - 1 + 1 = q := by omega
    have hat : (i : ℝ) * a ≤ r (v (q - 1 + 1)) := by
      rw [hp1]
      exact Nat.find_spec hex
    have hlt := hbefore _ le_rfl
    set t : ℝ := (i * a - r (v (q - 1))) / (r (v (q - 1 + 1)) - r (v (q - 1))) with ht
    have hden : 0 < r (v (q - 1 + 1)) - r (v (q - 1)) := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one hden]
      linarith
    refine ⟨q - 1, t, by omega, ht0, ht1, hlt, hbefore, hat, ?_⟩
    have elin : ∀ z w : ℂ, r (z + (t : ℂ) * (w - z)) = r z + t * (r w - r z) := by
      intro z w
      simp only [hr, hce]
      have e1 : (starRingEnd ℂ) e * (z + (t : ℂ) * (w - z) - x)
          = (starRingEnd ℂ) e * (z - x)
            + (t : ℂ) * ((starRingEnd ℂ) e * (w - x) - (starRingEnd ℂ) e * (z - x)) := by ring
      rw [e1, Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re]
    rw [elin, ht, div_mul_cancel₀ _ hden.ne']
    ring
  choose! p t hp ht0 ht1 hplt hbef hpge hrP using cross
  set Pt : ℕ → ℂ := fun i => v (p i) + ((t i : ℝ) : ℂ) * (v (p i + 1) - v (p i)) with hPt
  set T : ℕ → ℝ := fun i => S (p i) + t i * δ (p i) with hT
  set J : ℕ → ℤ := fun i => round (g (Pt i) / W) with hJ
  set Cr : ℕ → Prop := fun i => 1 ≤ i ∧ i < k ∧ r (v 0) < i * a ∧ (i : ℝ) * a ≤ r (v m) with hCr
  have JW : ∀ i, |g (Pt i) - J i * W| ≤ W / 2 := by
    intro i
    have h2 := abs_sub_round (g (Pt i) / W)
    have e1 : g (Pt i) - J i * W = (g (Pt i) / W - J i) * W := by
      rw [sub_mul, div_mul_cancel₀ _ hW.ne']
    rw [e1, abs_mul, abs_of_pos hW]
    have h3 := mul_le_mul_of_nonneg_right h2 hW.le
    simp only [hJ] at h3 ⊢
    linarith
  have JW' : ∀ i, (|(J i : ℝ)| - 1) * W ≤ |g (Pt i)| := by
    intro i
    have h2 := JW i
    have h3 := abs_sub_abs_le_abs_sub ((J i : ℝ) * W) (g (Pt i))
    rw [abs_sub_comm, abs_mul, abs_of_pos hW] at h3
    rw [sub_mul, one_mul]
    linarith
  have hPeq : ∀ i, Cr i → Pt i = x + e * ⟨i * a, g (Pt i)⟩ := by
    intro i hi
    have h2 : r (Pt i) = i * a := hrP i hi.2.2.1 hi.2.2.2
    have e1 : (⟨(i : ℝ) * a, g (Pt i)⟩ : ℂ) = ce (Pt i) := by
      apply Complex.ext
      exacts [h2.symm, rfl]
    rw [e1, hback]
  have ends : ∀ i, Cr i → v (p i) ∈ Ends E V x e a W k i (J i) ∧
      v (p i + 1) ∈ Ends E V x e a W k i (J i) := by
    intro i hi
    have hpm := hp i hi.2.2.1 hi.2.2.2
    exact mem_Ends hE he (hmemV _ hpm.le) (hmemV _ hpm) (hadj _ hpm) (ht0 i hi.2.2.1 hi.2.2.2)
      (ht1 i hi.2.2.1 hi.2.2.2) (hPeq i hi) (JW i)
  have hTlo : ∀ i, Cr i → S (p i) ≤ T i := fun i hi =>
    le_add_of_nonneg_right (mul_nonneg (ht0 i hi.2.2.1 hi.2.2.2) (hδ0 _))
  have hSsucc : ∀ q, S (q + 1) = S q + δ q := fun q => Finset.sum_range_succ _ _
  have hThi : ∀ i, Cr i → T i ≤ S (p i + 1) := fun i hi => by
    rw [hSsucc]
    exact add_le_add le_rfl (mul_le_of_le_one_left (hδ0 _) (ht1 i hi.2.2.1 hi.2.2.2))
  have hPd : ∀ i, Cr i → dist (v (p i)) (Pt i) = t i * δ (p i) ∧
      dist (Pt i) (v (p i + 1)) = (1 - t i) * δ (p i) := by
    intro i hi
    have a0 := ht0 i hi.2.2.1 hi.2.2.2
    have a1 := ht1 i hi.2.2.1 hi.2.2.2
    constructor
    · rw [dist_eq_norm, hPt]
      have e1 : v (p i) - (v (p i) + (t i : ℂ) * (v (p i + 1) - v (p i)))
          = -((t i : ℂ) * (v (p i + 1) - v (p i))) := by ring
      rw [e1, norm_neg, norm_mul, Complex.norm_real, norm_of_nonneg a0, hδ]
      simp only [dist_eq_norm, norm_sub_rev]
    · rw [dist_eq_norm, hPt]
      have e1 : v (p i) + (t i : ℂ) * (v (p i + 1) - v (p i)) - v (p i + 1)
          = (((1 - t i : ℝ)) : ℂ) * (v (p i) - v (p i + 1)) := by push_cast; ring
      rw [e1, norm_mul, Complex.norm_real, norm_of_nonneg (by linarith), hδ]
      simp only [dist_eq_norm]
  have hTdist : ∀ i, Cr i → dist (v 0) (Pt i) ≤ T i ∧ dist (Pt i) (v m) ≤ S m - T i := by
    intro i hi
    have hpm := hp i hi.2.2.1 hi.2.2.2
    constructor
    · have h2 := dist_triangle (v 0) (v (p i)) (Pt i)
      rw [(hPd i hi).1] at h2
      exact h2.trans (add_le_add (hdS _) le_rfl)
    · have h2 := dist_triangle (Pt i) (v (p i + 1)) (v m)
      rw [(hPd i hi).2] at h2
      have h3 := dist_le_Ico_sum_dist v (show p i + 1 ≤ m by omega)
      rw [hIco _ _ (by omega), hSsucc] at h3
      simp only [hT]
      linarith
  -- a piece between two crossed cuts
  have mid : ∀ i i', i' = i + 1 → Cr i → Cr i' →
      a - (T i' - T i) / μ ≤ Xp E V x e a W μ B k n i (J i) (J i') ∧ T i ≤ T i' := by
    intro i i' hii hi hi'
    subst hii
    have hpm := hp (i + 1) hi'.2.2.1 hi'.2.2.2
    have hpm0 := hp i hi.2.2.1 hi.2.2.2
    have hia : (i : ℝ) * a < ((i + 1 : ℕ) : ℝ) * a := by
      push_cast; linarith
    have hpp : p i ≤ p (i + 1) := by
      by_contra hcon
      have h2 := hbef i hi.2.2.1 hi.2.2.2 (p (i + 1) + 1) (by omega)
      have h3 := hpge (i + 1) hi'.2.2.1 hi'.2.2.2
      linarith
    have hTT : T i ≤ T (i + 1) := by
      rcases eq_or_lt_of_le hpp with h | h
      · have r1 := hrP i hi.2.2.1 hi.2.2.2
        have r2 := hrP (i + 1) hi'.2.2.1 hi'.2.2.2
        have elin : ∀ s : ℝ, r (v (p i) + (s : ℂ) * (v (p i + 1) - v (p i)))
            = r (v (p i)) + s * (r (v (p i + 1)) - r (v (p i))) := by
          intro s
          simp only [hr, hce]
          have e1 : (starRingEnd ℂ) e * (v (p i) + (s : ℂ) * (v (p i + 1) - v (p i)) - x)
              = (starRingEnd ℂ) e * (v (p i) - x) + (s : ℂ) *
                ((starRingEnd ℂ) e * (v (p i + 1) - x) - (starRingEnd ℂ) e * (v (p i) - x)) := by
            ring
          rw [e1, Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re]
        rw [← h, elin] at r2
        rw [elin] at r1
        have h4 := hplt i hi.2.2.1 hi.2.2.2
        have h5 := hpge i hi.2.2.1 hi.2.2.2
        have htt : t i ≤ t (i + 1) := by
          by_contra hcon
          have := mul_le_mul_of_nonneg_right (not_le.1 hcon).le
            (show 0 ≤ r (v (p i + 1)) - r (v (p i)) by linarith)
          linarith
        simp only [hT, ← h]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right htt (hδ0 _))
      · exact (hThi i hi).trans ((hSmono (by omega)).trans (hTlo (i + 1) hi'))
    refine ⟨?_, hTT⟩
    have hfar : far W a (J i) (J (i + 1)) ≤ T (i + 1) - T i := by
      have h2 : dist (Pt i) (Pt (i + 1)) ≤ T (i + 1) - T i := by
        rcases eq_or_lt_of_le hpp with h | h
        · have a0 := ht0 i hi.2.2.1 hi.2.2.2
          have htt : 0 ≤ (t (i + 1) - t i) * δ (p i) := by
            have : T (i + 1) - T i = (t (i + 1) - t i) * δ (p i) := by simp only [hT, ← h]; ring
            linarith
          have e1 : Pt i - Pt (i + 1)
              = (((t i - t (i + 1) : ℝ)) : ℂ) * (v (p i + 1) - v (p i)) := by
            simp only [hPt, ← h]; push_cast; ring
          have e2 : T (i + 1) - T i = (t (i + 1) - t i) * δ (p i) := by simp only [hT, ← h]; ring
          rw [dist_eq_norm, e1, norm_mul, Complex.norm_real, norm_eq_abs, e2]
          have e3 : ‖v (p i + 1) - v (p i)‖ = δ (p i) := by
            simp only [hδ, dist_eq_norm, norm_sub_rev]
          rw [e3]
          rcases eq_or_lt_of_le (hδ0 (p i)) with hz | hz
          · rw [← hz, mul_zero, mul_zero]
          · have h4 : 0 ≤ t (i + 1) - t i := nonneg_of_mul_nonneg_left htt hz
            rw [abs_sub_comm, abs_of_nonneg h4]
        · have h3 := dist_triangle4 (Pt i) (v (p i + 1)) (v (p (i + 1))) (Pt (i + 1))
          rw [(hPd i hi).2, (hPd (i + 1) hi').1] at h3
          have h4 := dist_le_Ico_sum_dist v (show p i + 1 ≤ p (i + 1) by omega)
          rw [hIco _ _ (by omega), hSsucc] at h4
          simp only [hT]
          linarith
      have h5 := (hgd (Pt i) (Pt (i + 1))).trans h2
      have h6 : (|((J (i + 1) - J i : ℤ) : ℝ)| - 1) * W ≤ |g (Pt i) - g (Pt (i + 1))| := by
        have j1 := JW i
        have j2 := JW (i + 1)
        have h7 : |((J (i + 1) : ℝ) - J i) * W| ≤ |g (Pt i) - g (Pt (i + 1))| + W := by
          have e1 : ((J (i + 1) : ℝ) - J i) * W = (g (Pt (i + 1)) - g (Pt i))
              + ((g (Pt i) - J i * W) - (g (Pt (i + 1)) - J (i + 1) * W)) := by ring
          rw [e1]
          refine (abs_add_le _ _).trans (add_le_add (abs_sub_comm _ _).le ?_)
          exact (abs_sub _ _).trans (by linarith)
        rw [abs_mul, abs_of_pos hW] at h7
        rw [Int.cast_sub, sub_mul, one_mul]
        linarith
      unfold far
      linarith
    have key : ∃ q, Connects E V (Ends E V x e a W k i (J i)) (Ends E V x e a W k (i + 1)
        (J (i + 1))) q ∧ pathLength q ≤ T (i + 1) - T i := by
      set α := p i + 1 with hα
      set β := max α (p (i + 1)) with hβ
      have hβm : β < l.length := by
        have : β ≤ m := max_le (by omega) hpm.le
        omega
      have hT2 : v β ∈ Ends E V x e a W k (i + 1) (J (i + 1)) := by
        rcases le_or_gt α (p (i + 1)) with h | h
        · rw [hβ, max_eq_right h]
          exact (ends _ hi').1
        · have h2 : p (i + 1) = p i := by omega
          rw [hβ, max_eq_left h.le, hα, ← h2]
          exact (ends _ hi').2
      obtain ⟨q, hq, hql⟩ := sub_route 0 hl (le_max_left α (p (i + 1))) hβm (ends i hi).2 hT2
      refine ⟨q, hq, ?_⟩
      rw [hql]
      change ∑ r ∈ Finset.Ico α β, δ r ≤ _
      rw [hIco _ _ (le_max_left _ _)]
      rcases le_or_gt α (p (i + 1)) with h | h
      · rw [max_eq_right h]
        have h3 := hThi i hi
        have h4 := hTlo (i + 1) hi'
        linarith
      · rw [max_eq_left h.le, sub_self]
        linarith
    obtain ⟨q, hq, hql⟩ := key
    exact le_Xp hμ0 hMa hq hql hfar
  -- the two cases
  have finish : ∀ j : ℕ → ℤ, j 0 = 0 → j k = 0 → ∀ err : ℝ, err ≤ (9 * B + 1) * (d0 + d1) →
      (k : ℝ) * a ≤ (∑ i ∈ Finset.range k, Xp E V x e a W μ B k n i (j i) (j (i + 1)))
        + S m / μ + err →
      (d0 < a / 2 → d1 < a / 2 → ∀ i, 1 ≤ i → i < k → CutVertex x e a W l i (j i)) →
      ∃ j : ℕ → ℤ, j 0 = 0 ∧ j k = 0 ∧
        (k : ℝ) * a - pathLength l / μ
          ≤ (∑ i ∈ Finset.range k, Xp E V x e a W μ B k n i (j i) (j (i + 1)))
            + (9 * B + 1) * (d0 + d1) ∧
          (d0 < a / 2 → d1 < a / 2 → ∀ i, 1 ≤ i → i < k → CutVertex x e a W l i (j i)) := by
    intro j j0 jk err herr h hcut
    refine ⟨j, j0, jk, ?_, hcut⟩
    rw [hlen]
    linarith
  have h9 : 0 ≤ (9 * B + 1) * (d0 + d1) := by positivity
  by_cases hgood : d0 < a / 2 ∧ d1 < a / 2
  · obtain ⟨g0, g1⟩ := hgood
    have hcr : ∀ i, 1 ≤ i → i < k → Cr i := by
      intro i hi1 hik
      have c1 : (1 : ℝ) ≤ i := by exact_mod_cast hi1
      have c2 : (i : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hik
      have c3 := mul_le_mul_of_nonneg_right c1 ha.le
      have c4 := mul_le_mul_of_nonneg_right c2 ha.le
      exact ⟨hi1, hik, by linarith, by linarith⟩
    set j : ℕ → ℤ := fun i => if 1 ≤ i ∧ i < k then J i else 0 with hj
    set U : ℕ → ℝ := fun i => if i = 0 then 0 else if i < k then T i else S m with hU
    set α : ℕ → ℕ := fun i => if i = 0 then 0 else p i + 1 with hα
    have piece : ∀ i ∈ Finset.range k,
        a - (U (i + 1) - U i) / μ ≤ Xp E V x e a W μ B k n i (j i) (j (i + 1)) := by
      intro i hi
      have hik := Finset.mem_range.1 hi
      by_cases hi0 : i = 0
      · subst hi0
        have U0 : U 0 = 0 := by simp [hU]
        have j00 : j 0 = 0 := by simp [hj]
        have start : v 0 ∈ Ends E V x e a W k 0 (j 0) := by
          rw [j00]
          refine ⟨hmemV 0 (Nat.zero_le _), Or.inr ⟨⟨Or.inl rfl, rfl⟩, ?_⟩⟩
          have e1 : cen x e a W 0 0 = x := by
            have : (⟨((0 : ℕ) : ℝ) * a, ((0 : ℤ) : ℝ) * W⟩ : ℂ) = 0 := by
              apply Complex.ext <;> simp
            simp only [cen, this, mul_zero, add_zero]
          rw [e1, hv0]
          exact hu0
        by_cases hk1 : 0 + 1 < k
        · have c1 := hcr 1 le_rfl (by omega)
          have U1 : U (0 + 1) = T 1 := by simp [hU, show 1 < k by omega]
          have j11 : j (0 + 1) = J 1 := by simp [hj, show 1 < k by omega]
          have hpm := hp 1 c1.2.2.1 c1.2.2.2
          rw [U0, U1, sub_zero, j11]
          obtain ⟨q, hq, hql⟩ := sub_route 0 hl (Nat.zero_le (p 1))
            (show p 1 < l.length by omega) start (ends 1 c1).1
          refine le_Xp hμ0 hMa hq (hql.le.trans ?_) ?_
          · change ∑ r ∈ Finset.Ico 0 (p 1), δ r ≤ _
            rw [← Finset.range_eq_Ico]
            exact hTlo 1 c1
          · have h2 := (hTdist 1 c1).1
            have h3 := (hgd (Pt 1) x).trans (dist_triangle (Pt 1) (v 0) x)
            rw [gx, sub_zero, dist_comm (v 0) x, dist_comm (Pt 1) (v 0)] at h3
            have h4 := JW' 1
            unfold far
            rw [j00, sub_zero]
            linarith
        · have hk' : k = 1 := by omega
          have U1 : U (0 + 1) = S m := by simp [hU, hk']
          have j11 : j (0 + 1) = 0 := by simp [hj, hk']
          have stop : v m ∈ Ends E V x e a W k (0 + 1) (j (0 + 1)) := by
            rw [j11]
            refine ⟨hmemV m le_rfl, Or.inr ⟨⟨Or.inr (by omega), rfl⟩, ?_⟩⟩
            rw [show 0 + 1 = k by omega, hvm]
            exact hum
          obtain ⟨q, hq, hql⟩ := sub_route 0 hl (Nat.zero_le m) hml start stop
          rw [U0, U1, sub_zero]
          refine le_Xp hμ0 hMa hq (hql.le.trans ?_) ?_
          · change ∑ r ∈ Finset.Ico 0 m, δ r ≤ _
            rw [← Finset.range_eq_Ico]
          · have h2 : far W a (j 0) (j (0 + 1)) ≤ 0 := by
              unfold far
              rw [j00, j11]
              simp only [sub_self, Int.cast_zero, abs_zero]
              linarith
            exact h2.trans (hS0 _)
      · have hi1 : 1 ≤ i := by omega
        have ci := hcr i hi1 hik
        have Ui : U i = T i := by simp [hU, hi0, hik]
        have ji : j i = J i := by simp [hj, hi1, hik]
        by_cases hlast' : i + 1 < k
        · have ci' := hcr (i + 1) (by omega) hlast'
          have Ui' : U (i + 1) = T (i + 1) := by simp [hU, hlast']
          have ji' : j (i + 1) = J (i + 1) := by simp [hj, hlast']
          rw [Ui, Ui', ji, ji']
          exact (mid i (i + 1) rfl ci ci').1
        · have hik' : i + 1 = k := by omega
          have Ui' : U (i + 1) = S m := by simp [hU, hik', show k ≠ 0 by omega]
          have ji' : j (i + 1) = 0 := by simp [hj, hik']
          have hpm := hp i ci.2.2.1 ci.2.2.2
          have stop : v m ∈ Ends E V x e a W k (i + 1) (j (i + 1)) := by
            rw [ji']
            refine ⟨hmemV m le_rfl, Or.inr ⟨⟨Or.inr hik', rfl⟩, ?_⟩⟩
            rw [hik', hvm]
            exact hum
          obtain ⟨q, hq, hql⟩ := sub_route 0 hl (show p i + 1 ≤ m by omega) hml
            (ji ▸ (ends i ci).2) stop
          rw [Ui, Ui']
          refine le_Xp hμ0 hMa hq (hql.le.trans ?_) ?_
          · change ∑ r ∈ Finset.Ico (p i + 1) m, δ r ≤ _
            rw [hIco _ _ (by omega)]
            have := hThi i ci
            linarith
          · have h2 := (hTdist i ci).2
            have h3 := (hgd (Pt i) y).trans (dist_triangle (Pt i) (v m) y)
            rw [gy, sub_zero, dist_comm (v m) y] at h3
            have h4 := JW' i
            unfold far
            rw [ji, ji', zero_sub, Int.cast_neg, abs_neg]
            linarith
    have cuts : ∀ i, 1 ≤ i → i < k → CutVertex x e a W l i (j i) := by
      intro i hi1 hik
      have c := hcr i hi1 hik
      have ji : j i = J i := by simp [hj, hi1, hik]
      have hpm := hp i c.2.2.1 c.2.2.2
      refine ⟨p i, by omega, hbef i c.2.2.1 c.2.2.2, hpge i c.2.2.1 c.2.2.2, ?_⟩
      change |g (v (p i + 1))| ≤ (|(j i : ℝ)| + 1 / 2) * W + δ (p i)
      rw [ji]
      have h1 : |g (Pt i)| ≤ |(J i : ℝ)| * W + W / 2 := by
        have h2 := abs_sub_abs_le_abs_sub (g (Pt i)) ((J i : ℝ) * W)
        rw [abs_mul, abs_of_pos hW] at h2
        linarith [JW i]
      have h3 : dist (Pt i) (v (p i + 1)) ≤ δ (p i) := by
        rw [(hPd i c).2]
        exact mul_le_of_le_one_left (hδ0 _) (by linarith [ht0 i c.2.2.1 c.2.2.2])
      have h4 := abs_sub_abs_le_abs_sub (g (v (p i + 1))) (g (Pt i))
      have h5 := (hgd (v (p i + 1)) (Pt i)).trans ((dist_comm _ _).le.trans h3)
      linarith
    refine finish j (by simp [hj]) (by simp [hj]) 0 h9 ?_ (fun _ _ => cuts)
    have hsum := Finset.sum_le_sum piece
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_div, Finset.sum_range_sub U] at hsum
    have Uk : U k = S m := by simp [hU, show k ≠ 0 by omega]
    have U0 : U 0 = 0 := by simp [hU]
    rw [Uk, U0, sub_zero] at hsum
    linarith
  · have hbad : a / 2 ≤ d0 + d1 := by
      rcases not_and_or.1 hgood with h | h
      · have := not_lt.1 h
        linarith
      · have := not_lt.1 h
        linarith
    have payfree : ∀ (N : ℕ) (A : ℝ), (N : ℝ) * a ≤ A → A ≤ d0 + d1 + 4 * a →
        (N : ℝ) * (B * a) ≤ 9 * B * (d0 + d1) := by
      intro N A h2 h3
      have h4 : (N : ℝ) * a ≤ 9 * (d0 + d1) := by linarith
      have h5 := mul_le_mul_of_nonneg_left h4 hB0
      linarith
    by_cases hne : ∃ i, Cr i
    swap
    · -- no cut is crossed: all pieces are free
      have hk2 : (k : ℝ) * a ≤ d0 + d1 + 4 * a := by
        by_contra hcon
        rw [not_le] at hcon
        obtain ⟨i, hi1, hi2⟩ : ∃ i : ℕ, d0 / a + 1 ≤ i ∧ (i : ℝ) < d0 / a + 2 := by
          refine ⟨⌈d0 / a + 1⌉₊, Nat.le_ceil _, ?_⟩
          have := Nat.ceil_lt_add_one (show 0 ≤ d0 / a + 1 by positivity)
          linarith
        have e1 : d0 / a * a = d0 := div_mul_cancel₀ _ ha.ne'
        have c1 := mul_le_mul_of_nonneg_right hi1 ha.le
        have c2 := mul_lt_mul_of_pos_right hi2 ha
        rw [add_mul, e1] at c1 c2
        refine hne ⟨i, ?_, ?_, by linarith, by linarith⟩
        · have : (1 : ℝ) ≤ i := le_trans (le_add_of_nonneg_left (div_nonneg hd00 ha.le)) hi1
          exact_mod_cast this
        · have : (i : ℝ) * a < k * a := by linarith
          exact_mod_cast lt_of_mul_lt_mul_right this ha.le
      refine finish (fun _ => 0) rfl rfl (9 * B * (d0 + d1)) (by
        have : 0 ≤ d0 + d1 := add_nonneg hd00 hd11
        linarith) ?_ (fun h1 h2 => absurd ⟨h1, h2⟩ hgood)
      have piece : ∀ i ∈ Finset.range k, a ≤ Xp E V x e a W μ B k n i 0 0 + B * a := by
        intro i _
        have h2 := Xp_ge (E := E) (V := V) (x := x) (e := e) (a := a) (W := W) (μ := μ) (B := B)
          (k := k) (n := n) (i := i) (j := 0) (j' := 0) hμ0 hB0 ha.le
        have h3 : far W a 0 0 ≤ 0 := by
          unfold far
          simp only [sub_self, Int.cast_zero, abs_zero]
          linarith
        rwa [max_eq_right h3, zero_div, add_zero] at h2
      have hsum := Finset.sum_le_sum piece
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, nsmul_eq_mul] at hsum
      have h4 := payfree k _ le_rfl hk2
      have h5 : 0 ≤ S m / μ := div_nonneg (hS0 _) hμ0.le
      linarith
    obtain ⟨i0, hi0⟩ := hne
    obtain ⟨i1, ci1, hmin⟩ : ∃ i1, Cr i1 ∧ ∀ i, Cr i → i1 ≤ i :=
      ⟨Nat.find ⟨i0, hi0⟩, Nat.find_spec ⟨i0, hi0⟩, fun i hi => Nat.find_min' _ hi⟩
    set i2 := Nat.findGreatest Cr k with hi2
    have ci2 : Cr i2 := Nat.findGreatest_spec (P := Cr) hi0.2.1.le hi0
    have hmax : ∀ i, Cr i → i ≤ i2 := fun i hi => Nat.le_findGreatest hi.2.1.le hi
    have h12 : i1 ≤ i2 := hmin _ ci2
    have hbetween : ∀ i, i1 ≤ i → i ≤ i2 → Cr i := by
      intro i h1' h2'
      have c1 : (i1 : ℝ) ≤ i := by exact_mod_cast h1'
      have c2 : (i : ℝ) ≤ i2 := by exact_mod_cast h2'
      have c3 := mul_le_mul_of_nonneg_right c1 ha.le
      have c4 := mul_le_mul_of_nonneg_right c2 ha.le
      exact ⟨ci1.1.trans h1', h2'.trans_lt ci2.2.1, ci1.2.2.1.trans_le c3, c4.trans ci2.2.2.2⟩
    have hi2k : i2 < k := ci2.2.1
    have hi11 : 1 ≤ i1 := ci1.1
    set j : ℕ → ℤ := fun i => if i < i1 then 0 else if i < k then J (min i i2) else 0 with hj
    have jin : ∀ i, i1 ≤ i → i ≤ i2 → j i = J i := by
      intro i h1' h2'
      simp only [hj, if_neg (not_lt.2 h1'), if_pos (h2'.trans_lt hi2k), min_eq_left h2']
    -- the number of free pieces
    have count : (((i1 + (k - i2) : ℕ)) : ℝ) * a ≤ d0 + d1 + 4 * a := by
      have c1 : (i1 : ℝ) * a ≤ d0 + 2 * a := by
        by_contra hcon
        rw [not_le] at hcon
        have h3 : 2 ≤ i1 := by
          by_contra h4
          have : (i1 : ℝ) ≤ 1 := by exact_mod_cast (show i1 ≤ 1 by omega)
          have := mul_le_mul_of_nonneg_right this ha.le
          linarith
        have h5 : ((i1 - 1 : ℕ) : ℝ) = (i1 : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have h6 : Cr (i1 - 1) := by
          refine ⟨by omega, by omega, ?_, ?_⟩
          · rw [h5, sub_mul, one_mul]
            linarith
          · rw [h5, sub_mul, one_mul]
            have := ci1.2.2.2
            linarith
        have := hmin _ h6
        omega
      have c2 : ((k - i2 : ℕ) : ℝ) * a ≤ d1 + 2 * a := by
        rw [Nat.cast_sub hi2k.le, sub_mul]
        by_contra hcon
        rw [not_le] at hcon
        have h3 : i2 + 1 < k := by
          by_contra h4
          have : (k : ℝ) ≤ i2 + 1 := by exact_mod_cast (show k ≤ i2 + 1 by omega)
          have := mul_le_mul_of_nonneg_right this ha.le
          linarith
        have h6 : Cr (i2 + 1) := by
          refine ⟨by omega, h3, ?_, ?_⟩
          · push_cast
            have := ci2.2.2.1
            linarith
          · push_cast
            linarith
        have := hmax _ h6
        omega
      rw [Nat.cast_add, add_mul]
      linarith
    set F : Finset ℕ := Finset.range k \ Finset.Ico i1 i2 with hF
    have hsubI : Finset.Ico i1 i2 ⊆ Finset.range k := fun i hi => by
      rw [Finset.mem_range]
      exact (Finset.mem_Ico.1 hi).2.trans hi2k
    have hFcard : F.card ≤ i1 + (k - i2) := by
      rw [hF, Finset.card_sdiff_of_subset hsubI, Finset.card_range, Nat.card_Ico]
      omega
    set fr : ℕ → ℝ := fun i => max (far W a (j i) (j (i + 1))) 0 with hfr
    have hfr0 : ∀ i, 0 ≤ fr i := fun i => le_max_right _ _
    -- the forced lengths of the free pieces
    have h1F : i1 - 1 ∈ F := by
      rw [hF, Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]
      exact ⟨by omega, by omega⟩
    have hkF : k - 1 ∈ F := by
      rw [hF, Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]
      exact ⟨by omega, by omega⟩
    have hne1k : i1 - 1 ≠ k - 1 := by omega
    have fzero : ∀ i ∈ F, i ≠ i1 - 1 → i ≠ k - 1 → fr i = 0 := by
      intro i hi n1 n2
      rw [hF, Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico] at hi
      have same : j i = j (i + 1) := by
        simp only [hj]
        rcases lt_or_ge i i1 with h | h
        · rw [if_pos h, if_pos (show i + 1 < i1 by omega)]
        · have h' : i2 ≤ i := by omega
          rw [if_neg (not_lt.2 h), if_neg (show ¬ i + 1 < i1 by omega), if_pos hi.1,
            if_pos (show i + 1 < k by omega), min_eq_right h', min_eq_right (by omega)]
      simp only [hfr, same]
      refine max_eq_right ?_
      unfold far
      simp only [sub_self, Int.cast_zero, abs_zero]
      linarith
    have f1 : fr (i1 - 1) ≤ T i1 + d0 := by
      have e1 : j (i1 - 1) = 0 := by simp only [hj, if_pos (show i1 - 1 < i1 by omega)]
      have e2 : i1 - 1 + 1 = i1 := by omega
      simp only [hfr, e2, e1, jin i1 le_rfl h12]
      have hT0 : 0 ≤ T i1 := (hS0 _).trans (hTlo i1 ci1)
      refine max_le ?_ (add_nonneg hT0 hd00)
      have h2 := (hTdist i1 ci1).1
      have h3 := (hgd (Pt i1) x).trans (dist_triangle (Pt i1) (v 0) x)
      rw [gx, sub_zero, dist_comm (v 0) x, dist_comm (Pt i1) (v 0)] at h3
      have h4 := JW' i1
      unfold far
      rw [sub_zero]
      linarith
    have f2 : fr (k - 1) ≤ S m - T i2 + d1 := by
      have e2 : k - 1 + 1 = k := by omega
      have hge : 0 ≤ S m - T i2 + d1 := by
        have h3 := (hTdist i2 ci2).2
        have : 0 ≤ S m - T i2 := dist_nonneg.trans h3
        linarith
      have jk0 : j k = 0 := by
        simp only [hj, if_neg (show ¬ k < i1 by omega), if_neg (lt_irrefl k)]
      simp only [hfr, e2, jk0]
      refine max_le ?_ hge
      rcases lt_or_ge (k - 1) i1 with h | h
      · have e1 : j (k - 1) = 0 := by simp only [hj, if_pos h]
        unfold far
        rw [e1]
        simp only [sub_self, Int.cast_zero, abs_zero]
        linarith
      · have e1 : j (k - 1) = J i2 := by
          simp only [hj, if_neg (not_lt.2 h), if_pos (show k - 1 < k by omega),
            min_eq_right (show i2 ≤ k - 1 by omega)]
        have h2 := (hTdist i2 ci2).2
        have h3 := (hgd (Pt i2) y).trans (dist_triangle (Pt i2) (v m) y)
        rw [gy, sub_zero, dist_comm (v m) y] at h3
        have h4 := JW' i2
        unfold far
        rw [e1, zero_sub, Int.cast_neg, abs_neg]
        linarith
    have hfrsum : ∑ i ∈ F, fr i ≤ T i1 + d0 + (S m - T i2 + d1) := by
      have hsub : {i1 - 1, k - 1} ⊆ F := by
        intro i hi
        rcases Finset.mem_insert.1 hi with rfl | h
        · exact h1F
        · rw [Finset.mem_singleton.1 h]
          exact hkF
      rw [← Finset.sum_subset hsub fun i hi hni => ?_, Finset.sum_pair hne1k]
      · exact add_le_add f1 f2
      · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
        exact fzero i hi hni.1 hni.2
    -- the active pieces
    have act : ∀ i ∈ Finset.Ico i1 i2,
        a - (T (i + 1) - T i) / μ ≤ Xp E V x e a W μ B k n i (j i) (j (i + 1)) := by
      intro i hi
      obtain ⟨h1', h2'⟩ := Finset.mem_Ico.1 hi
      rw [jin i h1' h2'.le, jin (i + 1) (by omega) (by omega)]
      exact (mid i (i + 1) rfl (hbetween i h1' h2'.le) (hbetween (i + 1) (by omega)
        (by omega))).1
    have free : ∀ i ∈ F,
        a ≤ Xp E V x e a W μ B k n i (j i) (j (i + 1)) + B * a + fr i / μ := fun i _ =>
      Xp_ge hμ0 hB0 ha.le
    have s1 := Finset.sum_le_sum act
    have s2 := Finset.sum_le_sum free
    have tele : ∑ i ∈ Finset.Ico i1 i2, (T (i + 1) - T i) = T i2 - T i1 := by
      rw [Finset.sum_Ico_eq_sum_range]
      have := Finset.sum_range_sub (fun q => T (i1 + q)) (i2 - i1)
      simp only [Nat.add_sub_cancel' h12, add_zero] at this
      exact this
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      ← Finset.sum_div, tele] at s1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, ← Finset.sum_div] at s2
    have split : ∑ i ∈ F, Xp E V x e a W μ B k n i (j i) (j (i + 1))
        + ∑ i ∈ Finset.Ico i1 i2, Xp E V x e a W μ B k n i (j i) (j (i + 1))
        = ∑ i ∈ Finset.range k, Xp E V x e a W μ B k n i (j i) (j (i + 1)) :=
      Finset.sum_sdiff hsubI
    have hcards : F.card + (i2 - i1) = k := by
      have := Finset.card_sdiff_add_card_eq_card hsubI
      rwa [Nat.card_Ico, Finset.card_range] at this
    have hk' : (k : ℝ) * a = (F.card : ℝ) * a + ((i2 - i1 : ℕ) : ℝ) * a := by
      rw [← add_mul, ← Nat.cast_add, hcards]
    have hfree := payfree F.card _ (mul_le_mul_of_nonneg_right
      (show (F.card : ℝ) ≤ ((i1 + (k - i2) : ℕ) : ℝ) by exact_mod_cast hFcard) ha.le) count
    have hdiv := div_le_div_of_nonneg_right hfrsum hμ0.le
    have j0 : j 0 = 0 := by simp only [hj, if_pos (show 0 < i1 by omega)]
    have jk : j k = 0 := by
      simp only [hj, if_neg (show ¬ k < i1 by omega), if_neg (lt_irrefl k)]
    refine finish j j0 jk (9 * B * (d0 + d1) + (d0 + d1) / μ) ?_ ?_
      (fun h1 h2 => absurd ⟨h1, h2⟩ hgood)
    · have h3 : (d0 + d1) / μ ≤ d0 + d1 := div_le_self (add_nonneg hd00 hd11) hμ
      linarith
    have e2 : (T i1 + d0 + (S m - T i2 + d1)) / μ
        = S m / μ - (T i2 - T i1) / μ + (d0 + d1) / μ := by ring
    linarith

/-- `decompose_cuts` without the vertices. -/
lemma decompose (hE : IsNetworkRule E) {x e : ℂ} (he : ‖e‖ = 1) {a W μ B : ℝ} (ha : 0 < a)
    (hW : 0 < W) (hμ : 1 ≤ μ) (hB : 1 ≤ B) {k n : ℕ} (hk : 1 ≤ k) {l : List ℂ}
    (hl : Connects E V (nearest V x) (nearest V (cen x e a W k 0)) l) {d0 d1 : ℝ}
    (h0 : ∀ u ∈ nearest V x, dist x u ≤ d0)
    (h1 : ∀ u ∈ nearest V (cen x e a W k 0), dist (cen x e a W k 0) u ≤ d1) :
    ∃ j : ℕ → ℤ, j 0 = 0 ∧ j k = 0 ∧
      (k : ℝ) * a - pathLength l / μ
        ≤ (∑ i ∈ Finset.range k, Xp E V x e a W μ B k n i (j i) (j (i + 1)))
          + (9 * B + 1) * (d0 + d1) := by
  obtain ⟨j, j0, jk, h, -⟩ :=
    decompose_cuts (n := n) (W := W) hE he ha hW hμ hB hk hl h0 h1
  exact ⟨j, j0, jk, h⟩

end Ch2
end ProximityRoutesKPZ
