import GroupApproximation.SmoothCAT.CircleStar

/-!
# Good links have no short isometric circles

`goodLinksHaveNoCircles` (part M5, Lemma A of the written proof): neither a good link, with the matrix
`linkGram 0`, nor any link in it contains an isometric circle of length at most `2π`, if its graph has no
cycles with fewer than 7 edges.

Let `c` be such a circle, and `A` the set of all vertices in `W` whose coordinate is positive somewhere on
`c`. By the equation in `CircleStar` it is then positive on an interval of length at least `π`.

* `false_of_not_adj`: `A` does not contain two vertices that are not adjacent. Their intervals would be the
  two halves of `c`, and the two common end points would lie in one simplex, at distance `π`.
* `false_of_adj`: the elements of `A` are not pairwise adjacent, unless `A` is empty. Two points of `c` at
  distance `π/2` would lie in one simplex and have a common positive coordinate.
* `false_of_forall_right`: `A` is not empty. Otherwise `c` runs through the graph and gives a cycle with at
  most 6 edges.
-/

open Set Filter
open scoped Topology

namespace SmoothCAT

/-! ### Cycles in graphs -/

/-- Vertices `w 0, …, w n = w 0`, different apart from this, form a cycle. -/
theorem egirth_le_of_closed {V : Type*} {Γ : SimpleGraph V} {w : ℕ → V} {n : ℕ} (hn : 3 ≤ n)
    (adj : ∀ k, Γ.Adj (w k) (w (k + 1))) (closed : w n = w 0)
    (inj : ∀ i j, i < j → j < n → w i ≠ w j) : Γ.egirth ≤ n := by
  have path : ∀ k i, ∃ p : Γ.Walk (w i) (w (i + k)), p.length = k ∧
      (∀ v ∈ p.support, ∃ j, i ≤ j ∧ j ≤ i + k ∧ v = w j) ∧
      (∀ e ∈ p.edges, ∃ j, i ≤ j ∧ j < i + k ∧ e = s(w j, w (j + 1))) ∧
      ((∀ a b, i ≤ a → a < b → b ≤ i + k → w a ≠ w b) → p.support.Nodup) := by
    intro k
    induction k with
    | zero =>
      intro i
      exact ⟨(SimpleGraph.Walk.nil : Γ.Walk (w i) (w i)), rfl,
        fun _ hv => ⟨i, le_rfl, le_rfl, List.mem_singleton.1 hv⟩,
        fun _ he => absurd he List.not_mem_nil, fun _ => List.nodup_singleton _⟩
    | succ k ih =>
      intro i
      have ih' := ih (i + 1)
      have e : i + 1 + k = i + (k + 1) := by omega
      rw [e] at ih'
      obtain ⟨p, h1, h2, h3, h4⟩ := ih'
      refine ⟨SimpleGraph.Walk.cons (adj i) p, ?_, fun v hv => ?_, fun e he => ?_, fun hne => ?_⟩
      · rw [SimpleGraph.Walk.length_cons, h1]
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with hv | hv
        · exact ⟨i, le_rfl, by omega, hv⟩
        · obtain ⟨j, j1, j2, j3⟩ := h2 v hv
          exact ⟨j, by omega, j2, j3⟩
      · rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with he | he
        · exact ⟨i, le_rfl, by omega, he⟩
        · obtain ⟨j, j1, j2, j3⟩ := h3 e he
          exact ⟨j, by omega, j2, j3⟩
      · rw [SimpleGraph.Walk.support_cons, List.nodup_cons]
        refine ⟨fun hv => ?_, h4 fun a b ha hab hb => hne a b (Nat.le_of_succ_le ha) hab hb⟩
        obtain ⟨j, j1, j2, j3⟩ := h2 _ hv
        exact hne i j le_rfl (by omega) j2 j3
  have k := path (n - 1) 1
  have e : 1 + (n - 1) = n := by omega
  rw [e, closed] at k
  obtain ⟨p, h1, -, h3, h4⟩ := k
  have hp : p.IsPath := SimpleGraph.Walk.IsPath.mk' (h4 fun a b ha hab hb => by
    rcases Nat.lt_or_ge b n with q | q
    · exact inj a b hab q
    · have b' : b = n := le_antisymm hb q
      rw [b', closed]
      exact (inj 0 a ha (lt_of_lt_of_eq hab b')).symm)
  have hc : (SimpleGraph.Walk.cons (adj 0) p).IsCycle := by
    refine (SimpleGraph.Walk.cons_isCycle_iff p (adj 0)).2 ⟨hp, fun he => ?_⟩
    obtain ⟨j, j1, j2, j3⟩ := h3 _ he
    rcases Sym2.eq_iff.1 j3 with ⟨q, -⟩ | ⟨q1, q2⟩
    · exact inj 0 j (by omega) j2 q
    · rcases Nat.lt_or_ge 1 j with r | r
      · exact inj 1 j r j2 q2
      · have j' : j = 1 := le_antisymm r j1
        rw [j'] at q1
        exact inj 0 2 (by omega) (by omega) q1
  have len := SimpleGraph.egirth_le_length hc
  rw [SimpleGraph.Walk.length_cons, h1] at len
  have e' : n - 1 + 1 = n := by omega
  rwa [e'] at len

/-! ### Points of the graph -/

theorem eq_of_mul_self {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a = b * b) : a = b :=
  calc a = √(a * a) := (Real.sqrt_mul_self ha).symm
    _ = √(b * b) := by rw [h]
    _ = b := Real.sqrt_mul_self hb

theorem sqrt_three_pos : 0 < (√3 : ℝ)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by norm_num))

theorem sqrt_three_mul : (√3 : ℝ)⁻¹ * √3 = 1 := inv_mul_cancel₀ (Real.sqrt_pos.2 (by norm_num)).ne'

theorem sqrt_three_sq : (√3 : ℝ)⁻¹ * (√3)⁻¹ = 1 / 3 := by
  rw [← mul_inv, Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  norm_num

section Edge

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {L : Cx (V ⊕ W)} {Γ : SimpleGraph V}
  {G : Matrix (V ⊕ W) (V ⊕ W) ℝ}

/-- The form for vectors whose part in `V` is supported at the ends of an edge. -/
theorem IsGoodPair.leftForm_edge [Fintype V] (h : IsGoodPair Γ L G) {w w' : V} (n : w ≠ w')
    (e : {Sum.inl w, Sum.inl w'} ∈ L.faces) {x y : V ⊕ W → ℝ}
    (hx : ∀ v, v ≠ w → v ≠ w' → x (Sum.inl v) = 0) (hy : ∀ v, v ≠ w → v ≠ w' → y (Sum.inl v) = 0) :
    leftForm G x y = x (Sum.inl w) * y (Sum.inl w) +
      (x (Sum.inl w) * y (Sum.inl w') + x (Sum.inl w') * y (Sum.inl w)) / 2 +
        x (Sum.inl w') * y (Sum.inl w') := by
  obtain ⟨g1, g2, -⟩ := h.edge w w' n e
  obtain ⟨g3, g4, -⟩ := h.edge w' w (Ne.symm n) (pair_face_comm e)
  have out : ∀ F : V → ℝ, (∀ v, v ≠ w → v ≠ w' → F v = 0) → ∑ v, F v = F w + F w' := fun _ hF =>
    Fintype.sum_eq_add w w' n fun v hv => hF v hv.1 hv.2
  have row : ∀ v, ∑ v', x (Sum.inl v) * G (Sum.inl v) (Sum.inl v') * y (Sum.inl v') =
      x (Sum.inl v) * G (Sum.inl v) (Sum.inl w) * y (Sum.inl w) +
        x (Sum.inl v) * G (Sum.inl v) (Sum.inl w') * y (Sum.inl w') := fun v =>
    out (fun v' => x (Sum.inl v) * G (Sum.inl v) (Sum.inl v') * y (Sum.inl v')) fun v' h1 h2 => by
      refine (?_ : x (Sum.inl v) * G (Sum.inl v) (Sum.inl v') * y (Sum.inl v') = 0)
      rw [hy v' h1 h2, mul_zero]
  unfold leftForm
  simp only [row]
  refine (out (fun v => x (Sum.inl v) * G (Sum.inl v) (Sum.inl w) * y (Sum.inl w) +
    x (Sum.inl v) * G (Sum.inl v) (Sum.inl w') * y (Sum.inl w')) fun v h1 h2 => ?_).trans ?_
  · refine (?_ : x (Sum.inl v) * G (Sum.inl v) (Sum.inl w) * y (Sum.inl w) +
      x (Sum.inl v) * G (Sum.inl v) (Sum.inl w') * y (Sum.inl w') = 0)
    rw [hx v h1 h2]
    ring
  · simp only [g1, g2, g3, g4]
    ring

/-- The point at distance `s` from the vertex `w` on the edge from `w` to `w'`. -/
noncomputable def arc (w w' : V) (s : ℝ) : V ⊕ W → ℝ := fun a =>
  if a = Sum.inl w then Real.cos s - (√3)⁻¹ * Real.sin s
  else if a = Sum.inl w' then 2 * (√3)⁻¹ * Real.sin s else 0

theorem arc_left (w w' : V) (s : ℝ) :
    arc (W := W) w w' s (Sum.inl w) = Real.cos s - (√3)⁻¹ * Real.sin s := by
  unfold arc
  rw [if_pos rfl]

theorem arc_right {w w' : V} (n : w ≠ w') (s : ℝ) :
    arc (W := W) w w' s (Sum.inl w') = 2 * (√3)⁻¹ * Real.sin s := by
  unfold arc
  rw [if_neg (show (Sum.inl w' : V ⊕ W) ≠ Sum.inl w from fun e => n (Sum.inl.inj e).symm), if_pos rfl]

theorem arc_other {w w' : V} {a : V ⊕ W} (h1 : a ≠ Sum.inl w) (h2 : a ≠ Sum.inl w') (s : ℝ) :
    arc w w' s a = 0 := by
  unfold arc
  rw [if_neg h1, if_neg h2]

theorem continuous_arc (w w' : V) (a : V ⊕ W) : Continuous fun s => arc w w' s a := by
  unfold arc
  split_ifs <;> fun_prop

/-- Two vertices in `V` of the simplex of a point, and there are no others. -/
theorem IsGoodPair.other (h : IsGoodPair Γ L G) {s : Finset (V ⊕ W)} (hs : s ∈ L.faces)
    {x : V ⊕ W → ℝ} (hx : ∀ a, x a ≠ 0 → a ∈ s) {w w' : V} (n : w ≠ w') (h1 : Sum.inl w ∈ s)
    (h2 : Sum.inl w' ∈ s) (v : V) (n1 : v ≠ w) (n2 : v ≠ w') : x (Sum.inl v) = 0 := by
  by_contra k
  exact h.good.not_three hs h1 h2 (hx _ k) n (Ne.symm n1) (Ne.symm n2)

end Edge

section Vertex

variable {V W : Type*} [Fintype V] [Fintype W] {L : Cx (V ⊕ W)} {G : Matrix (V ⊕ W) (V ⊕ W) ℝ}

/-- The point `x` is the vertex `w`. -/
def AtVertex (x : Sph L G) (w : V) : Prop := ∀ a, a ≠ Sum.inl w → x.1 a = 0

theorem AtVertex.ne_zero {x : Sph L G} {w : V} (h : AtVertex x w) : x.1 (Sum.inl w) ≠ 0 := by
  obtain ⟨a, ha⟩ := x.exists_ne_zero
  by_cases e : a = Sum.inl w
  · rwa [e] at ha
  · exact absurd (h a e) ha

theorem AtVertex.unique {x : Sph L G} {w w' : V} (h : AtVertex x w) (h' : AtVertex x w') : w = w' := by
  by_contra n
  exact h.ne_zero (h' _ fun e => n (Sum.inl.inj e))

theorem AtVertex.self_mul {x : Sph L G} {w : V} (h : AtVertex x w) :
    x.1 (Sum.inl w) * G (Sum.inl w) (Sum.inl w) * x.1 (Sum.inl w) = 1 := by
  have e1 : ∀ a, a ≠ Sum.inl w → ∑ b, x.1 a * G a b * x.1 b = 0 := fun a ha =>
    Finset.sum_eq_zero fun _ _ => by rw [h a ha, zero_mul, zero_mul]
  have e2 : ∀ b, b ≠ Sum.inl w → x.1 (Sum.inl w) * G (Sum.inl w) b * x.1 b = 0 := fun b hb => by
    rw [h b hb, mul_zero]
  have k := x.gram_self
  unfold gramForm at k
  rwa [Fintype.sum_eq_single (Sum.inl w) e1, Fintype.sum_eq_single (Sum.inl w) e2] at k

theorem AtVertex.eq {x y : Sph L G} {w : V} (h : AtVertex x w) (h' : AtVertex y w) : x = y := by
  have a := h.self_mul
  have b := h'.self_mul
  have g : G (Sum.inl w) (Sum.inl w) ≠ 0 := fun e => by
    rw [e, mul_zero, zero_mul] at a
    exact zero_ne_one a
  have k : x.1 (Sum.inl w) * x.1 (Sum.inl w) = y.1 (Sum.inl w) * y.1 (Sum.inl w) :=
    mul_right_cancel₀ g (by linarith)
  refine Subtype.ext (funext fun v => ?_)
  by_cases e : v = Sum.inl w
  · rw [e]
    exact eq_of_mul_self (x.nonneg _) (y.nonneg _) k
  · rw [h v e, h' v e]

theorem AtVertex.eq_one {x : Sph L G} {w : V} (h : AtVertex x w)
    (g : G (Sum.inl w) (Sum.inl w) = 1) : x.1 (Sum.inl w) = 1 := by
  have a := h.self_mul
  rw [g, mul_one] at a
  exact eq_of_mul_self (x.nonneg _) zero_le_one (by rw [a, mul_one])

/-- A point of the graph that is not the vertex `w` has another vertex in its simplex. -/
theorem exists_other {y : Sph L G} (y0 : ∀ u, y.1 (Sum.inr u) = 0) {w : V} (hy : ¬ AtVertex y w) :
    ∃ w', w ≠ w' ∧ y.1 (Sum.inl w') ≠ 0 := by
  by_contra k
  refine hy fun a ha => ?_
  rcases a with v | u
  · exact by_contra fun q => k ⟨v, fun e => ha (by rw [e]), q⟩
  · exact y0 u

end Vertex

section Graph

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {L : Cx (V ⊕ W)}
  {Γ : SimpleGraph V} {G : Matrix (V ⊕ W) (V ⊕ W) ℝ}

/-- A point `y` of the graph in the open edge from `w` to `w'`, at distance `s` from the vertex `w`. -/
theorem IsGoodPair.eq_arc (h : IsGoodPair Γ L G) {y z : Sph L G} (hc : Sph.cell y z)
    (y0 : ∀ u, y.1 (Sum.inr u) = 0) {w w' : V} (n : w ≠ w') (yw : y.1 (Sum.inl w) ≠ 0)
    (yw' : y.1 (Sum.inl w') ≠ 0) (zv : AtVertex z w) (zw : z.1 (Sum.inl w) = 1) {s : ℝ}
    (s0 : 0 ≤ Real.sin s) (e : gramForm G y.1 z.1 = Real.cos s) : y.1 = arc w w' s := by
  obtain ⟨f, hf, f1, f2⟩ := hc
  have out := h.other hf f1 n (f1 _ yw) (f1 _ yw')
  have edge := pair_face hf (f1 _ yw) (f1 _ yw')
  have zout : ∀ v, v ≠ w → z.1 (Sum.inl v) = 0 := fun _ hv => zv _ fun q => hv (Sum.inl.inj q)
  have sum0 : ∀ x : V ⊕ W → ℝ, ∑ u, y.1 (Sum.inr u) * x (Sum.inr u) = 0 := fun _ =>
    Finset.sum_eq_zero fun u _ => by rw [y0 u, zero_mul]
  have k1 := h.gramForm_eq hf f1 f2
  rw [sum0 z.1, h.leftForm_edge (x := y.1) (y := z.1) n edge out (fun v h1 _ => zout v h1), zw,
    zout w' (Ne.symm n), e] at k1
  have k2 := h.gramForm_eq hf f1 f1
  rw [sum0 y.1, h.leftForm_edge (x := y.1) (y := y.1) n edge out out, y.gram_self] at k2
  obtain ⟨p, hp⟩ : ∃ p, p = y.1 (Sum.inl w) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = y.1 (Sum.inl w') := ⟨_, rfl⟩
  rw [← hp, ← hq] at k1 k2
  have p1 : p = Real.cos s - q / 2 := by linarith
  have sq : q * q = 2 * (√3)⁻¹ * Real.sin s * (2 * (√3)⁻¹ * Real.sin s) := by
    have r1 : 2 * (√3)⁻¹ * Real.sin s * (2 * (√3)⁻¹ * Real.sin s) =
        4 * ((√3)⁻¹ * (√3)⁻¹) * Real.sin s ^ 2 := by ring
    rw [r1, sqrt_three_sq, Real.sin_sq]
    rw [p1] at k2
    linarith
  have q1 : q = 2 * (√3)⁻¹ * Real.sin s := by
    refine eq_of_mul_self ?_ (mul_nonneg (mul_nonneg zero_le_two sqrt_three_pos.le) s0) sq
    rw [hq]
    exact y.nonneg _
  funext a
  by_cases a1 : a = Sum.inl w
  · rw [a1, arc_left, ← hp, p1, q1]
    ring
  by_cases a2 : a = Sum.inl w'
  · rw [a2, arc_right n, ← hq, q1]
  rw [arc_other a1 a2]
  rcases a with v | u
  · exact out v (fun e => a1 (by rw [e])) fun e => a2 (by rw [e])
  · exact y0 u

/-- A point in a simplex with the vertex `w`, but without `w` in its own simplex, is at distance at least
`π/3` from `w`. -/
theorem IsGoodPair.gramForm_le_half (h : IsGoodPair Γ L G) {y z : Sph L G} (hc : Sph.cell y z) {w : V}
    (zv : AtVertex z w) (zw : z.1 (Sum.inl w) = 1) (yw : y.1 (Sum.inl w) = 0) :
    gramForm G y.1 z.1 ≤ 1 / 2 := by
  obtain ⟨f, hf, f1, f2⟩ := hc
  have zout : ∀ v, v ≠ w → z.1 (Sum.inl v) = 0 := fun _ hv => zv _ fun q => hv (Sum.inl.inj q)
  have k1 := h.gramForm_eq hf f1 f2
  have sum0 : ∑ u, y.1 (Sum.inr u) * z.1 (Sum.inr u) = 0 :=
    Finset.sum_eq_zero fun _ _ => by rw [zv _ Sum.inr_ne_inl, mul_zero]
  have wf : Sum.inl w ∈ f := f2 _ zv.ne_zero
  rw [sum0, add_zero] at k1
  by_cases q : ∃ w', w ≠ w' ∧ y.1 (Sum.inl w') ≠ 0
  · obtain ⟨w', n, hw'⟩ := q
    have out := h.other hf f1 n wf (f1 _ hw')
    have edge := pair_face hf wf (f1 _ hw')
    rw [h.leftForm_edge (x := y.1) (y := z.1) n edge out (fun v h1 _ => zout v h1), zw,
      zout w' (Ne.symm n), yw] at k1
    have k2 := h.gramForm_eq hf f1 f1
    rw [h.leftForm_edge (x := y.1) (y := y.1) n edge out out, y.gram_self, yw] at k2
    have p : 0 ≤ ∑ u, y.1 (Sum.inr u) * y.1 (Sum.inr u) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have r : y.1 (Sum.inl w') ^ 2 ≤ 1 := by linarith
    have r' := (abs_le.1 ((sq_le_one_iff_abs_le_one _).1 r)).2
    linarith
  · have y0 : ∀ v, y.1 (Sum.inl v) = 0 := by
      intro v
      by_cases e : w = v
      · rw [← e]
        exact yw
      · exact by_contra fun k => q ⟨v, e, k⟩
    have k3 : leftForm G y.1 z.1 = 0 := by
      unfold leftForm
      exact Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun _ _ => by
        rw [y0 v, zero_mul, zero_mul]
    rw [k1, k3]
    norm_num

end Graph

/-! ### A circle in the graph -/

section Circle

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {L : Cx (V ⊕ W)}
  {Γ : SimpleGraph V} {G : Matrix (V ⊕ W) (V ⊕ W) ℝ} [d : MetricSpace (Sph L G)] {c : ℝ → Sph L G}
  {l : ℝ}

/-- After a vertex the circle runs along an edge. -/
theorem IsGoodPair.leave (h : IsGoodPair Γ L G) (hd : IsLinkMetric L G d) (hl : 0 < l)
    (hc : IsCircle c l) (c0 : ∀ t u, (c t).1 (Sum.inr u) = 0) {t : ℝ} {w : V}
    (hv : AtVertex (c t) w) : ∃ w', w ≠ w' ∧ {Sum.inl w, Sum.inl w'} ∈ L.faces ∧
      ∀ s ∈ Icc 0 (min (Real.pi / 3) (l / 2)), (c (t + s)).1 = arc w w' s := by
  have pi3 : 0 < Real.pi / 3 := div_pos Real.pi_pos (by norm_num)
  obtain ⟨m, hm⟩ : ∃ m, m = min (Real.pi / 3) (l / 2) := ⟨_, rfl⟩
  have m0 : 0 < m := by
    rw [hm]
    exact lt_min pi3 (half_pos hl)
  have m1 : m ≤ Real.pi / 3 := by
    rw [hm]
    exact min_le_left _ _
  have m2 : m ≤ l / 2 := by
    rw [hm]
    exact min_le_right _ _
  rw [← hm]
  have notv : ∀ s ∈ Ioo 0 m, ¬ AtVertex (c (t + s)) w := fun s hs k =>
    hc.injective (s := t) (t := t + s) (by linarith [hs.1]) (by linarith [hs.2]) (hv.eq k)
  have g : G (Sum.inl w) (Sum.inl w) = 1 := by
    obtain ⟨s, h1, h2⟩ := (((tendsto_add_right t).eventually (h.near hd hl hc t)).and
      (eventually_Ioo m0)).exists
    obtain ⟨w', n, k⟩ := exists_other (c0 (t + s)) (notv s h2)
    obtain ⟨f, hf, f1⟩ := (c (t + s)).exists_face
    exact (h.edge w w' n (pair_face hf (f1 _ (h1.2.2.1 _ hv.ne_zero)) (f1 _ k))).1
  have zw := hv.eq_one g
  have H : ∀ y : Sph L G, Sph.cell y (c t) → Real.arccos (gramForm G y.1 (c t).1) < Real.pi / 3 →
      ∀ a, (c t).1 a ≠ 0 → y.1 a ≠ 0 := by
    intro y hy k a ha e
    have a' : a = Sum.inl w := by_contra fun q => ha (hv a q)
    rw [a'] at e
    have j := Real.arccos_le_arccos (h.gramForm_le_half hy hv zw e)
    rw [← Real.cos_pi_div_three, Real.arccos_cos pi3.le (by linarith [Real.pi_pos])] at j
    exact absurd k (not_lt.2 j)
  have pt : ∀ s ∈ Ioo 0 m, ∃ w', w ≠ w' ∧ {Sum.inl w, Sum.inl w'} ∈ L.faces ∧
      (c (t + s)).1 = arc w w' s := by
    intro s hs
    have a1 : |t + s - t| = s := by
      rw [add_sub_cancel_left]
      exact abs_of_pos hs.1
    have a2 := hc.iso (t + s) t (by rw [a1]; exact hs.2.le.trans m2)
    rw [a1] at a2
    have a3 : s < Real.pi / 3 := hs.2.trans_le m1
    obtain ⟨b1, b2⟩ := star_of h.isGram hd (by linarith [Real.pi_pos]) H
      (x := c (t + s)) (by rw [a2]; exact a3)
    have b3 := H _ b1 (by rw [← b2, a2]; exact a3) _ hv.ne_zero
    obtain ⟨w', n, b4⟩ := exists_other (c0 (t + s)) (notv s hs)
    have b5 : gramForm G (c (t + s)).1 (c t).1 = Real.cos s := by
      obtain ⟨f, hf, f1, f2⟩ := b1
      rw [← h.isGram.cos_arccos hf f1 f2 (Sph.gram_self _) (Sph.gram_self _), ← b2, a2]
    obtain ⟨f, hf, f1⟩ := (c (t + s)).exists_face
    exact ⟨w', n, pair_face hf (f1 _ b3) (f1 _ b4), h.eq_arc b1 (c0 _) n b3 b4 hv zw
      (Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [Real.pi_pos])).le b5⟩
  have hm2 : m / 2 ∈ Ioo 0 m := ⟨half_pos m0, half_lt_self m0⟩
  obtain ⟨w', n, edge, val⟩ := pt _ hm2
  refine ⟨w', n, edge, ?_⟩
  have sinpos : ∀ s ∈ Ioo 0 m, 0 < 2 * (√3)⁻¹ * Real.sin s := fun _ hs =>
    mul_pos (mul_pos two_pos sqrt_three_pos)
      (Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos]))
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ,
      F = fun s => (c (t + s)).1 (Sum.inl w') / (2 * (√3)⁻¹ * Real.sin s) := ⟨_, rfl⟩
  have Fv : ∀ s, F s = (c (t + s)).1 (Sum.inl w') / (2 * (√3)⁻¹ * Real.sin s) := fun s => congrFun hF s
  have Fc : ContinuousOn F (Ioo 0 m) := by
    rw [hF]
    refine ContinuousOn.div ?_ (by fun_prop) fun s hs => (sinpos s hs).ne'
    exact (continuous_shift (h.continuous_coord hd hl hc (Sum.inl w')) t).continuousOn
  have two : ∀ s ∈ Ioo 0 m, (F s = 0 ∨ F s = 1) ∧ (F s ≠ 0 → (c (t + s)).1 = arc w w' s) := by
    intro s hs
    obtain ⟨v, -, -, k⟩ := pt s hs
    by_cases e : v = w'
    · rw [e] at k
      refine ⟨Or.inr ?_, fun _ => k⟩
      rw [Fv, k, arc_right n]
      exact div_self (sinpos s hs).ne'
    · have z0 : arc (W := W) w v s (Sum.inl w') = 0 :=
        arc_other (fun q => n (Sum.inl.inj q).symm) (fun q => e (Sum.inl.inj q).symm) s
      have z : F s = 0 := by rw [Fv, k, z0, zero_div]
      exact ⟨Or.inl z, fun q => absurd z q⟩
  have F1 : F (m / 2) = 1 := by
    rw [Fv, val, arc_right n]
    exact div_self (sinpos _ hm2).ne'
  have inner : ∀ s ∈ Ioo 0 m, (c (t + s)).1 = arc w w' s := by
    intro s hs
    refine (two s hs).2 fun z => ?_
    obtain ⟨r, hr, e⟩ := isPreconnected_Ioo.intermediate_value hs hm2 Fc
      (show (1 / 2 : ℝ) ∈ Icc (F s) (F (m / 2)) by rw [z, F1]; exact ⟨by norm_num, by norm_num⟩)
    rcases (two r hr).1 with q | q <;> rw [q] at e <;> norm_num at e
  intro s hs
  funext a
  have cl : IsClosed {s : ℝ | (c (t + s)).1 a = arc w w' s a} :=
    isClosed_eq (continuous_shift (h.continuous_coord hd hl hc a) t) (continuous_arc w w' a)
  have sub : closure (Ioo 0 m) ⊆ {s : ℝ | (c (t + s)).1 a = arc w w' s a} :=
    closure_minimal (fun r hr => congrFun (inner r hr) a) cl
  rw [closure_Ioo m0.ne] at sub
  exact sub hs

/-- A circle in the graph passes through a vertex. -/
theorem IsGoodPair.exists_atVertex (h : IsGoodPair Γ L G) (hd : IsLinkMetric L G d) (hl : 0 < l)
    (hc : IsCircle c l) (c0 : ∀ t u, (c t).1 (Sum.inr u) = 0) : ∃ t w, AtVertex (c t) w := by
  by_contra no
  have ex : ∀ t, ∃ w w', w ≠ w' ∧ (c t).1 (Sum.inl w) ≠ 0 ∧ (c t).1 (Sum.inl w') ≠ 0 := by
    intro t
    obtain ⟨a, ha⟩ := (c t).exists_ne_zero
    rcases a with w | u
    · obtain ⟨w', n, k⟩ := exists_other (c0 t) fun q => no ⟨t, w, q⟩
      exact ⟨w, w', n, ha, k⟩
    · exact absurd (c0 t u) ha
  obtain ⟨w, w', n, k1, k2⟩ := ex 0
  have cont := h.continuous_coord hd hl hc
  have op : IsOpen {t | (c t).1 (Sum.inl w) ≠ 0 ∧ (c t).1 (Sum.inl w') ≠ 0} :=
    (isOpen_ne_fun (cont _) continuous_const).inter (isOpen_ne_fun (cont _) continuous_const)
  have cl : IsClosed {t | (c t).1 (Sum.inl w) ≠ 0 ∧ (c t).1 (Sum.inl w') ≠ 0} := by
    refine isClosed_of_closure_subset fun t ht => ?_
    obtain ⟨x, y, nxy, x1, y1⟩ := ex t
    obtain ⟨s, ⟨s1, s2⟩, s3⟩ :=
      ((mem_closure_iff_frequently.1 ht).and_eventually (h.near hd hl hc t)).exists
    obtain ⟨f, hf, f1⟩ := (c s).exists_face
    have x2 := f1 _ (s3.2.2.1 _ x1)
    have y2 := f1 _ (s3.2.2.1 _ y1)
    have key : ∀ v, (c s).1 (Sum.inl v) ≠ 0 → (c t).1 (Sum.inl v) ≠ 0 := by
      intro v hv
      by_cases e1 : v = x
      · rwa [e1]
      by_cases e2 : v = y
      · rwa [e2]
      exact absurd (h.other hf f1 nxy x2 y2 v e1 e2) hv
    exact ⟨key w s1, key w' s2⟩
  have all := IsClopen.eq_univ ⟨cl, op⟩ ⟨0, k1, k2⟩
  have on : ∀ t, (c t).1 (Sum.inl w) ≠ 0 ∧ (c t).1 (Sum.inl w') ≠ 0 := fun t => by
    have q : t ∈ {t | (c t).1 (Sum.inl w) ≠ 0 ∧ (c t).1 (Sum.inl w') ≠ 0} := by
      rw [all]
      exact mem_univ t
    exact q
  have val : ∀ t, gramForm G (c t).1 (Pi.single (Sum.inl w) 1) =
      (c t).1 (Sum.inl w) + (c t).1 (Sum.inl w') / 2 := by
    intro t
    obtain ⟨f, hf, f1⟩ := (c t).exists_face
    have a1 := f1 _ (on t).1
    have a2 := f1 _ (on t).2
    have e0 : ∀ b, b ≠ Sum.inl w → (Pi.single (Sum.inl w) 1 : V ⊕ W → ℝ) b = 0 := fun _ hb =>
      Pi.single_eq_of_ne hb 1
    have supp : ∀ b, (Pi.single (Sum.inl w) 1 : V ⊕ W → ℝ) b ≠ 0 → b ∈ f := by
      intro b hb
      by_cases q : b = Sum.inl w
      · rw [q]
        exact a1
      · exact absurd (e0 b q) hb
    have sum0 : ∑ u, (c t).1 (Sum.inr u) * (Pi.single (Sum.inl w) 1 : V ⊕ W → ℝ) (Sum.inr u) = 0 :=
      Finset.sum_eq_zero fun u _ => by rw [c0 t u, zero_mul]
    rw [h.gramForm_eq hf f1 supp, sum0, h.leftForm_edge (x := (c t).1)
      (y := (Pi.single (Sum.inl w) 1 : V ⊕ W → ℝ)) n (pair_face hf a1 a2) (h.other hf f1 n a1 a2)
      (fun _ h1 _ => e0 _ fun q => h1 (Sum.inl.inj q)), Pi.single_eq_same,
      e0 (Sum.inl w') fun q => n (Sum.inl.inj q).symm]
    ring
  have fn : (fun t => gramForm G (c t).1 (Pi.single (Sum.inl w) 1)) =
      fun t => (c t).1 (Sum.inl w) + (c t).1 (Sum.inl w') / 2 := funext val
  refine not_forall_pos_of_periodic (f := fun t => (c t).1 (Sum.inl w) + (c t).1 (Sum.inl w') / 2) hl
    ((cont _).add ((cont _).div_const 2)) (fun t => ?_) (fun t => ?_) fun t => ?_
  · refine (?_ : (c (t + l)).1 (Sum.inl w) + (c (t + l)).1 (Sum.inl w') / 2 =
      (c t).1 (Sum.inl w) + (c t).1 (Sum.inl w') / 2)
    rw [hc.per]
  · have p1 : 0 < (c t).1 (Sum.inl w) := lt_of_le_of_ne ((c t).nonneg _) (Ne.symm (on t).1)
    have p2 := (c t).nonneg (Sum.inl w')
    refine (?_ : 0 < (c t).1 (Sum.inl w) + (c t).1 (Sum.inl w') / 2)
    linarith
  · rw [← fn]
    exact h.equation hd hl hc (on t).1

/-- A circle in the graph is not shorter than two edges. -/
theorem IsGoodPair.false_of_short (h : IsGoodPair Γ L G) (hd : IsLinkMetric L G d) (hl : 0 < l)
    (hc : IsCircle c l) (c0 : ∀ t u, (c t).1 (Sum.inr u) = 0) {t : ℝ} {w0 : V}
    (hv : AtVertex (c t) w0) (small : l / 2 < Real.pi / 3) : False := by
  obtain ⟨w1, n1, -, f1⟩ := h.leave hd hl hc c0 hv
  have hv' : AtVertex ((fun s => c (-s)) (-t)) w0 := by
    refine (?_ : AtVertex (c (- -t)) w0)
    rw [neg_neg]
    exact hv
  obtain ⟨w2, -, -, f2⟩ := h.leave hd hl hc.reverse (fun s u => c0 (-s) u) (t := -t) hv'
  rw [min_eq_right small.le] at f1 f2
  have f3 : ∀ s ∈ Icc 0 (l / 2), (c (t - s)).1 = arc w0 w2 s := by
    intro s hs
    have q : (c (-(-t + s))).1 = arc w0 w2 s := f2 s hs
    have back : -(-t + s) = t - s := by ring
    rwa [back] at q
  have a1 := f1 (l / 2) ⟨(half_pos hl).le, le_rfl⟩
  have a2 := f3 (l / 2) ⟨(half_pos hl).le, le_rfl⟩
  have per := hc.per (t - l / 2)
  have e : t - l / 2 + l = t + l / 2 := by ring
  rw [e] at per
  rw [per, a2] at a1
  have pos : 0 < 2 * (√3)⁻¹ * Real.sin (l / 2) := mul_pos (mul_pos two_pos sqrt_three_pos)
    (Real.sin_pos_of_pos_of_lt_pi (half_pos hl) (by linarith [Real.pi_pos]))
  have w12 : w1 = w2 := by
    by_contra q
    have k := congrFun a1 (Sum.inl w1)
    have z0 : arc (W := W) w0 w2 (l / 2) (Sum.inl w1) = 0 :=
      arc_other (fun r => n1 (Sum.inl.inj r).symm) (fun r => q (Sum.inl.inj r)) _
    rw [arc_right n1, z0] at k
    exact pos.ne k
  have b1 := f1 (l / 4) ⟨by linarith, by linarith⟩
  have b2 := f3 (l / 4) ⟨by linarith, by linarith⟩
  rw [← w12, ← b1] at b2
  exact hc.injective (s := t - l / 4) (t := t + l / 4) (by linarith) (by linarith) (Subtype.ext b2)

/-- A circle in the graph passes through vertices `w 0, w 1, …`, one after the other. -/
theorem IsGoodPair.exists_vertices (h : IsGoodPair Γ L G) (hd : IsLinkMetric L G d) (hl : 0 < l)
    (hc : IsCircle c l) (c0 : ∀ t u, (c t).1 (Sum.inr u) = 0) {t : ℝ} {w0 : V}
    (hv : AtVertex (c t) w0) (large : Real.pi / 3 ≤ l / 2) : ∃ w : ℕ → V,
      (∀ k : ℕ, AtVertex (c (t + k * (Real.pi / 3))) (w k)) ∧
        ∀ k : ℕ, w k ≠ w (k + 1) ∧ {Sum.inl (w k), Sum.inl (w (k + 1))} ∈ L.faces ∧
          ∀ r ∈ Icc 0 (Real.pi / 3), (c (t + k * (Real.pi / 3) + r)).1 = arc (w k) (w (k + 1)) r := by
  have pi3 : 0 < Real.pi / 3 := div_pos Real.pi_pos (by norm_num)
  have step : ∀ s w, AtVertex (c s) w → ∃ w', w ≠ w' ∧ {Sum.inl w, Sum.inl w'} ∈ L.faces ∧
      AtVertex (c (s + Real.pi / 3)) w' ∧
        ∀ r ∈ Icc 0 (Real.pi / 3), (c (s + r)).1 = arc w w' r := by
    intro s w hs
    obtain ⟨w', n, e, f⟩ := h.leave hd hl hc c0 hs
    rw [min_eq_left large] at f
    refine ⟨w', n, e, fun a ha => ?_, f⟩
    rw [f (Real.pi / 3) ⟨pi3.le, le_rfl⟩]
    by_cases q : a = Sum.inl w
    · rw [q, arc_left, Real.cos_pi_div_three, Real.sin_pi_div_three]
      have k := sqrt_three_mul
      linear_combination (-1 / 2) * k
    · exact arc_other q ha _
  have next : ∀ k : ℕ, t + ((k + 1 : ℕ) : ℝ) * (Real.pi / 3) = t + k * (Real.pi / 3) + Real.pi / 3 := by
    intro k
    push_cast
    ring
  have ex : ∀ k : ℕ, ∃ w, AtVertex (c (t + k * (Real.pi / 3))) w := by
    intro k
    induction k with
    | zero =>
      refine ⟨w0, ?_⟩
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact hv
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨w', -, -, hw', -⟩ := step _ w hw
      refine ⟨w', ?_⟩
      rw [next]
      exact hw'
  choose w hw using ex
  refine ⟨w, hw, fun k => ?_⟩
  obtain ⟨w', n, e, hw', f⟩ := step _ _ (hw k)
  have k1 := hw (k + 1)
  rw [next] at k1
  rw [k1.unique hw']
  exact ⟨n, e, f⟩

/-- **There is no circle of length at most `2π` in the graph.** -/
theorem IsGoodPair.false_of_forall_right (h : IsGoodPair Γ L G) (girth : 7 ≤ Γ.egirth)
    (hd : IsLinkMetric L G d) (hl : 0 < l) (hl' : l ≤ 2 * Real.pi) (hc : IsCircle c l)
    (c0 : ∀ t u, (c t).1 (Sum.inr u) = 0) : False := by
  have pi3 : 0 < Real.pi / 3 := div_pos Real.pi_pos (by norm_num)
  obtain ⟨t, w0, hv⟩ := h.exists_atVertex hd hl hc c0
  rcases lt_or_ge (l / 2) (Real.pi / 3) with small | large
  · exact h.false_of_short hd hl hc c0 hv small
  · obtain ⟨w, hw, link⟩ := h.exists_vertices hd hl hc c0 hv large
    have hw0 : AtVertex (c t) (w 0) := by
      have k := hw 0
      rw [Nat.cast_zero, zero_mul, add_zero] at k
      exact k
    -- the length is a multiple of `π / 3`
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊l / (Real.pi / 3)⌋₊ := ⟨_, rfl⟩
    have n1 : (n : ℝ) * (Real.pi / 3) ≤ l := by
      rw [hn]
      exact (le_div_iff₀ pi3).1 (Nat.floor_le (div_nonneg hl.le pi3.le))
    have n2 : l < n * (Real.pi / 3) + Real.pi / 3 := by
      have k := (div_lt_iff₀ pi3).1 (Nat.lt_floor_add_one (l / (Real.pi / 3)))
      rw [← hn] at k
      linarith
    have n3 : l = n * (Real.pi / 3) := by
      by_contra q
      obtain ⟨r, hr⟩ : ∃ r, r = l - n * (Real.pi / 3) := ⟨_, rfl⟩
      have r0 : 0 < r := by
        rw [hr]
        exact sub_pos.2 (lt_of_le_of_ne n1 (Ne.symm q))
      have r1 : r < Real.pi / 3 := by linarith
      obtain ⟨k1, -, k3⟩ := link n
      have k4 := k3 r ⟨r0.le, r1.le⟩
      have e : t + n * (Real.pi / 3) + r = t + l := by
        rw [hr]
        ring
      rw [e, hc.per] at k4
      have pos : 0 < 2 * (√3)⁻¹ * Real.sin r := mul_pos (mul_pos two_pos sqrt_three_pos)
        (Real.sin_pos_of_pos_of_lt_pi r0 (by linarith [Real.pi_pos]))
      have k5 := congrFun k4 (Sum.inl (w (n + 1)))
      rw [arc_right k1] at k5
      have k6 : w (n + 1) = w 0 := by
        by_contra q'
        rw [hw0 (Sum.inl (w (n + 1))) fun e => q' (Sum.inl.inj e)] at k5
        exact pos.ne k5
      obtain ⟨g1, g2, -⟩ := link 0
      rw [k6, hw0.eq_one (h.edge _ _ g1 g2).1] at k5
      have k7 : Real.sin r < √3 / 2 := by
        rw [← Real.sin_pi_div_three]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) r1
      have k8 := mul_lt_mul_of_pos_left k7 (mul_pos two_pos sqrt_three_pos)
      have k9 := sqrt_three_mul
      have k10 : 2 * (√3 : ℝ)⁻¹ * (√3 / 2) = 1 := by linear_combination k9
      rw [k10, ← k5] at k8
      exact lt_irrefl _ k8
    have n6 : n ≤ 6 := by
      have k : (n : ℝ) ≤ 6 := by
        by_contra q
        have := mul_lt_mul_of_pos_right (not_le.1 q) pi3
        linarith
      exact_mod_cast k
    have n2' : 2 ≤ n := by
      have k : (2 : ℝ) ≤ n := by
        by_contra q
        have := mul_lt_mul_of_pos_right (not_le.1 q) pi3
        linarith
      exact_mod_cast k
    have closed : w n = w 0 := by
      have k := hw n
      rw [← n3, hc.per] at k
      exact k.unique hw0
    have inj : ∀ i j : ℕ, i < j → j < n → w i ≠ w j := by
      intro i j hij hj e
      have k1 := hw i
      have k2 := hw j
      rw [← e] at k2
      have i1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      have j1 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have m1 := mul_le_mul_of_nonneg_right i1 pi3.le
      have m2 := mul_le_mul_of_nonneg_right j1 pi3.le
      have m3 := mul_nonneg i0 pi3.le
      exact hc.injective (s := t + i * (Real.pi / 3)) (t := t + j * (Real.pi / 3)) (by linarith)
        (by linarith) (k1.eq k2)
    rcases Nat.lt_or_ge 2 n with n3' | n3'
    · have k := egirth_le_of_closed n3' (fun k => (h.edge _ _ (link k).1 (link k).2.1).2.2) closed inj
      have k' := girth.trans k
      have k'' : 7 ≤ n := by exact_mod_cast k'
      omega
    · -- two edges
      have e2 : n = 2 := le_antisymm n3' n2'
      rw [e2] at closed n3
      have p6 : Real.pi / 6 ∈ Icc 0 (Real.pi / 3) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      obtain ⟨g1, -, g3⟩ := link 0
      obtain ⟨-, -, g6⟩ := link 1
      have a1 := g3 _ p6
      have a2 := g6 _ p6
      have g1' : w 0 ≠ w 1 := g1
      have a1' : (c (t + Real.pi / 6)).1 = arc (w 0) (w 1) (Real.pi / 6) := by
        rw [Nat.cast_zero, zero_mul, add_zero] at a1
        exact a1
      have a2' : (c (t + Real.pi / 3 + Real.pi / 6)).1 = arc (w 1) (w 0) (Real.pi / 6) := by
        rw [Nat.cast_one, one_mul] at a2
        exact a2.trans (congrArg (fun v => arc (w 1) v (Real.pi / 6)) closed)
      have val : Real.cos (Real.pi / 6) - (√3)⁻¹ * Real.sin (Real.pi / 6) =
          2 * (√3)⁻¹ * Real.sin (Real.pi / 6) := by
        rw [Real.cos_pi_div_six, Real.sin_pi_div_six]
        have k : (√3 : ℝ) = 3 * (√3)⁻¹ := by
          have q := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
          have q' : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
          rw [← div_eq_mul_inv]
          exact (eq_div_iff q').2 q
        linear_combination (1 / 2) * k
      have same : arc (W := W) (w 0) (w 1) (Real.pi / 6) = arc (w 1) (w 0) (Real.pi / 6) := by
        funext a
        by_cases b1 : a = Sum.inl (w 0)
        · rw [b1, arc_left, arc_right (Ne.symm g1'), val]
        by_cases b2 : a = Sum.inl (w 1)
        · rw [b2, arc_left, arc_right g1', val]
        rw [arc_other b1 b2, arc_other b2 b1]
      rw [Nat.cast_two] at n3
      exact hc.injective (s := t + Real.pi / 6) (t := t + Real.pi / 3 + Real.pi / 6) (by linarith)
        (by linarith) (Subtype.ext (by rw [a1', a2', same]))

/-! ### Circles that meet the open star of a vertex in `W` -/

/-- The interval around `t₁` on which the coordinate at `u` is positive. -/
theorem IsGoodPair.interval (h : IsGoodPair Γ L G) (hd : IsLinkMetric L G d) (hl : 0 < l)
    (hc : IsCircle c l) {t₁ : ℝ} {u : W} (hu : 0 < (c t₁).1 (Sum.inr u)) :
    ∃ a b, a < t₁ ∧ t₁ < b ∧ (c a).1 (Sum.inr u) = 0 ∧ (c b).1 (Sum.inr u) = 0 ∧
      (∀ t ∈ Ioo a b, 0 < (c t).1 (Sum.inr u)) ∧ Real.pi ≤ b - a ∧ b - a ≤ l :=
  exists_interval (f := fun t => (c t).1 (Sum.inr u)) hl (h.continuous_coord hd hl hc _)
    (fun t => congrArg (fun x : Sph L G => x.1 (Sum.inr u)) (hc.per t)) (fun t => (c t).nonneg _)
    (fun _ ht => h.cosEq_right hd hl hc ht) hu

theorem IsGoodPair.false_of_adj (h : IsGoodPair Γ L G) (hd : IsLinkMetric L G d) (hl : 0 < l)
    (hc : IsCircle c l) (adj : ∀ t u t' u', (c t).1 (Sum.inr u) ≠ 0 → (c t').1 (Sum.inr u') ≠ 0 →
      {Sum.inr u, Sum.inr u'} ∈ L.faces) {t₀ : ℝ} {u₀ : W} (h0 : (c t₀).1 (Sum.inr u₀) ≠ 0) :
    False := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset W, ∀ u, u ∈ A ↔ ∃ t, (c t).1 (Sum.inr u) ≠ 0 :=
    ⟨Finset.univ.filter fun u => ∃ t, (c t).1 (Sum.inr u) ≠ 0, fun _ => by simp⟩
  obtain ⟨u, hu, hmin⟩ := A.exists_min_image (fun u => (nbrs L u).ncard) ⟨u₀, (hA u₀).2 ⟨t₀, h0⟩⟩
  have sub : ∀ v ∈ A, nbrs L u ⊆ nbrs L v := by
    intro v hv
    obtain ⟨t, ht⟩ := (hA u).1 hu
    obtain ⟨t', ht'⟩ := (hA v).1 hv
    rcases h.good.chain u v (adj t u t' v ht ht') with k | k
    · exact k
    · exact (Set.eq_of_subset_of_ncard_le k (hmin v hv) (Set.toFinite _)).ge
  obtain ⟨t₁, ht₁⟩ := (hA u).1 hu
  have pos₁ : 0 < (c t₁).1 (Sum.inr u) := lt_of_le_of_ne ((c t₁).nonneg _) (Ne.symm ht₁)
  obtain ⟨a, b, -, -, -, -, pos, b1, b2⟩ := h.interval hd hl hc pos₁
  obtain ⟨N, hN⟩ : ∃ N : Finset V, ∀ w, w ∈ N ↔ w ∈ nbrs L u :=
    ⟨Finset.univ.filter fun w => w ∈ nbrs L u, fun _ => by simp⟩
  have face : N.disjSum A ∈ L.faces := by
    refine h.good.join N A ⟨Sum.inr u, Finset.inr_mem_disjSum.2 hu⟩
      (fun hs => h.good.simplex u N hs fun w hw => (hN w).1 hw) (fun v hv v' hv' => ?_)
      fun v hv w hw => sub v hv ((hN w).1 hw)
    obtain ⟨t, ht⟩ := (hA v).1 hv
    obtain ⟨t', ht'⟩ := (hA v').1 hv'
    exact adj t v t' v' ht ht'
  have supp : ∀ t, 0 < (c t).1 (Sum.inr u) → ∀ x, (c t).1 x ≠ 0 → x ∈ N.disjSum A := by
    intro t ht x hx
    rcases x with w | v
    · obtain ⟨f, hf, f1⟩ := (c t).exists_face
      exact Finset.inl_mem_disjSum.2 ((hN w).2 (mem_nbrs_iff.2 (pair_face hf (f1 _ hx) (f1 _ ht.ne'))))
    · exact Finset.inr_mem_disjSum.2 ((hA v).2 ⟨t, hx⟩)
  have pp := Real.pi_pos
  have p1 := pos (a + Real.pi / 4) ⟨by linarith, by linarith⟩
  have p2 := pos (a + Real.pi / 4 + Real.pi / 2) ⟨by linarith, by linarith⟩
  have e : |a + Real.pi / 4 - (a + Real.pi / 4 + Real.pi / 2)| = Real.pi / 2 := by
    have q : a + Real.pi / 4 - (a + Real.pi / 4 + Real.pi / 2) = -(Real.pi / 2) := by ring
    rw [q, abs_neg]
    exact abs_of_pos (half_pos pp)
  have dist1 := hc.iso (a + Real.pi / 4) (a + Real.pi / 4 + Real.pi / 2) (by rw [e]; linarith)
  rw [e] at dist1
  have s1 := supp _ p1
  have s2 := supp _ p2
  have le := IsCutChainMetric.le hd (c (a + Real.pi / 4)) (c (a + Real.pi / 4 + Real.pi / 2))
    ⟨_, face, s1, s2⟩
  have q := (h.mul_le face s1 s2 (Sph.nonneg _) (Sph.nonneg _)).2 u
  have q' := Real.arccos_lt_pi_div_two.2 ((mul_pos p1 p2).trans_le q)
  rw [dist1] at le
  exact absurd q' (not_lt.2 le)

/-- If the coordinate at `u` is positive arbitrarily close to `t`, then all vertices of the simplex of
`c t` are adjacent to `u`. -/
theorem IsGoodPair.adj_of_frequently (h : IsGoodPair Γ L G) (hd : IsLinkMetric L G d) (hl : 0 < l)
    (hc : IsCircle c l) {t : ℝ} {u : W} (hu : ∃ᶠ s in 𝓝 t, 0 < (c s).1 (Sum.inr u)) {a : V ⊕ W}
    (ha : (c t).1 a ≠ 0) : {a, Sum.inr u} ∈ L.faces := by
  obtain ⟨s, s1, s2⟩ := (hu.and_eventually (h.near hd hl hc t)).exists
  obtain ⟨f, hf, f1⟩ := (c s).exists_face
  exact pair_face hf (f1 _ (s2.2.2.1 a ha)) (f1 _ s1.ne')

theorem IsGoodPair.false_of_not_adj (h : IsGoodPair Γ L G) (hd : IsLinkMetric L G d) (hl : 0 < l)
    (hl' : l ≤ 2 * Real.pi) (hc : IsCircle c l) {t₁ t₂ : ℝ} {u u' : W}
    (h1 : (c t₁).1 (Sum.inr u) ≠ 0) (h2 : (c t₂).1 (Sum.inr u') ≠ 0)
    (nadj : {Sum.inr u, Sum.inr u'} ∉ L.faces) : False := by
  have pp := Real.pi_pos
  have not_both : ∀ t, (c t).1 (Sum.inr u) ≠ 0 → (c t).1 (Sum.inr u') = 0 := by
    intro t ht
    by_contra k
    obtain ⟨f, hf, f1⟩ := (c t).exists_face
    exact nadj (pair_face hf (f1 _ ht) (f1 _ k))
  obtain ⟨a, b, -, -, a0, b0, pos, ab, ab'⟩ := h.interval hd hl hc (t₁ := t₁) (u := u)
    (lt_of_le_of_ne ((c t₁).nonneg _) (Ne.symm h1))
  have lt : a < b := by linarith
  -- the other coordinate vanishes on `[a, b]`
  have zero : ∀ t ∈ Icc a b, (c t).1 (Sum.inr u') = 0 := by
    have cl : IsClosed {t | (c t).1 (Sum.inr u') = 0} :=
      isClosed_eq (h.continuous_coord hd hl hc _) continuous_const
    have sub : closure (Ioo a b) ⊆ {t | (c t).1 (Sum.inr u') = 0} :=
      closure_minimal (fun t ht => not_both t (pos t ht).ne') cl
    rw [closure_Ioo lt.ne] at sub
    exact fun _ ht => sub ht
  have zero_al : (c (a + l)).1 (Sum.inr u') = 0 := by
    rw [hc.per]
    exact zero a (left_mem_Icc.2 lt.le)
  have hp : Function.Periodic c l := hc.per
  obtain ⟨t₃, ht₃, e₃⟩ := hp.exists_mem_Ico hl t₂ a
  rw [e₃] at h2
  have b3 : b < t₃ := by
    by_contra k
    exact h2 (zero t₃ ⟨ht₃.1, not_lt.1 k⟩)
  obtain ⟨a', b', a3, b3', -, -, pos', ab2, -⟩ := h.interval hd hl hc (t₁ := t₃) (u := u')
    (lt_of_le_of_ne ((c t₃).nonneg _) (Ne.symm h2))
  have a4 : b ≤ a' := by
    by_contra k
    exact (pos' b ⟨not_le.1 k, b3.trans b3'⟩).ne' (zero b (right_mem_Icc.2 lt.le))
  have b4 : b' ≤ a + l := by
    by_contra k
    exact (pos' (a + l) ⟨a3.trans ht₃.2, not_le.1 k⟩).ne' zero_al
  have eb : b = a + Real.pi := by linarith
  have el : l = 2 * Real.pi := by linarith
  have ea' : a' = b := by linarith
  have eb' : b' = a + l := by linarith
  rw [ea', eb'] at pos'
  -- near both end points both coordinates are positive somewhere
  have small := Ioo_zero_mem pp
  have p1 : ∃ᶠ s in 𝓝 a, 0 < (c s).1 (Sum.inr u) := (tendsto_add_right a).frequently
    (Eventually.frequently (by
      filter_upwards [small] with s hs
      refine (?_ : 0 < (c (a + s)).1 (Sum.inr u))
      exact pos (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  have p2 : ∃ᶠ s in 𝓝 a, 0 < (c s).1 (Sum.inr u') := (tendsto_sub_right a).frequently
    (Eventually.frequently (by
      filter_upwards [small] with s hs
      refine (?_ : 0 < (c (a - s)).1 (Sum.inr u'))
      rw [← hc.per (a - s)]
      exact pos' (a - s + l) ⟨by linarith [hs.2], by linarith [hs.1]⟩))
  have q1 : ∃ᶠ s in 𝓝 b, 0 < (c s).1 (Sum.inr u) := (tendsto_sub_right b).frequently
    (Eventually.frequently (by
      filter_upwards [small] with s hs
      refine (?_ : 0 < (c (b - s)).1 (Sum.inr u))
      exact pos (b - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩))
  have q2 : ∃ᶠ s in 𝓝 b, 0 < (c s).1 (Sum.inr u') := (tendsto_add_right b).frequently
    (Eventually.frequently (by
      filter_upwards [small] with s hs
      refine (?_ : 0 < (c (b + s)).1 (Sum.inr u'))
      exact pos' (b + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  classical
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (V ⊕ W), ∀ x, x ∈ Q ↔ (c a).1 x ≠ 0 ∨ (c b).1 x ≠ 0 :=
    ⟨Finset.univ.filter fun x => (c a).1 x ≠ 0 ∨ (c b).1 x ≠ 0, fun _ => by simp⟩
  have adj1 : ∀ x ∈ Q, {x, Sum.inr u} ∈ L.faces := fun x hx => ((hQ x).1 hx).elim
    (h.adj_of_frequently hd hl hc p1) (h.adj_of_frequently hd hl hc q1)
  have adj2 : ∀ x ∈ Q, {x, Sum.inr u'} ∈ L.faces := fun x hx => ((hQ x).1 hx).elim
    (h.adj_of_frequently hd hl hc p2) (h.adj_of_frequently hd hl hc q2)
  have pairs : ∀ x ∈ Q, ∀ y ∈ Q, {x, y} ∈ L.faces := fun x hx y hy =>
    h.good.no_square u u' nadj x y (adj1 x hx) (adj2 x hx) (adj1 y hy) (adj2 y hy)
  obtain ⟨x0, hx0⟩ := (c a).exists_ne_zero
  have face := h.good.face (pairs_insert (diag_face (pair_face_comm (adj1 x0 ((hQ x0).2 (Or.inl hx0)))))
    pairs adj1) (Finset.mem_insert_self (Sum.inr u) Q)
  have s1 : ∀ x, (c a).1 x ≠ 0 → x ∈ insert (Sum.inr u) Q := fun x hx =>
    Finset.mem_insert_of_mem ((hQ x).2 (Or.inl hx))
  have s2 : ∀ x, (c b).1 x ≠ 0 → x ∈ insert (Sum.inr u) Q := fun x hx =>
    Finset.mem_insert_of_mem ((hQ x).2 (Or.inr hx))
  have le := IsCutChainMetric.le hd (c a) (c b) ⟨_, face, s1, s2⟩
  have q' := Real.arccos_le_pi_div_two.2 (h.mul_le face s1 s2 (c a).nonneg (c b).nonneg).1
  have e : |a - b| = Real.pi := by
    have q : a - b = -Real.pi := by
      rw [eb]
      ring
    rw [q, abs_neg]
    exact abs_of_pos pp
  have dist1 := hc.iso a b (by rw [e, el]; linarith)
  rw [e] at dist1
  rw [dist1] at le
  have k := le.trans q'
  linarith

/-- **A good link has no isometric circles of length at most `2π`.** -/
theorem IsGoodPair.not_hasCircle (h : IsGoodPair Γ L G) (girth : 7 ≤ Γ.egirth)
    (hd : IsLinkMetric L G d) (hl : 0 < l) (hl' : l ≤ 2 * Real.pi) : ¬ HasCircle (Sph L G) l := by
  rintro ⟨c, per, iso⟩
  have hc : IsCircle c l := ⟨per, iso⟩
  by_cases A : ∀ t u, (c t).1 (Sum.inr u) = 0
  · exact h.false_of_forall_right girth hd hl hl' hc A
  · push Not at A
    obtain ⟨t₀, u₀, h0⟩ := A
    refine h.false_of_adj hd hl hc (fun t u t' u' h1 h2 => ?_) h0
    by_contra k
    exact h.false_of_not_adj hd hl hl' hc h1 h2 k

end Circle

/-- **PART M5.** (Lemma A of the written proof.) -/
theorem goodLinksHaveNoCircles : GoodLinksHaveNoCircles := by
  intro _ _ _ _ _ _ _ _ hL hΓ girth
  have h := isGoodPair_linkGram hL hΓ
  exact ⟨h.isGram, fun _ _ k _ hd _ h1 h2 => (h.of_isLinkOf k).not_hasCircle girth hd h1 h2⟩

end SmoothCAT
