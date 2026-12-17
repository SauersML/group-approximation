import EndlessLoops.Mesh.Statements
import EndlessLoops.Mesh.LineStatements
import ElboimSly.Foundations.Interchange.TrajProps
import ElboimSly.Foundations.Interchange.RingTimes
import ElboimSly.Frozen.Defs.EdgeInstMeasurableSingletonClass

/-!
# A finite cycle of the origin stays inside every large cube, on every fine mesh

Fix one configuration of clocks for which the origin lies on a finite cycle. The line of the origin
is a periodic function of time (`fwdTraj_periodic`), so it meets only finitely many sites, and they
all lie in one cube (`exists_box`). The line of the origin on the mesh follows it: at the beginning
of every round both are at the same site, and in between the line on the mesh is at one of the two
sites at which the round begins and ends.

For one round this is `line_in_round`. On a fine mesh a round has at most one ring in the cube.

* A ring on an edge shows in the coin of exactly one of the two directions of this edge
  (`exists_direction_of_ring`, `not_both_directions`): the numbers of rings with the two directions
  are whole numbers, and together they are one. This uses that a good configuration has no mass on
  an edge except at its rings (`measure_off_rings`).
* The line of the stirring waits at its site until this ring, crosses the edge if it is at one of
  its ends, and waits again (`path_after_ring`). Its new site lies in the inner cube because the
  whole line does, so all edges there belong to the cube, and none of them rings again in this
  round.
-/

namespace EndlessLoops

open MeasureTheory Filter Topology OAI.Heisenberg
open scoped ENNReal NNReal

/-! ## Directed edges of the cube -/

section Edges

lemma sum_of_step {D : ℕ} {x y : Fin D → ℤ} (h : Geometry.Step x y) :
    ∑ i, y i = ∑ i, x i + 1 ∨ ∑ i, x i = ∑ i, y i + 1 := by
  obtain ⟨j, hj, hk⟩ := h
  have hs : ∑ i, (y i - x i) = y j - x j :=
    Finset.sum_eq_single j (fun i _ hi => by rw [hk i hi, sub_self])
      (fun hj' => absurd (Finset.mem_univ j) hj')
  rw [Finset.sum_sub_distrib] at hs
  rcases hj with hj | hj
  · left; linarith
  · right; linarith

lemma step_of_latticeAdj {D : ℕ} {x y : Fin D → ℤ} (h : ElboimSly.LatticeAdj D x y) :
    Geometry.Step x y := by
  unfold ElboimSly.LatticeAdj at h
  obtain ⟨j, hj⟩ : ∃ j, x j - y j ≠ 0 := by
    by_contra hn
    have hn' : ∀ i, x i - y i = 0 := fun i =>
      Classical.byContradiction fun hi => hn ⟨i, hi⟩
    have h0 : ∑ i, |x i - y i| = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hn' i, abs_zero]
    rw [h0] at h
    exact zero_ne_one h
  have hpos : 1 ≤ |x j - y j| := Int.one_le_abs hj
  have hsplit : |x j - y j| + ∑ i ∈ Finset.univ.erase j, |x i - y i| = ∑ i, |x i - y i| :=
    Finset.add_sum_erase Finset.univ (fun i => |x i - y i|) (Finset.mem_univ j)
  have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase j, |x i - y i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have h1 : |x j - y j| = 1 := by linarith
  refine ⟨j, ?_, fun k hk => ?_⟩
  · rcases (abs_eq zero_le_one).mp h1 with h2 | h2
    · right; linarith
    · left; linarith
  · have h2 : |x k - y k| ≤ ∑ i ∈ Finset.univ.erase j, |x i - y i| :=
      Finset.single_le_sum (f := fun i => |x i - y i|) (fun i _ => abs_nonneg _)
        (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    have h3 := abs_le.mp (show |x k - y k| ≤ 0 by linarith)
    linarith [h3.1, h3.2]

variable {d n : ℕ}

lemma inner_subset_cube {x : Fin (d+1) → ℤ} (hx : x ∈ inner d n) : x ∈ cube d n := by
  have h : ∀ j, |x j| ≤ (n : ℤ) := (Geometry.mem_boxFinset _ _ _).mp hx
  refine (Geometry.mem_boxFinset _ _ _).mpr ?_
  show ∀ j, |x j| ≤ ((n + 1 : ℕ) : ℤ)
  intro j
  have hj := h j
  push_cast
  linarith

lemma neighbour_mem_cube {x y : Fin (d+1) → ℤ} (hx : x ∈ inner d n) (h : Geometry.Step x y) :
    y ∈ cube d n := by
  have hx' : ∀ j, |x j| ≤ (n : ℤ) := (Geometry.mem_boxFinset _ _ _).mp hx
  obtain ⟨j, hj, hk⟩ := h
  refine (Geometry.mem_boxFinset _ _ _).mpr ?_
  show ∀ i, |y i| ≤ ((n + 1 : ℕ) : ℤ)
  intro i
  have hxi := abs_le.mp (hx' i)
  have hyi : y i = x i ∨ y i = x i + 1 ∨ x i = y i + 1 := by
    by_cases hi : i = j
    · rw [hi]; exact Or.inr hj
    · exact Or.inl (hk i hi)
  rw [abs_le]
  push_cast
  rcases hyi with h1 | h1 | h1
  · exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  · exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  · exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

/-- Finitely many points lie in one cube. -/
lemma exists_box {F : Set (Fin (d+1) → ℤ)} (hF : F.Finite) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x ∈ F, x ∈ inner d n := by
  obtain ⟨M, hM⟩ := (hF.image fun x => ∑ j, (x j).natAbs).bddAbove
  refine ⟨M, fun n hn x hx => (Geometry.mem_boxFinset _ _ _).mpr ?_⟩
  show ∀ j, |x j| ≤ (n : ℤ)
  intro j
  have h1 : ∑ j, (x j).natAbs ≤ M := hM ⟨x, hx, rfl⟩
  have h2 : (x j).natAbs ≤ ∑ j, (x j).natAbs :=
    Finset.single_le_sum (f := fun j => (x j).natAbs) (fun i _ => Nat.zero_le _)
      (Finset.mem_univ j)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (h2.trans h1).trans hn

lemma slot_ext {a b : Slot d n} (h : a.1.val = b.1.val) : a = b :=
  Prod.ext (Subtype.ext h) (Subsingleton.elim _ _)

/-- The same edge in the other direction. -/
def reverse (e : DirEdge d n) : DirEdge d n :=
  ⟨(e.val.2, e.val.1), Geometry.step_symm e.property⟩

lemma gridEdge_val (e : DirEdge d n) : (gridEdge e).1 = s(e.val.1.1.val, e.val.2.1.val) := rfl

lemma gridEdge_reverse (e : DirEdge d n) : gridEdge (reverse e) = gridEdge e :=
  Subtype.ext (show s(e.val.2.1.val, e.val.1.1.val) = s(e.val.1.1.val, e.val.2.1.val) from
    Sym2.eq_swap)

lemma direction_reverse (e : DirEdge d n) : direction (reverse e) = !direction e := by
  have h : ∑ i, e.val.2.1.val i = ∑ i, e.val.1.1.val i + 1 ∨
      ∑ i, e.val.1.1.val i = ∑ i, e.val.2.1.val i + 1 := sum_of_step e.property
  show decide (∑ i, e.val.2.1.val i < ∑ i, e.val.1.1.val i) =
    !decide (∑ i, e.val.1.1.val i < ∑ i, e.val.2.1.val i)
  rcases h with h | h
  · have h1 : ¬ ∑ i, e.val.2.1.val i < ∑ i, e.val.1.1.val i := not_lt.mpr (by linarith)
    have h2 : ∑ i, e.val.1.1.val i < ∑ i, e.val.2.1.val i := by linarith
    exact (decide_eq_false h1).trans (congrArg not (decide_eq_true h2)).symm
  · have h1 : ∑ i, e.val.2.1.val i < ∑ i, e.val.1.1.val i := by linarith
    have h2 : ¬ ∑ i, e.val.1.1.val i < ∑ i, e.val.2.1.val i := not_lt.mpr (by linarith)
    exact (decide_eq_true h1).trans (congrArg not (decide_eq_false h2)).symm

/-- A directed edge is known from its edge and its direction. -/
lemma eq_of_direction {e f : DirEdge d n} (h : gridEdge e = gridEdge f)
    (h' : direction e = direction f) : e = f := by
  have hs : s(e.val.1.1.val, e.val.2.1.val) = s(f.val.1.1.val, f.val.2.1.val) :=
    congrArg (fun g : ElboimSly.Edge (d+1) => g.1) h
  rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Subtype.ext (Prod.ext (slot_ext h1) (slot_ext h2))
  · have hr : e = reverse f := Subtype.ext (Prod.ext (slot_ext h1) (slot_ext h2))
    rw [hr, direction_reverse] at h'
    exact absurd h' (by cases direction f <;> simp)

lemma exists_direction (e : DirEdge d n) (b : Bool) :
    ∃ e' : DirEdge d n, gridEdge e' = gridEdge e ∧ direction e' = b := by
  by_cases h : direction e = b
  · exact ⟨e, rfl, h⟩
  · refine ⟨reverse e, gridEdge_reverse e, ?_⟩
    rw [direction_reverse]
    revert h
    cases direction e <;> cases b <;> simp

/-- Every edge of the grid at a site of the inner cube is an edge of the cube. -/
lemma exists_dirEdge {x : Fin (d+1) → ℤ} (hx : x ∈ inner d n) {g : ElboimSly.Edge (d+1)}
    (hg : g.Mem x) : ∃ e : DirEdge d n, gridEdge e = g := by
  obtain ⟨u, v, huv, hadj⟩ := g.2
  have hx' : x ∈ g.1 := hg
  rw [huv] at hx'
  have key : ∃ y, g.1 = s(x, y) ∧ Geometry.Step x y := by
    rcases Sym2.mem_iff.mp hx' with h | h
    · refine ⟨v, huv.trans (by rw [h]), ?_⟩
      rw [h]
      exact step_of_latticeAdj hadj
    · refine ⟨u, huv.trans (Sym2.eq_swap.trans (by rw [h])), ?_⟩
      rw [h]
      exact Geometry.step_symm (step_of_latticeAdj hadj)
  obtain ⟨y, hy, hstep⟩ := key
  exact ⟨⟨((⟨x, inner_subset_cube hx⟩, ()), (⟨y, neighbour_mem_cube hx hstep⟩, ())), hstep⟩,
    Subtype.ext hy.symm⟩

end Edges

/-! ## Rings and coins -/

section Rings

variable {D : ℕ} {β : ℝ} [Fact (0 < β)]

/-- A good configuration has no mass on an edge except at its rings: the mass is a whole number on
every measurable set, so a point without a ring has a neighbourhood without mass, and the circle is
compact. -/
lemma measure_off_rings {ν : Measure (ElboimSly.RingSpace D β)} (hν : ElboimSly.Good ν)
    (g : ElboimSly.Edge D) :
    ν (({g} : Set (ElboimSly.Edge D)) ×ˢ (ElboimSly.ringSet ν g)ᶜ) = 0 := by
  have hS : MeasurableSet (ElboimSly.ringSet ν g)ᶜ :=
    (ElboimSly.Interchange.ringSet_finite hν g).measurableSet.compl
  have hemb : MeasurableEmbedding
      (Prod.mk g : AddCircle β → ElboimSly.Edge D × AddCircle β) :=
    measurableEmbedding_prodMk_left g
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Measure (AddCircle β), ∀ A, MeasurableSet A →
      ρ A = ν (({g} : Set (ElboimSly.Edge D)) ×ˢ (A ∩ (ElboimSly.ringSet ν g)ᶜ)) := by
    refine ⟨(Measure.comap (Prod.mk g) ν).restrict (ElboimSly.ringSet ν g)ᶜ, fun A hA => ?_⟩
    rw [Measure.restrict_apply hA, hemb.comap_apply, Set.singleton_prod]
  have hfin : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    rw [hρ _ MeasurableSet.univ]
    exact (measure_mono (Set.prod_mono (Set.Subset.refl _) (Set.subset_univ _))).trans_lt
      (hν.2.1 g)
  have hsmall : ∀ A, MeasurableSet A → ρ A < 1 → ρ A = 0 := by
    intro A hA h1
    rw [hρ A hA] at h1 ⊢
    rcases hν.1 _ ((measurableSet_singleton g).prod (hA.inter hS)) with h | ⟨i, h⟩
    · rw [h] at h1
      exact absurd h1 (not_lt.mpr le_top)
    · rw [h] at h1 ⊢
      have hi : i < 1 := by exact_mod_cast h1
      have hi0 : i = 0 := by omega
      rw [hi0, Nat.cast_zero]
  have hpoint : ∀ θ, ρ {θ} < 1 := by
    intro θ
    rw [hρ _ (measurableSet_singleton θ)]
    by_cases hθ : θ ∈ ElboimSly.ringSet ν g
    · have he : ({θ} ∩ (ElboimSly.ringSet ν g)ᶜ : Set (AddCircle β)) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun η h => h.2 (by
          rw [Set.mem_singleton_iff.mp h.1]; exact hθ)
      rw [he, Set.prod_empty, measure_empty]
      exact zero_lt_one
    · have hlt : ν {(g, θ)} < 1 := not_le.mp (show ¬ (1 : ℝ≥0∞) ≤ ν {(g, θ)} from hθ)
      refine (measure_mono ?_).trans_lt hlt
      rintro ⟨g', η⟩ ⟨h1, h2, -⟩
      exact Set.mem_singleton_iff.mpr
        (Prod.ext (Set.mem_singleton_iff.mp h1) (Set.mem_singleton_iff.mp h2))
  have hnull : ρ Set.univ = 0 := by
    refine isCompact_univ.measure_zero_of_nhdsWithin fun θ _ => ?_
    obtain ⟨U, hU, hUo, hU1⟩ := Set.exists_isOpen_lt_of_lt (μ := ρ) {θ} 1 (hpoint θ)
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds (hU (Set.mem_singleton θ))),
      hsmall U hUo.measurableSet hU1⟩
  have h := hρ Set.univ MeasurableSet.univ
  rw [hnull, Set.univ_inter] at h
  exact h.symm

variable {m : Measure (Bool × ElboimSly.RingSpace D β)}

lemma measure_off_rings_directed (hν : ElboimSly.Good (m.map Prod.snd)) (g : ElboimSly.Edge D) :
    m (Prod.snd ⁻¹'
      (({g} : Set (ElboimSly.Edge D)) ×ˢ (ElboimSly.ringSet (m.map Prod.snd) g)ᶜ)) = 0 := by
  have hS : MeasurableSet (ElboimSly.ringSet (m.map Prod.snd) g)ᶜ :=
    (ElboimSly.Interchange.ringSet_finite hν g).measurableSet.compl
  exact (Measure.map_apply measurable_snd ((measurableSet_singleton g).prod hS)).symm.trans
    (measure_off_rings hν g)

/-- Where a coin shows a ring, there is one. -/
lemma exists_ring_of_one_le (hν : ElboimSly.Good (m.map Prod.snd)) {b : Bool}
    {g : ElboimSly.Edge D} {S : Set (AddCircle β)}
    (h : 1 ≤ m (({b} : Set Bool) ×ˢ (({g} : Set (ElboimSly.Edge D)) ×ˢ S))) :
    ∃ θ ∈ S, θ ∈ ElboimSly.ringSet (m.map Prod.snd) g := by
  by_contra hn
  have hS : S ⊆ (ElboimSly.ringSet (m.map Prod.snd) g)ᶜ := fun θ hθ hr => hn ⟨θ, hθ, hr⟩
  have hsub : ({b} : Set Bool) ×ˢ (({g} : Set (ElboimSly.Edge D)) ×ˢ S) ⊆ Prod.snd ⁻¹'
      (({g} : Set (ElboimSly.Edge D)) ×ˢ (ElboimSly.ringSet (m.map Prod.snd) g)ᶜ) := by
    rintro ⟨b', g', θ⟩ ⟨-, hg, hθ⟩
    exact (⟨hg, hS hθ⟩ : (g', θ) ∈ ({g} : Set (ElboimSly.Edge D)) ×ˢ
      (ElboimSly.ringSet (m.map Prod.snd) g)ᶜ)
  have h0 : m (({b} : Set Bool) ×ˢ (({g} : Set (ElboimSly.Edge D)) ×ˢ S)) = 0 :=
    measure_mono_null hsub (measure_off_rings_directed hν g)
  rw [h0] at h
  exact absurd h (not_le.mpr (zero_lt_one : (0 : ℝ≥0∞) < 1))

/-- If `θ₀` is the only possible ring of the edge `g` in `S`, then the mass over `S` is at `θ₀`. -/
lemma one_le_at_ring (hν : ElboimSly.Good (m.map Prod.snd)) {b : Bool}
    {g : ElboimSly.Edge D} {S : Set (AddCircle β)} {θ₀ : AddCircle β}
    (hS : ∀ θ ∈ S, θ ∈ ElboimSly.ringSet (m.map Prod.snd) g → θ = θ₀)
    (h : 1 ≤ m (({b} : Set Bool) ×ˢ (({g} : Set (ElboimSly.Edge D)) ×ˢ S))) :
    1 ≤ m {(b, (g, θ₀))} := by
  have hsub : ({b} : Set Bool) ×ˢ (({g} : Set (ElboimSly.Edge D)) ×ˢ S) ⊆
      {(b, (g, θ₀))} ∪ Prod.snd ⁻¹'
        (({g} : Set (ElboimSly.Edge D)) ×ˢ (ElboimSly.ringSet (m.map Prod.snd) g)ᶜ) := by
    rintro ⟨b', g', θ⟩ ⟨hb, hg, hθ⟩
    have hb' : b' = b := hb
    have hg' : g' = g := hg
    have hθ' : θ ∈ S := hθ
    by_cases hr : θ ∈ ElboimSly.ringSet (m.map Prod.snd) g
    · left
      rw [Set.mem_singleton_iff, hb', hg', hS θ hθ' hr]
    · right
      exact (⟨hg, hr⟩ : (g', θ) ∈ ({g} : Set (ElboimSly.Edge D)) ×ˢ
        (ElboimSly.ringSet (m.map Prod.snd) g)ᶜ)
  have h1 := (h.trans (measure_mono hsub)).trans (measure_union_le _ _)
  rw [measure_off_rings_directed hν g, add_zero] at h1
  exact h1

/-- A ring shows in the coin of one of the two directions of its edge. -/
lemma exists_direction_of_ring {g : ElboimSly.Edge D} {S : Set (AddCircle β)} {θ : AddCircle β}
    (hθ : θ ∈ S) (hr : θ ∈ ElboimSly.ringSet (m.map Prod.snd) g)
    (hint : ∀ b : Bool, ∃ i : ℕ,
      m (({b} : Set Bool) ×ˢ (({g} : Set (ElboimSly.Edge D)) ×ˢ S)) = i) :
    ∃ b : Bool, 1 ≤ m (({b} : Set Bool) ×ˢ (({g} : Set (ElboimSly.Edge D)) ×ˢ S)) := by
  by_contra hn
  have h0 : ∀ b : Bool, m (({b} : Set Bool) ×ˢ (({g} : Set (ElboimSly.Edge D)) ×ˢ S)) = 0 := by
    intro b
    obtain ⟨i, hi⟩ := hint b
    have h1 : m (({b} : Set Bool) ×ˢ (({g} : Set (ElboimSly.Edge D)) ×ˢ S)) < 1 :=
      not_le.mp fun h => hn ⟨b, h⟩
    rw [hi] at h1 ⊢
    have hi1 : i < 1 := by exact_mod_cast h1
    have hi0 : i = 0 := by omega
    rw [hi0, Nat.cast_zero]
  have hmap : m.map Prod.snd {(g, θ)} = m (Prod.snd ⁻¹' {(g, θ)}) :=
    Measure.map_apply measurable_snd (measurableSet_singleton _)
  have h1 : (1 : ℝ≥0∞) ≤ m.map Prod.snd {(g, θ)} := hr
  have h2 : m (Prod.snd ⁻¹' {(g, θ)}) = 0 := by
    refine measure_mono_null ?_ (measure_union_null (h0 true) (h0 false))
    rintro ⟨b, p⟩ hp
    have hp' : p = (g, θ) := hp
    have hmem : p ∈ ({g} : Set (ElboimSly.Edge D)) ×ˢ S := by
      rw [hp']
      exact Set.mk_mem_prod (Set.mem_singleton g) hθ
    cases b
    · exact Or.inr (Set.mk_mem_prod (Set.mem_singleton _) hmem)
    · exact Or.inl (Set.mk_mem_prod (Set.mem_singleton _) hmem)
  rw [hmap, h2] at h1
  exact absurd h1 (not_le.mpr (zero_lt_one : (0 : ℝ≥0∞) < 1))

/-- A single ring does not show in the coins of both directions. -/
lemma not_both_directions (hν : ElboimSly.Good (m.map Prod.snd)) {b b' : Bool} (hne : b ≠ b')
    {g : ElboimSly.Edge D} {S : Set (AddCircle β)} {θ₀ : AddCircle β}
    (hS : ∀ θ ∈ S, θ ∈ ElboimSly.ringSet (m.map Prod.snd) g → θ = θ₀)
    (h : 1 ≤ m (({b} : Set Bool) ×ˢ (({g} : Set (ElboimSly.Edge D)) ×ˢ S)))
    (h' : 1 ≤ m (({b'} : Set Bool) ×ˢ (({g} : Set (ElboimSly.Edge D)) ×ˢ S))) : False := by
  have h1 := one_le_at_ring hν hS h
  have h2 := one_le_at_ring hν hS h'
  have hdis : Disjoint ({(b, (g, θ₀))} : Set (Bool × ElboimSly.RingSpace D β))
      {(b', (g, θ₀))} := by
    rw [Set.disjoint_singleton]
    exact fun hh => hne (congrArg Prod.fst hh)
  have hsub : ({(b, (g, θ₀))} ∪ {(b', (g, θ₀))} : Set (Bool × ElboimSly.RingSpace D β)) ⊆
      Prod.snd ⁻¹' {(g, θ₀)} := by
    rintro p (hp | hp)
    · show p.2 = (g, θ₀)
      exact congrArg Prod.snd (Set.mem_singleton_iff.mp hp)
    · show p.2 = (g, θ₀)
      exact congrArg Prod.snd (Set.mem_singleton_iff.mp hp)
  have hle : m {(b, (g, θ₀))} + m {(b', (g, θ₀))} ≤ 1 := by
    rw [← measure_union hdis (measurableSet_singleton _)]
    exact ((measure_mono hsub).trans
      (Measure.le_map_apply measurable_snd.aemeasurable _)).trans (hν.2.2.1.1 g θ₀)
  have h3 : (1 : ℝ≥0∞) + 1 ≤ 1 := (add_le_add h1 h2).trans hle
  rw [one_add_one_eq_two] at h3
  exact absurd h3 (not_le.mpr ENNReal.one_lt_two)

end Rings

/-! ## The times of a round -/

section Times

variable {β : ℝ} {k i q j : ℕ}

lemma coe_sub_periods (t : ℝ) (q : ℕ) : ((t - q * β : ℝ) : AddCircle β) = (t : AddCircle β) := by
  rw [AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero,
    sub_zero]

lemma round_start (β : ℝ) (h : i = q * (k+1) + j) :
    (i : ℝ) * β / (k+1) = j * β / (k+1) + q * β := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [div_add' _ _ _ hk, h]
  push_cast
  ring

lemma round_end (β : ℝ) (h : i = q * (k+1) + j) :
    ((i : ℝ) + 1) * β / (k+1) = (j + 1) * β / (k+1) + q * β := by
  have e1 : ((i : ℝ) + 1) * β / (k+1) = i * β / (k+1) + β / (k+1) := by ring
  have e2 : ((j : ℝ) + 1) * β / (k+1) = j * β / (k+1) + β / (k+1) := by ring
  rw [e1, e2, round_start β h]
  ring

/-- The times of round `i` of the line lie in round `j` of the circle, if `i` is `j` plus full
periods. -/
lemma coe_mem_round (h : i = q * (k+1) + j) {t : ℝ}
    (ht : t ∈ Set.Ioc ((i : ℝ) * β / (k+1)) (((i : ℝ) + 1) * β / (k+1))) :
    (t : AddCircle β) ∈ round β k j := by
  rw [round_start β h, round_end β h] at ht
  unfold round
  exact ⟨t - q * β, ⟨by linarith [ht.1], by linarith [ht.2]⟩, coe_sub_periods t q⟩

lemma exists_time_of_mem_round (h : i = q * (k+1) + j) {θ : AddCircle β} (hθ : θ ∈ round β k j) :
    ∃ s ∈ Set.Ioc ((i : ℝ) * β / (k+1)) (((i : ℝ) + 1) * β / (k+1)), (s : AddCircle β) = θ := by
  obtain ⟨t, ht, rfl⟩ := hθ
  refine ⟨t + q * β, ?_, ?_⟩
  · rw [round_start β h, round_end β h]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have h1 := coe_sub_periods (β := β) (t + q * β) q
    rw [add_sub_cancel_right] at h1
    exact h1.symm

lemma eq_of_coe_eq [Fact (0 < β)] {a b s t : ℝ} (hlen : b - a ≤ β) (hs : s ∈ Set.Ioc a b)
    (ht : t ∈ Set.Ioc a b) (h : (s : AddCircle β) = (t : AddCircle β)) : s = t := by
  have hβ : 0 < β := Fact.out
  have h0 : ((s - t : ℝ) : AddCircle β) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (p := β)).mp h0
  rw [zsmul_eq_mul] at hz
  have h1 : (z : ℝ) * β < 1 * β := by rw [hz]; linarith [hs.1, hs.2, ht.1, ht.2]
  have h2 : (-1 : ℝ) * β < z * β := by rw [hz]; linarith [hs.1, hs.2, ht.1, ht.2]
  have h3 : (z : ℝ) < 1 := lt_of_mul_lt_mul_right h1 hβ.le
  have h4 : (-1 : ℝ) < z := lt_of_mul_lt_mul_right h2 hβ.le
  have h5 : z < 1 := by exact_mod_cast h3
  have h6 : -1 < z := by exact_mod_cast h4
  have h7 : z = 0 := by omega
  rw [h7, Int.cast_zero, zero_mul] at hz
  linarith

end Times

/-! ## The line of the origin -/

section Line

open ElboimSly.Interchange

variable {D : ℕ} {β : ℝ} [Fact (0 < β)] {ν : Measure (ElboimSly.RingSpace D β)}

lemma iterate_interchangePi (hν : ElboimSly.Good ν) (i : ℕ) :
    (ElboimSly.interchangePi ν β.toNNReal)^[i] 0 = fwdTraj hν 0 0 (i * β) := by
  have hβ : 0 < β := Fact.out
  induction i with
  | zero => rw [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, fwdTraj_self]
  | succ i ih =>
    have h1 := fwdTraj_restart hν 0 (a := 0) (c := i * β) (t := ((i + 1 : ℕ) : ℝ) * β)
      (mul_nonneg (Nat.cast_nonneg i) hβ.le) (by push_cast; linarith)
    have h2 := fwdTraj_add_zsmul hν (fwdTraj hν 0 0 (i * β)) 0 (i : ℤ) (t := β) hβ.le
    have e1 : (0 : ℝ) + ((i : ℤ) : ℝ) * β = i * β := by rw [Int.cast_natCast, zero_add]
    have e2 : β + ((i : ℤ) : ℝ) * β = ((i + 1 : ℕ) : ℝ) * β := by push_cast; ring
    rw [e1, e2] at h2
    rw [Function.iterate_succ_apply', ih, interchangePi_eq hν, Real.coe_toNNReal β hβ.le, h1, h2]

/-- If the line of the origin is at the origin after `K` periods, then it is periodic. -/
lemma fwdTraj_periodic (hν : ElboimSly.Good ν) {K : ℕ} (hK : fwdTraj hν 0 0 (K * β) = 0) {t : ℝ}
    (ht : 0 ≤ t) : fwdTraj hν 0 0 (t + K * β) = fwdTraj hν 0 0 t := by
  have hβ : 0 < β := Fact.out
  have h1 := fwdTraj_restart hν 0 (a := 0) (c := K * β) (t := t + K * β)
    (mul_nonneg (Nat.cast_nonneg K) hβ.le) (by linarith)
  have h2 := fwdTraj_add_zsmul hν 0 0 (K : ℤ) (t := t) ht
  rw [Int.cast_natCast, zero_add] at h2
  rw [h1, hK, h2]

lemma fwdTraj_mem_sites (hν : ElboimSly.Good ν) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : fwdTraj hν 0 0 (K * β) = 0) {t : ℝ} (ht : 0 ≤ t) :
    fwdTraj hν 0 0 t ∈ fwdTraj hν 0 0 '' Set.Icc 0 (K * β) := by
  have hβ : 0 < β := Fact.out
  have hL : 0 < (K : ℝ) * β := mul_pos (by exact_mod_cast hK1) hβ
  have key : ∀ q : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ ((q : ℝ) + 1) * (K * β) →
      fwdTraj hν 0 0 t ∈ fwdTraj hν 0 0 '' Set.Icc 0 (K * β) := by
    intro q
    induction q with
    | zero =>
      intro t h0 h1
      rw [Nat.cast_zero, zero_add, one_mul] at h1
      exact ⟨t, ⟨h0, h1⟩, rfl⟩
    | succ q ih =>
      intro t h0 h1
      rcases le_or_gt t (K * β) with h | h
      · exact ⟨t, ⟨h0, h⟩, rfl⟩
      · push_cast at h1
        have h2 := ih (t - K * β) (by linarith) (by linarith)
        have h3 := fwdTraj_periodic hν hK (t := t - K * β) (by linarith)
        rw [sub_add_cancel] at h3
        rw [h3]
        exact h2
  obtain ⟨q, hq⟩ := exists_nat_gt (t / (K * β))
  rw [div_lt_iff₀ hL] at hq
  exact key q t ht (by linarith)

/-- A line waits until the only ring at its site, crosses the edge, and waits again. -/
lemma path_after_ring (hP : PathInARound D) {a b s : ℝ} {f : ℝ → Fin D → ℤ}
    (hf : IsPathOn ν a b f) (hs : s ∈ Set.Ioc a b) {g : ElboimSly.Edge D} {w : Fin D → ℤ}
    (hg : g.1 = s(f a, w)) (hr : ElboimSly.Rings ν g s)
    (hbefore : ∀ t ∈ Set.Ioc a b, t < s → ∀ e : ElboimSly.Edge D, e.Mem (f a) →
      ¬ ElboimSly.Rings ν e t)
    (hafter : ∀ t ∈ Set.Ioc a b, s < t → ∀ e : ElboimSly.Edge D, e.Mem (f s) →
      ¬ ElboimSly.Rings ν e t) : f b = w := by
  have hconst : ∀ t ∈ Set.Ioo a s, f t = f a := by
    intro t ht
    have htb : t ≤ b := ht.2.le.trans hs.2
    exact (hP β ν a t f ht.1 (hf.mono le_rfl htb)).1
      (fun u hu e he => hbefore u ⟨hu.1, hu.2.trans htb⟩ (hu.2.trans_lt ht.2) e he)
      t ⟨ht.1.le, le_rfl⟩
  have hleft : IsLeftLimitAbove a f s (f a) := by
    filter_upwards [self_mem_nhdsWithin (a := s) (s := Set.Iio s)] with u hu hau
    exact hconst u ⟨hau, hu⟩
  have hmem : g.Mem (f a) := by
    unfold ElboimSly.Edge.Mem
    rw [hg]
    exact Sym2.mem_mk_left _ _
  have hw : f s = w :=
    Sym2.congr_right.mp (((hf.2.2.2 s hs (f a) hleft).1 g hmem hr).symm.trans hg)
  rcases eq_or_lt_of_le hs.2 with h | h
  · rw [← h]
    exact hw
  · exact ((hP β ν s b f h (hf.mono hs.1.le le_rfl)).1
      (fun u hu e he => hafter u ⟨hs.1.trans hu.1, hu.2⟩ hu.1 e he) b ⟨h.le, le_rfl⟩).trans hw

end Line

/-! ## Ticks of a round -/

section Ticks

variable {d n k : ℕ}

/-- The tick of the directed edge `e` in round `j`. -/
noncomputable def tickOf (j : Fin (k+1)) (e : DirEdge d n) : Tick d n k :=
  ⟨j.val * edgeCount d n + ((edgeAt d n).symm e).val, by
    rw [lastTick_succ]
    calc j.val * edgeCount d n + ((edgeAt d n).symm e).val
        < j.val * edgeCount d n + edgeCount d n := Nat.add_lt_add_left (Fin.isLt _) _
      _ = (j.val + 1) * edgeCount d n := (Nat.succ_mul _ _).symm
      _ ≤ (k+1) * edgeCount d n := Nat.mul_le_mul_right _ j.isLt⟩

lemma tickOf_div (j : Fin (k+1)) (e : DirEdge d n) :
    (tickOf j e).val / edgeCount d n = j.val := by
  show (j.val * edgeCount d n + ((edgeAt d n).symm e).val) / edgeCount d n = j.val
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (NeZero.pos (edgeCount d n)),
    Nat.div_eq_of_lt (Fin.isLt _), Nat.zero_add]

lemma edgeAt_tickOf (j : Fin (k+1)) (e : DirEdge d n) :
    edgeAt d n (Fin.ofNat (edgeCount d n) (tickOf j e).val) = e := by
  have h : Fin.ofNat (edgeCount d n) (tickOf j e).val = (edgeAt d n).symm e := by
    apply Fin.ext
    show (j.val * edgeCount d n + ((edgeAt d n).symm e).val) % edgeCount d n =
      ((edgeAt d n).symm e).val
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Fin.isLt _)]
  rw [h, Equiv.apply_symm_apply]

lemma exists_eq_tickOf {t : Tick d n k} {j : Fin (k+1)} (h : t.val / edgeCount d n = j.val) :
    ∃ e : DirEdge d n, t = tickOf j e := by
  refine ⟨edgeAt d n (Fin.ofNat (edgeCount d n) t.val), Fin.ext ?_⟩
  show t.val = j.val * edgeCount d n +
    ((edgeAt d n).symm (edgeAt d n (Fin.ofNat (edgeCount d n) t.val))).val
  rw [Equiv.symm_apply_apply, ← h, Nat.mul_comm]
  exact (Nat.div_add_mod t.val (edgeCount d n)).symm

lemma tickSet_tickOf (β : ℝ) (j : Fin (k+1)) (e : DirEdge d n) :
    tickSet d n k β (tickOf j e) =
      ({direction e} : Set Bool) ×ˢ
        (({gridEdge e} : Set (ElboimSly.Edge (d+1))) ×ˢ round β k j.val) := by
  show ({direction (edgeAt d n (Fin.ofNat (edgeCount d n) (tickOf j e).val))} : Set Bool) ×ˢ
      (({gridEdge (edgeAt d n (Fin.ofNat (edgeCount d n) (tickOf j e).val))} :
        Set (ElboimSly.Edge (d+1))) ×ˢ round β k ((tickOf j e).val / edgeCount d n)) = _
  rw [edgeAt_tickOf, tickOf_div]

lemma coins_eq_true_iff {β : ℝ} (m : Measure (Bool × ElboimSly.RingSpace (d+1) β))
    (t : Tick d n k) : coins d n k β m t = true ↔ 1 ≤ m (tickSet d n k β t) := by
  unfold coins
  exact @decide_eq_true_iff _ _

lemma startAt_tickOf (j : Fin (k+1)) (e : DirEdge d n) :
    startAt d n (tickOf j e).val = e.val.1 := by
  unfold startAt
  rw [edgeAt_tickOf]

lemma endAt_tickOf (j : Fin (k+1)) (e : DirEdge d n) :
    endAt d n (tickOf j e).val = e.val.2 := by
  unfold endAt
  rw [edgeAt_tickOf]

end Ticks

/-! ## One round -/

/-- **One round.** Let `f` be a line of the stirring during round `i`, inside the inner cube, and
let the round contain at most one ring in the cube. Then the line on the mesh that begins the round
at the site of `f` ends it at the site of `f`, and in between it is at one of these two sites. -/
theorem line_in_round {d n k : ℕ} (hR : RoundOnTheMesh d) (hP : PathInARound (d+1)) {β : ℝ}
    [Fact (0 < β)] {m : Measure (Bool × ElboimSly.RingSpace (d+1) β)}
    (hν : ElboimSly.Good (m.map Prod.snd))
    (hint : ∀ t : Tick d n k, ∃ i : ℕ, m (tickSet d n k β t) = i)
    {i q : ℕ} {j : Fin (k+1)} (hi : i = q * (k+1) + j.val)
    (hone : ∀ e f : DirEdge d n, ∀ θ ∈ round β k j.val, ∀ θ' ∈ round β k j.val,
      θ ∈ ElboimSly.ringSet (m.map Prod.snd) (gridEdge e) →
        θ' ∈ ElboimSly.ringSet (m.map Prod.snd) (gridEdge f) →
          θ = θ' ∧ gridEdge e = gridEdge f)
    {a b : ℝ} (ha : a = (i : ℝ) * β / (k+1)) (hb : b = ((i : ℝ) + 1) * β / (k+1))
    {f : ℝ → Fin (d+1) → ℤ} (hf : ElboimSly.Interchange.IsPathOn (m.map Prod.snd) a b f)
    (hin : ∀ t ∈ Set.Icc a b, f t ∈ inner d n) {x y : Slot d n}
    (hx : x.1.val = f a) (hy : y.1.val = f b) :
    (∀ r ≤ edgeCount d n,
      ((meshPerm d n k (coins d n k β m) ^ r) (firstTick d n k j, x)).2 = x ∨
        ((meshPerm d n k (coins d n k β m) ^ r) (firstTick d n k j, x)).2 = y) ∧
    (meshPerm d n k (coins d n k β m) ^ edgeCount d n) (firstTick d n k j, x) =
      (firstTick d n k (finRotate (k+1) j), y) := by
  have hβ : 0 < β := Fact.out
  have hlen : b = a + β / (k+1) := by rw [ha, hb]; ring
  have hpos : 0 < β / ((k : ℝ) + 1) := div_pos hβ (by positivity)
  have hle : β / ((k : ℝ) + 1) ≤ β :=
    div_le_self hβ.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hab : a < b := by linarith
  have hto : ∀ t ∈ Set.Ioc a b, (t : AddCircle β) ∈ round β k j.val := fun t ht =>
    coe_mem_round hi (by rw [← ha, ← hb]; exact ht)
  have hina : f a ∈ inner d n := hin a ⟨le_rfl, hab.le⟩
  -- a ring at a site of the inner cube is a ring in the cube
  have hnear : ∀ z ∈ inner d n, ∀ t ∈ Set.Ioc a b, ∀ g : ElboimSly.Edge (d+1), g.Mem z →
      ElboimSly.Rings (m.map Prod.snd) g t → ∃ e : DirEdge d n, gridEdge e = g ∧
        (t : AddCircle β) ∈ ElboimSly.ringSet (m.map Prod.snd) (gridEdge e) := by
    intro z hz t _ g hg hr
    obtain ⟨e, he⟩ := exists_dirEdge hz hg
    exact ⟨e, he, by rw [he]; exact hr⟩
  have hcoin : ∀ e : DirEdge d n, coins d n k β m (tickOf j e) = true ↔
      1 ≤ m (({direction e} : Set Bool) ×ˢ
        (({gridEdge e} : Set (ElboimSly.Edge (d+1))) ×ˢ round β k j.val)) := fun e => by
    rw [coins_eq_true_iff, tickSet_tickOf]
  by_cases hring : ∃ e : DirEdge d n, ∃ θ ∈ round β k j.val,
      θ ∈ ElboimSly.ringSet (m.map Prod.snd) (gridEdge e)
  · obtain ⟨e₀, θ₀, hθ₀, hr₀⟩ := hring
    -- the coin of one direction shows the ring
    obtain ⟨e₁, he₁, hc₁⟩ : ∃ e₁ : DirEdge d n, gridEdge e₁ = gridEdge e₀ ∧
        coins d n k β m (tickOf j e₁) = true := by
      obtain ⟨c, hc⟩ := exists_direction_of_ring hθ₀ hr₀ (fun c => by
        obtain ⟨e, he, hdir⟩ := exists_direction e₀ c
        obtain ⟨l, hl⟩ := hint (tickOf j e)
        rw [tickSet_tickOf, he, hdir] at hl
        exact ⟨l, hl⟩)
      obtain ⟨e, he, hdir⟩ := exists_direction e₀ c
      refine ⟨e, he, (hcoin e).mpr ?_⟩
      rw [he, hdir]
      exact hc
    -- and no other coin of this round does
    have huniq : ∀ t : Tick d n k, t.val / edgeCount d n = j.val →
        coins d n k β m t = true → t = tickOf j e₁ := by
      intro t ht hct
      obtain ⟨e, he⟩ := exists_eq_tickOf ht
      rw [he] at hct
      have h1 := (hcoin e).mp hct
      obtain ⟨θ, hθ, hr⟩ := exists_ring_of_one_le hν h1
      have h2 : gridEdge e = gridEdge e₀ := (hone e e₀ θ hθ θ₀ hθ₀ hr hr₀).2
      have h3 : direction e = direction e₁ := by
        by_contra hne
        have h4 := (hcoin e₁).mp hc₁
        rw [h2] at h1
        rw [he₁] at h4
        exact not_both_directions hν hne
          (fun η hη hrη => (hone e₀ e₀ η hη θ₀ hθ₀ hrη hr₀).1) h1 h4
      rw [he, eq_of_direction (h2.trans he₁.symm) h3]
    have hcomb := (hR n k (coins d n k β m) j x).2 (tickOf j e₁) (tickOf_div j e₁) hc₁ huniq
    -- the time of the ring on the line
    obtain ⟨s, hs, hsθ⟩ : ∃ s ∈ Set.Ioc a b, (s : AddCircle β) = θ₀ := by
      rw [ha, hb]
      exact exists_time_of_mem_round hi hθ₀
    have hrs : ElboimSly.Rings (m.map Prod.snd) (gridEdge e₁) s := by
      show (s : AddCircle β) ∈ ElboimSly.ringSet (m.map Prod.snd) (gridEdge e₁)
      rw [hsθ, he₁]
      exact hr₀
    have honly : ∀ z ∈ inner d n, ∀ t ∈ Set.Ioc a b, ∀ g : ElboimSly.Edge (d+1), g.Mem z →
        ElboimSly.Rings (m.map Prod.snd) g t → t = s ∧ g = gridEdge e₁ := by
      intro z hz t ht g hg hr
      obtain ⟨e, he, hre⟩ := hnear z hz t ht g hg hr
      obtain ⟨h1, h2⟩ := hone e e₀ _ (hto t ht) θ₀ hθ₀ hre hr₀
      exact ⟨eq_of_coe_eq (by linarith) ht hs (h1.trans hsθ.symm),
        he.symm.trans (h2.trans he₁.symm)⟩
    have hins : f s ∈ inner d n := hin s ⟨hs.1.le, hs.2⟩
    have hbefore : ∀ t ∈ Set.Ioc a b, t < s → ∀ e : ElboimSly.Edge (d+1), e.Mem (f a) →
        ¬ ElboimSly.Rings (m.map Prod.snd) e t := fun t ht hts g hg hr =>
      hts.ne (honly _ hina t ht g hg hr).1
    have hafter : ∀ t ∈ Set.Ioc a b, s < t → ∀ e : ElboimSly.Edge (d+1), e.Mem (f s) →
        ¬ ElboimSly.Rings (m.map Prod.snd) e t := fun t ht hst g hg hr =>
      hst.ne' (honly _ hins t ht g hg hr).1
    -- the ring moves the slot of `f a` to the slot of `f b`
    have hswap : ∀ inst : DecidableEq (Slot d n),
        @Equiv.swap (Slot d n) inst (startAt d n (tickOf j e₁).val) (endAt d n (tickOf j e₁).val) x
          = y := by
      intro inst
      rw [startAt_tickOf, endAt_tickOf]
      by_cases hxs : x = e₁.val.1
      · have hval : (gridEdge e₁).1 = s(f a, e₁.val.2.1.val) :=
          (gridEdge_val e₁).trans (by rw [← hx, hxs])
        have h := path_after_ring hP hf hs hval hrs hbefore hafter
        rw [hxs, Equiv.swap_apply_left]
        exact slot_ext (h.symm.trans hy.symm)
      · by_cases hxe : x = e₁.val.2
        · have hval : (gridEdge e₁).1 = s(f a, e₁.val.1.1.val) :=
            (gridEdge_val e₁).trans (Sym2.eq_swap.trans (by rw [← hx, hxe]))
          have h := path_after_ring hP hf hs hval hrs hbefore hafter
          rw [hxe, Equiv.swap_apply_right]
          exact slot_ext (h.symm.trans hy.symm)
        · rw [Equiv.swap_apply_of_ne_of_ne hxs hxe]
          have h : f b = f a := (hP β (m.map Prod.snd) a b f hab hf).1 (fun t ht g hg hr => by
            have hge := (honly _ hina t ht g hg hr).2
            have hmem : f a ∈ s(e₁.val.1.1.val, e₁.val.2.1.val) := by
              rw [hge] at hg
              exact hg
            rcases Sym2.mem_iff.mp hmem with h | h
            · exact hxs (slot_ext (hx.trans h))
            · exact hxe (slot_ext (hx.trans h))) b ⟨hab.le, le_rfl⟩
          exact slot_ext (hx.trans (h.symm.trans hy.symm))
    refine ⟨fun r hr => ?_, hcomb.2.trans (congrArg (Prod.mk _) (hswap _))⟩
    rcases hcomb.1 r hr with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans (hswap _))
  · have hfalse : ∀ t : Tick d n k, t.val / edgeCount d n = j.val →
        coins d n k β m t = false := by
      intro t ht
      obtain ⟨e, he⟩ := exists_eq_tickOf ht
      rw [he]
      refine Bool.eq_false_iff.mpr fun hc => ?_
      obtain ⟨θ, hθ, hr⟩ := exists_ring_of_one_le hν ((hcoin e).mp hc)
      exact hring ⟨e, θ, hθ, hr⟩
    have hcomb := (hR n k (coins d n k β m) j x).1 hfalse
    have hfb : f b = f a := (hP β (m.map Prod.snd) a b f hab hf).1 (fun t ht g hg hr => by
      obtain ⟨e, -, hre⟩ := hnear _ hina t ht g hg hr
      exact hring ⟨e, _, hto t ht, hre⟩) b ⟨hab.le, le_rfl⟩
    have hxy : x = y := slot_ext (hx.trans (hfb.symm.trans hy.symm))
    exact ⟨fun r hr => Or.inl (hcomb.1 r hr), hcomb.2.trans (congrArg (Prod.mk _) hxy)⟩

/-! ## All rounds -/

/-- **A finite cycle of the origin stays inside every large cube, on every fine mesh.** -/
theorem linesOnTheMesh (d : ℕ) (h1 : OneRingPerRound d) (h2 : RoundOnTheMesh d)
    (h3 : PathInARound (d+1)) : LinesOnTheMesh d := by
  intro β _ m hm hint
  obtain ⟨hν, K, hK1, hK⟩ := hm
  have hβ : 0 < β := Fact.out
  have hK' : ElboimSly.Interchange.fwdTraj hν 0 0 (K * β) = 0 := by
    rw [← iterate_interchangePi hν K]
    exact hK
  obtain ⟨n₀, hn₀⟩ := exists_box (h3 β (m.map Prod.snd) 0 (K * β) _
    (mul_pos (by exact_mod_cast hK1) hβ)
    (ElboimSly.Interchange.fwdTraj_isPathOn hν 0 0 (K * β))).2.2
  refine ⟨n₀, fun n hn => ?_⟩
  filter_upwards [h1 β (m.map Prod.snd) hν n] with k hk
  -- the line of the origin, and its slot at the beginning of each round
  obtain ⟨f, hf0, hfpath, hin⟩ : ∃ f : ℝ → Fin (d+1) → ℤ, f 0 = 0 ∧
      (∀ b, ElboimSly.Interchange.IsPathOn (m.map Prod.snd) 0 b f) ∧
        ∀ t, 0 ≤ t → f t ∈ inner d n :=
    ⟨ElboimSly.Interchange.fwdTraj hν 0 0, ElboimSly.Interchange.fwdTraj_self hν 0 0,
      fun b => ElboimSly.Interchange.fwdTraj_isPathOn hν 0 0 b,
      fun t ht => hn₀ n hn _ (fwdTraj_mem_sites hν hK1 hK' ht)⟩
  have htime : ∀ i : ℕ, 0 ≤ (i : ℝ) * β / (k+1) := fun i =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg i) hβ.le) (by positivity)
  obtain ⟨slot, hslot⟩ : ∃ slot : ℕ → Slot d n,
      ∀ i : ℕ, (slot i).1.val = f ((i : ℝ) * β / (k+1)) :=
    ⟨fun i => (⟨f ((i : ℝ) * β / (k+1)), inner_subset_cube (hin _ (htime i))⟩, ()), fun _ => rfl⟩
  have hslotin : ∀ i : ℕ, (slot i).1.val ∈ inner d n := fun i => by
    rw [hslot]
    exact hin _ (htime i)
  obtain ⟨π, hπ₀⟩ : ∃ π, π = meshPerm d n k (coins d n k β m) := ⟨_, rfl⟩
  have hstep : ∀ (i q : ℕ) (j : Fin (k+1)), i = q * (k+1) + j.val →
      (∀ r ≤ edgeCount d n, ((π ^ r) (firstTick d n k j, slot i)).2 = slot i ∨
        ((π ^ r) (firstTick d n k j, slot i)).2 = slot (i+1)) ∧
      (π ^ edgeCount d n) (firstTick d n k j, slot i) =
        (firstTick d n k (finRotate (k+1) j), slot (i+1)) := by
    intro i q j hi
    rw [hπ₀]
    have hend : (slot (i+1)).1.val = f (((i : ℝ) + 1) * β / (k+1)) := by
      rw [hslot, Nat.cast_add, Nat.cast_one]
    exact line_in_round h2 h3 hν (hint n k) hi (hk j.val (Nat.lt_succ_iff.mp j.isLt)) rfl rfl
      ((hfpath _).mono (htime i) le_rfl) (fun t ht => hin t ((htime i).trans ht.1)) (hslot i) hend
  have hrounds : ∀ i : ℕ, ∃ (q : ℕ) (j : Fin (k+1)), i = q * (k+1) + j.val ∧
      (π ^ (i * edgeCount d n)) ((0 : Tick d n k), originSlot d n) =
        (firstTick d n k j, slot i) := by
    intro i
    induction i with
    | zero =>
      refine ⟨0, 0, by simp, ?_⟩
      rw [Nat.zero_mul, pow_zero, Equiv.Perm.one_apply]
      refine Prod.ext (Fin.ext ?_) (slot_ext ?_)
      · show ((0 : Tick d n k) : ℕ) = ((0 : Fin (k+1)) : ℕ) * edgeCount d n
        simp
      · show (0 : Fin (d+1) → ℤ) = (slot 0).1.val
        rw [hslot, Nat.cast_zero, zero_mul, zero_div, hf0]
    | succ i ih =>
      obtain ⟨q, j, hi, hπ⟩ := ih
      have hnext : (π ^ ((i+1) * edgeCount d n)) ((0 : Tick d n k), originSlot d n) =
          (firstTick d n k (finRotate (k+1) j), slot (i+1)) := by
        rw [Nat.succ_mul, Nat.add_comm, pow_add, Equiv.Perm.mul_apply, hπ]
        exact (hstep i q j hi).2
      by_cases hj : j = Fin.last k
      · have hv : ((finRotate (k+1) j : Fin (k+1)) : ℕ) = 0 := (coe_finRotate j).trans (if_pos hj)
        have hjk : j.val = k := congrArg Fin.val hj
        refine ⟨q + 1, finRotate (k+1) j, ?_, hnext⟩
        calc i + 1 = q * (k+1) + k + 1 := by rw [hi, hjk]
          _ = (q + 1) * (k+1) + 0 := by ring
          _ = (q + 1) * (k+1) + ((finRotate (k+1) j : Fin (k+1)) : ℕ) := by rw [hv]
      · have hv : ((finRotate (k+1) j : Fin (k+1)) : ℕ) = j.val + 1 :=
          (coe_finRotate j).trans (if_neg hj)
        refine ⟨q, finRotate (k+1) j, ?_, hnext⟩
        calc i + 1 = q * (k+1) + j.val + 1 := by rw [← hi]
          _ = q * (k+1) + (j.val + 1) := Nat.add_assoc _ _ _
          _ = q * (k+1) + ((finRotate (k+1) j : Fin (k+1)) : ℕ) := by rw [hv]
  unfold Inside
  rintro ⟨N, hN⟩
  rw [← hπ₀] at hN
  have hE : 0 < edgeCount d n := NeZero.pos _
  obtain ⟨q, j, hi, hπ⟩ := hrounds (N / edgeCount d n)
  have hNsplit : N % edgeCount d n + N / edgeCount d n * edgeCount d n = N := by
    rw [Nat.mul_comm]
    exact Nat.mod_add_div N (edgeCount d n)
  have hpow : (π ^ N) ((0 : Tick d n k), originSlot d n) =
      (π ^ (N % edgeCount d n)) (firstTick d n k j, slot (N / edgeCount d n)) := by
    rw [← hπ, ← Equiv.Perm.mul_apply, ← pow_add, hNsplit]
  have hout : ((π ^ N) ((0 : Tick d n k), originSlot d n)).2.1.val ∉ inner d n := hN
  apply hout
  rw [hpow]
  rcases (hstep _ q j hi).1 (N % edgeCount d n) (Nat.mod_lt _ hE).le with h | h
  · rw [h]
    exact hslotin _
  · rw [h]
    exact hslotin _

end EndlessLoops
