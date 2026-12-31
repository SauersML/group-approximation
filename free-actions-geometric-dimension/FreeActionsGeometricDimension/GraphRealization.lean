/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import FreeActionsGeometricDimension.Cut
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Lifting

/-!
# A graph is contractible exactly if it is a tree

A simplicial complex on the set `V` is a set `F` of finite subsets of `V`, its simplices.  A point
of its realization has barycentric coordinates: nonnegative numbers on the vertices of a simplex,
with sum `1`.  The topology is the weak one.

`contractibleSpace_iff`: if all simplices have at most two vertices, then the realization is
contractible exactly if the graph `skeleton F` is a tree on the vertices of `F`.

* A tree is contractible: every point slides to the root, at a speed proportional to its distance.
* In a contractible space every map to the circle lifts to the line.  Send one edge once around the
  circle and all the rest to `1`.  The lift grows by `2π` along this edge and is constant along
  each other edge, so no other way joins the ends of the edge.
-/

@[expose] public section

set_option autoImplicit false

namespace FreeActionsGeometricDimension

open SimpleGraph Topology
open scoped unitInterval

/-! ### The weak topology -/

section Weak

variable {V P Y Z : Type*}

/-- The weak topology on a set of points with coordinates `c` and finite supports `S`: a set is open
if for every finite `s` its trace on the points with support in `s` is open there. -/
@[reducible]
def weakTopology (c : P → V → ℝ) (S : P → Finset V) : TopologicalSpace P :=
  ⨆ s : Finset V, TopologicalSpace.coinduced (Subtype.val : {v : P // S v ⊆ s} → P)
    (TopologicalSpace.induced (fun (v : {v : P // S v ⊆ s}) (p : V) => c v.1 p) inferInstance)

variable {c : P → V → ℝ} {S : P → Finset V}

theorem continuous_to_weak [tZ : TopologicalSpace Z] {u : Z → P} (s : Finset V)
    (hs : ∀ z, S (u z) ⊆ s) (hc : ∀ p, Continuous fun z => c (u z) p) :
    Continuous[tZ, weakTopology c S] u := by
  have h1 : Continuous[tZ, TopologicalSpace.induced
      (fun (v : {v : P // S v ⊆ s}) (p : V) => c v.1 p) inferInstance]
      fun z => (⟨u z, hs z⟩ : {v : P // S v ⊆ s}) :=
    continuous_induced_rng.2 (continuous_pi hc)
  have h2 := coinduced_mono (f := (Subtype.val : {v : P // S v ⊆ s} → P))
    (continuous_iff_coinduced_le.1 h1)
  rw [coinduced_compose] at h2
  exact continuous_iff_coinduced_le.2 (h2.trans (le_iSup (fun s : Finset V =>
    TopologicalSpace.coinduced (Subtype.val : {v : P // S v ⊆ s} → P) (TopologicalSpace.induced
      (fun (v : {v : P // S v ⊆ s}) (p : V) => c v.1 p) inferInstance)) s))

/-- A map from `P` is continuous if it is continuous on the points with support in `s`, for each
finite `s` and each topology for which the coordinates are continuous. -/
theorem continuous_from_weak [tY : TopologicalSpace Y] {f : P → Y}
    (h : ∀ (s : Finset V) (_ : TopologicalSpace {v : P // S v ⊆ s}),
      (∀ p, Continuous fun v : {v : P // S v ⊆ s} => c v.1 p) →
        Continuous fun v : {v : P // S v ⊆ s} => f v.1) :
    Continuous[weakTopology c S, tY] f := by
  refine continuous_iSup_dom.2 fun s => continuous_coinduced_dom.2 ?_
  letI t : TopologicalSpace {v : P // S v ⊆ s} :=
    TopologicalSpace.induced (fun (v : {v : P // S v ⊆ s}) (p : V) => c v.1 p) inferInstance
  have h1 : Continuous fun (v : {v : P // S v ⊆ s}) (p : V) => c v.1 p := continuous_induced_dom
  exact h s t fun p => (continuous_apply p).comp h1

end Weak

/-! ### The realization of a complex -/

variable {V : Type*}

/-- The set `F` of finite sets is a simplicial complex. -/
structure IsComplex (F : Set (Finset V)) : Prop where
  nonempty_of_mem : ∀ s ∈ F, s.Nonempty
  mem_of_subset : ∀ s ∈ F, ∀ t ⊆ s, t.Nonempty → t ∈ F

/-- A point of the complex `F`, by its barycentric coordinates. -/
@[ext]
structure Realization (F : Set (Finset V)) where
  /-- The barycentric coordinates. -/
  coord : V →₀ ℝ
  nonneg : ∀ p, 0 ≤ coord p
  sum_eq_one : (coord.sum fun _ r => r) = 1
  support_mem : coord.support ∈ F

/-- The weak topology. -/
instance (F : Set (Finset V)) : TopologicalSpace (Realization F) :=
  weakTopology (fun v p => v.coord p) fun v => v.coord.support

/-- The graph of the pairs of vertices that lie in one simplex. -/
def skeleton (F : Set (Finset V)) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ s ∈ F, a ∈ s ∧ b ∈ s
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ h1 => ⟨h1.1, h1.2.2, h1.2.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem skeleton_adj {F : Set (Finset V)} {a b : V} :
    (skeleton F).Adj a b ↔ a ≠ b ∧ ∃ s ∈ F, a ∈ s ∧ b ∈ s := Iff.rfl

namespace Realization

variable {F : Set (Finset V)}

theorem coord_eq_one {v : Realization F} {q : V} (h : ∀ p ∈ v.coord.support, p = q) :
    v.coord q = 1 := by
  have h1 : (v.coord.sum fun _ r => r) = v.coord q :=
    Finset.sum_eq_single q (fun b hb hne => (hne (h b hb)).elim)
      fun hq => Finsupp.notMem_support_iff.1 hq
  exact h1.symm.trans v.sum_eq_one

theorem coord_add_coord {v : Realization F} {p q : V} (hpq : p ≠ q)
    (h : ∀ x ∈ v.coord.support, x = p ∨ x = q) : v.coord p + v.coord q = 1 := by
  classical
  have h2 : v.coord.support ⊆ {p, q} := fun x hx => by
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact h x hx
  have h3 := (Finsupp.sum_of_support_subset v.coord h2 (fun _ r => r) fun _ _ => rfl).trans
    (Finset.sum_pair hpq)
  exact h3.symm.trans v.sum_eq_one

theorem continuous_of_coord {Z : Type*} [TopologicalSpace Z] {u : Z → Realization F} (s : Finset V)
    (hs : ∀ z, (u z).coord.support ⊆ s) (hc : ∀ p, Continuous fun z => (u z).coord p) :
    Continuous u :=
  continuous_to_weak (c := fun (v : Realization F) p => v.coord p)
    (S := fun v => v.coord.support) s hs hc

/-- A map from the realization is continuous if on each closed simplex it is a continuous function
of one coordinate.  This is all that is needed for graphs. -/
theorem continuous_of_cells {Y : Type*} [TopologicalSpace Y] {f : Realization F → Y}
    (h : ∀ ρ ∈ F, ∃ (q : V) (ψ : ℝ → Y), Continuous ψ ∧
      ∀ v : Realization F, v.coord.support ⊆ ρ → f v = ψ (v.coord q)) : Continuous f := by
  classical
  refine continuous_from_weak (c := fun (v : Realization F) p => v.coord p)
    (S := fun v => v.coord.support) fun s _ hc => ?_
  have h1 : ∀ ρ : Finset V,
      IsClosed {z : {v : Realization F // v.coord.support ⊆ s} | z.1.coord.support ⊆ ρ} := by
    intro ρ
    have h2 : {z : {v : Realization F // v.coord.support ⊆ s} | z.1.coord.support ⊆ ρ}
        = ⋂ p : {p : V // p ∉ ρ}, {z | z.1.coord p.1 = 0} := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      exact ⟨fun h3 p => by_contra fun h4 => p.2 (h3 (Finsupp.mem_support_iff.2 h4)),
        fun h3 p hp => by_contra fun h4 => Finsupp.mem_support_iff.1 hp (h3 ⟨p, h4⟩)⟩
    rw [h2]
    exact isClosed_iInter fun p => isClosed_eq (hc p.1) continuous_const
  refine (locallyFinite_of_finite fun ρ : {ρ : Finset V // ρ ∈ s.powerset.filter (· ∈ F)} =>
    {z : {v : Realization F // v.coord.support ⊆ s} | z.1.coord.support ⊆ ρ.1}).continuous
      ?_ (fun ρ => h1 ρ.1) fun ρ => ?_
  · exact Set.eq_univ_of_forall fun z => Set.mem_iUnion.2 ⟨⟨z.1.coord.support, Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 z.2, z.1.support_mem⟩⟩, Finset.Subset.refl z.1.coord.support⟩
  · obtain ⟨q, ψ, h2, h3⟩ := h ρ.1 (Finset.mem_filter.1 ρ.2).2
    exact (h2.comp (hc q)).continuousOn.congr fun z hz => h3 z.1 hz

/-! ### Points on edges -/

theorem single_apply_if [DecidableEq V] (a p : V) (r : ℝ) :
    Finsupp.single a r p = if a = p then r else 0 := by
  rw [Finsupp.single_apply]
  split_ifs <;> simp_all

/-- The number `s`, moved into the interval from `0` to `1`. -/
noncomputable def clamp (s : ℝ) : ℝ := max 0 (min 1 s)

theorem clamp_nonneg (s : ℝ) : 0 ≤ clamp s := le_max_left _ _

theorem clamp_le_one (s : ℝ) : clamp s ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem clamp_of_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : clamp s = s := by
  rw [clamp, min_eq_right h1, max_eq_right h0]

theorem continuous_clamp : Continuous clamp := by
  change Continuous fun s : ℝ => max 0 (min 1 s)
  exact continuous_const.max (continuous_const.min continuous_id)

open Classical in
/-- The point with the coordinates `1 - s` at `a` and `s` at `b`. -/
noncomputable def edge (F : Set (Finset V)) [Nonempty (Realization F)] (a b : V) (s : ℝ) :
    Realization F :=
  if h : ∃ v : Realization F, v.coord = Finsupp.single a (1 - clamp s) + Finsupp.single b (clamp s)
  then h.choose else Classical.arbitrary _

theorem coord_edge [Nonempty (Realization F)] (hF : IsComplex F) {a b : V}
    (hab : ∃ ρ ∈ F, a ∈ ρ ∧ b ∈ ρ) (s : ℝ) :
    (edge F a b s).coord = Finsupp.single a (1 - clamp s) + Finsupp.single b (clamp s) := by
  classical
  obtain ⟨ρ, hρ, ha, hb⟩ := hab
  have h1 : ((Finsupp.single a (1 - clamp s) + Finsupp.single b (clamp s) : V →₀ ℝ).sum
      fun _ r => r) = 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl, sub_add_cancel]
  have h2 : ∃ v : Realization F,
      v.coord = Finsupp.single a (1 - clamp s) + Finsupp.single b (clamp s) := by
    refine ⟨⟨_, fun p => ?_, h1, hF.mem_of_subset ρ hρ _ (fun p hp => ?_) ?_⟩, rfl⟩
    · rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      refine add_nonneg ?_ ?_
      · split_ifs
        · exact sub_nonneg.2 (clamp_le_one s)
        · exact le_rfl
      · split_ifs
        · exact clamp_nonneg s
        · exact le_rfl
    · rw [Finsupp.mem_support_iff, Finsupp.add_apply, single_apply_if,
        single_apply_if] at hp
      by_cases h3 : a = p
      · exact h3 ▸ ha
      · by_cases h4 : b = p
        · exact h4 ▸ hb
        · rw [if_neg h3, if_neg h4, add_zero] at hp
          exact (hp rfl).elim
    · rw [Finsupp.support_nonempty_iff]
      intro h3
      rw [h3, Finsupp.sum_zero_index] at h1
      exact zero_ne_one h1
  rw [edge, dif_pos h2]
  exact h2.choose_spec

theorem coord_edge_apply [DecidableEq V] [Nonempty (Realization F)] (hF : IsComplex F) {a b : V}
    (hab : ∃ ρ ∈ F, a ∈ ρ ∧ b ∈ ρ) (s : ℝ) (p : V) : (edge F a b s).coord p =
      (if a = p then 1 - clamp s else 0) + if b = p then clamp s else 0 := by
  rw [coord_edge hF hab, Finsupp.add_apply, single_apply_if, single_apply_if]

theorem mem_support_edge [Nonempty (Realization F)] (hF : IsComplex F) {a b : V}
    (hab : ∃ ρ ∈ F, a ∈ ρ ∧ b ∈ ρ) {s : ℝ} {p : V}
    (hp : p ∈ (edge F a b s).coord.support) : p = a ∨ p = b := by
  classical
  rw [Finsupp.mem_support_iff, coord_edge_apply hF hab] at hp
  by_cases h3 : a = p
  · exact Or.inl h3.symm
  · by_cases h4 : b = p
    · exact Or.inr h4.symm
    · rw [if_neg h3, if_neg h4, add_zero] at hp
      exact (hp rfl).elim

theorem continuous_edge [Nonempty (Realization F)] (hF : IsComplex F) {a b : V}
    (hab : ∃ ρ ∈ F, a ∈ ρ ∧ b ∈ ρ) :
    Continuous (edge F a b) := by
  classical
  refine continuous_of_coord {a, b} (fun s p hp => ?_) fun p => ?_
  · rw [Finset.mem_insert, Finset.mem_singleton]
    exact mem_support_edge hF hab hp
  · have h1 : (fun s => (edge F a b s).coord p) = fun s =>
        (if a = p then 1 - clamp s else 0) + if b = p then clamp s else 0 :=
      funext fun s => coord_edge_apply hF hab s p
    rw [h1]
    exact ((continuous_const.sub continuous_clamp).if_const _ continuous_const).add
      (continuous_clamp.if_const _ continuous_const)

/-- A point supported on `a` and `b` is the point of the edge with these coordinates. -/
theorem eq_edge [Nonempty (Realization F)] (hF : IsComplex F) {a b : V}
    (hab : ∃ ρ ∈ F, a ∈ ρ ∧ b ∈ ρ) {v : Realization F} {s : ℝ}
    (h : ∀ x ∈ v.coord.support, x = a ∨ x = b) (hs : clamp s = 1 - v.coord a)
    (hv : a = b → v.coord a = 1) : edge F a b s = v := by
  classical
  refine Realization.ext (Finsupp.ext fun p => ?_)
  rw [coord_edge_apply hF hab, hs]
  by_cases h1 : a = p
  · subst h1
    by_cases h2 : b = a
    · rw [if_pos rfl, if_pos h2, hv h2.symm]
      norm_num
    · rw [if_pos rfl, if_neg h2]
      ring
  · by_cases h2 : b = p
    · subst h2
      rw [if_neg h1, if_pos rfl, ← coord_add_coord h1 h]
      ring
    · rw [if_neg h1, if_neg h2, add_zero]
      refine (Finsupp.notMem_support_iff.1 fun h3 => ?_).symm
      rcases h p h3 with h4 | h4
      · exact h1 h4.symm
      · exact h2 h4.symm

/-- The vertex `a`, as a point. -/
noncomputable def vert (F : Set (Finset V)) [Nonempty (Realization F)] (a : V) : Realization F :=
  edge F a a 0

theorem eq_vert [Nonempty (Realization F)] (hF : IsComplex F) {a : V}
    (ha : ∃ ρ ∈ F, a ∈ ρ) {v : Realization F}
    (h : ∀ x ∈ v.coord.support, x = a) : vert F a = v :=
  eq_edge hF (ha.imp fun _ h1 => ⟨h1.1, h1.2, h1.2⟩) (fun x hx => Or.inl (h x hx))
    (by rw [coord_eq_one h, clamp_of_mem le_rfl zero_le_one, sub_self]) fun _ => coord_eq_one h

theorem mem_support_vert [Nonempty (Realization F)] (hF : IsComplex F) {a : V}
    (ha : ∃ ρ ∈ F, a ∈ ρ) {p : V}
    (hp : p ∈ (vert F a).coord.support) : p = a :=
  (mem_support_edge hF (ha.imp fun _ h1 => ⟨h1.1, h1.2, h1.2⟩) hp).elim id id

theorem edge_zero [Nonempty (Realization F)] (hF : IsComplex F) {a b : V}
    (hab : ∃ ρ ∈ F, a ∈ ρ ∧ b ∈ ρ) :
    edge F a b 0 = vert F a := by
  classical
  refine (eq_vert hF (hab.imp fun _ h => ⟨h.1, h.2.1⟩) fun x hx => ?_).symm
  rw [Finsupp.mem_support_iff, coord_edge_apply hF hab, clamp_of_mem le_rfl zero_le_one, ite_self,
    add_zero] at hx
  by_contra h1
  exact hx (if_neg fun h2 => h1 h2.symm)

theorem edge_one [Nonempty (Realization F)] (hF : IsComplex F) {a b : V}
    (hab : ∃ ρ ∈ F, a ∈ ρ ∧ b ∈ ρ) :
    edge F a b 1 = vert F b := by
  classical
  refine (eq_vert hF (hab.imp fun _ h => ⟨h.1, h.2.2⟩) fun x hx => ?_).symm
  rw [Finsupp.mem_support_iff, coord_edge_apply hF hab, clamp_of_mem zero_le_one le_rfl, sub_self,
    ite_self, zero_add] at hx
  by_contra h1
  exact hx (if_neg fun h2 => h1 h2.symm)

/-! ### A contractible graph is a tree -/

theorem mem_of_mem_pair {ρ : Finset V} (h2 : ρ.card ≤ 2) {a b x : V} (ha : a ∈ ρ) (hb : b ∈ ρ)
    (hab : a ≠ b) (hx : x ∈ ρ) : x = a ∨ x = b := by
  by_contra h
  rw [not_or] at h
  exact absurd (Finset.two_lt_card.2 ⟨a, ha, b, hb, x, hx, hab, fun h1 => h.1 h1.symm,
    fun h1 => h.2 h1.symm⟩) (not_lt.2 h2)

/-- A continuous map from a contractible space to `Bool` is constant. -/
theorem apply_eq_of_contractible {P : Type*} [TopologicalSpace P] [ContractibleSpace P]
    {f : P → Bool} (hf : Continuous f) (v w : P) : f v = f w := by
  obtain ⟨y, ⟨H⟩⟩ := id_nullhomotopic P
  have h : ∀ v, f v = f y := by
    intro v
    have h1 : Continuous fun t : I => f (H (t, v)) :=
      hf.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
    have h2 : f (H (0, v)) = f (H (1, v)) :=
      isPreconnected_univ.constant h1.continuousOn (Set.mem_univ 0) (Set.mem_univ 1)
    rw [H.apply_zero, H.apply_one] at h2
    exact h2
  exact (h v).trans (h w).symm

/-- The graph of a contractible complex is connected. -/
theorem reachable_of_contractible [ContractibleSpace (Realization F)] (hF : IsComplex F) {a b : V}
    (ha : ∃ ρ ∈ F, a ∈ ρ) (hb : ∃ ρ ∈ F, b ∈ ρ) : (skeleton F).Reachable a b := by
  classical
  obtain ⟨v₀, -⟩ := id_nullhomotopic (Realization F)
  haveI : Nonempty (Realization F) := ⟨v₀⟩
  let f : Realization F → Bool := fun v =>
    decide (∃ p ∈ v.coord.support, (skeleton F).Reachable a p)
  have hf : ∀ v, f v = true ↔ ∃ p ∈ v.coord.support, (skeleton F).Reachable a p :=
    fun v => decide_eq_true_iff
  have hf' : ∀ v, (¬∃ p ∈ v.coord.support, (skeleton F).Reachable a p) → f v = false :=
    fun v h => decide_eq_false h
  have h1 : Continuous f := by
    refine continuous_of_cells fun ρ hρ => ?_
    by_cases h : ∃ p ∈ ρ, (skeleton F).Reachable a p
    · refine ⟨a, fun _ => true, continuous_const, fun v hv => (hf v).2 ?_⟩
      obtain ⟨p, hp, h2⟩ := h
      obtain ⟨q, hq⟩ := hF.nonempty_of_mem _ v.support_mem
      refine ⟨q, hq, ?_⟩
      by_cases h3 : p = q
      · rw [← h3]
        exact h2
      · exact h2.trans (Adj.reachable (skeleton_adj.2 ⟨h3, ρ, hρ, hp, hv hq⟩))
    · refine ⟨a, fun _ => false, continuous_const, fun v hv => hf' v fun h2 => h ?_⟩
      obtain ⟨p, hp, h3⟩ := h2
      exact ⟨p, hv hp, h3⟩
  have h2 : ∀ c, (∃ ρ ∈ F, c ∈ ρ) → (f (vert F c) = true ↔ (skeleton F).Reachable a c) := by
    intro c hc
    refine (hf _).trans ⟨?_, fun h => ?_⟩
    · rintro ⟨p, hp, h3⟩
      rwa [mem_support_vert hF hc hp] at h3
    · obtain ⟨q, hq⟩ := hF.nonempty_of_mem _ (vert F c).support_mem
      refine ⟨q, hq, ?_⟩
      rwa [mem_support_vert hF hc hq]
  exact (h2 b hb).1 ((apply_eq_of_contractible h1 _ _).trans ((h2 a ha).2 (Reachable.refl a)))

/-- A map from a contractible space to the circle lifts to the line. -/
theorem exists_circle_lift {P : Type*} [TopologicalSpace P] [ContractibleSpace P]
    (f : C(P, Circle)) : ∃ G : C(P, ℝ), ∀ v, Circle.exp (G v) = f v := by
  obtain ⟨y, ⟨H⟩⟩ := (id_nullhomotopic P).comp_right f
  obtain ⟨r, rfl⟩ := Circle.exp_surjective y
  have h0 : ∀ v, H.symm.toContinuousMap (0, v) = Circle.exp (ContinuousMap.const P r v) :=
    fun v => H.symm.apply_zero v
  refine ⟨(Circle.isCoveringMap_exp.liftHomotopy H.symm.toContinuousMap (ContinuousMap.const P r)
    h0).comp ⟨fun v => (1, v), by fun_prop⟩, fun v => ?_⟩
  have h1 := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H.symm.toContinuousMap
    (ContinuousMap.const P r) h0) (1, v)
  exact h1.trans (H.symm.apply_one v)

/-- The graph of a contractible complex has no cycles. -/
theorem isAcyclic_of_contractible [ContractibleSpace (Realization F)] (hF : IsComplex F)
    (hcard : ∀ ρ ∈ F, ρ.card ≤ 2) : (skeleton F).IsAcyclic := by
  classical
  obtain ⟨v₀, -⟩ := id_nullhomotopic (Realization F)
  haveI : Nonempty (Realization F) := ⟨v₀⟩
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro p q hadj
  obtain ⟨hne, hpq⟩ := skeleton_adj.1 hadj
  rw [isBridge_iff]
  intro hr
  -- once around the circle along the edge from `p` to `q`, and `1` everywhere else
  let f : Realization F → Circle := fun v =>
    if p ∈ v.coord.support ∧ q ∈ v.coord.support then Circle.exp (2 * Real.pi * v.coord q) else 1
  have f_pos : ∀ v : Realization F, p ∈ v.coord.support ∧ q ∈ v.coord.support →
      f v = Circle.exp (2 * Real.pi * v.coord q) := fun v h => if_pos h
  have f_neg : ∀ v : Realization F, ¬(p ∈ v.coord.support ∧ q ∈ v.coord.support) → f v = 1 :=
    fun v h => if_neg h
  have hf : ∀ ρ ∈ F, p ∈ ρ → q ∈ ρ → ∀ v : Realization F, v.coord.support ⊆ ρ →
      f v = Circle.exp (2 * Real.pi * v.coord q) := by
    intro ρ hρ hp hq v hv
    by_cases h1 : q ∈ v.coord.support
    · by_cases h2 : p ∈ v.coord.support
      · exact f_pos v ⟨h2, h1⟩
      · have h3 : v.coord q = 1 := coord_eq_one fun x hx => by
          rcases mem_of_mem_pair (hcard ρ hρ) hp hq hne (hv hx) with h4 | h4
          · rw [h4] at hx
            exact (h2 hx).elim
          · exact h4
        rw [h3, mul_one, Circle.exp_two_pi]
        exact f_neg v fun h4 => h2 h4.1
    · rw [Finsupp.notMem_support_iff.1 h1, mul_zero, Circle.exp_zero]
      exact f_neg v fun h4 => h1 h4.2
  have hc : Continuous f := by
    refine continuous_of_cells fun ρ hρ => ?_
    by_cases h1 : p ∈ ρ ∧ q ∈ ρ
    · exact ⟨q, fun y => Circle.exp (2 * Real.pi * y),
        Circle.exp.continuous.comp (continuous_const.mul continuous_id), hf ρ hρ h1.1 h1.2⟩
    · exact ⟨q, fun _ => 1, continuous_const,
        fun v hv => f_neg v fun h2 => h1 ⟨hv h2.1, hv h2.2⟩⟩
  obtain ⟨G, hG'⟩ := exists_circle_lift ⟨f, hc⟩
  have hG : ∀ v, Circle.exp (G v) = f v := hG'
  have hGe : ∀ a b, (∃ ρ ∈ F, a ∈ ρ ∧ b ∈ ρ) → Continuous fun t : I => G (edge F a b t) :=
    fun a b hab => G.continuous.comp ((continuous_edge hF hab).comp continuous_subtype_val)
  -- along the other edges the lift is constant
  have h1 : ∀ a b, ((skeleton F).deleteEdges {s(p, q)}).Adj a b → G (vert F a) = G (vert F b) := by
    intro a b hab
    rw [deleteEdges_adj] at hab
    have h2 := (skeleton_adj.1 hab.1).2
    have h3 : ∀ t : ℝ, f (edge F a b t) = 1 := by
      intro t
      refine f_neg _ fun h4 => hab.2 (Set.mem_singleton_iff.2 ?_)
      rcases mem_support_edge hF h2 h4.1 with h5 | h5 <;>
        rcases mem_support_edge hF h2 h4.2 with h6 | h6
      · exact (hne (h5.trans h6.symm)).elim
      · rw [h5, h6]
      · rw [h5, h6]
        exact Sym2.eq_swap
      · exact (hne (h5.trans h6.symm)).elim
    have h4 : (fun t : I => G (edge F a b t)) = fun _ : I => G (edge F a b 0) := by
      refine Circle.isCoveringMap_exp.eq_of_comp_eq (hGe a b h2) continuous_const
        (funext fun t => ?_) 0 ?_
      · change Circle.exp (G (edge F a b t)) = Circle.exp (G (edge F a b 0))
        rw [hG, hG, h3, h3]
      · rw [Set.Icc.coe_zero]
    have h5 : G (edge F a b ((1 : I) : ℝ)) = G (edge F a b 0) := congrFun h4 1
    rw [Set.Icc.coe_one, edge_one hF h2, edge_zero hF h2] at h5
    exact h5.symm
  -- along the edge from `p` to `q` it grows by `2π`
  have h2 : ∀ t : I, f (edge F p q t) = Circle.exp (2 * Real.pi * t) := by
    intro t
    obtain ⟨ρ, hρ, hp, hq⟩ := hpq
    have h3 : (edge F p q (t : ℝ)).coord.support ⊆ ρ := by
      intro x hx
      rcases mem_support_edge hF ⟨ρ, hρ, hp, hq⟩ hx with h4 | h4
      · rw [h4]
        exact hp
      · rw [h4]
        exact hq
    rw [hf ρ hρ hp hq _ h3, coord_edge_apply hF ⟨ρ, hρ, hp, hq⟩, if_neg hne, if_pos rfl, zero_add,
      clamp_of_mem t.2.1 t.2.2]
  have h3 : (fun t : I => G (edge F p q t)) =
      fun t : I => G (edge F p q 0) + 2 * Real.pi * (t : ℝ) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq (hGe p q hpq)
      (continuous_const.add (continuous_const.mul continuous_subtype_val)) (funext fun t => ?_) 0 ?_
    · change Circle.exp (G (edge F p q t)) = Circle.exp (G (edge F p q 0) + 2 * Real.pi * (t : ℝ))
      have h4 : f (edge F p q 0) = 1 := by
        have h5 := h2 0
        rw [Set.Icc.coe_zero, mul_zero, Circle.exp_zero] at h5
        exact h5
      rw [Circle.exp_add, hG, hG, h2, h4, one_mul]
    · rw [Set.Icc.coe_zero, mul_zero, add_zero]
  have h4 : G (edge F p q ((1 : I) : ℝ)) = G (edge F p q 0) + 2 * Real.pi * ((1 : I) : ℝ) :=
    congrFun h3 1
  have h5 : G (vert F p) = G (vert F q) := eq_of_reachable (f := fun a => G (vert F a)) h1 hr
  rw [Set.Icc.coe_one, edge_one hF hpq, edge_zero hF hpq, ← h5] at h4
  linarith [Real.two_pi_pos]

/-! ### A tree is contractible -/

/-- A root `r`, for each vertex its parent, which is closer to the root, and the distances to the
root.  Every simplex consists of a vertex and possibly its parent. -/
structure IsRooted (F : Set (Finset V)) (r : V) (par : V → V) (d : V → ℕ) : Prop where
  root : ∃ ρ ∈ F, r ∈ ρ
  depth_root : d r = 0
  par_root : par r = r
  step : ∀ a, (∃ ρ ∈ F, a ∈ ρ) → a ≠ r → (∃ ρ ∈ F, a ∈ ρ ∧ par a ∈ ρ) ∧ d (par a) + 1 = d a
  top : ∀ ρ ∈ F, ∃ p ∈ ρ, ∀ q ∈ ρ, q = p ∨ q = par p

/-- The point at distance `y` from the root on the way from the root to the vertex `p` at distance
`n`.  For larger `y` it is `p`. -/
noncomputable def way (F : Set (Finset V)) [Nonempty (Realization F)] (par : V → V) :
    ℕ → V → ℝ → Realization F
  | 0, p, _ => vert F p
  | n + 1, p, y => if y ≤ n then way F par n (par p) y else edge F p (par p) (n + 1 - y)

section Slide

variable {r : V} {par : V → V} {d : V → ℕ}

theorem way_of_le [Nonempty (Realization F)] {n : ℕ} {p : V} {y : ℝ} (h : y ≤ n) :
    way F par (n + 1) p y = way F par n (par p) y := if_pos h

theorem way_of_lt [Nonempty (Realization F)] {n : ℕ} {p : V} {y : ℝ} (h : (n : ℝ) < y) :
    way F par (n + 1) p y = edge F p (par p) (n + 1 - y) := if_neg (not_le.2 h)

theorem way_spec [Nonempty (Realization F)] (hF : IsComplex F) (h : IsRooted F r par d) :
    ∀ (n : ℕ) (p : V), (∃ ρ ∈ F, p ∈ ρ) → d p = n →
      way F par n p n = vert F p ∧ way F par n p 0 = vert F r ∧ Continuous (way F par n p) := by
  intro n
  induction n with
  | zero =>
    intro p hp hd
    have h1 : p = r := by
      by_contra h2
      have h3 := (h.step p hp h2).2
      omega
    have h2 : way F par 0 p = fun _ => vert F p := funext fun _ => rfl
    rw [h2, h1]
    exact ⟨rfl, rfl, continuous_const⟩
  | succ n ih =>
    intro p hp hd
    have h1 : p ≠ r := by
      intro h2
      have h3 := h.depth_root
      rw [← h2] at h3
      omega
    obtain ⟨h2, h3⟩ := h.step p hp h1
    obtain ⟨h4, h5, h6⟩ := ih (par p) (h2.imp fun _ h => ⟨h.1, h.2.2⟩) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · have h7 : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      have h8 : (n : ℝ) + 1 - ((n + 1 : ℕ) : ℝ) = 0 := by
        push_cast
        ring
      rw [way_of_lt h7, h8, edge_zero hF h2]
    · have h7 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [way_of_le h7, h5]
    · have h7 : way F par (n + 1) p = fun y : ℝ =>
          if y ≤ (n : ℝ) then way F par n (par p) y else edge F p (par p) (n + 1 - y) :=
        funext fun _ => rfl
      rw [h7]
      refine Continuous.if_le h6 ((continuous_edge hF h2).comp (continuous_const.sub continuous_id))
        continuous_id continuous_const fun y hy => ?_
      have h8 : y = (n : ℝ) := hy
      change way F par n (par p) y = edge F p (par p) ((n : ℝ) + 1 - y)
      have h9 : (n : ℝ) + 1 - n = 1 := by ring
      rw [h8, h4, h9, edge_one hF h2]

/-- A complex with a root and parents is contractible: all points slide to the root. -/
theorem contractibleSpace_of_isRooted [Nonempty (Realization F)] (hF : IsComplex F)
    (h : IsRooted F r par d) : ContractibleSpace (Realization F) := by
  classical
  have hW : ∀ p, (∃ ρ ∈ F, p ∈ ρ) → Continuous fun z : ℝ × I =>
      way F par (d p) p ((1 - (z.2 : ℝ)) * (d p - 1 + z.1)) := fun p hp =>
    (way_spec hF h (d p) p hp rfl).2.2.comp ((continuous_const.sub
      (continuous_subtype_val.comp continuous_snd)).mul (continuous_const.add continuous_fst))
  let ψ : (p : V) → (∃ ρ ∈ F, p ∈ ρ) → C(ℝ, C(I, Realization F)) := fun p hp =>
    ContinuousMap.curry ⟨_, hW p hp⟩
  have hψ : ∀ p hp y τ, ψ p hp y τ = way F par (d p) p ((1 - (τ : ℝ)) * (d p - 1 + y)) :=
    fun _ _ _ _ => rfl
  choose t ht ht' using fun v : Realization F => h.top _ v.support_mem
  have hv : ∀ v, ∃ ρ ∈ F, t v ∈ ρ := fun v => ⟨_, v.support_mem, ht v⟩
  let H : Realization F → C(I, Realization F) := fun v => ψ (t v) (hv v) (v.coord (t v))
  have hH : ∀ v τ, H v τ =
      way F par (d (t v)) (t v) ((1 - (τ : ℝ)) * (d (t v) - 1 + v.coord (t v))) := fun _ _ => rfl
  have hc : Continuous H := by
    refine continuous_of_cells fun ρ hρ => ?_
    obtain ⟨p, hp, hp'⟩ := h.top ρ hρ
    refine ⟨p, ⇑(ψ p ⟨ρ, hρ, hp⟩), (ψ p ⟨ρ, hρ, hp⟩).continuous, fun v hvρ =>
      ContinuousMap.ext fun τ => ?_⟩
    rw [hH, hψ p ⟨ρ, hρ, hp⟩]
    rcases hp' (t v) (hvρ (ht v)) with h1 | h1
    · rw [h1]
    by_cases hpr : p = r
    · rw [h1, hpr, h.par_root]
    -- now `v` is the vertex `par p`
    obtain ⟨h2, h3⟩ := h.step p ⟨ρ, hρ, hp⟩ hpr
    have h4 : p ∉ v.coord.support := by
      intro h5
      rcases ht' v p h5 with h6 | h6
      · rw [h1.symm.trans h6.symm] at h3
        omega
      · rw [h1] at h6
        by_cases h7 : par p = r
        · rw [h7, h.par_root] at h6
          exact hpr h6
        · have h8 := (h.step (par p) (h2.imp fun _ h => ⟨h.1, h.2.2⟩) h7).2
          rw [← h6] at h8
          omega
    have h5 : v.coord (t v) = 1 := coord_eq_one fun x hx => by
      rcases hp' x (hvρ hx) with h6 | h6
      · rw [h6] at hx
        exact (h4 hx).elim
      · exact h6.trans h1.symm
    have h6 : (1 - (τ : ℝ)) * (((d (par p) + 1 : ℕ) : ℝ) - 1 + 0)
        = (1 - (τ : ℝ)) * ((d (par p) : ℝ) - 1 + 1) := by
      push_cast
      ring
    have h7 : (1 - (τ : ℝ)) * ((d (par p) : ℝ) - 1 + 1) ≤ (d (par p) : ℝ) := by
      have h8 : (0 : ℝ) ≤ (τ : ℝ) * (d (par p) : ℝ) := mul_nonneg τ.2.1 (Nat.cast_nonneg _)
      linarith
    rw [h5, Finsupp.notMem_support_iff.1 h4, h1, ← h3, h6, way_of_le h7]
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨vert F r, ⟨⟨⟨fun z => H z.2 z.1, ?_⟩, fun v => ?_, fun v => ?_⟩⟩⟩
  · exact (ContinuousMap.continuous_uncurry_of_continuous ⟨H, hc⟩).comp continuous_swap
  · change H v 0 = v
    rw [hH]
    by_cases hpr : t v = r
    · have h1 : ∀ x ∈ v.coord.support, x = t v := fun x hx => by
        rcases ht' v x hx with h2 | h2
        · exact h2
        · rw [h2, hpr, h.par_root]
      have h2 : d (t v) = 0 := by rw [hpr, h.depth_root]
      rw [h2]
      exact eq_vert hF (hv v) h1
    · obtain ⟨h1, h2⟩ := h.step (t v) (hv v) hpr
      have h3 : 0 < v.coord (t v) :=
        lt_of_le_of_ne (v.nonneg _) (Finsupp.mem_support_iff.1 (ht v)).symm
      have h4 : t v ≠ par (t v) := by
        intro h5
        rw [← h5] at h2
        omega
      have h5 : v.coord (t v) ≤ 1 := by
        rw [← coord_add_coord h4 (ht' v)]
        exact le_add_of_nonneg_right (v.nonneg _)
      have h6 : (1 - ((0 : I) : ℝ)) * ((d (t v) : ℝ) - 1 + v.coord (t v))
          = d (par (t v)) + v.coord (t v) := by
        rw [← h2, Set.Icc.coe_zero]
        push_cast
        ring
      have h7 : (d (par (t v)) : ℝ) < d (par (t v)) + v.coord (t v) := by linarith
      have h8 : (d (par (t v)) : ℝ) + 1 - (d (par (t v)) + v.coord (t v)) = 1 - v.coord (t v) := by
        ring
      rw [h6, ← h2, way_of_lt h7, h8]
      exact eq_edge hF h1 (ht' v) (clamp_of_mem (by linarith) (by linarith)) fun h9 => (h4 h9).elim
  · change H v 1 = vert F r
    rw [hH]
    have h1 : (1 - ((1 : I) : ℝ)) * ((d (t v) : ℝ) - 1 + v.coord (t v)) = 0 := by
      rw [Set.Icc.coe_one, sub_self, zero_mul]
    rw [h1]
    exact (way_spec hF h _ (t v) (hv v) rfl).2.1

end Slide

/-! ### Roots and parents in a tree -/

/-- If the root is on the side of `a`, then `a` is the parent of `b`. -/
theorem par_eq_of_isCut {r : V} {par : V → V} {d : V → ℕ}
    (hstep : ∀ c, (∃ ρ ∈ F, c ∈ ρ) → c ≠ r → (skeleton F).Adj c (par c) ∧ d (par c) + 1 = d c)
    {a b : V} {S : Set V} (hS : IsCut (skeleton F) a b S) (hr : r ∈ S) (hb : ∃ ρ ∈ F, b ∈ ρ) :
    par b = a := by
  have h1 : ∀ (n : ℕ) (c : V), d c = n → (∃ ρ ∈ F, c ∈ ρ) → c ∉ S → par b = a := by
    intro n
    induction n with
    | zero =>
      intro c hd hc hcS
      have h2 := (hstep c hc fun h => hcS (h ▸ hr)).2
      exact (by omega : False).elim
    | succ n ih =>
      intro c hd hc hcS
      obtain ⟨h2, h3⟩ := hstep c hc fun h => hcS (h ▸ hr)
      by_cases h4 : par c ∈ S
      · obtain ⟨h5, h6⟩ := hS.eq_of_cross _ _ h2.symm h4 hcS
        rw [← h6]
        exact h5
      · exact ih (par c) (by omega) ((skeleton_adj.1 h2).2.imp fun _ h => ⟨h.1, h.2.2⟩) h4
  exact h1 _ b rfl hb hS.right

/-- A tree has a root and parents. -/
theorem exists_isRooted (hF : IsComplex F) (hcard : ∀ ρ ∈ F, ρ.card ≤ 2) {r : V}
    (hr : ∃ ρ ∈ F, r ∈ ρ) (hconn : ∀ a, (∃ ρ ∈ F, a ∈ ρ) → (skeleton F).Reachable a r)
    (hac : (skeleton F).IsAcyclic) : ∃ (par : V → V) (d : V → ℕ), IsRooted F r par d := by
  classical
  have h1 : ∀ a, ∃ b, (a = r → b = r) ∧ ((∃ ρ ∈ F, a ∈ ρ) → a ≠ r →
      (skeleton F).Adj a b ∧ (skeleton F).dist b r + 1 = (skeleton F).dist a r) := by
    intro a
    by_cases h2 : (∃ ρ ∈ F, a ∈ ρ) ∧ a ≠ r
    · obtain ⟨p, hp⟩ := (hconn a h2.1).exists_walk_length_eq_dist
      cases p with
      | nil => exact (h2.2 rfl).elim
      | @cons _ b _ hadj q =>
        refine ⟨b, fun h3 => (h2.2 h3).elim, fun _ _ => ⟨hadj, le_antisymm ?_ ?_⟩⟩
        · rw [← hp, Walk.length_cons]
          exact Nat.succ_le_succ (SimpleGraph.dist_le q)
        · obtain ⟨q', hq'⟩ := q.reachable.exists_walk_length_eq_dist
          have h3 := SimpleGraph.dist_le (Walk.cons hadj q')
          rw [Walk.length_cons, hq'] at h3
          exact h3
    · exact ⟨r, fun _ => rfl, fun h3 h4 => (h2 ⟨h3, h4⟩).elim⟩
  choose par hpar hstep using h1
  refine ⟨par, fun a => (skeleton F).dist a r, hr, SimpleGraph.dist_self, hpar r rfl,
    fun a ha har => ⟨(skeleton_adj.1 (hstep a ha har).1).2, (hstep a ha har).2⟩, fun ρ hρ => ?_⟩
  obtain ⟨a, ha⟩ := hF.nonempty_of_mem ρ hρ
  by_cases h2 : ∃ b ∈ ρ, b ≠ a
  · obtain ⟨b, hb, hba⟩ := h2
    have h3 : (skeleton F).Adj a b := skeleton_adj.2 ⟨hba.symm, ρ, hρ, ha, hb⟩
    obtain ⟨S, hS⟩ := exists_isCut hac h3
    by_cases h4 : r ∈ S
    · refine ⟨b, hb, fun q hq => ?_⟩
      rw [par_eq_of_isCut (d := fun a => (skeleton F).dist a r) hstep hS h4 ⟨ρ, hρ, hb⟩]
      exact mem_of_mem_pair (hcard ρ hρ) hb ha hba hq
    · refine ⟨a, ha, fun q hq => ?_⟩
      rw [par_eq_of_isCut (d := fun a => (skeleton F).dist a r) hstep hS.symm h4 ⟨ρ, hρ, ha⟩]
      exact mem_of_mem_pair (hcard ρ hρ) ha hb hba.symm hq
  · exact ⟨a, ha, fun q hq => Or.inl (by_contra fun h3 => h2 ⟨q, hq, h3⟩)⟩

end Realization

/-- **A graph is contractible exactly if it is a tree.**  Here `F` is a complex whose simplices have
at most two vertices, and the tree lives on the vertices of `F`. -/
theorem contractibleSpace_iff {F : Set (Finset V)} (hF : IsComplex F)
    (hcard : ∀ ρ ∈ F, ρ.card ≤ 2) : ContractibleSpace (Realization F) ↔ F.Nonempty ∧
      (∀ a b, (∃ ρ ∈ F, a ∈ ρ) → (∃ ρ ∈ F, b ∈ ρ) → (skeleton F).Reachable a b) ∧
        (skeleton F).IsAcyclic := by
  constructor
  · intro h
    obtain ⟨v, -⟩ := id_nullhomotopic (Realization F)
    exact ⟨⟨_, v.support_mem⟩, fun a b ha hb => Realization.reachable_of_contractible hF ha hb,
      Realization.isAcyclic_of_contractible hF hcard⟩
  · rintro ⟨⟨ρ, hρ⟩, h1, h2⟩
    classical
    obtain ⟨r, hr⟩ := hF.nonempty_of_mem ρ hρ
    have h3 : (Finsupp.single r (1 : ℝ)).support = {r} :=
      Finsupp.support_single r one_ne_zero
    have h4 : ∀ p, 0 ≤ Finsupp.single r (1 : ℝ) p := by
      intro p
      rw [Finsupp.single_apply]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    haveI : Nonempty (Realization F) := ⟨⟨Finsupp.single r 1, h4, Finsupp.sum_single_index rfl, by
      rw [h3]
      exact hF.mem_of_subset ρ hρ _ (Finset.singleton_subset_iff.2 hr)
        (Finset.singleton_nonempty r)⟩⟩
    obtain ⟨par, d, h5⟩ := Realization.exists_isRooted hF hcard ⟨ρ, hρ, hr⟩
      (fun a ha => h1 a r ha ⟨ρ, hρ, hr⟩) h2
    exact Realization.contractibleSpace_of_isRooted hF h5

end FreeActionsGeometricDimension
