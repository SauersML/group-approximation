import GroupApproximation.Aspherical.Interface
import GroupApproximation.Aspherical.Glue

/-!
# The transport of a voltage graph (part B2, first step)

Let `G` be a graph with a group element for every oriented edge, multiplicative on triangles (a
`Voltage`).  Then every path in the complex of cliques of `G` gets a group element
(`Voltage.transport`).

Choose for every point `x` a vertex `base x` of its support.  On the star of a vertex `v` the element
of a path from `x` to `y` is `g (base x) v * g v (base y)`.  On the intersection of two stars the two
formulas agree, because the support of a point is a clique.  So `gluesOverCover` puts them together.

* `Voltage.hol_star`: the formula for a path in a star.
* `Voltage.hol_segment`: the straight segment between two points whose supports lie together in a
  clique has the element `g (base x) (base y)`.

*How this is used.*  If the transport is full and faithful, then all loops in the covering complex
`γ.cover` contract.  So `γ.IsUniversal` can be proved on the finite complex, by cutting it along
walls (`WallStatement.lean`): the complex of the group `Γ` is a circle with three cylinders, and
each cylinder is one wall.
-/

namespace GroupApproximation.Aspherical

open Topology Set
open scoped unitInterval

noncomputable section

/-! ## Points of the realization -/

section Realization

variable {U : Type} {H : SimpleGraph U}

/-- Equal or joined. -/
def Close (H : SimpleGraph U) (v w : U) : Prop := v = w ∨ H.Adj v w

theorem Close.symm {v w : U} (h : Close H v w) : Close H w v :=
  Or.imp Eq.symm (fun h' ↦ h'.symm) h

/-- The support of a point is a clique. -/
theorem close_of_ne_zero {x : U → ℝ} (hx : x ∈ CliqueCone H) {v w : U} (hv : x v ≠ 0)
    (hw : x w ≠ 0) : Close H v w := by
  by_contra h
  have h' : ¬ (v = w ∨ H.Adj v w) := h
  rw [not_or] at h'
  exact (hx.2 v w h'.1 h'.2).elim hv hw

theorem exists_ne_zero (x : Realization H) : ∃ v, x.1 v ≠ 0 := by
  by_contra h
  have h0 : ∑ᶠ v, x.1 v = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun v ↦ not_not.1 fun hv ↦ h ⟨v, hv⟩
  exact one_ne_zero (x.2.2.2.symm.trans h0)

/-- The open star of a vertex. -/
def openStar (H : SimpleGraph U) (v : U) : Set (Realization H) := {x | 0 < x.1 v}

theorem isOpen_star (v : U) : IsOpen (openStar H v) :=
  isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)

theorem mem_star {x : Realization H} {v : U} (h : x.1 v ≠ 0) : x ∈ openStar H v :=
  lt_of_le_of_ne (x.2.1.1 v) h.symm

theorem exists_mem_star (x : Realization H) : ∃ v, x ∈ openStar H v :=
  (exists_ne_zero x).imp fun _ h ↦ mem_star h

/-- A vertex of the support. -/
def base (x : Realization H) : U := (exists_ne_zero x).choose

theorem base_spec (x : Realization H) : x.1 (base x) ≠ 0 := (exists_ne_zero x).choose_spec

theorem close_base {x : Realization H} {v : U} (h : x ∈ openStar H v) : Close H (base x) v :=
  close_of_ne_zero x.2.1 (base_spec x) (ne_of_gt h)

/-- The supports of the two points lie together in a clique. -/
def Near (x y : Realization H) : Prop := ∀ v w, x.1 v ≠ 0 → y.1 w ≠ 0 → Close H v w

theorem mix_mem {x y : Realization H} (h : Near x y) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (fun v ↦ (1 - s) * x.1 v + s * y.1 v) ∈ Realization H := by
  have hx : (Function.support fun v ↦ (1 - s) * x.1 v).Finite :=
    x.2.2.1.subset fun v hv ↦ right_ne_zero_of_mul hv
  have hy : (Function.support fun v ↦ s * y.1 v).Finite :=
    y.2.2.1.subset fun v hv ↦ right_ne_zero_of_mul hv
  have hsub : (Function.support fun v ↦ (1 - s) * x.1 v + s * y.1 v) ⊆
      Function.support x.1 ∪ Function.support y.1 := by
    intro v hv
    by_contra h'
    have hx0 : x.1 v = 0 := not_not.1 fun e ↦ h' (Or.inl e)
    have hy0 : y.1 v = 0 := not_not.1 fun e ↦ h' (Or.inr e)
    apply hv
    change (1 - s) * x.1 v + s * y.1 v = 0
    rw [hx0, hy0, mul_zero, mul_zero, add_zero]
  refine ⟨⟨fun v ↦ add_nonneg (mul_nonneg (sub_nonneg.2 h1) (x.2.1.1 v)) (mul_nonneg h0 (y.2.1.1 v)),
    fun v w hne hadj ↦ ?_⟩, (x.2.2.1.union y.2.2.1).subset hsub, ?_⟩
  · by_contra h'
    rw [not_or] at h'
    have hvw : Close H v w := by
      rcases hsub h'.1 with hv | hv <;> rcases hsub h'.2 with hw | hw
      · exact close_of_ne_zero x.2.1 hv hw
      · exact h v w hv hw
      · exact (h w v hw hv).symm
      · exact close_of_ne_zero y.2.1 hv hw
    exact hvw.elim hne hadj
  · rw [finsum_add_distrib hx hy, ← mul_finsum _ _ x.2.2.1, ← mul_finsum _ _ y.2.2.1, x.2.2.2,
      y.2.2.2]
    ring

/-- The straight segment between two points whose supports lie together in a clique. -/
def straight {x y : Realization H} (h : Near x y) : Path x y where
  toFun s := ⟨fun v ↦ (1 - (s : ℝ)) * x.1 v + s * y.1 v, mix_mem h s.2.1 s.2.2⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun v ↦
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)) _
  source' := Subtype.ext (funext fun v ↦ by
    change (1 - ((0 : I) : ℝ)) * x.1 v + ((0 : I) : ℝ) * y.1 v = x.1 v
    rw [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero])
  target' := Subtype.ext (funext fun v ↦ by
    change (1 - ((1 : I) : ℝ)) * x.1 v + ((1 : I) : ℝ) * y.1 v = y.1 v
    rw [Icc.coe_one, sub_self, one_mul, zero_mul, zero_add])

theorem segment_apply {x y : Realization H} (h : Near x y) (s : I) (v : U) :
    (straight h s).1 v = (1 - (s : ℝ)) * x.1 v + s * y.1 v := rfl

end Realization

/-! ## The transport -/

namespace Voltage

variable {V : Type} {G : SimpleGraph V} {Γ : Type} [Group Γ] (γ : Voltage G Γ)

theorem g_symm {y z : V} (h : Close G y z) : γ.g z y = (γ.g y z)⁻¹ := by
  rcases h with h | h
  · rw [h, γ.self, inv_one]
  · exact γ.symm y z h

theorem g_tri {x y z : V} (h₁ : Close G x y) (h₂ : Close G y z) (h₃ : Close G x z) :
    γ.g x y * γ.g y z = γ.g x z := by
  rcases h₁ with h₁ | h₁
  · rw [h₁, γ.self, one_mul]
  rcases h₂ with h₂ | h₂
  · rw [h₂, γ.self, mul_one]
  rcases h₃ with h₃ | h₃
  · rw [← h₃, γ.self, γ.symm x y h₁, mul_inv_cancel]
  · exact γ.tri x y z h₁ h₂ h₃

/-- The transport on the star of `v`. -/
def starTransport (v : V) : Transport (openStar G v) Γ where
  hol {x y} _ := γ.g (base x.1) v * γ.g v (base y.1)
  hol_trans {x y z} _ _ := by
    have h : γ.g (base y.1) v = (γ.g v (base y.1))⁻¹ := γ.g_symm (close_base y.2).symm
    change γ.g (base x.1) v * γ.g v (base z.1) =
      γ.g (base x.1) v * γ.g v (base y.1) * (γ.g (base y.1) v * γ.g v (base z.1))
    rw [h]
    group
  hol_congr _ := rfl

theorem exists_transport : ∃! T : Transport (Realization G) Γ,
    ∀ v, T.comap ⟨Subtype.val, continuous_subtype_val⟩ = γ.starTransport v := by
  refine gluesOverCover (Realization G) Γ V (openStar G) isOpen_star exists_mem_star γ.starTransport ?_
  intro i j x y p hi hj
  have ends : ∀ k, (∀ t, p t ∈ openStar G k) → x ∈ openStar G k ∧ y ∈ openStar G k := fun k h ↦
    ⟨by have h0 := h 0; rwa [p.source] at h0, by have h1 := h 1; rwa [p.target] at h1⟩
  obtain ⟨xi, yi⟩ := ends i hi
  obtain ⟨xj, yj⟩ := ends j hj
  have hji : Close G j i := close_of_ne_zero x.2.1 (ne_of_gt xj) (ne_of_gt xi)
  change γ.g (base x) i * γ.g i (base y) = γ.g (base x) j * γ.g j (base y)
  rw [← γ.g_tri (close_base xj) hji (close_base xi), mul_assoc,
    γ.g_tri hji (close_base yi).symm (close_base yj).symm]

/-- **The transport of a voltage graph.** -/
def transport : Transport (Realization G) Γ := γ.exists_transport.choose

/-- The transport of a path that stays in the star of `v`. -/
theorem hol_star {x y : Realization G} (p : Path x y) {v : V} (h : ∀ t, p t ∈ openStar G v) :
    γ.transport.hol p = γ.g (base x) v * γ.g v (base y) := by
  have e := congrArg (fun T : Transport (openStar G v) Γ ↦ T.hol (within p h))
    (γ.exists_transport.choose_spec.1 v)
  have e' : ((within p h).map continuous_subtype_val : Path x y) = p := Path.ext rfl
  rw [← e']
  exact e

theorem ev_star (c : C(I, Realization G)) {v : V} (h : ∀ t, c t ∈ openStar G v) :
    γ.transport.ev c = γ.g (base (c 0)) v * γ.g v (base (c 1)) :=
  γ.hol_star (asPath c) h

/-- The transport of a straight segment. -/
theorem hol_segment {x y : Realization G} (h : Near x y) :
    γ.transport.hol (straight h) = γ.g (base x) (base y) := by
  obtain ⟨m, hm⟩ : ∃ m : I, (m : ℝ) = 1 / 2 := ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩
  have hx : ∀ t : I, t ≤ m → straight h t ∈ openStar G (base x) := by
    intro t ht
    have ht' : (t : ℝ) ≤ 1 / 2 := hm ▸ (Subtype.coe_le_coe.2 ht)
    change 0 < (1 - (t : ℝ)) * x.1 (base x) + t * y.1 (base x)
    have h1 : 0 < x.1 (base x) := mem_star (base_spec x)
    have h2 : 0 ≤ (t : ℝ) * y.1 (base x) := mul_nonneg t.2.1 (y.2.1.1 _)
    have h3 : 0 < (1 - (t : ℝ)) * x.1 (base x) := mul_pos (by linarith) h1
    linarith
  have hy : ∀ t : I, m ≤ t → straight h t ∈ openStar G (base y) := by
    intro t ht
    have ht' : 1 / 2 ≤ (t : ℝ) := hm ▸ (Subtype.coe_le_coe.2 ht)
    change 0 < (1 - (t : ℝ)) * x.1 (base y) + t * y.1 (base y)
    have h1 : 0 < y.1 (base y) := mem_star (base_spec y)
    have h2 : 0 ≤ (1 - (t : ℝ)) * x.1 (base y) :=
      mul_nonneg (sub_nonneg.2 t.2.2) (x.2.1.1 _)
    have h3 : 0 < (t : ℝ) * y.1 (base y) := mul_pos (by linarith) h1
    linarith
  have e0 : (straight h).toContinuousMap 0 = x := (straight h).source
  have e1 : (straight h).toContinuousMap 1 = y := (straight h).target
  have ex := γ.ev_star (seg (straight h).toContinuousMap 0 m)
    (seg_mem m.2.1 fun t _ ht ↦ hx t ht)
  have ey := γ.ev_star (seg (straight h).toContinuousMap m 1)
    (seg_mem m.2.2 fun t ht _ ↦ hy t ht)
  rw [seg_apply, seg_apply, Icc.convexComb_zero, Icc.convexComb_one, e0, γ.self, one_mul] at ex
  rw [seg_apply, seg_apply, Icc.convexComb_zero, Icc.convexComb_one, e1, γ.self, mul_one] at ey
  rw [γ.transport.hol_eq_ev, ← seg_zero_one (straight h).toContinuousMap,
    ← γ.transport.ev_seg_mul _ 0 m 1, ex, ey]
  exact γ.g_tri (close_base (hx m le_rfl)).symm (close_base (hy m le_rfl))
    (h _ _ (base_spec x) (base_spec y))

end Voltage

end

end GroupApproximation.Aspherical
