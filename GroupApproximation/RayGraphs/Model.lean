import GroupApproximation.RayGraphs.Defs

/-!
# The graphs `Γ_{n,r}`: edges, vertices, heights

`RayGraph n r` is a closed subset of a Euclidean space times a circle. Here we describe it as a
graph. The vertices are the origin and the points `k + 1` on the rays; the edges are the segments
from `k` to `k + 1` on the rays and the circles at the points `k + 1` of the first `n` rays.

* `exists_glue`: a map on the vertices and a path for each edge between the images of its ends
  give a continuous map on the graph.
* `height`: the distance from the origin along the rays; the parts of bounded height are compact.
* `isProperMap_iff_height`: a continuous map to the graph is proper if and only if points far away
  go to points of large height.
-/

open Set Topology Filter
open scoped unitInterval Real

noncomputable section

namespace RayGraphs

variable {n r : ℕ}

/-! ## Coordinates -/

/-- The position of a point of the graph in `ℝ^(n+r)`. -/
def pos (x : RayGraph n r) : Fin n ⊕ Fin r → ℝ := x.1.1

/-- The coordinate of a point of the graph on the circle. -/
def ang (x : RayGraph n r) : Circle := x.1.2

theorem continuous_pos : Continuous (pos : RayGraph n r → Fin n ⊕ Fin r → ℝ) :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_pos_apply (j : Fin n ⊕ Fin r) : Continuous fun x : RayGraph n r ↦ pos x j :=
  (continuous_apply j).comp continuous_pos

theorem continuous_ang : Continuous (ang : RayGraph n r → Circle) :=
  continuous_snd.comp continuous_subtype_val

theorem ext_pos {x y : RayGraph n r} (h : pos x = pos y) (h' : ang x = ang y) : x = y :=
  Subtype.ext (Prod.ext h h')

theorem exists_form (x : RayGraph n r) :
    (∃ (j : Fin n ⊕ Fin r) (t : ℝ), 0 ≤ t ∧ pos x = Pi.single j t ∧ ang x = 1) ∨
      ∃ (i : Fin n) (k : ℕ), pos x = Pi.single (Sum.inl i) ((k : ℝ) + 1) := by
  rcases x.2 with ⟨j, t, ht, h⟩ | ⟨i, k, z, h⟩
  · exact Or.inl ⟨j, t, ht, congrArg Prod.fst h, congrArg Prod.snd h⟩
  · exact Or.inr ⟨i, k, congrArg Prod.fst h⟩

theorem exists_single (x : RayGraph n r) :
    ∃ (j : Fin n ⊕ Fin r) (t : ℝ), 0 ≤ t ∧ pos x = Pi.single j t := by
  rcases exists_form x with ⟨j, t, ht, h, -⟩ | ⟨i, k, h⟩
  · exact ⟨j, t, ht, h⟩
  · exact ⟨Sum.inl i, (k : ℝ) + 1, by positivity, h⟩

/-- The distance from the origin along the rays. -/
def height (x : RayGraph n r) : ℝ := ∑ j, pos x j

theorem continuous_height : Continuous (height : RayGraph n r → ℝ) :=
  continuous_finsetSum _ fun j _ ↦ continuous_pos_apply j

theorem height_of_single {x : RayGraph n r} {j : Fin n ⊕ Fin r} {t : ℝ}
    (h : pos x = Pi.single j t) : height x = t := by
  have h1 : ∀ b, b ≠ j → pos x b = 0 := fun b hb ↦ by rw [h, Pi.single_eq_of_ne hb]
  have h2 : pos x j = t := by rw [h, Pi.single_eq_same]
  unfold height
  rw [Fintype.sum_eq_single j h1, h2]

theorem pos_eq_of_pos {x : RayGraph n r} {j : Fin n ⊕ Fin r} (h : 0 < pos x j) :
    pos x = Pi.single j (pos x j) := by
  obtain ⟨j', t, -, ht⟩ := exists_single x
  by_cases hj : j = j'
  · rw [ht, hj, Pi.single_eq_same]
  · rw [ht, Pi.single_eq_of_ne hj] at h
    exact absurd h (lt_irrefl 0)

theorem height_eq_of_pos {x : RayGraph n r} {j : Fin n ⊕ Fin r} (h : 0 < pos x j) :
    height x = pos x j := height_of_single (pos_eq_of_pos h)

theorem height_nonneg (x : RayGraph n r) : 0 ≤ height x := by
  obtain ⟨j, t, ht, h⟩ := exists_single x
  rw [height_of_single h]
  exact ht

theorem exists_pos_eq_height (x : RayGraph n r) : ∃ j, pos x j = height x := by
  obtain ⟨j, t, -, h⟩ := exists_single x
  exact ⟨j, by rw [height_of_single h, h, Pi.single_eq_same]⟩

theorem single_inj {j j' : Fin n ⊕ Fin r} {t t' : ℝ} (ht : 0 < t)
    (h : (Pi.single j t : Fin n ⊕ Fin r → ℝ) = Pi.single j' t') : j = j' ∧ t = t' := by
  have h1 := congrFun h j
  rw [Pi.single_eq_same] at h1
  by_cases hj : j = j'
  · refine ⟨hj, ?_⟩
    rw [h1, hj, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hj] at h1
    exact absurd h1 ht.ne'

/-- The ray `j`. For negative parameters it stays at the origin. -/
def ray (j : Fin n ⊕ Fin r) : C(ℝ, RayGraph n r) where
  toFun t := ⟨(Pi.single j (max t 0), 1), Or.inl ⟨j, max t 0, le_max_right _ _, rfl⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ continuous_const) _
    exact (continuous_single j).comp (continuous_id.max continuous_const)

theorem pos_ray (j : Fin n ⊕ Fin r) {t : ℝ} (ht : 0 ≤ t) : pos (ray j t) = Pi.single j t := by
  change (Pi.single j (max t 0) : Fin n ⊕ Fin r → ℝ) = Pi.single j t
  rw [max_eq_left ht]

theorem ang_ray (j : Fin n ⊕ Fin r) (t : ℝ) : ang (ray j t) = 1 := rfl

theorem height_ray (j : Fin n ⊕ Fin r) {t : ℝ} (ht : 0 ≤ t) : height (ray j t) = t :=
  height_of_single (pos_ray j ht)

/-- The circle at the point `k + 1` of the ray `i`. -/
def circ (i : Fin n) (k : ℕ) : C(Circle, RayGraph n r) where
  toFun z := ⟨(Pi.single (Sum.inl i) ((k : ℝ) + 1), z), Or.inr ⟨i, k, z, rfl⟩⟩
  continuous_toFun := Continuous.subtype_mk (Continuous.prodMk continuous_const continuous_id) _

theorem pos_circ (i : Fin n) (k : ℕ) (z : Circle) :
    pos (circ (r := r) i k z) = Pi.single (Sum.inl i) ((k : ℝ) + 1) := rfl

theorem ang_circ (i : Fin n) (k : ℕ) (z : Circle) : ang (circ (r := r) i k z) = z := rfl

theorem height_circ (i : Fin n) (k : ℕ) (z : Circle) :
    height (circ (r := r) i k z) = (k : ℝ) + 1 := height_of_single (pos_circ i k z)

theorem circ_one (i : Fin n) (k : ℕ) : circ (r := r) i k 1 = ray (Sum.inl i) ((k : ℝ) + 1) :=
  ext_pos (pos_ray (r := r) (Sum.inl i) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)).symm rfl

theorem exists_circ {x : RayGraph n r} (h : ang x ≠ 1) : ∃ i k, x = circ i k (ang x) := by
  rcases exists_form x with ⟨j, t, ht, -, h1⟩ | ⟨i, k, h1⟩
  · exact absurd h1 h
  · exact ⟨i, k, ext_pos h1 rfl⟩

theorem eq_ray {x : RayGraph n r} {j : Fin n ⊕ Fin r} {t : ℝ} (ht : 0 ≤ t)
    (h : pos x = Pi.single j t) (h' : ang x = 1) : x = ray j t :=
  ext_pos (h.trans (pos_ray j ht).symm) h'

/-! ## Vertices and edges -/

/-- The edges: `inl (j, k)` is the segment from `k` to `k + 1` on the ray `j`, and `inr (i, k)` is
the circle at the point `k + 1` of the ray `i`. -/
abbrev Edge (n r : ℕ) : Type := ((Fin n ⊕ Fin r) × ℕ) ⊕ (Fin n × ℕ)

/-- The vertices: `none` is the origin, and `some (j, k)` is the point `k + 1` on the ray `j`. -/
abbrev Vertex (n r : ℕ) : Type := Option ((Fin n ⊕ Fin r) × ℕ)

/-- The vertex where an edge starts. -/
def src : Edge n r → Vertex n r
  | .inl (_, 0) => none
  | .inl (j, k + 1) => some (j, k)
  | .inr (i, k) => some (.inl i, k)

/-- The vertex where an edge ends. -/
def tgt : Edge n r → Vertex n r
  | .inl p => some p
  | .inr (i, k) => some (.inl i, k)

/-- The number `k` of the edge on its ray. -/
def lev : Edge n r → ℕ
  | .inl p => p.2
  | .inr p => p.2

/-- The ray of an edge. -/
def arm : Edge n r → Fin n ⊕ Fin r
  | .inl p => p.1
  | .inr p => .inl p.1

/-- The parametrisation of an edge. -/
def edgeMap : Edge n r → C(I, RayGraph n r)
  | .inl (j, k) => (ray j).comp ⟨fun s ↦ (k : ℝ) + s, by fun_prop⟩
  | .inr (i, k) => (circ i k).comp ⟨fun s ↦ Circle.exp (2 * π * s), by fun_prop⟩

theorem edgeMap_inl (j : Fin n ⊕ Fin r) (k : ℕ) (s : I) :
    edgeMap (.inl (j, k)) s = ray j ((k : ℝ) + s) := rfl

theorem edgeMap_inr (i : Fin n) (k : ℕ) (s : I) :
    edgeMap (r := r) (.inr (i, k)) s = circ i k (Circle.exp (2 * π * s)) := rfl

/-- The edges below a given height are finite in number. -/
theorem finite_lev_le (N : ℕ) : {e : Edge n r | lev e ≤ N}.Finite := by
  refine (Set.finite_range (Sum.elim
    (fun p : (Fin n ⊕ Fin r) × Fin (N + 1) ↦ (Sum.inl (p.1, (p.2 : ℕ)) : Edge n r))
    (fun p : Fin n × Fin (N + 1) ↦ (Sum.inr (p.1, (p.2 : ℕ)) : Edge n r)))).subset ?_
  rintro (⟨j, k⟩ | ⟨i, k⟩) h
  · exact ⟨Sum.inl (j, ⟨k, Nat.lt_succ_of_le h⟩), rfl⟩
  · exact ⟨Sum.inr (i, ⟨k, Nat.lt_succ_of_le h⟩), rfl⟩

section Graph

variable [Nonempty (Fin n)]

/-- The origin. -/
def origin : RayGraph n r := ray (Sum.inl (Classical.arbitrary (Fin n))) 0

theorem pos_origin : pos (origin : RayGraph n r) = 0 := by
  unfold origin
  rw [pos_ray _ le_rfl, Pi.single_zero]

theorem ang_origin : ang (origin : RayGraph n r) = 1 := rfl

theorem height_origin : height (origin : RayGraph n r) = 0 := height_ray _ le_rfl

theorem ray_zero (j : Fin n ⊕ Fin r) : ray j 0 = origin :=
  ext_pos (by rw [pos_ray j le_rfl, pos_origin, Pi.single_zero]) rfl

/-- The points of the graph that are vertices. -/
def vert : Vertex n r → RayGraph n r
  | none => origin
  | some (j, k) => ray j ((k : ℝ) + 1)

theorem vert_none : vert (none : Vertex n r) = origin := rfl

theorem vert_some (j : Fin n ⊕ Fin r) (k : ℕ) : vert (some (j, k)) = ray j ((k : ℝ) + 1) := rfl

theorem edgeMap_zero : ∀ e : Edge n r, edgeMap e 0 = vert (src e)
  | .inl (j, 0) => by
    rw [edgeMap_inl]
    change _ = origin
    rw [← ray_zero j]
    exact congrArg (⇑(ray j)) (by simp)
  | .inl (j, k + 1) => by
    rw [edgeMap_inl]
    change _ = ray j ((k : ℝ) + 1)
    exact congrArg (⇑(ray j)) (by simp)
  | .inr (i, k) => by
    rw [edgeMap_inr]
    change _ = ray (Sum.inl i) ((k : ℝ) + 1)
    rw [← circ_one]
    exact congrArg (⇑(circ i k)) (by rw [Set.Icc.coe_zero, mul_zero, Circle.exp_zero])

theorem edgeMap_one : ∀ e : Edge n r, edgeMap e 1 = vert (tgt e)
  | .inl (j, k) => by
    rw [edgeMap_inl]
    change _ = ray j ((k : ℝ) + 1)
    exact congrArg (⇑(ray j)) (by simp)
  | .inr (i, k) => by
    rw [edgeMap_inr]
    change _ = ray (Sum.inl i) ((k : ℝ) + 1)
    rw [← circ_one]
    exact congrArg (⇑(circ i k)) (by rw [Set.Icc.coe_one, mul_one, Circle.exp_two_pi])

/-- An edge as a path from its first to its last vertex. -/
def edge (e : Edge n r) : Path (vert (src e)) (vert (tgt e)) where
  toContinuousMap := edgeMap e
  source' := edgeMap_zero e
  target' := edgeMap_one e

theorem edge_inl (j : Fin n ⊕ Fin r) (k : ℕ) (s : I) :
    edge (.inl (j, k)) s = ray j ((k : ℝ) + s) := rfl

theorem edge_inr (i : Fin n) (k : ℕ) (s : I) :
    edge (r := r) (.inr (i, k)) s = circ i k (Circle.exp (2 * π * s)) := rfl

theorem pos_edge_inl (j : Fin n ⊕ Fin r) (k : ℕ) (s : I) :
    pos (edge (.inl (j, k)) s) = Pi.single j ((k : ℝ) + s) :=
  pos_ray j (add_nonneg (Nat.cast_nonneg k) s.2.1)

theorem pos_edge_inr (i : Fin n) (k : ℕ) (s : I) :
    pos (edge (r := r) (.inr (i, k)) s) = Pi.single (Sum.inl i) ((k : ℝ) + 1) := rfl

theorem pos_edge : ∀ (e : Edge n r) (s : I),
    pos (edge e s) = Pi.single (arm e) (height (edge e s))
  | .inl (j, k), s => by
    rw [height_of_single (pos_edge_inl j k s)]
    exact pos_edge_inl j k s
  | .inr (i, k), s => by
    rw [height_of_single (pos_edge_inr i k s)]
    exact pos_edge_inr i k s

theorem lev_le_height : ∀ (e : Edge n r) (s : I), (lev e : ℝ) ≤ height (edge e s)
  | .inl (j, k), s => by
    rw [height_of_single (pos_edge_inl j k s)]
    exact le_add_of_nonneg_right s.2.1
  | .inr (i, k), s => by
    rw [height_of_single (pos_edge_inr i k s)]
    exact le_add_of_nonneg_right zero_le_one

theorem height_le_lev : ∀ (e : Edge n r) (s : I), height (edge e s) ≤ (lev e : ℝ) + 1
  | .inl (j, k), s => by
    rw [height_of_single (pos_edge_inl j k s)]
    change (k : ℝ) + s ≤ (k : ℝ) + 1
    linarith [s.2.2]
  | .inr (i, k), s => by
    rw [height_of_single (pos_edge_inr i k s)]
    exact le_rfl

/-- Every point lies on an edge. -/
theorem exists_edge (x : RayGraph n r) : ∃ (e : Edge n r) (s : I), edge e s = x := by
  rcases exists_form x with ⟨j, t, ht, h, h'⟩ | ⟨i, k, h⟩
  · have h1 := Nat.floor_le ht
    have h2 := Nat.lt_floor_add_one t
    refine ⟨.inl (j, ⌊t⌋₊), ⟨t - ⌊t⌋₊, mem_Icc.2 ⟨by linarith, by linarith⟩⟩, ?_⟩
    rw [edge_inl, eq_ray ht h h']
    exact congrArg (⇑(ray j)) (by simp)
  · have hpi := Real.pi_pos
    obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, s ∈ Icc (0 : ℝ) 1 ∧ Circle.exp (2 * π * s) = ang x := by
      have h1 := Complex.neg_pi_lt_arg (ang x)
      have h2 := Complex.arg_le_pi (ang x)
      have h5 : 2 * π * (Complex.arg (ang x) / (2 * π)) = Complex.arg (ang x) := by
        field_simp
      by_cases h3 : 0 ≤ Complex.arg (ang x)
      · refine ⟨Complex.arg (ang x) / (2 * π), mem_Icc.2 ⟨by positivity, ?_⟩, ?_⟩
        · rw [div_le_one (by positivity)]
          linarith
        · rw [h5, Circle.exp_arg]
      · have h3' := not_le.1 h3
        refine ⟨Complex.arg (ang x) / (2 * π) + 1, mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
        · have h4 : -1 ≤ Complex.arg (ang x) / (2 * π) := by
            rw [le_div_iff₀ (by positivity)]
            linarith
          linarith
        · have h4 : Complex.arg (ang x) / (2 * π) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg h3'.le (by positivity)
          linarith
        · rw [mul_add, h5, mul_one, Circle.exp_add_two_pi, Circle.exp_arg]
    refine ⟨.inr (i, k), ⟨s, hs⟩, ?_⟩
    rw [edge_inr]
    exact ext_pos h.symm hs'

/-! ## Gluing -/

theorem vert_injective : Function.Injective (vert : Vertex n r → RayGraph n r) := by
  have h0 : ∀ (j : Fin n ⊕ Fin r) (k : ℕ), (origin : RayGraph n r) ≠ ray j ((k : ℝ) + 1) := by
    intro j k h
    have h1 := congrArg height h
    have h2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [height_origin, height_ray j h2.le] at h1
    linarith
  rintro (_ | ⟨j, k⟩) (_ | ⟨j', k'⟩) h
  · rfl
  · exact absurd h (h0 j' k')
  · exact absurd h.symm (h0 j k)
  · have h1 := congrArg pos h
    rw [vert_some, vert_some, pos_ray j (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
      pos_ray j' (by positivity : (0 : ℝ) ≤ (k' : ℝ) + 1)] at h1
    obtain ⟨rfl, h2⟩ := single_inj (by positivity) h1
    have h3 : (k : ℝ) = k' := by linarith
    rw [Nat.cast_injective h3]

theorem exp_ne_one {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : Circle.exp (2 * π * s) ≠ 1 := by
  have hpi := Real.pi_pos
  intro h
  rw [← Circle.exp_zero] at h
  have h2 := Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by linarith)
    (mem_Ico.2 ⟨by positivity, by nlinarith⟩) (mem_Ico.2 ⟨le_rfl, by positivity⟩) h
  have h3 : 0 < 2 * π * s := by positivity
  linarith

theorem ang_vert (v : Vertex n r) : ang (vert v) = 1 := by
  rcases v with _ | ⟨j, k⟩ <;> rfl

/-- The inner points of an edge are not vertices. -/
theorem edge_ne_vert (e : Edge n r) {s : I} (h0 : 0 < (s : ℝ)) (h1 : (s : ℝ) < 1)
    (v : Vertex n r) : edge e s ≠ vert v := by
  intro h
  rcases e with ⟨j, k⟩ | ⟨i, k⟩
  · have h2 := congrArg height h
    rw [height_of_single (pos_edge_inl j k s)] at h2
    obtain ⟨m, hm⟩ : ∃ m : ℕ, height (vert v) = m := by
      rcases v with _ | ⟨j', k'⟩
      · exact ⟨0, by rw [vert_none, height_origin, Nat.cast_zero]⟩
      · exact ⟨k' + 1, by rw [vert_some, height_ray j' (by positivity : (0 : ℝ) ≤ (k' : ℝ) + 1),
          Nat.cast_add, Nat.cast_one]⟩
    rw [hm] at h2
    have h3 : (k : ℝ) < m := by linarith
    have h4 : (m : ℝ) < ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have h5 : k < m := Nat.cast_lt.1 h3
    have h6 : m < k + 1 := Nat.cast_lt.1 h4
    omega
  · have h2 := congrArg ang h
    rw [ang_vert, edge_inr, ang_circ] at h2
    exact exp_ne_one h0 h1 h2

/-- An inner point of an edge determines the edge and the parameter. -/
theorem edge_inner_injective {e e' : Edge n r} {s s' : I} (h0 : 0 < (s : ℝ)) (h1 : (s : ℝ) < 1)
    (h0' : 0 < (s' : ℝ)) (h1' : (s' : ℝ) < 1) (h : edge e s = edge e' s') : e = e' ∧ s = s' := by
  have hpi := Real.pi_pos
  have hp := congrArg pos h
  have ha := congrArg ang h
  rcases e with ⟨j, k⟩ | ⟨i, k⟩ <;> rcases e' with ⟨j', k'⟩ | ⟨i', k'⟩
  · rw [pos_edge_inl, pos_edge_inl] at hp
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    obtain ⟨rfl, h3⟩ := single_inj (by linarith) hp
    have h4 : (k : ℝ) < ((k' + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have h5 : (k' : ℝ) < ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have h6 : k < k' + 1 := Nat.cast_lt.1 h4
    have h7 : k' < k + 1 := Nat.cast_lt.1 h5
    obtain rfl : k = k' := by omega
    exact ⟨rfl, Subtype.ext (by linarith)⟩
  · rw [edge_inl, edge_inr, ang_ray, ang_circ] at ha
    exact absurd ha.symm (exp_ne_one h0' h1')
  · rw [edge_inl, edge_inr, ang_ray, ang_circ] at ha
    exact absurd ha (exp_ne_one h0 h1)
  · rw [pos_edge_inr, pos_edge_inr] at hp
    obtain ⟨h2, h3⟩ := single_inj (by positivity) hp
    obtain rfl : i = i' := Sum.inl_injective h2
    have h4 : (k : ℝ) = k' := by linarith
    obtain rfl : k = k' := Nat.cast_injective h4
    rw [edge_inr, edge_inr, ang_circ, ang_circ] at ha
    have h5 := Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by linarith)
      (mem_Ico.2 ⟨by positivity, by nlinarith⟩) (mem_Ico.2 ⟨by positivity, by nlinarith⟩) ha
    exact ⟨rfl, Subtype.ext (mul_left_cancel₀ (by positivity : 2 * π ≠ 0) h5)⟩

theorem locallyFinite_edge : LocallyFinite fun e : Edge n r ↦ range (edge e) := by
  intro x
  refine ⟨{y | height y < height x + 1},
    (isOpen_lt continuous_height continuous_const).mem_nhds (by simp), ?_⟩
  refine (finite_lev_le (⌊height x + 1⌋₊)).subset ?_
  rintro e ⟨_, ⟨s, rfl⟩, hs⟩
  have h1 : height (edge e s) < height x + 1 := hs
  exact Nat.le_floor ((lev_le_height e s).trans h1.le)

/-- Values on the vertices and paths on the edges, with matching ends, give a continuous map. -/
theorem exists_glue {Z : Type*} [TopologicalSpace Z] (zv : Vertex n r → Z)
    (ze : ∀ e, Path (zv (src e)) (zv (tgt e))) :
    ∃ G : C(RayGraph n r, Z), ∀ e s, G (edge e s) = ze e s := by
  have hend : ∀ (e : Edge n r) (s : I), ¬ (0 < (s : ℝ) ∧ (s : ℝ) < 1) →
      ∃ v, edge e s = vert v ∧ ze e s = zv v := by
    intro e s hs
    have h : s = 0 ∨ s = 1 := by
      by_contra hcon
      rw [not_or] at hcon
      refine hs ⟨lt_of_le_of_ne s.2.1 fun h ↦ hcon.1 (Subtype.ext h.symm),
        lt_of_le_of_ne s.2.2 fun h ↦ hcon.2 (Subtype.ext h)⟩
    rcases h with rfl | rfl
    · exact ⟨src e, (edge e).source, (ze e).source⟩
    · exact ⟨tgt e, (edge e).target, (ze e).target⟩
  have hwd : ∀ (e e' : Edge n r) (s s' : I), edge e s = edge e' s' → ze e s = ze e' s' := by
    intro e e' s s' h
    by_cases hs : 0 < (s : ℝ) ∧ (s : ℝ) < 1
    · by_cases hs' : 0 < (s' : ℝ) ∧ (s' : ℝ) < 1
      · obtain ⟨rfl, rfl⟩ := edge_inner_injective hs.1 hs.2 hs'.1 hs'.2 h
        rfl
      · obtain ⟨v, hv, -⟩ := hend e' s' hs'
        exact absurd (h.trans hv) (edge_ne_vert e hs.1 hs.2 v)
    · obtain ⟨v, hv, hv'⟩ := hend e s hs
      by_cases hs' : 0 < (s' : ℝ) ∧ (s' : ℝ) < 1
      · exact absurd (h.symm.trans hv) (edge_ne_vert e' hs'.1 hs'.2 v)
      · obtain ⟨w, hw, hw'⟩ := hend e' s' hs'
        have hvw : v = w := vert_injective (hv.symm.trans (h.trans hw))
        rw [hv', hw', hvw]
  choose e s hes using exists_edge (n := n) (r := r)
  have hG : ∀ e' s', ze (e (edge e' s')) (s (edge e' s')) = ze e' s' :=
    fun e' s' ↦ hwd _ _ _ _ (hes _)
  refine ⟨⟨fun x ↦ ze (e x) (s x), ?_⟩, hG⟩
  refine continuous_iff_isClosed.2 fun C hC ↦ ?_
  have h1 : (fun x ↦ ze (e x) (s x)) ⁻¹' C = ⋃ e', edge e' '' (ze e' ⁻¹' C) := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      exact ⟨e x, s x, hx, hes x⟩
    · rintro ⟨e', s', hs', rfl⟩
      change ze (e (edge e' s')) (s (edge e' s')) ∈ C
      rw [hG]
      exact hs'
  rw [h1]
  have h2 : LocallyFinite fun e' : Edge n r ↦ edge e' '' (ze e' ⁻¹' C) :=
    locallyFinite_edge.subset fun e' ↦ image_subset_range _ _
  refine h2.isClosed_iUnion fun e' ↦ ?_
  exact ((hC.preimage (ze e').continuous).isCompact.image (edge e').continuous).isClosed

/-- Two maps that agree on all edges are equal. -/
theorem eq_of_edge {Z : Type*} {f g : RayGraph n r → Z}
    (h : ∀ e s, f (edge e s) = g (edge e s)) (x : RayGraph n r) : f x = g x := by
  obtain ⟨e, s, rfl⟩ := exists_edge x
  exact h e s

/-! ## Properness -/

theorem isCompact_height_le (R : ℝ) : IsCompact {x : RayGraph n r | height x ≤ R} := by
  have h1 : IsCompact (⋃ e ∈ {e : Edge n r | lev e ≤ ⌊R⌋₊}, range (edge e)) :=
    (finite_lev_le ⌊R⌋₊).isCompact_biUnion fun e _ ↦ isCompact_range (edge e).continuous
  refine h1.of_isClosed_subset (isClosed_le continuous_height continuous_const) ?_
  intro x hx
  obtain ⟨e, s, rfl⟩ := exists_edge x
  exact mem_biUnion (Nat.le_floor ((lev_le_height e s).trans hx)) (mem_range_self s)

/-- A continuous map `g` to the graph is proper if and only if `height ∘ g` is large far out. Here
`k` measures how far out a point of the source is. -/
theorem isProperMap_iff_height {Y : Type*} [TopologicalSpace Y] {k : Y → ℝ} (hk : Continuous k)
    (hc : ∀ R, IsCompact {y | k y ≤ R}) {g : Y → RayGraph n r} (hg : Continuous g) :
    IsProperMap g ↔ ∀ R : ℝ, ∃ R' : ℝ, ∀ y, R' ≤ k y → R ≤ height (g y) := by
  constructor
  · intro h R
    have h1 := h.isCompact_preimage (isCompact_height_le (n := n) (r := r) R)
    obtain ⟨M, hM⟩ := h1.bddAbove_image hk.continuousOn
    refine ⟨M + 1, fun y hy ↦ ?_⟩
    by_contra hcon
    have h2 : k y ≤ M := hM ⟨y, (not_le.1 hcon).le, rfl⟩
    linarith
  · intro h
    refine isProperMap_iff_isCompact_preimage.2 ⟨hg, fun K hK ↦ ?_⟩
    obtain ⟨M, hM⟩ := hK.bddAbove_image continuous_height.continuousOn
    obtain ⟨R', hR'⟩ := h (M + 1)
    refine (hc R').of_isClosed_subset (hK.isClosed.preimage hg) fun y hy ↦ ?_
    change k y ≤ R'
    by_contra hcon
    have h1 := hR' y (not_le.1 hcon).le
    have h2 : height (g y) ≤ M := hM ⟨g y, hy, rfl⟩
    linarith

/-- The case of a map from the graph to itself. -/
theorem isProperMap_iff (f : C(RayGraph n r, RayGraph n r)) :
    IsProperMap f ↔ ∀ R : ℝ, ∃ R' : ℝ, ∀ x, R' ≤ height x → R ≤ height (f x) :=
  isProperMap_iff_height continuous_height isCompact_height_le f.continuous

/-- The case of a homotopy. -/
theorem isProperMap_iff_homotopy {f g : C(RayGraph n r, RayGraph n r)} (H : f.Homotopy g) :
    IsProperMap H ↔ ∀ R : ℝ, ∃ R' : ℝ, ∀ p : I × RayGraph n r,
      R' ≤ height p.2 → R ≤ height (H p) := by
  refine isProperMap_iff_height (k := fun p : I × RayGraph n r ↦ height p.2)
    (continuous_height.comp continuous_snd) (fun R ↦ ?_) H.continuous
  have h1 : {p : I × RayGraph n r | height p.2 ≤ R} =
      (univ : Set I) ×ˢ {x : RayGraph n r | height x ≤ R} := by
    ext p
    simp
  rw [h1]
  exact isCompact_univ.prod (isCompact_height_le R)

/-- A map that moves only points of bounded height is proper. -/
theorem isProperMap_of_eq (f : C(RayGraph n r, RayGraph n r)) {R₀ : ℝ}
    (h : ∀ x, R₀ ≤ height x → f x = x) : IsProperMap f := by
  refine (isProperMap_iff f).2 fun R ↦ ⟨max R R₀, fun x hx ↦ ?_⟩
  rw [h x ((le_max_right _ _).trans hx)]
  exact (le_max_left _ _).trans hx

end Graph

end RayGraphs

end
