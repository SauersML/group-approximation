import GroupApproximation.HopfDegreeOne.Polygon
import GroupApproximation.HopfDegreeOne.Plane

/-!
# The complex of a finite presentation is a finite simplicial complex, up to homotopy

`exists_triangulation`: for every finite presentation, `PC rel` is homotopy equivalent to the
realization of a finite simplicial complex.

The complex `Mesh.complex` has three kinds of vertices: those of the wedge of triangles
(`wedgeComplex`), `N` positions on a cycle for every relator, and one apex for every relator.  Every
position has a label, the vertex that the relator passes there.  A face is either a set without
apices whose labels lie on one edge of the wedge, or a subset of a triangle with an apex and two
neighbouring positions of its cycle.  So it is a neighbourhood `Mesh.cyl` of the wedge together with
a cone for every relator.

* `Mesh.slideMap` moves `Mesh.cyl` to the wedge, by a formula, over the map `Mesh.ret` to the wedge.
* `Mesh.exists_out`: maps out of the complex are maps of `Mesh.cyl` and of the cones that fit.
* `Mesh.exists_disc`: the cone, with a collar in which the boundary slides to the wedge.
* `Mesh.exists_homotopyEquiv`: the two maps and the two homotopies.
-/


namespace GroupApproximation.HopfDegreeOne

open Topology
open scoped unitInterval Classical ContinuousMap

noncomputable section

namespace Triang

/-! ## Compactness, and complexes over a complex -/

section Comap

variable {V W : Type}

theorem isCompact_space [Fintype V] (L : FinComplex V) : IsCompact L.space := by
  have h1 : L.space = (⋃ A ∈ L.faces, ⋃ v : V, {x : V → ℝ | x v = 1 ∧ ∀ u, u ∉ A → x u = 0}) ∩
      Set.Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨h0, ⟨v, hv⟩, A, hA, h⟩
      refine ⟨Set.mem_iUnion₂.2 ⟨A, hA, Set.mem_iUnion.2 ⟨v, hv, fun u hu ↦ ?_⟩⟩,
        fun u ↦ (h0 u).1, fun u ↦ (h0 u).2⟩
      exact le_antisymm (not_lt.1 fun h2 ↦ hu (h u h2)) (h0 u).1
    · rintro ⟨h, h0, h1⟩
      obtain ⟨A, hA, h⟩ := Set.mem_iUnion₂.1 h
      obtain ⟨v, hv, h⟩ := Set.mem_iUnion.1 h
      refine ⟨fun u ↦ ⟨h0 u, h1 u⟩, ⟨v, hv⟩, A, hA, fun u hu ↦ ?_⟩
      by_contra h2
      rw [h u h2] at hu
      exact lt_irrefl _ hu
  rw [h1]
  refine isCompact_Icc.inter_left ((Set.toFinite _).isClosed_biUnion fun A _ ↦
    isClosed_iUnion_of_finite fun v ↦ ?_)
  have h2 : IsClosed {x : V → ℝ | x v = 1} := isClosed_eq (continuous_apply v) continuous_const
  have h3 : IsClosed {x : V → ℝ | ∀ u, u ∉ A → x u = 0} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun u ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply u) continuous_const
  exact h2.inter h3

/-- The complex of all sets of vertices whose image is a face. -/
def comap (K : FinComplex W) (f : V → W) : FinComplex V where
  faces := {A | ∃ B ∈ K.faces, ∀ u ∈ A, f u ∈ B}
  down_closed := by
    rintro A A' ⟨B, hB, hA⟩ h
    exact ⟨B, hB, fun u hu ↦ hA u (h hu)⟩
  singleton_mem := fun v ↦ ⟨{f v}, K.singleton_mem _, fun u hu ↦ by
    rw [Finset.mem_singleton.1 hu]
    exact Finset.mem_singleton_self _⟩

variable [Fintype V] {K : FinComplex W} {f : V → W}

theorem mem_comap_space {x : V → ℝ} (h0 : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (h1 : ∃ v, x v = 1)
    (h : ∃ B ∈ K.faces, ∀ v, 0 < x v → f v ∈ B) : x ∈ (comap K f).space := by
  obtain ⟨B, hB, h⟩ := h
  exact ⟨h0, h1, Finset.univ.filter fun v ↦ f v ∈ B,
    ⟨B, hB, fun u hu ↦ (Finset.mem_filter.1 hu).2⟩,
    fun v hv ↦ Finset.mem_filter.2 ⟨Finset.mem_univ v, h v hv⟩⟩

theorem exists_face_of_comap {x : V → ℝ} (hx : x ∈ (comap K f).space) :
    ∃ B ∈ K.faces, ∀ v, 0 < x v → f v ∈ B := by
  obtain ⟨-, -, A, ⟨B, hB, hA⟩, h⟩ := hx
  exact ⟨B, hB, fun v hv ↦ hA v (h v hv)⟩

variable [Fintype W]

/-- The map of the realizations. -/
def pushMap (K : FinComplex W) (f : V → W) : C((comap K f).space, K.space) where
  toFun x := ⟨pushLabel f x.1, by
    obtain ⟨h0, ⟨v, hv⟩, -⟩ := x.2
    obtain ⟨B, hB, hx⟩ := exists_face_of_comap x.2
    have h2 : ∀ w, pushLabel f x.1 w ≤ 1 := fun w ↦
      pushLabel_le zero_le_one (fun u ↦ (h0 u).1) fun u _ ↦ (h0 u).2
    refine ⟨fun w ↦ ⟨pushLabel_nonneg f x.1 w, h2 w⟩,
      ⟨f v, le_antisymm (h2 _) (hv.symm.le.trans (le_pushLabel f x.1 v))⟩, B, hB, fun w hw ↦ ?_⟩
    obtain ⟨u, hu, hu'⟩ := exists_of_pushLabel_pos (fun u ↦ (h0 u).1) hw
    rw [← hu]
    exact hx u hu'⟩
  continuous_toFun := ((continuous_pushLabel f).comp continuous_subtype_val).subtype_mk _

end Comap

theorem half_mem (v : I) : (0 : ℝ) ≤ (1 + (v : ℝ)) / 2 ∧ (1 + (v : ℝ)) / 2 ≤ 1 := by
  constructor
  · linarith [v.2.1]
  · linarith [v.2.2]

/-- A number of positions that is large enough for all relators. -/
structure Mesh {S R : Type} (rel : R → List (S × Bool)) where
  N : ℕ
  three_le : 3 ≤ N
  length_lt : ∀ r, 3 * (rel r).length < N

theorem exists_mesh {S R : Type} [Fintype R] (rel : R → List (S × Bool)) : Nonempty (Mesh rel) :=
  ⟨{ N := 3 * ∑ r, (rel r).length + 3
     three_le := by omega
     length_lt := fun r ↦ by
      have h : (rel r).length ≤ ∑ r, (rel r).length :=
        Finset.single_le_sum (f := fun r ↦ (rel r).length) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ r)
      omega }⟩

namespace Mesh

variable {S R : Type} [Fintype S] [Fintype R] {rel : R → List (S × Bool)} (M : Mesh rel)

theorem pos_N : 0 < M.N := lt_of_lt_of_le (by norm_num) M.three_le

instance : NeZero M.N := ⟨M.pos_N.ne'⟩

/-! ## The complex -/

/-- The vertices of the wedge and the positions. -/
abbrev Vert : Type := Option (S × Bool) ⊕ (R × ZMod M.N)

/-- The label of a position is the vertex of the wedge that the relator passes there. -/
def label : M.Vert → Option (S × Bool) := Sum.elim id fun p ↦ lab (rel p.1) p.2.val

/-- The `j`-th position of a relator. -/
def pos (r : R) (j : ℕ) : M.Vert := .inr (r, (j : ZMod M.N))

theorem label_pos (r : R) {j : ℕ} (hj : j ≤ M.N) : M.label (M.pos r j) = lab (rel r) j := by
  change lab (rel r) (j : ZMod M.N).val = lab (rel r) j
  rcases hj.lt_or_eq with h | h
  · rw [ZMod.val_natCast_of_lt h]
  · rw [h, ZMod.natCast_self, ZMod.val_zero, lab_zero, lab_of_le _ _ (M.length_lt r).le]

theorem isCycle_pos (r : R) : IsCycle M.N (M.pos r) where
  three_le := M.three_le
  closed := by
    unfold pos
    rw [ZMod.natCast_self, Nat.cast_zero]
  inj := by
    intro i j hi hj h
    have h2 : ((i : ℕ) : ZMod M.N) = (j : ℕ) := congrArg Prod.snd (Sum.inr.inj h)
    have h3 := (ZMod.natCast_eq_natCast_iff' i j M.N).1 h2
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h3

/-- The neighbourhood of the wedge: all sets of vertices whose labels lie on one edge. -/
def cyl : FinComplex M.Vert := comap (wedgeComplex S) M.label

/-- The whole complex, with a cone over every cycle. -/
def complex : FinComplex (M.Vert ⊕ R) where
  faces := {A | (∃ B ∈ (wedgeComplex S).faces, ∀ u ∈ A, ∃ c, u = .inl c ∧ M.label c ∈ B) ∨
    ∃ (r : R) (j : ℕ), j < M.N ∧
      ∀ u ∈ A, u = .inr r ∨ u = .inl (M.pos r j) ∨ u = .inl (M.pos r (j + 1))}
  down_closed := by
    rintro A A' (⟨B, hB, hA⟩ | ⟨r, j, hj, hA⟩) h
    · exact Or.inl ⟨B, hB, fun u hu ↦ hA u (h hu)⟩
    · exact Or.inr ⟨r, j, hj, fun u hu ↦ hA u (h hu)⟩
  singleton_mem := by
    rintro (c | r)
    · exact Or.inl ⟨{M.label c}, (wedgeComplex S).singleton_mem _, fun u hu ↦
        ⟨c, Finset.mem_singleton.1 hu, Finset.mem_singleton_self _⟩⟩
    · exact Or.inr ⟨r, 0, M.pos_N, fun u hu ↦ Or.inl (Finset.mem_singleton.1 hu)⟩

/-- The neighbourhood in the whole complex. -/
def incl : C(M.cyl.space, M.complex.space) where
  toFun x := ⟨Sum.elim x.1 fun _ ↦ 0, by
    obtain ⟨h0, ⟨v, hv⟩, -⟩ := x.2
    obtain ⟨B, hB, hx⟩ := exists_face_of_comap x.2
    refine ⟨?_, ⟨.inl v, hv⟩, Finset.univ.filter fun u ↦ ∃ c, u = .inl c ∧ M.label c ∈ B,
      Or.inl ⟨B, hB, fun u hu ↦ (Finset.mem_filter.1 hu).2⟩, ?_⟩
    · rintro (c | r)
      · exact h0 c
      · exact ⟨le_rfl, zero_le_one⟩
    · rintro (c | r) hc
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, c, rfl, hx c hc⟩
      · exact absurd hc (lt_irrefl _)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi ?_) _
    rintro (c | r)
    · exact (continuous_apply c).comp continuous_subtype_val
    · exact continuous_const

theorem incl_injective : Function.Injective M.incl := by
  intro x y h
  exact Subtype.ext (funext fun c ↦ congrFun (congrArg Subtype.val h) (.inl c))

/-! ## The cycles -/

theorem time_mem_N (r : R) (t : I) : 0 ≤ time (rel r) M.N t ∧ time (rel r) M.N t ≤ M.N :=
  time_mem (by exact_mod_cast M.length_lt r) t

theorem exists_face_pos (r : R) (j : ℕ) (hj : j < M.N) :
    ∃ s ∈ M.cyl.faces, M.pos r j ∈ s ∧ M.pos r (j + 1) ∈ s := by
  obtain ⟨B, hB, h1, h2⟩ := exists_face_of_isEdge (isEdge_lab (rel r) j)
  refine ⟨{M.pos r j, M.pos r (j + 1)}, ⟨B, hB, fun u hu ↦ ?_⟩, by simp, by simp⟩
  rw [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · rw [M.label_pos r hj.le]
    exact h1
  · rw [M.label_pos r hj]
    exact h2

/-- The cycle of a relator, run through as the relator is. -/
def bd (r : R) : C(I, M.cyl.space) where
  toFun t := ⟨poly M.N (M.pos r) (time (rel r) M.N t),
    poly_mem M.pos_N (M.exists_face_pos r) (M.time_mem_N r t).1 (M.time_mem_N r t).2⟩
  continuous_toFun :=
    ((continuous_poly M.N _).comp (time (rel r) M.N).continuous).subtype_mk _

theorem bd_zero_eq_one (r : R) : M.bd r 0 = M.bd r 1 := by
  refine Subtype.ext ?_
  change poly M.N (M.pos r) (time (rel r) M.N 0) = poly M.N (M.pos r) (time (rel r) M.N 1)
  rw [(time (rel r) M.N).source, (time (rel r) M.N).target, poly_zero M.pos_N,
    poly_natCast M.pos_N le_rfl, (M.isCycle_pos r).closed]

theorem exists_bd_eq_seg (r : R) (t : I) : ∃ (j : ℕ) (τ : ℝ), j < M.N ∧ 0 ≤ τ ∧ τ ≤ 1 ∧
    (M.bd r t).1 = seg (M.pos r j) (M.pos r (j + 1)) τ := by
  obtain ⟨j, hj, h1, h2⟩ := exists_step M.pos_N (M.time_mem_N r t).1 (M.time_mem_N r t).2
  exact ⟨j, _, hj, by linarith, by linarith, poly_eq_seg hj _ h1 h2⟩

theorem exists_bd (r : R) {j : ℕ} (hj : j < M.N) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    ∃ t, (M.bd r t).1 = seg (M.pos r j) (M.pos r (j + 1)) τ := by
  have hj1 : (j : ℝ) + 1 ≤ M.N := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  obtain ⟨t, ht⟩ := exists_time_eq (rel r) (L := M.N) (T := j + τ) (by linarith) (by linarith)
  refine ⟨t, ?_⟩
  change poly M.N (M.pos r) (time (rel r) M.N t) = _
  rw [ht, poly_eq_seg (j := j) hj _ (by linarith) (by linarith), add_sub_cancel_left]

theorem bd_inj {r : R} {t t' : I} (h : M.bd r t = M.bd r t') :
    t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0) := by
  have hi : Function.Injective (time (rel r) M.N) :=
    (strictMono_time (rel r) M.N (by exact_mod_cast M.length_lt r)).injective
  have h0 : ∀ {u : I}, time (rel r) M.N u = 0 → u = 0 := fun hu ↦
    hi (hu.trans (time (rel r) M.N).source.symm)
  have h1 : ∀ {u : I}, time (rel r) M.N u = M.N → u = 1 := fun hu ↦
    hi (hu.trans (time (rel r) M.N).target.symm)
  rcases (M.isCycle_pos r).poly_inj le_rfl (M.time_mem_N r t).1 (M.time_mem_N r t).2
    (M.time_mem_N r t').1 (M.time_mem_N r t').2 (congrArg Subtype.val h) with
    h2 | ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact Or.inl (hi h2)
  · exact Or.inr (Or.inl ⟨h0 h2, h1 h3⟩)
  · exact Or.inr (Or.inr ⟨h1 h2, h0 h3⟩)

/-! ## The neighbourhood slides to the wedge -/

/-- The map to the wedge given by the labels. -/
def ret : C(M.cyl.space, (wedgeComplex S).space) := pushMap (wedgeComplex S) M.label

/-- The cycle of a relator goes to the loop of the relator. -/
theorem ret_bd (r : R) (t : I) :
    M.ret (M.bd r t) = wordPath (loopK M.three_le) (rel r) t := by
  refine Subtype.ext ?_
  rw [wordPath_val M.three_le (rel r) M.N (by exact_mod_cast M.length_lt r) le_rfl t]
  exact pushLabel_poly M.label M.pos_N (fun j hj ↦ M.label_pos r hj) (M.time_mem_N r t).1
    (M.time_mem_N r t).2

/-- The wedge in the neighbourhood. -/
def sect : C((wedgeComplex S).space, M.cyl.space) where
  toFun x := ⟨Sum.elim x.1 fun _ ↦ 0, by
    obtain ⟨h0, ⟨v, hv⟩, B, hB, hx⟩ := x.2
    refine mem_comap_space ?_ ⟨.inl v, hv⟩ ⟨B, hB, ?_⟩
    · rintro (c | r)
      · exact h0 c
      · exact ⟨le_rfl, zero_le_one⟩
    · rintro (c | r) hc
      · exact hx c hc
      · exact absurd hc (lt_irrefl _)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi ?_) _
    rintro (c | r)
    · exact (continuous_apply c).comp continuous_subtype_val
    · exact continuous_const

section Slide

/-- The values at the wedge are raised to those at the labels, then the positions disappear. -/
def slide (x : M.Vert → ℝ) (s : ℝ) : M.Vert → ℝ :=
  Sum.elim (fun v ↦ max (x (.inl v)) (min 1 (2 - 2 * s) * pushLabel M.label x v))
    fun p ↦ min 1 (2 * s) * x (.inr p)

theorem continuous_slide : Continuous fun q : (M.Vert → ℝ) × ℝ ↦ M.slide q.1 q.2 := by
  refine continuous_pi ?_
  rintro (v | p)
  · have h1 : Continuous fun q : (M.Vert → ℝ) × ℝ ↦ q.1 (.inl v) :=
      (continuous_apply _).comp continuous_fst
    have h2 : Continuous fun q : (M.Vert → ℝ) × ℝ ↦ pushLabel M.label q.1 v :=
      (continuous_apply v).comp ((continuous_pushLabel M.label).comp continuous_fst)
    have h3 : Continuous fun q : (M.Vert → ℝ) × ℝ ↦ min 1 (2 - 2 * q.2) := by fun_prop
    exact h1.max (h3.mul h2)
  · have h1 : Continuous fun q : (M.Vert → ℝ) × ℝ ↦ q.1 (.inr p) :=
      (continuous_apply _).comp continuous_fst
    have h3 : Continuous fun q : (M.Vert → ℝ) × ℝ ↦ min 1 (2 * q.2) := by fun_prop
    exact h3.mul h1

variable {x : M.Vert → ℝ} (hx : ∀ u, 0 ≤ x u) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)

include hx

theorem slide_zero : M.slide x 0 = Sum.elim (pushLabel M.label x) fun _ ↦ 0 := by
  have e1 : min (1 : ℝ) (2 - 2 * 0) = 1 := min_eq_left (by norm_num)
  have e2 : min (1 : ℝ) (2 * 0) = 0 := (min_eq_right (by norm_num)).trans (mul_zero 2)
  funext u
  obtain v | p := u
  · change max (x (.inl v)) (min (1 : ℝ) (2 - 2 * 0) * pushLabel M.label x v) =
      pushLabel M.label x v
    rw [e1, one_mul]
    exact max_eq_right (le_pushLabel M.label x (.inl v))
  · change min (1 : ℝ) (2 * 0) * x (.inr p) = 0
    rw [e2, zero_mul]

theorem slide_one : M.slide x 1 = x := by
  have e1 : min (1 : ℝ) (2 - 2 * 1) = 0 := (min_eq_right (by norm_num)).trans (by norm_num)
  have e2 : min (1 : ℝ) (2 * 1) = 1 := min_eq_left (by norm_num)
  funext u
  obtain v | p := u
  · change max (x (.inl v)) (min (1 : ℝ) (2 - 2 * 1) * pushLabel M.label x v) = x (.inl v)
    rw [e1, zero_mul]
    exact max_eq_left (hx _)
  · change min (1 : ℝ) (2 * 1) * x (.inr p) = x (.inr p)
    rw [e2, one_mul]

omit hx in
/-- No point loses its place: at some vertex with the same label the value is at least as large. -/
theorem exists_le_slide (u : M.Vert) (s : ℝ) :
    ∃ u', M.label u' = M.label u ∧ x u ≤ M.slide x s u' := by
  rcases le_total s (1 / 2) with h | h
  · refine ⟨.inl (M.label u), rfl, (le_pushLabel M.label x u).trans ?_⟩
    change _ ≤ max (x (.inl (M.label u))) (min 1 (2 - 2 * s) * pushLabel M.label x (M.label u))
    rw [min_eq_left (by linarith), one_mul]
    exact le_max_right _ _
  · refine ⟨u, rfl, ?_⟩
    obtain v | p := u
    · exact le_max_left _ _
    · change _ ≤ min 1 (2 * s) * x (.inr p)
      rw [min_eq_left (by linarith), one_mul]

include h0 h1

theorem slide_nonneg (u : M.Vert) : 0 ≤ M.slide x s u := by
  obtain v | p := u
  · exact le_max_of_le_left (hx _)
  · exact mul_nonneg (le_min zero_le_one (by linarith)) (hx _)

theorem slide_le (u : M.Vert) : M.slide x s u ≤ pushLabel M.label x (M.label u) := by
  obtain v | p := u
  · change max _ _ ≤ _
    exact max_le (le_pushLabel M.label x (.inl v))
      (mul_le_of_le_one_left (pushLabel_nonneg _ _ _) (min_le_left _ _))
  · exact (mul_le_of_le_one_left (hx _) (min_le_left _ _)).trans (le_pushLabel M.label x (.inr p))

theorem pushLabel_slide : pushLabel M.label (M.slide x s) = pushLabel M.label x := by
  funext v
  refine le_antisymm (pushLabel_le (pushLabel_nonneg _ _ _) (M.slide_nonneg hx h0 h1) ?_)
    (pushLabel_le (pushLabel_nonneg _ _ _) hx ?_)
  · intro u hu
    rw [← hu]
    exact M.slide_le hx h0 h1 u
  · intro u hu
    obtain ⟨u', h2, h3⟩ := M.exists_le_slide (x := x) u s
    rw [← hu, ← h2]
    exact h3.trans (le_pushLabel M.label _ u')

omit hx in
theorem slide_mem (hx : x ∈ M.cyl.space) : M.slide x s ∈ M.cyl.space := by
  have hx2 := hx
  obtain ⟨hx0, ⟨u, hu⟩, -⟩ := hx2
  obtain ⟨B, hB, hB'⟩ := exists_face_of_comap hx
  have hx' : ∀ u, 0 ≤ x u := fun u ↦ (hx0 u).1
  have h2 : ∀ u, M.slide x s u ≤ 1 := fun u ↦ (M.slide_le hx' h0 h1 u).trans
    (pushLabel_le zero_le_one hx' fun u _ ↦ (hx0 u).2)
  refine mem_comap_space (fun u ↦ ⟨M.slide_nonneg hx' h0 h1 u, h2 u⟩) ?_ ⟨B, hB, fun u hu ↦ ?_⟩
  · obtain ⟨u', -, h3⟩ := M.exists_le_slide (x := x) u s
    exact ⟨u', le_antisymm (h2 u') (hu.symm.le.trans h3)⟩
  · obtain ⟨u', h3, h4⟩ := exists_of_pushLabel_pos hx' (hu.trans_le (M.slide_le hx' h0 h1 u))
    rw [← h3]
    exact hB' u' h4

end Slide

/-- The homotopy that slides the neighbourhood out of the wedge. -/
def slideMap : C(M.cyl.space × I, M.cyl.space) where
  toFun q := ⟨M.slide q.1.1 q.2, M.slide_mem q.2.2.1 q.2.2.2 q.1.2⟩
  continuous_toFun := by
    have h : Continuous fun q : M.cyl.space × I ↦ ((q.1.1, (q.2 : ℝ)) : (M.Vert → ℝ) × ℝ) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    exact (M.continuous_slide.comp h).subtype_mk _

theorem slideMap_zero (x : M.cyl.space) : M.slideMap (x, 0) = M.sect (M.ret x) :=
  Subtype.ext (M.slide_zero fun u ↦ (x.2.1 u).1)

theorem slideMap_one (x : M.cyl.space) : M.slideMap (x, 1) = x :=
  Subtype.ext (M.slide_one fun u ↦ (x.2.1 u).1)

theorem ret_slideMap (x : M.cyl.space) (s : I) : M.ret (M.slideMap (x, s)) = M.ret x :=
  Subtype.ext (M.pushLabel_slide (fun u ↦ (x.2.1 u).1) s.2.1 s.2.2)

theorem ret_sect (x : (wedgeComplex S).space) : M.ret (M.sect x) = x := by
  refine Subtype.ext (funext fun v ↦ ?_)
  have h0 : ∀ u, 0 ≤ (M.sect x).1 u := fun u ↦ ((M.sect x).2.1 u).1
  change pushLabel M.label (M.sect x).1 v = x.1 v
  refine le_antisymm (pushLabel_le (x.2.1 v).1 h0 ?_) (le_pushLabel M.label (M.sect x).1 (.inl v))
  rintro (w | p) hw
  · have hw' : w = v := hw
    rw [hw']
    exact le_rfl
  · exact (x.2.1 v).1

/-! ## The cones -/

/-- The cone of a relator; `v` is the distance to the cycle, and the apex is at `v = 1`. -/
def cone (r : R) : C(I × I, M.complex.space) where
  toFun p := ⟨Sum.elim (fun c ↦ min 1 (2 - 2 * (p.1 : ℝ)) * (M.bd r p.2).1 c)
      fun r' ↦ if r' = r then min 1 (2 * (p.1 : ℝ)) else 0, by
    obtain ⟨v, t⟩ := p
    have hv0 := v.2.1
    have hv1 := v.2.2
    have e1 : (0 : ℝ) ≤ min 1 (2 - 2 * (v : ℝ)) := le_min zero_le_one (by linarith)
    have e2 : (0 : ℝ) ≤ min 1 (2 * (v : ℝ)) := le_min zero_le_one (by linarith)
    obtain ⟨h0, ⟨c, hc⟩, -⟩ := (M.bd r t).2
    obtain ⟨j, τ, hj, -, -, hτ⟩ := M.exists_bd_eq_seg r t
    refine ⟨?_, ?_, Finset.univ.filter fun u ↦
      u = .inr r ∨ u = .inl (M.pos r j) ∨ u = .inl (M.pos r (j + 1)),
      Or.inr ⟨r, j, hj, fun u hu ↦ (Finset.mem_filter.1 hu).2⟩, ?_⟩
    · rintro (c | r')
      · exact ⟨mul_nonneg e1 (h0 c).1, mul_le_one₀ (min_le_left _ _) (h0 c).1 (h0 c).2⟩
      · change 0 ≤ (if r' = r then min 1 (2 * (v : ℝ)) else 0) ∧
          (if r' = r then min 1 (2 * (v : ℝ)) else 0) ≤ 1
        split_ifs
        · exact ⟨e2, min_le_left _ _⟩
        · exact ⟨le_rfl, zero_le_one⟩
    · rcases le_total (v : ℝ) (1 / 2) with h | h
      · refine ⟨.inl c, ?_⟩
        change min 1 (2 - 2 * (v : ℝ)) * (M.bd r t).1 c = 1
        rw [hc, min_eq_left (by linarith), one_mul]
      · refine ⟨.inr r, ?_⟩
        change (if r = r then min 1 (2 * (v : ℝ)) else 0) = 1
        rw [if_pos rfl, min_eq_left (by linarith)]
    · rintro (c | r') hc'
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr ?_⟩
        have h2 : 0 < (M.bd r t).1 c := pos_of_mul_pos_right hc' e1
        rw [hτ] at h2
        rcases eq_or_eq_of_seg_pos h2 with h3 | h3
        · exact Or.inl (congrArg Sum.inl h3)
        · exact Or.inr (congrArg Sum.inl h3)
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ?_⟩
        by_contra h2
        have h3 : ¬ r' = r := fun h4 ↦ h2 (congrArg Sum.inr h4)
        have h4 : 0 < (if r' = r then min 1 (2 * (v : ℝ)) else 0) := hc'
        rw [if_neg h3] at h4
        exact lt_irrefl _ h4⟩
  continuous_toFun := by
    have hv : Continuous fun p : I × I ↦ (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    refine Continuous.subtype_mk (continuous_pi ?_) _
    rintro (c | r')
    · have h1 : Continuous fun p : I × I ↦ (M.bd r p.2).1 c :=
        (continuous_apply c).comp
          (continuous_subtype_val.comp ((M.bd r).continuous.comp continuous_snd))
      have h2 : Continuous fun p : I × I ↦ min 1 (2 - 2 * (p.1 : ℝ)) := by fun_prop
      exact h2.mul h1
    · change Continuous fun p : I × I ↦ if r' = r then min 1 (2 * (p.1 : ℝ)) else 0
      by_cases h : r' = r
      · simp only [if_pos h]
        fun_prop
      · simp only [if_neg h]
        exact continuous_const

theorem cone_inl (r : R) (v t : I) (c : M.Vert) :
    (M.cone r (v, t)).1 (.inl c) = min 1 (2 - 2 * (v : ℝ)) * (M.bd r t).1 c := rfl

theorem cone_apex (r : R) (v t : I) : (M.cone r (v, t)).1 (.inr r) = min 1 (2 * (v : ℝ)) :=
  if_pos rfl

theorem cone_apex_of_ne {r r' : R} (h : r' ≠ r) (v t : I) :
    (M.cone r (v, t)).1 (.inr r') = 0 := if_neg h

theorem cone_zero (r : R) (t : I) : M.cone r (0, t) = M.incl (M.bd r t) := by
  have e1 : min (1 : ℝ) (2 - 2 * ((0 : I) : ℝ)) = 1 := min_eq_left (by
    change (1 : ℝ) ≤ 2 - 2 * 0
    norm_num)
  have e2 : min (1 : ℝ) (2 * ((0 : I) : ℝ)) = 0 := (min_eq_right (by
    change (2 : ℝ) * 0 ≤ 1
    norm_num)).trans (mul_zero 2)
  refine Subtype.ext (funext ?_)
  rintro (c | r')
  · rw [cone_inl, e1, one_mul]
    rfl
  · by_cases h : r' = r
    · rw [h, cone_apex, e2]
      rfl
    · rw [M.cone_apex_of_ne h]
      rfl

theorem cone_one (r : R) (t t' : I) : M.cone r (1, t) = M.cone r (1, t') := by
  have e1 : min (1 : ℝ) (2 - 2 * ((1 : I) : ℝ)) = 0 := by
    change min (1 : ℝ) (2 - 2 * 1) = 0
    exact (min_eq_right (by norm_num)).trans (by norm_num)
  refine Subtype.ext (funext ?_)
  rintro (c | r')
  · rw [cone_inl, cone_inl, e1, zero_mul, zero_mul]
  · rfl

theorem cone_sides (r : R) (v : I) : M.cone r (v, 0) = M.cone r (v, 1) := by
  refine Subtype.ext (funext ?_)
  rintro (c | r')
  · rw [cone_inl, cone_inl, M.bd_zero_eq_one r]
  · rfl

theorem incl_eq_cone {x : M.cyl.space} {r : R} {v t : I} (h : M.incl x = M.cone r (v, t)) :
    v = 0 ∧ x = M.bd r t := by
  have h1 : (0 : ℝ) = min 1 (2 * (v : ℝ)) :=
    (congrFun (congrArg Subtype.val h) (.inr r)).trans (M.cone_apex r v t)
  have h2 : v = 0 := by
    refine Subtype.ext (le_antisymm ?_ v.2.1)
    change (v : ℝ) ≤ 0
    by_contra h3
    have h4 : (0 : ℝ) < min 1 (2 * (v : ℝ)) := lt_min zero_lt_one (by linarith [not_le.1 h3])
    exact h4.ne h1
  refine ⟨h2, ?_⟩
  rw [h2, M.cone_zero] at h
  exact M.incl_injective h

theorem cone_eq_cone {r r' : R} {v v' t t' : I} (h : M.cone r (v, t) = M.cone r' (v', t')) :
    (v = 0 ∧ v' = 0 ∧ M.bd r t = M.bd r' t') ∨
      (r = r' ∧ v = v' ∧ (v = 1 ∨ t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0))) := by
  by_cases hv : v = 0
  · left
    rw [hv, M.cone_zero] at h
    exact ⟨hv, M.incl_eq_cone h⟩
  · right
    have hv0 : (0 : ℝ) < v := lt_of_le_of_ne v.2.1 fun h2 ↦ hv (Subtype.ext h2.symm)
    have h1 := congrFun (congrArg Subtype.val h) (.inr r)
    rw [M.cone_apex] at h1
    have hr : r = r' := by
      by_contra h2
      rw [M.cone_apex_of_ne h2] at h1
      have h3 : (0 : ℝ) < min 1 (2 * (v : ℝ)) := lt_min zero_lt_one (by linarith)
      exact h3.ne' h1
    subst hr
    rw [M.cone_apex] at h1
    have h2 : ∀ c, min 1 (2 - 2 * (v : ℝ)) * (M.bd r t).1 c =
        min 1 (2 - 2 * (v' : ℝ)) * (M.bd r t').1 c := fun c ↦
      congrFun (congrArg Subtype.val h) (.inl c)
    have hw0 : ∀ w : I, (0 : ℝ) ≤ min 1 (2 - 2 * (w : ℝ)) := fun w ↦
      le_min zero_le_one (by linarith [w.2.2])
    have h3 : min 1 (2 - 2 * (v : ℝ)) = min 1 (2 - 2 * (v' : ℝ)) := by
      obtain ⟨b0, ⟨c, hc⟩, -⟩ := (M.bd r t).2
      obtain ⟨b0', ⟨c', hc'⟩, -⟩ := (M.bd r t').2
      refine le_antisymm ?_ ?_
      · have h4 := h2 c
        rw [hc, mul_one] at h4
        rw [h4]
        exact mul_le_of_le_one_right (hw0 v') (b0' c).2
      · have h4 := h2 c'
        rw [hc', mul_one] at h4
        rw [← h4]
        exact mul_le_of_le_one_right (hw0 v) (b0 c').2
    have hvv : v = v' := by
      refine Subtype.ext ?_
      rcases le_total (v : ℝ) (1 / 2) with k | k <;> rcases le_total (v' : ℝ) (1 / 2) with k' | k'
      · rw [min_eq_right (by linarith), min_eq_right (by linarith)] at h1
        linarith
      · rw [min_eq_right (by linarith), min_eq_left (by linarith)] at h1
        rw [min_eq_left (by linarith), min_eq_right (by linarith)] at h3
        linarith
      · rw [min_eq_left (by linarith), min_eq_right (by linarith)] at h1
        rw [min_eq_right (by linarith), min_eq_left (by linarith)] at h3
        linarith
      · rw [min_eq_right (by linarith), min_eq_right (by linarith)] at h3
        linarith
    refine ⟨rfl, hvv, ?_⟩
    by_cases hv1 : v = 1
    · exact Or.inl hv1
    · right
      have h4 : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 fun h5 ↦ hv1 (Subtype.ext h5)
      have h5 : (0 : ℝ) < min 1 (2 - 2 * (v : ℝ)) := lt_min zero_lt_one (by linarith)
      refine M.bd_inj (Subtype.ext (funext fun c ↦ ?_))
      have h6 := h2 c
      rw [← h3] at h6
      exact mul_left_cancel₀ h5.ne' h6

/-- Every point lies in the neighbourhood of the wedge or on a cone. -/
theorem exists_incl_or_cone (y : M.complex.space) :
    (∃ x, y = M.incl x) ∨ ∃ r v t, y = M.cone r (v, t) := by
  obtain ⟨y, h0, ⟨u, hu⟩, A, hA, hy⟩ := y
  rcases hA with ⟨B, hB, hA⟩ | ⟨r, j, hj, hA⟩
  · left
    have h1 : ∀ r, y (.inr r) = 0 := by
      intro r
      refine le_antisymm (not_lt.1 fun h2 ↦ ?_) (h0 _).1
      obtain ⟨c, hc, -⟩ := hA _ (hy _ h2)
      exact Sum.inr_ne_inl hc
    refine ⟨⟨fun c ↦ y (.inl c), mem_comap_space (fun c ↦ h0 _) ?_ ⟨B, hB, fun c hc ↦ ?_⟩⟩, ?_⟩
    · obtain c | r := u
      · exact ⟨c, hu⟩
      · rw [h1 r] at hu
        exact absurd hu zero_ne_one
    · obtain ⟨c', hc', h2⟩ := hA _ (hy _ hc)
      rw [Sum.inl.inj hc']
      exact h2
    · refine Subtype.ext (funext ?_)
      rintro (c | r)
      · rfl
      · exact h1 r
  · right
    have ha := h0 (.inl (M.pos r j))
    have hb := h0 (.inl (M.pos r (j + 1)))
    have hq := h0 (.inr r)
    obtain ⟨b, hbdef⟩ : ∃ b, b = max (y (.inl (M.pos r j))) (y (.inl (M.pos r (j + 1)))) :=
      ⟨_, rfl⟩
    have hb0 : 0 ≤ b := by
      rw [hbdef]
      exact le_max_of_le_left ha.1
    have hb1 : b ≤ 1 := by
      rw [hbdef]
      exact max_le ha.2 hb.2
    have hs : ∀ c, 0 < y (.inl c) → c = M.pos r j ∨ c = M.pos r (j + 1) := by
      intro c hc
      rcases hA _ (hy _ hc) with h | h | h
      · exact absurd h Sum.inl_ne_inr
      · exact Or.inl (Sum.inl.inj h)
      · exact Or.inr (Sum.inl.inj h)
    have hle : ∀ c, y (.inl c) ≤ b := by
      intro c
      rcases (h0 (.inl c)).1.eq_or_lt with h | h
      · rw [← h]
        exact hb0
      · rw [hbdef]
        rcases hs c h with h | h
        · rw [h]
          exact le_max_left _ _
        · rw [h]
          exact le_max_right _ _
    have h1 : b = 1 ∨ y (.inr r) = 1 := by
      have h2 : 0 < y u := by
        rw [hu]
        exact zero_lt_one
      rcases hA u (hy u h2) with h | h | h
      · right
        rw [← h]
        exact hu
      · left
        refine le_antisymm hb1 ?_
        rw [← hu, h]
        exact hle _
      · left
        refine le_antisymm hb1 ?_
        rw [← hu, h]
        exact hle _
    obtain ⟨t, ht⟩ : ∃ t, ∀ c, b * (M.bd r t).1 c = y (.inl c) := by
      rcases hb0.eq_or_lt with h | h
      · refine ⟨0, fun c ↦ ?_⟩
        rw [← h, zero_mul]
        exact le_antisymm (h0 _).1 ((hle c).trans h.symm.le)
      · obtain ⟨τ, t0, t1, hτ⟩ := exists_eq_seg (x := fun c ↦ y (.inl c) / b)
          (a := M.pos r j) (b := M.pos r (j + 1))
          (fun c ↦ ⟨div_nonneg (h0 _).1 h.le, (div_le_one h).2 (hle c)⟩)
          (by
            rcases max_choice (y (.inl (M.pos r j))) (y (.inl (M.pos r (j + 1)))) with h2 | h2
            · refine ⟨M.pos r j, ?_⟩
              change y (.inl (M.pos r j)) / b = 1
              rw [← hbdef] at h2
              rw [← h2]
              exact div_self h.ne'
            · refine ⟨M.pos r (j + 1), ?_⟩
              change y (.inl (M.pos r (j + 1))) / b = 1
              rw [← hbdef] at h2
              rw [← h2]
              exact div_self h.ne')
          (fun c hc ↦ hs c ((div_pos_iff_of_pos_right h).1 hc))
        obtain ⟨t, ht⟩ := M.exists_bd r hj t0 t1
        refine ⟨t, fun c ↦ ?_⟩
        rw [ht, ← hτ]
        change b * (y (.inl c) / b) = y (.inl c)
        rw [mul_comm]
        exact div_mul_cancel₀ _ h.ne'
    let v : I := ⟨(1 + y (.inr r) - b) / 2, by linarith [hq.1], by linarith [hq.2]⟩
    have e1 : min 1 (2 - 2 * (v : ℝ)) = b := by
      have e : 2 - 2 * (v : ℝ) = 1 - y (.inr r) + b := by
        change 2 - 2 * ((1 + y (.inr r) - b) / 2) = _
        ring
      rw [e]
      rcases h1 with h | h
      · rw [min_eq_left (by linarith [hq.2]), h]
      · rw [h, min_eq_right (by linarith)]
        ring
    have e2 : min 1 (2 * (v : ℝ)) = y (.inr r) := by
      have e : 2 * (v : ℝ) = 1 + y (.inr r) - b := by
        change 2 * ((1 + y (.inr r) - b) / 2) = _
        ring
      rw [e]
      rcases h1 with h | h
      · rw [h, min_eq_right (by linarith [hq.2])]
        ring
      · rw [h, min_eq_left (by linarith)]
    refine ⟨r, v, t, Subtype.ext (funext ?_)⟩
    rintro (c | r')
    · rw [cone_inl, e1, ht c]
    · by_cases h : r' = r
      · rw [h, cone_apex, e2]
      · rw [M.cone_apex_of_ne h]
        refine le_antisymm (not_lt.1 fun h2 ↦ ?_) (h0 _).1
        rcases hA _ (hy _ h2) with h3 | h3 | h3
        · exact h (Sum.inr.inj h3)
        · exact Sum.inr_ne_inl h3
        · exact Sum.inr_ne_inl h3

/-- **Maps out of the complex.** -/
theorem exists_out {Z : Type*} [TopologicalSpace Z] (h : C(M.cyl.space, Z)) (k : R → C(I × I, Z))
    (h0 : ∀ r t, k r (0, t) = h (M.bd r t)) (h1 : ∀ r t, k r (1, t) = k r (1, 0))
    (h2 : ∀ r v, k r (v, 0) = k r (v, 1)) :
    ∃ G : C(M.complex.space, Z), (∀ x, G (M.incl x) = h x) ∧ ∀ r p, G (M.cone r p) = k r p := by
  haveI : CompactSpace M.cyl.space := isCompact_iff_compactSpace.1 (isCompact_space M.cyl)
  let q : C(M.cyl.space ⊕ (Σ _ : R, I × I), M.complex.space) :=
    ⟨Sum.elim M.incl fun p ↦ M.cone p.1 p.2,
      M.incl.continuous.sumElim (continuous_sigma fun r ↦ (M.cone r).continuous)⟩
  let f : C(M.cyl.space ⊕ (Σ _ : R, I × I), Z) :=
    ⟨Sum.elim h fun p ↦ k p.1 p.2,
      h.continuous.sumElim (continuous_sigma fun r ↦ (k r).continuous)⟩
  have hs : Function.Surjective q := by
    intro y
    rcases M.exists_incl_or_cone y with ⟨x, hx⟩ | ⟨r, v, t, hp⟩
    · exact ⟨.inl x, hx.symm⟩
    · exact ⟨.inr ⟨r, (v, t)⟩, hp.symm⟩
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hs
  have hf : Function.FactorsThrough f q := by
    rintro (x | ⟨r, v, t⟩) (x' | ⟨r', v', t'⟩) hxy
    · exact congrArg h (M.incl_injective hxy)
    · obtain ⟨hv, hx⟩ := M.incl_eq_cone hxy
      change h x = k r' (v', t')
      rw [hv, hx, h0]
    · obtain ⟨hv, hx⟩ := M.incl_eq_cone hxy.symm
      change k r (v, t) = h x'
      rw [hv, hx, h0]
    · change k r (v, t) = k r' (v', t')
      rcases M.cone_eq_cone hxy with ⟨hv, hv', hb⟩ | ⟨rfl, rfl, hv | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [hv, hv', h0, h0, hb]
      · rw [hv, h1 r t, h1 r t']
      · rfl
      · exact h2 r v
      · exact (h2 r v).symm
  refine ⟨hq.lift f hf, fun x ↦ ?_, fun r p ↦ ?_⟩
  · exact DFunLike.congr_fun (hq.lift_comp f hf) (.inl x)
  · exact DFunLike.congr_fun (hq.lift_comp f hf) (.inr ⟨r, p⟩)

/-- The cone of a relator with a collar, in polar coordinates: in the outer half the cycle slides to
the wedge, the inner half is the cone. -/
def collar (r : R) (p : I × I) : M.complex.space :=
  if (p.1 : ℝ) ≤ 1 / 2 then M.incl (M.slideMap (M.bd r p.2, clamp (2 * (p.1 : ℝ))))
  else M.cone r (clamp (2 * (p.1 : ℝ) - 1), p.2)

theorem collar_of_le (r : R) {w : I} (h : (w : ℝ) ≤ 1 / 2) (t : I) :
    M.collar r (w, t) = M.incl (M.slideMap (M.bd r t, clamp (2 * (w : ℝ)))) := if_pos h

theorem collar_of_not_le (r : R) {w : I} (h : ¬ (w : ℝ) ≤ 1 / 2) (t : I) :
    M.collar r (w, t) = M.cone r (clamp (2 * (w : ℝ) - 1), t) := if_neg h

/-- The disc of a relator in the complex, as a map of the plane. -/
theorem exists_disc (r : R) : ∃ Λ : C(ℂ, M.complex.space),
    (∀ w t s : I, (w : ℝ) = s / 2 → Λ (polar (w, t)) = M.incl (M.slideMap (M.bd r t, s))) ∧
      ∀ w t v : I, (w : ℝ) = (1 + v) / 2 → Λ (polar (w, t)) = M.cone r (v, t) := by
  have hw : Continuous fun p : I × I ↦ (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have hhalf : ∀ p : I × I, (p.1 : ℝ) = 1 / 2 →
      M.incl (M.slideMap (M.bd r p.2, clamp (2 * (p.1 : ℝ)))) =
        M.cone r (clamp (2 * (p.1 : ℝ) - 1), p.2) := by
    intro p hp
    rw [hp, clamp_of_one_le (by norm_num), clamp_of_nonpos (by norm_num), M.slideMap_one,
      M.cone_zero]
  have hf : Continuous (M.collar r) := by
    change Continuous fun p : I × I ↦
      if (p.1 : ℝ) ≤ 1 / 2 then M.incl (M.slideMap (M.bd r p.2, clamp (2 * (p.1 : ℝ))))
      else M.cone r (clamp (2 * (p.1 : ℝ) - 1), p.2)
    refine Continuous.if_le ?_ ?_ hw continuous_const hhalf
    · exact M.incl.continuous.comp (M.slideMap.continuous.comp
        (((M.bd r).continuous.comp continuous_snd).prodMk
          (clamp.continuous.comp (continuous_const.mul hw))))
    · exact (M.cone r).continuous.comp
        ((clamp.continuous.comp ((continuous_const.mul hw).sub continuous_const)).prodMk
          continuous_snd)
  have hge : ∀ w t v : I, (w : ℝ) = (1 + v) / 2 → M.collar r (w, t) = M.cone r (v, t) := by
    intro w t v h
    have e : clamp (2 * (w : ℝ) - 1) = v := by
      have e' : 2 * (w : ℝ) - 1 = v := by
        rw [h]
        ring
      rw [e', clamp_coe]
    by_cases h2 : (w : ℝ) ≤ 1 / 2
    · have h3 : (w : ℝ) = 1 / 2 := le_antisymm h2 (by linarith [v.2.1])
      rw [M.collar_of_le r h2]
      refine (hhalf (w, t) h3).trans ?_
      change M.cone r (clamp (2 * (w : ℝ) - 1), t) = _
      rw [e]
    · rw [M.collar_of_not_le r h2, e]
  have hone : ∀ t, M.collar r (1, t) = M.cone r (1, t) := fun t ↦ hge 1 t 1 (by
    change (1 : ℝ) = (1 + 1) / 2
    norm_num)
  obtain ⟨Λ, hΛ⟩ := exists_plane_map ⟨M.collar r, hf⟩
    (fun u ↦ by
      change M.collar r (u, 0) = M.collar r (u, 1)
      by_cases h : (u : ℝ) ≤ 1 / 2
      · rw [M.collar_of_le r h, M.collar_of_le r h, M.bd_zero_eq_one]
      · rw [M.collar_of_not_le r h, M.collar_of_not_le r h, M.cone_sides])
    (fun t ↦ by
      change M.collar r (1, t) = M.collar r (1, 0)
      rw [hone, hone, M.cone_one r t 0])
  refine ⟨Λ, fun w t s h ↦ ?_, fun w t v h ↦ (hΛ _).trans (hge w t v h)⟩
  have h2 : (w : ℝ) ≤ 1 / 2 := by linarith [s.2.2]
  have h3 := M.collar_of_le r h2 t
  have h4 : 2 * (w : ℝ) = s := by linarith
  rw [h4, clamp_coe] at h3
  exact (hΛ _).trans h3

/-! ## The homotopy equivalence -/

/-- The complex of triangles goes back to the wedge of circles. -/
def toWedge : C((wedgeComplex S).space, Wedge S) :=
  ⟨(wedgeHomeo M.three_le).symm, (wedgeHomeo M.three_le).symm.continuous⟩

theorem toWedge_wedgeHomeo (x : Wedge S) : M.toWedge (wedgeHomeo M.three_le x) = x :=
  (wedgeHomeo M.three_le).symm_apply_apply x

theorem wedgeHomeo_toWedge (x : (wedgeComplex S).space) :
    wedgeHomeo M.three_le (M.toWedge x) = x :=
  (wedgeHomeo M.three_le).apply_symm_apply x

theorem toWedge_wordPath (w : List (S × Bool)) (t : I) :
    M.toWedge (wordPath (loopK M.three_le) w t) = wordPath Wedge.loop w t := by
  rw [← wedgeHomeo_wordPath]
  exact M.toWedge_wedgeHomeo _

/-- The wedge in the whole complex. -/
def inWedge : C((wedgeComplex S).space, M.complex.space) := M.incl.comp M.sect

theorem incl_slideMap_zero (x : M.cyl.space) :
    M.incl (M.slideMap (x, 0)) = M.inWedge (M.ret x) := congrArg M.incl (M.slideMap_zero x)

/-- The loop of a letter in the whole complex. -/
def loopC (s : S) : Path (M.inWedge (basePt S)) (M.inWedge (basePt S)) :=
  (loopK M.three_le s).map M.inWedge.continuous

theorem inWedge_wordPath (w : List (S × Bool)) (t : I) :
    M.inWedge (wordPath (loopK M.three_le) w t) = wordPath M.loopC w t :=
  wordPath_map (f := M.inWedge) rfl (fun _ _ ↦ rfl) w t

omit [Fintype S] [Fintype R] in
/-- The disc of a relator in `PC`, as a map of the square. -/
def discMap (rel : R → List (S × Bool)) (r : R) : C(I × I, PC rel) :=
  ⟨fun p ↦ PC.disc rel r p.1 p.2, continuous_uncurry_path (PC.disc rel r).continuous⟩

/-- **The complex of a presentation is homotopy equivalent to the simplicial complex.** -/
theorem exists_homotopyEquiv : Nonempty (PC rel ≃ₕ M.complex.space) := by
  -- the discs of `PC`
  have k0 : ∀ r t, discMap rel r (0, t) = PC.skel rel (M.toWedge (M.ret (M.bd r t))) := by
    intro r t
    rw [M.ret_bd, M.toWedge_wordPath, PC.skel_wordPath]
    exact congrArg (fun p : Path (PC.pt rel) (PC.pt rel) ↦ p t) (PC.disc rel r).source
  have k1 : ∀ r t, discMap rel r (1, t) = PC.pt rel := fun r t ↦
    congrArg (fun p : Path (PC.pt rel) (PC.pt rel) ↦ p t) (PC.disc rel r).target
  have k2 : ∀ r v, discMap rel r (v, 0) = PC.pt rel := fun r v ↦ (PC.disc rel r v).source
  have k3 : ∀ r v, discMap rel r (v, 1) = PC.pt rel := fun r v ↦ (PC.disc rel r v).target
  -- the map to `PC`
  obtain ⟨F, hF, hF'⟩ := M.exists_out ((PC.skel rel).comp (M.toWedge.comp M.ret)) (discMap rel) k0
    (fun r t ↦ (k1 r t).trans (k1 r 0).symm) (fun r v ↦ (k2 r v).trans (k3 r v).symm)
  have hFincl : ∀ x, F (M.incl x) = PC.skel rel (M.toWedge (M.ret x)) := hF
  -- the map from `PC`
  choose Λ hΛ hΛ' using M.exists_disc
  have hΛ0 : ∀ r t, Λ r (circ t) = M.inWedge (wordPath (loopK M.three_le) (rel r) t) := by
    intro r t
    rw [← polar_zero_left, hΛ r 0 t 0 (by
      change (0 : ℝ) = 0 / 2
      norm_num), M.incl_slideMap_zero, M.ret_bd]
  have hΛ1 : ∀ r, Λ r 1 = M.inWedge (basePt S) := by
    intro r
    rw [← circ_zero, hΛ0, Path.source]
  obtain ⟨E, hEdisc, hEskel⟩ : ∃ E : C(PC rel, M.complex.space),
      (∀ r p, E (discMap rel r p) = Λ r (tang p)) ∧
        ∀ x, E (PC.skel rel x) = M.inWedge (wedgeHomeo M.three_le x) := by
    refine ⟨PC.out M.loopC fun r ↦ mkDisc ((Λ r).comp ⟨tang, continuous_tang⟩) (fun t ↦ ?_)
      (fun t ↦ ?_) (fun u ↦ ?_) (fun u ↦ ?_), fun _ _ ↦ rfl, fun x ↦ ?_⟩
    · change Λ r (tang (0, t)) = wordPath M.loopC (rel r) t
      rw [tang_zero_left, hΛ0, M.inWedge_wordPath]
    · change Λ r (tang (1, t)) = M.inWedge (basePt S)
      rw [tang_one_left, hΛ1]
    · change Λ r (tang (u, 0)) = M.inWedge (basePt S)
      rw [tang_zero_right, hΛ1]
    · change Λ r (tang (u, 1)) = M.inWedge (basePt S)
      rw [tang_one_right, hΛ1]
    · rcases wedge_cases x with rfl | ⟨s, t, rfl⟩
      · rfl
      · rfl
  -- the discs of `PC` in the plane
  choose D hD using fun r ↦ exists_plane_map (discMap rel r)
    (fun v ↦ (k2 r v).trans (k3 r v).symm) (fun t ↦ (k1 r t).trans (k1 r 0).symm)
  have hDreal : ∀ r (x : ℝ), 0 ≤ x → x ≤ 1 → D r (x : ℂ) = PC.pt rel := by
    intro r x h0 h1
    have h2 := polar_symm_zero ⟨x, h0, h1⟩
    have h3 := hD r (σ ⟨x, h0, h1⟩, 0)
    rw [h2] at h3
    exact h3.trans (k2 r _)
  have hDone : ∀ r, D r 1 = PC.pt rel := by
    intro r
    have h := hDreal r 1 zero_le_one le_rfl
    rwa [Complex.ofReal_one] at h
  have hFE : ∀ x, F (E (PC.skel rel x)) = PC.skel rel x := by
    intro x
    rw [hEskel]
    refine (hFincl (M.sect _)).trans ?_
    rw [M.ret_sect, M.toWedge_wedgeHomeo]
  have hFΛ : ∀ r z, ‖z‖ ≤ 1 → F (Λ r z) = D r (sharp z) := by
    intro r z hz
    obtain ⟨⟨w, t⟩, rfl⟩ := exists_polar hz
    rcases le_total (w : ℝ) (1 / 2) with h | h
    · have hs : (0 : ℝ) ≤ 2 * (w : ℝ) ∧ 2 * (w : ℝ) ≤ 1 := by
        constructor
        · linarith [w.2.1]
        · linarith
      rw [hΛ r w t ⟨2 * (w : ℝ), hs⟩ (by
        change (w : ℝ) = 2 * (w : ℝ) / 2
        ring), hFincl, M.ret_slideMap, sharp_polar_of_le h, ← k0, ← polar_zero_left, hD]
    · have hs : (0 : ℝ) ≤ 2 * (w : ℝ) - 1 ∧ 2 * (w : ℝ) - 1 ≤ 1 := by
        constructor
        · linarith
        · linarith [w.2.2]
      have e : (w : ℝ) = (1 + ((⟨2 * (w : ℝ) - 1, hs⟩ : I) : ℝ)) / 2 := by
        change (w : ℝ) = (1 + (2 * (w : ℝ) - 1)) / 2
        ring
      rw [hΛ' r w t _ e, hF', sharp_polar_of_ge e, hD]
  refine ⟨⟨E, F, ?_, ?_⟩⟩
  · -- `F E` is homotopic to the identity
    refine PC.homotopic_of_discs ?_ ?_ fun r ↦ ?_
    · exact hFE (Wedge.pt S)
    · exact fun s t ↦ hFE (Wedge.loop s t)
    · let m : (I × I) × I → ℂ := fun q ↦
        ((1 - (q.2 : ℝ) : ℝ) : ℂ) * sharp (tang q.1) + ((q.2 : ℝ) : ℂ) * polar q.1
      have hm : Continuous m := by
        have h1 : Continuous fun q : (I × I) × I ↦ ((1 - (q.2 : ℝ) : ℝ) : ℂ) := by fun_prop
        have h2 : Continuous fun q : (I × I) × I ↦ ((q.2 : ℝ) : ℂ) := by fun_prop
        exact (h1.mul ((continuous_sharp.comp continuous_tang).comp continuous_fst)).add
          (h2.mul (continuous_polar.comp continuous_fst))
      have hFE' : ∀ p : I × I, F (E (discMap rel r p)) = D r (sharp (tang p)) := by
        intro p
        rw [hEdisc]
        exact hFΛ r (tang p) (norm_tang p)
      refine ⟨(D r).comp ⟨m, hm⟩, fun p ↦ ?_, fun p ↦ ?_, fun u t v h ↦ ?_⟩
      · refine Eq.trans ?_ (hFE' p).symm
        change D r (((1 - (0 : ℝ) : ℝ) : ℂ) * sharp (tang p) + ((0 : ℝ) : ℂ) * polar p) = _
        rw [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
      · refine Eq.trans ?_ (hD r p)
        change D r (((1 - (1 : ℝ) : ℝ) : ℂ) * sharp (tang p) + ((1 : ℝ) : ℂ) * polar p) = _
        rw [sub_self, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, zero_add]
      · refine Eq.trans ?_ (hFE' (u, t)).symm
        change D r (((1 - (v : ℝ) : ℝ) : ℂ) * sharp (tang (u, t)) + ((v : ℝ) : ℂ) * polar (u, t)) =
          D r (sharp (tang (u, t)))
        have hside : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → tang (u, t) = 1 → polar (u, t) = (x : ℂ) →
            D r (((1 - (v : ℝ) : ℝ) : ℂ) * sharp (tang (u, t)) + ((v : ℝ) : ℂ) * polar (u, t)) =
              D r (sharp (tang (u, t))) := by
          intro x h0 h1 h2 h3
          have h4 : ((1 - (v : ℝ) : ℝ) : ℂ) * 1 + ((v : ℝ) : ℂ) * (x : ℂ) =
              ((1 - (v : ℝ) + (v : ℝ) * x : ℝ) : ℂ) := by
            push_cast
            ring
          have h5 : 0 ≤ (v : ℝ) * x := mul_nonneg v.2.1 h0
          have h6 : (v : ℝ) * x ≤ v := mul_le_of_le_one_right v.2.1 h1
          rw [h2, sharp_one, h3, h4, hDone,
            hDreal r _ (by linarith [v.2.2]) (by linarith)]
        rcases h with rfl | rfl | rfl | rfl
        · rw [tang_zero_left, polar_zero_left, sharp_circ, ← add_mul, ← Complex.ofReal_add,
            sub_add_cancel, Complex.ofReal_one, one_mul]
        · refine hside 0 le_rfl zero_le_one (tang_one_left t) ?_
          rw [polar_one_left, Complex.ofReal_zero]
        · refine hside (1 - u) (by linarith [u.2.2]) (by linarith [u.2.1]) (tang_zero_right u) ?_
          change ((1 - (u : ℝ) : ℝ) : ℂ) * circ 0 = _
          rw [circ_zero, mul_one]
        · refine hside (1 - u) (by linarith [u.2.2]) (by linarith [u.2.1]) (tang_one_right u) ?_
          change ((1 - (u : ℝ) : ℝ) : ℂ) * circ 1 = _
          rw [circ_one, mul_one]
  · -- `E F` is homotopic to the identity
    let m : (I × I) × I → ℂ := fun q ↦
      ((1 - (q.2 : ℝ) : ℝ) : ℂ) * tang q.1 + ((q.2 / 2 : ℝ) : ℂ) * polar q.1
    have hm : Continuous m := by
      have h1 : Continuous fun q : (I × I) × I ↦ ((1 - (q.2 : ℝ) : ℝ) : ℂ) := by fun_prop
      have h2 : Continuous fun q : (I × I) × I ↦ ((q.2 / 2 : ℝ) : ℂ) := by fun_prop
      exact (h1.mul (continuous_tang.comp continuous_fst)).add
        (h2.mul (continuous_polar.comp continuous_fst))
    let k' : R → C(I × I, C(I, M.complex.space)) := fun r ↦ ((Λ r).comp ⟨m, hm⟩).curry
    have hk' : ∀ r p v, k' r p v = Λ r (m (p, v)) := fun _ _ _ ↦ rfl
    obtain ⟨G, hG, hG'⟩ := M.exists_out (M.incl.comp M.slideMap).curry k'
      (fun r t ↦ ContinuousMap.ext fun v ↦ by
        have hv : (0 : ℝ) ≤ (v : ℝ) / 2 ∧ (v : ℝ) / 2 ≤ 1 := by
          constructor
          · linarith [v.2.1]
          · linarith [v.2.2]
        have e : m ((0, t), v) = polar (⟨(v : ℝ) / 2, hv⟩, t) := by
          change ((1 - (v : ℝ) : ℝ) : ℂ) * tang (0, t) + (((v : ℝ) / 2 : ℝ) : ℂ) * polar (0, t) =
            ((1 - (v : ℝ) / 2 : ℝ) : ℂ) * circ t
          rw [tang_zero_left, polar_zero_left]
          push_cast
          ring
        rw [hk', e]
        exact hΛ r _ t v rfl)
      (fun r t ↦ ContinuousMap.ext fun v ↦ by
        have e : m ((1, t), v) = m ((1, 0), v) := by
          change ((1 - (v : ℝ) : ℝ) : ℂ) * tang (1, t) + (((v : ℝ) / 2 : ℝ) : ℂ) * polar (1, t) =
            ((1 - (v : ℝ) : ℝ) : ℂ) * tang (1, 0) + (((v : ℝ) / 2 : ℝ) : ℂ) * polar (1, 0)
          rw [tang_one_left, tang_one_left, polar_one_left, polar_one_left]
        rw [hk', hk', e])
      (fun r u ↦ ContinuousMap.ext fun v ↦ by
        have e : m ((u, 0), v) = m ((u, 1), v) := by
          have e' : polar (u, 0) = polar (u, 1) := by
            change ((1 - (u : ℝ) : ℝ) : ℂ) * circ 0 = ((1 - (u : ℝ) : ℝ) : ℂ) * circ 1
            rw [circ_zero, circ_one]
          change ((1 - (v : ℝ) : ℝ) : ℂ) * tang (u, 0) + (((v : ℝ) / 2 : ℝ) : ℂ) * polar (u, 0) =
            ((1 - (v : ℝ) : ℝ) : ℂ) * tang (u, 1) + (((v : ℝ) / 2 : ℝ) : ℂ) * polar (u, 1)
          rw [tang_zero_right, tang_one_right, e']
        rw [hk', hk', e])
    have e0 : ∀ y, G y 0 = E (F y) := by
      intro y
      rcases M.exists_incl_or_cone y with ⟨x, rfl⟩ | ⟨r, v, t, rfl⟩
      · rw [hG, hFincl, hEskel, M.wedgeHomeo_toWedge]
        exact M.incl_slideMap_zero x
      · rw [hG', hF', hEdisc, hk']
        refine congrArg (Λ r) ?_
        change ((1 - (0 : ℝ) : ℝ) : ℂ) * tang (v, t) + (((0 : ℝ) / 2 : ℝ) : ℂ) * polar (v, t) = _
        rw [sub_zero, zero_div, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul,
          add_zero]
    have e1 : ∀ y, G y 1 = y := by
      intro y
      rcases M.exists_incl_or_cone y with ⟨x, rfl⟩ | ⟨r, v, t, rfl⟩
      · rw [hG]
        exact congrArg M.incl (M.slideMap_one x)
      · rw [hG', hk']
        have e : m ((v, t), 1) = polar (⟨(1 + (v : ℝ)) / 2, half_mem v⟩, t) := by
          change ((1 - (1 : ℝ) : ℝ) : ℂ) * tang (v, t) +
            (((1 : ℝ) / 2 : ℝ) : ℂ) * (((1 - (v : ℝ) : ℝ) : ℂ) * circ t) =
              ((1 - (1 + (v : ℝ)) / 2 : ℝ) : ℂ) * circ t
          push_cast
          ring
        rw [e]
        exact hΛ' r _ t v rfl
    exact ⟨{ toFun := fun p ↦ G p.2 p.1
             continuous_toFun := (G.continuous.comp continuous_snd).eval continuous_fst
             map_zero_left := e0
             map_one_left := e1 }⟩

end Mesh

end Triang

/-- **The complex of a finite presentation is homotopy equivalent to a finite simplicial
complex.** -/
theorem exists_triangulation (P : PresData) :
    ∃ (V : Type) (_ : Fintype V) (L : FinComplex V), Nonempty (PC P.rel ≃ₕ L.space) := by
  obtain ⟨M⟩ := Triang.exists_mesh P.rel
  exact ⟨M.Vert ⊕ P.R, inferInstance, M.complex, M.exists_homotopyEquiv⟩

end

end GroupApproximation.HopfDegreeOne
