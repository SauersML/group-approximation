import GroupApproximation.SmoothCAT.Parts
import GroupApproximation.SmoothCAT.SubdivisionModel

/-!
# The special subdivision of a complex of dimension at most 3

This file proves `SubdivisionExists`: every finite complex `Y` whose simplices have at most four vertices
has a subdivision that is flag and has no empty squares (P. Przytycki and J. Świątkowski, Groups Geom.
Dyn. 3 (2009), 453-468, Section 2).

A vertex of the subdivision is a function `w` from the vertices of `Y` to `ℕ`: the barycentric coordinates
of a point of `Y`, times 134. Its nonzero values form one of the 14 patterns of the table, and its support
is a simplex of `Y`, the carrier. Two vertices are adjacent if their carriers are nested and the symmetric
sum `∑ phi (w v) (w' v)` lies in the list `codes`. No order of the vertices of `Y` is chosen, so the
subdivisions of two simplices agree on their common face.

The map to the realization of `Y` is linear. It is bijective by `Regular.Cert`, applied in each simplex.

To have at least four coordinates in all cases, functions on `V ⊕ Fin 4` are used that vanish on `Fin 4`.
-/

open scoped Topology

namespace SmoothCAT.Sub

open Finset

/-! ### Functions on a finite set and on four coordinates -/

section Transport

variable {U : Type*} [Fintype U] (i : Fin 4 ↪ U)

theorem filter_comp (w : U → ℕ) (hw : ∀ u, w u ≠ 0 → ∃ k, i k = u) :
    (Finset.univ.val.map fun k => w (i k)).filter (· ≠ 0) =
      (Finset.univ.val.map w).filter (· ≠ 0) := by
  classical
  have h : (Finset.univ.filter fun u => w u ≠ 0) =
      (Finset.univ.filter fun k => w (i k) ≠ 0).map i := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hu
      obtain ⟨k, rfl⟩ := hw u hu
      exact ⟨k, hu, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact hk
  have h1 := congrArg (fun s : Finset U => s.val.map w) h
  simp only [Finset.map_val, Multiset.map_map] at h1
  rw [Multiset.filter_map, Multiset.filter_map]
  exact h1.symm

theorem isVert_comp (w : U → ℕ) (hw : ∀ u, w u ≠ 0 → ∃ k, i k = u) :
    IsVert (fun k => w (i k)) ↔ IsVert w := by
  unfold IsVert
  rw [filter_comp i w hw]

theorem sum_phi_comp (w w' : U → ℕ) (hw : ∀ u, w u ≠ 0 → ∃ k, i k = u) :
    ∑ k, phi (w (i k)) (w' (i k)) = ∑ u, phi (w u) (w' u) := by
  refine Fintype.sum_of_injective i i.injective _ _ (fun u hu => ?_) fun _ => rfl
  have h : w u = 0 := by
    by_contra h0
    exact hu (hw u h0)
  simp [phi, h]

theorem sum_comp (w : U → ℕ) (hw : ∀ u, w u ≠ 0 → ∃ k, i k = u) : ∑ k, w (i k) = ∑ u, w u := by
  refine Fintype.sum_of_injective i i.injective _ _ (fun u hu => ?_) fun _ => rfl
  by_contra h0
  exact hu (hw u h0)

end Transport

/-! ### The vertices and the complex -/

variable {V : Type} [Fintype V]

/-- The support of `w` in `V`. -/
def car (w : V ⊕ Fin 4 → ℕ) : Finset V := Finset.univ.filter fun v => w (Sum.inl v) ≠ 0

theorem mem_car {w : V ⊕ Fin 4 → ℕ} {v : V} : v ∈ car w ↔ w (Sum.inl v) ≠ 0 := by simp [car]

/-- The vertices of the subdivision of `Y`. -/
def Vtx (Y : Cx V) : Type :=
  {w : V ⊕ Fin 4 → ℕ // IsVert w ∧ (∀ k, w (Sum.inr k) = 0) ∧ car w ∈ Y.faces}

instance (Y : Cx V) : Finite (Vtx Y) := by
  classical
  have h : {w : V ⊕ Fin 4 → ℕ | ∀ u, w u ∈ ((0 :: patterns.flatten).toFinset : Set ℕ)}.Finite :=
    Set.Finite.pi' fun _ => Finset.finite_toSet _
  suffices h' : {w : V ⊕ Fin 4 → ℕ | IsVert w ∧ (∀ k, w (Sum.inr k) = 0) ∧ car w ∈ Y.faces}.Finite from
    h'.to_subtype
  refine h.subset ?_
  rintro w ⟨⟨m, hm, h1⟩, -, -⟩ u
  by_cases h0 : w u = 0
  · simp [h0]
  · have h2 : w u ∈ (m : Multiset ℕ) := by
      rw [← h1, Multiset.mem_filter]
      exact ⟨Multiset.mem_map_of_mem w (Finset.mem_univ_val u), h0⟩
    rw [Finset.mem_coe, List.mem_toFinset]
    exact List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨m, hm, Multiset.mem_coe.mp h2⟩)

noncomputable instance (Y : Cx V) : Fintype (Vtx Y) := Fintype.ofFinite _

noncomputable instance (Y : Cx V) : DecidableEq (Vtx Y) := Classical.decEq _

/-- Adjacent or equal vertices: the carriers are nested, and the symmetric sum is in the list. -/
def Edge {Y : Cx V} (a b : Vtx Y) : Prop :=
  ∑ u, phi (a.1 u) (b.1 u) ∈ codes ∧ (car a.1 ⊆ car b.1 ∨ car b.1 ⊆ car a.1)

theorem Edge.symm {Y : Cx V} {a b : Vtx Y} (h : Edge a b) : Edge b a := by
  refine ⟨?_, h.2.symm⟩
  have h1 := h.1
  simp only [phi, mul_comm] at h1 ⊢
  exact h1

/-- Four coordinates that contain all vertices of the simplex `s`. -/
theorem exists_chart (s : Finset V) (hs : s.card ≤ 4) :
    ∃ i : Fin 4 ↪ V ⊕ Fin 4, ∀ v ∈ s, ∃ k, i k = Sum.inl v := by
  classical
  have h4 : 4 ≤ Fintype.card (V ⊕ Fin 4) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact Nat.le_add_left 4 _
  have hs' : (s.map (Function.Embedding.inl : V ↪ V ⊕ Fin 4)).card ≤ 4 := by rwa [Finset.card_map]
  obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hs' h4
  refine ⟨(t.equivFinOfCardEq ht).symm.toEmbedding.trans (Function.Embedding.subtype _),
    fun v hv => ?_⟩
  have h1 : (Sum.inl v : V ⊕ Fin 4) ∈ t := hst (Finset.mem_map_of_mem _ hv)
  exact ⟨t.equivFinOfCardEq ht ⟨_, h1⟩, by simp⟩

section Chart

variable {Y : Cx V} {s : Finset V} {i : Fin 4 ↪ V ⊕ Fin 4} (hi : ∀ v ∈ s, ∃ k, i k = Sum.inl v)

include hi

theorem supp_range {a : Vtx Y} (ha : car a.1 ⊆ s) (u : V ⊕ Fin 4) (hu : a.1 u ≠ 0) :
    ∃ k, i k = u := by
  rcases u with v | k
  · exact hi v (ha (mem_car.mpr hu))
  · exact absurd (a.2.2.1 k) hu

theorem exists_index {a : Vtx Y} (ha : car a.1 ⊆ s) : ∃ b, vec b = fun k => a.1 (i k) :=
  exists_vec _ ((isVert_comp i a.1 (supp_range hi ha)).mpr a.2.1)

theorem adj_iff_edge {a a' : Vtx Y} (ha : car a.1 ⊆ s) (ha' : car a'.1 ⊆ s) {b b' : Fin 116}
    (hb : vec b = fun k => a.1 (i k)) (hb' : vec b' = fun k => a'.1 (i k)) :
    adj b b' = true ↔ Edge a a' := by
  have h1 : adj b b' = true ↔ ∑ u, phi (a.1 u) (a'.1 u) ∈ codes := by
    rw [adj_iff_sum, ← sum_phi_comp i a.1 a'.1 (supp_range hi ha), hb, hb']
  refine ⟨fun h => ⟨h1.mp h, ?_⟩, fun h => h1.mpr h.1⟩
  have key : ∀ {c c' : Vtx Y} {d d' : Fin 116}, car c.1 ⊆ s → (vec d = fun k => c.1 (i k)) →
      (vec d' = fun k => c'.1 (i k)) → (∀ k, vec d k ≠ 0 → vec d' k ≠ 0) → car c.1 ⊆ car c'.1 := by
    intro c c' d d' hc hd hd' hk v hv
    obtain ⟨k, hkv⟩ := hi v (hc hv)
    have h2 := hk k
    rw [hd, hd'] at h2
    simp only [hkv] at h2
    exact mem_car.mpr (h2 (mem_car.mp hv))
  rcases chain b b' h with h2 | h2
  · exact Or.inl (key ha hb hb' h2)
  · exact Or.inr (key ha' hb' hb h2)

theorem edge_of_boundary {a a' b : Vtx Y} (hb : car b.1 ⊆ s) (ha : car a.1 ⊆ s) (ha' : car a'.1 ⊆ s)
    (h : Edge a b) (h' : Edge a' b) {v : V} (hv : v ∈ car b.1) (h1 : v ∉ car a.1) (h2 : v ∉ car a'.1) :
    Edge a a' := by
  obtain ⟨x, hx⟩ := exists_index hi ha
  obtain ⟨x', hx'⟩ := exists_index hi ha'
  obtain ⟨y, hy⟩ := exists_index hi hb
  obtain ⟨k, hk⟩ := hi v (hb hv)
  refine (adj_iff_edge hi ha ha' hx hx').mp (boundary x x' y ((adj_iff_edge hi ha hb hx hy).mpr h)
    ((adj_iff_edge hi ha' hb hx' hy).mpr h') k ?_ ?_ ?_)
  · rw [hy]
    simpa only [hk] using mem_car.mp hv
  · rw [hx]
    simpa only [hk, mem_car, ne_eq, not_not] using h1
  · rw [hx']
    simpa only [hk, mem_car, ne_eq, not_not] using h2

theorem edge_of_square {a a' b b' : Vtx Y} (ha : car a.1 ⊆ s) (ha' : car a'.1 ⊆ s) (hb : car b.1 ⊆ s)
    (hb' : car b'.1 ⊆ s) (h1 : Edge a b) (h2 : Edge a' b) (h3 : Edge a b') (h4 : Edge a' b') :
    Edge a a' ∨ Edge b b' := by
  obtain ⟨x, hx⟩ := exists_index hi ha
  obtain ⟨x', hx'⟩ := exists_index hi ha'
  obtain ⟨y, hy⟩ := exists_index hi hb
  obtain ⟨y', hy'⟩ := exists_index hi hb'
  rcases square x x' y y' ((adj_iff_edge hi ha hb hx hy).mpr h1)
    ((adj_iff_edge hi ha' hb hx' hy).mpr h2) ((adj_iff_edge hi ha hb' hx hy').mpr h3)
    ((adj_iff_edge hi ha' hb' hx' hy').mpr h4) with h | h
  · exact Or.inl ((adj_iff_edge hi ha ha' hx hx').mp h)
  · exact Or.inr ((adj_iff_edge hi hb hb' hy hy').mp h)

end Chart

variable {Y : Cx V} (hY : ∀ s ∈ Y.faces, s.card ≤ 4)

include hY

theorem Edge.refl (a : Vtx Y) : Edge a a := by
  obtain ⟨i, hi⟩ := exists_chart _ (hY _ a.2.2.2)
  obtain ⟨b, hb⟩ := exists_index hi (a := a) subset_rfl
  exact (adj_iff_edge hi subset_rfl subset_rfl hb hb).mp (adj_self b)

omit hY in
theorem car_subset_of_card {a b : Vtx Y} (h : Edge a b) (hc : (car a.1).card ≤ (car b.1).card) :
    car a.1 ⊆ car b.1 := by
  rcases h.2 with h1 | h1
  · exact h1
  · exact (Finset.eq_of_subset_of_card_le h1 hc).symm.subset

/-- The square condition, if the carrier of `b` is the largest of the four. -/
theorem square_of_max {a a' b b' : Vtx Y} (h1 : Edge a b) (h2 : Edge a' b) (h3 : Edge a b')
    (h4 : Edge a' b') (ca : (car a.1).card ≤ (car b.1).card)
    (ca' : (car a'.1).card ≤ (car b.1).card) (cb' : (car b'.1).card ≤ (car b.1).card) :
    Edge a a' ∨ Edge b b' := by
  obtain ⟨i, hi⟩ := exists_chart _ (hY _ b.2.2.2)
  have ha := car_subset_of_card h1 ca
  have ha' := car_subset_of_card h2 ca'
  by_cases hb' : car b'.1 ⊆ car b.1
  · exact edge_of_square hi ha ha' subset_rfl hb' h1 h2 h3 h4
  · have hab : car a.1 ⊆ car b'.1 := h3.2.resolve_right fun h => hb' (h.trans ha)
    have hab' : car a'.1 ⊆ car b'.1 := h4.2.resolve_right fun h => hb' (h.trans ha')
    have hv : ¬ car b.1 ⊆ car b'.1 := fun h =>
      hb' (Finset.eq_of_subset_of_card_le h cb').symm.subset
    obtain ⟨v, hv, hv'⟩ := Finset.not_subset.mp hv
    exact Or.inl (edge_of_boundary hi subset_rfl ha ha' h1 h2 hv (fun h => hv' (hab h))
      fun h => hv' (hab' h))

theorem square_all {a a' b b' : Vtx Y} (h1 : Edge a b) (h2 : Edge a' b) (h3 : Edge a b')
    (h4 : Edge a' b') : Edge a a' ∨ Edge b b' := by
  by_cases h : max (car a.1).card (car a'.1).card ≤ max (car b.1).card (car b'.1).card
  · rcases le_total (car b'.1).card (car b.1).card with hb | hb
    · rw [max_eq_left hb] at h
      exact square_of_max hY h1 h2 h3 h4 ((le_max_left _ _).trans h) ((le_max_right _ _).trans h) hb
    · rw [max_eq_right hb] at h
      exact (square_of_max hY h3 h4 h1 h2 ((le_max_left _ _).trans h) ((le_max_right _ _).trans h)
        hb).imp_right Edge.symm
  · have h := (not_le.mp h).le
    rcases le_total (car a'.1).card (car a.1).card with ha | ha
    · rw [max_eq_left ha] at h
      exact (square_of_max hY h1.symm h3.symm h2.symm h4.symm ((le_max_left _ _).trans h)
        ((le_max_right _ _).trans h) ha).symm
    · rw [max_eq_right ha] at h
      exact (square_of_max hY h2.symm h4.symm h1.symm h3.symm ((le_max_left _ _).trans h)
        ((le_max_right _ _).trans h) ha).symm.imp_left Edge.symm

omit hY in
/-- The subdivision: the simplices are the nonempty sets of pairwise adjacent vertices. -/
def sub (Y : Cx V) : Cx (Vtx Y) where
  faces := {t | t.Nonempty ∧ ∀ a ∈ t, ∀ b ∈ t, Edge a b}
  isRelLowerSet_faces := by
    rintro t ⟨h1, h2⟩
    exact ⟨h1, fun t' ht hn => ⟨hn, fun a ha b hb => h2 a (ht ha) b (ht hb)⟩⟩

theorem pair_mem (a b : Vtx Y) : ({a, b} : Finset (Vtx Y)) ∈ (sub Y).faces ↔ Edge a b := by
  constructor
  · intro h
    exact h.2 a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · intro h
    refine ⟨Finset.insert_nonempty _ _, fun x hx y hy => ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [Edge.refl hY _, h, h.symm, Edge.refl hY _]

omit hY in
/-- A simplex of the subdivision lies in the carrier of one of its vertices. -/
theorem exists_top {t : Finset (Vtx Y)} (ht : t ∈ (sub Y).faces) :
    ∃ b ∈ t, ∀ a ∈ t, car a.1 ⊆ car b.1 := by
  obtain ⟨b, hb, hmax⟩ := t.exists_max_image (fun a => (car a.1).card) ht.1
  exact ⟨b, hb, fun a ha => car_subset_of_card (ht.2 a ha b hb) (hmax a ha)⟩

/-! ### The linear map to the realization of `Y` -/

omit hY in
theorem sum_vtx [Fact (∀ s ∈ Y.faces, s.card ≤ 4)] (a : Vtx Y) : ∑ v, a.1 (Sum.inl v) = 134 := by
  obtain ⟨i, hi⟩ := exists_chart _ (Fact.out (p := ∀ s ∈ Y.faces, s.card ≤ 4) _ a.2.2.2)
  obtain ⟨b, hb⟩ := exists_index hi (a := a) subset_rfl
  have h1 := sum_vec b
  simp only [hb] at h1
  rw [sum_comp i a.1 (supp_range hi subset_rfl), Fintype.sum_sum_type] at h1
  simpa [a.2.2.1] using h1

omit hY in
/-- The linear map that sends each vertex of the subdivision to its place. -/
noncomputable def toY (Y : Cx V) : (Vtx Y → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x v := ∑ a, x a * ((a.1 (Sum.inl v) : ℝ) / 134)
  map_add' x y := by
    funext v
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

omit hY in
theorem toY_apply (x : Vtx Y → ℝ) (v : V) :
    toY Y x v = ∑ a, x a * ((a.1 (Sum.inl v) : ℝ) / 134) := rfl

omit hY in
theorem sum_toY [Fact (∀ s ∈ Y.faces, s.card ≤ 4)] (x : Vtx Y → ℝ) : ∑ v, toY Y x v = ∑ a, x a := by
  simp only [toY_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_div]
  have h : ∑ v, (a.1 (Sum.inl v) : ℝ) = 134 := by exact_mod_cast sum_vtx a
  rw [h, div_self (by norm_num), mul_one]

omit hY in
theorem toY_nonneg {x : Vtx Y → ℝ} (hx : ∀ a, 0 ≤ x a) (v : V) : 0 ≤ toY Y x v := by
  rw [toY_apply]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hx a) (by positivity)

omit hY in
/-- For nonnegative weights the support of the image is the union of the carriers. -/
theorem toY_ne_zero {x : Vtx Y → ℝ} (hx : ∀ a, 0 ≤ x a) (v : V) :
    toY Y x v ≠ 0 ↔ ∃ a, x a ≠ 0 ∧ v ∈ car a.1 := by
  rw [toY_apply]
  constructor
  · intro h
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    refine ⟨a, left_ne_zero_of_mul ha, mem_car.mpr fun h0 => ha ?_⟩
    simp [h0]
  · rintro ⟨a, ha, hv⟩ h
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      mul_nonneg (hx a) (by positivity)).mp h a (Finset.mem_univ a)
    have h2 : (a.1 (Sum.inl v) : ℝ) ≠ 0 := by exact_mod_cast mem_car.mp hv
    exact mul_ne_zero ha (div_ne_zero h2 (by norm_num)) h1

/-! ### Weights in one chart -/

section Hat

variable {s : Finset V} {i : Fin 4 ↪ V ⊕ Fin 4} (hi : ∀ v ∈ s, ∃ k, i k = Sum.inl v)

omit hY in
/-- The weights on the 116 vertices of the model. -/
noncomputable def hat (i : Fin 4 ↪ V ⊕ Fin 4) (x : Vtx Y → ℝ) (b : Fin 116) : ℝ :=
  open Classical in ∑ a, if vec b = (fun k => a.1 (i k)) then x a else 0

omit hY in
theorem hat_ne_zero {x : Vtx Y → ℝ} {b : Fin 116} (h : hat i x b ≠ 0) :
    ∃ a, x a ≠ 0 ∧ vec b = fun k => a.1 (i k) := by
  classical
  unfold hat at h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at ha with h1
  · exact ⟨a, ha, h1⟩
  · exact absurd rfl ha

omit hY in
include hi in
theorem hat_eq {x : Vtx Y → ℝ} (hx : ∀ a, x a ≠ 0 → car a.1 ⊆ s) {a : Vtx Y} (ha : car a.1 ⊆ s)
    {b : Fin 116} (hb : vec b = fun k => a.1 (i k)) : hat i x b = x a := by
  classical
  unfold hat
  rw [Finset.sum_eq_single a]
  · rw [if_pos hb]
  · intro a' _ hne
    split_ifs with h1
    · by_contra h2
      refine hne (Subtype.ext (funext fun u => ?_))
      have h3 : ∀ k, a'.1 (i k) = a.1 (i k) := fun k =>
        (congrFun h1 k).symm.trans (congrFun hb k)
      by_cases hu : ∃ k, i k = u
      · obtain ⟨k, rfl⟩ := hu
        exact h3 k
      · have h4 : a'.1 u = 0 := by
          by_contra h5
          exact hu (supp_range hi (hx a' h2) u h5)
        have h5 : a.1 u = 0 := by
          by_contra h6
          exact hu (supp_range hi ha u h6)
        rw [h4, h5]
    · rfl
  · exact fun h => absurd (Finset.mem_univ a) h

omit hY in
include hi in
theorem point_hat {x : Vtx Y → ℝ} (hx : ∀ a, x a ≠ 0 → car a.1 ⊆ s) (k : Fin 4) :
    Regular.point pR (hat i x) k = ∑ a, x a * (a.1 (i k) : ℝ) := by
  classical
  unfold Regular.point hat
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h0 : x a = 0
  · simp [h0]
  · obtain ⟨b, hb⟩ := exists_index hi (hx a h0)
    rw [Finset.sum_eq_single b]
    · rw [if_pos hb]
      simp only [pR, hb]
    · intro b' _ hne
      rw [if_neg fun h => hne (vec_injective (h.trans hb.symm)), zero_mul]
    · exact fun h => absurd (Finset.mem_univ b) h

omit hY in
include hi in
/-- The model point depends only on the image in the realization of `Y`. -/
theorem point_hat_eq {x : Vtx Y → ℝ} (hx : ∀ a, x a ≠ 0 → car a.1 ⊆ s) (k : Fin 4) :
    Regular.point pR (hat i x) k = 134 * Sum.elim (toY Y x) (fun _ => 0) (i k) := by
  rw [point_hat hi hx]
  rcases i k with v | j
  · rw [Sum.elim_inl, toY_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  · rw [Sum.elim_inr, mul_zero]
    exact Finset.sum_eq_zero fun a _ => by rw [a.2.2.1 j, Nat.cast_zero, mul_zero]

omit hY in
include hi in
/-- The weights of a simplex of the subdivision lie on one tetrahedron of the model. -/
theorem hat_row {x : Vtx Y → ℝ} (hx : ∀ a, x a ≠ 0 → car a.1 ⊆ s) {t : Finset (Vtx Y)}
    (ht : t ∈ (sub Y).faces) (hxt : ∀ a, x a ≠ 0 → a ∈ t) :
    ∃ r, ∀ b, hat i x b ≠ 0 → ∃ j, vtx r j = b := by
  classical
  obtain ⟨r, hr⟩ := exists_row (Finset.univ.filter fun b => hat i x b ≠ 0) (by
    intro b hb b' hb'
    rw [Finset.mem_filter] at hb hb'
    obtain ⟨a, ha, h1⟩ := hat_ne_zero hb.2
    obtain ⟨a', ha', h1'⟩ := hat_ne_zero hb'.2
    exact (adj_iff_edge hi (hx a ha) (hx a' ha') h1 h1').mpr (ht.2 a (hxt a ha) a' (hxt a' ha')))
  exact ⟨r, fun b hb => hr b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)⟩

end Hat

/-! ### The map is bijective -/

theorem toY_mapsTo : Set.MapsTo (toY Y) (sub Y).space Y.space := by
  have : Fact (∀ s ∈ Y.faces, s.card ≤ 4) := ⟨hY⟩
  rintro x ⟨h0, h1, t, ht, hxt⟩
  obtain ⟨b, -, htop⟩ := exists_top ht
  refine ⟨toY_nonneg h0, by rw [sum_toY, h1], car b.1, b.2.2.2, fun v hv => ?_⟩
  obtain ⟨a, ha, hv⟩ := (toY_ne_zero h0 v).mp hv
  exact htop a (hxt a ha) hv

theorem toY_injOn : Set.InjOn (toY Y) (sub Y).space := by
  classical
  rintro x ⟨h0, -, t, ht, hxt⟩ x' ⟨h0', -, t', ht', hxt'⟩ he
  obtain ⟨b, -, htop⟩ := exists_top ht
  obtain ⟨s, hs⟩ : ∃ s : Finset V, ∀ v, v ∈ s ↔ toY Y x v ≠ 0 :=
    ⟨Finset.univ.filter fun v => toY Y x v ≠ 0, fun v => by
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ v)]⟩
  have hsx : ∀ a, x a ≠ 0 → car a.1 ⊆ s := fun a ha v hv =>
    (hs v).mpr ((toY_ne_zero h0 v).mpr ⟨a, ha, hv⟩)
  have hsx' : ∀ a, x' a ≠ 0 → car a.1 ⊆ s := fun a ha v hv =>
    (hs v).mpr (by rw [he]; exact (toY_ne_zero h0' v).mpr ⟨a, ha, hv⟩)
  have hsb : s ⊆ car b.1 := by
    intro v hv
    obtain ⟨a, ha, hv⟩ := (toY_ne_zero h0 v).mp ((hs v).mp hv)
    exact htop a (hxt a ha) hv
  obtain ⟨i, hi⟩ := exists_chart s ((Finset.card_le_card hsb).trans (hY _ b.2.2.2))
  obtain ⟨r, hr⟩ := hat_row hi hsx ht hxt
  obtain ⟨r', hr'⟩ := hat_row hi hsx' ht' hxt'
  have hn : ∀ {z : Vtx Y → ℝ}, (∀ a, 0 ≤ z a) → ∀ b, 0 ≤ hat i z b := by
    intro z hz b
    unfold hat
    refine Finset.sum_nonneg fun a _ => ?_
    split_ifs
    exacts [hz a, le_rfl]
  have h := cert.unique (hn h0) (hn h0') hr hr' (funext fun k => by
    rw [point_hat_eq hi hsx, point_hat_eq hi hsx', he])
  funext a
  by_cases ha : car a.1 ⊆ s
  · obtain ⟨b, hb⟩ := exists_index hi ha
    rw [← hat_eq hi hsx ha hb, h, hat_eq hi hsx' ha hb]
  · have h1 : x a = 0 := by
      by_contra h2
      exact ha (hsx a h2)
    have h2 : x' a = 0 := by
      by_contra h2
      exact ha (hsx' a h2)
    rw [h1, h2]

theorem toY_surjOn : Set.SurjOn (toY Y) (sub Y).space Y.space := by
  classical
  have : Fact (∀ s ∈ Y.faces, s.card ≤ 4) := ⟨hY⟩
  rintro y ⟨h0, h1, s', hs', hys'⟩
  obtain ⟨s, hs⟩ : ∃ s : Finset V, ∀ v, v ∈ s ↔ y v ≠ 0 :=
    ⟨Finset.univ.filter fun v => y v ≠ 0, fun v => by
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ v)]⟩
  have hss : s ⊆ s' := fun v hv => hys' v ((hs v).mp hv)
  obtain ⟨i, hi⟩ := exists_chart s ((Finset.card_le_card hss).trans (hY _ hs'))
  -- the point in the model
  obtain ⟨z, hz⟩ : ∃ z : Fin 4 → ℝ, ∀ k, z k = 134 * Sum.elim y (fun _ => 0) (i k) :=
    ⟨_, fun _ => rfl⟩
  have hz0 : ∀ k, 0 ≤ z k := by
    intro k
    rw [hz]
    rcases i k with v | j
    · exact mul_nonneg (by norm_num) (h0 v)
    · simp
  obtain ⟨r, hr0⟩ := cert.exists_simplex z hz0
  obtain ⟨c, hr, hexp⟩ : ∃ c : Fin 4 → ℝ, (∀ j, 0 ≤ c j) ∧ ∀ k, ∑ j, c j * pR (vtx r j) k = z k :=
    ⟨fun j => lamR r j ⬝ᵥ z, hr0, cert.expand r z⟩
  -- the vertices with positive weight
  obtain ⟨w, hwi, hwo⟩ : ∃ w : Fin 4 → V ⊕ Fin 4 → ℕ, (∀ j k, w j (i k) = vec (vtx r j) k) ∧
      ∀ j u, (¬ ∃ k, i k = u) → w j u = 0 :=
    ⟨fun j => Function.extend i (vec (vtx r j)) 0, fun _ k => i.injective.extend_apply _ _ k,
      fun _ u hu => Function.extend_apply' _ _ u hu⟩
  have hsupp : ∀ j, c j ≠ 0 → ∀ u, w j u ≠ 0 → ∃ v ∈ s, u = Sum.inl v := by
    intro j hj u hu
    by_cases hk : ∃ k, i k = u
    · obtain ⟨k, rfl⟩ := hk
      rw [hwi] at hu
      have h2 : 0 < c j * pR (vtx r j) k :=
        mul_pos (lt_of_le_of_ne (hr j) (Ne.symm hj)) (by
          simp only [pR]
          exact_mod_cast Nat.pos_of_ne_zero hu)
      have h3 : 0 < z k := by
        rw [← hexp k]
        exact h2.trans_le (Finset.single_le_sum (f := fun j => c j * pR (vtx r j) k)
          (fun j _ => mul_nonneg (hr j) (by simp only [pR]; positivity)) (Finset.mem_univ j))
      rw [hz] at h3
      rcases hik : i k with v | l
      · refine ⟨v, (hs v).mpr fun h4 => ?_, rfl⟩
        rw [hik, Sum.elim_inl, h4, mul_zero] at h3
        exact lt_irrefl _ h3
      · rw [hik, Sum.elim_inr, mul_zero] at h3
        exact absurd h3 (lt_irrefl _)
    · exact absurd (hwo j u hk) hu
  have hwr : ∀ j u, w j u ≠ 0 → ∃ k, i k = u := fun j u hu => by
    by_contra h2
    exact hu (hwo j u h2)
  have hcar : ∀ j, c j ≠ 0 → car (w j) ⊆ s := by
    intro j hj v hv
    obtain ⟨v', hv', h2⟩ := hsupp j hj _ (mem_car.mp hv)
    rw [Sum.inl.inj h2]
    exact hv'
  have hmem : ∀ j, c j ≠ 0 → IsVert (w j) ∧ (∀ k, w j (Sum.inr k) = 0) ∧ car (w j) ∈ Y.faces := by
    intro j hj
    refine ⟨?_, fun k => ?_, ?_⟩
    · rw [← isVert_comp i (w j) (hwr j)]
      simp only [hwi]
      exact isVert_vec _
    · by_contra h2
      obtain ⟨v, -, h3⟩ := hsupp j hj _ h2
      exact absurd h3 (by simp)
    · refine (Y.isRelLowerSet_faces hs').2 ((hcar j hj).trans hss) ?_
      have h2 : ∑ k, vec (vtx r j) k ≠ 0 := by
        rw [sum_vec]
        norm_num
      obtain ⟨k, -, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      rw [← hwi] at h3
      obtain ⟨v, -, h4⟩ := hsupp j hj _ h3
      exact ⟨v, mem_car.mpr (by rwa [← h4])⟩
  -- the weights
  obtain ⟨x, hx⟩ : ∃ x : Vtx Y → ℝ, ∀ a, x a = ∑ j, if a.1 = w j then c j else 0 :=
    ⟨_, fun _ => rfl⟩
  have hx0 : ∀ a, 0 ≤ x a := by
    intro a
    rw [hx]
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    exacts [hr j, le_rfl]
  have hxw : ∀ a, x a ≠ 0 → ∃ j, c j ≠ 0 ∧ a.1 = w j := by
    intro a ha
    rw [hx] at ha
    obtain ⟨j, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    split_ifs at h2 with h3
    · exact ⟨j, h2, h3⟩
    · exact absurd rfl h2
  have hfx : toY Y x = y := by
    funext v
    rw [toY_apply]
    simp only [hx, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h2 : ∀ j, ∑ a : Vtx Y, (if a.1 = w j then c j else 0) * ((a.1 (Sum.inl v) : ℝ) / 134) =
        c j * ((w j (Sum.inl v) : ℝ) / 134) := by
      intro j
      by_cases hj : c j = 0
      · simp [hj]
      · obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Vtx Y, a₀.1 = w j := ⟨⟨w j, hmem j hj⟩, rfl⟩
        rw [Finset.sum_eq_single a₀]
        · rw [if_pos ha₀, ha₀]
        · intro a _ hne
          rw [if_neg fun h => hne (Subtype.ext (h.trans ha₀.symm)), zero_mul]
        · exact fun h => absurd (Finset.mem_univ _) h
    refine (Finset.sum_congr rfl fun j _ => h2 j).trans ?_
    by_cases hv : v ∈ s
    · obtain ⟨k, hk⟩ := hi v hv
      have h3 := hexp k
      rw [hz, hk, Sum.elim_inl] at h3
      have h4 : ∑ j, c j * ((w j (Sum.inl v) : ℝ) / 134) = (∑ j, c j * pR (vtx r j) k) / 134 := by
        rw [Finset.sum_div, ← hk]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hwi, pR]
        ring
      rw [h4, h3]
      ring
    · have h3 : y v = 0 := by
        by_contra h4
        exact hv ((hs v).mpr h4)
      rw [h3]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : c j = 0
      · rw [hj, zero_mul]
      · have h4 : w j (Sum.inl v) = 0 := by
          by_contra h5
          exact hv (hcar j hj (mem_car.mpr h5))
        rw [h4, Nat.cast_zero, zero_div, mul_zero]
  have hsum : ∑ a, x a = 1 := by rw [← sum_toY, hfx, h1]
  refine ⟨x, ⟨hx0, hsum, Finset.univ.filter fun a => x a ≠ 0, ⟨?_, ?_⟩, fun a ha =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩, hfx⟩
  · obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  · intro a ha a' ha'
    obtain ⟨j, hj, h2⟩ := hxw a (Finset.mem_filter.mp ha).2
    obtain ⟨j', hj', h2'⟩ := hxw a' (Finset.mem_filter.mp ha').2
    refine (adj_iff_edge hi (by rw [h2]; exact hcar j hj) (by rw [h2']; exact hcar j' hj')
      (b := vtx r j) (b' := vtx r j') ?_ ?_).mp (adj_vtx r j j')
    · exact funext fun k => by rw [h2, hwi]
    · exact funext fun k => by rw [h2', hwi]

/-! ### Piecewise linear homeomorphisms -/

omit hY in
theorem isCompact_space {W : Type*} [Fintype W] (K : Cx W) : IsCompact K.space := by
  classical
  have h : K.space = stdSimplex ℝ W ∩ ⋃ s ∈ K.faces, {x : W → ℝ | ∀ v, v ∉ s → x v = 0} := by
    ext x
    simp only [Cx.space, stdSimplex, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨h0, h1, s, hs, h2⟩
      exact ⟨⟨h0, h1⟩, s, hs, fun v hv => Classical.byContradiction fun h3 => hv (h2 v h3)⟩
    · rintro ⟨⟨h0, h1⟩, s, hs, h2⟩
      exact ⟨h0, h1, s, hs, fun v hv => Classical.byContradiction fun h3 => hv (h2 v h3)⟩
  rw [h]
  refine (isCompact_stdSimplex ℝ W).inter_right ((Set.toFinite _).isClosed_biUnion fun s _ => ?_)
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (continuous_apply v) continuous_const

/-- On each simplex of the subdivision the map has a linear left inverse. -/
theorem exists_left_inverse {t : Finset (Vtx Y)} (ht : t ∈ (sub Y).faces) :
    ∃ A : (V → ℝ) →ₗ[ℝ] (Vtx Y → ℝ), ∀ x : Vtx Y → ℝ, (∀ a, x a ≠ 0 → a ∈ t) → A (toY Y x) = x := by
  classical
  let M : Submodule ℝ (Vtx Y → ℝ) :=
    { carrier := {x | ∀ a, a ∉ t → x a = 0}
      add_mem' := fun {x y} hx hy a ha => by rw [Pi.add_apply, hx a ha, hy a ha, add_zero]
      zero_mem' := fun a _ => rfl
      smul_mem' := fun c x hx a ha => by rw [Pi.smul_apply, hx a ha, smul_zero] }
  have hker : LinearMap.ker ((toY Y).comp M.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x, hx⟩ h
    have h0 : toY Y x = 0 := h
    have hxt : ∀ a, x a ≠ 0 → a ∈ t := fun a ha =>
      Classical.byContradiction fun h1 => ha (hx a h1)
    obtain ⟨b, -, htop⟩ := exists_top ht
    obtain ⟨i, hi⟩ := exists_chart _ (hY _ b.2.2.2)
    have hxs : ∀ a, x a ≠ 0 → car a.1 ⊆ car b.1 := fun a ha => htop a (hxt a ha)
    obtain ⟨r, hr⟩ := hat_row hi hxs ht hxt
    have hp : Regular.point pR (hat i x) = 0 := by
      funext k
      rw [point_hat_eq hi hxs, h0]
      rcases i k with v | j <;> simp
    have hz : ∀ c, hat i x c = 0 := by
      intro c
      by_contra hc
      obtain ⟨j, rfl⟩ := hr c hc
      refine hc ?_
      rw [← cert.weight_eq hr j, hp, dotProduct_zero]
    refine Subtype.ext (funext fun a => ?_)
    change x a = 0
    by_contra ha
    obtain ⟨c, hc⟩ := exists_index hi (hxs a ha)
    exact ha ((hat_eq hi hxs (hxs a ha) hc).symm.trans (hz c))
  obtain ⟨A, hA⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨M.subtype.comp A, fun x hx => ?_⟩
  have h1 := LinearMap.congr_fun hA
    ⟨x, fun a ha => Classical.byContradiction fun h2 => ha (hx a h2)⟩
  exact congrArg Subtype.val h1

theorem exists_plHomeo : ∃ f g, IsPLHomeo f g (sub Y).space Y.space ∧
    ∀ x ∈ (sub Y).space, ∀ s ∈ Y.faces, (∀ b, x b ≠ 0 → car b.1 ⊆ s) ↔ ∀ v, f x v ≠ 0 → v ∈ s := by
  classical
  have hbij : Set.BijOn (toY Y) (sub Y).space Y.space :=
    ⟨toY_mapsTo hY, toY_injOn hY, toY_surjOn hY⟩
  have hcont : Continuous (toY Y) := (toY Y).continuous_of_finiteDimensional
  obtain ⟨g, hgm, hfg⟩ : ∃ g : (V → ℝ) → Vtx Y → ℝ, Set.MapsTo g Y.space (sub Y).space ∧
      ∀ y ∈ Y.space, toY Y (g y) = y :=
    ⟨Function.invFunOn (toY Y) (sub Y).space, fun _ hy => Function.invFunOn_mem (hbij.surjOn hy),
      fun _ hy => Function.invFunOn_eq (hbij.surjOn hy)⟩
  have hgf : ∀ x ∈ (sub Y).space, g (toY Y x) = x := fun x hx =>
    hbij.injOn (hgm (hbij.mapsTo hx)) hx (hfg _ (hbij.mapsTo hx))
  refine ⟨toY Y, g, ⟨hbij.mapsTo, hgm, hgf, hfg, ⟨hcont.continuousOn, fun x _ =>
    ⟨Set.univ, Filter.univ_mem, {(toY Y).toAffineMap}, fun y _ =>
      ⟨_, Finset.mem_singleton_self _, rfl⟩⟩⟩, ?_, ?_⟩, ?_⟩
  · -- the inverse is continuous, because the subdivision is compact
    have : CompactSpace (sub Y).space := isCompact_iff_compactSpace.mp (isCompact_space _)
    let e : (sub Y).space ≃ Y.space := Set.BijOn.equiv (toY Y) hbij
    have he : Continuous e := (hcont.comp continuous_subtype_val).subtype_mk _
    have hes : Continuous e.symm := (he.homeoOfEquivCompactToT2).symm.continuous
    rw [continuousOn_iff_continuous_restrict]
    have h : Y.space.restrict g = fun y => (e.symm y : Vtx Y → ℝ) := by
      funext y
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [Equiv.symm_apply_apply]
      exact hgf x x.2
    rw [h]
    exact continuous_subtype_val.comp hes
  · -- on each simplex it is linear
    choose A hA using fun t : {t : Finset (Vtx Y) // t ∈ (sub Y).faces} => exists_left_inverse hY t.2
    intro y _
    refine ⟨Set.univ, Filter.univ_mem, Finset.univ.image fun t => (A t).toAffineMap, fun z hz => ?_⟩
    obtain ⟨-, -, t, ht, hxt⟩ := hgm hz.2
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨t, ht⟩), ?_⟩
    have h := hA ⟨t, ht⟩ (g z) hxt
    rw [hfg z hz.2] at h
    exact h.symm
  · rintro x ⟨h0, -, -⟩ s _
    constructor
    · intro h v hv
      obtain ⟨a, ha, hva⟩ := (toY_ne_zero h0 v).mp hv
      exact h a ha hva
    · intro h a ha v hv
      exact h v ((toY_ne_zero h0 v).mpr ⟨a, ha, hv⟩)

/-- The complex `sub Y` is a special subdivision of `Y`. -/
theorem isSpecialSubdivision_sub [DecidableEq V] : IsSpecialSubdivision Y (sub Y) fun a : Vtx Y => car a.1 where
  vertex a := by
    have h := (pair_mem hY a a).mpr (Edge.refl hY a)
    rwa [Finset.pair_eq_singleton] at h
  carrier a := a.2.2.2
  chain a b h := ((pair_mem hY a b).mp h).2
  flag t ht h := ⟨ht, fun a ha b hb => (pair_mem hY a b).mp (h a ha b hb)⟩
  no_square a b a' b' h1 h2 h3 h4 := by
    rw [pair_mem hY] at h1 h2 h3 h4 ⊢
    rw [pair_mem hY]
    exact square_all hY h1 h2.symm h4.symm h3
  boundary a a' b h h' hs := by
    rw [pair_mem hY] at h h' ⊢
    obtain ⟨v, hv, hv'⟩ := Finset.exists_of_ssubset hs
    rw [Finset.mem_union, not_or] at hv'
    obtain ⟨i, hi⟩ := exists_chart _ (hY _ b.2.2.2)
    exact edge_of_boundary hi subset_rfl (Finset.union_subset_left hs.subset)
      (Finset.union_subset_right hs.subset) h h' hv hv'.1 hv'.2
  realization := exists_plHomeo hY

end SmoothCAT.Sub

namespace SmoothCAT

/-- **Part 5.** Every finite complex of dimension at most 3 has a special subdivision. -/
theorem subdivisionExists : SubdivisionExists := by
  intro V _ _ Y hY
  exact ⟨Sub.Vtx Y, inferInstance, inferInstance, Sub.sub Y, fun a => Sub.car a.1,
    Sub.isSpecialSubdivision_sub hY⟩

end SmoothCAT
