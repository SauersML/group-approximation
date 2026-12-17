import GroupApproximation.SmoothCAT.RegularSubdivision
import GroupApproximation.SmoothCAT.SubdivisionTable

/-!
# The special subdivision of one tetrahedron

This file translates the finite checks of `SubdivisionTable.lean` into statements about the 116 vertices
`vec b : Fin 4 → ℕ`:

* `cert`: the table is a regular subdivision of the tetrahedron, in the sense of `Regular.Cert`;
* `exists_row`: pairwise adjacent vertices lie in one of the 543 tetrahedra;
* `square`, `chain`, `boundary`: no empty squares, nested supports, neighbours in the boundary;
* `exists_vec`: the vertices are exactly the vectors whose nonzero coordinates form one of 14 patterns;
* `adj_iff_sum`: two vertices are adjacent or equal if and only if a symmetric sum lies in a finite list.

The last two descriptions do not depend on an order of the four coordinates. This is why the
subdivisions of the simplices of a complex fit together.
-/

namespace SmoothCAT.Sub

open Finset Matrix

/-! ### Access to the table -/

theorem row_mem (t : Fin 543) : row t ∈ rows := by
  unfold row
  rw [List.getD_eq_getElem _ _ (by rw [rows_length]; exact t.2)]
  exact List.getElem_mem _

theorem pt_mem (b : Fin 116) : pt b ∈ pts := by
  unfold pt
  rw [List.getD_eq_getElem _ _ (by rw [pts_length]; exact b.2)]
  exact List.getElem_mem _

theorem exists_row_eq {r : Row} (hr : r ∈ rows) : ∃ t : Fin 543, row t = r := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hr
  refine ⟨⟨n, by rw [← rows_length]; exact hn⟩, ?_⟩
  unfold row
  exact List.getD_eq_getElem _ _ hn

theorem exists_pt_eq {p : Pt} (hp : p ∈ pts) : ∃ b : Fin 116, pt b = p := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hp
  refine ⟨⟨n, by rw [← pts_length]; exact hn⟩, ?_⟩
  unfold pt
  exact List.getD_eq_getElem _ _ hn

theorem pt_id (b : Fin 116) : (pt b).id = b := by
  have h := List.all_eq_true.mp pts_id b (List.mem_range.mpr b.2)
  exact beq_iff_eq.mp h

/-- The coordinates of a vertex. -/
def Pt.vec (p : Pt) : Fin 4 → ℕ := ![p.a, p.b, p.c, p.d]

/-- The coordinates of the vertex with the number `b`. -/
def vec (b : Fin 116) : Fin 4 → ℕ := (pt b).vec

/-- The vertices of a row. -/
def Row.v (r : Row) : Fin 4 → ℕ := ![r.v0, r.v1, r.v2, r.v3]

/-- The coefficients of the form of a row. -/
def Row.form (r : Row) : Fin 4 → ℕ := ![r.f0, r.f1, r.f2, r.f3]

/-- The linear forms that vanish on the faces. -/
def Row.face (r : Row) : Fin 4 → ℤ × ℤ × ℤ × ℤ :=
  ![minor (pt r.v1) (pt r.v2) (pt r.v3), minor (pt r.v0) (pt r.v3) (pt r.v2),
    minor (pt r.v0) (pt r.v1) (pt r.v3), minor (pt r.v0) (pt r.v2) (pt r.v1)]

/-- The coefficients of a linear form. -/
def lin (l : ℤ × ℤ × ℤ × ℤ) : Fin 4 → ℤ := ![l.1, l.2.1, l.2.2.1, l.2.2.2]

theorem has_iff (r : Row) (b : ℕ) : r.has b = true ↔ ∃ i, r.v i = b := by
  constructor
  · intro h
    simp only [Row.has, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((h | h) | h) | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [Row.has, Row.v]

theorem row_spec (t : Fin 543) : (∀ i, (row t).v i < 116) ∧ 0 < (row t).D ∧
    ev ((row t).face 0) (pt (row t).v0) = (row t).D ∧
    ∀ i, (row t).val (pt ((row t).v i)) = (row t).D * (pt ((row t).v i)).h := by
  have h := List.all_eq_true.mp rows_ok _ (row_mem t)
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hD⟩, hd⟩, e0⟩, e1⟩, e2⟩, e3⟩ := h
  refine ⟨fun i => ?_, hD, hd, fun i => ?_⟩
  · fin_cases i
    exacts [h0, h1, h2, h3]
  · fin_cases i
    exacts [e0, e1, e2, e3]

/-- The vertices of the tetrahedron `t`. -/
def vtx (t : Fin 543) (i : Fin 4) : Fin 116 := ⟨(row t).v i, (row_spec t).1 i⟩

/-! ### The table is a regular subdivision -/

/-- The point of a vertex, with real coordinates. -/
noncomputable def pR (b : Fin 116) : Fin 4 → ℝ := fun k => (vec b k : ℝ)

noncomputable def hR (b : Fin 116) : ℝ := ((pt b).h : ℝ)

noncomputable def formR (t : Fin 543) : Fin 4 → ℝ := fun k => ((row t).form k : ℝ) / (row t).D

noncomputable def lamR (t : Fin 543) (i : Fin 4) : Fin 4 → ℝ := fun k =>
  (lin ((row t).face i) k : ℝ) / (row t).D

theorem formR_dot (t : Fin 543) (b : Fin 116) :
    formR t ⬝ᵥ pR b = ((row t).val (pt b) : ℝ) / (row t).D := by
  simp [formR, pR, dotProduct, Fin.sum_univ_four, Row.val, vec, Pt.vec, Row.form]
  ring

theorem lamR_dot (t : Fin 543) (i : Fin 4) (b : Fin 116) :
    lamR t i ⬝ᵥ pR b = (ev ((row t).face i) (pt b) : ℝ) / (row t).D := by
  simp [lamR, pR, dotProduct, Fin.sum_univ_four, ev, vec, Pt.vec, lin]
  ring

/-- The determinant vanishes if a vertex appears twice, and does not change under even permutations. -/
theorem ev_face (r : Row) (i j : Fin 4) :
    ev (r.face i) (pt (r.v j)) = if i = j then ev (r.face 0) (pt r.v0) else 0 := by
  generalize h0 : pt r.v0 = p0
  generalize h1 : pt r.v1 = p1
  generalize h2 : pt r.v2 = p2
  generalize h3 : pt r.v3 = p3
  have hf : r.face = ![minor p1 p2 p3, minor p0 p3 p2, minor p0 p1 p3, minor p0 p2 p1] := by
    rw [Row.face, h0, h1, h2, h3]
  have hv : pt (r.v j) = (![p0, p1, p2, p3] : Fin 4 → Pt) j := by
    fin_cases j
    exacts [h0, h1, h2, h3]
  rw [hf, hv]
  fin_cases i <;> fin_cases j <;> simp [ev, minor] <;> ring

theorem cert : Regular.Cert pR hR vtx formR lamR := by
  have hD : ∀ t : Fin 543, (0 : ℝ) < (row t).D := fun t => by exact_mod_cast (row_spec t).2.1
  have hc : ∀ (t : Fin 543) (b : Fin 116),
      (row t).val (pt b) < (row t).D * (pt b).h ∨ ∃ i, vtx t i = b := by
    intro t b
    have h := List.all_eq_true.mp (List.all_eq_true.mp convex_ok _ (row_mem t)) _ (pt_mem b)
    simp only [convexOK, Bool.or_eq_true, Nat.blt_eq, pt_id, has_iff] at h
    rcases h with h | ⟨i, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, Fin.ext h⟩
  have hon : ∀ t i, formR t ⬝ᵥ pR (vtx t i) = hR (vtx t i) := by
    intro t i
    rw [formR_dot, hR, div_eq_iff (hD t).ne', mul_comm]
    exact_mod_cast (row_spec t).2.2.2 i
  have hlt : ∀ (t : Fin 543) (b : Fin 116), (row t).val (pt b) < (row t).D * (pt b).h →
      formR t ⬝ᵥ pR b < hR b := by
    intro t b h
    rw [formR_dot, hR, div_lt_iff₀ (hD t), mul_comm]
    exact_mod_cast h
  refine ⟨fun t b => ?_, fun t b h => ?_, hon, fun t i j => ?_, fun t i => ?_⟩
  · rcases hc t b with h | ⟨i, rfl⟩
    · exact (hlt t b h).le
    · exact (hon t i).le
  · rcases hc t b with h' | h'
    · exact absurd h (hlt t b h').ne
    · exact h'
  · rw [lamR_dot]
    have h := ev_face (row t) i j
    rw [(row_spec t).2.2.1] at h
    change (ev ((row t).face i) (pt ((row t).v j)) : ℝ) / (row t).D = _
    rw [h]
    split_ifs
    · push_cast
      exact div_self (hD t).ne'
    · simp
  · have hw := List.all_eq_true.mp walls_ok _ (row_mem t)
    have hi : ∃ n, wallOK (row t) ((row t).face i) (pt ((row t).v i)) n = true := by
      simp only [wallsOK, Bool.and_eq_true] at hw
      fin_cases i
      exacts [⟨_, hw.1.1.1⟩, ⟨_, hw.1.1.2⟩, ⟨_, hw.1.2⟩, ⟨_, hw.2⟩]
    obtain ⟨n, hn⟩ := hi
    have hl : ∀ y : Fin 4 → ℝ, lamR t i ⬝ᵥ y = ((((row t).face i).1 : ℝ) * y 0 +
        ((row t).face i).2.1 * y 1 + ((row t).face i).2.2.1 * y 2 +
        ((row t).face i).2.2.2 * y 3) / (row t).D := by
      intro y
      simp [lamR, dotProduct, Fin.sum_univ_four, lin]
      ring
    generalize (row t).face i = l at hn hl
    generalize pt ((row t).v i) = p at hn
    unfold wallOK at hn
    split_ifs at hn with hlt
    · right
      have hs := hD ⟨n, hlt⟩
      have ht := hD t
      simp only [behindOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hn
      obtain ⟨⟨⟨⟨⟨-, hb⟩, e0⟩, e1⟩, e2⟩, e3⟩ := hn
      have hb' : (0 : ℝ) < bend (row n) p := by exact_mod_cast hb
      refine ⟨⟨n, hlt⟩, (bend (row n) p : ℝ) / (row n).D, div_pos hb' hs, fun y => ?_⟩
      have k0 : ((row t).D : ℝ) * (row n).f0 + bend (row n) p * l.1 = (row n).D * (row t).f0 := by
        exact_mod_cast e0
      have k1 : ((row t).D : ℝ) * (row n).f1 + bend (row n) p * l.2.1 = (row n).D * (row t).f1 := by
        exact_mod_cast e1
      have k2 : ((row t).D : ℝ) * (row n).f2 + bend (row n) p * l.2.2.1 = (row n).D * (row t).f2 := by
        exact_mod_cast e2
      have k3 : ((row t).D : ℝ) * (row n).f3 + bend (row n) p * l.2.2.2 = (row n).D * (row t).f3 := by
        exact_mod_cast e3
      have hf : ∀ s : Fin 543, formR s ⬝ᵥ y = (((row s).f0 : ℝ) * y 0 + (row s).f1 * y 1 +
          (row s).f2 * y 2 + (row s).f3 * y 3) / (row s).D := by
        intro s
        simp [formR, dotProduct, Fin.sum_univ_four, Row.form]
        ring
      have hfn : formR ⟨n, hlt⟩ ⬝ᵥ y = (((row n).f0 : ℝ) * y 0 + (row n).f1 * y 1 +
          (row n).f2 * y 2 + (row n).f3 * y 3) / (row n).D := hf ⟨n, hlt⟩
      rw [hfn, hf t, hl]
      have hs' : ((row n).D : ℝ) ≠ 0 := hs.ne'
      have ht' : ((row t).D : ℝ) ≠ 0 := ht.ne'
      rw [div_mul_div_comm, div_sub_div _ _ ht' (mul_ne_zero hs' ht'),
        div_eq_div_iff hs' (mul_ne_zero ht' (mul_ne_zero hs' ht'))]
      linear_combination ((row n).D : ℝ) * (row t).D * (y 0 * k0 + y 1 * k1 + y 2 * k2 + y 3 * k3)
    · left
      have ht := hD t
      simp only [single, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hn
      rcases hn with (((⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) |
        ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩)
      · refine ⟨0, (l.1 : ℝ) / (row t).D, div_pos (by exact_mod_cast h0) ht, fun y => ?_⟩
        rw [hl, h1, h2, h3]
        push_cast
        ring
      · refine ⟨1, (l.2.1 : ℝ) / (row t).D, div_pos (by exact_mod_cast h1) ht, fun y => ?_⟩
        rw [hl, h0, h2, h3]
        push_cast
        ring
      · refine ⟨2, (l.2.2.1 : ℝ) / (row t).D, div_pos (by exact_mod_cast h2) ht, fun y => ?_⟩
        rw [hl, h0, h1, h3]
        push_cast
        ring
      · refine ⟨3, (l.2.2.2 : ℝ) / (row t).D, div_pos (by exact_mod_cast h3) ht, fun y => ?_⟩
        rw [hl, h0, h1, h2]
        push_cast
        ring

/-! ### Adjacency -/

/-- The symmetric function of two coordinates whose sums recognize adjacent vertices. -/
def phi (a b : ℕ) : ℕ := a * b * (a * b + 1)

theorem code_eq (p q : Pt) : code p q = ∑ k, phi (p.vec k) (q.vec k) := by
  simp [code, phi, Pt.vec, Fin.sum_univ_four]

/-- Vertices are adjacent or equal if and only if the sum of `phi` over the coordinates is in `codes`. -/
theorem adj_iff_sum (a b : Fin 116) : adj a b = true ↔ ∑ k, phi (vec a k) (vec b k) ∈ codes := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp adj_ok _ (pt_mem a)) _ (pt_mem b)
  rw [beq_iff_eq, pt_id, pt_id] at h
  rw [← h, List.contains_iff_mem, code_eq]
  rfl

theorem adj_comm (a b : Fin 116) : adj a b = true ↔ adj b a = true := by
  rw [adj_iff_sum, adj_iff_sum]
  simp only [phi, mul_comm]

theorem adj_self (a : Fin 116) : adj a a = true :=
  List.all_eq_true.mp self_ok a (List.mem_range.mpr a.2)

theorem adj_vtx (t : Fin 543) (i j : Fin 4) : adj (vtx t i) (vtx t j) = true := by
  have h := List.all_eq_true.mp rows_adj _ (row_mem t)
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩ := h
  have a01 : adj (vtx t 0) (vtx t 1) = true := h01
  have a02 : adj (vtx t 0) (vtx t 2) = true := h02
  have a03 : adj (vtx t 0) (vtx t 3) = true := h03
  have a12 : adj (vtx t 1) (vtx t 2) = true := h12
  have a13 : adj (vtx t 1) (vtx t 3) = true := h13
  have a23 : adj (vtx t 2) (vtx t 3) = true := h23
  fin_cases i <;> fin_cases j
  exacts [adj_self _, a01, a02, a03, (adj_comm _ _).mp a01, adj_self _, a12, a13,
    (adj_comm _ _).mp a02, (adj_comm _ _).mp a12, adj_self _, a23,
    (adj_comm _ _).mp a03, (adj_comm _ _).mp a13, (adj_comm _ _).mp a23, adj_self _]

theorem sum_vec (b : Fin 116) : ∑ k, vec b k = 134 := by
  have h := beq_iff_eq.mp (List.all_eq_true.mp pts_sum _ (pt_mem b))
  rw [Fin.sum_univ_four]
  exact h

theorem cliques_sound : ∀ (k : ℕ) (cand : List ℕ) (R : List Row), cliques k cand R = true →
    ∀ s : Finset ℕ, (∀ x ∈ s, x ∈ cand) → (∀ x ∈ s, ∀ y ∈ s, adj x y = true) →
      ∃ r ∈ R, ∀ x ∈ s, r.has x = true := by
  have hR : ∀ R : List Row, (!R.isEmpty) = true → ∃ r, r ∈ R := by
    intro R h
    refine List.exists_mem_of_ne_nil R fun h0 => ?_
    simp [h0] at h
  intro k
  induction k with
  | zero =>
    intro cand R h s hs _
    simp only [cliques, Bool.and_eq_true] at h
    obtain ⟨r, hr⟩ := hR R h.1
    refine ⟨r, hr, fun x hx => ?_⟩
    have h1 := hs x hx
    rw [List.isEmpty_iff.mp h.2] at h1
    exact absurd h1 List.not_mem_nil
  | succ k ih =>
    intro cand R h s hs hadj
    simp only [cliques, Bool.and_eq_true] at h
    rcases s.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨r, hr⟩ := hR R h.1
      exact ⟨r, hr, fun x hx => absurd hx (Finset.notMem_empty x)⟩
    · have hb := s.min'_mem hne
      have h1 := List.all_eq_true.mp h.2 _ (hs _ hb)
      obtain ⟨r, hr, h2⟩ := ih _ _ h1 (s.erase (s.min' hne)) (fun x hx => by
          have h3 := Finset.min'_lt_of_mem_erase_min' s hne hx
          have h4 := Finset.mem_of_mem_erase hx
          simp only [List.mem_filter, Bool.and_eq_true, Nat.blt_eq]
          exact ⟨hs x h4, h3, hadj _ hb _ h4⟩)
        (fun x hx y hy => hadj x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
      rw [List.mem_filter] at hr
      refine ⟨r, hr.1, fun x hx => ?_⟩
      by_cases hxb : x = s.min' hne
      · rw [hxb]
        exact hr.2
      · exact h2 x (Finset.mem_erase.mpr ⟨hxb, hx⟩)

/-- Pairwise adjacent vertices lie in one tetrahedron. -/
theorem exists_row (s : Finset (Fin 116)) (hs : ∀ a ∈ s, ∀ b ∈ s, adj a b = true) :
    ∃ t, ∀ b ∈ s, ∃ i, vtx t i = b := by
  obtain ⟨r, hr, h⟩ := cliques_sound 4 _ _ cliques_ok (s.image Fin.val)
    (fun x hx => by
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_range.mpr b.2)
    (fun x hx y hy => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact hs a ha b hb)
  obtain ⟨t, rfl⟩ := exists_row_eq hr
  refine ⟨t, fun b hb => ?_⟩
  obtain ⟨i, hi⟩ := (has_iff _ _).mp (h b (Finset.mem_image_of_mem _ hb))
  exact ⟨i, Fin.ext hi⟩

/-- In a cycle of four edges two opposite vertices are adjacent or equal. -/
theorem square (a a' b b' : Fin 116) (h1 : adj a b = true) (h2 : adj a' b = true)
    (h3 : adj a b' = true) (h4 : adj a' b' = true) : adj a a' = true ∨ adj b b' = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp square_ok a (List.mem_range.mpr a.2)) a'
    (List.mem_range.mpr a'.2)
  have m1 : (nb a &&& nb a').testBit b = true := by
    rw [Nat.testBit_land, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  have m2 : (nb a &&& nb a').testBit b' = true := by
    rw [Nat.testBit_land, Bool.and_eq_true]
    exact ⟨h3, h4⟩
  simp only [squareOK, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · rw [h, Nat.zero_testBit] at m1
    exact absurd m1 Bool.false_ne_true
  · have h5 := List.all_eq_true.mp h b (List.mem_range.mpr b.2)
    rw [m1] at h5
    simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at h5
    rw [← h5, Nat.testBit_land, Bool.and_eq_true] at m2
    exact Or.inr m2.2

theorem suppLe_iff (p q : Pt) : suppLe p q = true ↔ ∀ k, p.vec k ≠ 0 → q.vec k ≠ 0 := by
  have h : ∀ x y : ℕ, (x == 0 || y != 0) = true ↔ (x ≠ 0 → y ≠ 0) := by
    intro x y
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    tauto
  simp only [suppLe, Bool.and_eq_true, h]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ k
    fin_cases k
    exacts [h0, h1, h2, h3]
  · exact fun hk => ⟨⟨⟨hk 0, hk 1⟩, hk 2⟩, hk 3⟩

theorem notCover_of (p p' q : Pt) (k : Fin 4) (h1 : q.vec k ≠ 0) (h2 : p.vec k = 0)
    (h3 : p'.vec k = 0) : notCover p p' q = true := by
  fin_cases k <;> simp [Pt.vec] at h1 h2 h3 <;> simp [notCover, h1, h2, h3]

theorem mem_nbList {a b : Fin 116} : (a : ℕ) ∈ nbList b ↔ adj b a = true := by
  rw [nbList, List.mem_filter, List.mem_range]
  exact and_iff_right a.2

/-- The supports of adjacent vertices are nested. -/
theorem chain (a b : Fin 116) (h : adj a b = true) :
    (∀ k, vec a k ≠ 0 → vec b k ≠ 0) ∨ ∀ k, vec b k ≠ 0 → vec a k ≠ 0 := by
  have h1 := List.all_eq_true.mp support_ok b (List.mem_range.mpr b.2)
  have h2 := List.all_eq_true.mp h1 a (mem_nbList.mpr ((adj_comm a b).mp h))
  rw [Bool.and_eq_true, Bool.or_eq_true, suppLe_iff, suppLe_iff] at h2
  exact h2.1

/-- Two neighbours of `b` whose supports do not cover the support of `b` are adjacent or equal. -/
theorem boundary (a a' b : Fin 116) (h : adj a b = true) (h' : adj a' b = true) (k : Fin 4)
    (hb : vec b k ≠ 0) (ha : vec a k = 0) (ha' : vec a' k = 0) : adj a a' = true := by
  have h1 := List.all_eq_true.mp support_ok b (List.mem_range.mpr b.2)
  have h2 := List.all_eq_true.mp h1 a (mem_nbList.mpr ((adj_comm a b).mp h))
  rw [Bool.and_eq_true] at h2
  have h3 := List.all_eq_true.mp h2.2 a' (mem_nbList.mpr ((adj_comm a' b).mp h'))
  rw [notCover_of _ _ _ k hb ha ha'] at h3
  simpa using h3

/-! ### The vertices, without an order of the coordinates -/

/-- The nonzero values of `w` form one of the 14 patterns. -/
def IsVert {U : Type*} [Fintype U] (w : U → ℕ) : Prop :=
  ∃ m ∈ patterns, (Finset.univ.val.map w).filter (· ≠ 0) = (m : Multiset ℕ)

theorem univ_map (w : Fin 4 → ℕ) :
    (Finset.univ.val.map w : Multiset ℕ) = ([w 0, w 1, w 2, w 3] : List ℕ) := by
  rw [Fin.univ_val_map]
  rfl

theorem filter_bne (l : List ℕ) :
    (l : Multiset ℕ).filter (· ≠ 0) = ((l.filter (· != 0) : List ℕ) : Multiset ℕ) := by
  rw [Multiset.filter_coe]
  congr 1
  refine List.filter_congr fun x _ => ?_
  by_cases hx : x = 0 <;> simp [hx]

theorem isVert_vec (b : Fin 116) : IsVert (vec b) := by
  have h := List.all_eq_true.mp pts_patterns _ (pt_mem b)
  obtain ⟨m, hm, h1⟩ := List.any_eq_true.mp h
  refine ⟨m, hm, ?_⟩
  rw [univ_map, filter_bne]
  exact Multiset.coe_eq_coe.mpr (List.isPerm_iff.mp h1)

theorem exists_vec (w : Fin 4 → ℕ) (hw : IsVert w) : ∃ b, vec b = w := by
  obtain ⟨m, hm, h⟩ := hw
  rw [univ_map, filter_bne, Multiset.coe_eq_coe] at h
  have hmem : ∀ k, w k ∈ 0 :: m := by
    intro k
    by_cases h0 : w k = 0
    · rw [h0]
      exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (h.mem_iff.mp (List.mem_filter.mpr ⟨?_, by simpa using h0⟩))
      fin_cases k <;> simp
  have h1 := patterns_ok m hm _ (hmem 0) _ (hmem 1) _ (hmem 2) _ (hmem 3) (List.isPerm_iff.mpr h)
  obtain ⟨p, hp, h2⟩ := List.any_eq_true.mp h1
  obtain ⟨b, rfl⟩ := exists_pt_eq hp
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  obtain ⟨⟨⟨e0, e1⟩, e2⟩, e3⟩ := h2
  refine ⟨b, funext fun k => ?_⟩
  fin_cases k
  exacts [e0, e1, e2, e3]

/-- Different vertices have different coordinates. -/
theorem vec_injective : Function.Injective vec := by
  intro a b hab
  classical
  have hp : pR a = pR b := by
    funext k
    simp only [pR, hab]
  have key : ∀ c : Fin 116, ∃ t, ∀ b, (Pi.single c (1 : ℝ) : Fin 116 → ℝ) b ≠ 0 → ∃ i, vtx t i = b := by
    intro c
    obtain ⟨t, ht⟩ := exists_row {c} (fun a ha b hb => by
      rw [Finset.mem_singleton] at ha hb
      subst ha
      subst hb
      exact adj_self _)
    refine ⟨t, fun b hb => ht b ?_⟩
    rw [Finset.mem_singleton]
    by_contra hne
    exact hb (Pi.single_eq_of_ne hne 1)
  have hpt : ∀ c, Regular.point pR (Pi.single c (1 : ℝ)) = pR c := by
    intro c
    funext k
    simp [Regular.point, Pi.single_apply]
  have h0 : ∀ c b, (0 : ℝ) ≤ (Pi.single c (1 : ℝ) : Fin 116 → ℝ) b := by
    intro c b
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  obtain ⟨t, ht⟩ := key a
  obtain ⟨t', ht'⟩ := key b
  have h := cert.unique (h0 a) (h0 b) ht ht' (by rw [hpt, hpt, hp])
  by_contra hne
  have h1 := congrFun h a
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
  exact one_ne_zero h1

end SmoothCAT.Sub
