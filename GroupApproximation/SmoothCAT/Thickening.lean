import GroupApproximation.SmoothCAT.ThickeningCircle

/-!
# The thickening of a complex with three colours

`thickeningExists` proves PART 6: a finite complex `K` whose vertices have three colours, different
on each simplex, has a thickening of dimension 4.

The construction. Take a cycle with `4 |A| + 4` vertices for each colour. The join of the three
cycles is a sphere of dimension 5, and `K` lies in it: the vertex `(c, a)` goes to the vertex
`4 a + 1` of the cycle with the colour `c`. The function that is `0, 1, 0, -1` on the vertices
`1, 2, 3, 4` modulo `4` of each cycle vanishes on `K`, and its zero set is a manifold of dimension 4
near `K`. The cells of the zero set belong to the BALANCED sets: the simplices of the join that have
a vertex with the value `1` exactly if they have one with the value `-1`.

* `slice₁`: subdivide the zero set, but not `K`. A linear bijection maps the cone over the link of a
  vertex `v` of `K` to `slab v`: the points `z` of the cone over the link of `v` in the join with
  `∑ u, lam u * z u = 0`.
* `toPlane_inj` and `toPlane_surj`: in the colour of `v` only one of the two neighbours of `v` can
  have a positive weight, and the equation determines it. So `slab v` is the product of the cones
  over the two other cycles, and each of them is a plane.
* `slice₂`: subdivide once more, but not `K`. The simplices that meet `K` and do not lie in `K` are
  the vertices of the thickening.

The three linear bijections together are a linear bijection from the cone over the link in the
thickening to `ℝ⁴`. So its inverse is piecewise linear (`exists_isPLHomeo_of_linear`).
-/

namespace SmoothCAT

namespace Thicken

theorem subset_of_erase {α : Type*} [DecidableEq α] {s t : Finset α} {a : α} (h : a ∈ t)
    (hs : s.erase a ⊆ t.erase a) : s ⊆ t := by
  intro u hu
  by_cases e : u = a
  · rw [e]
    exact h
  · exact Finset.mem_of_mem_erase (hs (Finset.mem_erase.2 ⟨e, hu⟩))

/-! ### The three cycles -/

section Cycles

variable {A : Type} [Fintype A]

/-- Each cycle has `len A + 2 = 4 |A| + 4` vertices. -/
abbrev len (A : Type) [Fintype A] : ℕ := 4 * Fintype.card A + 2

/-- The vertices of one cycle. -/
abbrev Cyc (A : Type) [Fintype A] : Type := Fin (len A + 2)

/-- The vertices of the join of the three cycles. -/
abbrev Tor (A : Type) [Fintype A] : Type := Fin 3 × Cyc A

theorem two_le_len : 2 ≤ len A := Nat.le_add_left 2 _

/-- The number of an element of `A`. -/
noncomputable def num (a : A) : ℕ := (Fintype.equivFin A a).1

theorem num_lt (a : A) : 4 * num a + 4 < len A + 2 + 1 := by
  have h : num a < Fintype.card A := (Fintype.equivFin A a).2
  have hl : len A = 4 * Fintype.card A + 2 := rfl
  omega

theorem num_inj {a b : A} (h : num a = num b) : a = b :=
  (Fintype.equivFin A).injective (Fin.ext h)

/-- The place of `a` on the cycle, and its two neighbours. -/
noncomputable def mark (a : A) : Cyc A := ⟨4 * num a + 1, by have := num_lt a; omega⟩

/-- The neighbour with the value `1`. -/
noncomputable def upper (a : A) : Cyc A := ⟨4 * num a + 2, by have := num_lt a; omega⟩

/-- The neighbour with the value `-1`. -/
noncomputable def lower (a : A) : Cyc A := ⟨4 * num a, by have := num_lt a; omega⟩

theorem mark_val (a : A) : (mark a).1 = 4 * num a + 1 := rfl

theorem upper_val (a : A) : (upper a).1 = 4 * num a + 2 := rfl

theorem lower_val (a : A) : (lower a).1 = 4 * num a := rfl

/-- The inclusion of the vertices of `K`. -/
noncomputable def io (v : Fin 3 × A) : Tor A := (v.1, mark v.2)

theorem io_injective : Function.Injective (io : Fin 3 × A → Tor A) := by
  intro v w h
  have h1 : v.1 = w.1 := congrArg (fun u : Tor A => u.1) h
  have h2 : 4 * num v.2 + 1 = 4 * num w.2 + 1 := congrArg (fun u : Tor A => u.2.1) h
  exact Prod.ext h1 (num_inj (by omega))

theorem io_mod (v : Fin 3 × A) : (io v).2.1 % 4 = 1 := by
  show (4 * num v.2 + 1) % 4 = 1
  omega

/-- The function with the value `1` at the places `2` modulo `4`. -/
noncomputable def up (k : ℕ) : ℝ := if k % 4 = 2 then 1 else 0

/-- The function with the value `1` at the places `0` modulo `4`. -/
noncomputable def dn (k : ℕ) : ℝ := if k % 4 = 0 then 1 else 0

theorem up_nonneg (k : ℕ) : 0 ≤ up k := by
  unfold up
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem dn_nonneg (k : ℕ) : 0 ≤ dn k := by
  unfold dn
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem up_dn (k : ℕ) :
    (k % 4 = 2 ∧ up k = 1 ∧ dn k = 0) ∨ (k % 4 = 0 ∧ up k = 0 ∧ dn k = 1) ∨
      (k % 4 ≠ 2 ∧ k % 4 ≠ 0 ∧ up k = 0 ∧ dn k = 0) := by
  by_cases h : k % 4 = 2
  · exact Or.inl ⟨h, if_pos h, if_neg (by omega)⟩
  · by_cases h' : k % 4 = 0
    · exact Or.inr (Or.inl ⟨h', if_neg h, if_pos h'⟩)
    · exact Or.inr (Or.inr ⟨h, h', if_neg h, if_neg h'⟩)

/-- The function on the vertices whose zero set is the thickening. -/
noncomputable def lam (u : Tor A) : ℝ := up u.2.1 - dn u.2.1

theorem lam_pos_iff {u : Tor A} : 0 < lam u ↔ u.2.1 % 4 = 2 := by
  unfold lam
  rcases up_dn u.2.1 with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, -, h1, h2⟩
  · rw [h1, h2]
    exact iff_of_true (by norm_num) h
  · rw [h1, h2]
    exact iff_of_false (by norm_num) (by omega)
  · rw [h1, h2]
    exact iff_of_false (by norm_num) h

theorem lam_neg_iff {u : Tor A} : lam u < 0 ↔ u.2.1 % 4 = 0 := by
  unfold lam
  rcases up_dn u.2.1 with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨-, h, h1, h2⟩
  · rw [h1, h2]
    exact iff_of_false (by norm_num) (by omega)
  · rw [h1, h2]
    exact iff_of_true (by norm_num) h
  · rw [h1, h2]
    exact iff_of_false (by norm_num) h

theorem lam_io (v : Fin 3 × A) : lam (io v) = 0 := by
  have h := io_mod v
  unfold lam
  rcases up_dn (io v).2.1 with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, -, h1, h2⟩
  · omega
  · omega
  · rw [h1, h2, sub_zero]

/-! ### Balanced sets -/

/-- The balanced sets: each colour lies in one edge, and there is a vertex with the value `1`
exactly if there is one with the value `-1`. -/
structure Balanced (σ : Finset (Tor A)) : Prop where
  edge : ∀ c, ∃ e : Cyc A, ∀ k, (c, k) ∈ σ → InEdge e k
  sign : (∃ u ∈ σ, u.2.1 % 4 = 2) ↔ ∃ u ∈ σ, u.2.1 % 4 = 0

/-- The number of vertices with the value `1`. -/
noncomputable def ups (σ : Finset (Tor A)) : ℝ := ∑ u ∈ σ, up u.2.1

/-- The number of vertices with the value `-1`. -/
noncomputable def dns (σ : Finset (Tor A)) : ℝ := ∑ u ∈ σ, dn u.2.1

theorem ups_nonneg (σ : Finset (Tor A)) : 0 ≤ ups σ := Finset.sum_nonneg fun u _ => up_nonneg u.2.1

theorem dns_nonneg (σ : Finset (Tor A)) : 0 ≤ dns σ := Finset.sum_nonneg fun u _ => dn_nonneg u.2.1

theorem ups_pos {σ : Finset (Tor A)} (h : ∃ u ∈ σ, u.2.1 % 4 = 2) : 0 < ups σ := by
  obtain ⟨u, hu, h⟩ := h
  have h1 : up u.2.1 ≤ ups σ :=
    Finset.single_le_sum (f := fun w : Tor A => up w.2.1) (fun w _ => up_nonneg w.2.1) hu
  have h2 : up u.2.1 = 1 := if_pos h
  linarith

theorem dns_pos {σ : Finset (Tor A)} (h : ∃ u ∈ σ, u.2.1 % 4 = 0) : 0 < dns σ := by
  obtain ⟨u, hu, h⟩ := h
  have h1 : dn u.2.1 ≤ dns σ :=
    Finset.single_le_sum (f := fun w : Tor A => dn w.2.1) (fun w _ => dn_nonneg w.2.1) hu
  have h2 : dn u.2.1 = 1 := if_pos h
  linarith

/-- The weights of the vertices of `σ`. With these weights `∑ u ∈ σ, lam u * wt σ u = 0`. -/
noncomputable def wt (σ : Finset (Tor A)) (u : Tor A) : ℝ :=
  1 - up u.2.1 - dn u.2.1 + dns σ * up u.2.1 + ups σ * dn u.2.1

theorem wt_nonneg (σ : Finset (Tor A)) (u : Tor A) : 0 ≤ wt σ u := by
  have h3 := ups_nonneg σ
  have h4 := dns_nonneg σ
  unfold wt
  rcases up_dn u.2.1 with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, -, h1, h2⟩ <;> rw [h1, h2] <;> linarith

theorem wt_pos {σ : Finset (Tor A)} (h : Balanced σ) {u : Tor A} (hu : u ∈ σ) : 0 < wt σ u := by
  unfold wt
  rcases up_dn u.2.1 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨-, -, h1, h2⟩
  · have h3 := dns_pos (h.sign.1 ⟨u, hu, h0⟩)
    rw [h1, h2]
    linarith
  · have h3 := ups_pos (h.sign.2 ⟨u, hu, h0⟩)
    rw [h1, h2]
    linarith
  · rw [h1, h2]
    linarith

/-- The vector of the balanced set `σ` in the link of `v`. -/
noncomputable def vec₁ (v : Fin 3 × A) (σ : Finset (Tor A)) (u : Tor A) : ℝ :=
  if u ∈ σ.erase (io v) then wt σ u else 0

theorem vec₁_nonneg (v : Fin 3 × A) (σ : Finset (Tor A)) (u : Tor A) : 0 ≤ vec₁ v σ u := by
  unfold vec₁
  split_ifs
  · exact wt_nonneg σ u
  · exact le_rfl

theorem vec₁_io (v : Fin 3 × A) (σ : Finset (Tor A)) : vec₁ v σ (io v) = 0 :=
  if_neg (Finset.notMem_erase (io v) σ)

theorem form_vec₁ (v : Fin 3 × A) (σ : Finset (Tor A)) : form lam (vec₁ v σ) = 0 := by
  have h1 : ∀ u, vec₁ v σ u * lam u =
      if u ∈ σ then dns σ * up u.2.1 - ups σ * dn u.2.1 else 0 := by
    intro u
    by_cases hu : u ∈ σ
    · rw [if_pos hu]
      by_cases hv : u = io v
      · have h2 := io_mod v
        rw [hv, lam_io, mul_zero]
        rcases up_dn (io v).2.1 with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, -, h3, h4⟩
        · omega
        · omega
        · rw [h3, h4]
          ring
      · have h2 : vec₁ v σ u = wt σ u := if_pos (Finset.mem_erase.2 ⟨hv, hu⟩)
        rw [h2]
        unfold wt lam
        rcases up_dn u.2.1 with ⟨-, h3, h4⟩ | ⟨-, h3, h4⟩ | ⟨-, -, h3, h4⟩ <;> rw [h3, h4] <;> ring
    · have h2 : vec₁ v σ u = 0 := if_neg fun h => hu (Finset.mem_of_mem_erase h)
      rw [if_neg hu, h2, zero_mul]
  rw [form_apply, Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  show dns σ * ups σ - ups σ * dns σ = 0
  ring

/-! ### The slab is a product of two planes -/

/-- The points of the cone over the link of `v` in the join of the cycles with `form lam z = 0`. -/
def slab (v : Fin 3 × A) : Set (Tor A → ℝ) :=
  {z | (∀ u, 0 ≤ z u) ∧ z (io v) = 0 ∧
    (∀ c, ∃ e : Cyc A, (∀ k, z (c, k) ≠ 0 → InEdge e k) ∧ (c = v.1 → InEdge e (mark v.2))) ∧
    form lam z = 0}

/-- `lam` on one cycle. -/
noncomputable def sg (k : Cyc A) : ℝ := up k.1 - dn k.1

theorem form_lam (z : Tor A → ℝ) : form lam z = ∑ c, form sg fun k => z (c, k) :=
  Fintype.sum_prod_type fun u : Tor A => z u * lam u

theorem sum_colour (f : Fin 3 → ℝ) : ∀ i : Fin 3, ∑ c, f c = f i + f (i + 1) + f (i + 2)
  | 0 => Fin.sum_univ_three f
  | 1 => by
    rw [Fin.sum_univ_three]
    show f 0 + f 1 + f 2 = f 1 + f 2 + f 0
    ring
  | 2 => by
    rw [Fin.sum_univ_three]
    show f 0 + f 1 + f 2 = f 2 + f 0 + f 1
    ring

theorem colour_cases : ∀ i c : Fin 3, c = i ∨ c = i + 1 ∨ c = i + 2 := by decide

theorem colour_ne : ∀ i : Fin 3, i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 2 ≠ i + 1 := by decide

/-- Only the neighbours lie in an edge with `mark a`. -/
theorem near_mark {a : A} {e k : Cyc A} (h1 : InEdge e (mark a)) (h2 : InEdge e k) :
    k = mark a ∨ k = upper a ∨ k = lower a := by
  have h3 := num_lt a
  have h4 : 4 * num a + 1 = e.1 ∨ 4 * num a + 1 = e.1 + 1 ∨
    e.1 = len A + 1 ∧ 4 * num a + 1 = 0 := h1
  have h5 : k.1 = e.1 ∨ k.1 = e.1 + 1 ∨ e.1 = len A + 1 ∧ k.1 = 0 := h2
  have h6 : k.1 = 4 * num a + 1 ∨ k.1 = 4 * num a + 2 ∨ k.1 = 4 * num a := by omega
  rcases h6 with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

/-- The two neighbours do not lie in one edge. -/
theorem not_both {a : A} {e : Cyc A} (h1 : InEdge e (upper a)) (h2 : InEdge e (lower a)) :
    False := by
  have h3 := num_lt a
  have h4 : 4 * num a + 2 = e.1 ∨ 4 * num a + 2 = e.1 + 1 ∨
    e.1 = len A + 1 ∧ 4 * num a + 2 = 0 := h1
  have h5 : 4 * num a = e.1 ∨ 4 * num a = e.1 + 1 ∨ e.1 = len A + 1 ∧ 4 * num a = 0 := h2
  omega

theorem upper_ne_lower (a : A) : upper a ≠ lower a := by
  intro h
  have h' : 4 * num a + 2 = 4 * num a := congrArg Fin.val h
  omega

theorem form_row {y : Cyc A → ℝ} {a : A} (h : ∀ k, k ≠ upper a → k ≠ lower a → y k = 0) :
    form sg y = y (upper a) - y (lower a) := by
  have h1 : (sg (upper a) : ℝ) = 1 := by
    have e : (upper a).1 % 4 = 2 := by
      rw [upper_val]
      omega
    have e1 : up (upper a).1 = 1 := if_pos e
    have e2 : dn (upper a).1 = 0 := if_neg (by omega)
    unfold sg
    rw [e1, e2, sub_zero]
  have h2 : (sg (lower a) : ℝ) = -1 := by
    have e : (lower a).1 % 4 = 0 := by
      rw [lower_val]
      omega
    have e1 : up (lower a).1 = 0 := if_neg (by omega)
    have e2 : dn (lower a).1 = 1 := if_pos e
    unfold sg
    rw [e1, e2, zero_sub]
  rw [form_apply]
  refine (Fintype.sum_eq_add (upper a) (lower a) (upper_ne_lower a) fun k hk => ?_).trans ?_
  · rw [h k hk.1 hk.2, zero_mul]
  · rw [h1, h2]
    ring

variable {v : Fin 3 × A} {z z' : Tor A → ℝ}

theorem row_mem (hz : z ∈ slab v) (c : Fin 3) : (fun k => z (c, k)) ∈ circleCone (len A) := by
  obtain ⟨e, h, -⟩ := hz.2.2.1 c
  exact ⟨fun k => hz.1 (c, k), e, h⟩

theorem row_eq_zero (hz : z ∈ slab v) (k : Cyc A) (h1 : k ≠ upper v.2) (h2 : k ≠ lower v.2) :
    z (v.1, k) = 0 := by
  by_contra h
  obtain ⟨e, h3, h4⟩ := hz.2.2.1 v.1
  rcases near_mark (h4 rfl) (h3 k h) with h5 | h5 | h5
  · apply h
    rw [h5]
    exact hz.2.1
  · exact h1 h5
  · exact h2 h5

theorem row_zero_or (hz : z ∈ slab v) : z (v.1, upper v.2) = 0 ∨ z (v.1, lower v.2) = 0 := by
  obtain ⟨e, h3, -⟩ := hz.2.2.1 v.1
  by_cases h : z (v.1, upper v.2) = 0
  · exact Or.inl h
  · right
    by_contra h'
    exact not_both (h3 _ h) (h3 _ h')

/-- The equation of the slab gives the difference of the weights of the two neighbours of `v`. -/
theorem row_sub (hz : z ∈ slab v) : z (v.1, upper v.2) - z (v.1, lower v.2) =
    -(form sg fun k => z (v.1 + 1, k)) - form sg fun k => z (v.1 + 2, k) := by
  have h1 : form lam z = 0 := hz.2.2.2
  have h2 : (form sg fun k => z (v.1, k)) = z (v.1, upper v.2) - z (v.1, lower v.2) :=
    form_row (row_eq_zero hz)
  rw [form_lam, sum_colour _ v.1] at h1
  linarith

/-- The restriction of a vector to one cycle. -/
noncomputable def row (c : Fin 3) : (Tor A → ℝ) →ₗ[ℝ] (Cyc A → ℝ) :=
  LinearMap.funLeft ℝ ℝ fun k => (c, k)

/-- The linear map from the slab to `ℝ⁴`: forget the colour of `v`, and map each of the other two
cones to the plane. -/
noncomputable def toPlane (v : Fin 3 × A) : (Tor A → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearMap.pi ![form (wx (len A)) ∘ₗ row (v.1 + 1), form (wy (len A)) ∘ₗ row (v.1 + 1),
    form (wx (len A)) ∘ₗ row (v.1 + 2), form (wy (len A)) ∘ₗ row (v.1 + 2)]

theorem toPlane_inj (hz : z ∈ slab v) (hz' : z' ∈ slab v) (h : toPlane v z = toPlane v z') :
    z = z' := by
  have a0 : form (wx (len A)) (fun k => z (v.1 + 1, k)) =
    form (wx (len A)) fun k => z' (v.1 + 1, k) := congrFun h 0
  have a1 : form (wy (len A)) (fun k => z (v.1 + 1, k)) =
    form (wy (len A)) fun k => z' (v.1 + 1, k) := congrFun h 1
  have a2 : form (wx (len A)) (fun k => z (v.1 + 2, k)) =
    form (wx (len A)) fun k => z' (v.1 + 2, k) := congrFun h 2
  have a3 : form (wy (len A)) (fun k => z (v.1 + 2, k)) =
    form (wy (len A)) fun k => z' (v.1 + 2, k) := congrFun h 3
  have r1 := circle_inj (two_le_len (A := A)) (row_mem hz (v.1 + 1)) (row_mem hz' (v.1 + 1)) a0 a1
  have r2 := circle_inj (two_le_len (A := A)) (row_mem hz (v.1 + 2)) (row_mem hz' (v.1 + 2)) a2 a3
  have h1 := row_sub hz
  have h2 := row_sub hz'
  rw [r1, r2, ← h2] at h1
  have p1 := hz.1 (v.1, upper v.2)
  have p2 := hz.1 (v.1, lower v.2)
  have p3 := hz'.1 (v.1, upper v.2)
  have p4 := hz'.1 (v.1, lower v.2)
  have key : z (v.1, upper v.2) = z' (v.1, upper v.2) ∧
      z (v.1, lower v.2) = z' (v.1, lower v.2) := by
    rcases row_zero_or hz with h3 | h3 <;> rcases row_zero_or hz' with h4 | h4 <;>
      constructor <;> linarith
  funext u
  obtain ⟨c, k⟩ := u
  rcases colour_cases v.1 c with rfl | rfl | rfl
  · by_cases h3 : k = upper v.2
    · rw [h3]
      exact key.1
    · by_cases h4 : k = lower v.2
      · rw [h4]
        exact key.2
      · rw [row_eq_zero hz k h3 h4, row_eq_zero hz' k h3 h4]
  · exact congrFun r1 k
  · exact congrFun r2 k

theorem toPlane_surj (v : Fin 3 × A) (t : Fin 4 → ℝ) : ∃ z ∈ slab v, toPlane v z = t := by
  obtain ⟨y₁, hy₁, a0, a1⟩ := circle_surj (two_le_len (A := A)) (t 0) (t 1)
  obtain ⟨y₂, hy₂, a2, a3⟩ := circle_surj (two_le_len (A := A)) (t 2) (t 3)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = -form sg y₁ - form sg y₂ := ⟨_, rfl⟩
  obtain ⟨n1, n2, n3⟩ := colour_ne v.1
  obtain ⟨z, hz⟩ : ∃ z : Tor A → ℝ, z = fun u => if u.1 = v.1 then
      (if u.2 = upper v.2 then max S 0 else if u.2 = lower v.2 then max (-S) 0 else 0)
    else if u.1 = v.1 + 1 then y₁ u.2 else y₂ u.2 := ⟨_, rfl⟩
  have r0 : ∀ k, z (v.1, k) =
      if k = upper v.2 then max S 0 else if k = lower v.2 then max (-S) 0 else 0 := by
    intro k
    rw [hz]
    exact if_pos (rfl : v.1 = v.1)
  have r1 : ∀ k, z (v.1 + 1, k) = y₁ k := by
    intro k
    rw [hz]
    show (if v.1 + 1 = v.1 then _ else if v.1 + 1 = v.1 + 1 then y₁ k else y₂ k) = y₁ k
    rw [if_neg n1, if_pos rfl]
  have r2 : ∀ k, z (v.1 + 2, k) = y₂ k := by
    intro k
    rw [hz]
    show (if v.1 + 2 = v.1 then _ else if v.1 + 2 = v.1 + 1 then y₁ k else y₂ k) = y₂ k
    rw [if_neg n2, if_neg n3]
  have m1 : mark v.2 ≠ upper v.2 := by
    intro h
    have h' : 4 * num v.2 + 1 = 4 * num v.2 + 2 := congrArg Fin.val h
    omega
  have m2 : mark v.2 ≠ lower v.2 := by
    intro h
    have h' : 4 * num v.2 + 1 = 4 * num v.2 := congrArg Fin.val h
    omega
  have e1 : z (v.1, upper v.2) = max S 0 := by rw [r0, if_pos rfl]
  have e2 : z (v.1, lower v.2) = max (-S) 0 := by
    rw [r0, if_neg (upper_ne_lower v.2).symm, if_pos rfl]
  have e3 : ∀ k, k ≠ upper v.2 → k ≠ lower v.2 → z (v.1, k) = 0 := by
    intro k h1 h2
    rw [r0, if_neg h1, if_neg h2]
  have q1 : (fun k => z (v.1 + 1, k)) = y₁ := funext r1
  have q2 : (fun k => z (v.1 + 2, k)) = y₂ := funext r2
  refine ⟨z, ⟨?_, e3 _ m1 m2, ?_, ?_⟩, ?_⟩
  · rintro ⟨c, k⟩
    rcases colour_cases v.1 c with rfl | rfl | rfl
    · by_cases h1 : k = upper v.2
      · rw [h1, e1]
        exact le_max_right _ _
      · by_cases h2 : k = lower v.2
        · rw [h2, e2]
          exact le_max_right _ _
        · exact (e3 k h1 h2).ge
    · rw [r1]
      exact hy₁.1 k
    · rw [r2]
      exact hy₂.1 k
  · intro c
    rcases colour_cases v.1 c with rfl | rfl | rfl
    · rcases le_total S 0 with hS' | hS'
      · refine ⟨lower v.2, fun k hk => ?_, fun _ => Or.inr (Or.inl rfl)⟩
        by_cases h1 : k = upper v.2
        · rw [h1, e1, max_eq_right hS'] at hk
          exact (hk rfl).elim
        · by_cases h2 : k = lower v.2
          · rw [h2]
            exact Or.inl rfl
          · exact (hk (e3 k h1 h2)).elim
      · refine ⟨mark v.2, fun k hk => ?_, fun _ => Or.inl rfl⟩
        by_cases h1 : k = upper v.2
        · rw [h1]
          exact Or.inr (Or.inl rfl)
        · by_cases h2 : k = lower v.2
          · rw [h2, e2, max_eq_right (by linarith)] at hk
            exact (hk rfl).elim
          · exact (hk (e3 k h1 h2)).elim
    · obtain ⟨e, he⟩ := hy₁.2
      exact ⟨e, fun k hk => he k (by rw [r1] at hk; exact hk), fun h => (n1 h).elim⟩
    · obtain ⟨e, he⟩ := hy₂.2
      exact ⟨e, fun k hk => he k (by rw [r2] at hk; exact hk), fun h => (n2 h).elim⟩
  · have h1 : max S 0 - max (-S) 0 = S := by
      rcases le_total S 0 with hS' | hS'
      · rw [max_eq_right hS', max_eq_left (by linarith)]
        ring
      · rw [max_eq_left hS', max_eq_right (by linarith)]
        ring
    rw [form_lam, sum_colour _ v.1, form_row e3, e1, e2, h1, q1, q2, hS]
    ring
  · have key : ∀ j : Fin 4, toPlane v z j = t j
      | 0 => (congrArg (form (wx (len A))) q1).trans a0
      | 1 => (congrArg (form (wy (len A))) q1).trans a1
      | 2 => (congrArg (form (wx (len A))) q2).trans a2
      | 3 => (congrArg (form (wy (len A))) q2).trans a3
    exact funext key

end Cycles

/-! ### The first subdivision -/

section First

variable {A : Type} [Fintype A] {K : Cx (Fin 3 × A)}

/-- The simplices of `K` are balanced. -/
theorem balanced_image (hK : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w)
    {s : Finset (Fin 3 × A)} (hs : s ∈ K.faces) : Balanced (s.image io) := by
  constructor
  · intro c
    by_cases h : ∃ w ∈ s, w.1 = c
    · obtain ⟨w, hw, hc⟩ := h
      refine ⟨mark w.2, fun k hk => Or.inl ?_⟩
      obtain ⟨w', hw', e⟩ := Finset.mem_image.1 hk
      have h1 : w'.1 = c := congrArg Prod.fst e
      have h2 : mark w'.2 = k := congrArg Prod.snd e
      rw [← h2, hK s hs w' hw' w hw (h1.trans hc.symm)]
    · refine ⟨⟨0, Nat.succ_pos _⟩, fun k hk => ?_⟩
      obtain ⟨w', hw', e⟩ := Finset.mem_image.1 hk
      exact (h ⟨w', hw', congrArg Prod.fst e⟩).elim
  · constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hu
      have := io_mod w
      exfalso
      omega
    · rintro ⟨u, hu, h⟩
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hu
      have := io_mod w
      exfalso
      omega

/-- The new vertices: the balanced sets that are not simplices of `K`. -/
structure IsNew (K : Cx (Fin 3 × A)) (σ : Finset (Tor A)) : Prop where
  balanced : Balanced σ
  new : ∀ s ∈ K.faces, s.image io ≠ σ

/-- The new vertices in the link of `v`. -/
def new₁ (K : Cx (Fin 3 × A)) (v : Fin 3 × A) : Set (Finset (Tor A)) :=
  {σ | IsNew K σ ∧ io v ∈ σ}

theorem vec₁_ne_zero {v : Fin 3 × A} {σ : Finset (Tor A)} (h : Balanced σ) (u : Tor A) :
    vec₁ v σ u ≠ 0 ↔ u ∈ σ.erase (io v) := by
  by_cases hu : u ∈ σ.erase (io v)
  · have e : vec₁ v σ u = wt σ u := if_pos hu
    rw [e]
    exact iff_of_true (wt_pos h (Finset.mem_of_mem_erase hu)).ne' hu
  · exact iff_of_false (fun h' => h' (if_neg hu)) hu

variable [DecidableEq A]

/-- The link of `v` in `K`, with the empty set. -/
def lk (K : Cx (Fin 3 × A)) (v : Fin 3 × A) : Set (Finset (Fin 3 × A)) :=
  {s | v ∉ s ∧ insert v s ∈ K.faces}

omit [Fintype A] in
theorem empty_mem_lk (hK : ∀ v, {v} ∈ K.faces) (v : Fin 3 × A) : ∅ ∈ lk K v := by
  refine ⟨Finset.notMem_empty v, ?_⟩
  rw [insert_empty_eq]
  exact hK v

/-- The cone over the link of `v` in the first subdivision. -/
def cone₁ (K : Cx (Fin 3 × A)) (v : Fin 3 × A) : Set ((Fin 3 × A) ⊕ Finset (Tor A) → ℝ) :=
  chainCone io (lk K v) (new₁ K v) fun σ => σ.erase (io v)

theorem maps₁ (hK : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w) (v : Fin 3 × A)
    {x : (Fin 3 × A) ⊕ Finset (Tor A) → ℝ} (hx : x ∈ cone₁ K v) :
    chainMap io (vec₁ v) x ∈ slab v := by
  have hm := vec₁_nonneg v
  have hb : ∀ σ ∈ new₁ K v, ∀ u, vec₁ v σ u ≠ 0 ↔ u ∈ σ.erase (io v) := fun σ hσ =>
    vec₁_ne_zero hσ.1.balanced
  obtain ⟨s, hs, hsx⟩ := hx.2.1
  refine ⟨chainMap_nonneg hm hx.1, ?_, fun c => ?_, ?_⟩
  · by_contra h
    obtain ⟨w | σ, h1, h2⟩ := (chainMap_ne_zero hm hx.1).1 h
    · have e : w = v := io_injective (col_inl_ne_zero.1 h2)
      rw [e] at h1
      exact hs.1 (hsx v h1)
    · exact h2 (vec₁_io v σ)
  · by_cases h0 : ∃ σ, x (Sum.inr σ) ≠ 0
    · obtain ⟨σ₀, h0⟩ := h0
      obtain ⟨σ, hσ, -, hu⟩ := exists_top hm hb hx h0
      obtain ⟨e, he⟩ := hσ.1.balanced.edge c
      refine ⟨e, fun k hk => he k (Finset.mem_of_mem_erase ((hu _).1 hk)), fun hc => he _ ?_⟩
      rw [hc]
      exact hσ.2
    · obtain ⟨e, he⟩ := (balanced_image hK hs.2).edge c
      refine ⟨e, fun k hk => he k ?_, fun hc => he _ ?_⟩
      · obtain ⟨w | σ, h1, h2⟩ := (chainMap_ne_zero hm hx.1).1 hk
        · rw [← col_inl_ne_zero.1 h2]
          exact Finset.mem_image_of_mem io (Finset.mem_insert_of_mem (hsx w h1))
        · exact (h0 ⟨σ, h1⟩).elim
      · rw [hc]
        exact Finset.mem_image_of_mem io (Finset.mem_insert_self v s)
  · rw [form_chainMap]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases k with w | σ
    · have h : form lam (col io (vec₁ v) (Sum.inl w)) = 0 := by
        rw [form_apply]
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases e : io w = u
        · rw [← e, lam_io, mul_zero]
        · rw [col_inl_of_ne e, zero_mul]
      rw [h, mul_zero]
    · show x (Sum.inr σ) * form lam (vec₁ v σ) = 0
      rw [form_vec₁, mul_zero]

theorem split₁ (v : Fin 3 × A) {z : Tor A → ℝ} (hz : z ∈ slab v) :
    (∃ s ∈ lk K v, ∀ u, z u ≠ 0 → ∃ w ∈ s, io w = u) ∨
      ∃ σ ∈ new₁ K v, ∀ u, z u ≠ 0 ↔ u ∈ σ.erase (io v) := by
  classical
  obtain ⟨σ, hσ⟩ : ∃ σ : Finset (Tor A), ∀ u, u ∈ σ ↔ u = io v ∨ z u ≠ 0 :=
    ⟨insert (io v) (Finset.univ.filter fun u => z u ≠ 0), fun u => by simp⟩
  have hv : io v ∈ σ := (hσ _).2 (Or.inl rfl)
  have hzv : ∀ u, z u ≠ 0 → u ≠ io v := fun u hu e => hu (by rw [e]; exact hz.2.1)
  have hform : ∑ u, z u * lam u = 0 := hz.2.2.2
  have hbal : Balanced σ := by
    refine ⟨fun c => ?_, ?_, ?_⟩
    · obtain ⟨e, h1, h2⟩ := hz.2.2.1 c
      refine ⟨e, fun k hk => ?_⟩
      rcases (hσ _).1 hk with h | h
      · have h3 : c = v.1 := congrArg Prod.fst h
        have h4 : k = mark v.2 := congrArg Prod.snd h
        rw [h4]
        exact h2 h3
      · exact h1 k h
    · rintro ⟨u, hu, h⟩
      have hzu : z u ≠ 0 := by
        rcases (hσ u).1 hu with e | h'
        · have := io_mod v
          rw [e] at h
          exfalso
          omega
        · exact h'
      obtain ⟨u', h1, h2⟩ := exists_neg_of_form_eq_zero hz.1 hform hzu (lam_pos_iff.2 h)
      exact ⟨u', (hσ u').2 (Or.inr h1), lam_neg_iff.1 h2⟩
    · rintro ⟨u, hu, h⟩
      have hzu : z u ≠ 0 := by
        rcases (hσ u).1 hu with e | h'
        · have := io_mod v
          rw [e] at h
          exfalso
          omega
        · exact h'
      have hform' : ∑ u, z u * -lam u = 0 := by
        rw [Finset.sum_congr rfl fun u _ => mul_neg (z u) (lam u), Finset.sum_neg_distrib, hform,
          neg_zero]
      obtain ⟨u', h1, h2⟩ := exists_neg_of_form_eq_zero (w := fun u => -lam u) hz.1 hform' hzu
        (neg_pos.2 (lam_neg_iff.2 h))
      have h3 : -lam u' < 0 := h2
      exact ⟨u', (hσ u').2 (Or.inr h1), lam_pos_iff.1 (by linarith)⟩
  by_cases hs : ∃ s ∈ K.faces, s.image io = σ
  · left
    obtain ⟨s, hs, e⟩ := hs
    have hvs : v ∈ s := by
      rw [← e] at hv
      obtain ⟨w, hw, h⟩ := Finset.mem_image.1 hv
      rw [← io_injective h]
      exact hw
    refine ⟨s.erase v, ⟨Finset.notMem_erase v s, ?_⟩, fun u hu => ?_⟩
    · rw [Finset.insert_erase hvs]
      exact hs
    · have h1 : u ∈ s.image io := by
        rw [e]
        exact (hσ u).2 (Or.inr hu)
      obtain ⟨w, hw, h2⟩ := Finset.mem_image.1 h1
      refine ⟨w, Finset.mem_erase.2 ⟨fun h => hzv u hu ?_, hw⟩, h2⟩
      rw [← h2, h]
  · right
    refine ⟨σ, ⟨⟨hbal, fun s hs' e => hs ⟨s, hs', e⟩⟩, hv⟩, fun u => ?_⟩
    rw [Finset.mem_erase, hσ]
    exact ⟨fun hu => ⟨hzv u hu, Or.inr hu⟩, fun h => h.2.resolve_left h.1⟩

/-- The first subdivision. -/
theorem slice₁ (hK₁ : ∀ v, {v} ∈ K.faces)
    (hK₂ : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w) (v : Fin 3 × A) :
    IsSlice io (lk K v) (new₁ K v) (fun σ => σ.erase (io v)) (vec₁ v) (slab v) where
  io_inj := io_injective
  empty := empty_mem_lk hK₁ v
  m_nonneg := vec₁_nonneg v
  m_ne_zero σ hσ := vec₁_ne_zero hσ.1.balanced
  b_inj σ hσ σ' hσ' e := (Finset.insert_erase hσ.2).symm.trans
    ((congrArg (insert (io v)) e).trans (Finset.insert_erase hσ'.2))
  nonneg z hz := hz.1
  maps x hx := maps₁ hK₂ v hx
  split z hz := split₁ v hz
  disj σ hσ s hs := by
    by_contra h
    have h1 : ∀ u ∈ σ, ∃ w ∈ insert v s, io w = u := by
      intro u hu
      by_cases e : u = io v
      · exact ⟨v, Finset.mem_insert_self v s, e.symm⟩
      · by_contra hc
        exact h ⟨u, Finset.mem_erase.2 ⟨e, hu⟩, fun w hw e' =>
          hc ⟨w, Finset.mem_insert_of_mem hw, e'⟩⟩
    refine hσ.1.new ((insert v s).filter fun w => io w ∈ σ) ?_ ?_
    · exact (K.isRelLowerSet_faces hs.2).2 (Finset.filter_subset _ _)
        ⟨v, Finset.mem_filter.2 ⟨Finset.mem_insert_self v s, hσ.2⟩⟩
    · ext u
      rw [Finset.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact (Finset.mem_filter.1 hw).2
      · intro hu
        obtain ⟨w, hw, rfl⟩ := h1 u hu
        exact ⟨w, Finset.mem_filter.2 ⟨hw, hu⟩, rfl⟩
  sub z hz σ hσ c h0 hle := by
    refine ⟨fun u => sub_nonneg.2 (hle u), ?_, fun c' => ?_, ?_⟩
    · show z (io v) - c * vec₁ v σ (io v) = 0
      rw [hz.2.1, vec₁_io, mul_zero, sub_zero]
    · obtain ⟨e, h1, h2⟩ := hz.2.2.1 c'
      refine ⟨e, fun k hk => h1 k fun h => hk ?_, h2⟩
      have h3 := hle (c', k)
      have h4 := mul_nonneg h0 (vec₁_nonneg v σ (c', k))
      show z (c', k) - c * vec₁ v σ (c', k) = 0
      linarith
    · have e : (fun u => z u - c * vec₁ v σ u) = z - c • vec₁ v σ := rfl
      rw [e, map_sub, map_smul, hz.2.2.2, form_vec₁, smul_zero, sub_zero]

end First

/-! ### The second subdivision -/

section Second

variable {A : Type} [Fintype A]

/-- The simplices of the first subdivision that meet `K` and do not lie in `K`. -/
structure IsMixed (K : Cx (Fin 3 × A)) (τ : Finset ((Fin 3 × A) ⊕ Finset (Tor A))) : Prop where
  left : τ.toLeft ∈ K.faces
  right : ∃ σ, Sum.inr σ ∈ τ
  new : ∀ σ, Sum.inr σ ∈ τ → IsNew K σ
  above : ∀ σ w, Sum.inr σ ∈ τ → Sum.inl w ∈ τ → io w ∈ σ
  chain : ∀ σ σ', Sum.inr σ ∈ τ → Sum.inr σ' ∈ τ → σ ⊆ σ' ∨ σ' ⊆ σ

/-- The vertices of the thickening. -/
abbrev Mixed (K : Cx (Fin 3 × A)) : Type := {τ // IsMixed K τ}

noncomputable instance (K : Cx (Fin 3 × A)) : Fintype (Mixed K) := by
  classical
  exact Subtype.fintype _

/-- The complex of the vertex `w` of `K`: the chains of mixed simplices that contain `w`. -/
def around (K : Cx (Fin 3 × A)) (w : Fin 3 × A) : Cx (Mixed K) where
  faces := {t | t.Nonempty ∧ (∀ i ∈ t, Sum.inl w ∈ i.1) ∧ ∀ i ∈ t, ∀ j ∈ t, i.1 ⊆ j.1 ∨ j.1 ⊆ i.1}
  isRelLowerSet_faces := by
    rintro t ⟨h1, h2, h3⟩
    exact ⟨h1, fun t' ht hn => ⟨hn, fun i hi => h2 i (ht hi), fun i hi j hj =>
      h3 i (ht hi) j (ht hj)⟩⟩

theorem mem_around {K : Cx (Fin 3 × A)} {w : Fin 3 × A} {t : Finset (Mixed K)} :
    t ∈ (around K w).faces ↔
      t.Nonempty ∧ (∀ i ∈ t, Sum.inl w ∈ i.1) ∧ ∀ i ∈ t, ∀ j ∈ t, i.1 ⊆ j.1 ∨ j.1 ⊆ i.1 := Iff.rfl

variable [DecidableEq A] {K : Cx (Fin 3 × A)}

/-- The vector of a mixed simplex in the link of `v`. -/
noncomputable def vec₂ (K : Cx (Fin 3 × A)) (v : Fin 3 × A) (i : Mixed K)
    (u : (Fin 3 × A) ⊕ Finset (Tor A)) : ℝ :=
  if u ∈ i.1.erase (Sum.inl v) then 1 else 0

theorem vec₂_nonneg (v : Fin 3 × A) (i : Mixed K) (u : (Fin 3 × A) ⊕ Finset (Tor A)) :
    0 ≤ vec₂ K v i u := by
  unfold vec₂
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem vec₂_ne_zero (v : Fin 3 × A) (i : Mixed K) (u : (Fin 3 × A) ⊕ Finset (Tor A)) :
    vec₂ K v i u ≠ 0 ↔ u ∈ i.1.erase (Sum.inl v) := by
  by_cases hu : u ∈ i.1.erase (Sum.inl v)
  · have e : vec₂ K v i u = 1 := if_pos hu
    rw [e]
    exact iff_of_true one_ne_zero hu
  · exact iff_of_false (fun h' => h' (if_neg hu)) hu

/-- The mixed simplices that contain `v`. -/
def new₂ (K : Cx (Fin 3 × A)) (v : Fin 3 × A) : Set (Mixed K) := {i | Sum.inl v ∈ i.1}

/-- The cone over the link of `v` in the thickening. -/
def cone₂ (K : Cx (Fin 3 × A)) (v : Fin 3 × A) : Set ((Fin 3 × A) ⊕ Mixed K → ℝ) :=
  chainCone Sum.inl (lk K v) (new₂ K v) fun i => i.1.erase (Sum.inl v)

theorem maps₂ (v : Fin 3 × A) {x : (Fin 3 × A) ⊕ Mixed K → ℝ} (hx : x ∈ cone₂ K v) :
    chainMap Sum.inl (vec₂ K v) x ∈ cone₁ K v := by
  have hm := vec₂_nonneg (K := K) v
  have hb : ∀ i ∈ new₂ K v, ∀ u, vec₂ K v i u ≠ 0 ↔ u ∈ i.1.erase (Sum.inl v) := fun i _ =>
    vec₂_ne_zero v i
  have hn := chainMap_nonneg (io := Sum.inl) hm hx.1
  by_cases h0 : ∃ i, x (Sum.inr i) ≠ 0
  · obtain ⟨i₀, h0⟩ := h0
    obtain ⟨i, hi, -, hu⟩ := exists_top hm hb hx h0
    have hi' : Sum.inl v ∈ i.1 := hi
    have hL : ∀ w, chainMap Sum.inl (vec₂ K v) x (Sum.inl w) ≠ 0 → Sum.inl w ∈ i.1 ∧ w ≠ v := by
      intro w hw
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 ((hu _).1 hw)
      exact ⟨h2, fun e => h1 (congrArg Sum.inl e)⟩
    have hR : ∀ σ, chainMap Sum.inl (vec₂ K v) x (Sum.inr σ) ≠ 0 → Sum.inr σ ∈ i.1 :=
      fun σ hσ => Finset.mem_of_mem_erase ((hu _).1 hσ)
    refine ⟨hn, ⟨i.1.toLeft.erase v, ⟨Finset.notMem_erase _ _, ?_⟩, fun w hw =>
        Finset.mem_erase.2 ⟨(hL w hw).2, Finset.mem_toLeft.2 (hL w hw).1⟩⟩,
      fun σ hσ => ⟨⟨i.2.new σ (hR σ hσ), i.2.above σ v (hR σ hσ) hi'⟩, fun w hw =>
        Finset.mem_erase.2 ⟨fun e => (hL w hw).2 (io_injective e),
          i.2.above σ w (hR σ hσ) (hL w hw).1⟩⟩,
      fun σ σ' hσ hσ' => (i.2.chain σ σ' (hR σ hσ) (hR σ' hσ')).imp
        (Finset.erase_subset_erase _) (Finset.erase_subset_erase _)⟩
    rw [Finset.insert_erase (Finset.mem_toLeft.2 hi')]
    exact i.2.left
  · obtain ⟨s, hs, hsx⟩ := hx.2.1
    have hz : ∀ u, chainMap Sum.inl (vec₂ K v) x u ≠ 0 → ∃ w ∈ s, Sum.inl w = u := by
      intro u hu
      obtain ⟨w | i, h1, h2⟩ := (chainMap_ne_zero hm hx.1).1 hu
      · exact ⟨w, hsx w h1, col_inl_ne_zero.1 h2⟩
      · exact (h0 ⟨i, h1⟩).elim
    have hr : ∀ σ, ¬ chainMap Sum.inl (vec₂ K v) x (Sum.inr σ) ≠ 0 := by
      intro σ h
      obtain ⟨w, -, e⟩ := hz _ h
      exact Sum.inl_ne_inr e
    refine ⟨hn, ⟨s, hs, fun w hw => ?_⟩, fun σ hσ => (hr σ hσ).elim, fun σ _ hσ => (hr σ hσ).elim⟩
    obtain ⟨w', hw', e⟩ := hz _ hw
    rw [← Sum.inl_injective e]
    exact hw'

theorem split₂ (v : Fin 3 × A) {y : (Fin 3 × A) ⊕ Finset (Tor A) → ℝ} (hy : y ∈ cone₁ K v) :
    (∃ s ∈ lk K v, ∀ u, y u ≠ 0 → ∃ w ∈ s, Sum.inl w = u) ∨
      ∃ i ∈ new₂ K v, ∀ u, y u ≠ 0 ↔ u ∈ i.1.erase (Sum.inl v) := by
  classical
  obtain ⟨-, ⟨s, hs, hsy⟩, h1, h2⟩ := hy
  by_cases h0 : ∃ σ, y (Sum.inr σ) ≠ 0
  · right
    obtain ⟨τ, hτ⟩ : ∃ τ : Finset ((Fin 3 × A) ⊕ Finset (Tor A)),
        ∀ u, u ∈ τ ↔ u = Sum.inl v ∨ y u ≠ 0 :=
      ⟨insert (Sum.inl v) (Finset.univ.filter fun u => y u ≠ 0), fun u => by simp⟩
    have hv : Sum.inl v ∈ τ := (hτ _).2 (Or.inl rfl)
    have hr : ∀ σ, Sum.inr σ ∈ τ → y (Sum.inr σ) ≠ 0 := fun σ h =>
      ((hτ _).1 h).resolve_left Sum.inr_ne_inl
    have hl : ∀ w, Sum.inl w ∈ τ → w = v ∨ y (Sum.inl w) ≠ 0 := fun w h =>
      ((hτ _).1 h).imp_left fun e => Sum.inl_injective e
    have hmix : IsMixed K τ := by
      refine ⟨?_, ?_, fun σ h => (h1 σ (hr σ h)).1.1, fun σ w hσ hw => ?_, fun σ σ' hσ hσ' => ?_⟩
      · refine (K.isRelLowerSet_faces hs.2).2 (fun w hw => ?_) ⟨v, Finset.mem_toLeft.2 hv⟩
        rcases hl w (Finset.mem_toLeft.1 hw) with e | h
        · rw [e]
          exact Finset.mem_insert_self v s
        · exact Finset.mem_insert_of_mem (hsy w h)
      · obtain ⟨σ, h⟩ := h0
        exact ⟨σ, (hτ _).2 (Or.inr h)⟩
      · rcases hl w hw with e | h
        · rw [e]
          exact (h1 σ (hr σ hσ)).1.2
        · exact Finset.mem_of_mem_erase ((h1 σ (hr σ hσ)).2 w h)
      · exact (h2 σ σ' (hr σ hσ) (hr σ' hσ')).imp (subset_of_erase (h1 σ' (hr σ' hσ')).1.2)
          (subset_of_erase (h1 σ (hr σ hσ)).1.2)
    refine ⟨⟨τ, hmix⟩, hv, fun u => ?_⟩
    show y u ≠ 0 ↔ u ∈ τ.erase (Sum.inl v)
    rw [Finset.mem_erase, hτ]
    refine ⟨fun hu => ⟨fun e => ?_, Or.inr hu⟩, fun h => h.2.resolve_left h.1⟩
    rw [e] at hu
    exact hs.1 (hsy v hu)
  · left
    refine ⟨s, hs, fun u hu => ?_⟩
    rcases u with w | σ
    · exact ⟨w, hsy w hu, rfl⟩
    · exact (h0 ⟨σ, hu⟩).elim

/-- The second subdivision. -/
theorem slice₂ (hK₁ : ∀ v, {v} ∈ K.faces) (v : Fin 3 × A) :
    IsSlice Sum.inl (lk K v) (new₂ K v) (fun i => i.1.erase (Sum.inl v)) (vec₂ K v)
      (cone₁ K v) where
  io_inj := Sum.inl_injective
  empty := empty_mem_lk hK₁ v
  m_nonneg := vec₂_nonneg v
  m_ne_zero i _ := vec₂_ne_zero v i
  b_inj i hi i' hi' e := by
    have h : Sum.inl v ∈ i.1 := hi
    have h' : Sum.inl v ∈ i'.1 := hi'
    exact Subtype.ext ((Finset.insert_erase h).symm.trans
      ((congrArg (insert (Sum.inl v)) e).trans (Finset.insert_erase h')))
  nonneg y hy := hy.1
  maps x hx := maps₂ v hx
  split y hy := split₂ v hy
  disj i _ s _ := by
    obtain ⟨σ, h⟩ := i.2.right
    exact ⟨Sum.inr σ, Finset.mem_erase.2 ⟨Sum.inr_ne_inl, h⟩, fun w _ => Sum.inl_ne_inr⟩
  sub y hy i _ c h0 hle := by
    refine chainCone_mono hy (fun u => sub_nonneg.2 (hle u)) fun u hu h => hu ?_
    have h3 := hle u
    have h4 := mul_nonneg h0 (vec₂_nonneg v i u)
    show y u - c * vec₂ K v i u = 0
    linarith

/-- The cone over the link of `v` in the thickening is a cone over a complex of chains. -/
theorem cone_eq (hK₁ : ∀ v, {v} ∈ K.faces) (v : Fin 3 × A) :
    (vertexLink K (around K) v).cone = cone₂ K v := by
  classical
  ext x
  constructor
  · rintro ⟨h0, hx | ⟨t, ⟨-, h2, h3, h4⟩, hs⟩⟩
    · have hx' : ∀ k, ¬ x k ≠ 0 := fun k h => h (congrFun hx k)
      exact ⟨h0, ⟨∅, empty_mem_lk hK₁ v, fun w h => (hx' _ h).elim⟩, fun i h => (hx' _ h).elim,
        fun i _ h => (hx' _ h).elim⟩
    · have hl : ∀ w, x (Sum.inl w) ≠ 0 → w ∈ t.toLeft := fun w hw => Finset.mem_toLeft.2 (hs _ hw)
      have hr : ∀ i, x (Sum.inr i) ≠ 0 → i ∈ t.toRight := fun i hi =>
        Finset.mem_toRight.2 (hs _ hi)
      have hX : ∀ i, x (Sum.inr i) ≠ 0 → ∀ w ∈ insert v t.toLeft,
          t.toRight ∈ (around K w).faces := fun i hi => h4 ⟨i, hr i hi⟩
      refine ⟨h0, ⟨t.toLeft, ⟨h2, h3⟩, hl⟩, fun i hi => ⟨?_, fun w hw => ?_⟩, fun i j hi hj => ?_⟩
      · exact (mem_around.1 (hX i hi v (Finset.mem_insert_self _ _))).2.1 i (hr i hi)
      · refine Finset.mem_erase.2 ⟨fun e => h2 ?_, ?_⟩
        · rw [← Sum.inl_injective e]
          exact hl w hw
        · exact (mem_around.1 (hX i hi w (Finset.mem_insert_of_mem (hl w hw)))).2.1 i (hr i hi)
      · exact ((mem_around.1 (hX i hi v (Finset.mem_insert_self _ _))).2.2 i (hr i hi) j
          (hr j hj)).imp (Finset.erase_subset_erase _) (Finset.erase_subset_erase _)
  · rintro ⟨h0, ⟨s, hs, hsx⟩, h1, h2⟩
    refine ⟨h0, ?_⟩
    by_cases hx : x = 0
    · exact Or.inl hx
    obtain ⟨t, ht⟩ : ∃ t : Finset ((Fin 3 × A) ⊕ Mixed K), ∀ u, u ∈ t ↔ x u ≠ 0 :=
      ⟨Finset.univ.filter fun u => x u ≠ 0, fun u => by simp⟩
    have hl : ∀ w ∈ t.toLeft, x (Sum.inl w) ≠ 0 := fun w hw => (ht _).1 (Finset.mem_toLeft.1 hw)
    have hr : ∀ i ∈ t.toRight, x (Sum.inr i) ≠ 0 := fun i hi => (ht _).1 (Finset.mem_toRight.1 hi)
    refine Or.inr ⟨t, ⟨?_, fun h => hs.1 (hsx v (hl v h)), ?_, fun hn w hw => ?_⟩,
      fun u hu => (ht u).2 hu⟩
    · by_contra h
      apply hx
      funext u
      by_contra hu
      exact h ⟨u, (ht u).2 hu⟩
    · exact (K.isRelLowerSet_faces hs.2).2
        (Finset.insert_subset_insert v fun w hw => hsx w (hl w hw)) (Finset.insert_nonempty _ _)
    · refine mem_around.2 ⟨hn, fun i hi => ?_, fun i hi j hj => ?_⟩
      · have h3 := h1 i (hr i hi)
        rcases Finset.mem_insert.1 hw with e | hw
        · rw [e]
          exact h3.1
        · exact Finset.mem_of_mem_erase (h3.2 w (hl w hw))
      · exact (h2 i j (hr i hi) (hr j hj)).imp (subset_of_erase (h1 j (hr j hj)).1)
          (subset_of_erase (h1 i (hr i hi)).1)

end Second

/-! ### The dimension -/

section Dimension

variable {A : Type} [Fintype A]

open Classical in
/-- The dimension of the cell of a balanced set, plus one. -/
noncomputable def rank (σ : Finset (Tor A)) : ℕ :=
  σ.card - if ∃ u ∈ σ, u.2.1 % 4 = 2 then 1 else 0

theorem rank_pos {σ : Finset (Tor A)} (h : ∃ u ∈ σ, u.2.1 % 4 = 2) : rank σ = σ.card - 1 := by
  unfold rank
  rw [if_pos h]

theorem rank_neg {σ : Finset (Tor A)} (h : ¬ ∃ u ∈ σ, u.2.1 % 4 = 2) : rank σ = σ.card := by
  unfold rank
  rw [if_neg h, Nat.sub_zero]

theorem rank_lt {σ σ' : Finset (Tor A)} (hσ : Balanced σ) (hσ' : Balanced σ') (h : σ ⊂ σ') :
    rank σ < rank σ' := by
  have h0 := Finset.card_lt_card h
  by_cases h1 : ∃ u ∈ σ, u.2.1 % 4 = 2
  · obtain ⟨u, hu, hu'⟩ := h1
    have h2 : 0 < σ.card := Finset.card_pos.2 ⟨u, hu⟩
    rw [rank_pos ⟨u, hu, hu'⟩, rank_pos ⟨u, h.1 hu, hu'⟩]
    omega
  · rw [rank_neg h1]
    by_cases h2 : ∃ u ∈ σ', u.2.1 % 4 = 2
    · rw [rank_pos h2]
      obtain ⟨w, hw, hw'⟩ := hσ'.sign.1 h2
      obtain ⟨u, hu, hu'⟩ := h2
      have h3 : w ∉ σ := fun h => h1 (hσ.sign.2 ⟨w, h, hw'⟩)
      have h4 : u ∉ insert w σ := by
        intro h
        rcases Finset.mem_insert.1 h with e | h
        · rw [e] at hu'
          omega
        · exact h1 ⟨u, h, hu'⟩
      have h5 : insert u (insert w σ) ⊆ σ' :=
        Finset.insert_subset hu (Finset.insert_subset hw h.1)
      have h6 := Finset.card_le_card h5
      rw [Finset.card_insert_of_notMem h4, Finset.card_insert_of_notMem h3] at h6
      omega
    · rw [rank_neg h2]
      exact h0

/-- Two vertices of a balanced set with the same colour and the same parity are equal. -/
theorem eq_of_parity {σ : Finset (Tor A)} (hσ : Balanced σ) {u w : Tor A} (hu : u ∈ σ) (hw : w ∈ σ)
    (h1 : u.1 = w.1) (h2 : u.2.1 % 2 = w.2.1 % 2) : u = w := by
  obtain ⟨e, he⟩ := hσ.edge u.1
  have h3 : u.2.1 = e.1 ∨ u.2.1 = e.1 + 1 ∨ e.1 = len A + 1 ∧ u.2.1 = 0 := he u.2 hu
  have h4 : w.2.1 = e.1 ∨ w.2.1 = e.1 + 1 ∨ e.1 = len A + 1 ∧ w.2.1 = 0 :=
    he w.2 (by rw [h1]; exact hw)
  have h5 := u.2.2
  have h6 := w.2.2
  have hl : len A = 4 * Fintype.card A + 2 := rfl
  exact Prod.ext h1 (Fin.ext (by omega))

theorem rank_le {σ : Finset (Tor A)} (hσ : Balanced σ) : rank σ ≤ 5 := by
  by_cases h : ∃ u ∈ σ, u.2.1 % 4 = 2
  · rw [rank_pos h]
    have h1 := Finset.card_le_card_of_injOn (s := σ) (t := Finset.univ)
      (fun u => ((u.1, ⟨u.2.1 % 2, Nat.mod_lt _ two_pos⟩) : Fin 3 × Fin 2))
      (fun u _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun u hu w hw e =>
        eq_of_parity hσ hu hw (congrArg (fun p : Fin 3 × Fin 2 => p.1) e)
          (congrArg (fun p : Fin 3 × Fin 2 => p.2.1) e))
    have h2 : (Finset.univ : Finset (Fin 3 × Fin 2)).card = 6 := by decide
    omega
  · rw [rank_neg h]
    have h' : ¬ ∃ u ∈ σ, u.2.1 % 4 = 0 := fun h' => h (hσ.sign.2 h')
    have h1 := Finset.card_le_card_of_injOn (s := σ) (t := Finset.univ) (fun u => u.1)
      (fun u _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun u hu w hw e => by
        refine eq_of_parity hσ hu hw e ?_
        have k1 : u.2.1 % 4 ≠ 2 := fun k => h ⟨u, hu, k⟩
        have k2 : u.2.1 % 4 ≠ 0 := fun k => h' ⟨u, hu, k⟩
        have k3 : w.2.1 % 4 ≠ 2 := fun k => h ⟨w, hw, k⟩
        have k4 : w.2.1 % 4 ≠ 0 := fun k => h' ⟨w, hw, k⟩
        omega)
    have h2 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    omega

variable {K : Cx (Fin 3 × A)}

/-- The mixed simplices have at most five vertices. -/
theorem card_le_five (hK : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w)
    {τ : Finset ((Fin 3 × A) ⊕ Finset (Tor A))} (hτ : IsMixed K τ) : τ.card ≤ 5 := by
  have hb := balanced_image hK hτ.left
  have h1 : rank (τ.toLeft.image io) = τ.toLeft.card := by
    rw [rank_neg, Finset.card_image_of_injective _ io_injective]
    rintro ⟨u, hu, h⟩
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hu
    have := io_mod w
    omega
  have h2 : ∀ σ ∈ τ.toRight, τ.toLeft.card < rank σ := by
    intro σ hσ
    have hσ' := Finset.mem_toRight.1 hσ
    rw [← h1]
    exact rank_lt hb (hτ.new σ hσ').balanced (Finset.ssubset_iff_subset_ne.2
      ⟨Finset.image_subset_iff.2 fun w hw => hτ.above σ w hσ' (Finset.mem_toLeft.1 hw),
        (hτ.new σ hσ').new _ hτ.left⟩)
  have h3 : ∀ σ ∈ τ.toRight, rank σ ≤ 5 := fun σ hσ =>
    rank_le (hτ.new σ (Finset.mem_toRight.1 hσ)).balanced
  have h4 := Finset.card_le_card_of_injOn (s := τ.toRight) (t := Finset.Ioc τ.toLeft.card 5) rank
    (fun σ hσ => Finset.mem_coe.2 (Finset.mem_Ioc.2 ⟨h2 σ hσ, h3 σ hσ⟩)) (fun σ hσ σ' hσ' e => by
      have k1 := Finset.mem_toRight.1 (Finset.mem_coe.1 hσ)
      have k2 := Finset.mem_toRight.1 (Finset.mem_coe.1 hσ')
      by_contra hne
      rcases hτ.chain σ σ' k1 k2 with h | h
      · have := rank_lt (hτ.new σ k1).balanced (hτ.new σ' k2).balanced
          (Finset.ssubset_iff_subset_ne.2 ⟨h, hne⟩)
        omega
      · have := rank_lt (hτ.new σ' k2).balanced (hτ.new σ k1).balanced
          (Finset.ssubset_iff_subset_ne.2 ⟨h, fun e => hne e.symm⟩)
        omega)
  rw [Nat.card_Ioc] at h4
  obtain ⟨σ, hσ⟩ := hτ.right
  have h5 := h2 σ (Finset.mem_toRight.2 hσ)
  have h6 := h3 σ (Finset.mem_toRight.2 hσ)
  have h7 := Finset.card_toLeft_add_card_toRight (u := τ)
  omega

theorem card_around (hK : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w) {v : Fin 3 × A}
    {t : Finset (Mixed K)} (ht : t ∈ (around K v).faces) : t.card ≤ 4 := by
  obtain ⟨-, h1, h2⟩ := mem_around.1 ht
  have h3 := Finset.card_le_card_of_injOn (s := t) (t := Finset.Icc 2 5) (fun i => i.1.card)
    (fun i hi => by
      refine Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨?_, card_le_five hK i.2⟩)
      obtain ⟨σ, hσ⟩ := i.2.right
      have k1 : 0 < i.1.toLeft.card :=
        Finset.card_pos.2 ⟨v, Finset.mem_toLeft.2 (h1 i (Finset.mem_coe.1 hi))⟩
      have k2 : 0 < i.1.toRight.card := Finset.card_pos.2 ⟨σ, Finset.mem_toRight.2 hσ⟩
      have k3 := Finset.card_toLeft_add_card_toRight (u := i.1)
      show 2 ≤ i.1.card
      omega) (fun i hi j hj e => by
      have e' : i.1.card = j.1.card := e
      rcases h2 i (Finset.mem_coe.1 hi) j (Finset.mem_coe.1 hj) with h | h
      · exact Subtype.ext (Finset.eq_of_subset_of_card_le h e'.ge)
      · exact Subtype.ext (Finset.eq_of_subset_of_card_le h e'.le).symm)
  rw [Nat.card_Icc] at h3
  exact h3

end Dimension

/-! ### The theorem -/

theorem isThickening {A : Type} [Fintype A] [DecidableEq A] {K : Cx (Fin 3 × A)}
    (hK₁ : ∀ v, {v} ∈ K.faces) (hK₂ : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w) :
    IsThickening K (around K) where
  dim _ _ ht := card_around hK₂ ht
  meet s t hs ht h := by
    obtain ⟨i, hi⟩ := ht
    exact (K.isRelLowerSet_faces i.2.left).2 (fun w hw =>
      Finset.mem_toLeft.2 ((mem_around.1 (h w hw)).2.1 i hi)) hs
  full v w t ht h := mem_around.2 ⟨(mem_around.1 ht).1, fun i hi =>
    (mem_around.1 (h i hi)).2.1 i (Finset.mem_singleton_self i), (mem_around.1 ht).2.2⟩
  cover i := by
    obtain ⟨w, hw⟩ := (K.isRelLowerSet_faces i.2.left).1
    refine ⟨w, mem_around.2 ⟨Finset.singleton_nonempty i, fun j hj => ?_, fun j hj k hk => ?_⟩⟩
    · rw [Finset.mem_singleton.1 hj]
      exact Finset.mem_toLeft.1 hw
    · rw [Finset.mem_singleton.1 hj, Finset.mem_singleton.1 hk]
      exact Or.inl (Finset.Subset.refl _)
  sphere v := by
    have s₁ := slice₁ hK₁ hK₂ v
    have s₂ := slice₂ hK₁ v
    have hi : Set.InjOn (toPlane v ∘ₗ chainMap io (vec₁ v) ∘ₗ chainMap Sum.inl (vec₂ K v))
        (vertexLink K (around K) v).cone := by
      rw [cone_eq hK₁ v]
      intro x hx y hy e
      exact s₂.injOn hx hy (s₁.injOn (s₂.maps x hx) (s₂.maps y hy)
        (toPlane_inj (s₁.maps _ (s₂.maps x hx)) (s₁.maps _ (s₂.maps y hy)) e))
    have hs : ∀ t, ∃ x ∈ (vertexLink K (around K) v).cone,
        (toPlane v ∘ₗ chainMap io (vec₁ v) ∘ₗ chainMap Sum.inl (vec₂ K v)) x = t := by
      rw [cone_eq hK₁ v]
      intro t
      obtain ⟨z, hz, ez⟩ := toPlane_surj v t
      obtain ⟨y, hy, ey⟩ := s₁.exists_preimage hz
      obtain ⟨x, hx, ex⟩ := s₂.exists_preimage hy
      refine ⟨x, hx, ?_⟩
      show toPlane v (chainMap io (vec₁ v) (chainMap Sum.inl (vec₂ K v) x)) = t
      rw [ex, ey, ez]
    obtain ⟨g, hg⟩ := exists_isPLHomeo_of_linear hi hs
    exact ⟨_, g, hg⟩

end Thicken

/-- **PART 6.** A finite complex whose vertices have three colours, different on each simplex, has a
thickening. -/
theorem thickeningExists : ThickeningExists := by
  intro A _ _ K hK₁ hK₂
  exact ⟨Thicken.Mixed K, inferInstance, Classical.decEq _, Thicken.around K,
    Thicken.isThickening hK₁ hK₂⟩

end SmoothCAT
