import GroupApproximation.SmoothCAT.FixedPoint
import GroupApproximation.SmoothCAT.AffineLines

/-!
# An explicit finite triangle complex with a large spectral gap

Let `F` be a finite field with `q` elements, `q` odd, and let `Q F` be the set `F³` with the group
law `(t, b, c) (s, d, e) = (t + s, b + d + 2ts, c + e + st² + dt)`. The complex has three copies of
`Q F` as vertices, of the colours `0, 1, 2`. All vertices of different colours are joined by an
edge, and `a, b, c` of the colours `0, 1, 2` span a triangle if `a b c = (u, 2u², u³)` for some `u`.

The link of every vertex is the graph of points and lines of `AffineLines.lean`, so
`ExplicitComplex.hasGap` holds: whenever `2q ≤ c²` and `c < q`, the link is connected and its first
positive eigenvalue is at least `(q - c) / q`. For the field with `11` elements and `c = 5` this is
`6 / 11`.

`ExplicitComplex.exists_constant`: let the oriented edges of the complex over the field with `11`
elements be labelled by elements of a group `Γ`, so that the product around each triangle is `1`.
(Example: let a space contain the complex, let `Γ` be its fundamental group, and choose a path from
the base point to each vertex. The label of the edge from `v` to `w` is the class of the path to `v`,
followed by the edge and by the path to `w` backwards.) If `Γ` acts by isometries on a complete
Hadamard space with Euclidean tangent spaces, then there are points `y v`, one for each vertex, with
`y v = lab v w • y w` for every edge. So the product of the labels along a closed path fixes a point.

This says something only if the product along some closed path is not `1`. For any function `h` from
the vertices to `Γ` the labels `h v * (h w)⁻¹` form a labelling, and for it the points `h v • y₀`
always exist.

If the action is free, these products are therefore `1`, and the labels are `p v * (p w)⁻¹` for some
function `p` on the vertices (`ExplicitComplex.exists_potential`). But the complex has a labelling in
the additive group of `F` that is not of this form (`ExplicitComplex.not_exists_potential`): its
fundamental group is not trivial.
-/

open scoped BigOperators

namespace SmoothCAT

namespace ExplicitComplex

/-- The set `F³`, with the group law below. -/
@[ext] structure Q (F : Type*) where
  t : F
  b : F
  c : F
deriving DecidableEq

section GroupLaw

variable {F : Type*} [Field F]

/-- The coordinates. -/
def coord : Q F ≃ F × F × F where
  toFun x := (x.t, x.b, x.c)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype F] : Fintype (Q F) := Fintype.ofEquiv _ coord.symm

instance : Mul (Q F) :=
  ⟨fun x y => ⟨x.t + y.t, x.b + y.b + 2 * x.t * y.t, x.c + y.c + y.t * x.t ^ 2 + y.b * x.t⟩⟩

instance : One (Q F) := ⟨⟨0, 0, 0⟩⟩

instance : Inv (Q F) := ⟨fun x => ⟨-x.t, -x.b + 2 * x.t ^ 2, -x.c + x.b * x.t - x.t ^ 3⟩⟩

theorem mul_def (x y : Q F) : x * y =
    ⟨x.t + y.t, x.b + y.b + 2 * x.t * y.t, x.c + y.c + y.t * x.t ^ 2 + y.b * x.t⟩ := rfl

theorem one_def : (1 : Q F) = ⟨0, 0, 0⟩ := rfl

theorem inv_def (x : Q F) : x⁻¹ = ⟨-x.t, -x.b + 2 * x.t ^ 2, -x.c + x.b * x.t - x.t ^ 3⟩ := rfl

instance : Group (Q F) := Group.ofLeftAxioms
  (fun x y z => by simp only [mul_def]; ext <;> ring)
  (fun x => by simp only [mul_def, one_def]; ext <;> ring)
  (fun x => by simp only [mul_def, one_def, inv_def]; ext <;> ring)

/-- The elements that define the triangles. -/
def gen (u : F) : Q F := ⟨u, 2 * u ^ 2, u ^ 3⟩

theorem gen_zero : gen (0 : F) = 1 := by
  rw [gen, one_def]
  ext <;> ring

theorem shift_mul_gen (t : F) (y : F × F × F) :
    coord.symm (AffineLines.shift t y) * gen (-t) = coord.symm y := by
  rw [AffineLines.shift_apply]
  simp only [coord, gen, AffineLines.dir, mul_def, Equiv.coe_fn_symm_mk, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ext <;> ring

/-- The spectral gap of the graph of points and lines, in terms of the group: `x` is joined to
`x * gen u`. -/
theorem gap [Fintype F] [DecidableEq F] (h2 : (2 : F) ≠ 0) {c : ℝ} (hc : 0 < c)
    (hc2 : 2 * (Fintype.card F : ℝ) ≤ c ^ 2) (f g : Q F → ℝ) (h : ∑ x, f x + ∑ y, g y = 0) :
    (Fintype.card F - c) * (∑ x, f x ^ 2 + ∑ y, g y ^ 2) ≤
      ∑ x : Q F, ∑ u : F, (f x - g (x * gen u)) ^ 2 := by
  have k := AffineLines.gap h2 hc hc2 (fun p => f (coord.symm p)) (fun p => g (coord.symm p))
    (by rw [Equiv.sum_comp coord.symm f, Equiv.sum_comp coord.symm g]; exact h)
  rw [Equiv.sum_comp coord.symm fun x => f x ^ 2, Equiv.sum_comp coord.symm fun x => g x ^ 2] at k
  refine k.trans_eq ?_
  calc ∑ y : F × F × F, ∑ t : F,
        (f (coord.symm (y + t • AffineLines.dir y.1)) - g (coord.symm y)) ^ 2
      = ∑ t : F, ∑ y : F × F × F,
        (f (coord.symm (y + t • AffineLines.dir y.1)) - g (coord.symm y)) ^ 2 := Finset.sum_comm
    _ = ∑ t : F, ∑ x : Q F, (f x - g (x * gen (-t))) ^ 2 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Equiv.sum_comp ((AffineLines.shift t).trans coord.symm)
          fun x => (f x - g (x * gen (-t))) ^ 2]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Equiv.trans_apply, shift_mul_gen, AffineLines.shift_apply]
    _ = ∑ u : F, ∑ x : Q F, (f x - g (x * gen u)) ^ 2 :=
        Equiv.sum_comp (Equiv.neg F) fun u => ∑ x : Q F, (f x - g (x * gen u)) ^ 2
    _ = ∑ x : Q F, ∑ u : F, (f x - g (x * gen u)) ^ 2 := Finset.sum_comm

end GroupLaw

/-! ### The complex -/

/-- The vertices: a colour and an element of the group. -/
abbrev Vert (F : Type*) := Fin 3 × Q F

/-- The oriented edges: pairs of vertices of different colours. -/
abbrev Edge (F : Type*) := {p : Vert F × Vert F // p.1.1 ≠ p.2.1}

/-- The triangles: `(a, b, u)` stands for the triangle `a, b, (a b)⁻¹ gen u`. -/
abbrev Tri (F : Type*) := Q F × Q F × F

/-- The six orders of the colours: `(k, false)` is `k, k + 1, k + 2`, and `(k, true)` is
`k, k - 1, k - 2`. -/
abbrev Order := Fin 3 × Bool

/-- The colour in position `j`. -/
def col (o : Order) (j : Fin 3) : Fin 3 := if o.2 then o.1 - j else o.1 + j

theorem col_ne : ∀ (o : Order) (i j : Fin 3), i ≠ j → col o i ≠ col o j := by decide

/-- `k, l, m` becomes `l, m, k`. -/
def rotOrder : Order ≃ Order where
  toFun o := (if o.2 then o.1 - 1 else o.1 + 1, o.2)
  invFun o := (if o.2 then o.1 + 1 else o.1 - 1, o.2)
  left_inv := by decide
  right_inv := by decide

/-- `k, l, m` becomes `k, m, l`. -/
def swapOrder : Order ≃ Order where
  toFun o := (o.1, !o.2)
  invFun o := (o.1, !o.2)
  left_inv := by decide
  right_inv := by decide

section Complex

variable {F : Type*} [Field F]

/-- The vertex of the triangle that has the colour `j`. -/
def corner (τ : Tri F) : Fin 3 → Q F := ![τ.1, τ.2.1, (τ.1 * τ.2.1)⁻¹ * gen τ.2.2]

theorem corner_zero (τ : Tri F) : corner τ 0 = τ.1 := rfl

theorem corner_one (τ : Tri F) : corner τ 1 = τ.2.1 := rfl

theorem corner_two (τ : Tri F) : corner τ 2 = (τ.1 * τ.2.1)⁻¹ * gen τ.2.2 := rfl

/-- The vertex of the triangle that has the colour `j`, with its colour. -/
def cvert (τ : Tri F) (j : Fin 3) : Vert F := (j, corner τ j)

/-- The vertex in position `j` of an ordered triangle. -/
def vert (c : Order × Tri F) (j : Fin 3) : Vert F := cvert c.2 (col c.1 j)

/-- Labels of the oriented edges in a group, with product `1` around each triangle. -/
structure Labelling (Γ : Type*) [Group Γ] (F : Type*) [Field F] where
  lab : Vert F → Vert F → Γ
  lab_inv : ∀ v w : Vert F, v.1 ≠ w.1 → lab w v = (lab v w)⁻¹
  lab_mul : ∀ (τ : Tri F) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    lab (cvert τ i) (cvert τ j) * lab (cvert τ j) (cvert τ k) = lab (cvert τ i) (cvert τ k)

variable {Γ : Type*} [Group Γ]

/-- The complex with a labelling, as a `TriangleSystem`. -/
def system (L : Labelling Γ F) : TriangleSystem Γ (Vert F) (Edge F) (Order × Tri F) where
  src a := a.1.1
  tgt a := a.1.2
  el a := L.lab a.1.1 a.1.2
  rev a := ⟨(a.1.2, a.1.1), a.2.symm⟩
  fst c := ⟨(vert c 0, vert c 1), col_ne c.1 0 1 (by decide)⟩
  snd c := ⟨(vert c 0, vert c 2), col_ne c.1 0 2 (by decide)⟩
  thd c := ⟨(vert c 1, vert c 2), col_ne c.1 1 2 (by decide)⟩
  rot := Equiv.prodCongr rotOrder (Equiv.refl _)
  swap := Equiv.prodCongr swapOrder (Equiv.refl _)
  src_rev _ := rfl
  tgt_rev _ := rfl
  el_rev a := L.lab_inv _ _ a.2
  src_snd _ := rfl
  src_thd _ := rfl
  tgt_thd _ := rfl
  el_thd c := eq_inv_mul_iff_mul_eq.2 (L.lab_mul c.2 _ _ _ (col_ne c.1 0 1 (by decide))
    (col_ne c.1 1 2 (by decide)) (col_ne c.1 0 2 (by decide)))
  fst_rot c := by
    have h0 : ∀ o : Order, col (rotOrder o) 0 = col o 1 := by decide
    have h1 : ∀ o : Order, col (rotOrder o) 1 = col o 2 := by decide
    exact Subtype.ext (Prod.ext (congrArg (cvert c.2) (h0 c.1)) (congrArg (cvert c.2) (h1 c.1)))
  fst_rot_rot c := by
    have h0 : ∀ o : Order, col (rotOrder (rotOrder o)) 0 = col o 2 := by decide
    have h1 : ∀ o : Order, col (rotOrder (rotOrder o)) 1 = col o 0 := by decide
    exact Subtype.ext (Prod.ext (congrArg (cvert c.2) (h0 c.1)) (congrArg (cvert c.2) (h1 c.1)))
  fst_swap c := by
    have h0 : ∀ o : Order, col (swapOrder o) 0 = col o 0 := by decide
    have h1 : ∀ o : Order, col (swapOrder o) 1 = col o 2 := by decide
    exact Subtype.ext (Prod.ext (congrArg (cvert c.2) (h0 c.1)) (congrArg (cvert c.2) (h1 c.1)))

/-- Any two vertices of different colours lie in a triangle. -/
theorem exists_corner (v w : Vert F) (h : v.1 ≠ w.1) : ∃ c : Order × Tri F,
    vert c 0 = v ∧ vert c 1 = w := by
  have ho : ∀ i j : Fin 3, i ≠ j → ∃ o : Order, col o 0 = i ∧ col o 1 = j := by decide
  have hc : ∀ i j : Fin 3, i ≠ j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨
      (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by decide
  obtain ⟨i, x⟩ := v
  obtain ⟨j, y⟩ := w
  have hτ : ∃ τ : Tri F, corner τ i = x ∧ corner τ j = y := by
    rcases hc i j h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(x, y, 0), rfl, rfl⟩
    · exact ⟨(y, x, 0), rfl, rfl⟩
    · exact ⟨(x, x⁻¹ * y⁻¹, 0), rfl, by rw [corner_two, gen_zero]; group⟩
    · exact ⟨(y, y⁻¹ * x⁻¹, 0), by rw [corner_two, gen_zero]; group, rfl⟩
    · exact ⟨(y⁻¹ * x⁻¹, x, 0), rfl, by rw [corner_two, gen_zero]; group⟩
    · exact ⟨(x⁻¹ * y⁻¹, y, 0), by rw [corner_two, gen_zero]; group, rfl⟩
  obtain ⟨o, ho0, ho1⟩ := ho i j h
  obtain ⟨τ, h0, h1⟩ := hτ
  refine ⟨(o, τ), ?_, ?_⟩
  · show (col o 0, corner τ (col o 0)) = (i, x)
    rw [ho0, h0]
  · show (col o 1, corner τ (col o 1)) = (j, y)
    rw [ho1, h1]

end Complex

/-! ### The links -/

section Links

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem sum_orders (k : Fin 3) (z : Q F) (G : Vert F → Vert F → ℝ) :
    ∑ c ∈ Finset.univ.filter (fun c : Order × Tri F => vert c 0 = (k, z)),
        G (vert c 1) (vert c 2) =
      ∑ τ ∈ Finset.univ.filter (fun τ : Tri F => corner τ k = z),
        (G (cvert τ (k + 1)) (cvert τ (k - 1)) + G (cvert τ (k - 1)) (cvert τ (k + 1))) := by
  have e1 : ∀ k : Fin 3, k - 0 = k := by decide
  have e2 : ∀ k : Fin 3, k + 0 = k := by decide
  have e3 : ∀ k : Fin 3, k - 2 = k + 1 := by decide
  have e4 : ∀ k : Fin 3, k + 2 = k - 1 := by decide
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
  · rw [Fintype.sum_bool]
    have t0 : vert ((k, true), τ) 0 = (k, corner τ k) := by
      show cvert τ (k - 0) = _
      rw [e1]
      rfl
    have f0 : vert ((k, false), τ) 0 = (k, corner τ k) := by
      show cvert τ (k + 0) = _
      rw [e2]
      rfl
    have t2 : vert ((k, true), τ) 2 = cvert τ (k + 1) := congrArg (cvert τ) (e3 k)
    have f2 : vert ((k, false), τ) 2 = cvert τ (k - 1) := congrArg (cvert τ) (e4 k)
    rw [t0, f0, t2, f2]
    by_cases h : corner τ k = z
    · rw [if_pos (by rw [h]), if_pos (by rw [h]), if_pos h, add_comm]
      rfl
    · have h' : ¬ ((k, corner τ k) : Vert F) = (k, z) := fun e => h (congrArg Prod.snd e)
      rw [if_neg h', if_neg h', if_neg h, add_zero]
  · intro l _ hl
    refine Finset.sum_eq_zero fun ε _ => if_neg fun e => hl ?_
    have e' : col (l, ε) 0 = k := congrArg Prod.fst e
    have c0 : ∀ (l : Fin 3) (ε : Bool), col (l, ε) 0 = l := by decide
    rw [← e', c0]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- The link of each vertex is the graph on two copies of the group, with `x` joined to
`x * gen u`. -/
theorem sum_link (i : Vert F) : ∃ p l : Q F → Vert F, ∀ G : Vert F → Vert F → ℝ,
    ∑ c ∈ Finset.univ.filter (fun c : Order × Tri F => vert c 0 = i), G (vert c 1) (vert c 2) =
      ∑ x : Q F, ∑ u : F, (G (p x) (l (x * gen u)) + G (l (x * gen u)) (p x)) := by
  have hk : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  obtain ⟨k, z⟩ := i
  rcases hk k with rfl | rfl | rfl
  · refine ⟨fun x => (1, z⁻¹ * x⁻¹), fun y => (2, y), fun G => ?_⟩
    rw [sum_orders, ← Fintype.sum_prod_type'
      (f := fun x u => G (1, z⁻¹ * x⁻¹) (2, x * gen u) + G (2, x * gen u) (1, z⁻¹ * x⁻¹))]
    refine Finset.sum_nbij' (fun τ => ((z * τ.2.1)⁻¹, τ.2.2)) (fun r => (z, z⁻¹ * r.1⁻¹, r.2))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) ?_ ?_ ?_
    · rintro ⟨a, b, u⟩ h
      have h1 : a = z := (Finset.mem_filter.1 h).2
      subst h1
      exact Prod.ext rfl (Prod.ext (by show a⁻¹ * (a * b)⁻¹⁻¹ = b; group) rfl)
    · rintro ⟨x, u⟩ _
      exact Prod.ext (by show (z * (z⁻¹ * x⁻¹))⁻¹ = x; group) rfl
    · rintro ⟨a, b, u⟩ h
      have h1 : a = z := (Finset.mem_filter.1 h).2
      subst h1
      have e1 : cvert (a, b, u) (0 + 1) = (1, a⁻¹ * (a * b)⁻¹⁻¹) :=
        Prod.ext rfl (by show b = a⁻¹ * (a * b)⁻¹⁻¹; group)
      have e2 : cvert (a, b, u) (0 - 1) = (2, (a * b)⁻¹ * gen u) := rfl
      rw [e1, e2]
  · refine ⟨fun x => (0, x⁻¹ * z⁻¹), fun y => (2, y), fun G => ?_⟩
    rw [sum_orders, ← Fintype.sum_prod_type'
      (f := fun x u => G (0, x⁻¹ * z⁻¹) (2, x * gen u) + G (2, x * gen u) (0, x⁻¹ * z⁻¹))]
    refine Finset.sum_nbij' (fun τ => ((τ.1 * z)⁻¹, τ.2.2)) (fun r => (r.1⁻¹ * z⁻¹, z, r.2))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) ?_ ?_ ?_
    · rintro ⟨a, b, u⟩ h
      have h1 : b = z := (Finset.mem_filter.1 h).2
      subst h1
      exact Prod.ext (by show (a * b)⁻¹⁻¹ * b⁻¹ = a; group) rfl
    · rintro ⟨x, u⟩ _
      exact Prod.ext (by show (x⁻¹ * z⁻¹ * z)⁻¹ = x; group) rfl
    · rintro ⟨a, b, u⟩ h
      have h1 : b = z := (Finset.mem_filter.1 h).2
      subst h1
      have e1 : cvert (a, b, u) (1 - 1) = (0, (a * b)⁻¹⁻¹ * b⁻¹) :=
        Prod.ext rfl (by show a = (a * b)⁻¹⁻¹ * b⁻¹; group)
      have e2 : cvert (a, b, u) (1 + 1) = (2, (a * b)⁻¹ * gen u) := rfl
      rw [e1, e2, add_comm]
  · refine ⟨fun x => (0, x⁻¹), fun y => (1, y * z⁻¹), fun G => ?_⟩
    rw [sum_orders, ← Fintype.sum_prod_type'
      (f := fun x u => G (0, x⁻¹) (1, x * gen u * z⁻¹) + G (1, x * gen u * z⁻¹) (0, x⁻¹))]
    refine Finset.sum_nbij' (fun τ => (τ.1⁻¹, τ.2.2)) (fun r => (r.1⁻¹, r.1 * gen r.2 * z⁻¹, r.2))
      (fun _ _ => Finset.mem_univ _) (fun r _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      ?_ ?_ ?_
    · show (r.1⁻¹ * (r.1 * gen r.2 * z⁻¹))⁻¹ * gen r.2 = z
      group
    · rintro ⟨a, b, u⟩ h
      have h1 : (a * b)⁻¹ * gen u = z := (Finset.mem_filter.1 h).2
      subst h1
      refine Prod.ext (inv_inv a) (Prod.ext ?_ rfl)
      show a⁻¹ * gen u * ((a * b)⁻¹ * gen u)⁻¹ = b
      group
    · rintro ⟨x, u⟩ _
      exact Prod.ext (inv_inv x) rfl
    · rintro ⟨a, b, u⟩ h
      have h1 : (a * b)⁻¹ * gen u = z := (Finset.mem_filter.1 h).2
      subst h1
      have e1 : cvert (a, b, u) (2 + 1) = (0, a⁻¹⁻¹) :=
        Prod.ext rfl (by show a = a⁻¹⁻¹; group)
      have e2 : cvert (a, b, u) (2 - 1) = (1, a⁻¹ * gen u * ((a * b)⁻¹ * gen u)⁻¹) :=
        Prod.ext rfl (by show b = a⁻¹ * gen u * ((a * b)⁻¹ * gen u)⁻¹; group)
      rw [e1, e2]

variable {Γ : Type*} [Group Γ]

/-- **The spectral gap of the complex.** -/
theorem hasGap (L : Labelling Γ F) (h2 : (2 : F) ≠ 0) {c : ℝ} (hc : 0 < c)
    (hc2 : 2 * (Fintype.card F : ℝ) ≤ c ^ 2) :
    (system L).HasGap ((Fintype.card F - c) / Fintype.card F) := by
  intro i f hf
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Fintype.card F := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; exact Nat.cast_pos.2 Fintype.card_pos
  -- `f` as a function of the end of the edge
  obtain ⟨f', hf'⟩ : ∃ f' : Vert F → ℝ, ∀ (w : Vert F) (h : i.1 ≠ w.1), f ⟨(i, w), h⟩ = f' w :=
    ⟨fun w => if h : i.1 ≠ w.1 then f ⟨(i, w), h⟩ else 0, fun w h => by
      beta_reduce
      rw [dif_pos h]⟩
  have F1 : ∀ c : Order × Tri F, vert c 0 = i → f ((system L).fst c) = f' (vert c 1) := by
    rintro c rfl
    exact hf' _ _
  have F2 : ∀ c : Order × Tri F, vert c 0 = i → f ((system L).snd c) = f' (vert c 2) := by
    rintro c rfl
    exact hf' _ _
  -- sums over the edges at `i`
  have loc : ∀ g : ℝ → ℝ, ∑ a ∈ Finset.univ.filter (fun a => (system L).src a = i),
      (system L).mult a * g (f a) =
      ∑ c ∈ Finset.univ.filter (fun c : Order × Tri F => vert c 0 = i), g (f' (vert c 1)) := by
    intro g
    have s := (system L).sum_mult fun a => if (system L).src a = i then g (f a) else 0
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (s.trans (Finset.sum_congr rfl fun c _ => ?_))
    · rw [mul_ite, mul_zero]
    · show (if vert c 0 = i then g (f ((system L).fst c)) else 0) = _
      split_ifs with h
      · rw [F1 c h]
      · rfl
  obtain ⟨p, l, K⟩ := sum_link i
  have S : ∀ g : ℝ → ℝ, ∑ a ∈ Finset.univ.filter (fun a => (system L).src a = i),
      (system L).mult a * g (f a) = q * (∑ x, g (f' (p x)) + ∑ y, g (f' (l y))) := by
    intro g
    rw [loc g, K fun v _ => g (f' v)]
    have s1 : ∑ x : Q F, ∑ _u : F, g (f' (p x)) = q * ∑ x, g (f' (p x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hq]
    have s2 : ∑ x : Q F, ∑ u : F, g (f' (l (x * gen u))) = q * ∑ y, g (f' (l y)) := by
      have e : ∀ u : F, ∑ x : Q F, g (f' (l (x * gen u))) = ∑ y, g (f' (l y)) := fun u =>
        Equiv.sum_comp (Equiv.mulRight (gen u)) fun y => g (f' (l y))
      rw [Finset.sum_comm, Finset.sum_congr rfl fun u _ => e u, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, hq]
    simp only [Finset.sum_add_distrib]
    rw [s1, s2, mul_add]
  have z : ∑ x, f' (p x) + ∑ y, f' (l y) = 0 := by
    have k := S fun r => r
    rw [hf] at k
    exact (mul_eq_zero.1 k.symm).resolve_left q0.ne'
  have R : ∑ c ∈ Finset.univ.filter (fun c => (system L).src ((system L).fst c) = i),
      (f ((system L).fst c) - f ((system L).snd c)) ^ 2 =
      2 * ∑ x : Q F, ∑ u : F, (f' (p x) - f' (l (x * gen u))) ^ 2 := by
    refine (Finset.sum_congr rfl fun c hc => ?_).trans
      ((K fun v w => (f' v - f' w) ^ 2).trans ?_)
    · have h := (Finset.mem_filter.1 hc).2
      rw [F1 c h, F2 c h]
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => by ring
  have g := gap h2 hc hc2 (fun x => f' (p x)) (fun y => f' (l y)) z
  rw [← hq] at g ⊢
  rw [R, S fun r => r ^ 2]
  have e : (q - c) / q * (q * (∑ x, f' (p x) ^ 2 + ∑ y, f' (l y) ^ 2)) =
      (q - c) * (∑ x, f' (p x) ^ 2 + ∑ y, f' (l y) ^ 2) := by
    rw [← mul_assoc, div_mul_cancel₀ _ q0.ne']
  rw [e]
  linarith

end Links

/-! ### The field with eleven elements -/

instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- Let the edges of the complex over the field with `11` elements be labelled by elements of `Γ`,
with product `1` around each triangle, and let `Γ` act by isometries on a complete Hadamard space
with Euclidean tangent spaces. Then there are points `y v` with `y v = lab v w • y w` for all
edges. -/
theorem exists_constant {Γ Y : Type*} [Group Γ] [MetricSpace Y] [MulAction Γ Y]
    [IsIsometricSMul Γ Y] [CompleteSpace Y] [Nonempty Y] (h : IsHadamard Y)
    (hT : ∀ b : Y, HasEuclideanTangent b) (L : Labelling Γ (ZMod 11)) :
    ∃ y : Vert (ZMod 11) → Y, ∀ v w : Vert (ZMod 11), v.1 ≠ w.1 → y v = L.lab v w • y w := by
  have g := hasGap L (by decide : (2 : ZMod 11) ≠ 0) (c := 5) (by norm_num)
    (by rw [ZMod.card]; norm_num)
  rw [ZMod.card] at g
  obtain ⟨y, hy⟩ := (system L).exists_constant h hT (by norm_num) g fun v => by
    obtain ⟨c, hc, -⟩ := exists_corner v (v.1 + 1, 1) (by
      have : ∀ k : Fin 3, k ≠ k + 1 := by decide
      exact this v.1)
    exact ⟨c, hc⟩
  refine ⟨y, fun v w hvw => ?_⟩
  obtain ⟨c, rfl, rfl⟩ := exists_corner v w hvw
  exact hy c

/-- If moreover no element of `Γ` other than `1` has a fixed point, then the labelling is trivial: it
comes from a function on the vertices. -/
theorem exists_potential {Γ Y : Type*} [Group Γ] [MetricSpace Y] [MulAction Γ Y]
    [IsIsometricSMul Γ Y] [CompleteSpace Y] [Nonempty Y] (h : IsHadamard Y)
    (hT : ∀ b : Y, HasEuclideanTangent b) (hfree : ∀ (g : Γ) (y : Y), g • y = y → g = 1)
    (L : Labelling Γ (ZMod 11)) :
    ∃ p : Vert (ZMod 11) → Γ, ∀ v w : Vert (ZMod 11), v.1 ≠ w.1 → L.lab v w = p v * (p w)⁻¹ := by
  obtain ⟨y, hy⟩ := exists_constant h hT L
  have ex : ∀ v : Vert (ZMod 11), ∃ g : Γ, y v = g • y (0, 1) := by
    intro v
    by_cases h0 : v.1 = 0
    · have h1 : v.1 ≠ ((1, 1) : Vert (ZMod 11)).1 := by
        rw [h0]
        decide
      refine ⟨L.lab v (1, 1) * L.lab (1, 1) (0, 1), ?_⟩
      rw [mul_smul, ← hy (1, 1) (0, 1) (by decide), ← hy v (1, 1) h1]
    · exact ⟨L.lab v (0, 1), hy v (0, 1) h0⟩
  choose p hp using ex
  refine ⟨p, fun v w hvw => ?_⟩
  have e : ((p v)⁻¹ * (L.lab v w * p w)) • y (0, 1) = y (0, 1) := by
    rw [mul_smul, mul_smul, ← hp w, ← hy v w hvw, hp v, inv_smul_smul]
  exact eq_mul_inv_of_mul_eq (inv_mul_eq_one.1 (hfree _ _ e)).symm

/-! ### A labelling that does not come from a function on the vertices -/

section Nontrivial

variable {F : Type*} [Field F]

/-- The number `2t² - b`. -/
def beta (x : Q F) : F := 2 * x.t ^ 2 - x.b

/-- The coefficient of `beta` at the vertex of colour `i` of an edge with the colours `i` and `j`. -/
def coeff (F : Type*) [Field F] (i j : Fin 3) : F :=
  if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then 1 else 0

/-- The labels, up to sign. -/
def form (v w : Vert F) : F :=
  2 * v.2.t * w.2.t + coeff F v.1 w.1 * beta v.2 + coeff F w.1 v.1 * beta w.2

/-- The sign: `1` in the direction `0, 1, 2, 0`. -/
def sgn (F : Type*) [Field F] (i j : Fin 3) : F := if j = i + 1 then 1 else -1

theorem form_comm (v w : Vert F) : form v w = form w v := by
  unfold form
  ring

theorem form_triangle (τ : Tri F) : form (cvert τ 0) (cvert τ 1) + form (cvert τ 1) (cvert τ 2) +
    form (cvert τ 2) (cvert τ 0) = 0 := by
  have c01 : coeff F 0 1 = 0 := if_neg (by decide)
  have c10 : coeff F 1 0 = 0 := if_neg (by decide)
  have c12 : coeff F 1 2 = 1 := if_pos (by decide)
  have c21 : coeff F 2 1 = 1 := if_pos (by decide)
  have c20 : coeff F 2 0 = 0 := if_neg (by decide)
  have c02 : coeff F 0 2 = 1 := if_pos (by decide)
  simp only [form, cvert, corner_zero, corner_one, corner_two, c01, c10, c12, c21, c20, c02, beta,
    gen, mul_def, inv_def]
  ring

/-- A labelling in the additive group of `F`. -/
def additiveLabelling (F : Type*) [Field F] : Labelling (Multiplicative F) F where
  lab v w := Multiplicative.ofAdd (sgn F v.1 w.1 * form v w)
  lab_inv v w h := by
    have s : ∀ i j : Fin 3, i ≠ j → (j = i + 1 ∧ i ≠ j + 1) ∨ (j ≠ i + 1 ∧ i = j + 1) := by decide
    rw [← ofAdd_neg, form_comm w v]
    refine congrArg Multiplicative.ofAdd ?_
    rcases s _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [sgn, sgn, if_pos h1, if_neg h2]
      ring
    · rw [sgn, sgn, if_neg h1, if_pos h2]
      ring
  lab_mul τ i j k hij hjk hik := by
    have cases : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
        (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) ∨
        (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by decide
    have s01 : sgn F 0 1 = 1 := if_pos (by decide)
    have s12 : sgn F 1 2 = 1 := if_pos (by decide)
    have s20 : sgn F 2 0 = 1 := if_pos (by decide)
    have s10 : sgn F 1 0 = -1 := if_neg (by decide)
    have s21 : sgn F 2 1 = -1 := if_neg (by decide)
    have s02 : sgn F 0 2 = -1 := if_neg (by decide)
    have n : ∀ j, (cvert τ j).1 = j := fun _ => rfl
    have a := form_comm (cvert τ 1) (cvert τ 0)
    have b := form_comm (cvert τ 2) (cvert τ 1)
    have c := form_comm (cvert τ 0) (cvert τ 2)
    have t := form_triangle τ
    rw [← ofAdd_add]
    refine congrArg Multiplicative.ofAdd ?_
    rw [n, n, n]
    rcases cases i j k hij hjk hik with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [s01, s12, s02, c]
      linear_combination t
    · rw [s12, s20, s10, a]
      linear_combination t
    · rw [s20, s01, s21, b]
      linear_combination t
    · rw [s02, s21, s01, b, c]
      linear_combination -t
    · rw [s10, s02, s12, a, c]
      linear_combination -t
    · rw [s21, s10, s20, a, b]
      linear_combination -t

/-- **The fundamental group of the complex is not trivial**: this labelling does not come from a
function on the vertices. -/
theorem not_exists_potential (h2 : (2 : F) ≠ 0) : ¬ ∃ p : Vert F → Multiplicative F,
    ∀ v w : Vert F, v.1 ≠ w.1 → (additiveLabelling F).lab v w = p v * (p w)⁻¹ := by
  rintro ⟨p, hp⟩
  have c01 : coeff F 0 1 = 0 := if_neg (by decide)
  have c10 : coeff F 1 0 = 0 := if_neg (by decide)
  have s01 : sgn F 0 1 = 1 := if_pos (by decide)
  have e : ∀ x y : Q F, 2 * x.t * y.t = (p (0, x)).toAdd - (p (1, y)).toAdd := by
    intro x y
    have k := congrArg Multiplicative.toAdd (hp (0, x) (1, y) (show (0 : Fin 3) ≠ 1 by decide))
    have k' : sgn F 0 1 * (2 * x.t * y.t + coeff F 0 1 * beta x + coeff F 1 0 * beta y) =
        (p (0, x)).toAdd - (p (1, y)).toAdd := by
      rw [sub_eq_add_neg]
      exact k
    rw [s01, c01, c10] at k'
    linear_combination k'
  have e11 : (2 : F) * 1 * 1 = _ := e ⟨1, 0, 0⟩ ⟨1, 0, 0⟩
  have e10 : (2 : F) * 1 * 0 = _ := e ⟨1, 0, 0⟩ ⟨0, 0, 0⟩
  have e01 : (2 : F) * 0 * 1 = _ := e ⟨0, 0, 0⟩ ⟨1, 0, 0⟩
  have e00 : (2 : F) * 0 * 0 = _ := e ⟨0, 0, 0⟩ ⟨0, 0, 0⟩
  apply h2
  linear_combination e11 - e10 - e01 + e00

end Nontrivial

end ExplicitComplex

end SmoothCAT
