import GroupApproximation.SmoothCAT.Parts

/-!
# The explicit complex: no short cycles in the links, and connectedness

* `explicitGirth`: every cycle in the link of a vertex has at least 7 edges. The link is the graph of
  points and lines of an affine space of dimension 3 in which the line `y` has the direction
  `(1, 2T, T²)` with `T = y.t`. Two points lie on at most one line, and there are no triangles,
  because directions with three different parameters `T` are linearly independent.
* `explicitConnected`: the realization is connected.
-/

namespace SmoothCAT

/-! ### Graphs of points and lines -/

/-- Let the edges of `G` join points `x` (`side x = true`) to lines `y` (`side y = false`), where `I x y`
means incidence. If two points lie on at most one line and there are no triangles, then every cycle
has at least 7 edges. -/
theorem seven_le_egirth {V : Type*} {G : SimpleGraph V} (side : V → Bool) (I : V → V → Prop)
    (h1 : ∀ w w', G.Adj w w' → side w = true → side w' = false ∧ I w w')
    (h2 : ∀ w w', G.Adj w w' → side w = false → side w' = true)
    (h4 : ∀ x x' y y', I x y → I x' y → I x y' → I x' y' → x = x' ∨ y = y')
    (h6 : ∀ x₁ x₂ x₃ y₁ y₂ y₃, I x₁ y₁ → I x₂ y₁ → I x₂ y₂ → I x₃ y₂ → I x₃ y₃ → I x₁ y₃ →
      y₁ = y₂ ∨ y₂ = y₃ ∨ x₂ = x₃) : 7 ≤ G.egirth := by
  have h3 : ∀ w w', G.Adj w w' → side w = false → side w' = true ∧ I w' w := fun w w' a s =>
    ⟨h2 w w' a s, (h1 w' w a.symm (h2 w w' a s)).2⟩
  have flip : ∀ w w', G.Adj w w' → side w' = !side w := by
    intro w w' a
    cases hs : side w
    · exact h2 w w' a hs
    · exact (h1 w w' a hs).1
  simp only [SimpleGraph.egirth, le_iInf_iff]
  intro a w hw
  by_contra hlt
  have hlt' : w.length < 7 := by exact_mod_cast not_le.1 hlt
  clear hlt
  have nd := hw.support_nodup
  have tl := hw.three_le_length
  clear hw
  cases w with
  | nil => simp at tl
  | cons e1 w => cases w with
    | nil => simp at tl
    | cons e2 w => cases w with
      | nil => simp at tl
      | cons e3 w => cases w with
        | nil =>
          have s1 := flip _ _ e1
          have s2 := flip _ _ e2
          have s3 := flip _ _ e3
          simp [s1, s2] at s3
        | cons e4 w => cases w with
          | nil =>
            cases hs : side a
            · obtain ⟨s1, i1⟩ := h3 _ _ e1 hs
              obtain ⟨s2, i2⟩ := h1 _ _ e2 s1
              obtain ⟨s3, i3⟩ := h3 _ _ e3 s2
              obtain ⟨-, i4⟩ := h1 _ _ e4 s3
              rcases h4 _ _ _ _ i1 i4 i2 i3 with rfl | rfl <;> simp at nd
            · obtain ⟨s1, i1⟩ := h1 _ _ e1 hs
              obtain ⟨s2, i2⟩ := h3 _ _ e2 s1
              obtain ⟨s3, i3⟩ := h1 _ _ e3 s2
              obtain ⟨-, i4⟩ := h3 _ _ e4 s3
              rcases h4 _ _ _ _ i1 i2 i4 i3 with rfl | rfl <;> simp at nd
          | cons e5 w => cases w with
            | nil =>
              have s1 := flip _ _ e1
              have s2 := flip _ _ e2
              have s3 := flip _ _ e3
              have s4 := flip _ _ e4
              have s5 := flip _ _ e5
              simp [s1, s2, s3, s4] at s5
            | cons e6 w => cases w with
              | nil =>
                cases hs : side a
                · obtain ⟨s1, i1⟩ := h3 _ _ e1 hs
                  obtain ⟨s2, i2⟩ := h1 _ _ e2 s1
                  obtain ⟨s3, i3⟩ := h3 _ _ e3 s2
                  obtain ⟨s4, i4⟩ := h1 _ _ e4 s3
                  obtain ⟨s5, i5⟩ := h3 _ _ e5 s4
                  obtain ⟨-, i6⟩ := h1 _ _ e6 s5
                  rcases h6 _ _ _ _ _ _ i2 i3 i4 i5 i6 i1 with rfl | rfl | rfl <;> simp at nd
                · obtain ⟨s1, i1⟩ := h1 _ _ e1 hs
                  obtain ⟨s2, i2⟩ := h3 _ _ e2 s1
                  obtain ⟨s3, i3⟩ := h1 _ _ e3 s2
                  obtain ⟨s4, i4⟩ := h3 _ _ e4 s3
                  obtain ⟨s5, i5⟩ := h1 _ _ e5 s4
                  obtain ⟨-, i6⟩ := h3 _ _ e6 s5
                  rcases h6 _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 with rfl | rfl | rfl <;> simp at nd
              | cons e7 w =>
                simp only [SimpleGraph.Walk.length_cons] at hlt'
                omega

namespace ExplicitComplex

/-! ### Incidence of points and lines -/

section Incidence

variable {F : Type*} [Field F]

/-- The point `x` lies on the line `y`. -/
def Inc (x y : Q F) : Prop := ∃ u, y = x * gen u

theorem Inc.coords {x y : Q F} (h : Inc x y) :
    x.b = y.b - 2 * (y.t - x.t) * y.t ∧ x.c = y.c - (y.t - x.t) * y.t ^ 2 := by
  obtain ⟨u, rfl⟩ := h
  simp only [mul_def, gen]
  constructor <;> ring

/-- A line has at most one point with a given first coordinate. -/
theorem Inc.point_ext {x x' y : Q F} (h : Inc x y) (h' : Inc x' y) (e : x.t = x'.t) : x = x' := by
  obtain ⟨b, c⟩ := h.coords
  obtain ⟨b', c'⟩ := h'.coords
  ext
  · exact e
  · rw [b, b', e]
  · rw [c, c', e]

/-- Through a point there is at most one line with a given direction. -/
theorem Inc.line_ext {x y y' : Q F} (h : Inc x y) (h' : Inc x y') (e : y.t = y'.t) : y = y' := by
  obtain ⟨b, c⟩ := h.coords
  obtain ⟨b', c'⟩ := h'.coords
  ext
  · exact e
  · rw [← e] at b'
    linear_combination b' - b
  · rw [← e] at c'
    linear_combination c' - c

theorem inc_square (h2 : (2 : F) ≠ 0) {x x' y y' : Q F} (h1 : Inc x y) (h3 : Inc x' y)
    (h4 : Inc x y') (h5 : Inc x' y') : x = x' ∨ y = y' := by
  have k : 2 * ((x.t - x'.t) * (y.t - y'.t)) = 0 := by
    linear_combination -h1.coords.1 + h3.coords.1 + h4.coords.1 - h5.coords.1
  rcases mul_eq_zero.1 ((mul_eq_zero.1 k).resolve_left h2) with e | e
  · exact Or.inl (h1.point_ext h3 (sub_eq_zero.1 e))
  · exact Or.inr (h1.line_ext h4 (sub_eq_zero.1 e))

theorem inc_hexagon (h2 : (2 : F) ≠ 0) {x₁ x₂ x₃ y₁ y₂ y₃ : Q F} (a1 : Inc x₁ y₁) (a2 : Inc x₂ y₁)
    (b2 : Inc x₂ y₂) (b3 : Inc x₃ y₂) (c3 : Inc x₃ y₃) (c1 : Inc x₁ y₃) :
    y₁ = y₂ ∨ y₂ = y₃ ∨ x₂ = x₃ := by
  -- the sides of the triangle, as multiples of the three directions, have the sum zero
  have k1 : 2 * ((x₁.t - x₂.t) * y₁.t + (x₂.t - x₃.t) * y₂.t + (x₃.t - x₁.t) * y₃.t) = 0 := by
    linear_combination -a1.coords.1 + a2.coords.1 - b2.coords.1 + b3.coords.1 - c3.coords.1 +
      c1.coords.1
  have k1' := (mul_eq_zero.1 k1).resolve_left h2
  have k2 : (x₁.t - x₂.t) * y₁.t ^ 2 + (x₂.t - x₃.t) * y₂.t ^ 2 + (x₃.t - x₁.t) * y₃.t ^ 2 = 0 := by
    linear_combination -a1.coords.2 + a2.coords.2 - b2.coords.2 + b3.coords.2 - c3.coords.2 +
      c1.coords.2
  have k : (x₂.t - x₃.t) * ((y₂.t - y₃.t) * (y₂.t - y₁.t)) = 0 := by
    linear_combination k2 - (y₁.t + y₃.t) * k1'
  rcases mul_eq_zero.1 k with e | e
  · exact Or.inr (Or.inr (b2.point_ext b3 (sub_eq_zero.1 e)))
  · rcases mul_eq_zero.1 e with e | e
    · exact Or.inr (Or.inl (b3.line_ext c3 (sub_eq_zero.1 e)))
    · exact Or.inl (a2.line_ext b2 (sub_eq_zero.1 e).symm)

/-- The three corners of a triangle. -/
theorem corner_mul (τ : Tri F) : corner τ 0 * corner τ 1 * corner τ 2 = gen τ.2.2 := by
  rw [corner_zero, corner_one, corner_two, mul_inv_cancel_left]

/-- The link of a vertex as a graph of points and lines. The colours of the points are `i`, those of
the lines are `j`. -/
theorem exists_incidence (v : Vert F) : ∃ (i j : Fin 3) (P L : Q F → Q F), i ≠ v.1 ∧ j ≠ v.1 ∧
    i ≠ j ∧ Function.Injective P ∧ Function.Injective L ∧
    ∀ τ : Tri F, v = cvert τ v.1 → Inc (P (corner τ i)) (L (corner τ j)) := by
  have hk : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  obtain ⟨k, z⟩ := v
  rcases hk k with rfl | rfl | rfl
  · refine ⟨1, 2, fun b => (z * b)⁻¹, fun c => c, (by decide : (1 : Fin 3) ≠ 0),
      (by decide : (2 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2),
      fun b b' e => mul_left_cancel (inv_injective e), fun _ _ e => e, fun τ h => ⟨τ.2.2, ?_⟩⟩
    have hz : z = corner τ 0 := congrArg Prod.snd h
    show corner τ 2 = (z * corner τ 1)⁻¹ * gen τ.2.2
    rw [hz, ← corner_mul τ]
    group
  · refine ⟨0, 2, fun a => (a * z)⁻¹, fun c => c, (by decide : (0 : Fin 3) ≠ 1),
      (by decide : (2 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2),
      fun a a' e => mul_right_cancel (inv_injective e), fun _ _ e => e, fun τ h => ⟨τ.2.2, ?_⟩⟩
    have hz : z = corner τ 1 := congrArg Prod.snd h
    show corner τ 2 = (corner τ 0 * z)⁻¹ * gen τ.2.2
    rw [hz, ← corner_mul τ]
    group
  · refine ⟨0, 1, fun a => a⁻¹, fun b => b * z, (by decide : (0 : Fin 3) ≠ 2),
      (by decide : (1 : Fin 3) ≠ 2), (by decide : (0 : Fin 3) ≠ 1),
      fun a a' e => inv_injective e, fun b b' e => mul_right_cancel e, fun τ h => ⟨τ.2.2, ?_⟩⟩
    have hz : z = corner τ 2 := congrArg Prod.snd h
    show corner τ 1 * z = (corner τ 0)⁻¹ * gen τ.2.2
    rw [hz, ← corner_mul τ]
    group

end Incidence

/-- Every cycle in the link of a vertex has at least 7 edges. -/
theorem girth {F : Type*} [Field F] [DecidableEq F] (h2 : (2 : F) ≠ 0) (v : Vert F) :
    7 ≤ (linkGraph (complex F) v).egirth := by
  obtain ⟨i, j, P, L, hi, hj, hij, hP, hL, H⟩ := exists_incidence v
  have three : ∀ a b c d : Fin 3, b ≠ a → c ≠ a → b ≠ c → d ≠ a → d = b ∨ d = c := by decide
  -- an edge of the link comes from a triangle
  have key : ∀ w w' : Vert F, (linkGraph (complex F) v).Adj w w' →
      ∃ τ : Tri F, v = cvert τ v.1 ∧ w = cvert τ w.1 ∧ w' = cvert τ w'.1 ∧ w.1 ≠ v.1 ∧
        w'.1 ≠ v.1 ∧ w.1 ≠ w'.1 := by
    have base : ∀ w w' : Vert F, w ≠ w' → v ≠ w → v ≠ w' → {v, w, w'} ∈ (complex F).faces →
        ∃ τ : Tri F, v = cvert τ v.1 ∧ w = cvert τ w.1 ∧ w' = cvert τ w'.1 ∧ w.1 ≠ v.1 ∧
          w'.1 ≠ v.1 ∧ w.1 ≠ w'.1 := by
      rintro w w' n n1 n2 ⟨-, τ, hτ⟩
      obtain ⟨a, ha⟩ := hτ v (by simp)
      obtain ⟨b, hb⟩ := hτ w (by simp)
      obtain ⟨c, hc⟩ := hτ w' (by simp)
      have ha' : v.1 = a := congrArg Prod.fst ha
      have hb' : w.1 = b := congrArg Prod.fst hb
      have hc' : w'.1 = c := congrArg Prod.fst hc
      refine ⟨τ, by rw [ha']; exact ha, by rw [hb']; exact hb, by rw [hc']; exact hc, ?_, ?_, ?_⟩
      · intro e
        exact n1 (by rw [ha, hb, ← ha', ← hb', e])
      · intro e
        exact n2 (by rw [ha, hc, ← ha', ← hc', e])
      · intro e
        exact n (by rw [hb, hc, ← hb', ← hc', e])
    intro w w' h
    obtain ⟨n, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
    · exact base w w' n h.1 h.2.1 h.2.2
    · obtain ⟨τ, t1, t2, t3, t4, t5, t6⟩ := base w' w n.symm h.1 h.2.1 h.2.2
      exact ⟨τ, t1, t3, t2, t5, t4, t6.symm⟩
  refine seven_le_egirth (fun w => decide (w.1 = i))
    (fun w w' => w.1 = i ∧ w'.1 = j ∧ Inc (P w.2) (L w'.2)) ?_ ?_ ?_ ?_
  · intro w w' h hw
    have hw' : w.1 = i := of_decide_eq_true hw
    obtain ⟨τ, t1, t2, t3, t4, t5, t6⟩ := key w w' h
    have e : w'.1 = j := (three _ i j _ hi hj hij t5).resolve_left fun e => t6 (hw'.trans e.symm)
    refine ⟨decide_eq_false fun e' => hij (e'.symm.trans e), hw', e, ?_⟩
    have k := H τ t1
    have q1 : w.2 = corner τ i := by
      rw [← hw']
      exact congrArg Prod.snd t2
    have q2 : w'.2 = corner τ j := by
      rw [← e]
      exact congrArg Prod.snd t3
    rw [q1, q2]
    exact k
  · intro w w' h hw
    have hw' : w.1 ≠ i := of_decide_eq_false hw
    obtain ⟨τ, t1, t2, t3, t4, t5, t6⟩ := key w w' h
    have e : w.1 = j := (three _ i j _ hi hj hij t4).resolve_left hw'
    exact decide_eq_true ((three _ i j _ hi hj hij t5).resolve_right fun e' => t6 (e.trans e'.symm))
  · rintro x x' y y' ⟨a1, b1, c1⟩ ⟨a2, -, c2⟩ ⟨-, b3, c3⟩ ⟨-, -, c4⟩
    rcases inc_square h2 c1 c2 c3 c4 with e | e
    · exact Or.inl (Prod.ext (a1.trans a2.symm) (hP e))
    · exact Or.inr (Prod.ext (b1.trans b3.symm) (hL e))
  · rintro x₁ x₂ x₃ y₁ y₂ y₃ ⟨-, b1, c1⟩ ⟨a2, -, c2⟩ ⟨-, b3, c3⟩ ⟨a4, -, c4⟩ ⟨-, b5, c5⟩ ⟨-, -, c6⟩
    rcases inc_hexagon h2 c1 c2 c3 c4 c5 c6 with e | e | e
    · exact Or.inl (Prod.ext (b1.trans b3.symm) (hL e))
    · exact Or.inr (Or.inl (Prod.ext (b3.trans b5.symm) (hL e)))
    · exact Or.inr (Or.inr (Prod.ext (a2.trans a4.symm) (hP e)))

end ExplicitComplex

/-- PART 9b. -/
theorem explicitGirth : ExplicitGirth := fun v =>
  ExplicitComplex.girth (by decide : (2 : ZMod 11) ≠ 0) v

/-! ### Connectedness -/

/-- The simplex with the vertices `s`. -/
def simplexOn {V : Type*} [Fintype V] (s : Finset V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∀ v, x v ≠ 0 → v ∈ s}

theorem convex_simplexOn {V : Type*} [Fintype V] (s : Finset V) : Convex ℝ (simplexOn s) := by
  rintro x ⟨x1, x2, x3⟩ y ⟨y1, y2, y3⟩ a b ha hb hab
  refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
  · exact add_nonneg (mul_nonneg ha (x1 v)) (mul_nonneg hb (y1 v))
  · have e : ∀ v, (a • x + b • y) v = a * x v + b * y v := fun _ => rfl
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, x2, y2, mul_one, mul_one, hab]
  · by_contra h
    have hx : x v = 0 := not_not.1 fun k => h (x3 v k)
    have hy : y v = 0 := not_not.1 fun k => h (y3 v k)
    apply hv
    show a * x v + b * y v = 0
    rw [hx, hy, mul_zero, mul_zero, add_zero]

theorem single_mem_simplexOn {V : Type*} [Fintype V] [DecidableEq V] {s : Finset V} {v : V}
    (h : v ∈ s) : (Pi.single v 1 : V → ℝ) ∈ simplexOn s := by
  refine ⟨fun w => ?_, ?_, fun w hw => ?_⟩
  · rw [Pi.single_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · rw [Finset.sum_pi_single']
    exact if_pos (Finset.mem_univ v)
  · by_contra hn
    have n : w ≠ v := fun e => hn (by
      rw [e]
      exact h)
    exact hw (Pi.single_eq_of_ne n 1)

/-- Two points of one simplex are joined by a path in the realization. -/
theorem joinedIn_space {V : Type*} [Fintype V] {K : Cx V} {s : Finset V} (hs : s ∈ K.faces)
    {x y : V → ℝ} (hx : x ∈ simplexOn s) (hy : y ∈ simplexOn s) : JoinedIn K.space x y :=
  (((convex_simplexOn s).isPathConnected ⟨x, hx⟩).joinedIn x hx y hy).mono
    fun _ hz => ⟨hz.1, hz.2.1, s, hs, hz.2.2⟩

/-- PART 9c. -/
theorem explicitConnected : ExplicitConnected := by
  have edge : ∀ v w : ExplicitComplex.Vert (ZMod 11), v.1 ≠ w.1 →
      {v, w} ∈ (ExplicitComplex.complex (ZMod 11)).faces := by
    intro v w h
    obtain ⟨c, h1, h2⟩ := ExplicitComplex.exists_corner v w h
    refine ⟨Finset.insert_nonempty _ _, c.2, fun u hu => ?_⟩
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact ⟨_, h1.symm⟩
    · rw [Finset.mem_singleton.1 hu]
      exact ⟨_, h2.symm⟩
  have join : ∀ v w : ExplicitComplex.Vert (ZMod 11), v.1 ≠ w.1 →
      JoinedIn (ExplicitComplex.complex (ZMod 11)).space (Pi.single v 1) (Pi.single w 1) :=
    fun v w h => joinedIn_space (edge v w h) (single_mem_simplexOn (Finset.mem_insert_self v _))
      (single_mem_simplexOn (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
  have all : ∀ v : ExplicitComplex.Vert (ZMod 11),
      JoinedIn (ExplicitComplex.complex (ZMod 11)).space (Pi.single (0, 1) 1) (Pi.single v 1) := by
    intro v
    by_cases h : v.1 = 0
    · exact (join (0, 1) (1, 1) (by decide)).trans (join (1, 1) v (by
        rw [h]
        decide))
    · exact join (0, 1) v fun e => h e.symm
  refine IsPathConnected.isConnected ⟨Pi.single (0, 1) 1, (all (0, 1)).source_mem, ?_⟩
  rintro y ⟨y1, y2, s, hs, y3⟩
  obtain ⟨v, hv⟩ : ∃ v, y v ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero fun v _ => h v] at y2
    exact zero_ne_one y2
  exact (all v).trans (joinedIn_space hs (single_mem_simplexOn (y3 v hv)) ⟨y1, y2, y3⟩)

end SmoothCAT
