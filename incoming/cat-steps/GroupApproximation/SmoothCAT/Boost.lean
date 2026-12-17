import GroupApproximation.SmoothCAT.BodyMetric

/-!
# Two points in the same open cell have the same neighbourhood

Let `x` and `y` be points of `body K X` in the same open cell (`SameType x y`). The boost of Minkowski
space that maps the line of `x` to the line of `y`, and fixes the orthogonal complement of both, changes
a vector only by a combination of `x` and `y`. So it maps each cell that contains `x` and `y` to itself
near `x`, and it preserves the distances in the cells.

* `boost`: the boost for a symmetric bilinear form; `boost_form`, `boost_inv`.
* `bodyBil`: the form of Minkowski space on all vectors; it is `bodyForm` on the points.
* `boostMap z x y`: the map of `body K X` near `x`, with `boostMap_near` and `boostMap_inv`.
-/

open scoped Topology

namespace SmoothCAT

set_option linter.unusedSectionVars false

/-! ### Boosts -/

section Abstract

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `B` is a symmetric bilinear form. -/
structure IsForm (B : E → E → ℝ) : Prop where
  add : ∀ x y w, B (x + y) w = B x w + B y w
  smul : ∀ (t : ℝ) x w, B (t • x) w = t * B x w
  comm : ∀ x y, B x y = B y x

theorem IsForm.add_right {B : E → E → ℝ} (h : IsForm B) (x y w : E) :
    B w (x + y) = B w x + B w y := by
  rw [h.comm, h.add, h.comm x, h.comm y]

theorem IsForm.smul_right {B : E → E → ℝ} (h : IsForm B) (t : ℝ) (x w : E) :
    B w (t • x) = t * B w x := by
  rw [h.comm, h.smul, h.comm x]

/-- The boost that maps the unit vector `a` to the unit vector `b`. -/
noncomputable def boost (B : E → E → ℝ) (a b u : E) : E :=
  u + ((-(B u a + B u b) / (1 + B a b)) • (a + b) + (2 * B u a) • b)

variable {B : E → E → ℝ} {a b : E}

theorem boost_left (ha : B a a = 1) (hab : 0 < 1 + B a b) : boost B a b a = b := by
  unfold boost
  rw [ha, neg_div, div_self hab.ne']
  module

theorem boost_smul (h : IsForm B) (t : ℝ) (u : E) : boost B a b (t • u) = t • boost B a b u := by
  unfold boost
  rw [h.smul, h.smul]
  have e : -(t * B u a + t * B u b) / (1 + B a b) = t * (-(B u a + B u b) / (1 + B a b)) := by ring
  rw [e]
  module

theorem boost_form (h : IsForm B) (ha : B a a = 1) (hb : B b b = 1) (hab : 0 < 1 + B a b) (u w : E) :
    B (boost B a b u) (boost B a b w) = B u w := by
  obtain ⟨s, hs⟩ : ∃ s, s = -(B u a + B u b) / (1 + B a b) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = -(B w a + B w b) / (1 + B a b) := ⟨_, rfl⟩
  have es : s * (1 + B a b) = -(B u a + B u b) := by
    rw [hs]
    exact div_mul_cancel₀ _ hab.ne'
  have er : r * (1 + B a b) = -(B w a + B w b) := by
    rw [hr]
    exact div_mul_cancel₀ _ hab.ne'
  have sr : r * (B u a + B u b) = s * (B w a + B w b) := by
    rw [hs, hr]
    ring
  unfold boost
  rw [← hs, ← hr]
  simp only [h.add, h.smul, h.add_right, h.smul_right]
  rw [h.comm b a, h.comm a w, h.comm b w, ha, hb]
  linear_combination 2 * r * es + 2 * B w a * es + 2 * B u a * er - sr

theorem boost_inv (h : IsForm B) (ha : B a a = 1) (hb : B b b = 1) (hab : 0 < 1 + B a b) (u : E) :
    boost B b a (boost B a b u) = u := by
  obtain ⟨s, hs⟩ : ∃ s, s = -(B u a + B u b) / (1 + B a b) := ⟨_, rfl⟩
  have es : s * (1 + B a b) = -(B u a + B u b) := by
    rw [hs]
    exact div_mul_cancel₀ _ hab.ne'
  have e1 : B (boost B a b u) b = B u a := by
    have k := boost_form h ha hb hab u a
    rwa [boost_left ha hab] at k
  have e2 : B (boost B a b u) a = 2 * B a b * B u a - B u b := by
    unfold boost
    rw [← hs]
    simp only [h.add, h.smul]
    rw [h.comm b a, ha]
    linear_combination es
  have e3 : -(B (boost B a b u) b + B (boost B a b u) a) / (1 + B b a) = -s - 2 * B u a := by
    rw [e1, e2, h.comm b a, div_eq_iff hab.ne']
    linear_combination es
  have e4 : boost B a b u = u + (s • (a + b) + (2 * B u a) • b) := by
    rw [hs]
    rfl
  have e5 : boost B b a (boost B a b u) = boost B a b u +
      ((-(B (boost B a b u) b + B (boost B a b u) a) / (1 + B b a)) • (b + a) +
        (2 * B (boost B a b u) b) • a) := rfl
  rw [e5, e3, e1, e4]
  module

end Abstract

/-! ### The form on all vectors -/

section Form

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The form of Minkowski space. A point `p` of `body K X` is the vector `p`, with
`∑ a, p.1 a = 1`. -/
noncomputable def bodyBil (z : ℝ) (u w : (V → ℝ) × (W → ℝ)) : ℝ :=
  Real.cosh z * ((∑ a, u.1 a) * ∑ a, w.1 a) - (Real.cosh z - 1) * ∑ a, u.1 a * w.1 a +
    Real.sinh z ^ 2 * ∑ j, ((∑ a, u.1 a) * (∑ a, w.1 a) -
      (u.2 j - ∑ a, u.1 a) * (w.2 j - ∑ a, w.1 a))

theorem isForm_bodyBil (z : ℝ) : IsForm (bodyBil (V := V) (W := W) z) where
  add x y w := by
    have s1 : ∑ a, (x + y).1 a = ∑ a, x.1 a + ∑ a, y.1 a := by
      rw [← Finset.sum_add_distrib]
      rfl
    have s2 : ∑ a, (x + y).1 a * w.1 a = ∑ a, x.1 a * w.1 a + ∑ a, y.1 a * w.1 a := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => add_mul (x.1 a) (y.1 a) (w.1 a)
    have s3 : ∑ j, ((∑ a, x.1 a + ∑ a, y.1 a) * (∑ a, w.1 a) -
        ((x + y).2 j - (∑ a, x.1 a + ∑ a, y.1 a)) * (w.2 j - ∑ a, w.1 a)) =
        ∑ j, ((∑ a, x.1 a) * (∑ a, w.1 a) - (x.2 j - ∑ a, x.1 a) * (w.2 j - ∑ a, w.1 a)) +
        ∑ j, ((∑ a, y.1 a) * (∑ a, w.1 a) - (y.2 j - ∑ a, y.1 a) * (w.2 j - ∑ a, w.1 a)) := by
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) Finset.sum_add_distrib
      have k : (x + y).2 j = x.2 j + y.2 j := rfl
      rw [k]
      ring
    unfold bodyBil
    rw [s1, s2, s3]
    ring
  smul t x w := by
    have s1 : ∑ a, (t • x).1 a = t * ∑ a, x.1 a := by
      rw [Finset.mul_sum]
      rfl
    have s2 : ∑ a, (t • x).1 a * w.1 a = t * ∑ a, x.1 a * w.1 a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => mul_assoc t (x.1 a) (w.1 a)
    have s3 : ∑ j, (t * (∑ a, x.1 a) * (∑ a, w.1 a) -
        ((t • x).2 j - t * ∑ a, x.1 a) * (w.2 j - ∑ a, w.1 a)) =
        t * ∑ j, ((∑ a, x.1 a) * (∑ a, w.1 a) - (x.2 j - ∑ a, x.1 a) * (w.2 j - ∑ a, w.1 a)) := by
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Finset.mul_sum _ _ _).symm
      have k : (t • x).2 j = t * x.2 j := rfl
      rw [k]
      ring
    unfold bodyBil
    rw [s1, s2, s3]
    ring
  comm x y := by
    have s2 : ∑ a, x.1 a * y.1 a = ∑ a, y.1 a * x.1 a :=
      Finset.sum_congr rfl fun a _ => mul_comm _ _
    have s3 : ∑ j, ((∑ a, x.1 a) * (∑ a, y.1 a) - (x.2 j - ∑ a, x.1 a) * (y.2 j - ∑ a, y.1 a)) =
        ∑ j, ((∑ a, y.1 a) * (∑ a, x.1 a) - (y.2 j - ∑ a, y.1 a) * (x.2 j - ∑ a, x.1 a)) :=
      Finset.sum_congr rfl fun j _ => by ring
    unfold bodyBil
    rw [s2, s3]
    ring

theorem bodyBil_eq (z : ℝ) {u w : (V → ℝ) × (W → ℝ)} (hu : ∑ a, u.1 a = 1) (hw : ∑ a, w.1 a = 1) :
    bodyBil z u w = bodyForm z u w := by
  unfold bodyBil bodyForm
  rw [hu, hw, mul_one, mul_one]

/-- The form as a linear map, to have continuity. -/
theorem continuous_bodyBil (z : ℝ) (w : (V → ℝ) × (W → ℝ)) :
    Continuous fun u => bodyBil z u w := by
  have h := isForm_bodyBil (V := V) (W := W) z
  let L : ((V → ℝ) × (W → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun u => bodyBil z u w
      map_add' := fun x y => h.add x y w
      map_smul' := fun t x => h.smul t x w }
  exact L.continuous_of_finiteDimensional

theorem continuous_boost (z : ℝ) (a b : (V → ℝ) × (W → ℝ)) :
    Continuous fun u => boost (bodyBil z) a b u := by
  have h1 := continuous_bodyBil z a
  have h2 := continuous_bodyBil z b
  exact continuous_id.add ((((h1.add h2).neg.div_const _).smul continuous_const).add
    ((continuous_const.mul h1).smul continuous_const))

end Form

/-! ### Points of the same type -/

section SameType

variable {V W : Type*} [Fintype V] [Fintype W] {K : Cx V} {X : V → Cx W}

/-- The two points lie in the same open cell. -/
structure SameType (p q : (V → ℝ) × (W → ℝ)) : Prop where
  supp : ∀ b, p.1 b = 0 ↔ q.1 b = 0
  zero : ∀ j, p.2 j = 0 ↔ q.2 j = 0
  two : ∀ j, p.2 j = 2 ↔ q.2 j = 2

omit [Fintype V] [Fintype W] in
theorem SameType.symm {p q : (V → ℝ) × (W → ℝ)} (h : SameType p q) : SameType q p :=
  ⟨fun b => (h.supp b).symm, fun j => (h.zero j).symm, fun j => (h.two j).symm⟩

theorem SameType.cell {p p' q q' : body K X} (hp : SameType p.1 p'.1) (hq : SameType q.1 q'.1)
    (h : bodyCell p q) : bodyCell p' q' := by
  obtain ⟨s, hs, t, ht, h1, h2, h3⟩ := h
  refine ⟨s, hs, t, ht, fun b hb => h1 b fun k => hb ((hp.supp b).1 k),
    fun b hb => h2 b fun k => hb ((hq.supp b).1 k), fun j hj => ?_⟩
  obtain ⟨k1, k2⟩ := h3 j hj
  rcases k2 with k | k
  · have k' : q.1.2 j = 0 := k1.symm.trans k
    have e1 := (hp.zero j).1 k
    have e2 := (hq.zero j).1 k'
    exact ⟨e1.trans e2.symm, Or.inl e1⟩
  · have k' : q.1.2 j = 2 := k1.symm.trans k
    have e1 := (hp.two j).1 k
    have e2 := (hq.two j).1 k'
    exact ⟨e1.trans e2.symm, Or.inr e1⟩

theorem SameType.mem_body {p : body K X} {q : (V → ℝ) × (W → ℝ)} (h : SameType p.1 q)
    (h0 : ∀ b, 0 ≤ q.1 b) (h1 : ∑ b, q.1 b = 1) (h2 : ∀ j, 0 ≤ q.2 j ∧ q.2 j ≤ 2) :
    q ∈ body K X := by
  obtain ⟨⟨-, -, f, hf, p4⟩, p3, p5⟩ := p.2
  refine ⟨⟨h0, h1, f, hf, fun b hb => p4 b fun k => hb ((h.supp b).1 k)⟩, h2, fun t hne ht b hb => ?_⟩
  refine p5 t hne (fun j => (ht j).trans ?_) b fun k => hb ((h.supp b).1 k)
  constructor
  · rintro ⟨k1, k2⟩
    exact ⟨lt_of_le_of_ne (p3 j).1 fun k => k1.ne' ((h.zero j).1 k.symm),
      lt_of_le_of_ne (p3 j).2 fun k => k2.ne ((h.two j).1 k)⟩
  · rintro ⟨k1, k2⟩
    exact ⟨lt_of_le_of_ne (h2 j).1 fun k => k1.ne' ((h.zero j).2 k.symm),
      lt_of_le_of_ne (h2 j).2 fun k => k2.ne ((h.two j).2 k)⟩

end SameType

/-! ### The map -/

section Map

variable {V W : Type*} [Fintype V] [Fintype W] {K : Cx V} {X : V → Cx W} {z : ℝ}

/-- The unit vector in the direction of a point. -/
noncomputable def unitVec (z : ℝ) (x : body K X) : (V → ℝ) × (W → ℝ) :=
  (√(bodyForm z x.1 x.1))⁻¹ • x.1

theorem unitVec_form (x y : body K X) : bodyBil z (unitVec z x) (unitVec z y) =
    (√(bodyForm z x.1 x.1))⁻¹ * ((√(bodyForm z y.1 y.1))⁻¹ * bodyForm z x.1 y.1) := by
  have h := isForm_bodyBil (V := V) (W := W) z
  unfold unitVec
  rw [h.smul, h.smul_right, bodyBil_eq z (body_coords x).2.1 (body_coords y).2.1]

theorem unitVec_self (x : body K X) : bodyBil z (unitVec z x) (unitVec z x) = 1 := by
  have n0 : 0 < bodyForm z x.1 x.1 := by linarith [one_le_bodyForm z x]
  rw [unitVec_form, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt n0.le, inv_mul_cancel₀ n0.ne']

theorem unitVec_pos (x y : body K X) : 0 < 1 + bodyBil z (unitVec z x) (unitVec z y) := by
  have n0 : 0 < bodyForm z x.1 x.1 := by linarith [one_le_bodyForm z x]
  have n1 : 0 < bodyForm z y.1 y.1 := by linarith [one_le_bodyForm z y]
  have n2 : 0 < bodyForm z x.1 y.1 := by
    linarith [one_le_bodyForm z x, one_le_bodyForm z y, bodyForm_add_le z x y]
  rw [unitVec_form]
  have k := mul_pos (inv_pos.2 (Real.sqrt_pos.2 n0)) (mul_pos (inv_pos.2 (Real.sqrt_pos.2 n1)) n2)
  linarith

/-- The boost from `x` to `y`, on vectors. -/
noncomputable def boostVec (z : ℝ) (x y : body K X) (u : (V → ℝ) × (W → ℝ)) : (V → ℝ) × (W → ℝ) :=
  boost (bodyBil z) (unitVec z x) (unitVec z y) u

theorem boostVec_eq (x y : body K X) (u : (V → ℝ) × (W → ℝ)) :
    ∃ s t : ℝ, boostVec z x y u = u + (s • x.1 + t • y.1) := by
  unfold boostVec boost unitVec
  refine ⟨?_, ?_, ?_⟩
  · exact (-(bodyBil z u ((√(bodyForm z x.1 x.1))⁻¹ • x.1) +
      bodyBil z u ((√(bodyForm z y.1 y.1))⁻¹ • y.1)) /
        (1 + bodyBil z ((√(bodyForm z x.1 x.1))⁻¹ • x.1) ((√(bodyForm z y.1 y.1))⁻¹ • y.1))) *
          (√(bodyForm z x.1 x.1))⁻¹
  · exact (-(bodyBil z u ((√(bodyForm z x.1 x.1))⁻¹ • x.1) +
      bodyBil z u ((√(bodyForm z y.1 y.1))⁻¹ • y.1)) /
        (1 + bodyBil z ((√(bodyForm z x.1 x.1))⁻¹ • x.1) ((√(bodyForm z y.1 y.1))⁻¹ • y.1))) *
          (√(bodyForm z y.1 y.1))⁻¹ +
        2 * bodyBil z u ((√(bodyForm z x.1 x.1))⁻¹ • x.1) * (√(bodyForm z y.1 y.1))⁻¹
  · module

/-- The boost maps `x` to a positive multiple of `y`. -/
theorem boostVec_self (x y : body K X) : ∃ k : ℝ, 0 < k ∧ boostVec z x y x.1 = k • y.1 := by
  have n0 : 0 < bodyForm z x.1 x.1 := by linarith [one_le_bodyForm z x]
  have n1 : 0 < bodyForm z y.1 y.1 := by linarith [one_le_bodyForm z y]
  have r0 := Real.sqrt_pos.2 n0
  have r1 := Real.sqrt_pos.2 n1
  have e : x.1 = √(bodyForm z x.1 x.1) • unitVec z x := by
    unfold unitVec
    rw [smul_smul, mul_inv_cancel₀ r0.ne', one_smul]
  refine ⟨√(bodyForm z x.1 x.1) * (√(bodyForm z y.1 y.1))⁻¹, mul_pos r0 (inv_pos.2 r1), ?_⟩
  have k := boost_smul (a := unitVec z x) (b := unitVec z y)
    (isForm_bodyBil (V := V) (W := W) z) (√(bodyForm z x.1 x.1)) (unitVec z x)
  rw [← e, boost_left (unitVec_self x) (unitVec_pos x y)] at k
  unfold boostVec
  rw [k, mul_smul]
  rfl

/-- The sum of the first coordinates of a vector. -/
noncomputable def mass (q : (V → ℝ) × (W → ℝ)) : ℝ := ∑ a, q.1 a

theorem mass_smul (t : ℝ) (q : (V → ℝ) × (W → ℝ)) : mass (t • q) = t * mass q := by
  unfold mass
  rw [Finset.mul_sum]
  rfl

theorem mass_body (p : body K X) : mass p.1 = 1 := (body_coords p).2.1

/-- The boost from `x` to `y` on the points near `x`. -/
noncomputable def boostMap (z : ℝ) (x y : body K X) (u : body K X) : body K X := by
  classical exact
    if h : 0 < mass (boostVec z x y u.1) ∧
      (mass (boostVec z x y u.1))⁻¹ • boostVec z x y u.1 ∈ body K X then ⟨_, h.2⟩ else u

/-- `u` is near `x`, as far as the boost is concerned. -/
structure BoostNear (z : ℝ) (x y u : body K X) : Prop where
  pos : 0 < mass (boostVec z x y u.1)
  mem : (mass (boostVec z x y u.1))⁻¹ • boostVec z x y u.1 ∈ body K X
  type : SameType u.1 ((mass (boostVec z x y u.1))⁻¹ • boostVec z x y u.1)

theorem boostMap_eq_of {x y u : body K X} (h : 0 < mass (boostVec z x y u.1) ∧
    (mass (boostVec z x y u.1))⁻¹ • boostVec z x y u.1 ∈ body K X) :
    (boostMap z x y u).1 = (mass (boostVec z x y u.1))⁻¹ • boostVec z x y u.1 := by
  unfold boostMap
  rw [dif_pos h]

theorem boostMap_eq {x y u : body K X} (h : BoostNear z x y u) :
    (boostMap z x y u).1 = (mass (boostVec z x y u.1))⁻¹ • boostVec z x y u.1 :=
  boostMap_eq_of ⟨h.pos, h.mem⟩

theorem boostMap_inv {x y u : body K X} (h : BoostNear z x y u) :
    boostMap z y x (boostMap z x y u) = u := by
  have B := isForm_bodyBil (V := V) (W := W) z
  have e : boostVec z y x (boostMap z x y u).1 = (mass (boostVec z x y u.1))⁻¹ • u.1 := by
    rw [boostMap_eq h]
    unfold boostVec
    rw [boost_smul B, boost_inv B (unitVec_self x) (unitVec_self y) (unitVec_pos x y)]
  have m : mass (boostVec z y x (boostMap z x y u).1) = (mass (boostVec z x y u.1))⁻¹ := by
    rw [e, mass_smul, mass_body, mul_one]
  have r : (mass (boostVec z y x (boostMap z x y u).1))⁻¹ • boostVec z y x (boostMap z x y u).1 =
      u.1 := by
    rw [m, e, smul_smul, inv_inv, mul_inv_cancel₀ h.pos.ne', one_smul]
  have k : 0 < mass (boostVec z y x (boostMap z x y u).1) ∧
      (mass (boostVec z y x (boostMap z x y u).1))⁻¹ • boostVec z y x (boostMap z x y u).1 ∈
        body K X := by
    refine ⟨?_, ?_⟩
    · rw [m]
      exact inv_pos.2 h.pos
    · rw [r]
      exact u.2
  exact Subtype.ext ((boostMap_eq_of k).trans r)

/-- The boost preserves the cells and the distances in the cells. -/
theorem boostMap_cell {x y u w : body K X} (hu : BoostNear z x y u) (hw : BoostNear z x y w)
    (h : bodyCell u w) : bodyCell (boostMap z x y u) (boostMap z x y w) ∧
      bodyLen z (boostMap z x y u) (boostMap z x y w) = bodyLen z u w := by
  have B := isForm_bodyBil (V := V) (W := W) z
  have tu : SameType u.1 (boostMap z x y u).1 := by
    rw [boostMap_eq hu]
    exact hu.type
  have tw : SameType w.1 (boostMap z x y w).1 := by
    rw [boostMap_eq hw]
    exact hw.type
  refine ⟨tu.cell tw h, ?_⟩
  have form : ∀ {p q : body K X}, BoostNear z x y p → BoostNear z x y q →
      bodyForm z (boostMap z x y p).1 (boostMap z x y q).1 =
        (mass (boostVec z x y p.1))⁻¹ * (mass (boostVec z x y q.1))⁻¹ * bodyForm z p.1 q.1 := by
    intro p q hp hq
    rw [← bodyBil_eq z (body_coords (boostMap z x y p)).2.1 (body_coords (boostMap z x y q)).2.1,
      boostMap_eq hp, boostMap_eq hq,
      B.smul, B.smul_right]
    have k : bodyBil z (boostVec z x y p.1) (boostVec z x y q.1) = bodyBil z p.1 q.1 :=
      boost_form B (unitVec_self x) (unitVec_self y) (unitVec_pos x y) p.1 q.1
    rw [k, bodyBil_eq z (body_coords p).2.1 (body_coords q).2.1]
    ring
  have m0 := inv_pos.2 hu.pos
  have m1 := inv_pos.2 hw.pos
  unfold bodyLen
  rw [form hu hw, form hu hu, form hw hw]
  obtain ⟨m, hm⟩ : ∃ m, m = (mass (boostVec z x y u.1))⁻¹ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (mass (boostVec z x y w.1))⁻¹ := ⟨_, rfl⟩
  rw [← hm] at m0 ⊢
  rw [← hn] at m1 ⊢
  have e : m * m * bodyForm z u.1 u.1 * (n * n * bodyForm z w.1 w.1) =
      (m * n) ^ 2 * (bodyForm z u.1 u.1 * bodyForm z w.1 w.1) := by ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos m0 m1).le,
    mul_div_mul_left _ _ (mul_pos m0 m1).ne']

/-- All points near `x` are near in the sense of `BoostNear`. -/
theorem boostMap_near {x y : body K X} (h : SameType x.1 y.1) :
    ∃ ε > 0, ∀ u, dist x u < ε → BoostNear z x y u := by
  obtain ⟨k, k0, hk⟩ := boostVec_self (z := z) x y
  obtain ⟨x1, -, x3⟩ := body_coords x
  obtain ⟨y1, -, y3⟩ := body_coords y
  have cq : Continuous fun u : body K X => boostVec z x y u.1 :=
    (continuous_boost z _ _).comp continuous_subtype_val
  have c1 : ∀ b, Continuous fun u : body K X => (boostVec z x y u.1).1 b := fun b =>
    (continuous_apply b).comp (continuous_fst.comp cq)
  have c2 : ∀ j, Continuous fun u : body K X => (boostVec z x y u.1).2 j := fun j =>
    (continuous_apply j).comp (continuous_snd.comp cq)
  have cm : Continuous fun u : body K X => mass (boostVec z x y u.1) :=
    continuous_finsetSum _ fun b _ => c1 b
  have d1 : ∀ b, Continuous fun u : body K X => u.1.1 b := fun b =>
    (continuous_apply b).comp (continuous_fst.comp continuous_subtype_val)
  have d2 : ∀ j, Continuous fun u : body K X => u.1.2 j := fun j =>
    (continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)
  have mx : mass (boostVec z x y x.1) = k := by
    rw [hk, mass_smul, mass_body, mul_one]
  have ev : ∀ {F : body K X → ℝ}, Continuous F → 0 < F x → ∀ᶠ u in 𝓝 x, 0 < F u :=
    fun hF h0 => hF.continuousAt.eventually_const_lt h0
  have E0 : ∀ᶠ u in 𝓝 x, 0 < mass (boostVec z x y u.1) := ev cm (by
    rw [mx]
    exact k0)
  have E1 : ∀ᶠ u in 𝓝 x, ∀ b, x.1.1 b ≠ 0 → 0 < u.1.1 b ∧ 0 < (boostVec z x y u.1).1 b := by
    refine Filter.eventually_all.2 fun b => ?_
    by_cases hb : x.1.1 b = 0
    · exact Filter.Eventually.of_forall fun u g => absurd hb g
    · have p1 : 0 < x.1.1 b := lt_of_le_of_ne (x1 b).1 (Ne.symm hb)
      have p2 : 0 < y.1.1 b := lt_of_le_of_ne (y1 b).1 fun g => hb ((h.supp b).2 g.symm)
      have p3 : 0 < (boostVec z x y x.1).1 b := by
        rw [hk]
        exact mul_pos k0 p2
      exact ((ev (d1 b) p1).and (ev (c1 b) p3)).mono fun u g _ => g
  have E2 : ∀ᶠ u in 𝓝 x, ∀ j, x.1.2 j ≠ 0 → 0 < u.1.2 j ∧ 0 < (boostVec z x y u.1).2 j := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : x.1.2 j = 0
    · exact Filter.Eventually.of_forall fun u g => absurd hj g
    · have p1 : 0 < x.1.2 j := lt_of_le_of_ne (x3 j).1 (Ne.symm hj)
      have p2 : 0 < y.1.2 j := lt_of_le_of_ne (y3 j).1 fun g => hj ((h.zero j).2 g.symm)
      have p3 : 0 < (boostVec z x y x.1).2 j := by
        rw [hk]
        exact mul_pos k0 p2
      exact ((ev (d2 j) p1).and (ev (c2 j) p3)).mono fun u g _ => g
  have E3 : ∀ᶠ u in 𝓝 x, ∀ j, x.1.2 j ≠ 2 → 0 < 2 - u.1.2 j ∧
      0 < 2 * mass (boostVec z x y u.1) - (boostVec z x y u.1).2 j := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : x.1.2 j = 2
    · exact Filter.Eventually.of_forall fun u g => absurd hj g
    · have p1 : 0 < 2 - x.1.2 j := sub_pos.2 (lt_of_le_of_ne (x3 j).2 hj)
      have p2 : 0 < 2 - y.1.2 j :=
        sub_pos.2 (lt_of_le_of_ne (y3 j).2 fun g => hj ((h.two j).2 g))
      have p3 : 0 < 2 * mass (boostVec z x y x.1) - (boostVec z x y x.1).2 j := by
        rw [mx, hk]
        show 0 < 2 * k - k * y.1.2 j
        have g := mul_pos k0 p2
        linarith
      exact ((ev (continuous_const.sub (d2 j)) p1).and
        (ev ((continuous_const.mul cm).sub (c2 j)) p3)).mono fun u g _ => g
  obtain ⟨ε, hε, g⟩ := Metric.eventually_nhds_iff.1 ((E0.and E1).and (E2.and E3))
  refine ⟨ε, hε, fun u hu => ?_⟩
  rw [dist_comm] at hu
  obtain ⟨⟨g0, g1⟩, g2, g3⟩ := g hu
  obtain ⟨u1, -, u3⟩ := body_coords u
  obtain ⟨s, t, hq⟩ := boostVec_eq (z := z) x y u.1
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = mass (boostVec z x y u.1) := ⟨_, rfl⟩
  rw [← hσ] at g0
  have g3' : ∀ j, x.1.2 j ≠ 2 → 0 < 2 - u.1.2 j ∧ 0 < 2 * σ - (boostVec z x y u.1).2 j := by
    rw [hσ]
    exact g3
  have i0 := inv_pos.2 g0
  -- the coordinates that vanish at `x` do not change
  have f1 : ∀ b, x.1.1 b = 0 → (boostVec z x y u.1).1 b = u.1.1 b := fun b hb => by
    rw [hq]
    show u.1.1 b + (s * x.1.1 b + t * y.1.1 b) = u.1.1 b
    rw [hb, (h.supp b).1 hb]
    ring
  have f2 : ∀ j, x.1.2 j = 0 → (boostVec z x y u.1).2 j = u.1.2 j := fun j hj => by
    rw [hq]
    show u.1.2 j + (s * x.1.2 j + t * y.1.2 j) = u.1.2 j
    rw [hj, (h.zero j).1 hj]
    ring
  have ms : σ = 1 + (s + t) := by
    rw [hσ, hq]
    have k1 := mass_body u
    have k2 := mass_body x
    have k3 := mass_body y
    unfold mass at k1 k2 k3 ⊢
    have k4 : ∀ b, (u.1 + (s • x.1 + t • y.1)).1 b = u.1.1 b + (s * x.1.1 b + t * y.1.1 b) :=
      fun b => rfl
    rw [Finset.sum_congr rfl fun b _ => k4 b, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, k1, k2, k3]
    ring
  have f3 : ∀ j, x.1.2 j = 2 → 2 * σ - (boostVec z x y u.1).2 j = 2 - u.1.2 j := fun j hj => by
    rw [hq, ms]
    show 2 * (1 + (s + t)) - (u.1.2 j + (s * x.1.2 j + t * y.1.2 j)) = 2 - u.1.2 j
    rw [hj, (h.two j).1 hj]
    ring
  have q1 : ∀ b, (σ⁻¹ • boostVec z x y u.1).1 b = σ⁻¹ * (boostVec z x y u.1).1 b := fun b => rfl
  have q2 : ∀ j, (σ⁻¹ • boostVec z x y u.1).2 j = σ⁻¹ * (boostVec z x y u.1).2 j := fun j => rfl
  have two : ∀ j, 2 - σ⁻¹ * (boostVec z x y u.1).2 j =
      σ⁻¹ * (2 * σ - (boostVec z x y u.1).2 j) := fun j => by
    have e : σ⁻¹ * (2 * σ) = 2 := by
      rw [mul_comm 2 σ, ← mul_assoc, inv_mul_cancel₀ g0.ne', one_mul]
    rw [mul_sub, e]
  have ty : SameType u.1 (σ⁻¹ • boostVec z x y u.1) := by
    refine ⟨fun b => ?_, fun j => ?_, fun j => ?_⟩
    · rw [q1]
      by_cases hb : x.1.1 b = 0
      · rw [f1 b hb]
        exact ⟨fun g => by rw [g, mul_zero], fun g => (mul_eq_zero.1 g).resolve_left i0.ne'⟩
      · exact ⟨fun g => absurd g (g1 b hb).1.ne', fun g => absurd g (mul_pos i0 (g1 b hb).2).ne'⟩
    · rw [q2]
      by_cases hj : x.1.2 j = 0
      · rw [f2 j hj]
        exact ⟨fun g => by rw [g, mul_zero], fun g => (mul_eq_zero.1 g).resolve_left i0.ne'⟩
      · exact ⟨fun g => absurd g (g2 j hj).1.ne', fun g => absurd g (mul_pos i0 (g2 j hj).2).ne'⟩
    · rw [q2]
      have e := two j
      by_cases hj : x.1.2 j = 2
      · rw [f3 j hj] at e
        constructor
        · intro g
          rw [g, sub_self, mul_zero] at e
          linarith
        · intro g
          rw [g, sub_self] at e
          have g' := (mul_eq_zero.1 e.symm).resolve_left i0.ne'
          linarith
      · obtain ⟨g4, g5⟩ := g3' j hj
        have g6 := mul_pos i0 g5
        rw [← e] at g6
        constructor
        · intro g
          linarith
        · intro g
          linarith
  have mem : σ⁻¹ • boostVec z x y u.1 ∈ body K X := by
    refine ty.mem_body (fun b => ?_) ?_ fun j => ⟨?_, ?_⟩
    · rw [q1]
      by_cases hb : x.1.1 b = 0
      · rw [f1 b hb]
        exact mul_nonneg i0.le (u1 b).1
      · exact (mul_pos i0 (g1 b hb).2).le
    · have e : mass (σ⁻¹ • boostVec z x y u.1) = 1 := by
        rw [mass_smul, ← hσ, inv_mul_cancel₀ g0.ne']
      exact e
    · rw [q2]
      by_cases hj : x.1.2 j = 0
      · rw [f2 j hj]
        exact mul_nonneg i0.le (u3 j).1
      · exact (mul_pos i0 (g2 j hj).2).le
    · rw [q2]
      have e := two j
      by_cases hj : x.1.2 j = 2
      · rw [f3 j hj] at e
        have g4 := mul_nonneg i0.le (sub_nonneg.2 (u3 j).2)
        linarith
      · have g6 := mul_pos i0 (g3' j hj).2
        linarith
  rw [hσ] at g0 mem ty
  exact ⟨g0, mem, ty⟩

end Map

end SmoothCAT
