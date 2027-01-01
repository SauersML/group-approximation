/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Faces
public import SmoothAsphericalDimFour.Geometry.Polytope

/-!
# The polytope of the planes, its faces, and the planes cut with the cut-off polytope

The data are affine functions `w v : E → ℂ`, one for each vertex `v` of a flag complex, whose zero sets
are the planes, and for each simplex `S` a point `pt S` on the planes of `S` where all other `w u` have
real part at most `-μ` (`lem:planes`).

* `P1`: the constraints of the compact polytope of the written proof (Section 5).
* `not_both_nonneg`: property (B).
* `w_sign`: on a face the real and imaginary parts of each `w v` have constant sign (`lem:faces`).
* `eventually_point_of_chain`, `eventually_plane_pos`: the statement (F).
-/

@[expose] public section

open Set Filter Topology
open scoped BigOperators

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

/-- The planes of a flag complex, with a point for every simplex. -/
structure PlaneData (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The function whose zero set is the plane of the vertex. -/
  w : X → E →ᵃ[ℝ] ℂ
  /-- The simplices. -/
  Simp : Finset X → Prop
  empty : Simp ∅
  mono : ∀ S T : Finset X, S ⊆ T → Simp T → Simp S
  /-- The complex is flag. -/
  flag : ∀ S : Finset X, (∀ v ∈ S, ∀ u ∈ S, ∀ [DecidableEq X], Simp {v, u}) → Simp S
  surj : ∀ S, Simp S → ∀ c : X → ℂ, ∃ x, ∀ v ∈ S, w v x = c v
  /-- The point of a simplex. -/
  pt : Finset X → E
  μ : ℝ
  μ_pos : 0 < μ
  w_pt : ∀ S, Simp S → ∀ v ∈ S, w v (pt S) = 0
  re_pt : ∀ S, Simp S → ∀ u ∉ S, (w u (pt S)).re ≤ -μ

namespace PlaneData

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype X] [DecidableEq X] (D : PlaneData E X)

/-- The real part of `w v`. -/
def re (v : X) : E →ᵃ[ℝ] ℝ := Complex.reLm.toAffineMap.comp (D.w v)

/-- The imaginary part of `w v`. -/
def im (v : X) : E →ᵃ[ℝ] ℝ := Complex.imLm.toAffineMap.comp (D.w v)

omit [FiniteDimensional ℝ E] [Fintype X] [DecidableEq X] in
@[simp] theorem re_apply (v : X) (x : E) : D.re v x = (D.w v x).re := rfl

omit [FiniteDimensional ℝ E] [Fintype X] [DecidableEq X] in
@[simp] theorem im_apply (v : X) (x : E) : D.im v x = (D.w v x).im := rfl

/-- The pairs of vertices that are not joined. -/
abbrev Apart : Type _ := {p : X × X // p.1 ≠ p.2 ∧ ¬ D.Simp {p.1, p.2}}

/-- The constraints of the first polytope: real parts, pairs that are not joined, and a large box. -/
abbrev Index : Type _ := X ⊕ D.Apart ⊕ (Fin (Module.finrank ℝ E) × Bool)

instance : Finite D.Index := by
  unfold Index Apart
  infer_instance

/-- The coordinate functions, with a sign. -/
def coord (i : Fin (Module.finrank ℝ E)) (b : Bool) : E →ᵃ[ℝ] ℝ :=
  ((if b then (1 : ℝ) else -1) • (Module.finBasis ℝ E).coord i).toAffineMap

/-- The functions of the first polytope `{f ≤ 1}`. -/
def f (ε R : ℝ) : D.Index → E →ᵃ[ℝ] ℝ
  | .inl v => ε⁻¹ • D.re v
  | .inr (.inl p) => D.re p.1.1 + D.re p.1.2 + AffineMap.const ℝ E (ε + 1)
  | .inr (.inr i) => R⁻¹ • coord i.1 i.2

/-- The constraints of the polytope: `f c + ν ∑ (± re ± im) ≤ 1` for all choices of signs. -/
def P1 (ε R ν : ℝ) : D.Index × (X → Bool × Bool) → E →ᵃ[ℝ] ℝ := fun c =>
  D.f ε R c.1 + ν • ∑ v, ((if (c.2 v).1 then (1 : ℝ) else -1) • D.re v +
    (if (c.2 v).2 then (1 : ℝ) else -1) • D.im v)

omit [FiniteDimensional ℝ E] [Fintype X] [DecidableEq X] in
theorem sum_apply' {ι : Type*} (s : Finset ι) (g : ι → E →ᵃ[ℝ] ℝ) (x : E) :
    (∑ j ∈ s, g j) x = ∑ j ∈ s, g j x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

omit [DecidableEq X] in
theorem P1_apply (ε R ν : ℝ) (c : D.Index × (X → Bool × Bool)) (x : E) :
    D.P1 ε R ν c x = D.f ε R c.1 x + ν * ∑ v, ((if (c.2 v).1 then (1 : ℝ) else -1) * (D.w v x).re +
      (if (c.2 v).2 then (1 : ℝ) else -1) * (D.w v x).im) := by
  simp only [P1, AffineMap.coe_add, Pi.add_apply, AffineMap.coe_smul, Pi.smul_apply, smul_eq_mul,
    sum_apply', re_apply, im_apply]

/-- The signs that give absolute values. -/
def signs (x : E) : X → Bool × Bool := fun v =>
  (decide (0 ≤ (D.w v x).re), decide (0 ≤ (D.w v x).im))

omit [FiniteDimensional ℝ E] [Fintype X] [DecidableEq X] in
theorem sign_mul_le (b : Bool) (r : ℝ) : (if b then (1 : ℝ) else -1) * r ≤ |r| := by
  cases b
  · simpa using neg_le_abs r
  · simpa using le_abs_self r

omit [FiniteDimensional ℝ E] [Fintype X] [DecidableEq X] in
theorem sign_mul_eq (r : ℝ) : (if decide (0 ≤ r) then (1 : ℝ) else -1) * r = |r| := by
  by_cases h : 0 ≤ r
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_neg (not_le.1 h)]

/-- `∑ |re w| + |im w|`. -/
def absSum (x : E) : ℝ := ∑ v, (|(D.w v x).re| + |(D.w v x).im|)

omit [FiniteDimensional ℝ E] [DecidableEq X] in
theorem absSum_nonneg (x : E) : 0 ≤ D.absSum x :=
  Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

omit [DecidableEq X] in
theorem P1_signs (ε R ν : ℝ) (c : D.Index) (x : E) :
    D.P1 ε R ν (c, D.signs x) x = D.f ε R c x + ν * D.absSum x := by
  rw [D.P1_apply]
  congr 2
  exact Finset.sum_congr rfl fun v _ => by
    simp only [signs]
    rw [sign_mul_eq, sign_mul_eq]

omit [DecidableEq X] in
theorem mem_poly_P1 {ε R ν : ℝ} (hν : 0 ≤ ν) {x : E} :
    x ∈ poly (D.P1 ε R ν) ↔ ∀ c, D.f ε R c x + ν * D.absSum x ≤ 1 := by
  constructor
  · intro h c
    rw [← D.P1_signs]
    exact h _
  · rintro h ⟨c, s⟩
    refine le_trans ?_ (h c)
    rw [D.P1_apply]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hν)
    exact Finset.sum_le_sum fun v _ => add_le_add (sign_mul_le _ _) (sign_mul_le _ _)

omit [DecidableEq X] in
theorem f_le_of_mem {ε R ν : ℝ} (hν : 0 ≤ ν) {x : E} (hx : x ∈ poly (D.P1 ε R ν)) (c : D.Index) :
    D.f ε R c x ≤ 1 := by
  have h := (D.mem_poly_P1 hν).1 hx c
  have := mul_nonneg hν (D.absSum_nonneg x)
  linarith

omit [DecidableEq X] in
theorem isCompact_poly {ε R ν : ℝ} (hν : 0 ≤ ν) (hR : 0 < R) : IsCompact (poly (D.P1 ε R ν)) := by
  have hcl : IsClosed (poly (D.P1 ε R ν)) := by
    have h : poly (D.P1 ε R ν) = ⋂ c, {x | D.P1 ε R ν c x ≤ 1} := by
      ext x
      simp [poly]
    rw [h]
    exact isClosed_iInter fun c =>
      isClosed_le (D.P1 ε R ν c).continuous_of_finiteDimensional continuous_const
  set e := (Module.finBasis ℝ E).equivFunL with he
  have hsub : poly (D.P1 ε R ν) ⊆ e.symm '' (univ.pi fun _ => Icc (-R) R) := by
    intro x hx
    refine ⟨e x, fun i _ => ?_, e.symm_apply_apply x⟩
    have h : ∀ b : Bool, (if b then (1 : ℝ) else -1) * (Module.finBasis ℝ E).repr x i ≤ R := by
      intro b
      have h1 := D.f_le_of_mem hν hx (.inr (.inr (i, b)))
      have h2 : R⁻¹ * ((if b then (1 : ℝ) else -1) * (Module.finBasis ℝ E).repr x i) ≤ 1 := h1
      rwa [inv_mul_le_iff₀ hR, mul_one] at h2
    have h1 := h true
    have h2 := h false
    simp only [if_true, one_mul, Bool.false_eq_true, if_false, neg_one_mul] at h1 h2
    change -R ≤ (Module.finBasis ℝ E).repr x i ∧ (Module.finBasis ℝ E).repr x i ≤ R
    exact ⟨by linarith, h1⟩
  exact ((isCompact_univ_pi fun _ => isCompact_Icc).image e.symm.continuous).of_isClosed_subset
    hcl hsub

/-- **The constants of the polytope.**  There are a large box and a small `ν` such that the points of
all simplices are inside, strictly. -/
theorem exists_constants {ε : ℝ} (hε : 0 < ε) (hεμ : ε < D.μ) :
    ∃ R ν : ℝ, 0 < R ∧ 0 < ν ∧ ∀ S, D.Simp S → ∀ c, D.P1 ε R ν c (D.pt S) < 1 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ p : Finset X × Fin (Module.finrank ℝ E),
      |(Module.finBasis ℝ E).repr (D.pt p.1) p.2| ≤ M := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun p : Finset X × Fin (Module.finrank ℝ E) =>
      |(Module.finBasis ℝ E).repr (D.pt p.1) p.2|).bddAbove
    exact ⟨M, fun p => hM ⟨p, rfl⟩⟩
  set R := |M| + 1 with hR
  have hRpos : 0 < R := by positivity
  have hstrict : ∀ S, D.Simp S → ∀ c, D.f ε R c (D.pt S) < 1 := by
    intro S hS c
    have hre : ∀ v, (D.w v (D.pt S)).re ≤ 0 := by
      intro v
      by_cases hv : v ∈ S
      · rw [D.w_pt S hS v hv]
        rfl
      · have := D.re_pt S hS v hv
        linarith [D.μ_pos]
    rcases c with v | p | i
    · change ε⁻¹ * (D.w v (D.pt S)).re < 1
      have := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hε.le) (hre v)
      linarith
    · change (D.w p.1.1 (D.pt S)).re + (D.w p.1.2 (D.pt S)).re + (ε + 1) < 1
      have h : p.1.1 ∉ S ∨ p.1.2 ∉ S := by
        by_contra h
        rw [not_or, not_not, not_not] at h
        refine p.2.2 (D.mono _ S ?_ hS)
        intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact h.1
        · rw [Finset.mem_singleton.1 ha]
          exact h.2
      rcases h with h | h
      · have := D.re_pt S hS _ h
        linarith [hre p.1.2]
      · have := D.re_pt S hS _ h
        linarith [hre p.1.1]
    · change R⁻¹ * ((if i.2 then (1 : ℝ) else -1) * (Module.finBasis ℝ E).repr (D.pt S) i.1) < 1
      rw [inv_mul_lt_iff₀ hRpos, mul_one]
      refine (sign_mul_le _ _).trans_lt ?_
      have := hM (S, i.1)
      linarith [le_abs_self M]
  have h : ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ p : Finset X × (D.Index × (X → Bool × Bool)),
      D.Simp p.1 → D.P1 ε R ν p.2 (D.pt p.1) < 1 := by
    refine eventually_all.2 fun p => ?_
    by_cases hS : D.Simp p.1
    · have hc : Continuous fun ν : ℝ => D.P1 ε R ν p.2 (D.pt p.1) := by
        simp only [D.P1_apply]
        fun_prop
      have h0 : D.P1 ε R 0 p.2 (D.pt p.1) < 1 := by
        rw [D.P1_apply, zero_mul, add_zero]
        exact hstrict _ hS _
      filter_upwards [((hc.tendsto 0).eventually_lt_const h0).filter_mono nhdsWithin_le_nhds]
        with ν hν _
      exact hν
    · exact Eventually.of_forall fun _ h => absurd h hS
  obtain ⟨ν, hν, hνpos⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨R, ν, hRpos, hνpos, fun S hS c => hν (S, c) hS⟩

/-- **Property (B).**  No point of the polytope has two vertices that are not joined with both real
parts `≥ 0`. -/
theorem not_both_nonneg {ε R ν : ℝ} (hε : 0 < ε) (hν : 0 ≤ ν) {x : E} (hx : x ∈ poly (D.P1 ε R ν))
    {v u : X} (hvu : v ≠ u) (h : ¬ D.Simp {v, u}) :
    ¬ (0 ≤ (D.w v x).re ∧ 0 ≤ (D.w u x).re) := by
  rintro ⟨h1, h2⟩
  have h3 := D.f_le_of_mem hν hx (.inr (.inl ⟨(v, u), hvu, h⟩))
  change (D.w v x).re + (D.w u x).re + (ε + 1) ≤ 1 at h3
  linarith

/-! ## The faces -/

/-- The vertices of the polytope. -/
abbrev Vtx (ε R ν : ℝ) : Finset E := vertices (D.P1 ε R ν)

/-- A face lies on the plane of `v`. -/
def OnPlane (v : X) (r : Finset E) : Prop := ∀ x ∈ r, D.w v x = 0

/-- The signs `s` with the sign of the real (`b = true`) or imaginary part at `u` changed. -/
def flip (u : X) (b : Bool) (s : X → Bool × Bool) : X → Bool × Bool :=
  Function.update s u (if b then (!(s u).1, (s u).2) else ((s u).1, !(s u).2))

omit [FiniteDimensional ℝ E] [Fintype X] in
theorem sign_not (a : Bool) : (if (!a) then (1 : ℝ) else -1) = -(if a then (1 : ℝ) else -1) := by
  cases a <;> simp

theorem P1_flip (ε R ν : ℝ) (c : D.Index) (s : X → Bool × Bool) (u : X) (b : Bool) (x : E) :
    D.P1 ε R ν (c, flip u b s) x = D.P1 ε R ν (c, s) x -
      2 * ν * ((if (if b then (s u).1 else (s u).2) then (1 : ℝ) else -1) *
        (if b then (D.w u x).re else (D.w u x).im)) := by
  rw [D.P1_apply, D.P1_apply]
  set g : (X → Bool × Bool) → X → ℝ := fun s v =>
    (if (s v).1 then (1 : ℝ) else -1) * (D.w v x).re +
      (if (s v).2 then (1 : ℝ) else -1) * (D.w v x).im with hg
  change D.f ε R c x + ν * ∑ v, g (flip u b s) v = D.f ε R c x + ν * ∑ v, g s v - _
  have h : ∑ v, g (flip u b s) v = ∑ v, g s v + (g (flip u b s) u - g s u) := by
    rw [← Finset.add_sum_erase _ (g (flip u b s)) (Finset.mem_univ u),
      ← Finset.add_sum_erase _ (g s) (Finset.mem_univ u)]
    have : ∑ v ∈ Finset.univ.erase u, g (flip u b s) v = ∑ v ∈ Finset.univ.erase u, g s v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [hg, flip, Function.update_of_ne (Finset.ne_of_mem_erase hv)]
    rw [this]
    ring
  have h2 : g (flip u b s) u - g s u = -2 *
      ((if (if b then (s u).1 else (s u).2) then (1 : ℝ) else -1) *
        (if b then (D.w u x).re else (D.w u x).im)) := by
    cases b
    · simp only [hg, flip, Function.update_self, Bool.false_eq_true, if_false, sign_not]
      ring
    · simp only [hg, flip, Function.update_self, if_true, sign_not]
      ring
  rw [h, h2]
  ring

/-- If a constraint is `1` at a point of the polytope, its signs are the signs of `w` there. -/
theorem sign_of_active {ε R ν : ℝ} (hν : 0 < ν) {x : E} (hx : x ∈ poly (D.P1 ε R ν))
    (c : D.Index) (s : X → Bool × Bool) (h : D.P1 ε R ν (c, s) x = 1) (u : X) (b : Bool) :
    (if (if b then (s u).1 else (s u).2) then (1 : ℝ) else -1) *
        (if b then (D.w u x).re else (D.w u x).im)
      = |if b then (D.w u x).re else (D.w u x).im| := by
  have h1 := (D.mem_poly_P1 hν.le).1 hx c
  rw [D.P1_apply, absSum] at *
  have h2 : ∑ v, (|(D.w v x).re| + |(D.w v x).im|) ≤
      ∑ v, ((if (s v).1 then (1 : ℝ) else -1) * (D.w v x).re +
        (if (s v).2 then (1 : ℝ) else -1) * (D.w v x).im) :=
    le_of_mul_le_mul_left (by linarith) hν
  have h3 : ∀ v ∈ Finset.univ, (if (s v).1 then (1 : ℝ) else -1) * (D.w v x).re +
      (if (s v).2 then (1 : ℝ) else -1) * (D.w v x).im ≤ |(D.w v x).re| + |(D.w v x).im| :=
    fun v _ => add_le_add (sign_mul_le _ _) (sign_mul_le _ _)
  have h4 := (Finset.sum_eq_sum_iff_of_le h3).1 (le_antisymm (Finset.sum_le_sum h3) h2) u
    (Finset.mem_univ u)
  have h5 := sign_mul_le (s u).1 (D.w u x).re
  have h6 := sign_mul_le (s u).2 (D.w u x).im
  cases b
  · simp only [Bool.false_eq_true, if_false]
    linarith
  · simp only [if_true]
    linarith

/-! ## Zero sets of signed functions on a hull -/

omit [FiniteDimensional ℝ E] [Fintype X] [DecidableEq X] in
/-- A point of a hull where a nonnegative affine function vanishes lies in the hull of the points
where it vanishes. -/
theorem mem_convexHull_zero {V : Finset E} (u : E →ᵃ[ℝ] ℝ) (hu : ∀ v ∈ V, 0 ≤ u v) {x : E}
    (hx : x ∈ convexHull ℝ (V : Set E)) (h0 : u x = 0) :
    x ∈ convexHull ℝ {v | v ∈ V ∧ u v = 0} := by
  classical
  rw [Finset.convexHull_eq] at hx
  obtain ⟨c, hc0, hc1, hc⟩ := hx
  have hx' : x = ∑ v ∈ V, c v • v := by
    rw [← hc, Finset.centerMass_eq_of_sum_1 _ _ hc1]
    rfl
  have hu0 : ∑ v ∈ V, c v * u v = 0 := by
    have := affine_sum u V c (fun v => v) hc1
    rw [← hx', h0] at this
    exact this.symm
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun v hv => mul_nonneg (hc0 v hv) (hu v hv)).1 hu0
  have hcz : ∀ v ∈ V, u v ≠ 0 → c v = 0 := fun v hv h => (mul_eq_zero.1 (hz v hv)).resolve_right h
  have hf1 : ∑ v ∈ V.filter (fun v => u v = 0), c v = 1 := by
    rw [Finset.sum_filter_of_ne fun v hv h => by_contra fun h' => h (hcz v hv h'), hc1]
  have hfx : x = ∑ v ∈ V.filter (fun v => u v = 0), c v • v := by
    rw [hx', Finset.sum_filter_of_ne fun v hv h => by_contra fun h' => h (by
      rw [hcz v hv h', zero_smul])]
  rw [hfx]
  refine (convex_convexHull ℝ _).sum_mem (fun v hv => hc0 v (Finset.mem_filter.1 hv).1) hf1
    fun v hv => subset_convexHull ℝ _ (Finset.mem_filter.1 hv)

/-! ## The planes of a simplex cut with the polytope -/

/-- The constraints of the polytope together with `w v = 0` for `v ∈ S`. -/
def cons (ε R ν : ℝ) (S : Finset X) :
    (D.Index × (X → Bool × Bool)) ⊕ (S × Bool × Bool) → E →ᵃ[ℝ] ℝ :=
  Sum.elim (D.P1 ε R ν) fun p =>
    (if p.2.2 then (1 : ℝ) else -1) • (if p.2.1 then D.re p.1.1 else D.im p.1.1) +
      AffineMap.const ℝ E 1

omit [DecidableEq X] in
theorem mem_poly_cons {ε R ν : ℝ} {S : Finset X} {x : E} :
    x ∈ poly (D.cons ε R ν S) ↔ x ∈ poly (D.P1 ε R ν) ∧ ∀ v ∈ S, D.w v x = 0 := by
  constructor
  · intro h
    refine ⟨fun c => h (.inl c), fun v hv => ?_⟩
    have h1 := h (.inr (⟨v, hv⟩, true, true))
    have h2 := h (.inr (⟨v, hv⟩, true, false))
    have h3 := h (.inr (⟨v, hv⟩, false, true))
    have h4 := h (.inr (⟨v, hv⟩, false, false))
    simp only [cons, Sum.elim_inr, if_true, Bool.false_eq_true, if_false, AffineMap.coe_add,
      Pi.add_apply, AffineMap.coe_smul, Pi.smul_apply, AffineMap.const_apply, smul_eq_mul, one_mul,
      neg_one_mul, re_apply, im_apply] at h1 h2 h3 h4
    exact Complex.ext (show (D.w v x).re = 0 by linarith) (show (D.w v x).im = 0 by linarith)
  · rintro ⟨h, hw⟩ (c | ⟨⟨v, hv⟩, a, b⟩)
    · exact h c
    · have h0 : (if a then D.re v else D.im v) x = 0 := by
        cases a <;> simp [hw v hv]
      simp only [cons, Sum.elim_inr, AffineMap.coe_add, Pi.add_apply, AffineMap.coe_smul,
        Pi.smul_apply, AffineMap.const_apply, h0, smul_zero, zero_add, le_refl]

omit [DecidableEq X] in
theorem isCompact_cons {ε R ν : ℝ} (hc : IsCompact (poly (D.P1 ε R ν))) (S : Finset X) :
    IsCompact (poly (D.cons ε R ν S)) := by
  refine hc.of_isClosed_subset ?_ fun x hx => (D.mem_poly_cons.1 hx).1
  have h : poly (D.cons ε R ν S) = ⋂ c, {x | D.cons ε R ν S c x ≤ 1} := by
    ext x
    simp [poly]
  rw [h]
  exact isClosed_iInter fun c =>
    isClosed_le (D.cons ε R ν S c).continuous_of_finiteDimensional continuous_const

/-- The faces of the polytope that lie on all planes of `S`. -/
abbrev PFace (ε R ν : ℝ) (S : Finset X) : Type _ :=
  {r : Face (D.P1 ε R ν) // ∀ v ∈ S, D.OnPlane v r.1}

variable {ε R ν : ℝ}

omit [DecidableEq X] in
theorem hull_face_subset {S : Finset X} (r : D.PFace ε R ν S) :
    convexHull ℝ (r.1.1 : Set E) ⊆ poly (D.cons ε R ν S) :=
  convexHull_min (fun u hu => D.mem_poly_cons.2
    ⟨mem_poly_of_mem_vertices _ (subset_of_isProperFace _ r.1.2 hu), fun v hv => r.2 v hv u hu⟩)
    (convex_poly _)

omit [DecidableEq X] in
/-- A point of the polytope at which the mean of a face is `1` lies on the face. -/
theorem mem_hull_of_meanOn (hc : IsCompact (poly (D.P1 ε R ν))) (r : Face (D.P1 ε R ν)) {x : E}
    (hx : x ∈ poly (D.P1 ε R ν)) (h : meanOn (D.P1 ε R ν) r.1 x = 1) :
    x ∈ convexHull ℝ (r.1 : Set E) := by
  set l := D.P1 ε R ν with hl
  have hne := activeOn_nonempty l r.2
  set u : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E 1 - meanOn l r.1 with hu
  have hux : ∀ y, u y = 1 - meanOn l r.1 y := fun y => rfl
  have h1 := mem_convexHull_zero (V := vertices l) u
    (fun v hv => by rw [hux]; linarith [meanOn_le l hne (mem_poly_of_mem_vertices l hv)])
    (by rw [convexHull_vertices l hc]; exact hx) (by rw [hux, h, sub_self])
  refine convexHull_mono (fun v hv => ?_) h1
  have h2 : meanOn l r.1 v = 1 := by
    have := hv.2
    rw [hux] at this
    linarith
  exact ((polyFaces l).eq_iff r v hv.1).1 h2

/-- **The faces of the plane cut with the polytope**, as data for the cutting lemma. -/
def planeFaces (hc : IsCompact (poly (D.P1 ε R ν))) (S : Finset X) (hS : D.Simp S)
    (hpt : ∀ c, D.P1 ε R ν c (D.pt S) < 1) :
    Faces (vertices (D.cons ε R ν S)) (D.PFace ε R ν S) where
  r r := r.1.1
  m r := meanOn (D.P1 ε R ν) r.1.1
  sub r u hu := by
    have hsub := D.hull_face_subset r
    have h1 : u ∈ (poly (D.P1 ε R ν)).extremePoints ℝ :=
      (finite_extremePoints _).mem_toFinset.1 (subset_of_isProperFace _ r.1.2 hu)
    refine (finite_extremePoints _).mem_toFinset.2 ?_
    refine inter_extremePoints_subset_extremePoints_of_subset
      (B := poly (D.cons ε R ν S)) (A := poly (D.P1 ε R ν)) (fun y hy => (D.mem_poly_cons.1 hy).1)
      ⟨hsub (subset_convexHull ℝ _ hu), h1⟩
  le r v hv := meanOn_le _ (activeOn_nonempty _ r.1.2)
    (D.mem_poly_cons.1 (mem_poly_of_mem_vertices _ hv)).1
  eq_iff r v hv := by
    constructor
    · intro h
      have hvP := (D.mem_poly_cons.1 (mem_poly_of_mem_vertices _ hv)).1
      have h1 := D.mem_hull_of_meanOn hc r.1 hvP h
      have h2 : v ∈ (poly (D.cons ε R ν S)).extremePoints ℝ :=
        (finite_extremePoints _).mem_toFinset.1 hv
      have h3 : v ∈ (convexHull ℝ (r.1.1 : Set E)).extremePoints ℝ :=
        inter_extremePoints_subset_extremePoints_of_subset (D.hull_face_subset r) ⟨h1, h2⟩
      exact extremePoints_convexHull_subset h3
    · intro h
      exact ((polyFaces (D.P1 ε R ν)).eq_iff r.1 v (subset_of_isProperFace _ r.1.2 h)).2 h
  nonempty r := r.1.2.2.1
  proper r h := by
    have h1 : D.pt S ∈ poly (D.cons ε R ν S) :=
      D.mem_poly_cons.2 ⟨fun c => (hpt c).le, D.w_pt S hS⟩
    rw [← convexHull_vertices _ (D.isCompact_cons hc S)] at h1
    have h2 := convexHull_mono (Finset.coe_subset.2 h) h1
    obtain ⟨c, hcr⟩ := activeOn_nonempty _ r.1.2
    have h3 : (r.1.1 : Set E) ⊆ D.P1 ε R ν c ⁻¹' {1} := fun u hu => (mem_activeOn _).1 hcr u hu
    have h4 := convexHull_min h3 ((convex_singleton (1 : ℝ)).affine_preimage _) h2
    exact (hpt c).ne h4
  inj _ _ h := Subtype.ext (Subtype.ext h)
  inter r r' _ h := by
    obtain ⟨q, hq⟩ := (polyFaces (D.P1 ε R ν)).inter r.1 r'.1 h
    change q.1 = r.1.1 ∩ r'.1.1 at hq
    refine ⟨⟨q, fun v hv x hx => r.2 v hv x ?_⟩, hq⟩
    rw [hq] at hx
    exact Finset.mem_of_mem_inter_left hx

/-! ## The statement (F) -/

/-- The dimension of a face. -/
def dim (r : Face (D.P1 ε R ν)) : ℕ := (polyFaces (D.P1 ε R ν)).dim r

/-- The function `g` of the face, for the constants `c i = t ^ (i + 1)`.  The mirror of the face is
its zero set. -/
def gfun (t : ℝ) (r : Face (D.P1 ε R ν)) (x : E) : ℝ :=
  1 - t ^ (D.dim r + 1) - meanOn (D.P1 ε R ν) r.1 x

/-- **The part of a face on the planes of `S` is a face**, and a point of the face on the planes lies
in its hull (`lem:faces`). -/
theorem exists_face_on_planes (hν : 0 < ν) (hc : IsCompact (poly (D.P1 ε R ν))) (S : Finset X)
    (q : Face (D.P1 ε R ν)) :
    ∃ R' : Finset E, R' ⊆ q.1 ∧ (∀ v ∈ S, D.OnPlane v R') ∧
      (∀ x ∈ convexHull ℝ (q.1 : Set E), (∀ v ∈ S, D.w v x = 0) → x ∈ convexHull ℝ (R' : Set E)) ∧
      (R'.Nonempty → IsProperFace (D.P1 ε R ν) R') := by
  classical
  set l := D.P1 ε R ν with hl
  have := Fintype.ofFinite (D.Index × (X → Bool × Bool))
  obtain ⟨⟨T, hT, hqT⟩, -, hp⟩ := q.2
  obtain ⟨⟨c, s⟩, hcr⟩ := activeOn_nonempty _ q.2
  have hcs := (mem_activeOn _).1 hcr
  set T' : Set (D.Index × (X → Bool × Bool)) :=
    T ∪ {j | ∃ u ∈ S, ∃ b : Bool, j = (c, flip u b s)} with hT'
  have hqP : convexHull ℝ (q.1 : Set E) ⊆ poly l :=
    convexHull_min (fun u hu => mem_poly_of_mem_vertices _ (subset_of_isProperFace _ q.2 hu))
      (convex_poly _)
  have hsub : faceOf l T' ⊆ q.1 := by
    intro v hv
    rw [hqT]
    rw [mem_faceOf] at hv ⊢
    exact ⟨hv.1, fun j hj => hv.2 j (Or.inl hj)⟩
  have hplane : ∀ u ∈ S, D.OnPlane u (faceOf l T') := by
    intro u hu x hx
    have hxq : x ∈ q.1 := hsub hx
    have hxv := (mem_faceOf l).1 hx
    have hxP := mem_poly_of_mem_vertices l hxv.1
    have key : ∀ b : Bool, (if b then (D.w u x).re else (D.w u x).im) = 0 := by
      intro b
      have h1 := hxv.2 (c, flip u b s) (Or.inr ⟨u, hu, b, rfl⟩)
      rw [hl, D.P1_flip, D.sign_of_active hν hxP c s (hcs x hxq) u b, ← hl, hcs x hxq] at h1
      have h2 : ν * |if b then (D.w u x).re else (D.w u x).im| = 0 := by linarith
      exact abs_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hν.ne')
    exact Complex.ext (key true) (key false)
  have hone : ∀ x ∈ convexHull ℝ (q.1 : Set E), ∀ j : D.Index × (X → Bool × Bool),
      (∀ v ∈ q.1, l j v = 1) → l j x = 1 := by
    intro x hx j hj
    have : (q.1 : Set E) ⊆ l j ⁻¹' {1} := fun u hu => hj u hu
    exact convexHull_min this ((convex_singleton (1 : ℝ)).affine_preimage _) hx
  have hhull : ∀ x ∈ convexHull ℝ (q.1 : Set E), (∀ v ∈ S, D.w v x = 0) →
      x ∈ convexHull ℝ (faceOf l T' : Set E) := by
    intro x hx hx0
    have hT'x : ∀ j ∈ T', l j x = 1 := by
      rintro j (hj | ⟨u, hu, b, rfl⟩)
      · refine hone x hx j fun v hv => ?_
        rw [hqT] at hv
        exact ((mem_faceOf l).1 hv).2 j hj
      · have h0 : (if b then (D.w u x).re else (D.w u x).im) = 0 := by
          cases b <;> simp [hx0 u hu]
        rw [hl, D.P1_flip, h0, mul_zero, mul_zero, sub_zero, ← hl]
        exact hone x hx _ hcs
    set t := T'.toFinite.toFinset with ht
    set g : E →ᵃ[ℝ] ℝ := ∑ j ∈ t, (AffineMap.const ℝ E 1 - l j) with hg
    have hgx : ∀ y, g y = ∑ j ∈ t, (1 - l j y) := fun y => by
      rw [hg, sum_apply']
      rfl
    have h1 := mem_convexHull_zero (V := vertices l) g
      (fun v hv => by
        rw [hgx]
        exact Finset.sum_nonneg fun j _ => sub_nonneg.2 (mem_poly_of_mem_vertices l hv j))
      (by rw [convexHull_vertices l hc]; exact hqP hx)
      (by
        rw [hgx]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [hT'x j (T'.toFinite.mem_toFinset.1 hj), sub_self])
    refine convexHull_mono (fun v hv => ?_) h1
    refine (mem_faceOf l).2 ⟨hv.1, fun j hj => ?_⟩
    have h2 := hv.2
    rw [hgx] at h2
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      sub_nonneg.2 (mem_poly_of_mem_vertices l hv.1 j)).1 h2 j (T'.toFinite.mem_toFinset.2 hj)
    linarith
  refine ⟨faceOf l T', hsub, hplane, hhull, fun hne => ⟨⟨T', ?_, rfl⟩, hne, fun h => ?_⟩⟩
  · exact hT.mono subset_union_left
  · exact hp (h.trans hsub)

/-- A face of the polytope that does not lie on the planes of `S` is not met by the cut planes. -/
theorem eventually_off_plane (hν : 0 < ν)
    (hc : IsCompact (poly (D.P1 ε R ν))) (S : Finset X) (hS : D.Simp S)
    (hpt : ∀ c, D.P1 ε R ν c (D.pt S) < 1) (q : Face (D.P1 ε R ν))
    (hq : ¬ ∀ v ∈ S, D.OnPlane v q.1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ poly (D.cons ε R ν S),
      (∀ r : D.PFace ε R ν S, 0 ≤ D.gfun t r.1 x) → 0 < D.gfun t q x := by
  classical
  set l := D.P1 ε R ν with hl
  set V := vertices (D.cons ε R ν S) with hV
  have hVP : ∀ v ∈ V, v ∈ poly l := fun v hv =>
    (D.mem_poly_cons.1 (mem_poly_of_mem_vertices _ hv)).1
  have hVS : ∀ v ∈ V, ∀ u ∈ S, D.w u v = 0 := fun v hv =>
    (D.mem_poly_cons.1 (mem_poly_of_mem_vertices _ hv)).2
  have hull : convexHull ℝ (V : Set E) = poly (D.cons ε R ν S) :=
    convexHull_vertices _ (D.isCompact_cons hc S)
  set d : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E 1 - meanOn l q.1 with hd
  have hd0 : ∀ v ∈ V, 0 ≤ d v := fun v hv => by
    change 0 ≤ 1 - meanOn l q.1 v
    linarith [meanOn_le l (activeOn_nonempty l q.2) (hVP v hv)]
  obtain ⟨R', hR'q, hR'S, hR'hull, hR'face⟩ := D.exists_face_on_planes hν hc S q
  have hdq : ∀ v ∈ V, d v = 0 → v ∈ R' := by
    intro v hv h
    change 1 - meanOn l q.1 v = 0 at h
    have h1 := D.mem_hull_of_meanOn hc q (hVP v hv) (by rw [← hl]; linarith)
    have h2 := hR'hull v h1 (hVS v hv)
    have h3 : v ∈ (poly (D.cons ε R ν S)).extremePoints ℝ :=
      (finite_extremePoints _).mem_toFinset.1 hv
    have h4 : convexHull ℝ (R' : Set E) ⊆ poly (D.cons ε R ν S) := by
      refine convexHull_min (fun u hu => D.mem_poly_cons.2 ⟨?_, fun w hw => hR'S w hw u hu⟩)
        (convex_poly _)
      exact mem_poly_of_mem_vertices _ (subset_of_isProperFace _ q.2 (hR'q hu))
    have h5 : v ∈ (convexHull ℝ (R' : Set E)).extremePoints ℝ :=
      inter_extremePoints_subset_extremePoints_of_subset h4 ⟨h2, h3⟩
    exact extremePoints_convexHull_subset h5
  rcases R'.eq_empty_or_nonempty with he | hne
  · have hpos : ∀ v ∈ V, d v = 0 → (AffineMap.const ℝ E (1 : ℝ)) v = 0 := fun v hv h => by
      have := hdq v hv h
      rw [he] at this
      exact absurd this (Finset.notMem_empty v)
    obtain ⟨C, hC, h⟩ := exists_le_mul_of_zero (V := V) (AffineMap.const ℝ E (1 : ℝ)) d
      (fun _ _ => zero_le_one) hd0 hpos
    filter_upwards [eventually_mul_pow_lt C (a := 0) (b := D.dim q + 1) (by omega)] with t ht x hx _
    have h1 := h x (by rw [hull]; exact hx)
    change (1 : ℝ) ≤ C * (1 - meanOn l q.1 x) at h1
    rw [pow_zero] at ht
    unfold gfun
    rw [← hl]
    by_contra hh
    have : C * (1 - meanOn l q.1 x) ≤ C * t ^ (D.dim q + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [not_lt.1 hh]) hC.le
    linarith
  · have hface := hR'face hne
    set q' : D.PFace ε R ν S := ⟨⟨R', hface⟩, hR'S⟩ with hq'
    have hlt : D.dim q'.1 < D.dim q := by
      refine (polyFaces l).dim_lt (Finset.ssubset_iff_subset_ne.2 ⟨hR'q, fun e => hq ?_⟩)
      change R' = q.1 at e
      exact e ▸ hR'S
    set d' : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E 1 - meanOn l R' with hd'
    have hd'0 : ∀ v ∈ V, 0 ≤ d' v := fun v hv => by
      change 0 ≤ 1 - meanOn l R' v
      linarith [meanOn_le l (activeOn_nonempty l hface) (hVP v hv)]
    have hzero : ∀ v ∈ V, d v = 0 → d' v = 0 := by
      intro v hv h
      have hvR := hdq v hv h
      change 1 - meanOn l R' v = 0
      have := ((polyFaces l).eq_iff q'.1 v (subset_of_isProperFace l hface hvR)).2 hvR
      change meanOn l R' v = 1 at this
      rw [this, sub_self]
    obtain ⟨C, hC, h⟩ := exists_le_mul_of_zero (V := V) d' d hd'0 hd0 hzero
    filter_upwards [eventually_mul_pow_lt C (a := D.dim q'.1 + 1) (b := D.dim q + 1)
      (by omega)] with t ht x hx hall
    have h1 := h x (by rw [hull]; exact hx)
    change 1 - meanOn l R' x ≤ C * (1 - meanOn l q.1 x) at h1
    have h2 := hall q'
    unfold gfun at h2 ⊢
    rw [← hl] at h2 ⊢
    change 0 ≤ 1 - t ^ (D.dim q'.1 + 1) - meanOn l R' x at h2
    by_contra hh
    have : C * (1 - meanOn l q.1 x) ≤ C * t ^ (D.dim q + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [not_lt.1 hh]) hC.le
    linarith

/-- **For a chain of faces whose largest lies on the planes of `S`, there is a point of these planes
on exactly the mirrors of the chain** (statement (F)). -/
theorem eventually_point_of_chain (hν : 0 < ν) (hc : IsCompact (poly (D.P1 ε R ν)))
    (S : Finset X) (hS : D.Simp S) (hpt : ∀ c, D.P1 ε R ν c (D.pt S) < 1) {j : ℕ}
    (s : Fin (j + 1) → Face (D.P1 ε R ν)) (hs : ∀ a b, a < b → (s a).1 ⊂ (s b).1)
    (hlast : ∀ v ∈ S, D.OnPlane v (s (Fin.last j)).1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ x ∈ poly (D.cons ε R ν S),
      (∀ a, D.gfun t (s a) x = 0) ∧ ∀ q, (∀ a, q ≠ s a) → 0 < D.gfun t q x := by
  classical
  have hon : ∀ a, ∀ v ∈ S, D.OnPlane v (s a).1 := by
    intro a v hv x hx
    rcases (Fin.le_last a).lt_or_eq with h | h
    · exact hlast v hv x ((hs _ _ h).subset hx)
    · rw [h] at hx
      exact hlast v hv x hx
  set F := D.planeFaces hc S hS hpt with hF
  set s' : Fin (j + 1) → D.PFace ε R ν S := fun a => ⟨s a, hon a⟩ with hs'
  have hch : F.IsChain s' := fun a b h => hs a b h
  have h1 := F.eventually_exists_point_of_chain s' hch
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ q : Face (D.P1 ε R ν), (¬ ∀ v ∈ S, D.OnPlane v q.1) →
      ∀ x ∈ poly (D.cons ε R ν S),
        (∀ r : D.PFace ε R ν S, 0 ≤ D.gfun t r.1 x) → 0 < D.gfun t q x := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : ∀ v ∈ S, D.OnPlane v q.1
    · exact Eventually.of_forall fun _ h => absurd hq h
    · filter_upwards [D.eventually_off_plane hν hc S hS hpt q hq] with t ht _
      exact ht
  filter_upwards [h1, h2] with t h1 h2
  obtain ⟨x, hx, heq, hlt⟩ := h1
  rw [convexHull_vertices _ (D.isCompact_cons hc S)] at hx
  have hdim : ∀ r : D.PFace ε R ν S, F.dim r = D.dim r.1 := fun r => rfl
  have hg : ∀ r : D.PFace ε R ν S, (∀ a, r ≠ s' a) → 0 < D.gfun t r.1 x := by
    intro r hr
    have := hlt r hr
    rw [hdim] at this
    change meanOn (D.P1 ε R ν) r.1.1 x < 1 - t ^ (D.dim r.1 + 1) at this
    unfold gfun
    linarith
  have hg0 : ∀ a, D.gfun t (s a) x = 0 := by
    intro a
    have := heq a
    rw [hdim] at this
    change meanOn (D.P1 ε R ν) (s a).1 x = 1 - t ^ (D.dim (s a) + 1) at this
    unfold gfun
    linarith
  have hall : ∀ r : D.PFace ε R ν S, 0 ≤ D.gfun t r.1 x := by
    intro r
    by_cases hr : ∀ a, r ≠ s' a
    · exact (hg r hr).le
    · rw [not_forall] at hr
      obtain ⟨a, ha⟩ := hr
      rw [not_not] at ha
      rw [ha]
      exact (hg0 a).ge
  refine ⟨x, hx, hg0, fun q hq => ?_⟩
  by_cases hqS : ∀ v ∈ S, D.OnPlane v q.1
  · exact hg ⟨q, hqS⟩ fun a h => hq a (congrArg Subtype.val h)
  · exact h2 q hqS x hx hall

/-- **The mirrors that meet at a point of the planes of `S` form a chain of faces on these planes**
(statement (F), the converse). -/
theorem eventually_chain_on_planes (hν : 0 < ν) (hc : IsCompact (poly (D.P1 ε R ν)))
    (S : Finset X) (hS : D.Simp S) (hpt : ∀ c, D.P1 ε R ν c (D.pt S) < 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ poly (D.cons ε R ν S), (∀ q, 0 ≤ D.gfun t q x) →
      (∀ q, D.gfun t q x = 0 → ∀ v ∈ S, D.OnPlane v q.1) ∧
        ∀ q q', D.gfun t q x = 0 → D.gfun t q' x = 0 → q.1 ⊆ q'.1 ∨ q'.1 ⊆ q.1 := by
  classical
  have h1 := (polyFaces (D.P1 ε R ν)).eventually_chain
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ q : Face (D.P1 ε R ν), (¬ ∀ v ∈ S, D.OnPlane v q.1) →
      ∀ x ∈ poly (D.cons ε R ν S),
        (∀ r : D.PFace ε R ν S, 0 ≤ D.gfun t r.1 x) → 0 < D.gfun t q x := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : ∀ v ∈ S, D.OnPlane v q.1
    · exact Eventually.of_forall fun _ h => absurd hq h
    · filter_upwards [D.eventually_off_plane hν hc S hS hpt q hq] with t ht _
      exact ht
  filter_upwards [h1, h2] with t h1 h2 x hx hall
  refine ⟨fun q hq => ?_, fun q q' hq hq' => ?_⟩
  · by_contra h
    exact (h2 q h x hx fun r => hall r.1).ne' hq
  · have hxP : x ∈ convexHull ℝ (vertices (D.P1 ε R ν) : Set E) := by
      rw [convexHull_vertices _ hc]
      exact (D.mem_poly_cons.1 hx).1
    have e : ∀ r, D.gfun t r x = 0 → (polyFaces (D.P1 ε R ν)).m r x =
        1 - t ^ ((polyFaces (D.P1 ε R ν)).dim r + 1) := by
      intro r h
      change meanOn (D.P1 ε R ν) r.1 x = 1 - t ^ (D.dim r + 1)
      unfold gfun at h
      linarith
    refine h1 x hxP (fun r => ?_) q q' (e q hq) (e q' hq')
    change meanOn (D.P1 ε R ν) r.1 x ≤ 1 - t ^ (D.dim r + 1)
    have := hall r
    unfold gfun at this
    linarith

/-- **The functions of a chain and of the planes are independent.** -/
theorem surjective_chain_planes (hc : IsCompact (poly (D.P1 ε R ν)))
    (S : Finset X) (hS : D.Simp S) (hpt : ∀ c, D.P1 ε R ν c (D.pt S) < 1) {j : ℕ}
    (s : Fin (j + 1) → Face (D.P1 ε R ν)) (hs : ∀ a b, a < b → (s a).1 ⊂ (s b).1)
    (hon : ∀ a, ∀ v ∈ S, D.OnPlane v (s a).1) (α : Fin (j + 1) → ℝ) (β : X → ℂ) :
    ∃ x, (∀ a, (meanOn (D.P1 ε R ν) (s a).1).linear x = α a) ∧
      ∀ v ∈ S, (D.w v).linear x = β v := by
  classical
  set F := D.planeFaces hc S hS hpt with hF
  set s' : Fin (j + 1) → D.PFace ε R ν S := fun a => ⟨s a, hon a⟩ with hs'
  have hch : F.IsChain s' := fun a b h => hs a b h
  set M : E →ₗ[ℝ] (Fin (j + 1) → ℝ) :=
    LinearMap.pi fun a => (meanOn (D.P1 ε R ν) (s a).1).linear with hM
  set K : Submodule ℝ E := ⨅ v ∈ S, LinearMap.ker (D.w v).linear with hK
  have htop : K.map M = ⊤ := by
    by_contra h
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    set g : Fin (j + 1) → ℝ := fun a => f (fun b => if a = b then 1 else 0) with hg
    have hfg : ∀ y, f y = ∑ a, g a * y a := by
      intro y
      rw [LinearMap.pi_apply_eq_sum_univ f y]
      exact Finset.sum_congr rfl fun a _ => by rw [smul_eq_mul, mul_comm]
    have h0 := F.eq_zero_of_sum_chain s' hch g fun y hy z hz => by
      rw [convexHull_vertices _ (D.isCompact_cons hc S)] at hy hz
      have hyz : y - z ∈ K := by
        simp only [hK, Submodule.mem_iInf, LinearMap.mem_ker]
        intro v hv
        have h3 := (D.w v).linearMap_vsub y z
        rw [vsub_eq_sub, vsub_eq_sub] at h3
        rw [h3, (D.mem_poly_cons.1 hy).2 v hv, (D.mem_poly_cons.1 hz).2 v hv, sub_self]
      have h4 := LinearMap.mem_ker.1 (hle (Submodule.mem_map_of_mem (f := M) hyz))
      rwa [hfg] at h4
    refine hf (LinearMap.ext fun y => ?_)
    rw [hfg]
    simp [h0]
  obtain ⟨x₁, h1⟩ := D.surj S hS β
  obtain ⟨x₂, h2⟩ := D.surj S hS 0
  have he : ∀ v ∈ S, (D.w v).linear (x₁ - x₂) = β v := by
    intro v hv
    have h3 := (D.w v).linearMap_vsub x₁ x₂
    rw [vsub_eq_sub, vsub_eq_sub] at h3
    rw [h3, h1 v hv, h2 v hv, Pi.zero_apply, sub_zero]
  obtain ⟨z, hz, hzM⟩ : α - M (x₁ - x₂) ∈ K.map M := by
    rw [htop]
    exact Submodule.mem_top
  refine ⟨x₁ - x₂ + z, fun a => ?_, fun v hv => ?_⟩
  · have := congrFun (show M (x₁ - x₂ + z) = α by rw [map_add, hzM, add_sub_cancel]) a
    exact this
  · have hz' : (D.w v).linear z = 0 := by
      have : z ∈ K := hz
      simp only [hK, Submodule.mem_iInf, LinearMap.mem_ker] at this
      exact this v hv
    rw [map_add, he v hv, hz', add_zero]

end PlaneData

end SmoothAsphericalDimFour.Geometry
