/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DirectSquare.Relations
public import Mathlib.Tactic.DeriveFintype

/-!
# The list of relations, and two ways to change `d` and `w`

`eqs` is the list of the 27 relations between the nine letters, written as pairs (left side, right
side) so that it makes sense in every monoid.  `Sys z x` says the same for nine elements `x` of a
group; the letter `z` stands for a central element of order two, later `-1`.

If `x` satisfies the relations, one may replace `(d, w)`

* by `(d d e, w w f)`: this will give the two homomorphisms from the ring to itself;
* by (half of `d`) times (half of `e`)⁻¹, and the same for `w`, if `⁅u, half of d⁆` is equal to
  `⁅u, half of e⁆`: this will give their inverses modulo a central idempotent.

Here `(e, f)` is `(1, 1)` or `(c, v)`.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectSquare

open scoped commutatorElement

/-- The nine letters. -/
inductive Gen
  | a | b | u | r | t | c | v | d | w
  deriving DecidableEq, Fintype

/-- The relations, as pairs of words.  The element `t'` is meant to be the inverse of `x t`. -/
def eqs {M : Type*} [Monoid M] (z : M) (x : Gen → M) (t' : M) : List (M × M) :=
  [(x .r * x .t, x .t * x .r),
    (x .r * x .a, x .a * x .r),
    (x .t * (x .a * x .a), x .a * x .t),
    (x .t * x .b, x .b * x .t),
    (x .b * x .r, x .r * (x .b * x .b)),
    (x .a * x .b, x .u * (x .b * x .a)),
    (x .a * x .u, x .u * x .a),
    (x .b * x .u, x .u * x .b),
    (x .t * x .c, x .c * x .c * x .t),
    (x .r * x .c, x .c * x .c * x .r),
    (x .a * x .c, x .c * x .a),
    (x .b * x .c, x .v * (x .c * x .b)),
    (x .b * x .v, x .v * x .b),
    (x .c * x .v, x .v * x .c),
    (x .u * x .v, x .v * x .u),
    (x .t * x .d, x .d * x .d * x .t),
    (x .r * x .d, x .d * x .d * x .r),
    (x .a * x .d, x .d * x .a),
    (x .b * x .d, x .w * (x .d * x .b)),
    (x .b * x .w, x .w * x .b),
    (x .d * x .w, x .w * x .d),
    (x .u * x .w, x .w * x .u),
    (x .c * x .d, x .d * x .c),
    (x .c * x .w, x .w * x .c),
    (x .d * x .v, x .v * x .d),
    (x .u * x .d, x .d * x .u),
    (x .u * (t' * x .c * x .t), z * (t' * x .c * x .t * x .u))]

theorem eqs_map {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) (z : M) (x : Gen → M) (t' : M) :
    eqs (f z) (fun i ↦ f (x i)) (f t') = (eqs z x t').map (Prod.map f f) := by
  simp only [eqs, List.map_cons, List.map_nil, Prod.map, map_mul]

variable {G : Type*} [Group G]

/-- Nine elements of a group satisfy the relations. -/
structure Sys (z : G) (x : Gen → G) : Prop where
  base : Base (x .a) (x .b) (x .u) (x .r) (x .t)
  colC : Column (x .a) (x .b) (x .u) (x .r) (x .t) (x .c) (x .v)
  colD : Column (x .a) (x .b) (x .u) (x .r) (x .t) (x .d) (x .w)
  cross : Cross (x .c) (x .v) (x .d) (x .w)
  ud : Commute (x .u) (x .d)
  uc : x .u * ((x .t)⁻¹ * x .c * x .t) = z * ((x .t)⁻¹ * x .c * x .t * x .u)

theorem sys_iff {z : G} {x : Gen → G} : Sys z x ↔ ∀ p ∈ eqs z x (x .t)⁻¹, p.1 = p.2 := by
  constructor
  · intro S
    simp only [eqs, List.forall_mem_cons]
    exact ⟨S.base.rt, S.base.ra, S.base.ta, S.base.tb, S.base.br, S.base.ab, S.base.au, S.base.bu,
      S.colC.tc, S.colC.rc, S.colC.ac, S.colC.bc, S.colC.bv, S.colC.cv, S.colC.uv,
      S.colD.tc, S.colD.rc, S.colD.ac, S.colD.bc, S.colD.bv, S.colD.cv, S.colD.uv,
      S.cross.cd, S.cross.cw, S.cross.dv, S.ud, S.uc, fun p hp ↦ absurd hp List.not_mem_nil⟩
  · intro h
    simp only [eqs, List.forall_mem_cons] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, c1, c2, c3, c4, c5, c6, c7, d1, d2, d3, d4, d5, d6, d7,
      x1, x2, x3, y1, y2, -⟩ := h
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, ⟨c1, c2, c3, c4, c5, c6, c7⟩,
      ⟨d1, d2, d3, d4, d5, d6, d7⟩, ⟨x1, x2, x3⟩, y1, y2⟩

/-- Homomorphisms respect the relations. -/
theorem Sys.map {H : Type*} [Group H] {z : G} {x : Gen → G} (S : Sys z x) (f : G →* H) :
    Sys (f z) (fun i ↦ f (x i)) := by
  rw [sys_iff] at S ⊢
  have e := eqs_map f z x (x .t)⁻¹
  rw [map_inv] at e
  intro p hp
  have hp' : p ∈ (eqs z x (x .t)⁻¹).map (Prod.map f f) := by rw [← e]; exact hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
  exact congrArg f (S q hq)

namespace Sys

variable {z : G} {x : Gen → G}

theorem comm_uc (S : Sys z x) : ⁅x .u, cj (x .t)⁻¹ (x .c)⁆ = z := by
  apply comm_eq
  rw [cj_apply, inv_inv]
  exact S.uc

theorem u_comm_c (S : Sys z x) (hz : ∀ g : G, Commute z g) (hz2 : z * z = 1) :
    Commute (x .u) (x .c) := by
  have h : Commute (cj (x .t)⁻¹ (x .c)) ⁅x .u, cj (x .t)⁻¹ (x .c)⁆ := by
    rw [S.comm_uc]; exact (hz _).symm
  have k := comm_sq_right h
  rw [S.comm_uc, hz2, S.colC.root_mul_root] at k
  exact commutatorElement_eq_one_iff_commute.mp k

/-- The element `y`. -/
def y (x : Gen → G) : G := ⁅x .u, cj (x .t)⁻¹ (x .d)⁆

theorem y_mul_y (S : Sys z x) : y x * y x = 1 := S.colD.y_mul_y S.base S.ud

/-- The element `y` commutes with all letters. -/
theorem comm_y (S : Sys z x) (hz : ∀ g : G, Commute z g) (hz2 : z * z = 1) (i : Gen) :
    Commute (x i) (y x) := by
  have ha : Commute (x .a) (y x) := S.colD.a_comm_y S.base
  have hb : Commute (x .b) (y x) := S.colD.b_comm_y S.base
  have hd : Commute (x .d) (y x) := S.colD.d_comm_y S.base
  have hc : Commute (x .c) (y x) :=
    comm_right_comm (S.u_comm_c hz hz2).symm (S.cross.root S.base S.colC S.colD).cd
  cases i with
  | a => exact ha
  | b => exact hb
  | u => rw [← S.base.comm_ab]; exact (comm_right_comm ha.symm hb.symm).symm
  | r => exact S.colD.r_comm_y S.base
  | t => exact S.colD.t_comm_y S.base
  | c => exact hc
  | v => rw [← S.colC.comm_bc]; exact (comm_right_comm hb.symm hc.symm).symm
  | d => exact hd
  | w => rw [← S.colD.comm_bc]; exact (comm_right_comm hb.symm hd.symm).symm

end Sys

/-! ## New values for `d` and `w` -/

/-- Replace the letters `d` and `w`. -/
def put (x : Gen → G) (d w : G) : Gen → G
  | .a => x .a
  | .b => x .b
  | .u => x .u
  | .r => x .r
  | .t => x .t
  | .c => x .c
  | .v => x .v
  | .d => d
  | .w => w

/-- `false` gives the pair `(1, 1)`, `true` gives the pair `(c, v)`: the first element. -/
def E (m : Bool) (x : Gen → G) : G := bif m then x .c else 1

/-- `false` gives the pair `(1, 1)`, `true` gives the pair `(c, v)`: the second element. -/
def F (m : Bool) (x : Gen → G) : G := bif m then x .v else 1

/-- The value of `⁅u, half of E m x⁆`. -/
def D (m : Bool) (z : G) : G := bif m then z else 1

theorem map_E {H : Type*} [Group H] (f : G →* H) (m : Bool) (x : Gen → G) :
    f (E m x) = E m (fun i ↦ f (x i)) := by
  cases m
  · exact map_one f
  · rfl

theorem map_D {H : Type*} [Group H] (f : G →* H) (m : Bool) (z : G) : f (D m z) = D m (f z) := by
  cases m
  · exact map_one f
  · rfl

theorem D_comm {z : G} (hz : ∀ g : G, Commute z g) (m : Bool) (g : G) : Commute (D m z) g := by
  cases m
  · exact Commute.one_left g
  · exact hz g

theorem D_mul_D {z : G} (hz2 : z * z = 1) (m : Bool) : D m z * D m z = 1 := by
  cases m
  · exact mul_one 1
  · exact hz2

/-- A pair that may be mixed into `(d, w)`. -/
structure Twist (x : Gen → G) (e f : G) : Prop where
  col : Column (x .a) (x .b) (x .u) (x .r) (x .t) e f
  crossC : Cross (x .c) (x .v) e f
  crossD : Cross (x .d) (x .w) e f
  ue : Commute (x .u) e

namespace Sys

variable {z : G} {x : Gen → G}

theorem twist (S : Sys z x) (hz : ∀ g : G, Commute z g) (hz2 : z * z = 1) (m : Bool) :
    Twist x (E m x) (F m x) := by
  cases m
  · exact ⟨Column.one _ _ _ _ _, Cross.one _ _, Cross.one _ _, Commute.one_right _⟩
  · exact ⟨S.colC, Cross.refl S.colC.cv, S.cross.symm, S.u_comm_c hz hz2⟩

theorem comm_u_E (S : Sys z x) (m : Bool) : ⁅x .u, cj (x .t)⁻¹ (E m x)⁆ = D m z := by
  cases m
  · change ⁅x .u, cj (x .t)⁻¹ 1⁆ = 1
    rw [map_one, commutatorElement_one_right]
  · exact S.comm_uc

theorem of_put (S : Sys z x) {d w : G}
    (C : Column (x .a) (x .b) (x .u) (x .r) (x .t) d w) (X : Cross (x .c) (x .v) d w)
    (h : Commute (x .u) d) : Sys z (put x d w) :=
  ⟨S.base, S.colC, C, X, h, S.uc⟩

/-- The first change: `d` becomes `d d e`, and `w` becomes `w w f`. -/
theorem double (S : Sys z x) {e f : G} (T : Twist x e f) :
    Sys z (put x (x .d * x .d * e) (x .w * x .w * f)) := by
  have h1 := S.colD.mul S.colD (Commute.refl _) S.colD.cv S.colD.cv
  exact S.of_put
    (h1.mul T.col (T.crossD.cd.mul_left T.crossD.cd) (T.crossD.cw.mul_left T.crossD.cw)
      (T.crossD.dv.mul_right T.crossD.dv))
    ((S.cross.mul S.cross).mul T.crossC)
    ((S.ud.mul_right S.ud).mul_right T.ue)

/-- The second change: `d` becomes half of `d` divided by half of `e`. -/
theorem halve (S : Sys z x) {e f : G} (T : Twist x e f)
    (h : ⁅x .u, cj (x .t)⁻¹ (x .d)⁆ = ⁅x .u, cj (x .t)⁻¹ e⁆) :
    Sys z (put x (cj (x .t)⁻¹ (x .d) * (cj (x .t)⁻¹ e)⁻¹)
      (cj (x .t)⁻¹ (x .w) * (cj (x .t)⁻¹ f)⁻¹)) := by
  have hd := S.colD.root S.base
  have he := T.col.root S.base
  have h1 := T.crossD.cd.map (cj (x .t)⁻¹)
  have h2 := T.crossD.cw.map (cj (x .t)⁻¹)
  have h3 := T.crossD.dv.map (cj (x .t)⁻¹)
  refine S.of_put (hd.mul he.inv h1.inv_right h2.inv_right h3.inv_left)
    ((S.cross.root S.base S.colC S.colD).mul (T.crossC.root S.base S.colC T.col).inv) ?_
  -- `u` multiplies both halves by the same element, which commutes with both
  have k1 := S.colD.root_comm_y S.base
  have k2 := T.col.root_comm_y S.base
  rw [← h] at k2
  have e1 := cj_eq_comm_mul (x .u) (cj (x .t)⁻¹ (x .d))
  have e2 := cj_eq_comm_mul (x .u) (cj (x .t)⁻¹ e)
  rw [← h] at e2
  have k3 := cj_self (k1.mul_left k2.inv_left).symm
  apply commute_of_cj
  rw [map_mul, map_inv, e1, e2, mul_inv_rev]
  rw [cj_apply] at k3
  rw [← mul_assoc] at k3 ⊢
  exact k3

end Sys

/-- Half of `d` divided by half of `e`, doubled and multiplied by `e`, is `d` again. -/
theorem double_halve {a b u r t d w e f : G} (C : Column a b u r t d w)
    (T : Column a b u r t e f) (h : Commute d e) :
    cj t⁻¹ d * (cj t⁻¹ e)⁻¹ * (cj t⁻¹ d * (cj t⁻¹ e)⁻¹) * e = d := by
  have k := (h.map (cj t⁻¹)).inv_right.symm
  rw [k.mul_mul_mul_comm, ← mul_inv_rev, C.root_mul_root, T.root_mul_root, inv_mul_cancel_right]

/-- Half of `d d e` divided by half of `e` is `d`. -/
theorem halve_double {a b u r t d w : G} (C : Column a b u r t d w) (e : G) :
    cj t⁻¹ (d * d * e) * (cj t⁻¹ e)⁻¹ = d := by
  rw [map_mul, map_mul, C.root_mul_root, mul_inv_cancel_right]

end DirectSquare
