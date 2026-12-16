/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Commute.Hom
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group

/-!
# Nine letters and the element `y`

Everything here happens in one group `G`.  Letters `a, b, u, r, t` satisfy the relations `Base`,
and a pair `(c, v)` satisfies the relations `Column`; a second pair `(d, w)` satisfies them too.

The picture to have in mind: upper triangular matrices of size four over `ℤ[1/2]`, with
`a = x₁₂(1)`, `b = x₂₃(1)`, `u = x₁₃(1)`, `c = x₃₄(1)`, `v = x₂₄(1)`, and diagonal matrices `r`
and `t` which double or halve the entries.  No matrix is used below.

The main result is that the element `y = ⁅u, t⁻¹ d t⁆` commutes with all letters, and that
`y * y = 1` as soon as `u` commutes with `d`.  In the picture `t⁻¹ d t` is "half of `d`", and `y`
is the entry `1/2` in the corner.  The proof: `y` can be written with `u` and half of `d`, or with
half of `u` and `d`.  From the first form, conjugation by `b` has the same effect on `y` as
conjugation by half of `w`; from the second form, the same effect as conjugation by `w`, which is
half of `w` applied twice.  So half of `w` commutes with `y`, and so does `b`.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectSquare

open scoped commutatorElement

variable {G : Type*} [Group G]

/-! ## Conjugation and commutators -/

/-- Conjugation by `g`. -/
def cj (g : G) : G →* G := (MulAut.conj g).toMonoidHom

theorem cj_apply (g x : G) : cj g x = g * x * g⁻¹ := rfl

theorem cj_eq_iff {g x y : G} : cj g x = y ↔ g * x = y * g := by
  rw [cj_apply, mul_inv_eq_iff_eq_mul]

theorem cj_self {g x : G} (h : Commute g x) : cj g x = x := cj_eq_iff.mpr h.eq

theorem commute_of_cj {g x : G} (h : cj g x = x) : Commute g x := cj_eq_iff.mp h

theorem cj_inv_cj (g x : G) : cj g⁻¹ (cj g x) = x := by
  rw [cj_apply, cj_apply]; group

theorem cj_cj_inv (g x : G) : cj g (cj g⁻¹ x) = x := by
  rw [cj_apply, cj_apply]; group

theorem cj_inv_eq {g x y : G} (h : cj g x = y) : cj g⁻¹ y = x := by
  rw [← h, cj_inv_cj]

theorem cj_mul (g h x : G) : cj (g * h) x = cj g (cj h x) := by
  simp only [cj_apply, mul_inv_rev, mul_assoc]

theorem cj_cj {g h : G} (e : Commute g h) (x : G) : cj g (cj h x) = cj h (cj g x) := by
  rw [← cj_mul, ← cj_mul, e.eq]

theorem map_cj {H : Type*} [Group H] (f : G →* H) (g x : G) : f (cj g x) = cj (f g) (f x) := by
  simp only [cj_apply, map_mul, map_inv]

theorem comm_eq {x y z : G} (h : x * y = z * (y * x)) : ⁅x, y⁆ = z := by
  rw [commutatorElement_def, h]; group

theorem cj_eq_comm_mul (x y : G) : cj x y = ⁅x, y⁆ * y := by
  rw [cj_apply, commutatorElement_def, inv_mul_cancel_right]

theorem comm_right_comm {g x y : G} (h : Commute g x) (k : Commute g y) : Commute g ⁅x, y⁆ := by
  rw [commutatorElement_def]
  exact ((h.mul_right k).mul_right h.inv_right).mul_right k.inv_right

theorem comm_sq_left {x y : G} (h : Commute x ⁅x, y⁆) : ⁅x * x, y⁆ = ⁅x, y⁆ * ⁅x, y⁆ := by
  have e : ⁅x * x, y⁆ = x * ⁅x, y⁆ * x⁻¹ * ⁅x, y⁆ := by
    simp only [commutatorElement_def]; group
  rw [e, h.eq, mul_inv_cancel_right]

theorem comm_sq_right {x y : G} (h : Commute y ⁅x, y⁆) : ⁅x, y * y⁆ = ⁅x, y⁆ * ⁅x, y⁆ := by
  have e : ⁅x, y * y⁆ = ⁅x, y⁆ * (y * ⁅x, y⁆ * y⁻¹) := by
    simp only [commutatorElement_def]; group
  rw [e, h.eq, mul_inv_cancel_right]

theorem comm_mul_cj {x y z : G} (h : Commute x z) : ⁅x, z * y⁆ = cj z ⁅x, y⁆ := by
  have e : ⁅x, z * y⁆ = x * z * (y * x⁻¹ * y⁻¹ * z⁻¹) := by
    rw [commutatorElement_def]; group
  rw [e, h.eq, cj_apply, commutatorElement_def]; group

/-- If `x` commutes with `z`, and `⁅x, y⁆` with `⁅y, z⁆`, then conjugation by `x` multiplies
`⁅y, z⁆` by `⁅⁅x, y⁆, z⁆`. -/
theorem cj_comm_comm {x y z : G} (h : Commute x z) (k : Commute ⁅x, y⁆ ⁅y, z⁆) :
    cj x ⁅y, z⁆ = ⁅y, z⁆ * ⁅⁅x, y⁆, z⁆ := by
  have h1 : x⁻¹ * z * x = z := by rw [mul_assoc, ← h.eq, inv_mul_cancel_left]
  have e : cj x ⁅y, z⁆ = cj ⁅x, y⁆ ⁅y, z⁆ * ⁅⁅x, y⁆, z⁆ := by
    calc cj x ⁅y, z⁆ = x * y * z * y⁻¹ * (x * z)⁻¹ := by
          rw [cj_apply, commutatorElement_def]; group
      _ = x * y * (x⁻¹ * z * x) * y⁻¹ * (z * x)⁻¹ := by rw [h1, h.eq]
      _ = cj ⁅x, y⁆ ⁅y, z⁆ * ⁅⁅x, y⁆, z⁆ := by
          simp only [cj_apply, commutatorElement_def]; group
  rw [e, cj_self k]

/-! ## The relations -/

/-- The relations between `a, b, u, r, t`. -/
structure Base (a b u r t : G) : Prop where
  rt : Commute r t
  ra : Commute r a
  ta : t * (a * a) = a * t
  tb : Commute t b
  br : b * r = r * (b * b)
  ab : a * b = u * (b * a)
  au : Commute a u
  bu : Commute b u

/-- The relations between `a, b, u, r, t` and one more pair `c, v`. -/
structure Column (a b u r t c v : G) : Prop where
  tc : t * c = c * c * t
  rc : r * c = c * c * r
  ac : Commute a c
  bc : b * c = v * (c * b)
  bv : Commute b v
  cv : Commute c v
  uv : Commute u v

/-- The relations between two such pairs. -/
structure Cross (c v d w : G) : Prop where
  cd : Commute c d
  cw : Commute c w
  dv : Commute d v

variable {a b u r t c v d w : G}

/-! ## Halves of `a`, `b` and `u` -/

namespace Base

theorem a_root (B : Base a b u r t) : cj t a * cj t a = a := by
  rw [← map_mul]; exact cj_eq_iff.mpr B.ta

theorem b_root (B : Base a b u r t) : cj r b * cj r b = b := by
  rw [← map_mul]; exact cj_eq_iff.mpr B.br.symm

theorem comm_ab (B : Base a b u r t) : ⁅a, b⁆ = u := comm_eq B.ab

theorem cj_t_b (B : Base a b u r t) : cj t b = b := cj_self B.tb

theorem cj_t_inv_b (B : Base a b u r t) : cj t⁻¹ b = b := cj_self B.tb.inv_left

theorem cj_t_u (B : Base a b u r t) : cj t u = ⁅cj t a, b⁆ := by
  rw [← B.comm_ab, map_commutatorElement, B.cj_t_b]

/-- Both `r` and `t` halve `u`. -/
theorem cj_r_u (B : Base a b u r t) : cj r u = cj t u := by
  have h1 : Commute (cj t a) ⁅cj t a, cj r b⁆ := by
    have h := (B.au.map (cj t)).map (cj r)
    rwa [B.cj_t_u, map_commutatorElement, cj_cj B.rt, cj_self B.ra] at h
  have h2 : Commute (cj r b) ⁅cj t a, cj r b⁆ := by
    have h := (B.bu.map (cj t)).map (cj r)
    rwa [B.cj_t_b, B.cj_t_u, map_commutatorElement, cj_cj B.rt, cj_self B.ra] at h
  have h3 : cj r u = ⁅a, cj r b⁆ := by
    rw [← B.comm_ab, map_commutatorElement, cj_self B.ra]
  rw [h3, B.cj_t_u]
  calc ⁅a, cj r b⁆ = ⁅cj t a * cj t a, cj r b⁆ := by rw [B.a_root]
    _ = ⁅cj t a, cj r b⁆ * ⁅cj t a, cj r b⁆ := comm_sq_left h1
    _ = ⁅cj t a, cj r b * cj r b⁆ := (comm_sq_right h2).symm
    _ = ⁅cj t a, b⁆ := by rw [B.b_root]

end Base

/-! ## Halves of `c` and `v` -/

namespace Column

theorem root_mul_root (C : Column a b u r t c v) : cj t⁻¹ c * cj t⁻¹ c = c := by
  rw [← map_mul]; exact cj_inv_eq (cj_eq_iff.mpr C.tc)

theorem comm_bc (C : Column a b u r t c v) : ⁅b, c⁆ = v := comm_eq C.bc

theorem cj_r_root (B : Base a b u r t) (C : Column a b u r t c v) : cj r (cj t⁻¹ c) = c := by
  rw [cj_cj B.rt.inv_right, cj_eq_iff.mpr C.rc]
  exact cj_inv_eq (cj_eq_iff.mpr C.tc)

theorem comm_root (B : Base a b u r t) (C : Column a b u r t c v) :
    ⁅b, cj t⁻¹ c⁆ = cj t⁻¹ v := by
  rw [← C.comm_bc, map_commutatorElement, B.cj_t_inv_b]

theorem rootv_mul_rootv (B : Base a b u r t) (C : Column a b u r t c v) :
    cj t⁻¹ v * cj t⁻¹ v = v := by
  have h : Commute (cj t⁻¹ c) ⁅b, cj t⁻¹ c⁆ := by
    rw [C.comm_root B]; exact C.cv.map (cj t⁻¹)
  have k := comm_sq_right h
  rw [C.root_mul_root, C.comm_bc, C.comm_root B] at k
  exact k.symm

/-- `r` fixes half of `v`. -/
theorem cj_r_rootv (B : Base a b u r t) (C : Column a b u r t c v) :
    cj r (cj t⁻¹ v) = cj t⁻¹ v := by
  have hp : cj r (cj t⁻¹ (cj t⁻¹ v)) = ⁅cj r b, cj t⁻¹ c⁆ := by
    rw [← C.comm_root B, map_commutatorElement, map_commutatorElement, B.cj_t_inv_b,
      cj_cj B.rt.inv_right, C.cj_r_root B]
  have h1 : Commute (cj r b) ⁅cj r b, cj t⁻¹ c⁆ := by
    have h := ((C.bv.map (cj t⁻¹)).map (cj t⁻¹)).map (cj r)
    rwa [B.cj_t_inv_b, B.cj_t_inv_b, hp] at h
  have h2 : Commute (cj t⁻¹ c) ⁅cj r b, cj t⁻¹ c⁆ := by
    have h := ((C.cv.map (cj t⁻¹)).map (cj t⁻¹)).map (cj r)
    rwa [hp, cj_cj B.rt.inv_right, C.cj_r_root B] at h
  have h3 : cj r (cj t⁻¹ v) = ⁅cj r b, c⁆ := by
    rw [← C.comm_root B, map_commutatorElement, C.cj_r_root B]
  rw [h3]
  calc ⁅cj r b, c⁆ = ⁅cj r b, cj t⁻¹ c * cj t⁻¹ c⁆ := by rw [C.root_mul_root]
    _ = ⁅cj r b, cj t⁻¹ c⁆ * ⁅cj r b, cj t⁻¹ c⁆ := comm_sq_right h2
    _ = ⁅cj r b * cj r b, cj t⁻¹ c⁆ := (comm_sq_left h1).symm
    _ = ⁅b, cj t⁻¹ c⁆ := by rw [B.b_root]
    _ = cj t⁻¹ v := C.comm_root B

theorem cj_r_v (B : Base a b u r t) (C : Column a b u r t c v) : cj r v = v := by
  have h := congrArg (cj t) (C.cj_r_rootv B)
  rwa [← cj_cj B.rt, cj_cj_inv] at h

theorem a_comm_root (B : Base a b u r t) (C : Column a b u r t c v) :
    Commute a (cj t⁻¹ c) := by
  have h := C.ac.map (cj r⁻¹)
  rwa [cj_self B.ra.inv_left, cj_inv_eq (C.cj_r_root B)] at h

theorem rootu_comm_v (B : Base a b u r t) (C : Column a b u r t c v) : Commute (cj t u) v := by
  have h := C.uv.map (cj r)
  rwa [B.cj_r_u, C.cj_r_v B] at h

theorem u_comm_rootv (B : Base a b u r t) (C : Column a b u r t c v) :
    Commute u (cj t⁻¹ v) := by
  have h := (C.rootu_comm_v B).map (cj t⁻¹)
  rwa [cj_inv_cj] at h

/-! ### New pairs from old ones -/

/-- Halves satisfy the same relations. -/
theorem root (B : Base a b u r t) (C : Column a b u r t c v) :
    Column a b u r t (cj t⁻¹ c) (cj t⁻¹ v) where
  tc := cj_eq_iff.mp (by rw [cj_cj_inv, C.root_mul_root])
  rc := cj_eq_iff.mp (by rw [C.cj_r_root B, C.root_mul_root])
  ac := C.a_comm_root B
  bc := by
    have h := congrArg (cj t⁻¹) C.bc
    rwa [map_mul, map_mul, map_mul, B.cj_t_inv_b] at h
  bv := by
    have h := C.bv.map (cj t⁻¹)
    rwa [B.cj_t_inv_b] at h
  cv := C.cv.map (cj t⁻¹)
  uv := C.u_comm_rootv B

theorem mul {c' v' : G} (C : Column a b u r t c v) (D : Column a b u r t c' v')
    (h1 : Commute c c') (h2 : Commute c v') (h3 : Commute c' v) :
    Column a b u r t (c * c') (v * v') where
  tc := cj_eq_iff.mp (by
    rw [map_mul, cj_eq_iff.mpr C.tc, cj_eq_iff.mpr D.tc, h1.mul_mul_mul_comm])
  rc := cj_eq_iff.mp (by
    rw [map_mul, cj_eq_iff.mpr C.rc, cj_eq_iff.mpr D.rc, h1.mul_mul_mul_comm])
  ac := C.ac.mul_right D.ac
  bc := by
    calc b * (c * c') = b * c * c' := (mul_assoc _ _ _).symm
      _ = v * (c * (b * c')) := by rw [C.bc]; simp only [mul_assoc]
      _ = v * (c * v') * (c' * b) := by rw [D.bc]; simp only [mul_assoc]
      _ = v * v' * (c * c' * b) := by rw [h2.eq]; simp only [mul_assoc]
  bv := C.bv.mul_right D.bv
  cv := (C.cv.mul_right h2).mul_left (h3.mul_right D.cv)
  uv := C.uv.mul_right D.uv

theorem inv (C : Column a b u r t c v) : Column a b u r t c⁻¹ v⁻¹ where
  tc := cj_eq_iff.mp (by rw [map_inv, cj_eq_iff.mpr C.tc, mul_inv_rev])
  rc := cj_eq_iff.mp (by rw [map_inv, cj_eq_iff.mpr C.rc, mul_inv_rev])
  ac := C.ac.inv_right
  bc := by
    have h : cj b c = v * c := cj_eq_iff.mpr (by rw [C.bc, mul_assoc])
    have k : cj b c⁻¹ = v⁻¹ * c⁻¹ := by rw [map_inv, h, mul_inv_rev, C.cv.inv_inv.eq]
    rw [cj_eq_iff.mp k, mul_assoc]
  bv := C.bv.inv_right
  cv := C.cv.inv_inv
  uv := C.uv.inv_right

theorem one (a b u r t : G) : Column a b u r t 1 1 where
  tc := by simp only [mul_one, one_mul]
  rc := by simp only [mul_one, one_mul]
  ac := Commute.one_right a
  bc := by simp only [mul_one, one_mul]
  bv := Commute.one_right b
  cv := Commute.one_right 1
  uv := Commute.one_right u

end Column

namespace Cross

theorem symm (X : Cross c v d w) : Cross d w c v := ⟨X.cd.symm, X.dv, X.cw⟩

theorem refl (h : Commute c v) : Cross c v c v := ⟨Commute.refl c, h, h⟩

theorem mul {d' w' : G} (X : Cross c v d w) (Y : Cross c v d' w') :
    Cross c v (d * d') (w * w') :=
  ⟨X.cd.mul_right Y.cd, X.cw.mul_right Y.cw, X.dv.mul_left Y.dv⟩

theorem inv (X : Cross c v d w) : Cross c v d⁻¹ w⁻¹ :=
  ⟨X.cd.inv_right, X.cw.inv_right, X.dv.inv_left⟩

theorem one (c v : G) : Cross c v 1 1 :=
  ⟨Commute.one_right c, Commute.one_right c, Commute.one_left v⟩

theorem root (B : Base a b u r t) (C : Column a b u r t c v) (D : Column a b u r t d w)
    (X : Cross c v d w) : Cross c v (cj t⁻¹ d) (cj t⁻¹ w) where
  cd := by
    have h := X.cd.map (cj t⁻¹)
    have k := h.mul_left h
    rwa [C.root_mul_root] at k
  cw := by
    have h := (X.cw.map (cj t⁻¹)).map (cj r)
    rwa [C.cj_r_root B, D.cj_r_rootv B] at h
  dv := by
    have h := X.dv.map (cj r⁻¹)
    rwa [cj_inv_eq (D.cj_r_root B), cj_inv_eq (C.cj_r_v B)] at h

end Cross

/-! ## The element `y` -/

namespace Column

/-- Conjugation by `a` multiplies half of `w` by `y`. -/
theorem cj_a_rootv (B : Base a b u r t) (D : Column a b u r t d w) :
    cj a (cj t⁻¹ w) = cj t⁻¹ w * ⁅u, cj t⁻¹ d⁆ := by
  have k : Commute ⁅a, b⁆ ⁅b, cj t⁻¹ d⁆ := by
    rw [B.comm_ab, D.comm_root B]; exact D.u_comm_rootv B
  have h := cj_comm_comm (D.a_comm_root B) k
  rwa [B.comm_ab, D.comm_root B] at h

theorem r_comm_y (B : Base a b u r t) (D : Column a b u r t d w) :
    Commute r ⁅u, cj t⁻¹ d⁆ := by
  have h := congrArg (cj r) (D.cj_a_rootv B)
  rw [cj_cj B.ra, map_mul, D.cj_r_rootv B, D.cj_a_rootv B] at h
  exact commute_of_cj (mul_left_cancel h).symm

/-- The second form of `y`: half of `u`, and `d`. -/
theorem y_eq (B : Base a b u r t) (D : Column a b u r t d w) :
    ⁅cj t u, d⁆ = ⁅u, cj t⁻¹ d⁆ := by
  have h := cj_self (D.r_comm_y B)
  rwa [map_commutatorElement, B.cj_r_u, D.cj_r_root B] at h

theorem t_comm_y (B : Base a b u r t) (D : Column a b u r t d w) :
    Commute t ⁅u, cj t⁻¹ d⁆ := by
  apply commute_of_cj
  rw [map_commutatorElement, cj_cj_inv, D.y_eq B]

theorem a_comm_y (B : Base a b u r t) (D : Column a b u r t d w) :
    Commute a ⁅u, cj t⁻¹ d⁆ :=
  comm_right_comm B.au (D.a_comm_root B)

theorem root_comm_y (B : Base a b u r t) (D : Column a b u r t d w) :
    Commute (cj t⁻¹ d) ⁅u, cj t⁻¹ d⁆ := by
  have e : ⁅u, cj t⁻¹ d⁆ = (cj t⁻¹ w)⁻¹ * cj a (cj t⁻¹ w) := by
    rw [D.cj_a_rootv B, inv_mul_cancel_left]
  have h1 : Commute (cj t⁻¹ d) (cj t⁻¹ w) := D.cv.map (cj t⁻¹)
  have h2 := h1.map (cj a)
  rw [cj_self (D.a_comm_root B)] at h2
  rw [e]
  exact h1.inv_right.mul_right h2

theorem d_comm_y (B : Base a b u r t) (D : Column a b u r t d w) :
    Commute d ⁅u, cj t⁻¹ d⁆ := by
  have h := (D.root_comm_y B).mul_left (D.root_comm_y B)
  rwa [D.root_mul_root] at h

theorem b_comm_y (B : Base a b u r t) (D : Column a b u r t d w) :
    Commute b ⁅u, cj t⁻¹ d⁆ := by
  -- conjugation by `b` is conjugation by half of `w`
  have e1 : cj b ⁅u, cj t⁻¹ d⁆ = ⁅u, cj t⁻¹ w * cj t⁻¹ d⁆ := by
    rw [map_commutatorElement, cj_self B.bu, cj_eq_comm_mul b (cj t⁻¹ d), D.comm_root B]
  have k1 := e1.trans (comm_mul_cj (D.u_comm_rootv B))
  -- and conjugation by `w`
  have hb : cj b (cj t u) = cj t u := by
    have h := B.bu.map (cj t)
    rw [B.cj_t_b] at h
    exact cj_self h
  have e2 : cj b ⁅cj t u, d⁆ = ⁅cj t u, w * d⁆ := by
    rw [map_commutatorElement, hb, cj_eq_comm_mul b d, D.comm_bc]
  have k2 := e2.trans (comm_mul_cj (D.rootu_comm_v B))
  rw [D.y_eq B] at k2
  have k3 := cj_mul (cj t⁻¹ w) (cj t⁻¹ w) ⁅u, cj t⁻¹ d⁆
  rw [D.rootv_mul_rootv B] at k3
  have k4 := congrArg (cj (cj t⁻¹ w)⁻¹) (k3.symm.trans (k2.symm.trans k1))
  rw [cj_inv_cj, cj_inv_cj] at k4
  exact commute_of_cj (k1.trans k4)

theorem y_mul_y (B : Base a b u r t) (D : Column a b u r t d w) (h : Commute u d) :
    ⁅u, cj t⁻¹ d⁆ * ⁅u, cj t⁻¹ d⁆ = 1 := by
  rw [← comm_sq_right (D.root_comm_y B), D.root_mul_root]
  exact h.commutator_eq

end Column

end DirectSquare
