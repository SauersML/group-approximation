/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Two copies of a ring inside itself: the relations

Letters, relations and a model for a finitely presented ring that is isomorphic to its own square.
-/

@[expose] public section

set_option autoImplicit false

section

namespace BorsukMutualDomination.DirectSquare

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

end BorsukMutualDomination.DirectSquare

end

section

namespace BorsukMutualDomination.DirectSquare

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

end BorsukMutualDomination.DirectSquare

end

section

namespace BorsukMutualDomination.DirectSquare

open scoped commutatorElement

noncomputable section

/-! ## Units and halves in a ring -/

section Units

variable {A B C : Type*} [Ring A] [Ring B] [Ring C]

/-- The map on units that comes with a ring homomorphism. -/
def um (f : A →+* B) : Aˣ →* Bˣ := Units.map (f : A →* B)

theorem um_comp (g : B →+* C) (f : A →+* B) (x : Aˣ) : um (g.comp f) x = um g (um f x) :=
  Units.ext rfl

theorem um_neg_one (f : A →+* B) : um f (-1) = -1 := by
  apply Units.ext
  change f (-1) = -1
  rw [map_neg, map_one]

theorem neg_one_comm (g : Aˣ) : Commute (-1) g := Commute.neg_one_left g

theorem neg_one_sq_units : (-1 : Aˣ) * -1 = 1 := by rw [neg_mul_neg, one_mul]

/-- There is only one half. -/
theorem half_unique {p q : A} (hp : p + p = 1) (hq : q + q = 1) : p = q := by
  calc p = p * (q + q) := by rw [hq, mul_one]
    _ = (p + p) * q := by rw [mul_add, add_mul]
    _ = q := by rw [hp, one_mul]

theorem half_comm {p : A} (hp : p + p = 1) (g : A) : Commute g p := by
  change g * p = p * g
  calc g * p = (p + p) * (g * p) := by rw [hp, one_mul]
    _ = p * (g * (p + p)) := by rw [add_mul, mul_add, mul_add]
    _ = p * g := by rw [hp, mul_one]

/-- To check the relations for units, it is enough to look at their values in the ring. -/
theorem sys_of_val {x : Gen → Aˣ}
    (h : ∀ p ∈ eqs (-1 : A) (fun i ↦ (x i : A)) (((x .t)⁻¹ : Aˣ) : A), p.1 = p.2) :
    Sys (-1) x := by
  rw [sys_iff]
  intro p hp
  have e := eqs_map (Units.coeHom A) (-1) x (x .t)⁻¹
  have hz : Units.coeHom A (-1) = -1 := rfl
  rw [hz] at e
  have hp' : Prod.map (Units.coeHom A) (Units.coeHom A) p ∈
      eqs (-1 : A) (fun i ↦ Units.coeHom A (x i)) (Units.coeHom A (x .t)⁻¹) := by
    rw [e]; exact List.mem_map_of_mem hp
  exact Units.ext (h _ hp')

theorem val_of_sys {x : Gen → Aˣ} (S : Sys (-1) x) :
    ∀ p ∈ eqs (-1 : A) (fun i ↦ (x i : A)) (((x .t)⁻¹ : Aˣ) : A), p.1 = p.2 := by
  intro p hp
  have e := eqs_map (Units.coeHom A) (-1) x (x .t)⁻¹
  have hz : Units.coeHom A (-1) = -1 := rfl
  rw [hz] at e
  have hp' : p ∈ (eqs (-1) x (x .t)⁻¹).map (Prod.map (Units.coeHom A) (Units.coeHom A)) := by
    rw [← e]; exact hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
  exact congrArg (Units.coeHom A) (sys_iff.mp S q hq)

end Units

/-! ## Generators and relations -/

/-- The letters of the free ring: `half`, the nine letters, their inverses. -/
abbrev Letter : Type := Option (Gen ⊕ Gen)

/-- The free ring on these letters. -/
abbrev Free : Type := FreeAlgebra ℤ Letter

/-- The letter `half`. -/
def hlf : Free := FreeAlgebra.ι ℤ none

/-- One of the nine letters. -/
def pos (i : Gen) : Free := FreeAlgebra.ι ℤ (some (.inl i))

/-- The letter for the inverse of one of the nine letters. -/
def neg (i : Gen) : Free := FreeAlgebra.ι ℤ (some (.inr i))

/-- The relations: these elements of the free ring become zero. -/
def relators : Set Free :=
  {hlf + hlf - 1} ∪ (Set.range fun i ↦ pos i * neg i - 1) ∪ (Set.range fun i ↦ neg i * pos i - 1) ∪
    {q | q ∈ (eqs (-1) pos (neg .t)).map fun p ↦ p.1 - p.2}

theorem relators_finite : relators.Finite :=
  (((Set.finite_singleton _).union (Set.finite_range _)).union (Set.finite_range _)).union
    (List.finite_toSet _)

/-- The ring `R`. -/
abbrev R : Type := (TwoSidedIdeal.span relators).ringCon.Quotient

/-- The map from the free ring to `R`. -/
def mk : Free →+* R := (TwoSidedIdeal.span relators).ringCon.mk'

theorem ker_mk : TwoSidedIdeal.ker mk = TwoSidedIdeal.span relators :=
  TwoSidedIdeal.ker_ringCon_mk' _

theorem mk_surjective : Function.Surjective mk := RingCon.mk'_surjective _

theorem mk_eq {p q : Free} (h : p - q ∈ relators) : mk p = mk q := by
  have k : p - q ∈ TwoSidedIdeal.ker mk := by
    rw [ker_mk]
    exact TwoSidedIdeal.subset_span h
  rwa [TwoSidedIdeal.mem_ker, map_sub, sub_eq_zero] at k

/-- The nine letters are units of `R`. -/
def gen (i : Gen) : Rˣ where
  val := mk (pos i)
  inv := mk (neg i)
  val_inv := by
    have h : pos i * neg i - 1 ∈ relators := Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
    rw [← map_mul, mk_eq h, map_one]
  inv_val := by
    have h : neg i * pos i - 1 ∈ relators := Or.inl (Or.inr ⟨i, rfl⟩)
    rw [← map_mul, mk_eq h, map_one]

/-- The element `1/2` of `R`. -/
def half : R := mk hlf

theorem half_add_half : half + half = 1 := by
  have h : hlf + hlf - 1 ∈ relators := Or.inl (Or.inl (Or.inl rfl))
  rw [half, ← map_add, mk_eq h, map_one]

/-- The nine letters satisfy the relations in `R`, with `z = -1`. -/
theorem sys_gen : Sys (-1) gen := by
  apply sys_of_val
  intro p hp
  have e := eqs_map (mk : Free →* R) (-1) pos (neg .t)
  have hz : (mk : Free →* R) (-1) = -1 := by
    change mk (-1) = -1
    rw [map_neg, map_one]
  rw [hz] at e
  have hp' : p ∈ (eqs (-1) pos (neg .t)).map
      (Prod.map (mk : Free →* R) (mk : Free →* R)) := by
    rw [← e]; exact hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
  have m : q.1 - q.2 ∈ (eqs (-1) pos (neg .t)).map (fun p ↦ p.1 - p.2) :=
    List.mem_map.mpr ⟨q, hq, rfl⟩
  have k : mk q.1 = mk q.2 := mk_eq (Or.inr m)
  exact k

/-! ## Homomorphisms from `R` -/

/-- A statement about all elements of `R` may be checked on generators, sums and products. -/
theorem R_induction {p : R → Prop} (hn : ∀ n : ℤ, p n) (hh : p half) (hg : ∀ i, p (gen i))
    (hi : ∀ i, p ((gen i)⁻¹ : Rˣ)) (hm : ∀ x y, p x → p y → p (x * y))
    (ha : ∀ x y, p x → p y → p (x + y)) (x : R) : p x := by
  obtain ⟨y, rfl⟩ := mk_surjective x
  induction y using FreeAlgebra.induction with
  | grade0 n =>
    rw [eq_intCast (algebraMap ℤ Free) n, map_intCast]
    exact hn n
  | grade1 l =>
    rcases l with _ | i | i
    · exact hh
    · exact hg i
    · exact hi i
  | mul a b h k =>
    rw [map_mul]
    exact hm _ _ h k
  | add a b h k =>
    rw [map_add]
    exact ha _ _ h k

section Lift

variable {T : Type*} [Ring T]

/-- The values of the letters. -/
def values (h : T) (x : Gen → Tˣ) : Letter → T
  | none => h
  | some (.inl i) => x i
  | some (.inr i) => ((x i)⁻¹ : Tˣ)

/-- The homomorphism from the free ring. -/
def freeLift (h : T) (x : Gen → Tˣ) : Free →+* T :=
  (FreeAlgebra.lift ℤ (values h x)).toRingHom

theorem freeLift_hlf (h : T) (x : Gen → Tˣ) : freeLift h x hlf = h :=
  FreeAlgebra.lift_ι_apply (values h x) none

theorem freeLift_pos (h : T) (x : Gen → Tˣ) (i : Gen) : freeLift h x (pos i) = x i :=
  FreeAlgebra.lift_ι_apply (values h x) (some (.inl i))

theorem freeLift_neg (h : T) (x : Gen → Tˣ) (i : Gen) :
    freeLift h x (neg i) = ((x i)⁻¹ : Tˣ) :=
  FreeAlgebra.lift_ι_apply (values h x) (some (.inr i))

theorem freeLift_relator {h : T} (hh : h + h = 1) {x : Gen → Tˣ} (S : Sys (-1) x) {q : Free}
    (hq : q ∈ relators) : freeLift h x q = 0 := by
  rcases hq with ((hq | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hq
  · rw [Set.mem_singleton_iff.mp hq, map_sub, map_add, map_one, freeLift_hlf, hh, sub_self]
  · change freeLift h x (pos i * neg i - 1) = 0
    rw [map_sub, map_mul, map_one, freeLift_pos, freeLift_neg, Units.mul_inv, sub_self]
  · change freeLift h x (neg i * pos i - 1) = 0
    rw [map_sub, map_mul, map_one, freeLift_pos, freeLift_neg, Units.inv_mul, sub_self]
  · have hq' : q ∈ (eqs (-1) pos (neg .t)).map (fun p ↦ p.1 - p.2) := hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq'
    have e := eqs_map (freeLift h x : Free →* T) (-1) pos (neg .t)
    have hz : (freeLift h x : Free →* T) (-1) = -1 := by
      change freeLift h x (-1) = -1
      rw [map_neg, map_one]
    have hx : (fun i ↦ (freeLift h x : Free →* T) (pos i)) = fun i ↦ (x i : T) :=
      funext (freeLift_pos h x)
    have ht : (freeLift h x : Free →* T) (neg .t) = ((x .t)⁻¹ : Tˣ) := freeLift_neg h x .t
    rw [hz, hx, ht] at e
    have k := val_of_sys S
      (Prod.map (freeLift h x : Free →* T) (freeLift h x : Free →* T) p) (by
        rw [e]; exact List.mem_map_of_mem hp)
    change freeLift h x (p.1 - p.2) = 0
    rw [map_sub, sub_eq_zero]
    exact k

/-- The homomorphism from `R` with given values of the letters. -/
def lift (h : T) (hh : h + h = 1) (x : Gen → Tˣ) (S : Sys (-1) x) : R →+* T :=
  RingCon.lift _ (freeLift h x) (by
    have k : TwoSidedIdeal.span relators ≤ TwoSidedIdeal.ker (freeLift h x) := by
      rw [TwoSidedIdeal.span_le]
      intro q hq
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      exact freeLift_relator hh S hq
    intro p q hpq
    change freeLift h x p = freeLift h x q
    rw [← sub_eq_zero, ← map_sub, ← TwoSidedIdeal.mem_ker]
    exact k (((TwoSidedIdeal.span relators).rel_iff p q).mp hpq))

theorem lift_half (h : T) (hh : h + h = 1) (x : Gen → Tˣ) (S : Sys (-1) x) :
    lift h hh x S half = h :=
  freeLift_hlf h x

theorem lift_gen (h : T) (hh : h + h = 1) (x : Gen → Tˣ) (S : Sys (-1) x) (i : Gen) :
    um (lift h hh x S) (gen i) = x i :=
  Units.ext (freeLift_pos h x i)

/-- Two homomorphisms from `R` are equal if they agree on `a, b, r, t, c, d`. -/
theorem hom_ext {f g : R →+* T} (ha : um f (gen .a) = um g (gen .a))
    (hb : um f (gen .b) = um g (gen .b)) (hr : um f (gen .r) = um g (gen .r))
    (ht : um f (gen .t) = um g (gen .t)) (hc : um f (gen .c) = um g (gen .c))
    (hd : um f (gen .d) = um g (gen .d)) : f = g := by
  have key : ∀ i, um f (gen i) = um g (gen i) := by
    intro i
    cases i with
    | a => exact ha
    | b => exact hb
    | u => rw [← sys_gen.base.comm_ab, map_commutatorElement, map_commutatorElement, ha, hb]
    | r => exact hr
    | t => exact ht
    | c => exact hc
    | v => rw [← sys_gen.colC.comm_bc, map_commutatorElement, map_commutatorElement, hb, hc]
    | d => exact hd
    | w => rw [← sys_gen.colD.comm_bc, map_commutatorElement, map_commutatorElement, hb, hd]
  apply RingHom.ext
  apply R_induction
  · intro n
    rw [map_intCast, map_intCast]
  · apply half_unique
    · rw [← map_add, half_add_half, map_one]
    · rw [← map_add, half_add_half, map_one]
  · intro i
    exact congrArg Units.val (key i)
  · intro i
    exact congrArg (fun s : Tˣ ↦ ((s⁻¹ : Tˣ) : T)) (key i)
  · intro x y hx hy
    rw [map_mul, map_mul, hx, hy]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

end Lift

/-- A unit that commutes with the nine letters commutes with every element of `R`. -/
theorem central_of_comm {s : Rˣ} (h : ∀ i, Commute (gen i) s) (x : R) : (s : R) * x = x * s := by
  revert x
  apply R_induction
  · intro n
    exact (Int.cast_commute n (s : R)).eq.symm
  · exact (half_comm half_add_half (s : R)).eq
  · intro i
    exact congrArg Units.val (h i).eq.symm
  · intro i
    exact congrArg Units.val (h i).inv_left.eq.symm
  · intro x y hx hy
    rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  · intro x y hx hy
    rw [mul_add, hx, hy, add_mul]

end

end BorsukMutualDomination.DirectSquare

end
