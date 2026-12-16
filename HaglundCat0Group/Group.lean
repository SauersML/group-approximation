/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-!
# The group

`P` is the set `ℤ[i] × ℤ/5` with `(v, c)(w, d) = (v + w, c + d + ω(v, w))`, where `ω(v, w)` is the
determinant of `v` and `w` modulo 5. The subgroups `A` and `B` consist of the `(v, c)` with `v`
divisible by `2 - i` and by `2 + i`, and `φ : A → B` sends `((2 - i) w, c)` to `((2 + i) w, c)`.
`Γ` is the HNN extension of `P` with stable letter `t` and `t a t⁻¹ = φ(a)`.

Modulo the central subgroup `ℤ/5` this is a group of Leary and Minasyan, *Commensurating HNN
extensions: nonpositive curvature and biautomaticity*.

Main result: the central element `z = (0, 1)` lies in every subgroup of finite index
(`z_mem_of_finiteIndex`).
-/

@[expose] public section

set_option autoImplicit false

namespace HaglundCat0Group

/-- The determinant of two Gaussian integers modulo 5. -/
def om (v w : GaussianInt) : ZMod 5 := ((v.re * w.im - v.im * w.re : ℤ) : ZMod 5)

theorem om_add_left (v w u : GaussianInt) : om (v + w) u = om v u + om w u := by
  simp only [om, Zsqrtd.re_add, Zsqrtd.im_add]
  push_cast
  ring

theorem om_add_right (v w u : GaussianInt) : om v (w + u) = om v w + om v u := by
  simp only [om, Zsqrtd.re_add, Zsqrtd.im_add]
  push_cast
  ring

theorem om_neg_left (v w : GaussianInt) : om (-v) w = -om v w := by
  simp only [om, Zsqrtd.re_neg, Zsqrtd.im_neg]
  push_cast
  ring

theorem om_neg_right (v w : GaussianInt) : om v (-w) = -om v w := by
  simp only [om, Zsqrtd.re_neg, Zsqrtd.im_neg]
  push_cast
  ring

theorem om_self (v : GaussianInt) : om v v = 0 := by
  simp only [om]
  push_cast
  ring

theorem om_swap (v w : GaussianInt) : om w v = -om v w := by
  simp only [om]
  push_cast
  ring

theorem om_zero_left (v : GaussianInt) : om 0 v = 0 := by simp [om]

theorem om_zero_right (v : GaussianInt) : om v 0 = 0 := by simp [om]

theorem om_mul (c v w : GaussianInt) :
    om (c * v) (c * w) = ((c.re * c.re + c.im * c.im : ℤ) : ZMod 5) * om v w := by
  simp only [om, Zsqrtd.re_mul, Zsqrtd.im_mul]
  push_cast
  ring

/-- The vertex group: a central extension of `ℤ[i]` by `ℤ/5`. -/
@[ext] structure P where
  /-- The Gaussian integer. -/
  pos : GaussianInt
  /-- The central coordinate. -/
  cen : ZMod 5

namespace P

instance : Mul P := ⟨fun x y => ⟨x.pos + y.pos, x.cen + y.cen + om x.pos y.pos⟩⟩
instance : One P := ⟨⟨0, 0⟩⟩
instance : Inv P := ⟨fun x => ⟨-x.pos, -x.cen⟩⟩

@[simp] theorem mul_pos' (x y : P) : (x * y).pos = x.pos + y.pos := rfl
@[simp] theorem mul_cen (x y : P) : (x * y).cen = x.cen + y.cen + om x.pos y.pos := rfl
@[simp] theorem one_pos' : (1 : P).pos = 0 := rfl
@[simp] theorem one_cen : (1 : P).cen = 0 := rfl
@[simp] theorem inv_pos' (x : P) : (x⁻¹).pos = -x.pos := rfl
@[simp] theorem inv_cen (x : P) : (x⁻¹).cen = -x.cen := rfl

instance : Group P := Group.ofLeftAxioms
  (fun x y z => by
    ext1
    · simp only [mul_pos', add_assoc]
    · simp only [mul_cen, mul_pos', om_add_left, om_add_right]
      ring)
  (fun x => by
    ext1
    · simp only [mul_pos', one_pos', zero_add]
    · simp only [mul_cen, one_cen, one_pos', om_zero_left, zero_add, add_zero])
  (fun x => by
    ext1
    · simp only [mul_pos', inv_pos', one_pos', neg_add_cancel]
    · simp only [mul_cen, inv_cen, inv_pos', one_cen, om_neg_left, om_self, neg_add_cancel,
        neg_zero, add_zero])

/-- The projection to the Gaussian integers. -/
def posHom : P →* Multiplicative GaussianInt :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd x.pos) fun _ _ => rfl

/-- The inclusion of the central subgroup. -/
def cenHom : Multiplicative (ZMod 5) →* P :=
  MonoidHom.mk' (fun c => ⟨0, c.toAdd⟩) fun c d => by
    ext1
    · simp only [mul_pos', add_zero]
    · simp only [mul_cen, om_zero_left, add_zero, toAdd_mul]

theorem pow_pos' (x : P) (n : ℕ) : (x ^ n).pos = n • x.pos :=
  congrArg Multiplicative.toAdd (posHom.map_pow x n)

theorem commutator (x y : P) : x * (y * x⁻¹ * y⁻¹) = ⟨0, 2 * om x.pos y.pos⟩ := by
  ext1
  · simp only [mul_pos', inv_pos']
    abel
  · simp only [mul_cen, mul_pos', inv_cen, inv_pos', om_add_left, om_add_right, om_neg_right,
      om_neg_left, om_self, om_swap x.pos y.pos]
    ring

end P

/-- The homomorphism `(w, c) ↦ (a w, c)`, for a Gaussian integer `a` whose norm is `0` modulo 5. -/
def stretch (a : GaussianInt) (ha : ((a.re * a.re + a.im * a.im : ℤ) : ZMod 5) = 0) :
    Multiplicative (GaussianInt × ZMod 5) →* P :=
  MonoidHom.mk' (fun q => ⟨a * q.toAdd.1, q.toAdd.2⟩) fun q r => by
    ext1
    · simp only [toAdd_mul, Prod.fst_add, P.mul_pos', mul_add]
    · simp only [toAdd_mul, Prod.snd_add, P.mul_cen, om_mul, ha, zero_mul, add_zero]

theorem stretch_injective {a : GaussianInt}
    (ha : ((a.re * a.re + a.im * a.im : ℤ) : ZMod 5) = 0) (h0 : a ≠ 0) :
    Function.Injective (stretch a ha) := by
  intro q r h
  have h1 : a * q.toAdd.1 = a * r.toAdd.1 := congrArg P.pos h
  have h2 : q.toAdd.2 = r.toAdd.2 := congrArg P.cen h
  exact Multiplicative.toAdd.injective (Prod.ext (mul_left_cancel₀ h0 h1) h2)

/-- The Gaussian integer `2 - i`. -/
def c₁ : GaussianInt := ⟨2, -1⟩

/-- The Gaussian integer `2 + i`. -/
def c₂ : GaussianInt := ⟨2, 1⟩

theorem c₁_ne : c₁ ≠ 0 := fun h => absurd (congrArg Zsqrtd.re h) (by decide)

theorem c₂_ne : c₂ ≠ 0 := fun h => absurd (congrArg Zsqrtd.re h) (by decide)

theorem c₁_norm : ((c₁.re * c₁.re + c₁.im * c₁.im : ℤ) : ZMod 5) = 0 := by
  first | decide | rfl

theorem c₂_norm : ((c₂.re * c₂.re + c₂.im * c₂.im : ℤ) : ZMod 5) = 0 := by
  first | decide | rfl

theorem c₁_mul_c₂ : c₁ * c₂ = 5 := by
  first | decide | rfl

/-- `(w, c) ↦ ((2 - i) w, c)`. -/
def α : Multiplicative (GaussianInt × ZMod 5) →* P := stretch c₁ c₁_norm

/-- `(w, c) ↦ ((2 + i) w, c)`. -/
def β : Multiplicative (GaussianInt × ZMod 5) →* P := stretch c₂ c₂_norm

theorem α_injective : Function.Injective α := stretch_injective c₁_norm c₁_ne

theorem β_injective : Function.Injective β := stretch_injective c₂_norm c₂_ne

/-- The first associated subgroup. -/
abbrev A : Subgroup P := α.range

/-- The second associated subgroup. -/
abbrev B : Subgroup P := β.range

/-- The isomorphism `((2 - i) w, c) ↦ ((2 + i) w, c)`. -/
noncomputable def φ : A ≃* B :=
  (MonoidHom.ofInjective α_injective).symm.trans (MonoidHom.ofInjective β_injective)

theorem φ_apply (q : Multiplicative (GaussianInt × ZMod 5)) :
    ((φ ⟨α q, q, rfl⟩ : B) : P) = β q := by
  have h : (⟨α q, q, rfl⟩ : A) = MonoidHom.ofInjective α_injective q :=
    Subtype.ext (MonoidHom.ofInjective_apply α_injective).symm
  have h2 : (MonoidHom.ofInjective α_injective).symm (⟨α q, q, rfl⟩ : A) = q := by
    rw [h]
    exact MulEquiv.symm_apply_apply _ q
  change ((MonoidHom.ofInjective β_injective
    ((MonoidHom.ofInjective α_injective).symm ⟨α q, q, rfl⟩) : B) : P) = β q
  rw [h2]
  exact MonoidHom.ofInjective_apply β_injective

/-- The group. -/
abbrev Γ : Type := HNNExtension P A B φ

open HNNExtension

/-- The central element of order 5. -/
noncomputable def z : Γ := of (⟨0, 1⟩ : P)

/-- The central subgroup of order 5. -/
noncomputable def Z : Subgroup Γ := ((of : P →* Γ).comp P.cenHom).range

instance : Finite Z :=
  Finite.of_surjective _ ((of : P →* Γ).comp P.cenHom).rangeRestrict_surjective

theorem of_cen_mem_Z (c : ZMod 5) : (of (⟨0, c⟩ : P) : Γ) ∈ Z := ⟨Multiplicative.ofAdd c, rfl⟩

theorem z_ne_one : z ≠ 1 := by
  intro h
  have h1 : (⟨0, 1⟩ : P) = 1 := of_injective φ (h.trans (of : P →* Γ).map_one.symm)
  exact absurd (congrArg P.cen h1) (by decide)

theorem z_pow : z ^ 5 = 1 := by
  have h : (⟨0, 1⟩ : P) ^ 5 = 1 := by
    have h1 : P.cenHom (Multiplicative.ofAdd 1) ^ 5 = 1 := by
      have h2 : (Multiplicative.ofAdd (1 : ZMod 5)) ^ 5 = 1 := by first | decide | rfl
      rw [← map_pow, h2, map_one]
    exact h1
  have h2 : z ^ 5 = of ((⟨0, 1⟩ : P) ^ 5) := (map_pow (of : P →* Γ) _ 5).symm
  rw [h2, h, map_one]

theorem z_isOfFinOrder : IsOfFinOrder z :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨5, by norm_num, z_pow⟩

/-- The defining relation. -/
theorem conj_t (w : GaussianInt) (c : ZMod 5) :
    (t * of (⟨c₁ * w, c⟩ : P) * t⁻¹ : Γ) = of (⟨c₂ * w, c⟩ : P) := by
  have h := equiv_eq_conj (φ := φ) (⟨α (Multiplicative.ofAdd (w, c)), _, rfl⟩ : A)
  rw [φ_apply] at h
  exact h.symm

/-! ### `z` lies in every subgroup of finite index -/

theorem coprime_c : IsCoprime c₁ c₂ := ⟨⟨-1, 0⟩, ⟨1, -1⟩, by first | decide | rfl⟩

theorem eq_zero_of_two_mul {x : ZMod 5} (h : 2 * x = 0) : x = 0 := by
  have h5 : (5 : ZMod 5) = 0 := by first | decide | rfl
  linear_combination 3 * h - x * h5

theorem dvd_of_om {v : GaussianInt} (h : ∀ w, om v w = 0) : ∃ u, v = c₁ * (c₂ * u) := by
  have h1 : (5 : ℤ) ∣ v.re := by
    have k := h ⟨0, 1⟩
    have k' : ((v.re : ℤ) : ZMod 5) = 0 := by simpa [om] using k
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd v.re 5).mp k'
  have h2 : (5 : ℤ) ∣ v.im := by
    have k := h ⟨1, 0⟩
    have k' : ((v.im : ℤ) : ZMod 5) = 0 := by simpa [om] using k
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd v.im 5).mp k'
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h2
  refine ⟨⟨x, y⟩, ?_⟩
  rw [← mul_assoc, c₁_mul_c₂]
  refine Zsqrtd.ext ?_ ?_
  · rw [hx, Zsqrtd.re_mul]
    simp
  · rw [hy, Zsqrtd.im_mul]
    simp

theorem z_mem_of_cen {N : Subgroup Γ} {c : ZMod 5} (hc : c ≠ 0) (h : (of (⟨0, c⟩ : P) : Γ) ∈ N) :
    z ∈ N := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h1 := N.pow_mem h (c⁻¹).val
  have h2 : (⟨0, c⟩ : P) ^ (c⁻¹).val = ⟨0, 1⟩ := by
    have h3 : P.cenHom (Multiplicative.ofAdd c) ^ (c⁻¹).val =
        P.cenHom (Multiplicative.ofAdd ((c⁻¹).val • c)) := by
      rw [← map_pow, ofAdd_nsmul]
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hc] at h3
    exact h3
  rw [← map_pow, h2] at h1
  exact h1

/-- If a normal subgroup does not contain `z`, then the vertex group meets it only in elements
`(v, c)` with `v` divisible by all powers of `2 - i`. -/
theorem pow_dvd_of_mem {N : Subgroup Γ} [N.Normal] (hz : z ∉ N) (n : ℕ) :
    ∀ (v : GaussianInt) (c : ZMod 5), (of (⟨v, c⟩ : P) : Γ) ∈ N → c₁ ^ n ∣ v := by
  induction n with
  | zero => intro v c _; rw [pow_zero]; exact one_dvd v
  | succ n ih =>
    intro v c h
    have hom : ∀ w, om v w = 0 := by
      intro w
      apply eq_zero_of_two_mul
      by_contra hne
      refine hz (z_mem_of_cen hne ?_)
      have h1 : (of (⟨v, c⟩ : P) : Γ) *
          (of (⟨w, 0⟩ : P) * (of (⟨v, c⟩ : P))⁻¹ * (of (⟨w, 0⟩ : P))⁻¹) ∈ N :=
        N.mul_mem h (Subgroup.Normal.conj_mem inferInstance _ (N.inv_mem h) _)
      rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, P.commutator] at h1
      exact h1
    obtain ⟨u, rfl⟩ := dvd_of_om hom
    have h2 : (of (⟨c₂ * (c₂ * u), c⟩ : P) : Γ) ∈ N := by
      rw [← conj_t]
      exact Subgroup.Normal.conj_mem inferInstance _ h _
    have h3 := ih _ _ h2
    have cop : IsCoprime (c₁ ^ n) c₂ := coprime_c.pow_left
    have h4 := cop.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_left h3)
    rw [pow_succ']
    exact mul_dvd_mul_left c₁ (h4.mul_left c₂)

theorem not_all_pow_dvd {m : ℕ} (hm : 0 < m) : ∃ n : ℕ, ¬ c₁ ^ n ∣ (m : GaussianInt) := by
  refine ⟨m * m, fun h => ?_⟩
  have h1 : (Zsqrtd.normMonoidHom c₁ : ℤ) ^ (m * m) ∣ (m : ℤ) * m := by
    have h2 := map_dvd (Zsqrtd.normMonoidHom (d := -1)) h
    rw [map_pow] at h2
    have h3 : Zsqrtd.normMonoidHom ((m : ℕ) : GaussianInt) = (m : ℤ) * m := Zsqrtd.norm_natCast m
    rwa [h3] at h2
  have h4 : (Zsqrtd.normMonoidHom c₁ : ℤ) = 5 := by first | decide | rfl
  rw [h4] at h1
  have h5 : 5 ^ (m * m) ∣ m * m := by exact_mod_cast h1
  have h6 := Nat.le_of_dvd (Nat.mul_pos hm hm) h5
  have h7 : m * m < 5 ^ (m * m) := Nat.lt_pow_self (by norm_num)
  exact absurd h6 (not_le.mpr h7)

/-- The central element `z` lies in every subgroup of finite index of `Γ`. -/
theorem z_mem_of_finiteIndex (H : Subgroup Γ) (hH : H.FiniteIndex) : z ∈ H := by
  by_contra hz
  have hz' : z ∉ H.normalCore := fun h => hz (H.normalCore_le h)
  have hfi : H.normalCore.FiniteIndex := inferInstance
  obtain ⟨m, hm, -, hmem⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero hfi.index_ne_zero (of (⟨1, 0⟩ : P) : Γ)
  obtain ⟨n, hn⟩ := not_all_pow_dvd hm
  rw [← map_pow] at hmem
  have h1 := pow_dvd_of_mem hz' n ((⟨1, 0⟩ : P) ^ m).pos ((⟨1, 0⟩ : P) ^ m).cen hmem
  rw [P.pow_pos', nsmul_one] at h1
  exact hn h1

/-! ### Elements of finite order of the vertex group -/

theorem of_mem_Z_of_isOfFinOrder {p : P} (h : IsOfFinOrder p) : (of p : Γ) ∈ Z := by
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have h1 : n • p.pos = 0 := by rw [← P.pow_pos', hp, P.one_pos']
  have h2 : p.pos = 0 := by
    rw [nsmul_eq_mul] at h1
    rcases mul_eq_zero.mp h1 with h3 | h3
    · exact absurd (Nat.cast_eq_zero.mp h3) hn.ne'
    · exact h3
  have h3 : p = ⟨0, p.cen⟩ := P.ext h2 rfl
  rw [h3]
  exact of_cen_mem_Z p.cen

/-- `Z` is central, so a conjugate of `x` lies in `Z` only if `x` does. -/
theorem conj_mem_Z {g x : Γ} (hx : g⁻¹ * x * g ∈ Z) : x ∈ Z := by
  have key : ∀ (y : Γ) (g : Γ), y ∈ Z → g * y = y * g := by
    rintro _ g ⟨c, rfl⟩
    change g * of (⟨0, c.toAdd⟩ : P) = of (⟨0, c.toAdd⟩ : P) * g
    induction g using HNNExtension.induction_on with
    | of p =>
      rw [← map_mul, ← map_mul]
      refine congrArg (of : P →* Γ) (P.ext ?_ ?_)
      · simp only [P.mul_pos', add_zero, zero_add]
      · simp only [P.mul_cen, om_zero_left, om_zero_right, add_zero]
        ring
    | t =>
      have h := conj_t 0 c.toAdd
      rw [mul_zero, mul_zero] at h
      exact mul_inv_eq_iff_eq_mul.mp h
    | mul x y hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
    | inv x hx => rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hx, mul_inv_cancel_right]
  have h1 := key _ g hx
  have h2 : g⁻¹ * x * g = x := by
    have h3 : g * (g⁻¹ * x * g) = x * g := by group
    rw [h3] at h1
    exact (mul_right_cancel h1).symm
  rw [← h2]
  exact hx

end HaglundCat0Group
