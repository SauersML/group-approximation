/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.CliqueCylinder

/-!
# The new letter of a cylinder

* `Letter hm hp`: the group `⟨Γ, t | t (m x) t⁻¹ = p x⟩` for two injective maps `m p : P → Γ`.  It
  is an HNN extension in the sense of Mathlib.
* `letter_lift`: its universal property, in the form that the wall needs.
* `along φ k`: the product of the first `k` elements along a closed walk.
* `seamElt_step`: in a group with `a * s = s * b`, where `a` and `b` are the elements of two closed
  walks, the elements `(a up to i)⁻¹ * s * (b up to i)` fit together around the cylinder.
* `attachVoltage`: **the group elements on a graph with one more cylinder**, in the group with one
  more letter.
* `zpowers_of`, `zpowers_t`: which elements of the new group have infinite order.  This is what the
  next cylinder needs.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

noncomputable section

/-! ## One more letter -/

section Letter

variable {P Γ : Type} [Group P] [Group Γ] {m p : P →* Γ}

/-- The isomorphism from the first copy of `P` to the second. -/
def glueOf (hm : Function.Injective m) (hp : Function.Injective p) : m.range ≃* p.range :=
  (MonoidHom.ofInjective hm).symm.trans (MonoidHom.ofInjective hp)

variable (hm : Function.Injective m) (hp : Function.Injective p)

theorem glueOf_apply (x : P) (h : m x ∈ m.range) : (glueOf hm hp ⟨m x, h⟩ : Γ) = p x := by
  have h₁ : (⟨m x, h⟩ : m.range) = MonoidHom.ofInjective hm x := Subtype.ext rfl
  have h₂ : glueOf hm hp ⟨m x, h⟩ = MonoidHom.ofInjective hp x := by
    rw [h₁, glueOf, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  exact congrArg Subtype.val h₂

/-- `⟨Γ, t | t (m x) t⁻¹ = p x⟩` -/
abbrev Letter : Type := HNNExtension Γ m.range p.range (glueOf hm hp)

theorem letter_rel (x : P) : (HNNExtension.t : Letter hm hp) * HNNExtension.of (m x) =
    HNNExtension.of (p x) * HNNExtension.t := by
  have h := HNNExtension.t_mul_of (φ := glueOf hm hp) ⟨m x, x, rfl⟩
  rwa [glueOf_apply] at h

/-- **The universal property.** -/
theorem letter_lift {H : Type*} [Group H] (f : Γ →* H) (s : H)
    (h : ∀ x, f (p x) * s = s * f (m x)) :
    ∃ F : Letter hm hp →* H, F.comp HNNExtension.of = f ∧ F HNNExtension.t = s := by
  have h' : ∀ a : m.range, s * f (a : Γ) = f (glueOf hm hp a : Γ) * s := by
    rintro ⟨_, x, rfl⟩
    rw [glueOf_apply]
    exact (h x).symm
  exact ⟨HNNExtension.lift f s h', MonoidHom.ext fun g ↦ HNNExtension.lift_of f s h' g,
    HNNExtension.lift_t f s h'⟩

/-- The new letter has infinite order. -/
theorem zpowers_t :
    Function.Injective (zpowersHom (Letter hm hp) (HNNExtension.t : Letter hm hp)) := by
  obtain ⟨F, -, hF⟩ := letter_lift hm hp (1 : Γ →* Multiplicative ℤ) (Multiplicative.ofAdd 1)
    fun x ↦ by rw [MonoidHom.one_apply, MonoidHom.one_apply, one_mul, mul_one]
  intro x y e
  have e' := congrArg F e
  rw [zpowersHom_apply, zpowersHom_apply, map_zpow, map_zpow, hF, ← ofAdd_zsmul, ← ofAdd_zsmul,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at e'
  exact e'

end Letter

section Order

variable {Γ Γ' : Type} [Group Γ] [Group Γ']

theorem zpowersHom_one (a : Γ) : zpowersHom Γ a (Multiplicative.ofAdd 1) = a := by
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]

/-- An element of infinite order keeps it in a larger group. -/
theorem zpowers_of {ι : Γ →* Γ'} (hι : Function.Injective ι) {a : Γ}
    (ha : Function.Injective (zpowersHom Γ a)) : Function.Injective (zpowersHom Γ' (ι a)) := by
  intro x y e
  refine ha (hι ?_)
  rw [zpowersHom_apply, zpowersHom_apply] at e ⊢
  rw [map_zpow, map_zpow, e]

end Order

/-! ## Closed walks and the elements along the seam -/

section Along

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {n : ℕ}

/-- The product of the first `k` elements. -/
def along (φ : ZMod n → Γ) : ℕ → Γ
  | 0 => 1
  | k + 1 => along φ k * φ (k : ZMod n)

theorem along_zero (φ : ZMod n → Γ) : along φ 0 = 1 := rfl

theorem along_succ (φ : ZMod n → Γ) (k : ℕ) : along φ (k + 1) = along φ k * φ (k : ZMod n) := rfl

theorem along_map (ι : Γ →* Γ') (φ : ZMod n → Γ) (k : ℕ) :
    along (fun i ↦ ι (φ i)) k = ι (along φ k) := by
  induction k with
  | zero => rw [along_zero, along_zero, map_one]
  | succ k h => rw [along_succ, along_succ, map_mul, h]

/-- The element of the new edge at `i`. -/
def seamElt (φ ψ : ZMod n → Γ) (s : Γ) (i : ZMod n) : Γ :=
  (along φ i.val)⁻¹ * s * along ψ i.val

/-- The next vertex of a circle has the next number, or it is the first one. -/
theorem val_succ [NeZero n] (i : ZMod n) :
    (i.val + 1 < n ∧ (i + 1).val = i.val + 1) ∨ (i.val + 1 = n ∧ i + 1 = 0) := by
  have e : ((i.val + 1 : ℕ) : ZMod n) = i + 1 := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rcases Nat.lt_or_ge (i.val + 1) n with k | k
  · exact Or.inl ⟨k, by rw [← e, ZMod.val_natCast, Nat.mod_eq_of_lt k]⟩
  · have hn : i.val + 1 = n := le_antisymm (ZMod.val_lt i) k
    exact Or.inr ⟨hn, by rw [← e, hn, ZMod.natCast_self]⟩

/-- **The elements of the new edges fit together**, also at the last step around the circle. -/
theorem seamElt_step [NeZero n] {φ ψ : ZMod n → Γ} {s : Γ}
    (h : along φ n * s = s * along ψ n) (i : ZMod n) :
    φ i * seamElt φ ψ s (i + 1) = seamElt φ ψ s i * ψ i := by
  have hi : ((i.val : ℕ) : ZMod n) = i := ZMod.natCast_zmod_val i
  have a := along_succ φ i.val
  have b := along_succ ψ i.val
  rw [hi] at a b
  rcases val_succ i with ⟨-, e'⟩ | ⟨hn, e'⟩
  · rw [seamElt, seamElt, e', a, b]
    group
  · rw [hn] at a b
    rw [a, b] at h
    have h' : φ i * s = (along φ i.val)⁻¹ * (s * (along ψ i.val * ψ i)) := by
      rw [← h]
      group
    rw [seamElt, seamElt, e', ZMod.val_zero, along_zero, along_zero, inv_one, one_mul, mul_one, h']
    group

end Along

/-! ## One more cylinder -/

section Attach

variable {V : Type} {G : SimpleGraph V} {Γ : Type} [Group Γ]

/-- The same group elements, seen in another group. -/
def Voltage.map {Γ' : Type} [Group Γ'] (γ : Voltage G Γ) (ι : Γ →* Γ') : Voltage G Γ' where
  g y z := ι (γ.g y z)
  self y := (congrArg ι (γ.self y)).trans (map_one ι)
  symm y z h := (congrArg ι (γ.symm y z h)).trans (map_inv ι _)
  tri x y z h h' h'' := (map_mul ι _ _).symm.trans (congrArg ι (γ.tri x y z h h' h''))

variable {n : ℕ} (γ : Voltage G Γ)

/-- The elements of the steps of a closed walk. -/
def Voltage.steps (f : ZMod n → V) (i : ZMod n) : Γ := γ.g (f i) (f (i + 1))

/-- The element of a closed walk. -/
def Voltage.around (f : ZMod n → V) : Γ := along (γ.steps f) n

variable [NeZero n] {f g : ZMod n → V}

/-- The new elements at the seam of a cylinder along closed walks `f` and `g` without a common
vertex, whose elements `a` and `b` have infinite order.  They lie in the group with one more letter
`t`, where `a * t = t * b`. -/
def attachSeam {a b : Γ} (hf : ∀ i, Close G (f i) (f (i + 1)))
    (hg : ∀ i, Close G (g i) (g (i + 1))) (hd : ∀ i j, f i ≠ g j) (ea : γ.around f = a)
    (eb : γ.around g = b) (hb : Function.Injective (zpowersHom Γ b))
    (ha : Function.Injective (zpowersHom Γ a)) :
    Seam ((γ.map (HNNExtension.of : Γ →* Letter hb ha)).pull (cylBack_simplicial hf hg)) seamRel
      cSide mSide :=
  cylinderSeam (γ.map (HNNExtension.of : Γ →* Letter hb ha)) hf hg hd
    (w := seamElt (fun i ↦ (HNNExtension.of (γ.steps f i) : Letter hb ha))
      (fun i ↦ (HNNExtension.of (γ.steps g i) : Letter hb ha)) HNNExtension.t)
    fun i ↦ seamElt_step (φ := fun i ↦ (HNNExtension.of (γ.steps f i) : Letter hb ha))
      (ψ := fun i ↦ (HNNExtension.of (γ.steps g i) : Letter hb ha)) (s := HNNExtension.t) (by
        have h := letter_rel hb ha (Multiplicative.ofAdd 1)
        rw [zpowersHom_one, zpowersHom_one] at h
        rw [along_map, along_map]
        change HNNExtension.of (γ.around f) * HNNExtension.t =
          HNNExtension.t * HNNExtension.of (γ.around g)
        rw [ea, eb]
        exact h.symm) i

/-- **The group elements on a graph with one more cylinder.** -/
def attachVoltage {a b : Γ} (hf : ∀ i, Close G (f i) (f (i + 1)))
    (hg : ∀ i, Close G (g i) (g (i + 1))) (hd : ∀ i j, f i ≠ g j) (ea : γ.around f = a)
    (eb : γ.around g = b) (hb : Function.Injective (zpowersHom Γ b))
    (ha : Function.Injective (zpowersHom Γ a)) : Voltage (cylinder G f g) (Letter hb ha) :=
  (attachSeam γ hf hg hd ea eb hb ha).sew

/-- The element of the first edge of the seam is the new letter. -/
theorem attachSeam_first {a b : Γ} (hf : ∀ i, Close G (f i) (f (i + 1)))
    (hg : ∀ i, Close G (g i) (g (i + 1))) (hd : ∀ i j, f i ≠ g j) (ea : γ.around f = a)
    (eb : γ.around g = b) (hb : Function.Injective (zpowersHom Γ b))
    (ha : Function.Injective (zpowersHom Γ a)) :
    (attachVoltage γ hf hg hd ea eb hb ha).g (c₀ 0) (m₀ 0) = HNNExtension.t := by
  refine ((attachSeam γ hf hg hd ea eb hb ha).val_new (u := c₀ 0) (v := m₀ 0)
    ⟨0, Or.inl ⟨rfl, rfl⟩⟩).trans ?_
  change seamElt _ _ HNNExtension.t 0 *
    (HNNExtension.of (γ.g (g 0) (g 0)) : Letter hb ha) = HNNExtension.t
  rw [γ.self, map_one, mul_one, seamElt, ZMod.val_zero, along_zero, along_zero, inv_one, one_mul,
    mul_one]

end Attach

end

end AsphericalHopfQuestion.Aspherical
