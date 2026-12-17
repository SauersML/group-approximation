/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft

/-!
# Free actions of a countable group on countable sets

Let a group `P` act freely on two countable sets `X₁`, `X₂`, which are not empty.  Then `X₁ × ℕ` and
`X₂ × ℕ` are isomorphic as sets with an action of `P` (`exists_equivariant`).

This replaces normal forms for HNN extensions: to see that an element of `⟨H, t | t p t⁻¹ = φ p⟩` is not
trivial, let the group act on a set.  For the letter `t` one needs a permutation that carries one free
action of `P` to another, and here it is.

Actions are written as homomorphisms to permutations, since one set carries several of them.
-/

@[expose] public noncomputable section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical.FreeAction

theorem perm_inv_apply {X : Type} (f : Equiv.Perm X) (x : X) : f⁻¹ (f x) = x := f.symm_apply_apply x

theorem perm_apply_inv {X : Type} (f : Equiv.Perm X) (x : X) : f (f⁻¹ x) = x := f.apply_symm_apply x

variable {P : Type} [Group P]

/-- Only `1` has fixed points. -/
def IsFree {X : Type} (α : P →* Equiv.Perm X) : Prop := ∀ p x, α p x = x → p = 1

/-- The orbits of the action. -/
def orbits {X : Type} (α : P →* Equiv.Perm X) : Setoid X where
  r x y := ∃ p, α p x = y
  iseqv :=
    { refl := fun x ↦ ⟨1, by rw [map_one, Equiv.Perm.one_apply]⟩
      symm := fun {x y} ⟨p, hp⟩ ↦ ⟨p⁻¹, by rw [← hp, map_inv, perm_inv_apply]⟩
      trans := fun {x y z} ⟨p, hp⟩ ⟨q, hq⟩ ↦ ⟨q * p, by
        rw [map_mul, Equiv.Perm.mul_apply, hp, hq]⟩ }

/-- A set with a free action, times `ℕ`, is `P × ℕ`. -/
theorem exists_model {X : Type} [Countable X] [Nonempty X] (α : P →* Equiv.Perm X)
    (hα : IsFree α) : ∃ e : P × ℕ ≃ X × ℕ, ∀ p q n,
      e (p * q, n) = (α p (e (q, n)).1, (e (q, n)).2) := by
  let O := Quotient (orbits α)
  let s : O → X := Quotient.out
  have hs : ∀ x, ∃ p, α p (s (Quotient.mk (orbits α) x)) = x := fun x ↦
    Quotient.mk_out (s := orbits α) x
  let f : P × O → X := fun w ↦ α w.1 (s w.2)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨p, o⟩ ⟨q, u⟩ h
      have h1 : α p (s o) = α q (s u) := h
      have h2 : α (q⁻¹ * p) (s o) = s u := by
        rw [map_mul, Equiv.Perm.mul_apply, h1, map_inv, perm_inv_apply]
      have h3 : o = u := by
        rw [← Quotient.out_eq o, ← Quotient.out_eq u]
        exact Quotient.sound (s := orbits α) ⟨q⁻¹ * p, h2⟩
      subst h3
      have h4 := hα _ _ h2
      rw [inv_mul_eq_one] at h4
      rw [h4]
    · intro x
      obtain ⟨p, hp⟩ := hs x
      exact ⟨(p, Quotient.mk (orbits α) x), hp⟩
  haveI : Countable O := Quotient.countable
  haveI : Nonempty O := ⟨Quotient.mk (orbits α) (Classical.arbitrary X)⟩
  obtain ⟨c⟩ : Nonempty (ℕ ≃ O × ℕ) := nonempty_equiv_of_countable
  refine ⟨((Equiv.refl P).prodCongr c).trans
    ((Equiv.prodAssoc P O ℕ).symm.trans ((Equiv.ofBijective f hf).prodCongr (Equiv.refl ℕ))),
    fun p q n ↦ ?_⟩
  change (α (p * q) (s (c n).1), (c n).2) = (α p (α q (s (c n).1)), (c n).2)
  rw [map_mul, Equiv.Perm.mul_apply]

/-- **Two free actions become isomorphic after multiplication with `ℕ`.** -/
theorem exists_equivariant {X₁ X₂ : Type} [Countable X₁] [Nonempty X₁] [Countable X₂] [Nonempty X₂]
    (α₁ : P →* Equiv.Perm X₁) (α₂ : P →* Equiv.Perm X₂) (h₁ : IsFree α₁) (h₂ : IsFree α₂) :
    ∃ τ : X₁ × ℕ ≃ X₂ × ℕ, ∀ p w, τ (α₁ p w.1, w.2) = (α₂ p (τ w).1, (τ w).2) := by
  obtain ⟨e₁, he₁⟩ := exists_model α₁ h₁
  obtain ⟨e₂, he₂⟩ := exists_model α₂ h₂
  refine ⟨e₁.symm.trans e₂, fun p w ↦ ?_⟩
  obtain ⟨⟨q, n⟩, rfl⟩ := e₁.surjective w
  rw [← he₁ p q n]
  change e₂ (e₁.symm (e₁ (p * q, n))) = _
  rw [Equiv.symm_apply_apply, he₂]
  change _ = (α₂ p (e₂ (e₁.symm (e₁ (q, n)))).1, (e₂ (e₁.symm (e₁ (q, n)))).2)
  rw [Equiv.symm_apply_apply]

/-! ## The same over a set with an action -/

/-- A map onto `Q`, times `ℕ`, is `Q × ℕ`. -/
theorem exists_fiberwise {O Q : Type} [Countable O] (c : O → Q) (hc : Function.Surjective c) :
    ∃ ε : Q × ℕ ≃ O × ℕ, ∀ w, c (ε w).1 = w.1 := by
  have h : ∀ q, Nonempty (ℕ ≃ {o // c o = q} × ℕ) := fun q ↦ by
    obtain ⟨o, ho⟩ := hc q
    haveI : Nonempty {o // c o = q} := ⟨⟨o, ho⟩⟩
    exact nonempty_equiv_of_countable
  have k : ∀ q, ℕ ≃ {o // c o = q} × ℕ := fun q ↦ Classical.choice (h q)
  refine ⟨⟨fun w ↦ ((k w.1 w.2).1.1, (k w.1 w.2).2),
    fun v ↦ (c v.1, (k (c v.1)).symm (⟨v.1, rfl⟩, v.2)), fun w ↦ ?_, fun v ↦ ?_⟩, fun w ↦ ?_⟩
  · obtain ⟨q, n⟩ := w
    have h1 : ∀ (r : Q) (a : {o // c o = r} × ℕ), ((c a.1.1,
        (k (c a.1.1)).symm (⟨a.1.1, rfl⟩, a.2)) : Q × ℕ) = (r, (k r).symm a) := by
      rintro r ⟨⟨o, rfl⟩, m⟩
      rfl
    refine (h1 q (k q n)).trans ?_
    rw [Equiv.symm_apply_apply]
  · obtain ⟨o, m⟩ := v
    change (((k (c o) ((k (c o)).symm (⟨o, rfl⟩, m))).1.1,
      (k (c o) ((k (c o)).symm (⟨o, rfl⟩, m))).2) : O × ℕ) = (o, m)
    rw [Equiv.apply_symm_apply]
  · exact (k w.1 w.2).1.2

/-- A set `X` with a free action and an equivariant map onto `B`, times `ℕ`, is determined by `B`. -/
theorem exists_model_over {B X : Type} [Countable X] (β : P →* Equiv.Perm B) (α : P →* Equiv.Perm X)
    (hα : IsFree α) (lev : X → B) (hlev : ∀ p x, lev (α p x) = β p (lev x))
    (hsurj : Function.Surjective lev) :
    ∃ e : P × (Quotient (orbits β) × ℕ) ≃ X × ℕ,
      (∀ p q w, e (p * q, w) = (α p (e (q, w)).1, (e (q, w)).2)) ∧
        ∀ p w, lev (e (p, w)).1 = β p (Quotient.out w.1) := by
  let O := Quotient (orbits α)
  let c : O → Quotient (orbits β) := fun o ↦ Quotient.mk (orbits β) (lev (Quotient.out o))
  have hout : ∀ x, ∃ p, α p (Quotient.out (Quotient.mk (orbits α) x)) = x := fun x ↦
    Quotient.mk_out (s := orbits α) x
  have hc : Function.Surjective c := fun q ↦ by
    obtain ⟨x, hx⟩ := hsurj (Quotient.out q)
    refine ⟨Quotient.mk (orbits α) x, ?_⟩
    obtain ⟨p, hp⟩ := hout x
    rw [← Quotient.out_eq q]
    refine Quotient.sound (s := orbits β) ⟨p, ?_⟩
    rw [← hlev, hp, hx]
  -- representatives of the orbits with the chosen levels
  have hs : ∀ o : O, ∃ x, Quotient.mk (orbits α) x = o ∧ lev x = Quotient.out (c o) := fun o ↦ by
    obtain ⟨p, hp⟩ := (orbits β).iseqv.symm (Quotient.mk_out (s := orbits β) (lev (Quotient.out o)))
    refine ⟨α p (Quotient.out o), ?_, ?_⟩
    · conv_rhs => rw [← Quotient.out_eq o]
      exact (Quotient.sound (s := orbits α) ⟨p, rfl⟩).symm
    · rw [hlev]
      exact hp
  choose s hs1 hs2 using hs
  let f : P × O → X := fun w ↦ α w.1 (s w.2)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨p, o⟩ ⟨q, u⟩ h
      have h1 : α p (s o) = α q (s u) := h
      have h2 : α (q⁻¹ * p) (s o) = s u := by
        rw [map_mul, Equiv.Perm.mul_apply, h1, map_inv, perm_inv_apply]
      have h3 : o = u := by
        rw [← hs1 o, ← hs1 u]
        exact Quotient.sound (s := orbits α) ⟨q⁻¹ * p, h2⟩
      subst h3
      have h4 := hα _ _ h2
      rw [inv_mul_eq_one] at h4
      rw [h4]
    · intro x
      obtain ⟨p, hp⟩ := Quotient.exact (s := orbits α) (hs1 (Quotient.mk (orbits α) x))
      exact ⟨(p, Quotient.mk (orbits α) x), hp⟩
  haveI : Countable O := Quotient.countable
  obtain ⟨ε, hε⟩ := exists_fiberwise c hc
  refine ⟨((Equiv.refl P).prodCongr ε).trans
    ((Equiv.prodAssoc P O ℕ).symm.trans ((Equiv.ofBijective f hf).prodCongr (Equiv.refl ℕ))),
    fun p q w ↦ ?_, fun p w ↦ ?_⟩
  · change (α (p * q) (s (ε w).1), (ε w).2) = (α p (α q (s (ε w).1)), (ε w).2)
    rw [map_mul, Equiv.Perm.mul_apply]
  · change lev (α p (s (ε w).1)) = _
    rw [hlev, hs2, hε]

/-- **Two free actions over the same set become isomorphic over it after multiplication with `ℕ`.** -/
theorem exists_equivariant_over {B X₁ X₂ : Type} [Countable X₁] [Countable X₂]
    (β : P →* Equiv.Perm B) (α₁ : P →* Equiv.Perm X₁) (α₂ : P →* Equiv.Perm X₂)
    (h₁ : IsFree α₁) (h₂ : IsFree α₂) (lev₁ : X₁ → B) (lev₂ : X₂ → B)
    (hl₁ : ∀ p x, lev₁ (α₁ p x) = β p (lev₁ x)) (hl₂ : ∀ p x, lev₂ (α₂ p x) = β p (lev₂ x))
    (hs₁ : Function.Surjective lev₁) (hs₂ : Function.Surjective lev₂) :
    ∃ τ : X₁ × ℕ ≃ X₂ × ℕ, (∀ p w, τ (α₁ p w.1, w.2) = (α₂ p (τ w).1, (τ w).2)) ∧
      ∀ w, lev₂ (τ w).1 = lev₁ w.1 := by
  obtain ⟨e₁, he₁, hv₁⟩ := exists_model_over β α₁ h₁ lev₁ hl₁ hs₁
  obtain ⟨e₂, he₂, hv₂⟩ := exists_model_over β α₂ h₂ lev₂ hl₂ hs₂
  refine ⟨e₁.symm.trans e₂, fun p w ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨⟨q, v⟩, rfl⟩ := e₁.surjective w
    rw [← he₁ p q v]
    change e₂ (e₁.symm (e₁ (p * q, v))) = _
    rw [Equiv.symm_apply_apply, he₂]
    change _ = (α₂ p (e₂ (e₁.symm (e₁ (q, v)))).1, (e₂ (e₁.symm (e₁ (q, v)))).2)
    rw [Equiv.symm_apply_apply]
  · obtain ⟨⟨q, v⟩, rfl⟩ := e₁.surjective w
    change lev₂ (e₂ (e₁.symm (e₁ (q, v)))).1 = _
    rw [Equiv.symm_apply_apply, hv₁, hv₂]

end AsphericalHopfQuestion.Aspherical.FreeAction
