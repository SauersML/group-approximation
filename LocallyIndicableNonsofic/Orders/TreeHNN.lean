/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LocallyIndicableNonsofic.Orders.HNN
public import LocallyIndicableNonsofic.Orders.TreeFixed

/-!
# HNN extensions over relatively indicable subgroups

Let `HNNExtension G A B φ` be the HNN extension of `G` with one letter `t` and `t a t⁻¹ = φ a` for `a` in `A`.

**Theorem** (`relIndicable_range_of`).  If `A` and `B` are relatively indicable in `G`, then `G` is relatively indicable in the HNN
extension.  So the HNN extension is locally indicable, if `G` is (`locallyIndicable_hnn`).

The HNN extension acts on its tree: the vertices are the cosets of `G`, and there is an edge from the coset of `x` to the coset of
`x * t`.  That this is a tree follows from the universal property (`exists_potential`): given a number for each edge, let `t` act on
the pairs of an element and a number such that the number of the edge is added on the way.
-/

@[expose] public section


namespace LocallyIndicableNonsofic.Orders

open HNNExtension MulAction Relation

noncomputable section

variable {G : Type*} [Group G] {A B : Subgroup G} {φ : A ≃* B}

/-- Numbers on the edges are the differences of a function on the vertices.  The edge from `x` to `x * t` is the edge from `x * b` to
`x * b * t` for `b` in `B`. -/
theorem exists_potential (w : HNNExtension G A B φ → ℤ) (hw : ∀ x, ∀ b ∈ B, w (x * of b) = w x) :
    ∃ f : HNNExtension G A B φ → ℤ, (∀ x g, f (x * of g) = f x) ∧ ∀ x, f (x * t) = f x + w x := by
  -- the letter `t⁻¹`
  let T : Equiv.Perm (HNNExtension G A B φ × ℤ) := {
    toFun := fun p => (p.1 * t, p.2 + w p.1)
    invFun := fun p => (p.1 * t⁻¹, p.2 - w (p.1 * t⁻¹))
    left_inv := fun p => by
      dsimp only
      rw [mul_inv_cancel_right, add_sub_cancel_right]
    right_inv := fun p => by
      dsimp only
      rw [inv_mul_cancel_right, sub_add_cancel] }
  let S : G →* Equiv.Perm (HNNExtension G A B φ × ℤ) := {
    toFun := fun g => {
      toFun := fun p => (p.1 * of g⁻¹, p.2)
      invFun := fun p => (p.1 * of g, p.2)
      left_inv := fun p => by
        dsimp only
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
      right_inv := fun p => by
        dsimp only
        rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] }
    map_one' := Equiv.ext fun p => by
      show (p.1 * of (1 : G)⁻¹, p.2) = p
      rw [inv_one, map_one, mul_one]
    map_mul' := fun a b => Equiv.ext fun p => by
      show (p.1 * of (a * b)⁻¹, p.2) = (p.1 * of b⁻¹ * of a⁻¹, p.2)
      rw [mul_inv_rev, map_mul, mul_assoc] }
  let ρ : HNNExtension G A B φ →* Equiv.Perm (HNNExtension G A B φ × ℤ) := HNNExtension.lift S T⁻¹ (by
    intro a
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
    refine Equiv.ext fun p => ?_
    show (p.1 * t * of (a : G)⁻¹, p.2 + w p.1) = (p.1 * of (φ a : G)⁻¹ * t, p.2 + w (p.1 * of (φ a : G)⁻¹))
    have h1 : (t * of (a : G)⁻¹ : HNNExtension G A B φ) = of (φ a : G)⁻¹ * t := by
      have h2 := t_mul_of (φ := φ) a⁻¹
      rwa [map_inv] at h2
    rw [hw _ _ (B.inv_mem (φ a).2), mul_assoc, h1, mul_assoc])
  have hS : ∀ g p, ρ (of g) p = (p.1 * of g⁻¹, p.2) := fun g p => by
    show HNNExtension.lift S T⁻¹ _ (of g) p = _
    rw [HNNExtension.lift_of]; rfl
  have hT : ∀ p, ρ t⁻¹ p = (p.1 * t, p.2 + w p.1) := fun p => by
    show HNNExtension.lift S T⁻¹ _ t⁻¹ p = _
    rw [map_inv, HNNExtension.lift_t, inv_inv]; rfl
  have hTi : ∀ p, ρ t p = (p.1 * t⁻¹, p.2 - w (p.1 * t⁻¹)) := fun p => by
    show HNNExtension.lift S T⁻¹ _ t p = _
    rw [HNNExtension.lift_t]; rfl
  have hfst : ∀ x p, (ρ x p).1 = p.1 * x⁻¹ := by
    intro x
    induction x using HNNExtension.induction_on with
    | of g => intro p; rw [hS, map_inv]
    | t => intro p; rw [hTi]
    | mul a b ha hb => intro p; rw [map_mul, Equiv.Perm.mul_apply, ha, hb, mul_inv_rev, mul_assoc]
    | inv a ha =>
      intro p
      have h1 := ha (ρ a⁻¹ p)
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply] at h1
      rw [h1, inv_inv, inv_mul_cancel_right]
  refine ⟨fun x => (ρ x⁻¹ (1, 0)).2, fun x g => ?_, fun x => ?_⟩
  · dsimp only
    rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply, ← map_inv (of (φ := φ)), hS]
  · dsimp only
    rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply, hT]
    dsimp only
    rw [hfst, one_mul, inv_inv]

variable (φ) in
/-- The vertices: the cosets of `G`. -/
abbrev Vertex : Type _ := HNNExtension G A B φ ⧸ (of : G →* HNNExtension G A B φ).range

variable (φ) in
/-- The edges: from the coset of `x` to the coset of `x * t`, and back. -/
def Edge (p q : Vertex φ) : Prop :=
  ∃ (x : HNNExtension G A B φ) (u : ℤˣ), p = x ∧ q = (x * t ^ (u : ℤ) : HNNExtension G A B φ)

theorem coset_mul_of (x : HNNExtension G A B φ) (g : G) : ((x * of g : HNNExtension G A B φ) : Vertex φ) = x :=
  QuotientGroup.eq.2 ⟨g⁻¹, by rw [mul_inv_rev, inv_mul_cancel_right, map_inv]⟩

theorem smul_coset (a x : HNNExtension G A B φ) : a • (x : Vertex φ) = (a * x : HNNExtension G A B φ) := rfl

/-- `t ^ u` carries only elements of the edge group to `G`. -/
theorem conj_mem_range {u : ℤˣ} {g : G} :
    (t ^ (u : ℤ) * of g * (t ^ (u : ℤ))⁻¹ : HNNExtension G A B φ) ∈ (of : G →* HNNExtension G A B φ).range
      ↔ g ∈ toSubgroup A B u := by
  constructor
  · intro h
    by_contra hg
    have h1 := ReducedWord.toList_eq_nil_of_mem_of_range φ ⟨1, [(u, g), (-u, 1)], List.isChain_cons.2 ⟨by
      rintro ⟨v, g'⟩ _ h2
      exact absurd h2 hg, List.isChain_singleton _⟩⟩ (by
        have e : (NormalWord.ReducedWord.prod φ ⟨1, [(u, g), (-u, 1)], List.isChain_cons.2 ⟨by
            rintro ⟨v, g'⟩ _ h2
            exact absurd h2 hg, List.isChain_singleton _⟩⟩ : HNNExtension G A B φ)
            = t ^ (u : ℤ) * of g * (t ^ (u : ℤ))⁻¹ := by
          simp [NormalWord.ReducedWord.prod, mul_assoc]
        rw [e]; exact h)
    cases h1
  · intro h
    obtain ⟨k, _, hk⟩ := exists_carry (φ := φ) u h
    exact ⟨k, by rw [hk, mul_inv_cancel_right]⟩

/-- **The tree of an HNN extension.** -/
theorem isTreeAction_hnn : IsTreeAction (HNNExtension G A B φ) (Edge φ) where
  symm := by
    rintro _ _ ⟨x, u, rfl, rfl⟩
    exact ⟨x * t ^ (u : ℤ), -u, rfl, by rw [Units.val_neg, zpow_neg, mul_inv_cancel_right]⟩
  smul := by
    rintro a _ _ ⟨x, u, rfl, rfl⟩
    exact ⟨a * x, u, rfl, by rw [smul_coset, mul_assoc]⟩
  potential := by
    intro W
    obtain ⟨f, h1, h2⟩ := exists_potential (φ := φ) (fun x => W x (x * t : HNNExtension G A B φ) - W (x * t : HNNExtension G A B φ) x)
      (by
        intro x b hb
        have h3 : (x * of b * t : HNNExtension G A B φ) = x * t * of (φ.symm ⟨b, hb⟩ : G) := by
          have h4 := t_mul_of (φ := φ) (φ.symm ⟨b, hb⟩)
          rw [MulEquiv.apply_symm_apply] at h4
          rw [mul_assoc, mul_assoc, h4]
        rw [h3, coset_mul_of, coset_mul_of])
    refine ⟨fun p => Quotient.liftOn' p f fun x y h => ?_, ?_⟩
    · obtain ⟨g, hg⟩ := QuotientGroup.leftRel_apply.1 h
      rw [← mul_inv_cancel_left x y, ← hg, h1]
    · rintro _ _ ⟨x, u, rfl, rfl⟩
      show f (x * t ^ (u : ℤ)) - f x = _
      rcases Int.units_eq_one_or u with rfl | rfl
      · rw [Units.val_one, zpow_one, h2]; ring
      · have h3 := h2 (x * t⁻¹)
        rw [inv_mul_cancel_right] at h3
        rw [Units.val_neg, Units.val_one, zpow_neg, zpow_one, h3]; ring
  connected := by
    have h1 : ∀ x y : HNNExtension G A B φ, ReflTransGen (Edge φ) (y : Vertex φ) (y * x : HNNExtension G A B φ) := by
      intro x
      induction x using HNNExtension.induction_on with
      | of g => intro y; rw [coset_mul_of]
      | t => intro y; exact .single ⟨y, 1, rfl, by rw [Units.val_one, zpow_one]⟩
      | mul a b ha hb => intro y; rw [← mul_assoc]; exact (ha y).trans (hb _)
      | inv a ha =>
        intro y
        have h2 := ha (y * a⁻¹)
        rw [inv_mul_cancel_right] at h2
        clear ha
        have h3 : ∀ {p q : Vertex φ}, ReflTransGen (Edge φ) p q → ReflTransGen (Edge φ) q p := by
          intro p q h
          induction h with
          | refl => exact .refl
          | tail _ h ih =>
            obtain ⟨x, u, rfl, rfl⟩ := h
            exact ReflTransGen.head ⟨x * t ^ (u : ℤ), -u, rfl, by rw [Units.val_neg, zpow_neg, mul_inv_cancel_right]⟩ ih
        exact h3 h2
    intro p q
    induction p using QuotientGroup.induction_on with
    | H x =>
      induction q using QuotientGroup.induction_on with
      | H y =>
        have h2 := h1 (x⁻¹ * y) x
        rwa [mul_inv_cancel_left] at h2
  no_inversion := by
    -- the sum of the exponents of `t`
    let χ : HNNExtension G A B φ →* Multiplicative ℤ := HNNExtension.lift 1 (Multiplicative.ofAdd 1) fun a => by
      rw [MonoidHom.one_apply, MonoidHom.one_apply, mul_one, one_mul]
    have h1 : ∀ x y : HNNExtension G A B φ, (x : Vertex φ) = y → χ x = χ y := by
      intro x y h
      obtain ⟨g, hg⟩ := QuotientGroup.eq.1 h
      have h2 : χ (x⁻¹ * y) = 1 := by
        rw [← hg]
        show HNNExtension.lift 1 (Multiplicative.ofAdd 1) _ (of g) = 1
        rw [HNNExtension.lift_of, MonoidHom.one_apply]
      rw [map_mul, map_inv, inv_mul_eq_one] at h2
      exact h2
    have h2 : χ t = Multiplicative.ofAdd 1 := HNNExtension.lift_t _ _ _
    rintro a _ _ ⟨x, u, rfl, rfl⟩ h3 h4
    rw [smul_coset] at h3 h4
    have h5 := congrArg Multiplicative.toAdd (h1 _ _ h3)
    have h6 := congrArg Multiplicative.toAdd (h1 _ _ h4)
    simp only [map_mul, map_zpow, h2, toAdd_mul, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one] at h5 h6
    have h7 := Units.ne_zero u
    omega

/-- **`G` is relatively indicable in the HNN extension**, if both edge groups are relatively indicable in `G`. -/
theorem relIndicable_range_of (hA : RelIndicable A) (hB : RelIndicable B) :
    RelIndicable (of : G →* HNNExtension G A B φ).range := by
  have h1 := relIndicable_stabilizer (isTreeAction_hnn (φ := φ)) (by
    rintro _ _ ⟨x, u, rfl, rfl⟩ H F hx hF hFH hH hne
    have hK : RelIndicable (toSubgroup A B (-u)) := by
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact hB
      · have e : toSubgroup A B (-(-1 : ℤˣ)) = A := by rw [neg_neg]; rfl
        rw [e]; exact hA
    let f : G →* HNNExtension G A B φ := (MulAut.conj x).toMonoidHom.comp of
    have hf : ∀ g, f g = x * of g * x⁻¹ := fun g => rfl
    refine exists_addOn_of_le_range hK (f := f) ((MulAut.conj x).injective.comp (of_injective φ)) (fun g => ?_) (hx.trans ?_)
      hF hFH hH hne
    · rw [mem_stabilizer_iff, smul_coset, eq_comm, QuotientGroup.eq, hf, ← conj_mem_range (φ := φ)]
      have e : (x * t ^ (u : ℤ))⁻¹ * (x * of g * x⁻¹ * (x * t ^ (u : ℤ)))
          = (t ^ ((-u : ℤˣ) : ℤ) * of g * (t ^ ((-u : ℤˣ) : ℤ))⁻¹ : HNNExtension G A B φ) := by
        rw [Units.val_neg, zpow_neg, inv_inv]
        simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      rw [e]
    · intro a ha
      rw [mem_stabilizer_iff, smul_coset, eq_comm, QuotientGroup.eq] at ha
      obtain ⟨g, hg⟩ := ha
      exact ⟨g, by rw [hf, hg]; simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]⟩) ((1 : HNNExtension G A B φ) : Vertex φ)
  rwa [stabilizer_quotient] at h1

/-- **HNN extensions over relatively indicable subgroups are locally indicable.** -/
theorem locallyIndicable_hnn (hG : LocallyIndicable G) (hA : RelIndicable A) (hB : RelIndicable B) :
    LocallyIndicable (HNNExtension G A B φ) :=
  hG.of_range (of_injective φ) (relIndicable_range_of hA hB)

end

end LocallyIndicableNonsofic.Orders
