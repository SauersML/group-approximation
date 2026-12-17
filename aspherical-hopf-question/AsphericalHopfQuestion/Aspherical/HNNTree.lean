/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.PermHomology

/-!
# The tree of an HNN extension, without normal forms

Let `Γ = ⟨G, t | t a t⁻¹ = φ a, a ∈ A⟩`.  Its vertices are the cosets of `G`, its edges the cosets of
`A`; the edge `gA` leads from `g t⁻¹ G` to `g G`.  `isTree` says that this is a tree, in the sense of
`PermHomology.IsTree`.

The proof is one formula.  There is a derivation `der : Γ → ℤ[Γ/A]` with `der = 0` on `G` and
`der t = tA`.  It exists by the universal property, because `Γ` can act on `ℤ[Γ/A]` by affine maps.
Then `gG ↦ der g` is the contraction.

So the homology of a subgroup `Q` of `Γ` is known when that of its intersections with the conjugates
of `G` and `A` is (`isZero_of_hnn`, `isZero_of_hnn_of_perfect`).
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical.HNNTree

open CategoryTheory CategoryTheory.Limits Finsupp PermHomology

noncomputable section

/-! ## 1. Stabilizers of cosets -/

/-- Isomorphic groups have the same homology. -/
theorem isZero_of_mulEquiv {H K : Type} [Group H] [Group K] (e : H ≃* K) (n : ℕ)
    (h : IsZero (groupHomology (Rep.trivial ℤ H ℤ) n)) :
    IsZero (groupHomology (Rep.trivial ℤ K ℤ) n) :=
  h.of_iso (groupHomology.mapIso (A := Rep.trivial ℤ H ℤ) (B := Rep.trivial ℤ K ℤ) e
    (LinearEquiv.refl ℤ ℤ) (fun _ ↦ rfl) n).symm

section Stab

variable {Γ H : Type} [Group Γ] [Group H] (f : H →* Γ) (Q : Subgroup Γ) (g : Γ)

/-- The elements of `H` whose conjugate by `g` lies in `Q`. -/
def trace : Subgroup H := Q.comap ((MulAut.conj g).toMonoidHom.comp f)

theorem mem_trace (a : H) : a ∈ trace f Q g ↔ g * f a * g⁻¹ ∈ Q := Iff.rfl

/-- Conjugation by `g` maps `trace` to the stabilizer of the coset of `g`. -/
def toStab : trace f Q g →* MulAction.stabilizer Q (QuotientGroup.mk g : Γ ⧸ f.range) where
  toFun a := ⟨⟨g * f a * g⁻¹, a.2⟩, by
    change (QuotientGroup.mk (g * f a * g⁻¹ * g) : Γ ⧸ f.range) = QuotientGroup.mk g
    refine QuotientGroup.eq.2 ⟨(a : H)⁻¹, ?_⟩
    rw [map_inv]
    group⟩
  map_one' := Subtype.ext (Subtype.ext (by simp))
  map_mul' a b := Subtype.ext (Subtype.ext (by simp [mul_assoc]))

theorem toStab_bijective (hf : Function.Injective f) : Function.Bijective (toStab f Q g) := by
  constructor
  · intro a b hab
    have h : g * f a * g⁻¹ = g * f b * g⁻¹ := congrArg (fun q ↦ ((q.1 : Q) : Γ)) hab
    exact Subtype.ext (hf (mul_left_cancel (mul_right_cancel h)))
  · rintro ⟨⟨q, hq⟩, hs⟩
    have h1 : (QuotientGroup.mk (q * g) : Γ ⧸ f.range) = QuotientGroup.mk g := hs
    obtain ⟨a, ha⟩ := QuotientGroup.eq.1 h1
    have h2 : g * f a⁻¹ * g⁻¹ = q := by
      rw [map_inv, ha]
      group
    refine ⟨⟨a⁻¹, ?_⟩, Subtype.ext (Subtype.ext h2)⟩
    rw [mem_trace, h2]
    exact hq

theorem isZero_stabilizer (hf : Function.Injective f) (n : ℕ)
    (h : IsZero (groupHomology (Rep.trivial ℤ (trace f Q g) ℤ) n)) :
    IsZero (groupHomology (Rep.trivial ℤ
      (MulAction.stabilizer Q (QuotientGroup.mk g : Γ ⧸ f.range)) ℤ) n) :=
  isZero_of_mulEquiv (MulEquiv.ofBijective _ (toStab_bijective f Q g hf)) n h

end Stab

/-! ## 2. The tree -/

variable {G : Type} [Group G] {A B : Subgroup G} (φ : A ≃* B)

/-- The inclusion of `A`. -/
def ofA : A →* HNNExtension G A B φ := HNNExtension.of.comp A.subtype

theorem ofA_injective : Function.Injective (ofA φ) :=
  (HNNExtension.of_injective φ).comp Subtype.val_injective

/-- Vertices: cosets of `G`. -/
abbrev Vert : Type :=
  HNNExtension G A B φ ⧸ (HNNExtension.of : G →* HNNExtension G A B φ).range

/-- Edges: cosets of `A`. -/
abbrev Edge : Type := HNNExtension G A B φ ⧸ (ofA φ).range

/-- The edge `gA` ends at `gG`. -/
def tgt (e : Edge φ) : Vert φ :=
  Quotient.liftOn' e (fun g ↦ (QuotientGroup.mk g : Vert φ)) fun a b h ↦ by
    obtain ⟨x, hx⟩ := QuotientGroup.leftRel_apply.1 h
    exact QuotientGroup.eq.2 ⟨(x : G), hx⟩

/-- The edge `gA` begins at `g t⁻¹ G`. -/
def src (e : Edge φ) : Vert φ :=
  Quotient.liftOn' e (fun g ↦ (QuotientGroup.mk (g * HNNExtension.t⁻¹) : Vert φ)) fun a b h ↦ by
    obtain ⟨x, hx⟩ := QuotientGroup.leftRel_apply.1 h
    refine QuotientGroup.eq.2 ⟨(φ x : G), ?_⟩
    have hx' : (HNNExtension.of (x : G) : HNNExtension G A B φ) = a⁻¹ * b := hx
    rw [HNNExtension.equiv_eq_conj, hx']
    group

theorem tgt_mk (g : HNNExtension G A B φ) :
    tgt φ (QuotientGroup.mk g) = QuotientGroup.mk g := rfl

theorem src_mk (g : HNNExtension G A B φ) :
    src φ (QuotientGroup.mk g) = QuotientGroup.mk (g * HNNExtension.t⁻¹) := rfl

theorem tgt_smul (g : HNNExtension G A B φ) (e : Edge φ) : tgt φ (g • e) = g • tgt φ e :=
  Quotient.inductionOn' e fun _ ↦ rfl

theorem src_smul (g : HNNExtension G A B φ) (e : Edge φ) : src φ (g • e) = g • src φ e :=
  Quotient.inductionOn' e fun a ↦
    congrArg (QuotientGroup.mk : HNNExtension G A B φ → Vert φ) (mul_assoc g a _)

/-- The action of `Γ` on `ℤ[Γ/A]`, as permutations. -/
def rhoPerm : HNNExtension G A B φ →* Equiv.Perm (Edge φ →₀ ℤ) where
  toFun g :=
    { toFun := permRho (HNNExtension G A B φ) (Edge φ) g
      invFun := permRho (HNNExtension G A B φ) (Edge φ) g⁻¹
      left_inv := fun b ↦ by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      right_inv := fun b ↦ by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] }
  map_one' := Equiv.ext fun b ↦ by
    change permRho (HNNExtension G A B φ) (Edge φ) 1 b = b
    rw [map_one, Module.End.one_apply]
  map_mul' g h := Equiv.ext fun b ↦ by
    change permRho (HNNExtension G A B φ) (Edge φ) (g * h) b = _
    rw [map_mul]
    rfl

/-- `Γ` acts on `ℤ[Γ/A]` by affine maps: `G` linearly, and `t` with the translation by `tA`. -/
def aff : HNNExtension G A B φ →* Equiv.Perm (Edge φ →₀ ℤ) :=
  HNNExtension.lift ((rhoPerm φ).comp HNNExtension.of)
    (Equiv.addRight (single (QuotientGroup.mk HNNExtension.t : Edge φ) (1 : ℤ)) *
      rhoPerm φ HNNExtension.t) fun a ↦ Equiv.ext fun b ↦ by
    have h1 : (HNNExtension.of (φ a : G) : HNNExtension G A B φ) •
        (QuotientGroup.mk HNNExtension.t : Edge φ) = QuotientGroup.mk HNNExtension.t := by
      change (QuotientGroup.mk (HNNExtension.of (φ a : G) * HNNExtension.t) : Edge φ) = _
      rw [← HNNExtension.t_mul_of]
      refine QuotientGroup.eq.2 ⟨a⁻¹, ?_⟩
      rw [map_inv]
      change (HNNExtension.of (a : G) : HNNExtension G A B φ)⁻¹ = _
      group
    change permRho (HNNExtension G A B φ) (Edge φ) HNNExtension.t
        (permRho (HNNExtension G A B φ) (Edge φ) (HNNExtension.of (a : G)) b) +
          single (QuotientGroup.mk HNNExtension.t) 1 =
      permRho (HNNExtension G A B φ) (Edge φ) (HNNExtension.of (φ a : G))
        (permRho (HNNExtension G A B φ) (Edge φ) HNNExtension.t b +
          single (QuotientGroup.mk HNNExtension.t) 1)
    rw [map_add, permRho_single, h1, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul,
      ← map_mul, HNNExtension.t_mul_of]

/-- The derivation `Γ → ℤ[Γ/A]`. -/
def der (g : HNNExtension G A B φ) : Edge φ →₀ ℤ := aff φ g 0

theorem aff_of (g : G) (b : Edge φ →₀ ℤ) : aff φ (HNNExtension.of g) b =
    permRho (HNNExtension G A B φ) (Edge φ) (HNNExtension.of g) b := by
  rw [aff, HNNExtension.lift_of]
  rfl

theorem aff_t (b : Edge φ →₀ ℤ) : aff φ HNNExtension.t b =
    permRho (HNNExtension G A B φ) (Edge φ) HNNExtension.t b +
      single (QuotientGroup.mk HNNExtension.t) 1 := by
  rw [aff, HNNExtension.lift_t]
  rfl

theorem aff_apply (g : HNNExtension G A B φ) :
    ∀ b, aff φ g b = permRho (HNNExtension G A B φ) (Edge φ) g b + der φ g := by
  induction g using HNNExtension.induction_on with
  | of g => intro b; rw [der, aff_of, aff_of, map_zero, add_zero]
  | t => intro b; rw [der, aff_t, aff_t, map_zero, zero_add]
  | mul x y hx hy =>
    intro b
    rw [der, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hy b, hy 0, hx, hx, map_zero,
      zero_add, map_add, map_mul, Module.End.mul_apply, add_assoc]
  | inv x hx =>
    have key : ∀ b, aff φ x⁻¹ b =
        permRho (HNNExtension G A B φ) (Edge φ) x⁻¹ (b - der φ x) := fun b ↦ by
      apply (aff φ x).injective
      rw [hx (permRho (HNNExtension G A B φ) (Edge φ) x⁻¹ (b - der φ x)), map_inv (aff φ) x,
        Equiv.Perm.coe_inv, Equiv.apply_symm_apply, ← Module.End.mul_apply, ← map_mul,
        mul_inv_cancel, map_one,
        Module.End.one_apply, sub_add_cancel]
    intro b
    rw [der, key, key, map_sub, map_sub, map_zero, zero_sub, sub_eq_add_neg]

theorem der_mul (g h : HNNExtension G A B φ) :
    der φ (g * h) = permRho (HNNExtension G A B φ) (Edge φ) g (der φ h) + der φ g := by
  rw [← aff_apply]
  change aff φ (g * h) 0 = aff φ g (aff φ h 0)
  rw [map_mul, Equiv.Perm.mul_apply]

theorem der_of (g : G) : der φ (HNNExtension.of g) = 0 := by rw [der, aff_of, map_zero]

theorem der_t : der φ HNNExtension.t = single (QuotientGroup.mk HNNExtension.t) 1 := by
  rw [der, aff_t, map_zero, zero_add]

theorem der_one : der φ 1 = 0 := by rw [← map_one (HNNExtension.of (φ := φ)), der_of]

theorem der_inv (g : HNNExtension G A B φ) :
    der φ g⁻¹ = -permRho (HNNExtension G A B φ) (Edge φ) g⁻¹ (der φ g) := by
  have h := der_mul φ g⁻¹ g
  rw [inv_mul_cancel, der_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- The chain from the base vertex to `gG`. -/
def path (v : Vert φ) : Edge φ →₀ ℤ :=
  Quotient.liftOn' v (der φ) fun a b h ↦ by
    obtain ⟨x, hx⟩ := QuotientGroup.leftRel_apply.1 h
    have hb : b = a * HNNExtension.of x := by rw [hx, mul_inv_cancel_left]
    rw [hb, der_mul, der_of, map_zero, zero_add]

theorem bd_smul (g : HNNExtension G A B φ) (b : Edge φ →₀ ℤ) :
    bd (src φ) (tgt φ) (permRho (HNNExtension G A B φ) (Edge φ) g b) =
      permRho (HNNExtension G A B φ) (Vert φ) g (bd (src φ) (tgt φ) b) :=
  Rep.hom_comm_apply (edgeMap (G := HNNExtension G A B φ) (src_smul φ) (tgt_smul φ)) g b

theorem bd_der (g : HNNExtension G A B φ) : bd (src φ) (tgt φ) (der φ g) =
    single (QuotientGroup.mk g : Vert φ) 1 - single (QuotientGroup.mk 1 : Vert φ) 1 := by
  induction g using HNNExtension.induction_on with
  | of g =>
    have h : (QuotientGroup.mk (HNNExtension.of g) : Vert φ) = QuotientGroup.mk 1 :=
      QuotientGroup.eq.2 ⟨g⁻¹, by rw [map_inv, mul_one]⟩
    rw [der_of, map_zero, h, sub_self]
  | t =>
    rw [der_t, bd, Finsupp.linearCombination_single, one_smul, tgt_mk, src_mk, mul_inv_cancel]
  | mul x y hx hy =>
    have h1 : x • (QuotientGroup.mk y : Vert φ) = QuotientGroup.mk (x * y) := rfl
    have h2 : x • (QuotientGroup.mk 1 : Vert φ) = QuotientGroup.mk x :=
      congrArg (QuotientGroup.mk : HNNExtension G A B φ → Vert φ) (mul_one x)
    rw [der_mul, map_add, bd_smul, hx, hy, map_sub, permRho_single, permRho_single, h1, h2]
    abel
  | inv x hx =>
    have h1 : x⁻¹ • (QuotientGroup.mk x : Vert φ) = QuotientGroup.mk 1 :=
      congrArg (QuotientGroup.mk : HNNExtension G A B φ → Vert φ) (inv_mul_cancel x)
    have h2 : x⁻¹ • (QuotientGroup.mk 1 : Vert φ) = QuotientGroup.mk x⁻¹ :=
      congrArg (QuotientGroup.mk : HNNExtension G A B φ → Vert φ) (mul_one x⁻¹)
    rw [der_inv, map_neg, bd_smul, hx, map_sub, permRho_single, permRho_single, h1, h2, neg_sub]

/-- **The vertices and edges of an HNN extension form a tree.** -/
theorem isTree : IsTree (src φ) (tgt φ) := by
  refine ⟨QuotientGroup.mk 1, path φ, fun e ↦ ?_, fun v ↦ ?_⟩
  · refine Quotient.inductionOn' e fun g ↦ ?_
    change der φ g - der φ (g * HNNExtension.t⁻¹) = single (QuotientGroup.mk g : Edge φ) 1
    have h1 : (HNNExtension.t⁻¹ : HNNExtension G A B φ) •
        (QuotientGroup.mk HNNExtension.t : Edge φ) = QuotientGroup.mk 1 :=
      congrArg (QuotientGroup.mk : HNNExtension G A B φ → Edge φ) (inv_mul_cancel _)
    have h2 : g • (QuotientGroup.mk 1 : Edge φ) = QuotientGroup.mk g :=
      congrArg (QuotientGroup.mk : HNNExtension G A B φ → Edge φ) (mul_one g)
    rw [der_mul, der_inv, der_t, permRho_single, h1, map_neg, permRho_single, h2]
    abel
  · exact Quotient.inductionOn' v fun g ↦ bd_der φ g

/-! ## 3. Homology of subgroups -/

/-- **Homology of a subgroup `Q` of an HNN extension**, one degree at a time. -/
theorem isZero_of_hnn (Q : Subgroup (HNNExtension G A B φ)) (n : ℕ)
    (hV : ∀ g, IsZero (groupHomology (Rep.trivial ℤ (trace HNNExtension.of Q g) ℤ) (n + 1)))
    (hE : ∀ g, IsZero (groupHomology (Rep.trivial ℤ (trace (ofA φ) Q g) ℤ) n)) :
    IsZero (groupHomology (Rep.trivial ℤ Q ℤ) (n + 1)) :=
  isZero_of_tree' (G := Q) (isTree φ) (fun g e ↦ src_smul φ g e) (fun g e ↦ tgt_smul φ g e) n
    (fun v ↦ Quotient.inductionOn' v fun g ↦
      isZero_stabilizer HNNExtension.of Q g (HNNExtension.of_injective φ) (n + 1) (hV g))
    fun e ↦ Quotient.inductionOn' e fun g ↦
      isZero_stabilizer (ofA φ) Q g (ofA_injective φ) n (hE g)

/-- **A perfect subgroup that meets all conjugates of `G` and `A` in acyclic groups is acyclic.** -/
theorem isZero_of_hnn_of_perfect (Q : Subgroup (HNNExtension G A B φ)) (hQ : commutator Q = ⊤)
    (hV : ∀ g (n : ℕ),
      IsZero (groupHomology (Rep.trivial ℤ (trace HNNExtension.of Q g) ℤ) (n + 1)))
    (hE : ∀ g (n : ℕ), IsZero (groupHomology (Rep.trivial ℤ (trace (ofA φ) Q g) ℤ) (n + 1)))
    (n : ℕ) : IsZero (groupHomology (Rep.trivial ℤ Q ℤ) (n + 1)) := by
  cases n with
  | zero => exact isZero_one_of_perfect hQ
  | succ k => exact isZero_of_hnn φ Q (k + 1) (fun g ↦ hV g (k + 1)) fun g ↦ hE g k

end

end AsphericalHopfQuestion.Aspherical.HNNTree
