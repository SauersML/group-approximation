/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KambitesQuestion54.Defs
public import KambitesQuestion54.NoStreets
public import KambitesQuestion54.NullSofic
public import KambitesQuestion54.Shears

/-!
# Soficity of a monoid is not determined by the right action of its units

Proof of the statement in `KambitesQuestion54/Challenge.lean`. The definitions are in `KambitesQuestion54/Defs.lean`,
which repeats the shared block of the Challenge byte for byte.

Let `Q = SL(2, ℤ)`, let `P` be the submonoid that the two shears `[1 1; 0 1]` and `[1 0; 1 1]` generate, let `G` be
the group of lamps with 120 states on `Q`, and let `X = G ⧸ Γ`, where `Γ` consists of the configurations of lamps on
the places in `P`. The two monoids are `M = NullMonoid G P X` and `N = CompressionMonoid G P X`
(`KambitesQuestion54/Monoids.lean`). They have the same elements, the same units and the same right action of the
units.

1. `M` is sofic, because `G` and `Q` are residually finite and `Γ` is locally finite (`NullMonoid.isSoficMonoid`).
2. In `N` both shears are streets for the point `Γ` of `X` (`comp_mul_origin`, `origin_mul_site`, `origin_mul_site_ne`).
   The lamp at the place `k⁻¹` can be moved to the place `1` by the shear `k`. The place `1` lies in `P`, and `k⁻¹` does
   not.
3. In a finite model of `N` the fibres of the map that belongs to the point `Γ` would grow along both shears
   (`mostly_fib_lt_of_street`). Since `[1 1; 0 1]` and `[1 0; 1 1]` are products of a matrix of order 4 and a matrix of
   order 3, this is impossible (`one_le_of_growth`). So `N` is not sofic (`not_isSoficMonoid_of_streets`).
-/

@[expose] public section

set_option autoImplicit false

namespace KambitesQuestion54

open Lamplighter

/-- A group that embeds in a residually finite group is residually finite. -/
theorem residuallyFinite_of_injective {G H : Type} [Group G] [Group H] [Group.ResiduallyFinite H]
    (f : G →* H) (hf : Function.Injective f) : Group.ResiduallyFinite G := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro g hg
  obtain ⟨Q, _, _, π, hπ⟩ := exists_finite_quotient_avoiding {f g} fun y hy => by
    rw [Finset.mem_singleton.mp hy]
    exact fun h => hg (hf (h.trans (map_one f).symm))
  exact ⟨Q, inferInstance, inferInstance, π.comp f, hπ (f g) (Finset.mem_singleton_self _)⟩

/-! ## Streets -/

section Streets

variable {Q : Type} [Group Q] {R : ℕ} (P : Submonoid Q)

/-- The monoid in question. -/
abbrev Compression (R : ℕ) (P : Submonoid Q) : Type :=
  CompressionMonoid (Lamplighter Q R) ↥P (Cosets R P)

/-- The point `Γ`. -/
noncomputable def origin (R : ℕ) (P : Submonoid Q) : Compression R P :=
  CompressionMonoid.pt (QuotientGroup.mk 1 : Cosets R P)

/-- The inclusion of the group. -/
noncomputable def inc (R : ℕ) (P : Submonoid Q) : Lamplighter Q R →* Compression R P :=
  CompressionMonoid.unitHom

/-- The lamp with state `c` at the place `k⁻¹`. -/
noncomputable def site (k : Q) (c : ZMod R) : Lamplighter Q R :=
  lampOf (Finsupp.single k⁻¹ c)

/-- The product of the point `Γ` and an element of the group. -/
theorem origin_mul (g : Lamplighter Q R) :
    origin R P * inc R P g =
      (CompressionMonoid.pt (QuotientGroup.mk g⁻¹ : Cosets R P) : Compression R P) := by
  have h : (QuotientGroup.mk (g⁻¹ * 1) : Cosets R P) = QuotientGroup.mk g⁻¹ := by rw [mul_one]
  exact congrArg (CompressionMonoid.pt : Cosets R P → Compression R P) h

/-- Elements of `P` act on the point `Γ` from the left like elements of the group from the right. -/
theorem comp_mul_origin (k : ↥P) :
    (CompressionMonoid.comp k : Compression R P) * origin R P = origin R P * inc R P (base (k : Q)) := by
  rw [origin_mul]
  have h : (QuotientGroup.mk (1 * (base (k : Q) : Lamplighter Q R)⁻¹) : Cosets R P) =
      QuotientGroup.mk (base (k : Q) : Lamplighter Q R)⁻¹ := by
    rw [one_mul]
  exact congrArg (CompressionMonoid.pt : Cosets R P → Compression R P) h

/-- The element `k` moves the lamp at the place `k⁻¹` to the place `1`, where it is not seen. -/
theorem origin_mul_site (k : Q) (c : ZMod R) :
    origin R P * inc R P (base k * site k c) = origin R P * inc R P (base k) := by
  have h1 : k * k⁻¹ = 1 := mul_inv_cancel k
  have h2 : (base k : Lamplighter Q R) * site k c =
      lampOf (Finsupp.single (1 : Q) c) * (base k : Lamplighter Q R) := by
    unfold site
    rw [base_mul_lampOf_single, h1]
  have h3 : ((base k : Lamplighter Q R) * site k c)⁻¹⁻¹ * (base k : Lamplighter Q R)⁻¹ =
      lampOf (Finsupp.single (1 : Q) c) := by
    rw [inv_inv, h2, mul_inv_cancel_right]
  have h4 : ((base k : Lamplighter Q R) * site k c)⁻¹⁻¹ * (base k : Lamplighter Q R)⁻¹ ∈
      lampsOn R (P : Set Q) := by
    rw [h3]
    exact lampOf_single_mem_iff.mpr (Or.inl P.one_mem)
  have h5 : (QuotientGroup.mk ((base k : Lamplighter Q R) * site k c)⁻¹ : Cosets R P) =
      QuotientGroup.mk (base k : Lamplighter Q R)⁻¹ := QuotientGroup.eq.mpr h4
  rw [origin_mul, origin_mul]
  exact congrArg (CompressionMonoid.pt : Cosets R P → Compression R P) h5

/-- If `k⁻¹` is not in `P`, then the lamp at the place `k⁻¹` is seen. -/
theorem origin_mul_site_ne {k : Q} (hk : k⁻¹ ∉ P) {c c' : ZMod R} (hc : c ≠ c') :
    origin R P * inc R P (site k c) ≠ origin R P * inc R P (site k c') := by
  intro h
  rw [origin_mul, origin_mul] at h
  have h0 : (QuotientGroup.mk (site k c)⁻¹ : Cosets R P) = QuotientGroup.mk (site k c')⁻¹ :=
    CompressionMonoid.pt.inj h
  have h1 : (site k c)⁻¹⁻¹ * (site k c')⁻¹ ∈ lampsOn R (P : Set Q) := QuotientGroup.eq.mp h0
  have h2 : site k c = lampOf (Finsupp.single k⁻¹ (c - c')) * site k c' := by
    unfold site
    rw [← lampOf_add, ← Finsupp.single_add, sub_add_cancel]
  have h3 : (site k c)⁻¹⁻¹ * (site k c')⁻¹ = lampOf (Finsupp.single k⁻¹ (c - c')) := by
    rw [inv_inv]
    exact mul_inv_eq_of_eq_mul h2
  rw [h3] at h1
  rcases lampOf_single_mem_iff.mp h1 with h4 | h4
  · exact hk h4
  · exact hc (sub_eq_zero.mp h4)

end Streets

/-- **The second monoid is not sofic.** -/
theorem not_isSoficMonoid_compression : ¬ IsSoficMonoid (Compression 120 shears) := by
  have hmul : ∀ a b : SL2Z, (base (a * b) : Lamplighter SL2Z 120) = base a * base b :=
    fun a b => map_mul (base : SL2Z →* Lamplighter SL2Z 120) a b
  have hone : (base (1 : SL2Z) : Lamplighter SL2Z 120) = 1 :=
    map_one (base : SL2Z →* Lamplighter SL2Z 120)
  refine not_isSoficMonoid_of_streets (ι := ZMod 120) (ZMod.card 120)
    (inc 120 shears)
    (x := origin 120 shears)
    (tu := (CompressionMonoid.comp ⟨upper, upper_mem⟩ : Compression 120 shears))
    (tl := (CompressionMonoid.comp ⟨lower, lower_mem⟩ : Compression 120 shears))
    (s := base quarter) (r := base rot) (z := base (quarter * quarter)) (u := base upper) (l := base lower)
    (gu := site upper) (gl := site lower) ?_ ?_ ?_ ?_ ?_ ?_
    (comp_mul_origin shears ⟨upper, upper_mem⟩) (origin_mul_site shears upper)
    (fun _ _ hc => origin_mul_site_ne shears inv_upper_notMem hc)
    (comp_mul_origin shears ⟨lower, lower_mem⟩) (origin_mul_site shears lower)
    (fun _ _ hc => origin_mul_site_ne shears inv_lower_notMem hc)
  · exact (hmul _ _).symm
  · rw [← hmul, quarter_four, hone]
  · rw [← hmul, ← hmul, rot_cube, hone]
  · rw [← hmul, ← hmul, rot_comm]
  · rw [← hmul, quarter_mul_rot]
  · rw [← hmul, ← hmul, ← hmul, lower_eq]

/-- **Two monoids with the same right action of the same units, one sofic and one not.** This answers
Question 5.4 of Kambites: no. There are finitely generated monoids `M` and `N`, a bijection `ρ` from `M` to
`N` and an isomorphism `e` of their groups of units, such that

* the group of units is residually finite;
* in both monoids the J-class of the identity is the group of units;
* `ρ` agrees with `e` on units, and `ρ (s * t) = ρ s * ρ t` whenever `t` is a unit;
* `M` is sofic and `N` is not sofic. -/
theorem exists_sofic_nonsofic_same_unit_action :
    ∃ (M N : Type) (_ : Monoid M) (_ : Monoid N) (ρ : M ≃ N) (e : Mˣ ≃* Nˣ),
      (Monoid.FG M ∧ Monoid.FG N ∧ Group.ResiduallyFinite Mˣ) ∧
      ((∀ m : M, JRel m 1 ↔ IsUnit m) ∧ ∀ n : N, JRel n 1 ↔ IsUnit n) ∧
      ((∀ v : Mˣ, ρ v = e v) ∧ ∀ s t : M, IsUnit t → ρ (s * t) = ρ s * ρ t) ∧
      IsSoficMonoid M ∧ ¬ IsSoficMonoid N := by
  have hQ : Group.ResiduallyFinite SL2Z := SL2Z_residuallyFinite
  have hG : Group.ResiduallyFinite (Lamplighter SL2Z 120) := Lamplighter.residuallyFinite
  have hGfg : Group.FG (Lamplighter SL2Z 120) := Lamplighter.fg SL2Z_fg
  have hU : Group.ResiduallyFinite (NullMonoid (Lamplighter SL2Z 120) ↥shears (Cosets 120 shears))ˣ :=
    residuallyFinite_of_injective
      (NullMonoid.unitsEquiv (Lamplighter SL2Z 120) ↥shears (Cosets 120 shears)).symm.toMonoidHom
      (NullMonoid.unitsEquiv (Lamplighter SL2Z 120) ↥shears (Cosets 120 shears)).symm.injective
  exact ⟨NullMonoid (Lamplighter SL2Z 120) ↥shears (Cosets 120 shears), Compression 120 shears,
    inferInstance, inferInstance, toCompression, unitsCompression _ _ _,
    ⟨NullMonoid.fg_of_transitive hGfg shears_fg _ (exists_smul_eq shears),
      CompressionMonoid.fg_of_transitive hGfg shears_fg _ (exists_smul_eq shears), hU⟩,
    ⟨NullMonoid.jRel_one_iff_isUnit, CompressionMonoid.jRel_one_iff_isUnit⟩,
    ⟨toCompression_units, toCompression_mul_of_isUnit⟩,
    NullMonoid.isSoficMonoid shears.subtype Subtype.val_injective _
      (lampsOn_locallyFinite (shears : Set SL2Z)),
    not_isSoficMonoid_compression⟩

/-- The question in the form in which it was asked, with the answer no. -/
theorem not_forall_isSoficMonoid_of_unit_action :
    ¬ ∀ (M N : Type) [Monoid M] [Monoid N] (ρ : M ≃ N) (e : Mˣ ≃* Nˣ),
      (∀ m : M, JRel m 1 ↔ IsUnit m) → (∀ n : N, JRel n 1 ↔ IsUnit n) →
      (∀ v : Mˣ, ρ v = e v) → (∀ s t : M, IsUnit t → ρ (s * t) = ρ s * ρ t) →
      IsSoficMonoid M → IsSoficMonoid N := by
  intro h
  obtain ⟨M, N, _, _, ρ, e, _, ⟨hM, hN⟩, ⟨hv, hst⟩, hs, hn⟩ := exists_sofic_nonsofic_same_unit_action
  exact hn (h M N ρ e hM hN hv hst hs)

end KambitesQuestion54
