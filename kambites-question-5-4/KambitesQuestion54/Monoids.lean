/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/Sofic/SoficMonoid.lean` and `GroupApproximation/Sofic/UnitActionMonoids.lean` in the repository SauersML/group-approximation.
-/
module

public import KambitesQuestion54.Defs

/-!
# Two monoids with the same units and the same right action of the units

Let a group `G` and a monoid `P` act on a set `X` by commuting actions. On the disjoint union of `G`, `P`, `X`
and a point `0` put two products. In both, the product of two elements of `G` and of two elements of `P` is the
given one, elements of `G` act trivially on everything from the left, `G` acts on `P` and on `0` trivially from
the right and on `X` by `x · g = g⁻¹ • x`, and all products that are not mentioned are `0`. The only difference
is the product of `p ∈ P` and `x ∈ X`:

* `p · x = p • x` in `CompressionMonoid G P X`;
* `p · x = 0` in `NullMonoid G P X`.

So right multiplication by a unit is the same in both (`toCompression_mul_of_isUnit`).
-/

@[expose] public section

set_option autoImplicit false

namespace KambitesQuestion54

section Green

variable {M : Type*} [Monoid M]

/-- Units are `J`-related to the identity. -/
theorem JRel.of_isUnit {x : M} (hx : IsUnit x) : JRel x 1 := by
  obtain ⟨u, rfl⟩ := hx
  refine Set.ext fun z => ?_
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a * u, b, by rw [mul_one]⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a * ↑u⁻¹, b, by rw [Units.inv_mul_cancel_right, mul_one]⟩

/-- An element that is `J`-related to the identity divides the identity. -/
theorem JRel.exists_mul_mul_eq_one {x : M} (hx : JRel x 1) : ∃ a b : M, a * x * b = 1 := by
  have h1 : (1 : M) ∈ twoSidedIdeal (1 : M) := ⟨1, 1, by rw [mul_one, mul_one]⟩
  rw [← (hx : twoSidedIdeal x = twoSidedIdeal 1)] at h1
  exact h1

/-- If the `J`-class of the identity is a group under the product of `M`, with identity element `e`,
then this class is the set of units. -/
theorem jRel_one_iff_isUnit_of_group {e : M}
    (h : ∀ x : M, JRel x 1 → e * x = x ∧ ∃ y : M, x * y = e ∧ y * x = e) (m : M) :
    JRel m 1 ↔ IsUnit m := by
  have hrefl : JRel (1 : M) 1 := Eq.refl (twoSidedIdeal (1 : M))
  have he : e = 1 := by
    have h1 := (h 1 hrefl).1
    rwa [mul_one] at h1
  constructor
  · intro hm
    obtain ⟨_, y, hxy, hyx⟩ := h m hm
    rw [he] at hxy hyx
    exact ⟨⟨m, y, hxy, hyx⟩, rfl⟩
  · exact JRel.of_isUnit

end Green

/-- A monoid is finitely generated if it consists of the images of a finitely generated group, of a
finitely generated monoid, of one orbit of the group, and of one product. -/
theorem monoid_fg_of_pieces {C G P X : Type} [Monoid C] [Group G] [Monoid P] [MulAction G X]
    (hG : Group.FG G) (hP : Monoid.FG P) (j : G →* C) (c : P → C) (q : X → C)
    (hc : ∀ p p' : P, c (p * p') = c p * c p') (hq : ∀ (x : X) (g : G), q x * j g = q (g⁻¹ • x))
    (x₀ : X) (htrans : ∀ x : X, ∃ g : G, g • x₀ = x)
    (hcover : ∀ m : C, (∃ g, m = j g) ∨ (∃ p, m = c p) ∨ (∃ x, m = q x) ∨ m = q x₀ * q x₀) :
    Monoid.FG C := by
  obtain ⟨S, hS, hSf⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp hG)
  obtain ⟨R, hR, hRf⟩ := Monoid.fg_iff.mp hP
  obtain ⟨T, hT⟩ : ∃ T : Set C, T = insert (c 1) (insert (q x₀) (j '' S ∪ c '' R)) := ⟨_, rfl⟩
  have hTf : T.Finite := by
    rw [hT]
    exact (((hSf.image j).union (hRf.image c)).insert (q x₀)).insert (c 1)
  have hx₀ : q x₀ ∈ Submonoid.closure T := Submonoid.subset_closure (by
    rw [hT]
    exact Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hj : ∀ g : G, j g ∈ Submonoid.closure T := by
    have hle : Submonoid.closure S ≤ (Submonoid.closure T).comap j :=
      Submonoid.closure_le.mpr fun s hs => by
        refine Submonoid.mem_comap.mpr (Submonoid.subset_closure ?_)
        rw [hT]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl ⟨s, hs, rfl⟩))
    intro g
    have hg : g ∈ Submonoid.closure S := by
      rw [hS]
      exact Submonoid.mem_top g
    exact Submonoid.mem_comap.mp (hle hg)
  have hcT : ∀ p : P, c p ∈ Submonoid.closure T := by
    intro p
    have hp : p ∈ Submonoid.closure R := by
      rw [hR]
      exact Submonoid.mem_top p
    induction hp using Submonoid.closure_induction with
    | mem p hp =>
        refine Submonoid.subset_closure ?_
        rw [hT]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr ⟨p, hp, rfl⟩))
    | one =>
        refine Submonoid.subset_closure ?_
        rw [hT]
        exact Set.mem_insert _ _
    | mul p p' _ _ ihp ihp' =>
        rw [hc]
        exact Submonoid.mul_mem _ ihp ihp'
  refine Monoid.fg_iff.mpr ⟨T, (Submonoid.eq_top_iff' _).mpr fun m => ?_, hTf⟩
  rcases hcover m with ⟨g, rfl⟩ | ⟨p, rfl⟩ | ⟨x, rfl⟩ | rfl
  · exact hj g
  · exact hcT p
  · obtain ⟨g, rfl⟩ := htrans x
    have h := Submonoid.mul_mem _ hx₀ (hj g⁻¹)
    rw [hq, inv_inv] at h
    exact h
  · exact Submonoid.mul_mem _ hx₀ hx₀

/-- The disjoint union of `G`, `P`, `X` and `0`, with `p · x = p • x`. -/
inductive CompressionMonoid (G P X : Type) where
  | unit : G → CompressionMonoid G P X
  | comp : P → CompressionMonoid G P X
  | pt : X → CompressionMonoid G P X
  | zero : CompressionMonoid G P X

namespace CompressionMonoid

variable {G P X : Type} [Group G] [Monoid P] [MulAction G X] [MulAction P X]

instance : One (CompressionMonoid G P X) :=
  ⟨unit 1⟩

instance : Mul (CompressionMonoid G P X) :=
  ⟨fun a b => match a, b with
    | unit g, unit h => unit (g * h)
    | unit _, comp p => comp p
    | unit _, pt x => pt x
    | unit _, zero => zero
    | comp p, unit _ => comp p
    | comp p, comp p' => comp (p * p')
    | comp p, pt x => pt (p • x)
    | comp _, zero => zero
    | pt x, unit g => pt (g⁻¹ • x)
    | pt _, comp _ => zero
    | pt _, pt _ => zero
    | pt _, zero => zero
    | zero, _ => zero⟩

/-- Whether an element lies in the group. -/
def isUnitBool : CompressionMonoid G P X → Bool
  | unit _ => true
  | comp _ => false
  | pt _ => false
  | zero => false

/-- The elements outside the group form an ideal. -/
theorem exists_eq_unit_of_mul_mul (a m b : CompressionMonoid G P X) {g : G} (h : a * m * b = unit g) :
    ∃ k : G, m = unit k := by
  have h' : isUnitBool (a * m * b) = true := congrArg isUnitBool h
  rcases m with m | m | m | _
  · exact ⟨m, rfl⟩
  all_goals
    exfalso
    rcases a with a | a | a | _ <;> rcases b with b | b | b | _ <;>
      exact Bool.false_ne_true h'

variable [SMulCommClass G P X]

instance : Monoid (CompressionMonoid G P X) where
  mul_assoc := by
    rintro (a | a | a | _) (b | b | b | _) (c | c | c | _) <;>
      first
        | rfl
        | exact congrArg unit (mul_assoc a b c)
        | exact congrArg comp (mul_assoc a b c)
        | exact congrArg pt (show c⁻¹ • b⁻¹ • a = (b * c)⁻¹ • a by rw [mul_inv_rev, mul_smul])
        | exact congrArg pt (mul_smul a b c)
        | exact congrArg pt (smul_comm c⁻¹ a b)
  one_mul := by
    rintro (a | a | a | _)
    · exact congrArg unit (one_mul a)
    · rfl
    · rfl
    · rfl
  mul_one := by
    rintro (a | a | a | _)
    · exact congrArg unit (mul_one a)
    · rfl
    · exact congrArg pt (show (1 : G)⁻¹ • a = a by rw [inv_one, one_smul])
    · rfl

/-- The inclusion of the group. -/
def unitHom : G →* CompressionMonoid G P X where
  toFun := unit
  map_one' := rfl
  map_mul' := fun _ _ => rfl

theorem unitHom_apply (g : G) : (unitHom g : CompressionMonoid G P X) = unit g :=
  rfl

theorem isUnit_unit (g : G) : IsUnit (unit g : CompressionMonoid G P X) :=
  (Group.isUnit g).map unitHom

theorem exists_eq_unit_of_jRel {m : CompressionMonoid G P X} (h : JRel m 1) : ∃ g : G, m = unit g := by
  obtain ⟨a, b, hab⟩ := h.exists_mul_mul_eq_one
  exact exists_eq_unit_of_mul_mul a m b hab

/-- The `J`-class of the identity is the group of units. -/
theorem jRel_one_iff_isUnit (m : CompressionMonoid G P X) : JRel m 1 ↔ IsUnit m := by
  refine ⟨fun h => ?_, JRel.of_isUnit⟩
  obtain ⟨g, rfl⟩ := exists_eq_unit_of_jRel h
  exact isUnit_unit g

theorem exists_eq_unit {m : CompressionMonoid G P X} (h : IsUnit m) : ∃ g : G, m = unit g :=
  exists_eq_unit_of_jRel (JRel.of_isUnit h)

variable (G P X) in
/-- The group of units is `G`. -/
noncomputable def unitsEquiv : G ≃* (CompressionMonoid G P X)ˣ :=
  MulEquiv.ofBijective ((Units.map (unitHom : G →* CompressionMonoid G P X)).comp
    (toUnits : G ≃* Gˣ).toMonoidHom) <| by
    constructor
    · intro g h hgh
      have hval : (unit g : CompressionMonoid G P X) = unit h := congrArg Units.val hgh
      exact CompressionMonoid.unit.inj hval
    · intro v
      obtain ⟨g, hg⟩ := exists_eq_unit v.isUnit
      exact ⟨g, Units.ext hg.symm⟩

theorem unitsEquiv_val (g : G) :
    ((unitsEquiv G P X g : (CompressionMonoid G P X)ˣ) : CompressionMonoid G P X) = unit g :=
  rfl

/-- If `G` and `P` are finitely generated and `G` is transitive on `X`, then the monoid is finitely
generated. -/
theorem fg_of_transitive (hG : Group.FG G) (hP : Monoid.FG P) (x₀ : X)
    (htrans : ∀ x : X, ∃ g : G, g • x₀ = x) : Monoid.FG (CompressionMonoid G P X) := by
  refine monoid_fg_of_pieces hG hP unitHom comp pt (fun _ _ => rfl) (fun _ _ => rfl) x₀ htrans ?_
  rintro (g | p | x | _)
  · exact Or.inl ⟨g, rfl⟩
  · exact Or.inr (Or.inl ⟨p, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr rfl))

end CompressionMonoid

/-- The disjoint union of `G`, `P`, `X` and `0`, with `p · x = 0`. -/
inductive NullMonoid (G P X : Type) where
  | unit : G → NullMonoid G P X
  | comp : P → NullMonoid G P X
  | pt : X → NullMonoid G P X
  | zero : NullMonoid G P X

namespace NullMonoid

variable {G P X : Type} [Group G] [Monoid P] [MulAction G X]

instance : One (NullMonoid G P X) :=
  ⟨unit 1⟩

instance : Mul (NullMonoid G P X) :=
  ⟨fun a b => match a, b with
    | unit g, unit h => unit (g * h)
    | unit _, comp p => comp p
    | unit _, pt x => pt x
    | unit _, zero => zero
    | comp p, unit _ => comp p
    | comp p, comp p' => comp (p * p')
    | comp _, pt _ => zero
    | comp _, zero => zero
    | pt x, unit g => pt (g⁻¹ • x)
    | pt _, comp _ => zero
    | pt _, pt _ => zero
    | pt _, zero => zero
    | zero, _ => zero⟩

instance : Monoid (NullMonoid G P X) where
  mul_assoc := by
    rintro (a | a | a | _) (b | b | b | _) (c | c | c | _) <;>
      first
        | rfl
        | exact congrArg unit (mul_assoc a b c)
        | exact congrArg comp (mul_assoc a b c)
        | exact congrArg pt (show c⁻¹ • b⁻¹ • a = (b * c)⁻¹ • a by rw [mul_inv_rev, mul_smul])
  one_mul := by
    rintro (a | a | a | _)
    · exact congrArg unit (one_mul a)
    · rfl
    · rfl
    · rfl
  mul_one := by
    rintro (a | a | a | _)
    · exact congrArg unit (mul_one a)
    · rfl
    · exact congrArg pt (show (1 : G)⁻¹ • a = a by rw [inv_one, one_smul])
    · rfl

/-- The inclusion of the group. -/
def unitHom : G →* NullMonoid G P X where
  toFun := unit
  map_one' := rfl
  map_mul' := fun _ _ => rfl

theorem unitHom_apply (g : G) : (unitHom g : NullMonoid G P X) = unit g :=
  rfl

/-- Whether an element lies in the group. -/
def isUnitBool : NullMonoid G P X → Bool
  | unit _ => true
  | comp _ => false
  | pt _ => false
  | zero => false

/-- The elements outside the group form an ideal. -/
theorem exists_eq_unit_of_mul_mul (a m b : NullMonoid G P X) {g : G} (h : a * m * b = unit g) :
    ∃ k : G, m = unit k := by
  have h' : isUnitBool (a * m * b) = true := congrArg isUnitBool h
  rcases m with m | m | m | _
  · exact ⟨m, rfl⟩
  all_goals
    exfalso
    rcases a with a | a | a | _ <;> rcases b with b | b | b | _ <;>
      exact Bool.false_ne_true h'

theorem isUnit_unit (g : G) : IsUnit (unit g : NullMonoid G P X) :=
  (Group.isUnit g).map unitHom

theorem exists_eq_unit_of_jRel {m : NullMonoid G P X} (h : JRel m 1) : ∃ g : G, m = unit g := by
  obtain ⟨a, b, hab⟩ := h.exists_mul_mul_eq_one
  exact exists_eq_unit_of_mul_mul a m b hab

/-- The `J`-class of the identity is the group of units. -/
theorem jRel_one_iff_isUnit (m : NullMonoid G P X) : JRel m 1 ↔ IsUnit m := by
  refine ⟨fun h => ?_, JRel.of_isUnit⟩
  obtain ⟨g, rfl⟩ := exists_eq_unit_of_jRel h
  exact isUnit_unit g

theorem exists_eq_unit {m : NullMonoid G P X} (h : IsUnit m) : ∃ g : G, m = unit g :=
  exists_eq_unit_of_jRel (JRel.of_isUnit h)

variable (G P X) in
/-- The group of units is `G`. -/
noncomputable def unitsEquiv : G ≃* (NullMonoid G P X)ˣ :=
  MulEquiv.ofBijective ((Units.map (unitHom : G →* NullMonoid G P X)).comp
    (toUnits : G ≃* Gˣ).toMonoidHom) <| by
    constructor
    · intro g h hgh
      have hval : (unit g : NullMonoid G P X) = unit h := congrArg Units.val hgh
      exact NullMonoid.unit.inj hval
    · intro v
      obtain ⟨g, hg⟩ := exists_eq_unit v.isUnit
      exact ⟨g, Units.ext hg.symm⟩

theorem unitsEquiv_val (g : G) :
    ((unitsEquiv G P X g : (NullMonoid G P X)ˣ) : NullMonoid G P X) = unit g :=
  rfl

/-- If `G` and `P` are finitely generated and `G` is transitive on `X`, then the monoid is finitely
generated. -/
theorem fg_of_transitive (hG : Group.FG G) (hP : Monoid.FG P) (x₀ : X)
    (htrans : ∀ x : X, ∃ g : G, g • x₀ = x) : Monoid.FG (NullMonoid G P X) := by
  refine monoid_fg_of_pieces hG hP unitHom comp pt (fun _ _ => rfl) (fun _ _ => rfl) x₀ htrans ?_
  rintro (g | p | x | _)
  · exact Or.inl ⟨g, rfl⟩
  · exact Or.inr (Or.inl ⟨p, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr rfl))

end NullMonoid

/-! ## The comparison -/

section Comparison

variable {G P X : Type}

/-- The identity map of the underlying sets. -/
def toCompression : NullMonoid G P X ≃ CompressionMonoid G P X where
  toFun
    | .unit g => .unit g
    | .comp p => .comp p
    | .pt x => .pt x
    | .zero => .zero
  invFun
    | .unit g => .unit g
    | .comp p => .comp p
    | .pt x => .pt x
    | .zero => .zero
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

variable [Group G] [Monoid P] [MulAction G X] [MulAction P X]

/-- The two products agree if the right factor is a unit. -/
theorem toCompression_mul_of_isUnit (s t : NullMonoid G P X) (ht : IsUnit t) :
    toCompression (s * t) = toCompression s * toCompression t := by
  obtain ⟨g, rfl⟩ := NullMonoid.exists_eq_unit ht
  rcases s with s | s | s | _ <;> rfl

variable [SMulCommClass G P X]

variable (G P X) in
/-- The isomorphism of the groups of units. -/
noncomputable def unitsCompression : (NullMonoid G P X)ˣ ≃* (CompressionMonoid G P X)ˣ :=
  (NullMonoid.unitsEquiv G P X).symm.trans (CompressionMonoid.unitsEquiv G P X)

/-- On units, the identity map of the underlying sets is this isomorphism. -/
theorem toCompression_units (v : (NullMonoid G P X)ˣ) :
    toCompression (v : NullMonoid G P X) =
      (unitsCompression G P X v : CompressionMonoid G P X) := by
  obtain ⟨g, rfl⟩ := (NullMonoid.unitsEquiv G P X).surjective v
  rw [unitsCompression, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rfl

end Comparison

end KambitesQuestion54
