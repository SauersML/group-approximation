/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.VoltageTransport

/-!
# The group of the torus space

`Cgrp` has the group `Γ`, a generator `t y` for every vertex, and one relation for every edge: it is
the right-angled Artin group of the covering complex, extended by `Γ`.  This file has what the gluing
along the walls needs of it, without normal forms.

* `lift`, `hom_ext`, `induct`: homomorphisms from `Cgrp`, and generators.
* `tt y z`: the generator `t z`, seen from `y`.  For a clique these commute (`commute_tt`).
* `tor y n`: the product of the powers `tt y z ^ n z`.  It is additive in `n`, as long as everything
  happens in a clique (`tor_add`).
* `keep M`: kill the generators outside of `M`.  This is a homomorphism from `Cgrp` to itself, so its
  image `(keep M).range` is the group with the generators in `M` only, and it is a retract.  Hence
  these groups lie in each other for free, and the group for `insert y M` has the universal property
  of an HNN extension of the group for `M` (`exists_extension`).
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open scoped commutatorElement

noncomputable section

namespace Voltage

variable {V : Type} {G : SimpleGraph V} {Γ : Type} [Group Γ] (γ : Voltage G Γ)

/-! ## The group -/

/-- The relations of `Cgrp`: the generators of joined vertices commute, up to the group elements of
the edges. -/
def rels : Set (Monoid.Coprod Γ (FreeGroup V)) :=
  {c | ∃ y z, G.Adj y z ∧
    c = ⁅(Monoid.Coprod.inr (FreeGroup.of y) : Monoid.Coprod Γ (FreeGroup V)),
      (Monoid.Coprod.inl (γ.g y z) * Monoid.Coprod.inr (FreeGroup.of z) *
        Monoid.Coprod.inl (γ.g y z)⁻¹ : Monoid.Coprod Γ (FreeGroup V))⁆}

/-- The right-angled Artin group of the covering complex, extended by `Γ`. -/
abbrev Cgrp : Type := Monoid.Coprod Γ (FreeGroup V) ⧸ Subgroup.normalClosure γ.rels

/-- `Γ` in `Cgrp`. -/
def ofG : Γ →* γ.Cgrp := (QuotientGroup.mk' (Subgroup.normalClosure γ.rels)).comp Monoid.Coprod.inl

/-- The generator of the circle of `y`. -/
def t (y : V) : γ.Cgrp :=
  QuotientGroup.mk' (Subgroup.normalClosure γ.rels) (Monoid.Coprod.inr (FreeGroup.of y))

/-! ## Homomorphisms -/

section Homs

variable {H : Type*} [Group H]

/-- A homomorphism from `Cgrp`: one from `Γ`, and an element for every vertex, with the relations. -/
def lift (f : Γ →* H) (s : V → H)
    (h : ∀ y z, G.Adj y z → Commute (s y) (f (γ.g y z) * s z * (f (γ.g y z))⁻¹)) :
    γ.Cgrp →* H :=
  QuotientGroup.lift (Subgroup.normalClosure γ.rels) (Monoid.Coprod.lift f (FreeGroup.lift s)) <| by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨y, z, hyz, rfl⟩
    refine MonoidHom.mem_ker.2 ?_
    simp only [map_commutatorElement, map_mul, map_inv, Monoid.Coprod.lift_apply_inl,
      Monoid.Coprod.lift_apply_inr, FreeGroup.lift_apply_of]
    exact commutatorElement_eq_one_iff_commute.2 (h y z hyz)

variable {f : Γ →* H} {s : V → H}
  {h : ∀ y z, G.Adj y z → Commute (s y) (f (γ.g y z) * s z * (f (γ.g y z))⁻¹)}

theorem lift_ofG (a : Γ) : γ.lift f s h (γ.ofG a) = f a :=
  Monoid.Coprod.lift_apply_inl f (FreeGroup.lift s) a

theorem lift_t (y : V) : γ.lift f s h (γ.t y) = s y :=
  (Monoid.Coprod.lift_apply_inr f (FreeGroup.lift s) (FreeGroup.of y)).trans
    FreeGroup.lift_apply_of

theorem hom_ext {φ ψ : γ.Cgrp →* H} (h₁ : ∀ a, φ (γ.ofG a) = ψ (γ.ofG a))
    (h₂ : ∀ y, φ (γ.t y) = ψ (γ.t y)) : φ = ψ :=
  QuotientGroup.monoidHom_ext _
    (Monoid.Coprod.hom_ext (MonoidHom.ext h₁) (FreeGroup.ext_hom _ _ h₂))

end Homs

/-- The relation of an edge. -/
theorem commute_t {y z : V} (h : G.Adj y z) :
    Commute (γ.t y) (γ.ofG (γ.g y z) * γ.t z * (γ.ofG (γ.g y z))⁻¹) := by
  have h1 : ∀ c ∈ γ.rels, QuotientGroup.mk' (Subgroup.normalClosure γ.rels) c = 1 := fun c hc ↦
    (QuotientGroup.eq_one_iff c).2 (Subgroup.subset_normalClosure hc)
  have h2 := h1 _ ⟨y, z, h, rfl⟩
  simp only [map_commutatorElement, map_mul, map_inv] at h2
  exact commutatorElement_eq_one_iff_commute.1 h2

/-- A subgroup with all generators is everything. -/
theorem induct (S : Subgroup γ.Cgrp) (h₁ : ∀ a, γ.ofG a ∈ S) (h₂ : ∀ y, γ.t y ∈ S)
    (x : γ.Cgrp) : x ∈ S := by
  let ψ : γ.Cgrp →* S := γ.lift (γ.ofG.codRestrict S h₁) (fun y ↦ ⟨γ.t y, h₂ y⟩)
    fun _ _ h ↦ Subtype.ext (γ.commute_t h).eq
  have e : S.subtype.comp ψ = MonoidHom.id γ.Cgrp := by
    refine γ.hom_ext (fun a ↦ ?_) fun y ↦ ?_
    · exact congrArg S.subtype (γ.lift_ofG a)
    · have h : ψ (γ.t y) = ⟨γ.t y, h₂ y⟩ := γ.lift_t y
      exact congrArg S.subtype h
  have e' : (ψ x : γ.Cgrp) = x := DFunLike.congr_fun e x
  rw [← e']
  exact (ψ x).2

/-! ## The generators, seen from a vertex -/

/-- The generator of `z`, seen from `y`. -/
def tt (y z : V) : γ.Cgrp := γ.ofG (γ.g y z) * γ.t z * (γ.ofG (γ.g y z))⁻¹

theorem tt_self (y : V) : γ.tt y y = γ.t y := by
  rw [tt, γ.self, map_one, one_mul, inv_one, mul_one]

theorem tt_change {x y z : V} (h₁ : Close G x y) (h₂ : Close G y z) (h₃ : Close G x z) :
    γ.tt x z = MulAut.conj (γ.ofG (γ.g x y)) (γ.tt y z) := by
  rw [MulAut.conj_apply, tt, tt, ← γ.g_tri h₁ h₂ h₃, map_mul]
  group

theorem commute_tt {x y z : V} (h₁ : Close G x y) (h₂ : Close G y z) (h₃ : Close G x z) :
    Commute (γ.tt x y) (γ.tt x z) := by
  rcases h₂ with h | h
  · subst h
    exact Commute.refl _
  · rw [γ.tt_change h₁ (Or.inr h) h₃]
    exact (γ.commute_t h).map (MulAut.conj (γ.ofG (γ.g x y)))

theorem commute_zpow {H : Type*} [Group H] {a b : H} {m n : ℤ}
    (h : m ≠ 0 → n ≠ 0 → Commute a b) : Commute (a ^ m) (b ^ n) := by
  by_cases hm : m = 0
  · rw [hm, zpow_zero]
    exact Commute.one_left _
  by_cases hn : n = 0
  · rw [hn, zpow_zero]
    exact Commute.one_right _
  exact (h hm hn).zpow_zpow m n

/-! ### Products over a list -/

/-- The product of the powers `tt y z ^ n z` over a list of vertices `z`. -/
def torL (y : V) (n : V → ℤ) (l : List V) : γ.Cgrp := (l.map fun z ↦ γ.tt y z ^ n z).prod

theorem torL_nil (y : V) (n : V → ℤ) : γ.torL y n [] = 1 := by
  simp only [torL, List.map_nil, List.prod_nil]

theorem torL_cons (y : V) (n : V → ℤ) (z : V) (l : List V) :
    γ.torL y n (z :: l) = γ.tt y z ^ n z * γ.torL y n l := by
  simp only [torL, List.map_cons, List.prod_cons]

theorem torL_add {y : V} {n n' : V → ℤ}
    (hc : ∀ p q, n p ≠ 0 → n' q ≠ 0 → Commute (γ.tt y p) (γ.tt y q)) (l : List V) :
    γ.torL y (n + n') l = γ.torL y n l * γ.torL y n' l := by
  have hl : ∀ (z : V) (l : List V), Commute (γ.torL y n l) (γ.tt y z ^ n' z) := by
    intro z l
    induction l with
    | nil =>
      rw [torL_nil]
      exact Commute.one_left _
    | cons p l ih =>
      rw [torL_cons]
      exact (commute_zpow (hc p z)).mul_left ih
  induction l with
  | nil => rw [torL_nil, torL_nil, torL_nil, one_mul]
  | cons z l ih =>
    rw [torL_cons, torL_cons, torL_cons, ih, Pi.add_apply, zpow_add, mul_assoc, mul_assoc,
      ← mul_assoc (γ.tt y z ^ n' z) (γ.torL y n l), ← (hl z l).eq, mul_assoc]

theorem torL_change {x y : V} {n : V → ℤ}
    (hc : ∀ z, n z ≠ 0 → γ.tt x z = MulAut.conj (γ.ofG (γ.g x y)) (γ.tt y z)) (l : List V) :
    γ.torL x n l = MulAut.conj (γ.ofG (γ.g x y)) (γ.torL y n l) := by
  induction l with
  | nil => rw [torL_nil, torL_nil, map_one]
  | cons z l ih =>
    rw [torL_cons, torL_cons, map_mul, ih, map_zpow]
    by_cases hz : n z = 0
    · rw [hz, zpow_zero, zpow_zero]
    · rw [hc z hz]

theorem torL_congr {H : Type*} [Group H] {φ ψ : γ.Cgrp →* H} {y : V} {n : V → ℤ}
    (h₁ : ∀ a, φ (γ.ofG a) = ψ (γ.ofG a)) (h₂ : ∀ z, n z ≠ 0 → φ (γ.t z) = ψ (γ.t z))
    (l : List V) : φ (γ.torL y n l) = ψ (γ.torL y n l) := by
  induction l with
  | nil => rw [torL_nil, map_one, map_one]
  | cons z l ih =>
    rw [torL_cons, map_mul, map_mul, ih, map_zpow, map_zpow]
    by_cases hz : n z = 0
    · rw [hz, zpow_zero, zpow_zero]
    · have e : φ (γ.tt y z) = ψ (γ.tt y z) := by
        simp only [tt, map_mul, map_inv, h₁, h₂ z hz]
      rw [e]

theorem torL_zero {y : V} {n : V → ℤ} (l : List V) (h : ∀ z ∈ l, n z = 0) :
    γ.torL y n l = 1 := by
  induction l with
  | nil => exact γ.torL_nil y n
  | cons z l ih =>
    rw [torL_cons, h z List.mem_cons_self, zpow_zero, one_mul]
    exact ih fun w hw ↦ h w (List.mem_cons_of_mem z hw)

theorem torL_single [DecidableEq V] (y z : V) (l : List V) (hl : l.Nodup) (hz : z ∈ l) :
    γ.torL y (Pi.single z 1) l = γ.tt y z := by
  induction l with
  | nil => exact absurd hz List.not_mem_nil
  | cons w l ih =>
    rw [List.nodup_cons] at hl
    rw [torL_cons]
    by_cases h : w = z
    · rw [h, Pi.single_eq_same, zpow_one, γ.torL_zero l, mul_one]
      intro v hv
      have hvz : v ≠ z := fun e ↦ hl.1 (by rw [h, ← e]; exact hv)
      exact Pi.single_eq_of_ne hvz 1
    · rw [Pi.single_eq_of_ne h, zpow_zero, one_mul]
      exact ih hl.2 ((List.mem_cons.1 hz).resolve_left fun e ↦ h e.symm)

/-- The vertices with the property `K` are joined to each other. -/
def Together (G : SimpleGraph V) (K : V → Prop) : Prop := ∀ p q, K p → K q → Close G p q

/-! ### Products over all vertices -/

section Products

variable [Fintype V]

/-- **The element of a torus**: the product of the `tt y z ^ n z`, in a fixed order. -/
def tor (y : V) (n : V → ℤ) : γ.Cgrp := γ.torL y n (Finset.univ : Finset V).toList

theorem tor_zero (y : V) : γ.tor y 0 = 1 := γ.torL_zero _ fun _ _ ↦ rfl

theorem tor_single [DecidableEq V] (y z : V) : γ.tor y (Pi.single z 1) = γ.tt y z :=
  γ.torL_single y z _ (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ z))

theorem tor_add {y : V} {n n' : V → ℤ} {K : V → Prop} (hK : Together G K) (hy : K y)
    (h : ∀ z, n z ≠ 0 → K z) (h' : ∀ z, n' z ≠ 0 → K z) :
    γ.tor y (n + n') = γ.tor y n * γ.tor y n' :=
  γ.torL_add (fun p q hp hq ↦ γ.commute_tt (hK y p hy (h p hp)) (hK p q (h p hp) (h' q hq))
    (hK y q hy (h' q hq))) _

theorem tor_change {x y : V} {n : V → ℤ} {K : V → Prop} (hK : Together G K) (hx : K x) (hy : K y)
    (h : ∀ z, n z ≠ 0 → K z) : γ.tor x n = MulAut.conj (γ.ofG (γ.g x y)) (γ.tor y n) :=
  γ.torL_change (fun z hz ↦ γ.tt_change (hK x y hx hy) (hK y z hy (h z hz))
    (hK x z hx (h z hz))) _

theorem tor_congr {H : Type*} [Group H] {φ ψ : γ.Cgrp →* H} {y : V} {n : V → ℤ}
    (h₁ : ∀ a, φ (γ.ofG a) = ψ (γ.ofG a)) (h₂ : ∀ z, n z ≠ 0 → φ (γ.t z) = ψ (γ.t z)) :
    φ (γ.tor y n) = ψ (γ.tor y n) :=
  γ.torL_congr h₁ h₂ _

end Products

/-! ## Some of the generators -/

open Classical in
/-- The generator of `z` if `z ∈ M`, else `1`. -/
def someT (M : Set V) (z : V) : γ.Cgrp := if z ∈ M then γ.t z else 1

theorem someT_pos {M : Set V} {z : V} (h : z ∈ M) : γ.someT M z = γ.t z := if_pos h

theorem someT_neg {M : Set V} {z : V} (h : z ∉ M) : γ.someT M z = 1 := if_neg h

theorem commute_someT (M : Set V) (y z : V) (h : G.Adj y z) :
    Commute (γ.someT M y) (γ.ofG (γ.g y z) * γ.someT M z * (γ.ofG (γ.g y z))⁻¹) := by
  by_cases hy : y ∈ M
  · by_cases hz : z ∈ M
    · rw [γ.someT_pos hy, γ.someT_pos hz]
      exact γ.commute_t h
    · rw [γ.someT_neg hz, mul_one, mul_inv_cancel]
      exact Commute.one_right _
  · rw [γ.someT_neg hy]
    exact Commute.one_left _

/-- **Kill the generators outside of `M`.** -/
def keep (M : Set V) : γ.Cgrp →* γ.Cgrp := γ.lift γ.ofG (γ.someT M) (γ.commute_someT M)

theorem keep_ofG (M : Set V) (a : Γ) : γ.keep M (γ.ofG a) = γ.ofG a := γ.lift_ofG a

theorem keep_t_pos {M : Set V} {z : V} (h : z ∈ M) : γ.keep M (γ.t z) = γ.t z :=
  (γ.lift_t z).trans (γ.someT_pos h)

theorem keep_t_neg {M : Set V} {z : V} (h : z ∉ M) : γ.keep M (γ.t z) = 1 :=
  (γ.lift_t z).trans (γ.someT_neg h)

theorem keep_keep {M M' : Set V} (h : M ⊆ M') (x : γ.Cgrp) :
    γ.keep M' (γ.keep M x) = γ.keep M x := by
  have e : (γ.keep M').comp (γ.keep M) = γ.keep M := by
    refine γ.hom_ext (fun a ↦ ?_) fun y ↦ ?_
    · change γ.keep M' (γ.keep M (γ.ofG a)) = γ.keep M (γ.ofG a)
      rw [keep_ofG, keep_ofG]
    · change γ.keep M' (γ.keep M (γ.t y)) = γ.keep M (γ.t y)
      by_cases hy : y ∈ M
      · rw [γ.keep_t_pos hy, γ.keep_t_pos (h hy)]
      · rw [γ.keep_t_neg hy, map_one]
  exact DFunLike.congr_fun e x

theorem keep_univ (x : γ.Cgrp) : γ.keep Set.univ x = x := by
  have e : γ.keep Set.univ = MonoidHom.id γ.Cgrp :=
    γ.hom_ext (fun a ↦ γ.keep_ofG _ a) fun y ↦ γ.keep_t_pos (Set.mem_univ y)
  exact DFunLike.congr_fun e x

/-- The group with the generators in `M`. -/
abbrev Part (M : Set V) : Type := (γ.keep M).range

/-- `Cgrp` onto the group with the generators in `M`. -/
def toPart (M : Set V) : γ.Cgrp →* γ.Part M := (γ.keep M).rangeRestrict

theorem toPart_surjective (M : Set V) : Function.Surjective (γ.toPart M) :=
  (γ.keep M).rangeRestrict_surjective

theorem toPart_t_neg {M : Set V} {z : V} (h : z ∉ M) : γ.toPart M (γ.t z) = 1 :=
  Subtype.ext (γ.keep_t_neg h)

theorem range_le {M M' : Set V} (h : M ⊆ M') : (γ.keep M).range ≤ (γ.keep M').range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨γ.keep M x, γ.keep_keep h x⟩

/-- The smaller group in the larger one. -/
def inc {M M' : Set V} (h : M ⊆ M') : γ.Part M →* γ.Part M' := Subgroup.inclusion (γ.range_le h)

theorem inc_injective {M M' : Set V} (h : M ⊆ M') : Function.Injective (γ.inc h) :=
  Subgroup.inclusion_injective (γ.range_le h)

/-- The two groups agree on what does not contain other generators. -/
theorem inc_toPart_ofG {M M' : Set V} (h : M ⊆ M') (a : Γ) :
    γ.inc h (γ.toPart M (γ.ofG a)) = γ.toPart M' (γ.ofG a) :=
  Subtype.ext ((γ.keep_ofG M a).trans (γ.keep_ofG M' a).symm)

theorem inc_toPart_t {M M' : Set V} (h : M ⊆ M') {z : V} (hz : z ∈ M ∨ z ∉ M') :
    γ.inc h (γ.toPart M (γ.t z)) = γ.toPart M' (γ.t z) := by
  refine Subtype.ext ?_
  change γ.keep M (γ.t z) = γ.keep M' (γ.t z)
  rcases hz with hz | hz
  · rw [γ.keep_t_pos hz, γ.keep_t_pos (h hz)]
  · rw [γ.keep_t_neg fun h' ↦ hz (h h'), γ.keep_t_neg hz]

/-- The group for `insert y M` is generated by the group for `M` and `t y`. -/
theorem part_induct {M : Set V} {y : V} (S : Subgroup (γ.Part (insert y M)))
    (h₁ : ∀ a, γ.inc (Set.subset_insert y M) a ∈ S) (h₂ : γ.toPart (insert y M) (γ.t y) ∈ S)
    (g : γ.Part (insert y M)) : g ∈ S := by
  obtain ⟨x, rfl⟩ := γ.toPart_surjective _ g
  refine γ.induct (S.comap (γ.toPart (insert y M))) (fun a ↦ ?_) (fun z ↦ ?_) x
  · change γ.toPart (insert y M) (γ.ofG a) ∈ S
    rw [← γ.inc_toPart_ofG (Set.subset_insert y M)]
    exact h₁ _
  · change γ.toPart (insert y M) (γ.t z) ∈ S
    by_cases hz : z = y
    · rw [hz]
      exact h₂
    · have hz' : z ∈ M ∨ z ∉ insert y M :=
        (Classical.em (z ∈ M)).imp id fun h h' ↦ (Set.mem_insert_iff.1 h').elim hz h
      rw [← γ.inc_toPart_t (Set.subset_insert y M) hz']
      exact h₁ _

/-- **The universal property.**  A homomorphism of the group for `M` and an element `s` that commutes
with the images of the generators joined to `y`, as seen from `y`, extend to the group for
`insert y M`. -/
theorem exists_extension {M : Set V} {y : V} (hy : y ∉ M) {H : Type*} [Group H]
    (f : γ.Part M →* H) (s : H)
    (hs : ∀ z ∈ M, G.Adj y z → Commute s (f (γ.toPart M (γ.tt y z)))) :
    ∃ F : γ.Part (insert y M) →* H, F.comp (γ.inc (Set.subset_insert y M)) = f ∧
      F (γ.toPart (insert y M) (γ.t y)) = s := by
  classical
  let f' : γ.Cgrp →* H := f.comp (γ.toPart M)
  let s' : V → H := fun z ↦ if z = y then s else f' (γ.t z)
  have s'_y : s' y = s := if_pos rfl
  have s'_ne : ∀ {z}, z ≠ y → s' z = f' (γ.t z) := fun h ↦ if_neg h
  have hs' : ∀ z, G.Adj y z → Commute s (f' (γ.tt y z)) := by
    intro z hz
    by_cases hM : z ∈ M
    · exact hs z hM hz
    · have e : γ.toPart M (γ.tt y z) = 1 := by
        rw [tt, map_mul, map_mul, γ.toPart_t_neg hM, map_inv, mul_one, mul_inv_cancel]
      change Commute s (f (γ.toPart M (γ.tt y z)))
      rw [e, map_one]
      exact Commute.one_right s
  have rel : ∀ p q, G.Adj p q → Commute (s' p)
      ((f'.comp γ.ofG) (γ.g p q) * s' q * ((f'.comp γ.ofG) (γ.g p q))⁻¹) := by
    intro p q hpq
    change Commute (s' p) (f' (γ.ofG (γ.g p q)) * s' q * (f' (γ.ofG (γ.g p q)))⁻¹)
    by_cases hp : p = y
    · rw [hp] at hpq ⊢
      rw [s'_y, s'_ne hpq.ne', ← map_inv, ← map_mul, ← map_mul]
      exact hs' q hpq
    · by_cases hq : q = y
      · rw [hq] at hpq ⊢
        rw [s'_y, s'_ne hp]
        have h1 := (hs' p hpq.symm).map (MulAut.conj (f' (γ.ofG (γ.g p y))))
        have e : MulAut.conj (f' (γ.ofG (γ.g p y))) (f' (γ.tt y p)) = f' (γ.t p) := by
          rw [MulAut.conj_apply, tt, γ.symm p y hpq]
          simp only [map_mul, map_inv]
          group
        rw [e, MulAut.conj_apply] at h1
        exact h1.symm
      · rw [s'_ne hp, s'_ne hq, ← map_inv, ← map_mul, ← map_mul]
        exact (γ.commute_t hpq).map f'
  let φ : γ.Cgrp →* H := γ.lift (f'.comp γ.ofG) s' rel
  have e : φ.comp (γ.keep M) = f' := by
    refine γ.hom_ext (fun a ↦ ?_) fun z ↦ ?_
    · change φ (γ.keep M (γ.ofG a)) = f' (γ.ofG a)
      rw [keep_ofG]
      exact γ.lift_ofG a
    · change φ (γ.keep M (γ.t z)) = f' (γ.t z)
      by_cases hz : z ∈ M
      · rw [γ.keep_t_pos hz]
        exact (γ.lift_t z).trans (s'_ne fun h ↦ hy (h ▸ hz))
      · rw [γ.keep_t_neg hz, map_one]
        change 1 = f (γ.toPart M (γ.t z))
        rw [γ.toPart_t_neg hz, map_one]
  refine ⟨φ.comp (γ.keep (insert y M)).range.subtype, ?_, ?_⟩
  · refine MonoidHom.ext fun a ↦ ?_
    obtain ⟨x, rfl⟩ := γ.toPart_surjective M a
    exact DFunLike.congr_fun e x
  · change φ (γ.keep (insert y M) (γ.t y)) = s
    rw [γ.keep_t_pos (Set.mem_insert y M)]
    exact (γ.lift_t y).trans s'_y

end Voltage

end

end AsphericalHopfQuestion.Aspherical
