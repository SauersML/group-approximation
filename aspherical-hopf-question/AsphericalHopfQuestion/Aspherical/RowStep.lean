/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.FreeAction
public import AsphericalHopfQuestion.Aspherical.HNNTree
public import AsphericalHopfQuestion.Aspherical.RowDef

/-!
# A row stays a row when a letter is added that commutes with a subgroup

Let `H`, `χ`, `A` be a row and let `P` be a subgroup of `H` such that no conjugate of an element of
`P`, other than `1`, dies when `⁅A, A⁆` is killed in the kernel of `χ`.  Then the group
`⟨H, t | t p = p t, p ∈ P⟩`, with `χ t = 1`, and the image of `A` form a row again (`isRow_ext`).

What dies in the new group meets `H` in what dies in `H`.  To see this, let `H` act on the cosets of
what dies.  There `P` acts freely, so on this set times `ℕ` there is a permutation that commutes with
`P` and raises the height by one.  It serves for `t`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical.RowStep

open CategoryTheory CategoryTheory.Limits PermHomology HNNTree FreeAction
open scoped commutatorElement

noncomputable section

/-! ## 1. What dies -/

section Dead

variable {Γ : Type} [Group Γ] (l : Γ →* Multiplicative ℤ) (K : Subgroup Γ)

/-- The normal closure of `K` in the kernel of `l`, as a subgroup of `Γ`. -/
def dead : Subgroup Γ := (closureIn l.ker K).map l.ker.subtype

variable {l K}

theorem mem_dead (n : l.ker) : (n : Γ) ∈ dead l K ↔ n ∈ closureIn l.ker K := by
  constructor
  · rintro ⟨m, hm, h⟩
    have : m = n := Subtype.ext h
    exact this ▸ hm
  · exact fun h ↦ ⟨n, h, rfl⟩

theorem dead_le : dead l K ≤ l.ker := by
  rintro _ ⟨m, -, rfl⟩
  exact m.2

theorem conj_mem_dead {d n : Γ} (hd : d ∈ dead l K) (hn : l n = 1) : n * d * n⁻¹ ∈ dead l K := by
  obtain ⟨m, hm, rfl⟩ := hd
  have h : (⟨n, hn⟩ : l.ker) * m * (⟨n, hn⟩ : l.ker)⁻¹ ∈ closureIn l.ker K :=
    (Subgroup.normalClosure_normal (s := {n : l.ker | (n : Γ) ∈ K})).conj_mem m hm _
  exact ⟨_, h, rfl⟩

theorem le_dead (hK : K ≤ l.ker) : K ≤ dead l K := fun k hk ↦
  ⟨⟨k, hK hk⟩, Subgroup.subset_normalClosure hk, rfl⟩

theorem dead_induction {R : Subgroup Γ} (h1 : K ≤ R)
    (h2 : ∀ n d, l n = 1 → d ∈ R → n * d * n⁻¹ ∈ R) : dead l K ≤ R := by
  rintro _ ⟨m, hm, rfl⟩
  let R' : Subgroup l.ker := R.comap l.ker.subtype
  haveI : R'.Normal := ⟨fun d hd n ↦ h2 n d n.2 hd⟩
  have h3 : closureIn l.ker K ≤ R' := Subgroup.normalClosure_le_normal fun n hn ↦ h1 hn
  exact h3 hm

theorem commutator_dead (hK : K ≤ l.ker) (hp : ⁅K, K⁆ = K) : ⁅dead l K, dead l K⁆ = dead l K := by
  refine le_antisymm (Subgroup.commutator_le.2 fun a ha b hb ↦ ?_) (dead_induction ?_ ?_)
  · rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  · calc K = ⁅K, K⁆ := hp.symm
      _ ≤ ⁅dead l K, dead l K⁆ := Subgroup.commutator_mono (le_dead hK) (le_dead hK)
  · intro n d hn hd
    have h1 : n * d * n⁻¹ ∈ (⁅dead l K, dead l K⁆ : Subgroup Γ).map (MulAut.conj n).toMonoidHom :=
      ⟨d, hd, rfl⟩
    rw [Subgroup.map_commutator] at h1
    have h3 : (dead l K).map (MulAut.conj n).toMonoidHom ≤ dead l K := by
      rintro _ ⟨b, hb, rfl⟩
      exact conj_mem_dead hb hn
    exact Subgroup.commutator_mono h3 h3 h1

theorem acyclic_of_mulEquiv {H G : Type} [Group H] [Group G] (e : H ≃* G) (h : IsAcyclicGroup H) :
    IsAcyclicGroup G := fun n ↦ isZero_of_mulEquiv e (n + 1) (h n)

theorem acyclic_dead_iff : IsAcyclicGroup (dead l K) ↔ IsAcyclicGroup (closureIn l.ker K) :=
  let e := (closureIn l.ker K).equivMapOfInjective l.ker.subtype l.ker.subtype_injective
  ⟨acyclic_of_mulEquiv e.symm, acyclic_of_mulEquiv e⟩

/-- A row, stated with `dead`. -/
theorem isRow_iff (A : Subgroup Γ) : IsRow l A ↔
    A ≤ l.ker ∧ (∃ s, l s = Multiplicative.ofAdd 1) ∧ IsAcyclicGroup (⁅A, A⁆ : Subgroup Γ) ∧
      (∃ c : A →* Multiplicative ℤ, Function.Surjective c ∧
        ∀ a : A, c a = 1 ↔ (a : Γ) ∈ (⁅A, A⁆ : Subgroup Γ)) ∧
      IsAcyclicGroup (dead l ⁅A, A⁆) ∧
      (∀ a ∈ A, a ∈ dead l ⁅A, A⁆ → a ∈ (⁅A, A⁆ : Subgroup Γ)) ∧
      ∀ s, l s = Multiplicative.ofAdd 1 → ∀ a ∈ A, s * a * s⁻¹ ∈ dead l ⁅A, A⁆ := by
  constructor
  · intro h
    refine ⟨h.le, h.onto, h.derived, h.cyclic, acyclic_dead_iff.2 h.dead, fun a ha hd ↦ ?_,
      fun s hs a ha ↦ ?_⟩
    · exact h.meet ⟨a, h.le ha⟩ ((mem_dead (⟨a, h.le ha⟩ : l.ker)).1 hd) ha
    · have h1 : l (s * a * s⁻¹) = 1 := by
        rw [map_mul, map_mul, MonoidHom.mem_ker.1 (h.le ha), mul_one, map_inv, mul_inv_cancel]
      exact (mem_dead (⟨s * a * s⁻¹, h1⟩ : l.ker)).2 (h.next s hs a ha ⟨_, h1⟩ rfl)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact
      { le := h1
        onto := h2
        derived := h3
        cyclic := h4
        dead := acyclic_dead_iff.1 h5
        meet := fun n hn ha ↦ h6 n ha ((mem_dead n).2 hn)
        next := fun s hs a ha n hn ↦ (mem_dead n).1 (hn ▸ h7 s hs a ha) }

/-- A group without first homology is perfect. -/
theorem perfect_of_isZero {G : Type} [Group G]
    (h : IsZero (groupHomology (Rep.trivial ℤ G ℤ) 1)) : _root_.commutator G = ⊤ := by
  have h1 := ModuleCat.subsingleton_of_isZero h
  have h2 : ∀ a : Additive (Group.Abelianization G), a = 0 := fun a ↦ by
    have e : TensorProduct.tmul ℤ a (1 : ℤ) = 0 := by
      apply (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)).symm.injective
      exact @Subsingleton.elim _ h1 _ _
    have h3 := congrArg (⇑(TensorProduct.rid ℤ (Additive (Group.Abelianization G)))) e
    rwa [TensorProduct.rid_tmul, one_smul, map_zero] at h3
  refine eq_top_iff.2 fun g _ ↦ (QuotientGroup.eq_one_iff g).1 ?_
  exact Additive.ofMul.injective (h2 (Additive.ofMul (Group.Abelianization.of g)))

theorem commutator_self_eq {G : Type} [Group G] {H : Subgroup G} (h : IsAcyclicGroup H) :
    ⁅H, H⁆ = H := by
  have h1 := perfect_of_isZero (h 0)
  rw [← Subgroup.map_subtype_commutator, h1, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem commutator_eq_top {G : Type} [Group G] {H : Subgroup G} (h : ⁅H, H⁆ = H) :
    _root_.commutator H = ⊤ := by
  refine Subgroup.map_injective H.subtype_injective ?_
  rw [Subgroup.map_subtype_commutator, h, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

end Dead

/-! ## 2. Rows and isomorphisms -/

section Congr

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {l : Γ →* Multiplicative ℤ}

theorem map_dead_le {l' : Γ' →* Multiplicative ℤ} (f : Γ →* Γ') (hf : ∀ g, l' (f g) = l g)
    {K : Subgroup Γ} (hK : K ≤ l.ker) : dead l K ≤ (dead l' (K.map f)).comap f := by
  refine dead_induction (fun k hk ↦ ?_) fun n d hn hd ↦ ?_
  · refine le_dead ?_ ⟨k, hk, rfl⟩
    rintro _ ⟨b, hb, rfl⟩
    exact MonoidHom.mem_ker.2 ((hf b).trans (MonoidHom.mem_ker.1 (hK hb)))
  · have h1 : f (n * d * n⁻¹) = f n * f d * (f n)⁻¹ := by rw [map_mul, map_mul, map_inv]
    rw [Subgroup.mem_comap, h1]
    exact conj_mem_dead hd ((hf n).trans hn)

theorem dead_map (e : Γ ≃* Γ') {l' : Γ' →* Multiplicative ℤ} (he : ∀ g, l' (e g) = l g)
    {K : Subgroup Γ} (hK : K ≤ l.ker) :
    dead l' (K.map e.toMonoidHom) = (dead l K).map e.toMonoidHom := by
  refine le_antisymm (dead_induction (Subgroup.map_mono (le_dead hK)) ?_) ?_
  · rintro n _ hn ⟨d, hd, rfl⟩
    refine ⟨e.symm n * d * (e.symm n)⁻¹, conj_mem_dead hd ?_, ?_⟩
    · rw [← he, MulEquiv.apply_symm_apply]
      exact hn
    · change e (e.symm n * d * (e.symm n)⁻¹) = n * e d * n⁻¹
      rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
  · rintro _ ⟨d, hd, rfl⟩
    exact map_dead_le e.toMonoidHom he hK hd

/-- An isomorphism carries rows to rows. -/
theorem isRow_map (e : Γ ≃* Γ') {l' : Γ' →* Multiplicative ℤ} (he : ∀ g, l' (e g) = l g)
    {A : Subgroup Γ} (h : IsRow l A) : IsRow l' (A.map e.toMonoidHom) := by
  have hK : (⁅A, A⁆ : Subgroup Γ) ≤ l.ker := fun k hk ↦
    h.le ((Subgroup.commutator_le.2 fun a ha b hb ↦ by
      rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb) : ⁅A, A⁆ ≤ A) hk)
  have hinj : Function.Injective e.toMonoidHom := e.injective
  obtain ⟨h1, ⟨s, hs⟩, h3, ⟨c, hc, hc1⟩, h5, h6, h7⟩ := (isRow_iff A).1 h
  rw [isRow_iff, ← Subgroup.map_commutator, dead_map e he hK]
  refine ⟨?_, ⟨e s, (he s).trans hs⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact MonoidHom.mem_ker.2 ((he a).trans (MonoidHom.mem_ker.1 (h1 ha)))
  · exact acyclic_of_mulEquiv ((⁅A, A⁆ : Subgroup Γ).equivMapOfInjective _ hinj) h3
  · let i := A.equivMapOfInjective e.toMonoidHom hinj
    refine ⟨c.comp i.symm.toMonoidHom, hc.comp i.symm.surjective, fun a ↦ ?_⟩
    obtain ⟨b, rfl⟩ := i.surjective a
    change c (i.symm (i b)) = 1 ↔ e.toMonoidHom b ∈ (⁅A, A⁆ : Subgroup Γ).map e.toMonoidHom
    rw [MulEquiv.symm_apply_apply, hc1, Subgroup.mem_map_iff_mem hinj]
  · exact acyclic_of_mulEquiv ((dead l ⁅A, A⁆).equivMapOfInjective _ hinj) h5
  · rintro _ ⟨a, ha, rfl⟩ hd
    exact ⟨a, h6 a ha ((Subgroup.mem_map_iff_mem hinj).1 hd), rfl⟩
  · rintro g hg _ ⟨a, ha, rfl⟩
    refine ⟨e.symm g * a * (e.symm g)⁻¹, h7 _ ?_ a ha, ?_⟩
    · rw [← he, MulEquiv.apply_symm_apply]
      exact hg
    · change e (e.symm g * a * (e.symm g)⁻¹) = g * e a * g⁻¹
      rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]

end Congr

/-! ## 3. The new letter -/

section Step

variable {H : Type} [Group H] (χ : H →* Multiplicative ℤ) (P : Subgroup H)

/-- `⟨H, t | t p = p t, p ∈ P⟩`. -/
abbrev Ext : Type := HNNExtension H P P (MulEquiv.refl P)

/-- `H` in the new group. -/
def inH : H →* Ext P := HNNExtension.of

theorem inH_injective : Function.Injective (inH P) := HNNExtension.of_injective _

/-- The height on the new group. -/
def chi : Ext P →* Multiplicative ℤ :=
  HNNExtension.lift χ (Multiplicative.ofAdd 1) fun _ ↦ mul_comm _ _

theorem chi_inH (h : H) : chi χ P (inH P h) = χ h := HNNExtension.lift_of ..

theorem chi_t : chi χ P HNNExtension.t = Multiplicative.ofAdd 1 := HNNExtension.lift_t ..

variable (K : Subgroup H)

/-- The cosets of what dies in `H`. -/
abbrev Cos : Type := H ⧸ dead χ K

/-- The height of a coset. -/
def lev (c : Cos χ K) : Multiplicative ℤ := Quotient.liftOn' c χ fun a b h ↦ by
  have h1 := MonoidHom.mem_ker.1 (dead_le (QuotientGroup.leftRel_apply.1 h))
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  exact h1

theorem lev_smul (h : H) (c : Cos χ K) : lev χ K (h • c) = χ h * lev χ K c :=
  Quotient.inductionOn' c fun g ↦ map_mul χ h g

/-- `H` acts on the cosets times `ℕ`. -/
def actH : H →* Equiv.Perm (Cos χ K × ℕ) where
  toFun h :=
    { toFun := fun w ↦ (h • w.1, w.2)
      invFun := fun w ↦ (h⁻¹ • w.1, w.2)
      left_inv := fun w ↦ Prod.ext (inv_smul_smul h w.1) rfl
      right_inv := fun w ↦ Prod.ext (smul_inv_smul h w.1) rfl }
  map_one' := Equiv.ext fun w ↦ Prod.ext (one_smul H w.1) rfl
  map_mul' a b := Equiv.ext fun w ↦ Prod.ext (mul_smul a b w.1) rfl

variable {χ P K}

/-- The permutation for the new letter. -/
theorem exists_shift [Countable H] (hχ : ∃ s, χ s = Multiplicative.ofAdd 1)
    (hP : ∀ g : H, ∀ p ∈ P, g * p * g⁻¹ ∈ dead χ K → p = 1) :
    ∃ τ : Equiv.Perm (Cos χ K × ℕ), (∀ p : P, τ * actH χ K p = actH χ K p * τ) ∧
      ∀ w, lev χ K (τ w).1 = Multiplicative.ofAdd 1 * lev χ K w.1 := by
  let α : P →* Equiv.Perm (Cos χ K) := (MulAction.toPermHom H (Cos χ K)).comp P.subtype
  let β : P →* Equiv.Perm (Multiplicative ℤ) :=
    (MulAction.toPermHom (Multiplicative ℤ) (Multiplicative ℤ)).comp (χ.comp P.subtype)
  have hα : IsFree α := fun p c ↦ Quotient.inductionOn' c fun h hp ↦ by
    have h1 : (QuotientGroup.mk ((p : H) * h) : Cos χ K) = QuotientGroup.mk h := hp
    have h2 := inv_mem (QuotientGroup.eq.1 h1)
    have e : (((p : H) * h)⁻¹ * h)⁻¹ = h⁻¹ * p * h⁻¹⁻¹ := by group
    rw [e] at h2
    exact Subtype.ext (hP _ p p.2 h2)
  have hsurj : Function.Surjective (lev χ K) := fun n ↦ by
    obtain ⟨s, hs⟩ := hχ
    refine ⟨QuotientGroup.mk (s ^ Multiplicative.toAdd n), ?_⟩
    change χ (s ^ Multiplicative.toAdd n) = n
    rw [map_zpow, hs, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  have hl : ∀ p x, lev χ K (α p x) = β p (lev χ K x) := fun p x ↦ lev_smul χ K p x
  haveI : Countable (Cos χ K) := (QuotientGroup.mk_surjective (s := dead χ K)).countable
  obtain ⟨τ, h1, h2⟩ := exists_equivariant_over β α α hα hα
    (fun x ↦ Multiplicative.ofAdd 1 * lev χ K x) (lev χ K)
    (fun p x ↦ by
      change Multiplicative.ofAdd 1 * lev χ K (α p x) =
        χ p * (Multiplicative.ofAdd 1 * lev χ K x)
      rw [hl]
      change Multiplicative.ofAdd 1 * (χ p * lev χ K x) = _
      exact mul_left_comm _ _ _) hl
    (fun n ↦ by
      obtain ⟨x, hx⟩ := hsurj ((Multiplicative.ofAdd 1)⁻¹ * n)
      exact ⟨x, (congrArg (fun m ↦ Multiplicative.ofAdd 1 * m) hx).trans
        (mul_inv_cancel_left _ _)⟩) hsurj
  exact ⟨τ, fun p ↦ Equiv.ext fun w ↦ h1 p w, h2⟩

/-- **What dies in the new group meets `H` in what dies in `H`.** -/
theorem inH_mem_dead_iff [Countable H] (hK : K ≤ χ.ker) (hχ : ∃ s, χ s = Multiplicative.ofAdd 1)
    (hP : ∀ g : H, ∀ p ∈ P, g * p * g⁻¹ ∈ dead χ K → p = 1) (h : H) :
    inH P h ∈ dead (chi χ P) (K.map (inH P)) ↔ h ∈ dead χ K := by
  constructor
  · obtain ⟨τ, hτ1, hτ2⟩ := exists_shift hχ hP
    let act : Ext P →* Equiv.Perm (Cos χ K × ℕ) := HNNExtension.lift (actH χ K) τ hτ1
    have hactH : ∀ h, act (inH P h) = actH χ K h := fun h ↦ HNNExtension.lift_of ..
    have hactt : act HNNExtension.t = τ := HNNExtension.lift_t ..
    have hlev : ∀ g : Ext P, ∀ w, lev χ K (act g w).1 = chi χ P g * lev χ K w.1 := fun g ↦ by
      induction g using HNNExtension.induction_on with
      | of a =>
        intro w
        have e1 : act (HNNExtension.of a) = actH χ K a := hactH a
        have e2 : chi χ P (HNNExtension.of a) = χ a := chi_inH χ P a
        rw [e1, e2]
        exact lev_smul χ K a w.1
      | t =>
        intro w
        rw [hactt, chi_t, hτ2]
      | mul a b ha hb =>
        intro w
        rw [map_mul, map_mul, Equiv.Perm.mul_apply, ha, hb, mul_assoc]
      | inv a ha =>
        intro w
        have e := ha (act a⁻¹ w)
        rw [map_inv, perm_apply_inv] at e
        rw [map_inv, map_inv, e, inv_mul_cancel_left]
    let R : Subgroup (Ext P) :=
      { carrier := {g | ∀ w : Cos χ K × ℕ, lev χ K w.1 = 1 → chi χ P g = 1 ∧ act g w = w}
        one_mem' := fun w _ ↦ ⟨map_one _, by rw [map_one, Equiv.Perm.one_apply]⟩
        mul_mem' := fun {a b} ha hb w hw ↦ ⟨by
          rw [map_mul, (ha w hw).1, (hb w hw).1, one_mul], by
          rw [map_mul, Equiv.Perm.mul_apply, (hb w hw).2, (ha w hw).2]⟩
        inv_mem' := fun {a} ha w hw ↦ ⟨by rw [map_inv, (ha w hw).1, inv_one], by
          rw [map_inv, Equiv.Perm.inv_eq_iff_eq, (ha w hw).2]⟩ }
    have hR : dead (chi χ P) (K.map (inH P)) ≤ R := by
      refine dead_induction ?_ fun n d hn hd ↦ ?_
      · rintro _ ⟨k, hk, rfl⟩
        change ∀ w : Cos χ K × ℕ, lev χ K w.1 = 1 →
          chi χ P (inH P k) = 1 ∧ act (inH P k) w = w
        rintro ⟨c, m⟩ hw
        refine ⟨(chi_inH χ P k).trans (MonoidHom.mem_ker.1 (hK hk)), ?_⟩
        rw [hactH]
        refine Prod.ext ?_ rfl
        revert hw
        refine Quotient.inductionOn' c fun g hg ↦ ?_
        have hg' : χ g = 1 := hg
        change (QuotientGroup.mk (k * g) : Cos χ K) = QuotientGroup.mk g
        refine QuotientGroup.eq.2 ?_
        have h1 := conj_mem_dead (inv_mem (le_dead hK hk)) (n := g⁻¹) (by
          rw [map_inv, hg', inv_one])
        have e : (k * g)⁻¹ * g = g⁻¹ * k⁻¹ * g⁻¹⁻¹ := by group
        rwa [e]
      · have hd' : ∀ w : Cos χ K × ℕ, lev χ K w.1 = 1 → chi χ P d = 1 ∧ act d w = w := hd
        change ∀ w : Cos χ K × ℕ, lev χ K w.1 = 1 →
          chi χ P (n * d * n⁻¹) = 1 ∧ act (n * d * n⁻¹) w = w
        intro w hw
        have h0 : lev χ K (act n⁻¹ w).1 = 1 := by
          rw [hlev, map_inv, hn, inv_one, one_mul, hw]
        refine ⟨?_, ?_⟩
        · rw [map_mul, map_mul, map_inv, hn, (hd' w hw).1, one_mul, one_mul, inv_one]
        · rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, (hd' _ h0).2, map_inv,
            perm_apply_inv]
    intro hh
    have h1 := (hR hh : ∀ w : Cos χ K × ℕ, lev χ K w.1 = 1 →
      chi χ P (inH P h) = 1 ∧ act (inH P h) w = w) (QuotientGroup.mk 1, 0) (map_one χ)
    have h2 := h1.2
    rw [hactH] at h2
    have h3 : (QuotientGroup.mk (h * 1) : Cos χ K) = QuotientGroup.mk 1 := congrArg Prod.fst h2
    have h4 := inv_mem (QuotientGroup.eq.1 h3)
    rwa [mul_one, mul_one, inv_inv] at h4
  · exact fun hh ↦ map_dead_le (inH P) (chi_inH χ P) hK hh

/-- The conjugate of `H` by an element of the new group meets what dies in a copy of what dies in
`H`. -/
theorem conj_inH_mem_dead_iff [Countable H] (hK : K ≤ χ.ker)
    (hχ : ∃ s, χ s = Multiplicative.ofAdd 1)
    (hP : ∀ g : H, ∀ p ∈ P, g * p * g⁻¹ ∈ dead χ K → p = 1) (g : Ext P) (k : H)
    (hk : χ k = chi χ P g) (h : H) :
    g * inH P h * g⁻¹ ∈ dead (chi χ P) (K.map (inH P)) ↔ k * h * k⁻¹ ∈ dead χ K := by
  rw [← inH_mem_dead_iff hK hχ hP, map_mul, map_mul, map_inv]
  have hn : chi χ P (g * (inH P k)⁻¹) = 1 := by
    rw [map_mul, map_inv, chi_inH, hk, mul_inv_cancel]
  constructor
  · intro hh
    have h1 := conj_mem_dead hh (n := (g * (inH P k)⁻¹)⁻¹) (by rw [map_inv, hn, inv_one])
    have e : (g * (inH P k)⁻¹)⁻¹ * (g * inH P h * g⁻¹) * (g * (inH P k)⁻¹)⁻¹⁻¹ =
        inH P k * inH P h * (inH P k)⁻¹ := by group
    rwa [e] at h1
  · intro hh
    have h1 := conj_mem_dead hh hn
    have e : g * (inH P k)⁻¹ * (inH P k * inH P h * (inH P k)⁻¹) * (g * (inH P k)⁻¹)⁻¹ =
        g * inH P h * g⁻¹ := by group
    rwa [e] at h1

theorem exists_height (hχ : ∃ s, χ s = Multiplicative.ofAdd 1) (n : Multiplicative ℤ) :
    ∃ k, χ k = n := by
  obtain ⟨s, hs⟩ := hχ
  exact ⟨s ^ Multiplicative.toAdd n, by
    rw [map_zpow, hs, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩

/-- What dies in the new group is acyclic. -/
theorem acyclic_dead_ext [Countable H] (hK : K ≤ χ.ker) (hp : ⁅K, K⁆ = K)
    (hχ : ∃ s, χ s = Multiplicative.ofAdd 1)
    (hP : ∀ g : H, ∀ p ∈ P, g * p * g⁻¹ ∈ dead χ K → p = 1) (hd : IsAcyclicGroup (dead χ K)) :
    IsAcyclicGroup (dead (chi χ P) (K.map (inH P))) := by
  have hK' : K.map (inH P) ≤ (chi χ P).ker := by
    rintro _ ⟨k, hk, rfl⟩
    exact MonoidHom.mem_ker.2 ((chi_inH χ P k).trans (MonoidHom.mem_ker.1 (hK hk)))
  have hp' : ⁅K.map (inH P), K.map (inH P)⁆ = K.map (inH P) := by
    rw [← Subgroup.map_commutator, hp]
  refine isZero_of_hnn_of_perfect (MulEquiv.refl P) _
    (commutator_eq_top (commutator_dead hK' hp')) (fun g n ↦ ?_) fun g n ↦ ?_
  · obtain ⟨k, hk⟩ := exists_height hχ (chi χ P g)
    have h1 := conj_inH_mem_dead_iff hK hχ hP g k hk
    let e : dead χ K ≃* trace (HNNExtension.of : H →* Ext P) (dead (chi χ P) (K.map (inH P))) g :=
      { toFun := fun d ↦ ⟨k⁻¹ * d * k, (h1 _).2 (by
          have e : k * (k⁻¹ * d * k) * k⁻¹ = (d : H) := by group
          rw [e]
          exact d.2)⟩
        invFun := fun h ↦ ⟨k * h * k⁻¹, (h1 _).1 h.2⟩
        left_inv := fun d ↦ Subtype.ext (by
          change k * (k⁻¹ * d * k) * k⁻¹ = (d : H)
          group)
        right_inv := fun h ↦ Subtype.ext (by
          change k⁻¹ * (k * h * k⁻¹) * k = (h : H)
          group)
        map_mul' := fun a b ↦ Subtype.ext (by
          change k⁻¹ * (a * b) * k = k⁻¹ * a * k * (k⁻¹ * b * k)
          group) }
    exact isZero_of_mulEquiv e (n + 1) (hd n)
  · obtain ⟨k, hk⟩ := exists_height hχ (chi χ P g)
    have h1 : ∀ p : P, p ∈ trace (ofA (MulEquiv.refl P)) (dead (chi χ P) (K.map (inH P))) g →
        p = 1 := fun p hp ↦
      Subtype.ext (hP k p p.2 ((conj_inH_mem_dead_iff hK hχ hP g k hk p).1 hp))
    haveI : Subsingleton (trace (ofA (MulEquiv.refl P)) (dead (chi χ P) (K.map (inH P))) g) :=
      ⟨fun a b ↦ Subtype.ext ((h1 a a.2).trans (h1 b b.2).symm)⟩
    exact isZero_groupHomology_succ_of_subsingleton _ n

/-- **A row stays a row when a letter is added that commutes with `P`.** -/
theorem isRow_ext [Countable H] {A : Subgroup H} (h : IsRow χ A)
    (hP : ∀ g : H, ∀ p ∈ P, g * p * g⁻¹ ∈ dead χ ⁅A, A⁆ → p = 1) :
    IsRow (chi χ P) (A.map (inH P)) := by
  have hA : (⁅A, A⁆ : Subgroup H) ≤ A := Subgroup.commutator_le.2 fun a ha b hb ↦ by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  have hK : (⁅A, A⁆ : Subgroup H) ≤ χ.ker := hA.trans h.le
  have hinj := inH_injective P
  obtain ⟨h1, h2, h3, ⟨c, hc, hc1⟩, h5, h6, h7⟩ := (isRow_iff A).1 h
  rw [isRow_iff, ← Subgroup.map_commutator]
  refine ⟨?_, ⟨HNNExtension.t, chi_t χ P⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact MonoidHom.mem_ker.2 ((chi_inH χ P a).trans (MonoidHom.mem_ker.1 (h1 ha)))
  · exact acyclic_of_mulEquiv ((⁅A, A⁆ : Subgroup H).equivMapOfInjective _ hinj) h3
  · let i := A.equivMapOfInjective (inH P) hinj
    refine ⟨c.comp i.symm.toMonoidHom, hc.comp i.symm.surjective, fun a ↦ ?_⟩
    obtain ⟨b, rfl⟩ := i.surjective a
    change c (i.symm (i b)) = 1 ↔ inH P b ∈ (⁅A, A⁆ : Subgroup H).map (inH P)
    rw [MulEquiv.symm_apply_apply, hc1, Subgroup.mem_map_iff_mem hinj]
  · exact acyclic_dead_ext hK (commutator_self_eq h3) h2 hP h5
  · rintro _ ⟨a, ha, rfl⟩ hd
    exact ⟨a, h6 a ha ((inH_mem_dead_iff hK h2 hP a).1 hd), rfl⟩
  · rintro g hg _ ⟨a, ha, rfl⟩
    obtain ⟨s, hs⟩ := h2
    exact (conj_inH_mem_dead_iff hK ⟨s, hs⟩ hP g s (hs.trans hg.symm) a).2 (h7 s hs a ha)

end Step

end

end AsphericalHopfQuestion.Aspherical.RowStep
