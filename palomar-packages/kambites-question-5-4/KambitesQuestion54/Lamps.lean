/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.Algebra.Group.PUnit
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Lamps on a group

Let `Q` be a group and `R` a natural number. An element of `Lamplighter Q R` is a pair of a configuration, that is
a function `lamp : Q → ℤ/R` with finite support, and an element `pos` of `Q`. The group `Q` moves the
configurations by left multiplication of the places, and `Lamplighter Q R` is the semidirect product, the
restricted wreath product of `ℤ/R` and `Q`.

* It is finitely generated if `Q` is (`Lamplighter.fg`).
* It is residually finite if `Q` is and `R` is not zero (`Lamplighter.residuallyFinite`).
* The configurations that are supported in a set `Y` of places form a subgroup `lampsOn Y`. Every finite subset of
  it lies in a finite subgroup of it (`lampsOn_locallyFinite`).
* If `P` is a submonoid of `Q`, then the elements of `P` conjugate `lampsOn P` into itself. So `P` acts on the
  cosets of this subgroup by `p • g Γ = g p⁻¹ Γ`, and this action commutes with the one of the group.
-/

@[expose] public section

set_option autoImplicit false

namespace KambitesQuestion54

/-- Finitely many nontrivial elements of a residually finite group stay nontrivial in one finite quotient. -/
theorem exists_finite_quotient_avoiding {H : Type} [Group H] [Group.ResiduallyFinite H]
    (E : Finset H) (hE : ∀ x ∈ E, x ≠ 1) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (π : H →* Q), ∀ x ∈ E, π x ≠ 1 := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨PUnit, inferInstance, inferInstance, 1, by simp⟩
  | insert x E _ ih =>
      obtain ⟨Q, _, _, π, hπ⟩ := ih fun y hy => hE y (Finset.mem_insert_of_mem hy)
      obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem x
        (hE x (Finset.mem_insert_self x E))
      have := N.isNormal'
      have := N.isFiniteIndex'
      refine ⟨Q × (H ⧸ N.toSubgroup), inferInstance, inferInstance,
        π.prod (QuotientGroup.mk' N.toSubgroup), fun y hy hone => ?_⟩
      rcases Finset.mem_insert.mp hy with hyx | hyE
      · rw [hyx] at hone
        exact hN ((QuotientGroup.eq_one_iff x).mp (congrArg Prod.snd hone))
      · exact hπ y hyE (congrArg Prod.fst hone)

/-- The restricted wreath product of `ℤ/R` and `Q`: a configuration of lamps and a position. -/
@[ext]
structure Lamplighter (Q : Type) (R : ℕ) where
  /-- The configuration. -/
  lamp : Q →₀ ZMod R
  /-- The position. -/
  pos : Q

namespace Lamplighter

variable {Q : Type} [Group Q] {R : ℕ}

/-- Moving a configuration by left multiplication of the places. -/
noncomputable def move (q : Q) (f : Q →₀ ZMod R) : Q →₀ ZMod R :=
  Finsupp.mapDomain (fun x => q * x) f

theorem move_one (f : Q →₀ ZMod R) : move 1 f = f := by
  have h : (fun x : Q => 1 * x) = id := funext fun x => one_mul x
  unfold move
  rw [h, Finsupp.mapDomain_id]

theorem move_mul (p q : Q) (f : Q →₀ ZMod R) : move (p * q) f = move p (move q f) := by
  have h : (fun x : Q => p * q * x) = (fun x => p * x) ∘ fun x => q * x := funext fun x => mul_assoc p q x
  unfold move
  rw [h, Finsupp.mapDomain_comp]

theorem move_zero (q : Q) : move q (0 : Q →₀ ZMod R) = 0 :=
  Finsupp.mapDomain_zero

theorem move_add (q : Q) (f g : Q →₀ ZMod R) : move q (f + g) = move q f + move q g :=
  Finsupp.mapDomain_add

theorem move_single (q x : Q) (c : ZMod R) : move q (Finsupp.single x c) = Finsupp.single (q * x) c :=
  Finsupp.mapDomain_single

theorem move_apply (q : Q) (f : Q →₀ ZMod R) (y : Q) : move q f y = f (q⁻¹ * y) := by
  have h : Finsupp.mapDomain (fun x => q * x) f (q * (q⁻¹ * y)) = f (q⁻¹ * y) :=
    Finsupp.mapDomain_apply_of_injective (mul_right_injective q) f (q⁻¹ * y)
  rw [mul_inv_cancel_left] at h
  exact h

noncomputable instance : Mul (Lamplighter Q R) :=
  ⟨fun v w => ⟨v.lamp + move v.pos w.lamp, v.pos * w.pos⟩⟩

noncomputable instance : One (Lamplighter Q R) :=
  ⟨⟨0, 1⟩⟩

noncomputable instance : Inv (Lamplighter Q R) :=
  ⟨fun v => ⟨-move v.pos⁻¹ v.lamp, v.pos⁻¹⟩⟩

noncomputable instance : Group (Lamplighter Q R) where
  mul_assoc := by
    intro u v w
    refine Lamplighter.ext ?_ ?_
    · show u.lamp + move u.pos v.lamp + move (u.pos * v.pos) w.lamp =
        u.lamp + move u.pos (v.lamp + move v.pos w.lamp)
      rw [move_add, move_mul, add_assoc]
    · exact mul_assoc u.pos v.pos w.pos
  one_mul := by
    intro u
    refine Lamplighter.ext ?_ ?_
    · show 0 + move 1 u.lamp = u.lamp
      rw [move_one, zero_add]
    · exact one_mul u.pos
  mul_one := by
    intro u
    refine Lamplighter.ext ?_ ?_
    · show u.lamp + move u.pos 0 = u.lamp
      rw [move_zero, add_zero]
    · exact mul_one u.pos
  inv_mul_cancel := by
    intro u
    refine Lamplighter.ext ?_ ?_
    · show -move u.pos⁻¹ u.lamp + move u.pos⁻¹ u.lamp = 0
      exact neg_add_cancel _
    · exact inv_mul_cancel u.pos

/-- The elements of `Q`, with all lamps off. -/
noncomputable def base : Q →* Lamplighter Q R where
  toFun q := ⟨0, q⟩
  map_one' := rfl
  map_mul' p q := by
    refine Lamplighter.ext ?_ rfl
    show (0 : Q →₀ ZMod R) = 0 + move p 0
    rw [move_zero, add_zero]

/-- The configurations, at the position `1`. -/
def lampOf (f : Q →₀ ZMod R) : Lamplighter Q R :=
  ⟨f, 1⟩

theorem lampOf_add (f g : Q →₀ ZMod R) : lampOf (f + g) = lampOf f * lampOf g := by
  refine Lamplighter.ext ?_ ?_
  · show f + g = f + move 1 g
    rw [move_one]
  · exact (mul_one (1 : Q)).symm

theorem lampOf_mul_base (f : Q →₀ ZMod R) (q : Q) :
    lampOf f * (base q : Lamplighter Q R) = Lamplighter.mk f q := by
  refine Lamplighter.ext ?_ ?_
  · show f + move 1 0 = f
    rw [move_zero, add_zero]
  · exact one_mul q

/-- An element of `Q` moves a configuration. -/
theorem base_mul_lampOf (q : Q) (f : Q →₀ ZMod R) :
    (base q : Lamplighter Q R) * lampOf f = lampOf (move q f) * (base q : Lamplighter Q R) := by
  refine Lamplighter.ext ?_ ?_
  · show 0 + move q f = move q f + move 1 0
    rw [zero_add, move_zero, add_zero]
  · exact (mul_one q).trans (one_mul q).symm

/-- An element of `Q` moves the place of a lamp. -/
theorem base_mul_lampOf_single (q x : Q) (c : ZMod R) :
    (base q : Lamplighter Q R) * lampOf (Finsupp.single x c) =
      lampOf (Finsupp.single (q * x) c) * (base q : Lamplighter Q R) := by
  rw [base_mul_lampOf, move_single]

/-- **Finite generation.** -/
theorem fg [NeZero R] (hQ : Group.FG Q) : Group.FG (Lamplighter Q R) := by
  classical
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.mp hQ
  obtain ⟨T, hT⟩ : ∃ T : Set (Lamplighter Q R), T = (fun q => (base q : Lamplighter Q R)) '' S ∪
      Set.range fun c : ZMod R => lampOf (Finsupp.single (1 : Q) c) := ⟨_, rfl⟩
  have hTf : T.Finite := by
    rw [hT]
    exact (hSf.image _).union (Set.finite_range _)
  have hbase : ∀ q : Q, (base q : Lamplighter Q R) ∈ Subgroup.closure T := by
    intro q
    have hle : Subgroup.closure S ≤ (Subgroup.closure T).comap (base : Q →* Lamplighter Q R) := by
      refine (Subgroup.closure_le _).mpr fun s hs => ?_
      refine Subgroup.mem_comap.mpr (Subgroup.subset_closure ?_)
      rw [hT]
      exact Or.inl ⟨s, hs, rfl⟩
    have hq : q ∈ Subgroup.closure S := by
      rw [hS]
      exact Subgroup.mem_top q
    exact Subgroup.mem_comap.mp (hle hq)
  have hone : ∀ c : ZMod R, lampOf (Finsupp.single (1 : Q) c) ∈ Subgroup.closure T := by
    intro c
    refine Subgroup.subset_closure ?_
    rw [hT]
    exact Or.inr ⟨c, rfl⟩
  have hsingle : ∀ (x : Q) (c : ZMod R), lampOf (Finsupp.single x c) ∈ Subgroup.closure T := by
    intro x c
    have h := base_mul_lampOf_single x 1 c
    have h1 : x * 1 = x := mul_one x
    rw [h1] at h
    rw [eq_mul_inv_of_mul_eq h.symm]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hbase x) (hone c)) (Subgroup.inv_mem _ (hbase x))
  have hlamp : ∀ f : Q →₀ ZMod R, lampOf f ∈ Subgroup.closure T := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => exact Subgroup.one_mem _
    | add f g hf hg =>
        rw [lampOf_add]
        exact Subgroup.mul_mem _ hf hg
    | single x c => exact hsingle x c
  refine Group.fg_iff.mpr ⟨T, (Subgroup.eq_top_iff' _).mpr fun w => ?_, hTf⟩
  obtain ⟨f, q⟩ := w
  rw [← lampOf_mul_base]
  exact Subgroup.mul_mem _ (hlamp f) (hbase q)

/-- A homomorphism of the groups of places moves the lamps along, and adds them up where places come together. -/
noncomputable def push {Q' : Type} [Group Q'] (π : Q →* Q') : Lamplighter Q R →* Lamplighter Q' R where
  toFun v := ⟨Finsupp.mapDomain π v.lamp, π v.pos⟩
  map_one' := by
    refine Lamplighter.ext ?_ (map_one π)
    show Finsupp.mapDomain π (0 : Q →₀ ZMod R) = 0
    exact Finsupp.mapDomain_zero
  map_mul' := by
    intro v w
    refine Lamplighter.ext ?_ (map_mul π v.pos w.pos)
    have h : Finsupp.mapDomain π (move v.pos w.lamp) =
        move (π v.pos) (Finsupp.mapDomain π w.lamp) := by
      unfold move
      rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      exact congrArg (fun a : Q → Q' => Finsupp.mapDomain a w.lamp)
        (funext fun x => map_mul π v.pos x)
    show Finsupp.mapDomain π (v.lamp + move v.pos w.lamp) =
      Finsupp.mapDomain π v.lamp + move (π v.pos) (Finsupp.mapDomain π w.lamp)
    rw [Finsupp.mapDomain_add, h]

omit [Group Q] in
/-- Finitely many lamps on finitely many places give a finite group. -/
theorem finite_of_finite [NeZero R] [Finite Q] : Finite (Lamplighter Q R) := by
  refine Finite.of_injective
    (fun v : Lamplighter Q R => ((fun x => v.lamp x : Q → ZMod R), v.pos)) fun v w h => ?_
  exact Lamplighter.ext (Finsupp.ext fun x => congrFun (congrArg Prod.fst h) x) (congrArg Prod.snd h)

/-- **Residual finiteness.** -/
theorem residuallyFinite [NeZero R] [Group.ResiduallyFinite Q] :
    Group.ResiduallyFinite (Lamplighter Q R) := by
  classical
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro w hw
  by_cases hr : w.pos = 1
  · have hl : ∃ x, w.lamp x ≠ 0 := by
      by_contra hcon
      refine hw (Lamplighter.ext (Finsupp.ext fun x => ?_) hr)
      exact not_not.mp fun hx => hcon ⟨x, hx⟩
    obtain ⟨x, hx⟩ := hl
    -- a finite quotient that keeps the places of the lamps of `w` apart
    obtain ⟨Q', _, _, π, hπ⟩ := exists_finite_quotient_avoiding
      (((w.lamp.support ×ˢ w.lamp.support).image fun q => q.1⁻¹ * q.2).erase 1)
      fun y hy => (Finset.mem_erase.mp hy).1
    refine ⟨Lamplighter Q' R, inferInstance, finite_of_finite, push π, fun hone => hx ?_⟩
    have hinj : Set.InjOn π (w.lamp.support : Set Q) := by
      intro a ha b hb hab
      by_contra hne
      refine hπ (a⁻¹ * b) (Finset.mem_erase.mpr ⟨fun h1 => hne (inv_mul_eq_one.mp h1), ?_⟩) ?_
      · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
          ⟨Finset.mem_coe.mp ha, Finset.mem_coe.mp hb⟩, rfl⟩
      · rw [map_mul, map_inv, hab, inv_mul_cancel]
    have hval : Finsupp.mapDomain π w.lamp (π x) = w.lamp x :=
      Finsupp.mapDomain_apply' (w.lamp.support : Set Q) w.lamp (fun _ h => h) hinj
        (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hx))
    have hzero : Finsupp.mapDomain π w.lamp (π x) = 0 := by
      have h := congrArg (fun v : Lamplighter Q' R => v.lamp (π x)) hone
      exact h
    exact hval.symm.trans hzero
  · obtain ⟨Q', _, _, π, hπ⟩ := exists_finite_quotient_avoiding {w.pos} fun y hy => by
      rw [Finset.mem_singleton.mp hy]
      exact hr
    refine ⟨Lamplighter Q' R, inferInstance, finite_of_finite, push π, fun hone => ?_⟩
    have h : π w.pos = 1 := by
      have h1 := congrArg Lamplighter.pos hone
      exact h1
    exact hπ w.pos (Finset.mem_singleton_self _) h

end Lamplighter

open Lamplighter

section LampsOn

variable {Q : Type} [Group Q] {R : ℕ}

/-- The configurations with support in `Y`, at the position `1`. -/
noncomputable def lampsOn (R : ℕ) (Y : Set Q) : Subgroup (Lamplighter Q R) where
  carrier := {w | w.pos = 1 ∧ ∀ y, y ∉ Y → w.lamp y = 0}
  one_mem' := ⟨rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro ⟨f, p⟩ ⟨g, q⟩ ⟨hp, hf⟩ ⟨hq, hg⟩
    have hp' : p = 1 := hp
    have hq' : q = 1 := hq
    subst hp' hq'
    refine ⟨mul_one 1, fun y hy => ?_⟩
    show (f + move 1 g) y = 0
    rw [move_one]
    have h : f y + g y = 0 := by
      have h1 : f y = 0 := hf y hy
      have h2 : g y = 0 := hg y hy
      rw [h1, h2, add_zero]
    exact h
  inv_mem' := by
    rintro ⟨f, p⟩ ⟨hp, hf⟩
    have hp' : p = 1 := hp
    subst hp'
    refine ⟨inv_one, fun y hy => ?_⟩
    show (-move (1 : Q)⁻¹ f) y = 0
    rw [inv_one, move_one]
    have h : -(f y) = 0 := by
      have h1 : f y = 0 := hf y hy
      rw [h1, neg_zero]
    exact h

theorem mem_lampsOn {Y : Set Q} {w : Lamplighter Q R} :
    w ∈ lampsOn R Y ↔ w.pos = 1 ∧ ∀ y, y ∉ Y → w.lamp y = 0 :=
  Iff.rfl

/-- A single lamp lies in the subgroup if its place does, or if it is off. -/
theorem lampOf_single_mem_iff {Y : Set Q} {x : Q} {c : ZMod R} :
    lampOf (Finsupp.single x c) ∈ lampsOn R Y ↔ x ∈ Y ∨ c = 0 := by
  constructor
  · intro h
    by_cases hx : x ∈ Y
    · exact Or.inl hx
    · have h1 : (Finsupp.single x c : Q →₀ ZMod R) x = 0 := (mem_lampsOn.mp h).2 x hx
      rw [Finsupp.single_eq_same] at h1
      exact Or.inr h1
  · intro h
    refine mem_lampsOn.mpr ⟨rfl, fun y hy => ?_⟩
    show (Finsupp.single x c : Q →₀ ZMod R) y = 0
    rcases h with h | h
    · exact Finsupp.single_eq_of_ne fun hyx => hy (by rw [hyx]; exact h)
    · have h1 : (Finsupp.single x c : Q →₀ ZMod R) = 0 := by rw [h, Finsupp.single_zero]
      exact congrArg (fun f : Q →₀ ZMod R => f y) h1

theorem lampsOn_finite [NeZero R] (E : Finset Q) : Finite ↥(lampsOn R (E : Set Q)) := by
  refine Finite.of_injective (fun (w : ↥(lampsOn R (E : Set Q))) (x : ↥E) => w.1.lamp x.1) ?_
  rintro ⟨v, hv⟩ ⟨w, hw⟩ h
  refine Subtype.ext (Lamplighter.ext (Finsupp.ext fun x => ?_)
    ((mem_lampsOn.mp hv).1.trans (mem_lampsOn.mp hw).1.symm))
  by_cases hx : x ∈ E
  · exact congrFun h ⟨x, hx⟩
  · have hx' : x ∉ (E : Set Q) := fun h1 => hx (Finset.mem_coe.mp h1)
    exact ((mem_lampsOn.mp hv).2 x hx').trans ((mem_lampsOn.mp hw).2 x hx').symm

/-- A finite subset of the group `lampsOn Y` lies in a finite subgroup of it. -/
theorem lampsOn_locallyFinite [NeZero R] (Y : Set Q) (F : Finset (Lamplighter Q R))
    (hF : ∀ w ∈ F, w ∈ lampsOn R Y) :
    ∃ Γ₀ : Subgroup (Lamplighter Q R), Finite ↥Γ₀ ∧ Γ₀ ≤ lampsOn R Y ∧ ∀ w ∈ F, w ∈ Γ₀ := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : Finset Q, ∀ y, y ∈ E ↔ ∃ w ∈ F, w.lamp y ≠ 0 :=
    ⟨F.biUnion fun w => w.lamp.support, fun y => by
      rw [Finset.mem_biUnion]
      exact exists_congr fun w => and_congr_right fun _ => Finsupp.mem_support_iff⟩
  refine ⟨lampsOn R (E : Set Q), lampsOn_finite E, fun w hw => ?_, fun w hw => ?_⟩
  · refine mem_lampsOn.mpr ⟨(mem_lampsOn.mp hw).1, fun y hy => (mem_lampsOn.mp hw).2 y fun hyE => ?_⟩
    obtain ⟨v, hv, hvy⟩ := (hE y).mp (Finset.mem_coe.mp hyE)
    exact hvy ((mem_lampsOn.mp (hF v hv)).2 y hy)
  · refine mem_lampsOn.mpr ⟨(mem_lampsOn.mp (hF w hw)).1, fun y hy => ?_⟩
    by_contra hne
    exact hy (Finset.mem_coe.mpr ((hE y).mpr ⟨w, hw, hne⟩))

/-- Elements of a submonoid `P` conjugate the lamps on `P` into themselves. -/
theorem conj_mem_lampsOn {P : Submonoid Q} {p : Q} (hp : p ∈ P) {w : Lamplighter Q R}
    (hw : w ∈ lampsOn R (P : Set Q)) :
    (base p : Lamplighter Q R) * w * (base p : Lamplighter Q R)⁻¹ ∈ lampsOn R (P : Set Q) := by
  obtain ⟨f, q⟩ := w
  obtain ⟨hq, hf⟩ := mem_lampsOn.mp hw
  have hq' : q = 1 := hq
  subst hq'
  have hcalc : (base p : Lamplighter Q R) * Lamplighter.mk f 1 * (base p : Lamplighter Q R)⁻¹ =
      Lamplighter.mk (move p f) 1 :=
    mul_inv_eq_of_eq_mul (base_mul_lampOf p f)
  rw [hcalc]
  refine mem_lampsOn.mpr ⟨rfl, fun y hy => ?_⟩
  show move p f y = 0
  rw [move_apply]
  refine hf _ fun hmem => hy ?_
  have h := P.mul_mem hp hmem
  rwa [mul_inv_cancel_left] at h

/-- The cosets of the lamps on `P`. -/
abbrev Cosets (R : ℕ) (P : Submonoid Q) : Type :=
  Lamplighter Q R ⧸ lampsOn R (P : Set Q)

theorem shift_aux {P : Submonoid Q} (p : ↥P) {g h : Lamplighter Q R}
    (hgh : g⁻¹ * h ∈ lampsOn R (P : Set Q)) :
    (g * (base (p : Q) : Lamplighter Q R)⁻¹)⁻¹ * (h * (base (p : Q) : Lamplighter Q R)⁻¹) ∈
      lampsOn R (P : Set Q) := by
  have hcalc : (g * (base (p : Q) : Lamplighter Q R)⁻¹)⁻¹ * (h * (base (p : Q) : Lamplighter Q R)⁻¹) =
      (base (p : Q) : Lamplighter Q R) * (g⁻¹ * h) * (base (p : Q) : Lamplighter Q R)⁻¹ := by
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  rw [hcalc]
  exact conj_mem_lampsOn p.2 hgh

/-- Right multiplication of the cosets by the inverse of an element of `P`. -/
noncomputable def shift (P : Submonoid Q) (p : ↥P) : Cosets R P → Cosets R P :=
  Quotient.map' (fun g : Lamplighter Q R => g * (base (p : Q) : Lamplighter Q R)⁻¹) fun _ _ hgh =>
    QuotientGroup.leftRel_apply.mpr (shift_aux p (QuotientGroup.leftRel_apply.mp hgh))

theorem shift_mk (P : Submonoid Q) (p : ↥P) (g : Lamplighter Q R) :
    shift P p (QuotientGroup.mk g : Cosets R P) =
      QuotientGroup.mk (g * (base (p : Q) : Lamplighter Q R)⁻¹) :=
  rfl

noncomputable instance cosetsMulAction (P : Submonoid Q) : MulAction ↥P (Cosets R P) where
  smul := shift P
  one_smul := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    show shift P 1 (QuotientGroup.mk g : Cosets R P) = QuotientGroup.mk g
    rw [shift_mk, Submonoid.coe_one, map_one, inv_one, mul_one]
  mul_smul := by
    intro p q x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    show shift P (p * q) (QuotientGroup.mk g : Cosets R P) =
      shift P p (shift P q (QuotientGroup.mk g : Cosets R P))
    rw [shift_mk, shift_mk, shift_mk, Submonoid.coe_mul, map_mul, mul_inv_rev, mul_assoc]

theorem smul_mk (P : Submonoid Q) (p : ↥P) (g : Lamplighter Q R) :
    p • (QuotientGroup.mk g : Cosets R P) =
      QuotientGroup.mk (g * (base (p : Q) : Lamplighter Q R)⁻¹) :=
  rfl

instance cosetsSMulCommClass (P : Submonoid Q) :
    SMulCommClass (Lamplighter Q R) ↥P (Cosets R P) where
  smul_comm := by
    intro w p x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    show (QuotientGroup.mk (w * (g * (base (p : Q) : Lamplighter Q R)⁻¹)) : Cosets R P) =
      QuotientGroup.mk (w * g * (base (p : Q) : Lamplighter Q R)⁻¹)
    rw [mul_assoc]

/-- The group is transitive on the cosets. -/
theorem exists_smul_eq (P : Submonoid Q) (x : Cosets R P) :
    ∃ g : Lamplighter Q R, g • (QuotientGroup.mk 1 : Cosets R P) = x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨g, ?_⟩
  show (QuotientGroup.mk (g * 1) : Cosets R P) = QuotientGroup.mk g
  rw [mul_one]

end LampsOn

end KambitesQuestion54
