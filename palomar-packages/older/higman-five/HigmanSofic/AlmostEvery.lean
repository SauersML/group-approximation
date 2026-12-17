/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic

/-!
# Statements that hold for almost every point of a sequence of finite sets

`AE P` says that the proportion of points of `X n` at which `P` fails tends to
zero. The rules needed later are: finitely many such statements hold together,
and they can be pulled back along maps all of whose fibres have the same size.
Such maps are recognized here by the property `Lifts`: every permutation of the
target lifts to a permutation of the source.
-/

@[expose] public section

set_option autoImplicit false

open Filter

namespace HigmanSofic

/-- `P` holds at almost every point: for every `N`, for all large `n`, the
points of `X n` at which `P` fails are at most one `N`-th of all points. -/
def AE {X : ℕ → Type} (P : ∀ n, X n → Prop) : Prop :=
  ∀ N : ℕ, ∀ᶠ n in atTop, N * Nat.card {x : X n // ¬ P n x} ≤ Nat.card (X n)

section AE

variable {X Y : ℕ → Type}

theorem AE.mono [∀ n, Finite (X n)] {P Q : ∀ n, X n → Prop} (hP : AE P)
    (h : ∀ᶠ n in atTop, ∀ x, P n x → Q n x) : AE Q := by
  intro N
  filter_upwards [hP N, h] with n hn hPQ
  refine le_trans (Nat.mul_le_mul_left N ?_) hn
  exact Nat.card_le_card_of_injective
    (fun x : {x : X n // ¬ Q n x} =>
      (⟨x.1, fun hx => x.2 (hPQ x.1 hx)⟩ : {x : X n // ¬ P n x}))
    (fun a b hab => by
      have h1 := congrArg (fun y : {x : X n // ¬ P n x} => y.1) hab
      exact Subtype.ext h1)

theorem AE.mono' [∀ n, Finite (X n)] {P Q : ∀ n, X n → Prop} (hP : AE P)
    (h : ∀ n x, P n x → Q n x) : AE Q :=
  hP.mono (Eventually.of_forall h)

theorem AE.of_eventually {P : ∀ n, X n → Prop} (h : ∀ᶠ n in atTop, ∀ x, P n x) :
    AE P := by
  intro N
  filter_upwards [h] with n hn
  have : IsEmpty {x : X n // ¬ P n x} := ⟨fun x => x.2 (hn x.1)⟩
  simp

theorem AE.and [∀ n, Finite (X n)] {P Q : ∀ n, X n → Prop} (hP : AE P) (hQ : AE Q) :
    AE (fun n x => P n x ∧ Q n x) := by
  classical
  intro N
  filter_upwards [hP (2 * N), hQ (2 * N)] with n hn hn'
  have key : Nat.card {x : X n // ¬ (P n x ∧ Q n x)} ≤
      Nat.card {x : X n // ¬ P n x} + Nat.card {x : X n // ¬ Q n x} := by
    rw [← Nat.card_sum]
    refine Nat.card_le_card_of_injective
      (fun x : {x : X n // ¬ (P n x ∧ Q n x)} =>
        if h : P n x.1 then
          (Sum.inr ⟨x.1, fun hq => x.2 ⟨h, hq⟩⟩ :
            {x : X n // ¬ P n x} ⊕ {x : X n // ¬ Q n x})
        else Sum.inl ⟨x.1, h⟩) ?_
    intro a b hab
    by_cases ha : P n a.1 <;> by_cases hb : P n b.1 <;> simp [ha, hb] at hab
    · exact Subtype.ext hab
    · exact Subtype.ext hab
  calc N * Nat.card {x : X n // ¬ (P n x ∧ Q n x)}
      ≤ N * (Nat.card {x : X n // ¬ P n x} + Nat.card {x : X n // ¬ Q n x}) :=
        Nat.mul_le_mul_left N key
    _ ≤ Nat.card (X n) := by
        have h1 := hn
        have h2 := hn'
        rw [Nat.mul_add]
        have e1 : 2 * N * Nat.card {x : X n // ¬ P n x} =
            2 * (N * Nat.card {x : X n // ¬ P n x}) := by rw [Nat.mul_assoc]
        have e2 : 2 * N * Nat.card {x : X n // ¬ Q n x} =
            2 * (N * Nat.card {x : X n // ¬ Q n x}) := by rw [Nat.mul_assoc]
        rw [e1] at h1
        rw [e2] at h2
        omega

theorem AE.forall_mem_list [∀ n, Finite (X n)] {ι : Type*} (l : List ι)
    {P : ι → ∀ n, X n → Prop} (h : ∀ i ∈ l, AE (P i)) :
    AE (fun n x => ∀ i ∈ l, P i n x) := by
  induction l with
  | nil => exact AE.of_eventually (Eventually.of_forall fun n x i hi => by simp at hi)
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun i hi => h i (by simp [hi])
    refine (h1.and h2).mono' fun n x hx i hi => ?_
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hx.1
    · exact hx.2 i hi

/-- Every permutation of the target lifts to a permutation of the source. Then
all fibres have the same size. -/
def Lifts {S T : Type} (f : S → T) : Prop :=
  ∀ σ : Equiv.Perm T, ∃ e : Equiv.Perm S, ∀ s, f (e s) = σ (f s)

theorem Lifts.comp {S T U : Type} {g : T → U} {f : S → T} (hg : Lifts g) (hf : Lifts f) :
    Lifts (fun s => g (f s)) := by
  intro σ
  obtain ⟨e, he⟩ := hg σ
  obtain ⟨d, hd⟩ := hf e
  refine ⟨d, fun s => ?_⟩
  change g (f (d s)) = σ (g (f s))
  rw [hd, he]

theorem lifts_equiv {S T : Type} (g : S ≃ T) : Lifts (fun s => g s) := by
  intro σ
  exact ⟨(g.trans σ).trans g.symm, fun s => by simp⟩

theorem lifts_fst (S T : Type) : Lifts (fun p : S × T => p.1) := by
  intro σ
  exact ⟨Equiv.prodCongr σ (Equiv.refl T), fun p => rfl⟩

/-- A map along which permutations lift is a product projection up to a
bijection. -/
theorem Lifts.exists_equiv {S T : Type} {f : S → T} (hf : Lifts f) (t₀ : T) :
    ∃ e : S ≃ T × {s : S // f s = t₀}, ∀ s, (e s).1 = f s := by
  classical
  have h : ∀ t : T, Nonempty ({s : S // f s = t} ≃ {s : S // f s = t₀}) := by
    intro t
    obtain ⟨d, hd⟩ := hf (Equiv.swap t t₀)
    refine ⟨d.subtypeEquiv fun s => ?_⟩
    rw [hd]
    constructor
    · rintro rfl
      simp
    · intro h
      exact (Equiv.swap t t₀).injective (h.trans (Equiv.swap_apply_left t t₀).symm)
  have E : ∀ t : T, {s : S // f s = t} ≃ {s : S // f s = t₀} := fun t => Classical.choice (h t)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaEquivProd _ _)), fun s => rfl⟩

theorem AE.comp [∀ n, Finite (X n)] [∀ n, Finite (Y n)] [∀ n, Nonempty (X n)]
    {P : ∀ n, X n → Prop} (hP : AE P)
    {f : ∀ n, Y n → X n} (hf : ∀ n, Lifts (f n)) : AE (fun n y => P n (f n y)) := by
  intro N
  filter_upwards [hP N] with n hn
  obtain ⟨t₀⟩ := (inferInstance : Nonempty (X n))
  obtain ⟨e, he⟩ := (hf n).exists_equiv t₀
  have h1 : Nat.card (Y n) = Nat.card (X n) * Nat.card {y : Y n // f n y = t₀} := by
    rw [Nat.card_congr e, Nat.card_prod]
  have h2 : Nat.card {y : Y n // ¬ P n (f n y)} =
      Nat.card {x : X n // ¬ P n x} * Nat.card {y : Y n // f n y = t₀} := by
    rw [← Nat.card_prod]
    refine Nat.card_congr ((e.subtypeEquiv (q := fun z => ¬ P n z.1) fun y => ?_).trans
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x => ¬ P n x)))
    rw [he]
  rw [h1, h2, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hn

theorem AE.perm [∀ n, Finite (X n)] [∀ n, Nonempty (X n)] {P : ∀ n, X n → Prop}
    (hP : AE P) (g : ∀ n, Equiv.Perm (X n)) : AE (fun n x => P n (g n x)) :=
  hP.comp fun n => lifts_equiv (g n)

end AE

section Equivariant

variable {ι X Y : Type} {φ : FreeGroup ι →* Equiv.Perm X} {ψ : FreeGroup ι →* Equiv.Perm Y}
  {f : X → Y}

/-- A map that commutes with the generators commutes with all words. -/
theorem equivariant (h : ∀ i x, f (φ (FreeGroup.of i) x) = ψ (FreeGroup.of i) (f x))
    (w : FreeGroup ι) (x : X) : f (φ w x) = ψ w (f x) := by
  induction w using FreeGroup.induction_on generalizing x with
  | one => simp
  | of i => exact h i x
  | inv_of i _ =>
    have h1 := h i ((φ (FreeGroup.of i))⁻¹ x)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h1
    rw [map_inv, map_inv, h1, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  | mul v w hv hw =>
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hv, hw]

/-- A map that is unchanged by the generators of a subgroup is unchanged by the
whole subgroup. -/
theorem invariant_closure {T : Type} {g : X → T} {s : Set (FreeGroup ι)}
    (h : ∀ a ∈ s, ∀ x, g (φ a x) = g x) {w : FreeGroup ι} (hw : w ∈ Subgroup.closure s)
    (x : X) : g (φ w x) = g x := by
  induction hw using Subgroup.closure_induction generalizing x with
  | mem a ha => exact h a ha x
  | one => simp
  | mul a b _ _ ha hb => rw [map_mul, Equiv.Perm.mul_apply, ha, hb]
  | inv a _ ha =>
    have h1 := ha ((φ a)⁻¹ x)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h1
    rw [map_inv, h1]

end Equivariant

section Words

variable {ι : Type} {X : ℕ → Type}

/-- The relators in `R` fix almost every point. -/
def Respects (φ : ∀ n, FreeGroup ι →* Equiv.Perm (X n)) (R : Set (FreeGroup ι)) : Prop :=
  ∀ r ∈ R, AE fun n x => φ n r x = x

variable [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]

/-- The words that fix almost every point form a normal subgroup. -/
def fixing (φ : ∀ n, FreeGroup ι →* Equiv.Perm (X n)) : Subgroup (FreeGroup ι) where
  carrier := {w | AE fun n x => φ n w x = x}
  one_mem' := AE.of_eventually (Eventually.of_forall fun n x => by simp)
  mul_mem' := by
    intro a b ha hb
    have ha' : AE fun n x => φ n a x = x := ha
    have hb' : AE fun n x => φ n b x = x := hb
    exact (ha'.and hb').mono' fun n x hx => by
      rw [map_mul, Equiv.Perm.mul_apply, hx.2, hx.1]
  inv_mem' := by
    intro a ha
    have ha' : AE fun n x => φ n a x = x := ha
    exact ha'.mono' fun n x hx => by
      rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hx]

omit [∀ (n : ℕ), Nonempty (X n)] in
theorem mem_fixing {φ : ∀ n, FreeGroup ι →* Equiv.Perm (X n)} {w : FreeGroup ι} :
    w ∈ fixing φ ↔ AE fun n x => φ n w x = x := Iff.rfl

theorem fixing_normal (φ : ∀ n, FreeGroup ι →* Equiv.Perm (X n)) : (fixing φ).Normal := by
  constructor
  intro w hw g
  have hw' : AE fun n x => φ n w x = x := hw
  refine mem_fixing.2 ((hw'.perm fun n => φ n g⁻¹).mono' fun n x hx => ?_)
  rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hx,
    ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]

theorem Respects.of_mk_eq_one {φ : ∀ n, FreeGroup ι →* Equiv.Perm (X n)}
    {R : Set (FreeGroup ι)} (h : Respects φ R) {w : FreeGroup ι}
    (hw : PresentedGroup.mk R w = 1) : AE fun n x => φ n w x = x := by
  have hw' : w ∈ Subgroup.normalClosure R := PresentedGroup.mk_eq_one_iff.1 hw
  have := fixing_normal φ
  exact Subgroup.normalClosure_le_normal (N := fixing φ) (fun r hr => h r hr) hw'

/-- Words that are equal in the presented group act equally almost everywhere. -/
theorem Respects.of_mk_eq {φ : ∀ n, FreeGroup ι →* Equiv.Perm (X n)}
    {R : Set (FreeGroup ι)} (h : Respects φ R) {v w : FreeGroup ι}
    (hvw : PresentedGroup.mk R v = PresentedGroup.mk R w) :
    AE fun n x => φ n v x = φ n w x := by
  have h1 : PresentedGroup.mk R (w⁻¹ * v) = 1 := by
    rw [map_mul, map_inv, hvw, inv_mul_cancel]
  refine (h.of_mk_eq_one h1).mono' fun n x hx => ?_
  rw [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq] at hx
  exact hx

end Words

end HigmanSofic
