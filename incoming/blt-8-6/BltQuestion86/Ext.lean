/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BltQuestion86.Defs

/-!
# The groups `E φ`

For an additive group `I`, additive groups `V`, `M` and a family `φ : I → V →+ V →+ M`, the set of
triples `(x, z, i)` with `x : I →₀ V`, `z : M`, `i : I` is a group under
`(x, z, i) (y, w, j) = (x + sh i y, z + w + β x (sh i y), i + j)`, where `sh i` is the shift by `i`
and `β x y = ∑ φ (b - a) (x a) (y b)`.
-/

@[expose] public section

set_option autoImplicit false

namespace BltQuestion86

open Finsupp

section Beta

variable {I J V V' M M' : Type} [AddCommGroup I] [AddCommGroup J] [AddCommGroup V]
  [AddCommGroup V'] [AddCommGroup M] [AddCommGroup M']

/-- The shift of a finitely supported function by `i`. -/
noncomputable def sh (i : I) : (I →₀ V) →+ (I →₀ V) := Finsupp.mapDomain.addMonoidHom (i + ·)

theorem sh_single (i a : I) (v : V) : sh i (single a v) = single (i + a) v :=
  Finsupp.mapDomain_single

theorem sh_zero (x : I →₀ V) : sh 0 x = x := by
  induction x using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add f g hf hg => rw [map_add, hf, hg]
  | single a b => rw [sh_single, zero_add]

theorem sh_sh (i j : I) (x : I →₀ V) : sh i (sh j x) = sh (i + j) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | single a b => rw [sh_single, sh_single, sh_single, add_assoc]

theorem sh_apply (i : I) (x : I →₀ V) (a : I) : sh i x a = x (a - i) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; rfl
  | add f g hf hg => rw [map_add, add_apply, add_apply, hf, hg]
  | single b v =>
    rw [sh_single, Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr sub_eq_iff_eq_add'.symm rfl rfl

/-- The biadditive form `β x y = ∑ φ (b - a) (x a) (y b)`. -/
noncomputable def beta (φ : I → V →+ V →+ M) : (I →₀ V) →+ (I →₀ V) →+ M :=
  Finsupp.liftAddHom fun a => AddMonoidHom.flip (Finsupp.liftAddHom fun b => (φ (b - a)).flip)

theorem beta_single (φ : I → V →+ V →+ M) (a b : I) (v w : V) :
    beta φ (single a v) (single b w) = φ (b - a) v w := by
  rw [beta, Finsupp.liftAddHom_apply_single, AddMonoidHom.flip_apply,
    Finsupp.liftAddHom_apply_single, AddMonoidHom.flip_apply]

theorem beta_sh_sh (φ : I → V →+ V →+ M) (i : I) (x y : I →₀ V) :
    beta φ (sh i x) (sh i y) = beta φ x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, AddMonoidHom.zero_apply]
  | add f g hf hg => simp only [map_add, AddMonoidHom.add_apply, hf, hg]
  | single a v =>
    induction y using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add f g hf hg => simp only [map_add, hf, hg]
    | single b w =>
      rw [sh_single, sh_single, beta_single, beta_single, add_sub_add_left_eq_sub]

omit [AddCommGroup I] in
theorem biadd_eq_sum (B : (I →₀ V) →+ (I →₀ V) →+ M) (x y : I →₀ V) :
    B x y = ∑ a ∈ x.support, ∑ b ∈ y.support, B (single a (x a)) (single b (y b)) := by
  have hx : ∑ a ∈ x.support, single a (x a) = x := Finsupp.sum_single x
  have hy : ∑ b ∈ y.support, single b (y b) = y := Finsupp.sum_single y
  calc B x y = B (∑ a ∈ x.support, single a (x a)) y := by rw [hx]
    _ = ∑ a ∈ x.support, B (single a (x a)) y := by
      rw [map_sum B, AddMonoidHom.finsetSum_apply]
    _ = _ := Finset.sum_congr rfl fun a _ => by
      calc B (single a (x a)) y = B (single a (x a)) (∑ b ∈ y.support, single b (y b)) := by
            rw [hy]
        _ = _ := map_sum _ _ _

theorem beta_eq_sum (φ : I → V →+ V →+ M) (x y : I →₀ V) :
    beta φ x y = ∑ a ∈ x.support, ∑ b ∈ y.support, φ (b - a) (x a) (y b) := by
  rw [biadd_eq_sum (beta φ) x y]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => beta_single φ a b _ _

theorem beta_sh_right (φ : I → V →+ V →+ M) (q : I) (x y : I →₀ V) :
    beta φ x (sh q y) = ∑ a ∈ x.support, ∑ b ∈ y.support, φ (q + b - a) (x a) (y b) := by
  refine (biadd_eq_sum ((beta φ).compl₂ (sh q)) x y).trans
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
  change beta φ (single a (x a)) (sh q (single b (y b))) = _
  rw [sh_single, beta_single]

theorem beta_sh_left (φ : I → V →+ V →+ M) (q : I) (x y : I →₀ V) :
    beta φ (sh q x) y = ∑ a ∈ x.support, ∑ b ∈ y.support, φ (b - (q + a)) (x a) (y b) := by
  refine (biadd_eq_sum ((beta φ).comp (sh q)) x y).trans
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
  change beta φ (sh q (single a (x a))) (single b (y b)) = _
  rw [sh_single, beta_single]

/-- Push a finitely supported function forward along `f` and apply `g` to its values. -/
noncomputable def push (f : I →+ J) (g : V →+ V') : (I →₀ V) →+ (J →₀ V') :=
  (Finsupp.mapDomain.addMonoidHom f).comp (Finsupp.mapRange.addMonoidHom g)

theorem push_single (f : I →+ J) (g : V →+ V') (a : I) (v : V) :
    push f g (single a v) = single (f a) (g v) := by
  change Finsupp.mapDomain f (Finsupp.mapRange g (map_zero g) (single a v)) = _
  rw [Finsupp.mapRange_single, Finsupp.mapDomain_single]

theorem push_id (f : I →+ J) (x : I →₀ V) :
    push f (AddMonoidHom.id V) x = Finsupp.mapDomain f x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.mapDomain_zero]
  | add y z hy hz => rw [map_add, hy, hz, Finsupp.mapDomain_add]
  | single a b => rw [push_single, Finsupp.mapDomain_single, AddMonoidHom.id_apply]

theorem push_id_id (x : I →₀ V) : push (AddMonoidHom.id I) (AddMonoidHom.id V) x = x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]
  | add y z hy hz => rw [map_add, hy, hz]
  | single a b => rw [push_single]; rfl

theorem push_sh (f : I →+ J) (g : V →+ V') (i : I) (x : I →₀ V) :
    push f g (sh i x) = sh (f i) (push f g x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz]
  | single a b => rw [sh_single, push_single, push_single, sh_single, map_add]

theorem beta_push (φ : I → V →+ V →+ M) (φ' : J → V' →+ V' →+ M') (f : I →+ J) (g : V →+ V')
    (h : M →+ M') (hyp : ∀ n v w, φ' (f n) (g v) (g w) = h (φ n v w)) (x y : I →₀ V) :
    beta φ' (push f g x) (push f g y) = h (beta φ x y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, AddMonoidHom.zero_apply]
  | add y z hy hz => simp only [map_add, AddMonoidHom.add_apply, hy, hz]
  | single a v =>
    induction y using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add y z hy hz => simp only [map_add, hy, hz]
    | single b w => rw [push_single, push_single, beta_single, beta_single, ← map_sub, hyp]

/-- The group of triples `(x, z, i)`; see the head of the file. -/
@[ext] structure E (φ : I → V →+ V →+ M) where
  /-- the lamps -/
  x : I →₀ V
  /-- the central part -/
  z : M
  /-- the exponent -/
  i : I

namespace E

variable {φ : I → V →+ V →+ M}

noncomputable instance : One (E φ) := ⟨⟨0, 0, 0⟩⟩

noncomputable instance : Mul (E φ) :=
  ⟨fun p q => ⟨p.x + sh p.i q.x, p.z + q.z + beta φ p.x (sh p.i q.x), p.i + q.i⟩⟩

noncomputable instance : Inv (E φ) := ⟨fun p => ⟨-sh (-p.i) p.x, -p.z + beta φ p.x p.x, -p.i⟩⟩

theorem one_x : (1 : E φ).x = 0 := rfl
theorem one_z : (1 : E φ).z = 0 := rfl
theorem one_i : (1 : E φ).i = 0 := rfl
theorem mul_x (p q : E φ) : (p * q).x = p.x + sh p.i q.x := rfl
theorem mul_z (p q : E φ) : (p * q).z = p.z + q.z + beta φ p.x (sh p.i q.x) := rfl
theorem mul_i (p q : E φ) : (p * q).i = p.i + q.i := rfl
theorem inv_x (p : E φ) : (p⁻¹).x = -sh (-p.i) p.x := rfl
theorem inv_z (p : E φ) : (p⁻¹).z = -p.z + beta φ p.x p.x := rfl
theorem inv_i (p : E φ) : (p⁻¹).i = -p.i := rfl

noncomputable instance : Group (E φ) := Group.ofLeftAxioms
  (fun p q r => by
    apply E.ext
    · simp only [mul_x, mul_i, map_add, sh_sh, add_assoc]
    · simp only [mul_z, mul_x, mul_i, map_add, AddMonoidHom.add_apply, sh_sh]
      rw [← beta_sh_sh φ p.i q.x (sh q.i r.x), sh_sh]
      abel
    · simp only [mul_i, add_assoc])
  (fun p => by
    apply E.ext
    · rw [mul_x, one_x, one_i, sh_zero, zero_add]
    · rw [mul_z, one_x, one_z, map_zero, AddMonoidHom.zero_apply, zero_add, add_zero]
    · rw [mul_i, one_i, zero_add])
  (fun p => by
    apply E.ext
    · rw [mul_x, inv_x, inv_i, one_x, neg_add_cancel]
    · rw [mul_z, inv_x, inv_z, inv_i, one_z, map_neg, AddMonoidHom.neg_apply, beta_sh_sh]
      abel
    · rw [mul_i, inv_i, one_i, neg_add_cancel])

/-- The central element `(0, z, 0)`. -/
def cz (z : M) : E φ := ⟨0, z, 0⟩

/-- The element `(0, 0, i)`. -/
def tp (i : I) : E φ := ⟨0, 0, i⟩

theorem cz_x (z : M) : (cz z : E φ).x = 0 := rfl
theorem cz_z (z : M) : (cz z : E φ).z = z := rfl
theorem cz_i (z : M) : (cz z : E φ).i = 0 := rfl
omit [AddCommGroup I] in
theorem tp_x (i : I) : (tp i : E φ).x = 0 := rfl
omit [AddCommGroup I] in
theorem tp_z (i : I) : (tp i : E φ).z = 0 := rfl
omit [AddCommGroup I] in
theorem tp_i (i : I) : (tp i : E φ).i = i := rfl

theorem mul_of_i {p : E φ} (hp : p.i = 0) (q : E φ) :
    p * q = ⟨p.x + q.x, p.z + q.z + beta φ p.x q.x, q.i⟩ := by
  apply E.ext
  · rw [mul_x, hp, sh_zero]
  · rw [mul_z, hp, sh_zero]
  · rw [mul_i, hp, zero_add]

theorem inv_of_i {p : E φ} (hp : p.i = 0) : p⁻¹ = ⟨-p.x, -p.z + beta φ p.x p.x, 0⟩ := by
  apply E.ext
  · rw [inv_x, hp, neg_zero, sh_zero]
  · rw [inv_z]
  · rw [inv_i, hp, neg_zero]

theorem mul_cz (p : E φ) (z : M) : p * cz z = ⟨p.x, p.z + z, p.i⟩ := by
  apply E.ext
  · simp only [mul_x, cz_x, map_zero, add_zero]
  · simp only [mul_z, cz_x, cz_z, map_zero, add_zero]
  · simp only [mul_i, cz_i, add_zero]

theorem cz_add (z w : M) : (cz (z + w) : E φ) = cz z * cz w := by
  rw [mul_cz]; rfl

theorem cz_zero : (cz 0 : E φ) = 1 := rfl

theorem cz_neg (z : M) : (cz (-z) : E φ) = (cz z)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← cz_add, neg_add_cancel, cz_zero]

theorem tp_mul (i j : I) : (tp i * tp j : E φ) = tp (i + j) := by
  apply E.ext
  · simp only [mul_x, tp_x, map_zero, add_zero]
  · simp only [mul_z, tp_x, tp_z, map_zero, add_zero]
  · rfl

theorem tp_mul_mk (i : I) (x : I →₀ V) (z : M) : (tp i * ⟨x, z, 0⟩ : E φ) = ⟨sh i x, z, i⟩ := by
  apply E.ext
  · rw [mul_x]; exact zero_add _
  · rw [mul_z]
    change 0 + z + beta φ 0 (sh i x) = z
    rw [map_zero, AddMonoidHom.zero_apply, zero_add, add_zero]
  · exact add_zero i

theorem mk_mul_tp (x : I →₀ V) (z : M) (i : I) : (⟨x, z, 0⟩ * tp i : E φ) = ⟨x, z, i⟩ := by
  rw [mul_of_i (p := (⟨x, z, 0⟩ : E φ)) rfl]
  apply E.ext
  · exact add_zero x
  · change z + 0 + beta φ x 0 = z
    rw [map_zero, add_zero, add_zero]
  · rfl

/-- The exponent as a homomorphism. -/
def iHom (φ : I → V →+ V →+ M) : E φ →* Multiplicative I where
  toFun p := Multiplicative.ofAdd p.i
  map_one' := rfl
  map_mul' _ _ := rfl

theorem zpow_i (p : E φ) (n : ℤ) : (p ^ n).i = n • p.i :=
  (congrArg Multiplicative.toAdd (map_zpow (iHom φ) p n)).trans (toAdd_zpow _ _)

theorem tp_zpow (i : I) (n : ℤ) : (tp i ^ n : E φ) = tp (n • i) := by
  let f : Multiplicative I →* E φ :=
    { toFun := fun j => tp (Multiplicative.toAdd j)
      map_one' := rfl
      map_mul' := fun a b => (tp_mul (Multiplicative.toAdd a) (Multiplicative.toAdd b)).symm }
  exact (map_zpow f (Multiplicative.ofAdd i) n).symm

theorem conj_eq (p : E φ) {q : E φ} (hq : q.i = 0) :
    p * q * p⁻¹ = ⟨sh p.i q.x, q.z + beta φ p.x (sh p.i q.x) - beta φ (sh p.i q.x) p.x, 0⟩ := by
  apply E.ext
  · simp only [mul_x, mul_i, inv_x, hq, add_zero, map_neg, sh_sh, add_neg_cancel, sh_zero]
    abel
  · simp only [mul_z, mul_x, mul_i, inv_x, inv_z, hq, add_zero, map_neg, sh_sh, add_neg_cancel,
      sh_zero, map_add, AddMonoidHom.add_apply]
    abel
  · simp only [mul_i, inv_i, hq, add_zero, add_neg_cancel]

theorem comm_eq {p q : E φ} (hp : p.i = 0) (hq : q.i = 0) :
    p * q * p⁻¹ * q⁻¹ = cz (beta φ p.x q.x - beta φ q.x p.x) := by
  rw [conj_eq p hq, mul_of_i (p := (⟨_, _, 0⟩ : E φ)) rfl, inv_of_i hq, hp, sh_zero]
  apply E.ext
  · exact add_neg_cancel _
  · simp only [map_neg, cz]
    abel
  · rfl

/-- The commutator of `p` with a conjugate of `p`. -/
theorem comm_conj {p : E φ} (hp : p.i = 0) (u : E φ) :
    p * (u * p * u⁻¹) * p⁻¹ * (u * p * u⁻¹)⁻¹ =
      cz (beta φ p.x (sh u.i p.x) - beta φ (sh u.i p.x) p.x) := by
  have e := conj_eq u hp
  have hi : (u * p * u⁻¹).i = 0 := by rw [e]
  have hx : (u * p * u⁻¹).x = sh u.i p.x := by rw [e]
  rw [comm_eq hp hi, hx]

theorem mk_mul_mk (x y : I →₀ V) (z w : M) :
    (⟨x, z, 0⟩ * ⟨y, w, 0⟩ : E φ) = ⟨x + y, z + w + beta φ x y, 0⟩ := mul_of_i rfl _

theorem mk_inv (x : I →₀ V) (z : M) : (⟨x, z, 0⟩ : E φ)⁻¹ = ⟨-x, -z + beta φ x x, 0⟩ :=
  inv_of_i rfl

/-- The element `(x, z, 0)`. -/
def el (w : (I →₀ V) × M) : E φ := ⟨w.1, w.2, 0⟩

theorem el_injective : Function.Injective (el : (I →₀ V) × M → E φ) := fun _ _ h =>
  Prod.ext (congrArg E.x h) (congrArg E.z h)

theorem el_of_i {p : E φ} (hp : p.i = 0) : el (p.x, p.z) = p := E.ext rfl rfl hp.symm

/-- Conjugation by `p` on the elements of exponent `0`, written additively. -/
noncomputable def Th (p : E φ) : (I →₀ V) × M →+ (I →₀ V) × M :=
  AddMonoidHom.mk'
    (fun w => (sh p.i w.1, w.2 + beta φ p.x (sh p.i w.1) - beta φ (sh p.i w.1) p.x))
    fun v w => by
      apply Prod.ext
      · exact map_add _ _ _
      · simp only [Prod.fst_add, Prod.snd_add, map_add, AddMonoidHom.add_apply]
        abel

theorem Th_fst (p : E φ) (w : (I →₀ V) × M) : (Th p w).1 = sh p.i w.1 := rfl

theorem el_Th (p : E φ) (w : (I →₀ V) × M) : (el (Th p w) : E φ) = p * el w * p⁻¹ :=
  (conj_eq p (q := el w) rfl).symm

theorem Th_inv_Th (p : E φ) (w : (I →₀ V) × M) : Th p⁻¹ (Th p w) = w := by
  apply el_injective (φ := φ)
  rw [el_Th, el_Th]
  group

theorem Th_Th_inv (p : E φ) (w : (I →₀ V) × M) : Th p (Th p⁻¹ w) = w := by
  apply el_injective (φ := φ)
  rw [el_Th, el_Th]
  group

theorem Th_zero_fst (p : E φ) (z : M) : Th p (0, z) = (0, z) := by
  apply el_injective (φ := φ)
  rw [el_Th]
  change p * cz z * p⁻¹ = cz z
  rw [conj_eq p (cz_i z), cz_x, cz_z, map_zero, map_zero, map_zero, AddMonoidHom.zero_apply,
    add_zero, sub_zero]
  rfl

/-- The elements `(x, z, 0)` with `(x, z)` in a subgroup on which `β` vanishes. -/
def zeroSub (P : AddSubgroup ((I →₀ V) × M)) (hP : ∀ v ∈ P, ∀ w ∈ P, beta φ v.1 w.1 = 0) :
    Subgroup (E φ) where
  carrier := {p | p.i = 0 ∧ (p.x, p.z) ∈ P}
  one_mem' := ⟨rfl, P.zero_mem⟩
  mul_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    rw [mul_of_i hp, hP _ hp' _ hq', add_zero]
    exact ⟨hq, P.add_mem hp' hq'⟩
  inv_mem' := by
    rintro p ⟨hp, hp'⟩
    rw [inv_of_i hp, hP _ hp' _ hp', add_zero]
    exact ⟨rfl, P.neg_mem hp'⟩

theorem mem_zeroSub {P : AddSubgroup ((I →₀ V) × M)}
    {hP : ∀ v ∈ P, ∀ w ∈ P, beta φ v.1 w.1 = 0} {p : E φ} :
    p ∈ zeroSub P hP ↔ p.i = 0 ∧ (p.x, p.z) ∈ P := Iff.rfl

/-- `zeroSub P` is stable under conjugation by `s` if `P` is stable under `Th s`. -/
theorem conj_mem_zeroSub {P : AddSubgroup ((I →₀ V) × M)}
    {hP : ∀ v ∈ P, ∀ w ∈ P, beta φ v.1 w.1 = 0} {s : E φ} (hs : ∀ w ∈ P, Th s w ∈ P) {d : E φ}
    (hd : d ∈ zeroSub P hP) : s * d * s⁻¹ ∈ zeroSub P hP := by
  obtain ⟨h1, h2⟩ := hd
  have e : s * d * s⁻¹ = el (Th s (d.x, d.z)) := by rw [el_Th, el_of_i h1]
  rw [e]
  exact ⟨rfl, hs _ h2⟩

/-- The central elements of a subgroup, written additively. -/
def czSub (H : Subgroup (E φ)) : AddSubgroup M where
  carrier := {z | (cz z : E φ) ∈ H}
  zero_mem' := H.one_mem
  add_mem' := fun {z w} hz hw => by
    change (cz (z + w) : E φ) ∈ H
    rw [cz_add]
    exact H.mul_mem hz hw
  neg_mem' := fun {z} hz => by
    change (cz (-z) : E φ) ∈ H
    rw [cz_neg]
    exact H.inv_mem hz

theorem mem_czSub {H : Subgroup (E φ)} {z : M} : z ∈ czSub H ↔ (cz z : E φ) ∈ H := Iff.rfl

/-- Functoriality of `E φ`. -/
noncomputable def map {φ : I → V →+ V →+ M} {φ' : J → V' →+ V' →+ M'} (f : I →+ J) (g : V →+ V')
    (h : M →+ M') (hyp : ∀ n v w, φ' (f n) (g v) (g w) = h (φ n v w)) : E φ →* E φ' :=
  MonoidHom.mk' (fun p => ⟨push f g p.x, h p.z, f p.i⟩) fun p q => by
    apply E.ext
    · simp only [mul_x, map_add, push_sh]
    · simp only [mul_z, map_add, ← push_sh, beta_push φ φ' f g h hyp]
    · simp only [mul_i, map_add]

omit [AddCommGroup I] in
theorem finite_E [Finite I] [Finite V] [Finite M] : Finite (E φ) :=
  Finite.of_injective (fun p : E φ => ((p.x : I → V), p.z, p.i)) fun p q h => by
    simp only [Prod.mk.injEq] at h
    exact E.ext (DFunLike.coe_injective h.1) h.2.1 h.2.2

/-- Finitely many elements of exponent `0` lie in a finite subgroup of elements of exponent `0`. -/
theorem exists_finite_subgroup [Finite V] [Module (ZMod 2) M] {S : Set (E φ)} (hS : S.Finite) :
    ∃ L : Subgroup (E φ), Finite L ∧ (∀ p ∈ L, p.i = 0) ∧ ∀ p ∈ S, p.i = 0 → p ∈ L := by
  classical
  let R : Finset I := hS.toFinset.biUnion fun p => p.x.support
  let gens : Set M := (fun p : E φ => p.z) '' S ∪
    (fun q : (I × I) × (V × V) => φ (q.1.2 - q.1.1) q.2.1 q.2.2) ''
      (((R ×ˢ R : Finset (I × I)) : Set (I × I)) ×ˢ Set.univ)
  have hgens : gens.Finite :=
    (hS.image _).union (((Finset.finite_toSet _).prod Set.finite_univ).image _)
  let M₀ : Submodule (ZMod 2) M := Submodule.span (ZMod 2) gens
  have hM₀ : Finite M₀ :=
    have := Module.Finite.span_of_finite (ZMod 2) hgens
    Module.finite_of_finite (ZMod 2)
  have hβ : ∀ x y : I →₀ V, x.support ⊆ R → y.support ⊆ R → beta φ x y ∈ M₀ := by
    intro x y hx hy
    rw [beta_eq_sum]
    refine sum_mem fun a ha => sum_mem fun b hb => Submodule.subset_span (Or.inr ?_)
    exact ⟨((a, b), (x a, y b)),
      ⟨Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx ha, hy hb⟩), Set.mem_univ _⟩, rfl⟩
  let L : Subgroup (E φ) :=
    { carrier := {p | p.i = 0 ∧ p.x.support ⊆ R ∧ p.z ∈ M₀}
      one_mem' := ⟨rfl, by simp [one_x], M₀.zero_mem⟩
      mul_mem' := by
        rintro p q ⟨hp, hpx, hpz⟩ ⟨hq, hqx, hqz⟩
        rw [mul_of_i hp]
        exact ⟨hq, Finsupp.support_add.trans (Finset.union_subset hpx hqx),
          M₀.add_mem (M₀.add_mem hpz hqz) (hβ _ _ hpx hqx)⟩
      inv_mem' := by
        rintro p ⟨hp, hpx, hpz⟩
        rw [inv_of_i hp]
        refine ⟨rfl, ?_, M₀.add_mem (M₀.neg_mem hpz) (hβ _ _ hpx hpx)⟩
        change (-p.x).support ⊆ R
        rwa [Finsupp.support_neg] }
  refine ⟨L, ?_, fun p hp => hp.1, fun p hp hi => ⟨hi, ?_, ?_⟩⟩
  · refine Finite.of_injective
      (fun p : L => ((fun a : R => p.1.x a.1), (⟨p.1.z, p.2.2.2⟩ : M₀))) fun p q h => ?_
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    refine Subtype.ext (E.ext (Finsupp.ext fun a => ?_) h.2 (p.2.1.trans q.2.1.symm))
    by_cases ha : a ∈ R
    · exact congrFun h.1 ⟨a, ha⟩
    · rw [Finsupp.notMem_support_iff.1 fun h' => ha (p.2.2.1 h'),
        Finsupp.notMem_support_iff.1 fun h' => ha (q.2.2.1 h')]
  · exact Finset.subset_biUnion_of_mem (fun p : E φ => p.x.support) (hS.mem_toFinset.2 hp)
  · exact Submodule.subset_span (Or.inl ⟨p, hp, rfl⟩)

/-- A finitely generated subgroup of elements of exponent `0` is finite. -/
theorem finite_of_fg [Finite V] [Module (ZMod 2) M] {H : Subgroup (E φ)} (hH : H.FG)
    (h0 : ∀ h ∈ H, h.i = 0) : Finite H := by
  obtain ⟨S, rfl, hS⟩ := (Subgroup.fg_iff H).1 hH
  obtain ⟨L, hL, -, hSL⟩ := exists_finite_subgroup hS
  have hle : Subgroup.closure S ≤ L :=
    (Subgroup.closure_le L).2 fun p hp => hSL p hp (h0 p (Subgroup.subset_closure hp))
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

end E

/-- A subgroup of `E φ` with a nonzero exponent contains an element whose exponent divides all
exponents. -/
theorem exists_step {φ : ℤ → V →+ V →+ M} (H : Subgroup (E φ)) (hH : ∃ h ∈ H, h.i ≠ 0) :
    ∃ s ∈ H, s.i ≠ 0 ∧ ∀ h ∈ H, ∃ n : ℤ, (h * s ^ (-n)).i = 0 := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ h ∈ H, h.i.natAbs = n := by
    obtain ⟨h, hh, h0⟩ := hH
    exact ⟨_, Int.natAbs_pos.2 h0, h, hh, rfl⟩
  obtain ⟨hpos, s, hs, hsn⟩ := Nat.find_spec hex
  have hs0 : s.i ≠ 0 := Int.natAbs_pos.1 (by rw [hsn]; exact hpos)
  refine ⟨s, hs, hs0, fun h hh => ⟨h.i / s.i, ?_⟩⟩
  have hi : (h * s ^ (-(h.i / s.i))).i = h.i % s.i := by
    rw [E.mul_i, E.zpow_i, smul_eq_mul, Int.emod_def]; ring
  by_contra hne
  have hlt : (h * s ^ (-(h.i / s.i))).i.natAbs < Nat.find hex := by
    rw [hi, ← hsn]
    have h1 := Int.emod_nonneg h.i hs0
    have h2 := Int.emod_lt_abs h.i hs0
    rw [Int.abs_eq_natAbs] at h2
    omega
  exact Nat.find_min hex hlt
    ⟨Int.natAbs_pos.2 hne, _, H.mul_mem hh (H.zpow_mem hs _), rfl⟩

end Beta

end BltQuestion86
