/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HigmanSofic.Approximation

/-!
# Proof of the statement in `HigmanSofic/Challenge.lean`

The shared block repeats the Challenge's definitions byte for byte: the
registry compares the two files constant by constant, and the Challenge may
import nothing but Mathlib.

`cyclic_model` gives finite sets on which the generators `a_i` act, the relators
fix almost every point, and every word that is nontrivial in the group moves
almost every point. This is soficity of the cyclic group. For the group with the
rotation take `k` copies of these sets, numbered by `i` modulo `k`: the rotation
`t` changes the number, `b` acts on the copy `i` as `a_i`, and `a` as `a_(i+1)`.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `HigmanSofic/Challenge.lean` and `HigmanSofic/Solution.lean`)

set_option autoImplicit false

namespace HigmanSofic

/-- The normalized Hamming distance of two permutations of an `n`-element set:
the proportion of points at which they differ. -/
noncomputable def hammingDistance {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℝ :=
  ((Finset.univ.filter fun x => σ x ≠ τ x).card : ℝ) / n

/-- A group is sofic if every finite subset has arbitrarily good approximations
by permutations of finite nonempty sets. -/
def IsSofic (G : Type) [Group G] : Prop :=
  ∀ (S : Finset G) (δ : ℝ), 0 < δ →
    ∃ (n : ℕ) (ψ : G → Equiv.Perm (Fin n)), 0 < n ∧
      (∀ g ∈ S, ∀ h ∈ S, hammingDistance (ψ g * ψ h) (ψ (g * h)) < δ) ∧
      ∀ g ∈ S, g ≠ 1 → 1 - δ < hammingDistance (ψ g) 1

/-- The relators `a_i⁻¹ a_(i+1) a_i a_(i+1)^(-m)`, with `i` modulo `k`. -/
def cyclicRelators (k m : ℕ) : Set (FreeGroup (ZMod k)) :=
  Set.range fun i : ZMod k =>
    (FreeGroup.of i)⁻¹ * FreeGroup.of (i + 1) * FreeGroup.of i *
      (FreeGroup.of (i + 1) ^ m)⁻¹

/-- `⟨ a_i (i mod k) | a_i⁻¹ a_(i+1) a_i = a_(i+1)^m ⟩`. -/
abbrev CyclicGroup (k m : ℕ) : Type :=
  PresentedGroup (cyclicRelators k m)

/-- Names for the three generators of `Hig_k(BS(1,m), φ)`. -/
inductive Gen
  | a
  | b
  | t

/-- The relators of `⟨ a, b, t | b⁻¹ a b = a^m, t^k = 1, t⁻¹ b t = a ⟩`. -/
def rotationRelators (k m : ℕ) : Set (FreeGroup Gen) :=
  {(FreeGroup.of Gen.b)⁻¹ * FreeGroup.of Gen.a * FreeGroup.of Gen.b * (FreeGroup.of Gen.a ^ m)⁻¹,
    FreeGroup.of Gen.t ^ k,
    (FreeGroup.of Gen.t)⁻¹ * FreeGroup.of Gen.b * FreeGroup.of Gen.t * (FreeGroup.of Gen.a)⁻¹}

/-- `Hig_k(BS(1,m), φ) = ⟨ a, b, t | b⁻¹ a b = a^m, t^k = 1, t⁻¹ b t = a ⟩`. -/
abbrev RotationGroup (k m : ℕ) : Type :=
  PresentedGroup (rotationRelators k m)

-- END SHARED BLOCK

open Filter
open FreeGroup (of)

theorem hammingDistance_eq {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    hammingDistance σ τ = (Nat.card {x // σ x ≠ τ x} : ℝ) / n := by
  rw [hammingDistance, Nat.subtype_card (Finset.univ.filter fun x => σ x ≠ τ x)
    (fun x => by simp)]

theorem isSofic_of_model {ι : Type} {R : Set (FreeGroup ι)} {Z : ℕ → Type}
    [∀ n, Finite (Z n)] [∀ n, Nonempty (Z n)] (Φ : ∀ n, FreeGroup ι →* Equiv.Perm (Z n))
    (hR : Respects Φ R)
    (hmove : ∀ w, PresentedGroup.mk R w ≠ 1 → AE fun n z => Φ n w z ≠ z) :
    IsSofic (PresentedGroup R) := by
  intro S δ hδ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hN' : 1 / ((N + 1 : ℕ) : ℝ) < δ := by
    rw [Nat.cast_add, Nat.cast_one]
    exact hN
  obtain ⟨n, ψ, hn, h1, h2⟩ := approx_of_model Φ hR hmove S (N + 1)
  refine ⟨n, ψ, hn, fun g hg h hh => ?_, fun g hg hg1 => ?_⟩
  · rw [hammingDistance_eq]
    exact proportion_lt hn (Nat.succ_pos N) hN' (h1 g hg h hh)
  · rw [hammingDistance_eq]
    exact lt_proportion hn (Nat.succ_pos N) hN' (h2 g hg hg1)

section Rotation

variable {k : ℕ} [NeZero k] {Z : ℕ → Type}

/-- Let a different permutation act on each copy. -/
def fibre (Y : Type) : (ZMod k → Equiv.Perm Y) →* Equiv.Perm (Y × ZMod k) :=
  MonoidHom.toHomPerm
    { toFun := fun σ p => (σ p.2 p.1, p.2)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

omit [NeZero k] in
theorem fibre_apply (Y : Type) (σ : ZMod k → Equiv.Perm Y) (p : Y × ZMod k) :
    fibre Y σ p = (σ p.2 p.1, p.2) := rfl

/-- Go to the next copy. -/
def turnCopy (Y : Type) : Equiv.Perm (Y × ZMod k) where
  toFun p := (p.1, p.2 + 1)
  invFun p := (p.1, p.2 - 1)
  left_inv p := by simp
  right_inv p := by simp

/-- The generators on the copies. -/
def rotGen (Φ : ∀ n, FreeGroup (ZMod k) →* Equiv.Perm (Z n)) (n : ℕ) :
    Gen → Equiv.Perm (Z n × ZMod k)
  | Gen.a => fibre (Z n) fun i => Φ n (of (i + 1))
  | Gen.b => fibre (Z n) fun i => Φ n (of i)
  | Gen.t => turnCopy (Z n)

/-- The action of the free group on the copies. -/
def rotAct (Φ : ∀ n, FreeGroup (ZMod k) →* Equiv.Perm (Z n)) (n : ℕ) :
    FreeGroup Gen →* Equiv.Perm (Z n × ZMod k) :=
  FreeGroup.lift (rotGen Φ n)

omit [NeZero k] in
theorem rotAct_a (Φ : ∀ n, FreeGroup (ZMod k) →* Equiv.Perm (Z n)) (n : ℕ) :
    rotAct Φ n (of Gen.a) = fibre (Z n) fun i => Φ n (of (i + 1)) := FreeGroup.lift_apply_of

omit [NeZero k] in
theorem rotAct_b (Φ : ∀ n, FreeGroup (ZMod k) →* Equiv.Perm (Z n)) (n : ℕ) :
    rotAct Φ n (of Gen.b) = fibre (Z n) fun i => Φ n (of i) := FreeGroup.lift_apply_of

omit [NeZero k] in
theorem rotAct_t (Φ : ∀ n, FreeGroup (ZMod k) →* Equiv.Perm (Z n)) (n : ℕ) :
    rotAct Φ n (of Gen.t) = turnCopy (Z n) := FreeGroup.lift_apply_of

variable (k) (m : ℕ)

/-- The canonical map to the group with the rotation. -/
abbrev rotMk : FreeGroup Gen →* RotationGroup k m := PresentedGroup.mk (rotationRelators k m)

omit [NeZero k] in
theorem rotMk_power : (rotMk k m (of Gen.b))⁻¹ * rotMk k m (of Gen.a) * rotMk k m (of Gen.b) =
      rotMk k m (of Gen.a) ^ m := by
  have h : rotMk k m ((of Gen.b)⁻¹ * of Gen.a * of Gen.b * (of Gen.a ^ m)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (Or.inl rfl)
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow] at h
  exact mul_inv_eq_one.1 h

omit [NeZero k] in
theorem rotMk_t_pow : rotMk k m (of Gen.t) ^ k = 1 := by
  have h : rotMk k m (of Gen.t ^ k) = 1 := PresentedGroup.one_of_mem (Or.inr (Or.inl rfl))
  rwa [map_pow] at h

omit [NeZero k] in
theorem rotMk_conj : (rotMk k m (of Gen.t))⁻¹ * rotMk k m (of Gen.b) * rotMk k m (of Gen.t) =
    rotMk k m (of Gen.a) := by
  have h : rotMk k m ((of Gen.t)⁻¹ * of Gen.b * of Gen.t * (of Gen.a)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (Or.inr (Or.inr rfl))
  rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h
  exact mul_inv_eq_one.1 h

/-- The powers of the rotation. -/
def turnPow (i : ZMod k) : RotationGroup k m := rotMk k m (of Gen.t) ^ i.val

theorem turnPow_succ (i : ZMod k) :
    turnPow k m (i + 1) = rotMk k m (of Gen.t) * turnPow k m i := by
  rw [turnPow, turnPow, ← pow_succ']
  refine pow_congr_of_cast (rotMk_t_pow k m) ?_
  rw [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]

/-- The map `a_i ↦ t ^ (-i) b t ^ i`. -/
def cycToRot : FreeGroup (ZMod k) →* RotationGroup k m :=
  FreeGroup.lift fun i => (turnPow k m i)⁻¹ * rotMk k m (of Gen.b) * turnPow k m i

omit [NeZero k] in
theorem cycToRot_of (i : ZMod k) : cycToRot k m (of i) =
    (turnPow k m i)⁻¹ * rotMk k m (of Gen.b) * turnPow k m i := FreeGroup.lift_apply_of

theorem cycToRot_succ (i : ZMod k) : cycToRot k m (of (i + 1)) =
    (turnPow k m i)⁻¹ * rotMk k m (of Gen.a) * turnPow k m i := by
  rw [cycToRot_of, turnPow_succ, ← rotMk_conj]
  group

theorem cycToRot_rel : ∀ r ∈ cyclicRelators k m, cycToRot k m r = 1 := by
  rintro _ ⟨i, rfl⟩
  have h : ((turnPow k m i)⁻¹ * rotMk k m (of Gen.a) * turnPow k m i) ^ m =
      (turnPow k m i)⁻¹ * rotMk k m (of Gen.a) ^ m * turnPow k m i := by
    simpa using conj_pow (i := m) (a := (turnPow k m i)⁻¹) (b := rotMk k m (of Gen.a))
  change cycToRot k m ((of i)⁻¹ * of (i + 1) * of i * (of (i + 1) ^ m)⁻¹) = 1
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow, cycToRot_succ, h,
    ← rotMk_power k m, cycToRot_of]
  group

variable {k}

/-- A word acts on each copy as a word in the `a_i`, followed by a change of the copy. -/
theorem rot_word (Φ : ∀ n, FreeGroup (ZMod k) →* Equiv.Perm (Z n)) (w : FreeGroup Gen) :
    ∃ s : ZMod k, ∀ i, ∃ c : FreeGroup (ZMod k),
      (∀ n z, rotAct Φ n w (z, i) = (Φ n c z, i + s)) ∧
        rotMk k m w * turnPow k m i = turnPow k m (i + s) * cycToRot k m c := by
  induction w using FreeGroup.induction_on with
  | one =>
    refine ⟨0, fun i => ⟨1, fun n z => ?_, ?_⟩⟩
    · rw [map_one, map_one, add_zero]
      rfl
    · rw [map_one, map_one, add_zero, one_mul, mul_one]
  | of x =>
    cases x with
    | a =>
      refine ⟨0, fun i => ⟨of (i + 1), fun n z => ?_, ?_⟩⟩
      · rw [rotAct_a, fibre_apply, add_zero]
      · rw [cycToRot_succ, add_zero]
        group
    | b =>
      refine ⟨0, fun i => ⟨of i, fun n z => ?_, ?_⟩⟩
      · rw [rotAct_b, fibre_apply, add_zero]
      · rw [cycToRot_of, add_zero]
        group
    | t =>
      refine ⟨1, fun i => ⟨1, fun n z => ?_, ?_⟩⟩
      · rw [rotAct_t, map_one]
        rfl
      · rw [turnPow_succ, map_one, mul_one]
  | inv_of x hx =>
    obtain ⟨s, hs⟩ := hx
    refine ⟨-s, fun i => ?_⟩
    obtain ⟨c, h1, h2⟩ := hs (i + -s)
    rw [neg_add_cancel_right] at h1 h2
    refine ⟨c⁻¹, fun n z => ?_, ?_⟩
    · rw [map_inv, Equiv.Perm.inv_eq_iff_eq, h1, map_inv, ← Equiv.Perm.mul_apply,
        mul_inv_cancel, Equiv.Perm.one_apply]
    · rw [map_inv, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, h2, mul_inv_cancel_right]
  | mul v w hv hw =>
    obtain ⟨s, hs⟩ := hv
    obtain ⟨s', hs'⟩ := hw
    refine ⟨s' + s, fun i => ?_⟩
    obtain ⟨c', h1', h2'⟩ := hs' i
    obtain ⟨c, h1, h2⟩ := hs (i + s')
    refine ⟨c * c', fun n z => ?_, ?_⟩
    · rw [map_mul, Equiv.Perm.mul_apply, h1', h1, map_mul, Equiv.Perm.mul_apply, add_assoc]
    · rw [map_mul, mul_assoc, h2', ← mul_assoc, h2, map_mul, mul_assoc, add_assoc]

variable [∀ n, Finite (Z n)] [∀ n, Nonempty (Z n)]

/-- Finitely many statements, one for each copy. -/
theorem ae_copies {P : ZMod k → ∀ n, Z n → Prop} (h : ∀ i, AE (P i)) :
    AE (X := fun n => Z n × ZMod k) fun n p => P p.2 n p.1 := by
  have h1 := AE.forall_mem_list (Finset.univ : Finset (ZMod k)).toList fun i _ => h i
  exact (h1.comp fun n => lifts_fst (Z n) (ZMod k)).mono' fun n p hp =>
    hp p.2 (Finset.mem_toList.2 (Finset.mem_univ _))

omit [NeZero k] in
theorem turnCopy_pow (Y : Type) (j : ℕ) (p : Y × ZMod k) :
    (turnCopy Y ^ j) p = (p.1, p.2 + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Nat.cast_add, Nat.cast_one, ← add_assoc]
    rfl

theorem rot_respects (Φ : ∀ n, FreeGroup (ZMod k) →* Equiv.Perm (Z n))
    (hR : Respects Φ (cyclicRelators k m)) :
    Respects (X := fun n => Z n × ZMod k) (rotAct Φ) (rotationRelators k m) := by
  rintro r (rfl | rfl | rfl)
  · have h : ∀ n, rotAct Φ n
        ((of Gen.b)⁻¹ * of Gen.a * of Gen.b * (of Gen.a ^ m)⁻¹) =
        fibre (Z n) fun i => Φ n ((of i)⁻¹ * of (i + 1) * of i * (of (i + 1) ^ m)⁻¹) := by
      intro n
      simp only [map_mul, map_inv, map_pow, rotAct_a, rotAct_b]
      simp only [← map_mul, ← map_inv, ← map_pow]
      refine congrArg _ (funext fun i => ?_)
      simp only [Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, map_mul, map_inv, map_pow]
    refine (ae_copies (P := fun i n z =>
      Φ n ((of i)⁻¹ * of (i + 1) * of i * (of (i + 1) ^ m)⁻¹) z = z)
      fun i => hR _ ⟨i, rfl⟩).mono' fun n p hp => ?_
    rw [h, fibre_apply, hp]
  · refine AE.of_eventually (Eventually.of_forall fun n p => ?_)
    rw [map_pow, rotAct_t, turnCopy_pow, ZMod.natCast_self, add_zero]
  · refine AE.of_eventually (Eventually.of_forall fun n p => ?_)
    have h : rotAct Φ n ((of Gen.t)⁻¹ * of Gen.b * of Gen.t) = rotAct Φ n (of Gen.a) := by
      refine Equiv.ext fun p => ?_
      rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.Perm.inv_eq_iff_eq, rotAct_a, rotAct_b, rotAct_t]
      rfl
    rw [map_mul, h, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]

theorem rot_moves (Φ : ∀ n, FreeGroup (ZMod k) →* Equiv.Perm (Z n))
    (hmove : ∀ w, PresentedGroup.mk (cyclicRelators k m) w ≠ 1 → AE fun n z => Φ n w z ≠ z)
    {w : FreeGroup Gen} (hw : rotMk k m w ≠ 1) :
    AE (X := fun n => Z n × ZMod k) fun n p => rotAct Φ n w p ≠ p := by
  obtain ⟨s, hs⟩ := rot_word m Φ w
  by_cases h0 : s = 0
  · subst h0
    choose c h1 h2 using hs
    have h3 : ∀ i, PresentedGroup.mk (cyclicRelators k m) (c i) ≠ 1 := by
      intro i hi
      have h4 : cycToRot k m (c i) = cycToRot k m 1 :=
        eq_of_mk_eq_mk (cycToRot k m) (cycToRot_rel k m) (hi.trans (map_one _).symm)
      have h5 := h2 i
      rw [h4, map_one, mul_one, add_zero] at h5
      exact hw (mul_eq_right.1 h5)
    refine (ae_copies (P := fun i n z => Φ n (c i) z ≠ z) fun i => hmove _ (h3 i)).mono'
      fun n p hp hp' => hp ?_
    have h6 := h1 p.2 n p.1
    exact (congrArg Prod.fst h6).symm.trans (congrArg Prod.fst hp')
  · refine AE.of_eventually (Eventually.of_forall fun n p hp => h0 ?_)
    obtain ⟨c, h1, -⟩ := hs p.2
    have h6 := congrArg Prod.snd ((h1 n p.1).symm.trans hp)
    exact add_eq_left.1 h6

end Rotation

/-- For all `k ≥ 5` and `m ≥ 2` the group `Hig_k(BS(1,m), φ)` of Kassabov,
Kuperberg and Riley is sofic, and so is the cyclic amalgam
`⟨ a_i (i mod k) | a_i⁻¹ a_(i+1) a_i = a_(i+1)^m ⟩`. -/
theorem main_result (k m : ℕ) (hk : 5 ≤ k) (hm : 2 ≤ m) :
    IsSofic (RotationGroup k m) ∧ IsSofic (CyclicGroup k m) := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 4 := ⟨k - 4, by omega⟩
  obtain ⟨Z, hfin, hne, Φ, hR, hmove⟩ := cyclic_model (m := m) (l := l) hm (by omega)
  have := hfin
  have := hne
  exact ⟨isSofic_of_model (Z := fun n => Z n × ZMod (l + 4)) (rotAct Φ)
      (rot_respects m Φ hR) fun w hw => rot_moves m Φ hmove hw,
    isSofic_of_model Φ hR hmove⟩

end HigmanSofic
