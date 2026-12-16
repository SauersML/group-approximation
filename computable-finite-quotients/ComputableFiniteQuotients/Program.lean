/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ComputableFiniteQuotients.Cards
public import ComputableFiniteQuotients.REPredNormalForm
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Primrec.List

/-!
# A program for the shadows would solve the halting problem

In this file "program number `j` stops" means that it stops on the input `0`.

Let `T` be the set of all `2ʲ` such that program number `j` stops (`haltSet`).  A program can list
`T` (`rePred_haltSet`).  Suppose that `S = ⟨a, b, c | c commutes with bᵗ a b⁻ᵗ for t in T⟩` lies in
a finitely presented group, and take the list of `exists_marking`.

For program number `j` use the cards with `2ʲ⁺¹` places and the turn at place `2ʲ`.
Since `2ⁱ` is `2ʲ` modulo `2ʲ⁺¹` only for `i = j`, the choice is a shadow exactly if program `j`
does not stop.  The value tables of the chosen permutations can be computed from `j`
(`exists_code`), and so no program can decide which choices are shadows (`exists_reduction`,
`not_computable`).
-/

@[expose] public section

set_option autoImplicit false

namespace ComputableFiniteQuotients
namespace FiniteShadows
namespace Program

open Cards

/-! ## Numbers for cards -/

/-- The number of a card: `a + 3 x` for card `a` at place `x`. -/
def pos {n : ℕ} (p : Fin n × Fin 3) : ℕ := p.2 + 3 * p.1

theorem pos_mk {n : ℕ} (x : Fin n) (a : Fin 3) : pos (x, a) = (a : ℕ) + 3 * (x : ℕ) := rfl

theorem card_div (a : Fin 3) (m : ℕ) : ((a : ℕ) + 3 * m) / 3 = m := by
  have h := a.isLt
  omega

theorem card_mod (a : Fin 3) (m : ℕ) : ((a : ℕ) + 3 * m) % 3 = a := by
  have h := a.isLt
  omega

theorem pos_div {n : ℕ} (p : Fin n × Fin 3) : pos p / 3 = p.1 := card_div p.2 p.1

theorem pos_mod {n : ℕ} (p : Fin n × Fin 3) : pos p % 3 = p.2 := card_mod p.2 p.1

theorem primrec_two_pow : Primrec fun j : ℕ ↦ 2 ^ j :=
  (Primrec.nat_rec₁ 1 ((Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂)).of_eq fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg (fun x ↦ 2 * x) ih).trans (pow_succ' 2 n).symm

theorem primrec_places : Primrec fun j : ℕ ↦ 2 ^ (j + 1) := primrec_two_pow.comp Primrec.succ

/-- The value of the exchange at place `0`. -/
def flipVal (x : ℕ) : ℕ := if x / 3 = 0 then (3 - x % 3) % 3 + 3 * (x / 3) else x

/-- The value of the turn of the circle. -/
def stepVal (n x : ℕ) : ℕ := x % 3 + 3 * ((x / 3 + 1 % n) % n)

/-- The value of the turn of the circle backwards. -/
def backVal (n x : ℕ) : ℕ := x % 3 + 3 * ((x / 3 + (n - 1)) % n)

/-- The value of the turn of the three cards at place `k` by the amount `m`. -/
def rotVal (k m x : ℕ) : ℕ := if x / 3 = k then (x % 3 + m) % 3 + 3 * (x / 3) else x

theorem pos_flip {n : ℕ} [NeZero n] (p : Fin n × Fin 3) :
    pos (flipAt (0 : Fin n) p) = flipVal (pos p) := by
  have h3 : ∀ a : Fin 3, ((-a : Fin 3) : ℕ) = (3 - (a : ℕ)) % 3 := by decide
  rw [flipVal, pos_div, pos_mod, flipAt_apply]
  by_cases h : p.1 = 0
  · have h' : (p.1 : ℕ) = 0 := by rw [h, val_zero]
    rw [ite_eq_left h', ite_eq_left h, pos_mk, h3]
  · have h' : ¬ (p.1 : ℕ) = 0 := fun h0 ↦ h (Fin.ext (by rw [h0, val_zero]))
    rw [ite_eq_right h', ite_eq_right h]

theorem pos_step {n : ℕ} [NeZero n] (p : Fin n × Fin 3) :
    pos (step n p) = stepVal n (pos p) := by
  rw [stepVal, pos_div, pos_mod, step_apply, pos_mk, Fin.val_add, Fin.val_one']

theorem pos_step_inv {n : ℕ} [NeZero n] (p : Fin n × Fin 3) :
    pos ((step n)⁻¹ p) = backVal n (pos p) := by
  obtain ⟨q, rfl⟩ := (step n).surjective p
  have hq := q.1.isLt
  have h : (((q.1 : ℕ) + 1 % n) % n + (n - 1)) % n = q.1 := by
    rw [Nat.add_mod_mod, Nat.mod_add_mod, show (q.1 : ℕ) + 1 + (n - 1) = q.1 + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hq]
  have e : (step n)⁻¹ (step n q) = q := (step n).symm_apply_apply q
  rw [e, pos_step, stepVal, backVal, pos_div, pos_mod, card_div, card_mod,
    h, pos]

theorem pos_rot {n : ℕ} [NeZero n] (t : ℕ) (p : Fin n × Fin 3) :
    pos (rot (mark (place n t)) p) = rotVal (t % n) 1 (pos p) := by
  have h3 : ∀ a : Fin 3, ((a + 1 : Fin 3) : ℕ) = ((a : ℕ) + 1) % 3 := by decide
  rw [rotVal, pos_div, pos_mod, rot_apply, mark_apply]
  by_cases h : p.1 = place n t
  · have h' : (p.1 : ℕ) = t % n := congrArg Fin.val h
    rw [ite_eq_left h', ite_eq_left h, pos_mk, h3]
  · have h' : ¬ (p.1 : ℕ) = t % n := fun h0 ↦ h (Fin.ext h0)
    rw [ite_eq_right h', ite_eq_right h, add_zero]

theorem pos_rot_inv {n : ℕ} [NeZero n] (t : ℕ) (p : Fin n × Fin 3) :
    pos ((rot (mark (place n t)))⁻¹ p) = rotVal (t % n) 2 (pos p) := by
  obtain ⟨q, rfl⟩ := (rot (mark (place n t))).surjective p
  have hq := q.2.isLt
  have e : (rot (mark (place n t)))⁻¹ (rot (mark (place n t)) q) = q :=
    (rot (mark (place n t))).symm_apply_apply q
  rw [e, pos_rot, rotVal, rotVal, pos_div, pos_mod]
  by_cases h : (q.1 : ℕ) = t % n
  · have h1 : (((q.2 : ℕ) + 1) % 3 + 3 * (q.1 : ℕ)) / 3 = q.1 := by omega
    have h2 : (((q.2 : ℕ) + 1) % 3 + 3 * (q.1 : ℕ)) % 3 = ((q.2 : ℕ) + 1) % 3 := by omega
    rw [ite_eq_left h, h1, h2, ite_eq_left h, pos]
    omega
  · rw [ite_eq_right h, pos_div, ite_eq_right h]

theorem primrec_flipVal : Primrec flipVal :=
  (Primrec.ite (Primrec.eq.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 3))
      (Primrec.const 0))
    (Primrec.nat_add.comp
      (Primrec.nat_mod.comp (Primrec.nat_sub.comp (Primrec.const 3)
        (Primrec.nat_mod.comp Primrec.id (Primrec.const 3))) (Primrec.const 3))
      (Primrec.nat_mul.comp (Primrec.const 3)
        (Primrec.nat_div.comp Primrec.id (Primrec.const 3))))
    Primrec.id).of_eq fun _ ↦ rfl

theorem primrec_stepVal : Primrec₂ stepVal :=
  (Primrec.nat_add.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 3))
    (Primrec.nat_mul.comp (Primrec.const 3)
      (Primrec.nat_mod.comp
        (Primrec.nat_add.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 3))
          (Primrec.nat_mod.comp (Primrec.const 1) Primrec.fst))
        Primrec.fst))).to₂

theorem primrec_backVal : Primrec₂ backVal :=
  (Primrec.nat_add.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 3))
    (Primrec.nat_mul.comp (Primrec.const 3)
      (Primrec.nat_mod.comp
        (Primrec.nat_add.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 3))
          (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)))
        Primrec.fst))).to₂

theorem primrec_rotVal (m : ℕ) : Primrec₂ fun k x ↦ rotVal k m x :=
  (Primrec.ite (Primrec.eq.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 3)) Primrec.fst)
    (Primrec.nat_add.comp
      (Primrec.nat_mod.comp (Primrec.nat_add.comp
        (Primrec.nat_mod.comp Primrec.snd (Primrec.const 3)) (Primrec.const m)) (Primrec.const 3))
      (Primrec.nat_mul.comp (Primrec.const 3)
        (Primrec.nat_div.comp Primrec.snd (Primrec.const 3))))
    Primrec.snd).to₂

/-! ## The question for program number `j` -/

/-- The three permutations for program number `j`: there are `2ʲ⁺¹` places, and the turn is at
place `2ʲ`. -/
def deck (j : ℕ) : Fin 3 → Equiv.Perm (Fin (2 ^ (j + 1)) × Fin 3) :=
  three (place (2 ^ (j + 1)) (2 ^ j))

theorem primrec_place : Primrec fun j : ℕ ↦ 2 ^ j % 2 ^ (j + 1) :=
  Primrec.nat_mod.comp primrec_two_pow primrec_places

/-- For a fixed word in the three permutations, a program computes its values from `j`. -/
theorem exists_value (w : FreeGroup (Fin 3)) :
    ∃ F : ℕ → ℕ → ℕ, Primrec₂ F ∧ ∀ (j : ℕ) (p : Fin (2 ^ (j + 1)) × Fin 3),
      pos ((FreeGroup.lift (deck j) w) p) = F j (pos p) := by
  induction w using FreeGroup.induction_on with
  | one =>
    refine ⟨fun _ x ↦ x, Primrec₂.right, fun j p ↦ ?_⟩
    rw [map_one, Equiv.Perm.one_apply]
  | of k =>
    match k with
    | 0 =>
      refine ⟨fun _ x ↦ flipVal x, primrec_flipVal.comp₂ Primrec₂.right, fun j p ↦ ?_⟩
      rw [FreeGroup.lift_apply_of]
      exact pos_flip p
    | 1 =>
      refine ⟨fun j x ↦ stepVal (2 ^ (j + 1)) x,
        primrec_stepVal.comp₂ (primrec_places.comp₂ Primrec₂.left) Primrec₂.right,
        fun j p ↦ ?_⟩
      rw [FreeGroup.lift_apply_of]
      exact pos_step p
    | 2 =>
      refine ⟨fun j x ↦ rotVal (2 ^ j % 2 ^ (j + 1)) 1 x,
        (primrec_rotVal 1).comp₂ (primrec_place.comp₂ Primrec₂.left) Primrec₂.right,
        fun j p ↦ ?_⟩
      rw [FreeGroup.lift_apply_of]
      exact pos_rot (2 ^ j) p
  | inv_of k _ =>
    match k with
    | 0 =>
      refine ⟨fun _ x ↦ flipVal x, primrec_flipVal.comp₂ Primrec₂.right, fun j p ↦ ?_⟩
      rw [map_inv, FreeGroup.lift_apply_of]
      exact pos_flip p
    | 1 =>
      refine ⟨fun j x ↦ backVal (2 ^ (j + 1)) x,
        primrec_backVal.comp₂ (primrec_places.comp₂ Primrec₂.left) Primrec₂.right,
        fun j p ↦ ?_⟩
      rw [map_inv, FreeGroup.lift_apply_of]
      exact pos_step_inv p
    | 2 =>
      refine ⟨fun j x ↦ rotVal (2 ^ j % 2 ^ (j + 1)) 2 x,
        (primrec_rotVal 2).comp₂ (primrec_place.comp₂ Primrec₂.left) Primrec₂.right,
        fun j p ↦ ?_⟩
      rw [map_inv, FreeGroup.lift_apply_of]
      exact pos_rot_inv (2 ^ j) p
  | mul x y hx hy =>
    obtain ⟨F, hF, h1⟩ := hx
    obtain ⟨G, hG, h2⟩ := hy
    refine ⟨fun j m ↦ F j (G j m), hF.comp₂ Primrec₂.left hG, fun j p ↦ ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply, h1, h2]

/-- The cards, numbered from `0` to `3 · 2ʲ⁺¹ - 1`. -/
def number (j : ℕ) : Equiv.Perm (Fin (2 ^ (j + 1)) × Fin 3) →*
    Equiv.Perm (Fin (2 ^ (j + 1) * 3)) :=
  (finProdFinEquiv : Fin (2 ^ (j + 1)) × Fin 3 ≃ Fin (2 ^ (j + 1) * 3)).permCongrHom.toMonoidHom

theorem number_injective (j : ℕ) : Function.Injective (number j) :=
  (finProdFinEquiv : Fin (2 ^ (j + 1)) × Fin 3 ≃ Fin (2 ^ (j + 1) * 3)).permCongrHom.injective

/-- For fixed words, a program computes the list of value tables from `j`. -/
theorem exists_code {r : ℕ} (w : Fin r → FreeGroup (Fin 3)) :
    ∃ c : ℕ → List (List ℕ), Primrec c ∧
      ∀ j, c j = permCode fun i ↦ number j (FreeGroup.lift (deck j) (w i)) := by
  choose F hF hFv using fun i ↦ exists_value (w i)
  refine ⟨fun j ↦ List.ofFn fun i ↦ (List.range (2 ^ (j + 1) * 3)).map (F i j),
    Primrec.list_ofFn fun i ↦ Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_mul.comp primrec_places (Primrec.const 3))) (hF i),
    fun j ↦ ?_⟩
  change (List.ofFn fun i ↦ (List.range (2 ^ (j + 1) * 3)).map (F i j)) =
    List.ofFn fun i ↦ List.ofFn fun x ↦ ((number j (FreeGroup.lift (deck j) (w i)) x : Fin _) : ℕ)
  refine congrArg List.ofFn (funext fun i ↦ List.ext_getElem (by simp) fun x h1 h2 ↦ ?_)
  have hx : x < 2 ^ (j + 1) * 3 := by simpa using h1
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have h3 : pos (finProdFinEquiv.symm (⟨x, hx⟩ : Fin (2 ^ (j + 1) * 3))) = x :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply (⟨x, hx⟩ : Fin (2 ^ (j + 1) * 3)))
  have h4 := hFv i j (finProdFinEquiv.symm (⟨x, hx⟩ : Fin (2 ^ (j + 1) * 3)))
  rw [h3] at h4
  exact h4.symm

/-! ## The programs that stop -/

open Nat.Partrec (Code)

/-- A search over codes: if a program decides `g a b = true`, then a program can list the `a` for
which there is such a `b`. -/
theorem rePred_exists {α β : Type} [Primcodable α] [Primcodable β] {g : α → β → Bool}
    (hg : Primrec₂ g) : REPred fun a ↦ ∃ b, g a b = true := by
  have h : Primrec₂ fun (a : α) (n : ℕ) ↦
      ((Encodable.decode n : Option β).map (g a)).getD false :=
    (Primrec.option_getD.comp
      (Primrec.option_map (Primrec.decode.comp Primrec.snd)
        (hg.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)
      (Primrec.const false)).to₂
  refine (Partrec.rfind h.to_comp.partrec₂).dom_re.of_eq fun a ↦ ?_
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨n, hn, -⟩
    have h1 : ((Encodable.decode n : Option β).map (g a)).getD false = true :=
      (Part.mem_some_iff.mp hn).symm
    rcases hd : (Encodable.decode n : Option β) with _ | b
    · rw [hd] at h1
      exact absurd h1 Bool.false_ne_true
    · rw [hd] at h1
      exact ⟨b, h1⟩
  · rintro ⟨b, hb⟩
    have h1 : ((Encodable.decode (Encodable.encode b) : Option β).map (g a)).getD false = true := by
      rw [Encodable.encodek]
      exact hb
    exact ⟨Encodable.encode b, Part.mem_some_iff.mpr h1.symm, fun _ ↦ trivial⟩

/-- The set of all `2ʲ` such that program number `j` stops on the input `0`. -/
def haltSet : Set ℕ := {t | ∃ a : Code, (Code.eval a 0).Dom ∧ t = 2 ^ Encodable.encode a}

/-- A program can list `haltSet`. -/
theorem rePred_haltSet : REPred fun t ↦ t ∈ haltSet := by
  obtain ⟨F, hF, hFa⟩ := Higman.exists_primrec_of_rePred (ComputablePred.halting_problem_re 0)
  have hg : Primrec₂ fun (t : ℕ) (q : Code × ℕ) ↦
      F q.1 q.2 && decide (t = 2 ^ Encodable.encode q.1) :=
    (Primrec.and.comp
      (hF.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.eq.comp Primrec.fst
        (primrec_two_pow.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd)))).decide).to₂
  refine (rePred_exists hg).of_eq fun t ↦ ?_
  constructor
  · rintro ⟨⟨a, n⟩, h⟩
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true_iff).mp h
    exact ⟨a, (hFa a).mpr ⟨n, h1⟩, of_decide_eq_true h2⟩
  · rintro ⟨a, ha, ht⟩
    obtain ⟨n, hn⟩ := (hFa a).mp ha
    exact ⟨(a, n), (Bool.and_eq_true_iff).mpr ⟨hn, decide_eq_true ht⟩⟩

theorem two_pow_mod_eq {i j : ℕ} (h : 2 ^ i % 2 ^ (j + 1) = 2 ^ j % 2 ^ (j + 1)) : i = j := by
  have h2 : 1 < 2 := one_lt_two
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right h2 (Nat.lt_succ_self j))] at h
  rcases Nat.lt_or_ge j i with hij | hij
  · rw [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hij)] at h
    exact absurd h.symm (pow_ne_zero j two_ne_zero)
  · rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right h2 (Nat.lt_succ_of_le hij))] at h
    exact Nat.pow_right_injective le_rfl h

/-- Place `2ʲ` is free of exchanges exactly if program number `j` does not stop. -/
theorem place_free_iff (a : Code) :
    (∀ t ∈ haltSet, place (2 ^ (Encodable.encode a + 1)) t ≠
      place (2 ^ (Encodable.encode a + 1)) (2 ^ Encodable.encode a)) ↔
      ¬ (Code.eval a 0).Dom := by
  constructor
  · exact fun h ha ↦ h _ ⟨a, ha, rfl⟩ rfl
  · rintro h _ ⟨b, hb, rfl⟩ hp
    have h0 : 2 ^ Encodable.encode b % 2 ^ (Encodable.encode a + 1) =
        2 ^ Encodable.encode a % 2 ^ (Encodable.encode a + 1) := congrArg Fin.val hp
    have h1 : b = a := Encodable.encode_injective (two_pow_mod_eq h0)
    exact h (h1 ▸ hb)

/-- No program decides from the number of a program that it does not stop. -/
theorem not_computable {f : ℕ → Bool} (hf : Computable f) :
    ¬ ∀ a : Code, f (Encodable.encode a) = true ↔ ¬ (Code.eval a 0).Dom := by
  intro h
  have h1 : ComputablePred fun a : Code ↦ f (Encodable.encode a) = true :=
    ComputablePred.computable_iff.mpr ⟨fun a ↦ f (Encodable.encode a),
      hf.comp Computable.encode, rfl⟩
  refine ComputablePred.halting_problem 0 (h1.not.of_eq fun a ↦ ?_)
  rw [h, not_not]

/-- **The reduction.**  If the group `S` for the programs that stop lies in a finitely presented
group, then there are a finite list `g` in `F₂ × F₂` and a program that turns every `j` into the
value tables of a choice of permutations, such that the choice is a shadow of `g` exactly if program
number `j` does not stop. -/
theorem exists_reduction {W : Type} [Group W] [Group.IsFinitelyPresented W]
    (i : Secret haltSet →* W) (hi : Function.Injective i) :
    ∃ (r : ℕ) (g : Fin r → FreeGroup (Fin 2) × FreeGroup (Fin 2)) (c : ℕ → List (List ℕ))
      (d : (j : ℕ) → Fin r → Equiv.Perm (Fin (2 ^ (j + 1) * 3))),
      Primrec c ∧ (∀ j, c j = permCode (d j)) ∧
        ∀ a : Code, IsShadow g (d (Encodable.encode a)) ↔ ¬ (Code.eval a 0).Dom := by
  obtain ⟨r, g, w, h⟩ := exists_marking i hi
  obtain ⟨c, hc, hcv⟩ := exists_code w
  refine ⟨r, g, c, fun j i ↦ number j (FreeGroup.lift (deck j) (w i)), hc, hcv, fun a ↦ ?_⟩
  exact (isShadow_map_right (number _) (number_injective _)).trans
    ((isShadow_cards_iff g w h _).trans (place_free_iff a))

end Program
end FiniteShadows
end ComputableFiniteQuotients
