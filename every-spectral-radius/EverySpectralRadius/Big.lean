/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EverySpectralRadius.Rad
public import Mathlib

/-!
# The groups of the construction

`FF` is the free group on 32 letters. The element `gk k` is the positive word whose letters are the
digits of `k + 1` in base 32; its length is `len k`. One large group `LL` contains all groups of the
construction: an element is a function `ℕ → FF → Perm (Fin 4)` (lamps in the levels `k`, at the places
`p`) together with a shift in `FF`.

For a set `I` of numbers let `lampI I` be the lamp configuration which has the reflection `σ` at the
place `1` in every level, and the reflection `τ` at the place `gk k` in every level `k ∉ I`. The two
reflections generate a dihedral group of order eight. The law `AI I` makes one of 65 steps with equal
probability: `lampI I`, or a shift by one of the 32 letters or their inverses.

The more numbers belong to `I`, the more words have the product `1`. The new words are those of
`Split`: the walk in `FF` runs four times between two places at distance `gk k`
(`exists_split`). For every `k` there is a word of length `4 * len k + 4` whose product is `1` if and
only if `k ∈ I` (`ev_cw`).
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace EverySpectralRadius

/-! ### Two reflections of a square -/

/-- A reflection of the square `0, 1, 2, 3` in a diagonal. -/
def σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2

/-- A reflection of the square `0, 1, 2, 3` in a line through the middle of two sides. -/
def τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

theorem σ_mul_self : σ * σ = 1 := Equiv.swap_mul_self _ _

theorem τ_mul_self : τ * τ = 1 := by decide

theorem sign_σ : Equiv.Perm.sign σ = -1 := Equiv.Perm.sign_swap (by decide)

theorem sign_τ : Equiv.Perm.sign τ = 1 := by
  unfold τ
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
  exact Int.units_mul_self _

theorem τσ_mul_self_ne : τ * σ * (τ * σ) ≠ 1 := by decide

/-- The product of a word in two letters; `true` stands for `σ` and `false` for `t`. -/
def val (t : Equiv.Perm (Fin 4)) (l : List Bool) : Equiv.Perm (Fin 4) :=
  (l.map fun b => cond b σ t).prod

theorem val_cons (t : Equiv.Perm (Fin 4)) (b : Bool) (l : List Bool) :
    val t (b :: l) = cond b σ t * val t l := by
  unfold val; rw [List.map_cons, List.prod_cons]

theorem sign_val_eq_one_iff {t : Equiv.Perm (Fin 4)} (ht : Equiv.Perm.sign t = 1) (l : List Bool) :
    Equiv.Perm.sign (val t l) = 1 ↔ Even (l.count true) := by
  induction l with
  | nil => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => Equiv.Perm.sign_one⟩
  | cons b l ih =>
    rw [val_cons, Equiv.Perm.sign_mul]
    cases b with
    | true =>
      rw [Bool.cond_true, sign_σ, List.count_cons_self, Nat.even_add_one, ← ih]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (val t l)) with h | h <;> rw [h] <;> decide
    | false => rw [Bool.cond_false, ht, one_mul, List.count_cons_of_ne (by simp), ih]

theorem even_count {t : Equiv.Perm (Fin 4)} (ht : Equiv.Perm.sign t = 1) {l : List Bool}
    (h : val t l = 1) : Even (l.count true) :=
  (sign_val_eq_one_iff ht l).1 (by rw [h, Equiv.Perm.sign_one])

/-- A word without the pattern `x y` has all letters `y` in front. -/
theorem eq_of_not_two {x : Bool} (l : List Bool) (h : ¬ [x, !x].Sublist l) :
    ∃ a b, l = List.replicate a (!x) ++ List.replicate b x := by
  induction l with
  | nil => exact ⟨0, 0, rfl⟩
  | cons c l ih =>
    by_cases hc : c = x
    · subst hc
      have h1 : ∀ d ∈ l, d = c := by
        intro d hd
        by_contra h2
        have h3 : d = !c := by cases c <;> cases d <;> simp_all
        subst h3
        exact h ((List.singleton_sublist.2 hd).cons_cons c)
      refine ⟨0, l.length + 1, ?_⟩
      rw [List.replicate_zero, List.nil_append, List.replicate_succ,
        ← List.eq_replicate_iff.2 ⟨rfl, h1⟩]
    · have h3 : c = !x := by cases c <;> cases x <;> simp_all
      subst h3
      obtain ⟨a, b, h4⟩ := ih fun h5 => h (h5.cons _)
      exact ⟨a + 1, b, by rw [h4, List.replicate_succ, List.cons_append]⟩

/-- A word without the pattern `y x y` consists of at most three blocks. -/
theorem eq_of_not_three {x : Bool} (l : List Bool) (h : ¬ [!x, x, !x].Sublist l) :
    ∃ a b c, l = List.replicate a x ++ (List.replicate b (!x) ++ List.replicate c x) := by
  induction l with
  | nil => exact ⟨0, 0, 0, rfl⟩
  | cons d l ih =>
    by_cases hd : d = x
    · subst hd
      obtain ⟨a, b, c, h4⟩ := ih fun h5 => h (h5.cons _)
      exact ⟨a + 1, b, c, by rw [h4, List.replicate_succ, List.cons_append]⟩
    · have h3 : d = !x := by cases d <;> cases x <;> simp_all
      subst h3
      obtain ⟨b, c, h4⟩ := eq_of_not_two l fun h5 => h (h5.cons_cons _)
      exact ⟨0, b + 1, c, by
        rw [h4, List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append]⟩

theorem val_replicate (t : Equiv.Perm (Fin 4)) (n : ℕ) (b : Bool) :
    val t (List.replicate n b) = (cond b σ t) ^ n := by
  unfold val; rw [List.map_replicate, List.prod_replicate]

theorem val_append (t : Equiv.Perm (Fin 4)) (l l' : List Bool) :
    val t (l ++ l') = val t l * val t l' := by
  unfold val; rw [List.map_append, List.prod_append]

theorem pow_even {t : Equiv.Perm (Fin 4)} (ht : t * t = 1) {n : ℕ} (h : Even n) : t ^ n = 1 := by
  obtain ⟨m, rfl⟩ := h
  rw [← two_mul, pow_mul, pow_two, ht, one_pow]

/-- If both letters occur an even number of times and the product is not `1`, then the word contains
the pattern `x y x y` for one of the two letters `x`. -/
theorem exists_pattern (l : List Bool) (h1 : Even (l.count true)) (h2 : Even (l.count false))
    (h : val τ l ≠ 1) : ∃ x : Bool, [x, !x, x, !x].Sublist l := by
  by_contra! h3
  apply h
  cases l with
  | nil => rfl
  | cons x l =>
    obtain ⟨a, b, c, rfl⟩ := eq_of_not_three (x := x) l fun h4 => h3 x (h4.cons_cons x)
    have hx : ∀ y : Bool, Even ((x :: (List.replicate a x ++
        (List.replicate b (!x) ++ List.replicate c x))).count y) := by
      intro y; cases y
      · exact h2
      · exact h1
    have e1 := hx x
    have e2 := hx (!x)
    have ne1 : (x == !x) = false := by cases x <;> rfl
    have ne2 : ((!x) == x) = false := by cases x <;> rfl
    rw [List.count_cons, List.count_append, List.count_append, List.count_replicate,
      List.count_replicate, List.count_replicate] at e1 e2
    simp only [beq_self_eq_true, ne1, ne2, ite_true, Bool.false_eq_true, ite_false] at e1 e2
    have hsq : ∀ y : Bool, cond y σ τ * cond y σ τ = 1 := by
      intro y; cases y
      · exact τ_mul_self
      · exact σ_mul_self
    have e3 : Even b := by simpa using e2
    have e4 : Even (1 + a + c) := by
      have : a + (0 + c) + 1 = 1 + a + c := by ring
      rwa [this] at e1
    rw [val_cons, val_append, val_append, val_replicate, val_replicate, val_replicate,
      pow_even (hsq (!x)) e3, one_mul, ← pow_add, ← pow_succ']
    have : a + c + 1 = 1 + a + c := by ring
    rw [this]
    exact pow_even (hsq x) e4

/-! ### The free group and its positive words -/

/-- The free group on 32 letters. -/
abbrev FF := FreeGroup (Fin 32)

/-- The names of the steps: `none` for the lamps, the others for the letters and their inverses. -/
abbrev J := Option (Fin 32 × Bool)

/-- The shift of a step. -/
def bl : J → FF
  | none => 1
  | some p => FreeGroup.mk [p]

/-- The shift of a word. -/
def bt (s : List J) : FF := (s.map bl).prod

theorem bt_nil : bt [] = 1 := rfl

theorem bt_cons (j : J) (s : List J) : bt (j :: s) = bl j * bt s := by
  unfold bt; rw [List.map_cons, List.prod_cons]

theorem bt_append (s t : List J) : bt (s ++ t) = bt s * bt t := by
  unfold bt; rw [List.map_append, List.prod_append]

/-- The digits of `k + 1` in base 32, as positive letters. -/
def gw (k : ℕ) : List (Fin 32 × Bool) :=
  (Nat.digits 32 (k + 1)).map fun d => (Fin.ofNat 32 d, true)

/-- The positive word that belongs to the number `k`. -/
def gk (k : ℕ) : FF := FreeGroup.mk (gw k)

/-- The number of digits of `k + 1` in base 32. -/
def len (k : ℕ) : ℕ := (Nat.digits 32 (k + 1)).length

theorem isReduced_of_pos (l : List (Fin 32 × Bool)) (h : ∀ a ∈ l, a.2 = true) :
    FreeGroup.IsReduced l := by
  induction l with
  | nil => exact FreeGroup.IsReduced.nil
  | cons a l ih =>
    cases l with
    | nil => exact FreeGroup.IsReduced.singleton
    | cons b l =>
      refine FreeGroup.isReduced_cons_cons.2 ⟨fun _ => ?_, ih fun c hc => h c (by simp [hc])⟩
      rw [h a (by simp), h b (by simp)]

theorem gw_pos (k : ℕ) : ∀ a ∈ gw k, a.2 = true := by
  intro a ha
  obtain ⟨d, _, rfl⟩ := List.mem_map.1 ha
  rfl

theorem gw_length (k : ℕ) : (gw k).length = len k := List.length_map _

theorem len_pos (k : ℕ) : 0 < len k := by
  refine List.length_pos_iff.2 ?_
  rw [Ne, Nat.digits_eq_nil_iff_eq_zero]
  exact Nat.succ_ne_zero k

theorem norm_mk_pos (l : List (Fin 32 × Bool)) (h : ∀ a ∈ l, a.2 = true) :
    (FreeGroup.mk l).norm = l.length := by
  rw [FreeGroup.norm, FreeGroup.toWord_mk, (isReduced_of_pos l h).reduce_eq]

theorem norm_gk (k : ℕ) : (gk k).norm = len k := by
  rw [gk, norm_mk_pos _ (gw_pos k), gw_length]

theorem gk_ne_one (k : ℕ) : gk k ≠ 1 := by
  intro h
  have h1 := norm_gk k
  rw [h, FreeGroup.norm_one] at h1
  exact absurd h1.symm (len_pos k).ne'

theorem gk_mul_ne_one (j k : ℕ) : gk j * gk k ≠ 1 := by
  intro h
  have h1 : (gk j * gk k).norm = (gw j ++ gw k).length := by
    rw [gk, gk, FreeGroup.mul_mk]
    refine norm_mk_pos _ fun a ha => ?_
    rcases List.mem_append.1 ha with h2 | h2
    · exact gw_pos j a h2
    · exact gw_pos k a h2
  rw [h, FreeGroup.norm_one, List.length_append, gw_length] at h1
  have := len_pos j
  omega

theorem gk_injective : Function.Injective gk := by
  have key : ∀ k, ((gk k).toWord.map fun a => (a.1 : ℕ)) = Nat.digits 32 (k + 1) := by
    intro k
    rw [gk, FreeGroup.toWord_mk, (isReduced_of_pos _ (gw_pos k)).reduce_eq, gw, List.map_map]
    conv_rhs => rw [← List.map_id (Nat.digits 32 (k + 1))]
    refine List.map_congr_left fun d hd => ?_
    show d % 32 = d
    exact Nat.mod_eq_of_lt (Nat.digits_lt_base (by norm_num) hd)
  intro j k h
  have h1 := key j
  rw [h, key k] at h1
  have h2 := Nat.digits_inj_iff.1 h1
  omega

/-! ### The large group -/

/-- Lamps in all levels at all places of the free group, and a shift. -/
@[ext] structure LL where
  /-- the state of the lamps -/
  f : ℕ → FF → Equiv.Perm (Fin 4)
  /-- the shift -/
  b : FF

namespace LL

instance : Mul LL := ⟨fun x y => ⟨fun k p => x.f k p * y.f k (x.b⁻¹ * p), x.b * y.b⟩⟩

instance : One LL := ⟨⟨fun _ _ => 1, 1⟩⟩

instance : Inv LL := ⟨fun x => ⟨fun k p => (x.f k (x.b * p))⁻¹, x.b⁻¹⟩⟩

theorem mul_f (x y : LL) (k : ℕ) (p : FF) : (x * y).f k p = x.f k p * y.f k (x.b⁻¹ * p) := rfl

theorem mul_b (x y : LL) : (x * y).b = x.b * y.b := rfl

theorem one_f (k : ℕ) (p : FF) : (1 : LL).f k p = 1 := rfl

theorem one_b : (1 : LL).b = 1 := rfl

theorem inv_f (x : LL) (k : ℕ) (p : FF) : (x⁻¹).f k p = (x.f k (x.b * p))⁻¹ := rfl

theorem inv_b (x : LL) : (x⁻¹).b = x.b⁻¹ := rfl

theorem ext' {x y : LL} (h1 : ∀ k p, x.f k p = y.f k p) (h2 : x.b = y.b) : x = y :=
  LL.ext (funext fun k => funext fun p => h1 k p) h2

instance : Group LL where
  mul_assoc x y z := by
    refine ext' (fun k p => ?_) (mul_assoc _ _ _)
    rw [mul_f, mul_f, mul_f, mul_f, mul_b, mul_inv_rev, mul_assoc, mul_assoc]
  one_mul x := by
    refine ext' (fun k p => ?_) (one_mul _)
    rw [mul_f, one_f, one_b, inv_one, one_mul, one_mul]
  mul_one x := by
    refine ext' (fun k p => ?_) (mul_one _)
    rw [mul_f, one_f, mul_one]
  inv_mul_cancel x := by
    refine ext' (fun k p => ?_) (inv_mul_cancel _)
    rw [mul_f, inv_f, inv_b, inv_inv, inv_mul_cancel, one_f]

/-- A shift. -/
def sh (x : FF) : LL := ⟨fun _ _ => 1, x⟩

theorem sh_mul (x y : FF) : sh x * sh y = sh (x * y) :=
  ext' (fun k p => by rw [mul_f]; exact one_mul _) rfl

theorem sh_inv (x : FF) : (sh x)⁻¹ = sh x⁻¹ :=
  ext' (fun k p => by rw [inv_f]; exact inv_one) rfl

end LL

open LL

open Classical in
/-- The second reflection, switched off in the levels of `I`. -/
noncomputable def tI (I : Set ℕ) (k : ℕ) : Equiv.Perm (Fin 4) := if k ∈ I then 1 else τ

theorem tI_mul_self (I : Set ℕ) (k : ℕ) : tI I k * tI I k = 1 := by
  unfold tI; split_ifs
  · exact one_mul _
  · exact τ_mul_self

theorem sign_tI (I : Set ℕ) (k : ℕ) : Equiv.Perm.sign (tI I k) = 1 := by
  unfold tI; split_ifs
  · exact Equiv.Perm.sign_one
  · exact sign_τ

/-- The lamps that one step of the walk switches. -/
noncomputable def lampI (I : Set ℕ) : LL :=
  ⟨fun k p => if p = 1 then σ else if p = gk k then tI I k else 1, 1⟩

theorem lampI_f (I : Set ℕ) (k : ℕ) (p : FF) :
    (lampI I).f k p = if p = 1 then σ else if p = gk k then tI I k else 1 := rfl

theorem lampI_b (I : Set ℕ) : (lampI I).b = 1 := rfl

theorem lampI_f_sq (I : Set ℕ) (k : ℕ) (p : FF) : (lampI I).f k p * (lampI I).f k p = 1 := by
  rw [lampI_f]; split_ifs
  · exact σ_mul_self
  · exact tI_mul_self I k
  · exact one_mul _

theorem lampI_inv (I : Set ℕ) : (lampI I)⁻¹ = lampI I := by
  refine ext' (fun k p => ?_) (by rw [inv_b, lampI_b, inv_one])
  rw [inv_f, lampI_b, one_mul]
  exact inv_eq_of_mul_eq_one_right (lampI_f_sq I k p)

/-- The steps. -/
noncomputable def gen (I : Set ℕ) : J → LL
  | none => lampI I
  | some p => sh (bl (some p))

theorem gen_b (I : Set ℕ) (j : J) : (gen I j).b = bl j := by
  cases j with
  | none => rfl
  | some p => rfl

theorem card_J : Fintype.card J = 65 := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

theorem AI_w_sum : ∑ _s : J, (1 / 65 : ℝ) = 1 := by
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_J]; norm_num

/-- The walk that belongs to the set `I`. -/
noncomputable def AI (I : Set ℕ) : Law LL :=
  Law.mk J (fun _ => 1 / 65) (gen I) (fun _ => by norm_num) AI_w_sum

theorem AI_ratl (I : Set ℕ) : Ratl (AI I) := fun _ => ⟨1 / 65, by
  show (1 / 65 : ℝ) = _
  norm_num⟩

theorem AI_symm (I : Set ℕ) : (AI I).Symm := by
  refine ⟨Equiv.optionCongr (Equiv.prodCongr (Equiv.refl _)
    ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩), fun j => ⟨rfl, ?_⟩⟩
  cases j with
  | none => exact (lampI_inv I).symm
  | some p =>
    obtain ⟨i, b⟩ := p
    show sh (FreeGroup.mk [(i, !b)]) = (sh (FreeGroup.mk [(i, b)]))⁻¹
    rw [sh_inv, FreeGroup.inv_mk]
    rfl

/-! ### The product of a word -/

/-- The product of a word. -/
noncomputable def ev (I : Set ℕ) (s : List J) : LL := (s.map (gen I)).prod

theorem ev_cons (I : Set ℕ) (j : J) (s : List J) : ev I (j :: s) = gen I j * ev I s := by
  unfold ev; rw [List.map_cons, List.prod_cons]

theorem ev_append (I : Set ℕ) (s t : List J) : ev I (s ++ t) = ev I s * ev I t := by
  unfold ev; rw [List.map_append, List.prod_append]

theorem ev_b (I : Set ℕ) (s : List J) : (ev I s).b = bt s := by
  induction s with
  | nil => rfl
  | cons j s ih => rw [ev_cons, mul_b, gen_b, ih, bt_cons]

/-- The word in the two reflections that the walk writes at the place `p` of a level with the element
`g`. The place is given relative to the position of the walk. -/
def rd (g : FF) : FF → List J → List Bool
  | _, [] => []
  | p, none :: s => if p = 1 then true :: rd g p s else if p = g then false :: rd g p s else rd g p s
  | p, some a :: s => rd g ((bl (some a))⁻¹ * p) s

/-- How often the walk switches the lamp at its own position while it is at the place `p`. -/
def ct : FF → List J → ℕ
  | _, [] => 0
  | p, none :: s => (if p = 1 then 1 else 0) + ct p s
  | p, some a :: s => ct ((bl (some a))⁻¹ * p) s

theorem ev_f (I : Set ℕ) (k : ℕ) (s : List J) (p : FF) :
    (ev I s).f k p = val (tI I k) (rd (gk k) p s) := by
  induction s generalizing p with
  | nil => rfl
  | cons j s ih =>
    rw [ev_cons, mul_f, gen_b, ih]
    cases j with
    | none =>
      show (lampI I).f k p * val (tI I k) (rd (gk k) ((1 : FF)⁻¹ * p) s) = val (tI I k)
        (if p = 1 then true :: rd (gk k) p s else
          if p = gk k then false :: rd (gk k) p s else rd (gk k) p s)
      rw [inv_one, one_mul, lampI_f]
      split_ifs
      · rw [val_cons, Bool.cond_true]
      · rw [val_cons, Bool.cond_false]
      · rw [one_mul]
    | some a => exact one_mul _

theorem count_true_rd (g : FF) (s : List J) (p : FF) : (rd g p s).count true = ct p s := by
  induction s generalizing p with
  | nil => rfl
  | cons j s ih =>
    cases j with
    | none =>
      show (if p = 1 then true :: rd g p s else if p = g then false :: rd g p s else
        rd g p s).count true = (if p = 1 then 1 else 0) + ct p s
      split_ifs
      · rw [List.count_cons_self, ih, add_comm]
      · rw [List.count_cons_of_ne (by simp), ih, zero_add]
      · rw [ih, zero_add]
    | some a => exact ih _

theorem count_false_rd {g : FF} (hg : g ≠ 1) (s : List J) (p : FF) :
    (rd g p s).count false = ct (p * g⁻¹) s := by
  induction s generalizing p with
  | nil => rfl
  | cons j s ih =>
    cases j with
    | none =>
      show (if p = 1 then true :: rd g p s else if p = g then false :: rd g p s else
        rd g p s).count false = (if p * g⁻¹ = 1 then 1 else 0) + ct (p * g⁻¹) s
      by_cases h1 : p = 1
      · have h2 : ¬ p * g⁻¹ = 1 := fun h => hg (by rw [← mul_inv_eq_one.1 h, h1])
        rw [ite_eq_left h1, ite_eq_right h2, List.count_cons_of_ne (by simp), ih, zero_add]
      · by_cases h2 : p = g
        · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (mul_inv_eq_one.2 h2), List.count_cons_self, ih, add_comm]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right fun h => h2 (mul_inv_eq_one.1 h), ih, zero_add]
    | some a =>
      have h := ih ((bl (some a))⁻¹ * p)
      rw [mul_assoc] at h
      exact h

/-! ### Words that become trivial -/

/-- The words that run from a place to its translate by `h`, back, there and back again. -/
def Split (h : FF) : Set (List J) :=
  {s | ∃ s0 s1 s2 s3 s4 : List J, s = s0 ++ s1 ++ s2 ++ s3 ++ s4 ∧ bt s1 = h ∧ bt s2 = h⁻¹ ∧
    bt s3 = h ∧ bt (s4 ++ s0) = h⁻¹}

/-- The places at which the two reflections are switched. -/
def pos (g : FF) (x : Bool) : FF := cond x 1 g

/-- Cut a word at the first letter of a pattern. -/
theorem cut {g : FF} {x : Bool} {l : List Bool} (s : List J) (p : FF)
    (h : (x :: l).Sublist (rd g p s)) : ∃ s0 s1 : List J, s = s0 ++ none :: s1 ∧
      (bt s0)⁻¹ * p = pos g x ∧ l.Sublist (rd g (pos g x) s1) := by
  induction s generalizing p with
  | nil => exact absurd h (by simp [rd])
  | cons j s ih =>
    cases j with
    | none =>
      have hrec : (x :: l).Sublist (rd g p s) → ∃ s0 s1 : List J, none :: s = s0 ++ none :: s1 ∧
          (bt s0)⁻¹ * p = pos g x ∧ l.Sublist (rd g (pos g x) s1) := by
        intro h1
        obtain ⟨s0, s1, h2, h3, h4⟩ := ih p h1
        refine ⟨none :: s0, s1, by rw [h2]; rfl, ?_, h4⟩
        have h5 : bt (none :: s0) = bt s0 := by rw [bt_cons]; exact one_mul _
        rw [h5, h3]
      have hhere : ∀ y : Bool, p = pos g y → (x :: l).Sublist (y :: rd g p s) →
          ∃ s0 s1 : List J, none :: s = s0 ++ none :: s1 ∧
          (bt s0)⁻¹ * p = pos g x ∧ l.Sublist (rd g (pos g x) s1) := by
        intro y hy h1
        rcases List.cons_sublist_cons'.1 h1 with h2 | ⟨h2, h3⟩
        · exact hrec h2
        · subst h2
          refine ⟨[], s, rfl, ?_, by rw [← hy]; exact h3⟩
          rw [bt_nil, inv_one, one_mul, hy]
      have h0 : (x :: l).Sublist (if p = 1 then true :: rd g p s else
          if p = g then false :: rd g p s else rd g p s) := h
      split_ifs at h0 with h1 h2
      · exact hhere true h1 h0
      · exact hhere false h2 h0
      · exact hrec h0
    | some a =>
      obtain ⟨s0, s1, h2, h3, h4⟩ := ih ((bl (some a))⁻¹ * p) h
      refine ⟨some a :: s0, s1, by rw [h2]; rfl, ?_, h4⟩
      rw [bt_cons, mul_inv_rev, mul_assoc, h3]

theorem mem_split_of_pattern {g : FF} {x : Bool} {s : List J} {p : FF}
    (hs : bt s = 1) (h : [x, !x, x, !x].Sublist (rd g p s)) :
    s ∈ Split (pos g x * (pos g (!x))⁻¹) := by
  obtain ⟨s0, t1, h1, _, h3⟩ := cut s p h
  obtain ⟨s1, t2, h4, h5, h6⟩ := cut t1 _ h3
  obtain ⟨s2, t3, h7, h8, h9⟩ := cut t2 _ h6
  obtain ⟨s3, t4, h10, h11, _⟩ := cut t3 _ h9
  have hn : ∀ t : List J, bt (none :: t) = bt t := fun t => by rw [bt_cons]; exact one_mul _
  have e1 : bt (none :: s1) = pos g x * (pos g (!x))⁻¹ := by
    rw [hn, ← h5, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  have e2 : bt (none :: s2) = (pos g x * (pos g (!x))⁻¹)⁻¹ := by
    rw [hn, ← h8]
    group
  have e3 : bt (none :: s3) = pos g x * (pos g (!x))⁻¹ := by
    rw [hn, ← h11, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  have e0 : s = s0 ++ (none :: s1) ++ (none :: s2) ++ (none :: s3) ++ (none :: t4) := by
    rw [h1, h4, h7, h10]; simp
  refine ⟨s0, none :: s1, none :: s2, none :: s3, none :: t4, e0, e1, e2, e3, ?_⟩
  rw [e0, bt_append, bt_append, bt_append, bt_append, e1, e2, e3, mul_inv_cancel_right] at hs
  rw [bt_append]
  have h12 : bt (none :: t4) = (bt s0 * (pos g x * (pos g (!x))⁻¹))⁻¹ :=
    (inv_eq_of_mul_eq_one_right hs).symm
  rw [h12, mul_inv_rev, inv_mul_cancel_right]

/-- Every word that becomes trivial when `I` grows to `I'` runs four times between two places at
distance `gk k`, for a new number `k`. -/
theorem exists_split {I I' : Set ℕ} (hI : I ⊆ I') {s : List J} (h' : ev I' s = 1)
    (h : ev I s ≠ 1) : ∃ k ∈ I' \ I, s ∈ Split (gk k) ∨ s ∈ Split (gk k)⁻¹ := by
  have hb : bt s = 1 := by rw [← ev_b I', h', one_b]
  have hf : ∀ k p, val (tI I' k) (rd (gk k) p s) = 1 := by
    intro k p; rw [← ev_f, h', one_f]
  obtain ⟨k, p, hkp⟩ : ∃ k p, val (tI I k) (rd (gk k) p s) ≠ 1 := by
    by_contra! h1
    exact h (ext' (fun k p => by rw [ev_f, h1, one_f]) (by rw [ev_b, hb, one_b]))
  have h1 : tI I k ≠ tI I' k := fun h2 => hkp (by rw [h2]; exact hf k p)
  have h2 : k ∉ I := fun h3 => h1 (by unfold tI; rw [ite_eq_left h3, ite_eq_left (hI h3)])
  have h3 : k ∈ I' := by
    by_contra h4
    exact h1 (by unfold tI; rw [ite_eq_right h2, ite_eq_right h4])
  have h4 : tI I k = τ := by unfold tI; rw [ite_eq_right h2]
  rw [h4] at hkp
  have heven : ∀ q, Even (ct q s) := by
    intro q
    rw [← count_true_rd (gk k)]
    exact even_count (sign_tI I' k) (hf k q)
  obtain ⟨x, hx⟩ := exists_pattern _ (by rw [count_true_rd]; exact heven p)
    (by rw [count_false_rd (gk_ne_one k)]; exact heven _) hkp
  have h5 := mem_split_of_pattern hb hx
  refine ⟨k, ⟨h3, h2⟩, ?_⟩
  cases x with
  | true =>
    right
    have h6 : pos (gk k) true * (pos (gk k) (!true))⁻¹ = (gk k)⁻¹ := one_mul _
    rwa [h6] at h5
  | false =>
    left
    have h6 : pos (gk k) false * (pos (gk k) (!false))⁻¹ = gk k := by
      show gk k * (1 : FF)⁻¹ = gk k
      rw [inv_one, mul_one]
    rwa [h6] at h5

/-- A trivial word stays trivial when `I` grows. -/
theorem ev_mono {I I' : Set ℕ} (hI : I ⊆ I') {s : List J} (h : ev I s = 1) : ev I' s = 1 := by
  have hb : bt s = 1 := by rw [← ev_b I, h, one_b]
  have hf : ∀ k p, val (tI I k) (rd (gk k) p s) = 1 := by
    intro k p; rw [← ev_f, h, one_f]
  refine ext' (fun k p => ?_) (by rw [ev_b, hb, one_b])
  rw [ev_f, one_f]
  by_cases h1 : k ∈ I'
  · have h2 : tI I' k = 1 := by unfold tI; rw [ite_eq_left h1]
    have h3 : ∀ l : List Bool, val 1 l = σ ^ l.count true := by
      intro l
      induction l with
      | nil => rfl
      | cons b l ih =>
        rw [val_cons, ih]
        cases b with
        | true => rw [Bool.cond_true, List.count_cons_self, pow_succ']
        | false => rw [Bool.cond_false, one_mul, List.count_cons_of_ne (by simp)]
    rw [h2, h3]
    exact pow_even σ_mul_self (even_count (sign_tI I k) (hf k p))
  · have h2 : tI I' k = tI I k := by
      unfold tI; rw [ite_eq_right h1, ite_eq_right fun h3 => h1 (hI h3)]
    rw [h2, hf]

/-! ### One word for every relation -/

/-- The word `a g a g⁻¹ a g a g⁻¹`, where `a` is the step that switches lamps and `g = gk k`. -/
def cw (k : ℕ) : List J :=
  (none :: (gw k).map some) ++ (none :: (FreeGroup.invRev (gw k)).map some) ++
    ((none :: (gw k).map some) ++ (none :: (FreeGroup.invRev (gw k)).map some))

theorem cw_length (k : ℕ) : (cw k).length = 4 * len k + 4 := by
  simp only [cw, List.length_append, List.length_cons, List.length_map, FreeGroup.invRev_length,
    gw_length]
  ring

theorem ev_letters (I : Set ℕ) (l : List (Fin 32 × Bool)) :
    ev I (l.map some) = sh (FreeGroup.mk l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ev_cons, ih]
    show sh (FreeGroup.mk [a]) * sh (FreeGroup.mk l) = _
    rw [sh_mul, FreeGroup.mul_mk]
    rfl

theorem ev_cw (I : Set ℕ) (k : ℕ) : ev I (cw k) = 1 ↔ k ∈ I := by
  obtain ⟨u, hu⟩ : ∃ u, u = lampI I * (sh (gk k) * (lampI I * sh (gk k)⁻¹)) := ⟨_, rfl⟩
  have e1 : ev I (cw k) = u * u := by
    have e2 : ev I (none :: (gw k).map some) = lampI I * sh (gk k) := by
      rw [ev_cons, ev_letters]; rfl
    have e3 : ev I (none :: (FreeGroup.invRev (gw k)).map some) = lampI I * sh (gk k)⁻¹ := by
      rw [ev_cons, ev_letters, gk, FreeGroup.inv_mk]; rfl
    have e4 : lampI I * sh (gk k) * (lampI I * sh (gk k)⁻¹) = u := by rw [hu, mul_assoc]
    rw [cw, ev_append, ev_append, e2, e3, e4]
  have ub : u.b = 1 := by
    rw [hu]
    show (1 : FF) * (gk k * (1 * (gk k)⁻¹)) = 1
    group
  have uf : ∀ j p, u.f j p = (lampI I).f j p * (lampI I).f j ((gk k)⁻¹ * p) := by
    intro j p
    rw [hu, mul_f, mul_f, mul_f, lampI_b, inv_one, one_mul]
    show _ * (1 * ((lampI I).f j ((gk k)⁻¹ * p) * 1)) = _
    rw [one_mul, mul_one]
  have uuf : ∀ j p, (u * u).f j p = u.f j p * u.f j p := by
    intro j p; rw [mul_f, ub, inv_one, one_mul]
  have hg1 : ∀ j, (gk k)⁻¹ ≠ gk j := fun j h => gk_mul_ne_one k j (by rw [← h, mul_inv_cancel])
  have hg2 : (gk k)⁻¹ ≠ 1 := inv_ne_one.2 (gk_ne_one k)
  rw [e1]
  constructor
  · intro h
    by_contra hk
    have h1 : (u * u).f k (gk k) = 1 := by rw [h, one_f]
    have h2 : tI I k = τ := by unfold tI; rw [ite_eq_right hk]
    rw [uuf, uf, inv_mul_cancel, lampI_f, lampI_f, ite_eq_right (gk_ne_one k), ite_eq_left rfl, ite_eq_left rfl,
      h2] at h1
    exact τσ_mul_self_ne h1
  · intro hk
    refine ext' (fun j p => ?_) (by rw [mul_b, ub, one_mul, one_b])
    have hsq := lampI_f_sq I j
    rw [uuf, uf, one_f]
    by_cases h1 : p = 1
    · have h2 : (lampI I).f j ((gk k)⁻¹ * p) = 1 := by
        rw [h1, mul_one, lampI_f, ite_eq_right hg2, ite_eq_right (hg1 j)]
      rw [h2, mul_one, hsq]
    · by_cases h3 : p = gk j
      · by_cases h4 : j = k
        · have h5 : (lampI I).f j p = 1 := by
            rw [lampI_f, ite_eq_right h1, ite_eq_left h3, h4]; unfold tI; rw [ite_eq_left hk]
          rw [h5, one_mul, hsq]
        · have h2 : (lampI I).f j ((gk k)⁻¹ * p) = 1 := by
            rw [lampI_f, ite_eq_right, ite_eq_right]
            · intro h5
              rw [h3] at h5
              exact inv_ne_one.2 (gk_ne_one k) (mul_eq_right.1 h5)
            · intro h5
              rw [h3, inv_mul_eq_one] at h5
              exact h4 (gk_injective h5).symm
          rw [h2, mul_one, hsq]
      · have h5 : (lampI I).f j p = 1 := by rw [lampI_f, ite_eq_right h1, ite_eq_right h3]
        rw [h5, one_mul, hsq]

end EverySpectralRadius
