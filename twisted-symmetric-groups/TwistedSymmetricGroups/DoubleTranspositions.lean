/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Permutation groups with a double transposition on every four-element set

Let `α` be a finite set with at least seven points, given by an injection `p : Fin 7 ↪ α`, and let
`A = {1, x, y, xy}` be the four-group on the first four of these points, `x = (0 1)(2 3)`,
`y = (0 2)(1 3)`, `xy = (0 3)(1 2)`. If a subgroup `S` of the symmetric group meets every conjugate
of `A` nontrivially, then `S` contains the alternating group: `alternatingGroup_le`.

**The proof.** The hypothesis says that `S` contains, for every four-element set `B`, one of the
three double transpositions with support `B`.

*A 3-cycle.* Look only at the sets `B = {0, i, j, k}`. The element chosen for `B` pairs `0` with one
of `i, j, k`. Suppose that `S` has no 3-cycle. Then `{0, i, j, k}` and `{0, i, j, l}` do not both
pair `0` with `i`, because `(0 i)(j k) (0 i)(j l) = (j k)(j l)` is a 3-cycle. So among the four sets
`{0, 1, 2, k}`, `k = 3, 4, 5, 6`, at least two pair `0` with `k`. If these are `k` and `l`, and `m`
is another point, then `{0, 1, k, l}` can pair `0` only with `1`, hence `{0, 1, k, m}` and
`{0, 1, l, m}` both pair `0` with `m`, a contradiction.

*All 3-cycles.* If `(a b c)` is in `S` and `t` is another point, then conjugation by the element
chosen for `{a, b, c, t}` gives a second 3-cycle, and the two give `(a b t)`. So one can replace the
points of a 3-cycle one after the other.
-/

@[expose] public section

set_option autoImplicit false

namespace TwistedSymmetricGroups

open Equiv Equiv.Perm

variable {α : Type} [DecidableEq α]

/-- The double transposition `(a b)(c d)`. -/
def dt (a b c d : α) : Perm α := swap a b * swap c d

/-- The 3-cycle `a ↦ b ↦ c ↦ a`. -/
def cyc (a b c : α) : Perm α := swap a b * swap b c

/-- Four different points. -/
structure Four (a b c d : α) : Prop where
  /-- different points -/
  ab : a ≠ b
  /-- different points -/
  ac : a ≠ c
  /-- different points -/
  ad : a ≠ d
  /-- different points -/
  bc : b ≠ c
  /-- different points -/
  bd : b ≠ d
  /-- different points -/
  cd : c ≠ d

omit [DecidableEq α] in
lemma perm_ext_four {σ τ : Perm α} (a b c d : α) (ha : σ a = τ a) (hb : σ b = τ b)
    (hc : σ c = τ c) (hd : σ d = τ d)
    (h : ∀ z, z ≠ a → z ≠ b → z ≠ c → z ≠ d → σ z = τ z) : σ = τ := by
  ext z
  by_cases h1 : z = a
  · rw [h1, ha]
  by_cases h2 : z = b
  · rw [h2, hb]
  by_cases h3 : z = c
  · rw [h3, hc]
  by_cases h4 : z = d
  · rw [h4, hd]
  exact h z h1 h2 h3 h4

/-! ### Identities between products of transpositions of four points -/

lemma dt_mul_self {a b c d : α} (h : Four a b c d) : dt a b c d * dt a b c d = 1 := by
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := h
  have ba := ab.symm; have ca := ac.symm; have da := ad.symm
  have cb := bc.symm; have db := bd.symm; have dc := cd.symm
  refine perm_ext_four a b c d ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [dt, swap_apply_def, *]

lemma dt_mul_dt {a b c d : α} (h : Four a b c d) : dt a b c d * dt a c b d = dt a d b c := by
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := h
  have ba := ab.symm; have ca := ac.symm; have da := ad.symm
  have cb := bc.symm; have db := bd.symm; have dc := cd.symm
  refine perm_ext_four a b c d ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [dt, swap_apply_def, *]

lemma dt_comm {a b c d : α} (h : Four a b c d) :
    dt a b c d * dt a c b d = dt a c b d * dt a b c d := by
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := h
  have ba := ab.symm; have ca := ac.symm; have da := ad.symm
  have cb := bc.symm; have db := bd.symm; have dc := cd.symm
  refine perm_ext_four a b c d ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [dt, swap_apply_def, *]

lemma swap_right_comm {a b c d : α} (h : Four a b c d) :
    swap c d * swap a b = swap a b * swap c d := by
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := h
  have ba := ab.symm; have ca := ac.symm; have da := ad.symm
  have cb := bc.symm; have db := bd.symm; have dc := cd.symm
  refine perm_ext_four a b c d ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [swap_apply_def, *]

/-- `(b a t)` is `(a b c)` conjugated by `(a b)(c t)`. -/
lemma cyc_eq_of_first {a b c t : α} (h : Four a b c t) :
    cyc a b t = dt a b c t * (swap b c * swap a b) * dt a b c t := by
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := h
  have ba := ab.symm; have ca := ac.symm; have da := ad.symm
  have cb := bc.symm; have db := bd.symm; have dc := cd.symm
  refine perm_ext_four a b c t ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [dt, cyc, swap_apply_def, *]

lemma dt_eq_of_second {a b c t : α} (h : Four a b c t) :
    dt a b c t = swap b c * swap a b * (dt a c b t * cyc a b c * dt a c b t) := by
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := h
  have ba := ab.symm; have ca := ac.symm; have da := ad.symm
  have cb := bc.symm; have db := bd.symm; have dc := cd.symm
  refine perm_ext_four a b c t ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [dt, cyc, swap_apply_def, *]

lemma dt_eq_of_third {a b c t : α} (h : Four a b c t) :
    dt a b c t = cyc a b c * (dt a t b c * (swap b c * swap a b) * dt a t b c) := by
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := h
  have ba := ab.symm; have ca := ac.symm; have da := ad.symm
  have cb := bc.symm; have db := bd.symm; have dc := cd.symm
  refine perm_ext_four a b c t ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [dt, cyc, swap_apply_def, *]

lemma swap_mul_swap_eq_cyc {c d e : α} (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) :
    swap c d * swap c e = cyc c e d := by
  have dc := cd.symm; have ec := ce.symm; have ed := de.symm
  refine perm_ext_four c d e e ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [cyc, swap_apply_def, *]

lemma cyc_rotate {a b c : α} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : cyc a b c = cyc b c a := by
  have ba := ab.symm; have ca := ac.symm; have cb := bc.symm
  refine perm_ext_four a b c c ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [cyc, swap_apply_def, *]

lemma cyc_flip {a b c : α} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    cyc b a c = swap b c * swap a b := by
  have ba := ab.symm; have ca := ac.symm; have cb := bc.symm
  refine perm_ext_four a b c c ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [cyc, swap_apply_def, *]

lemma cyc_inv (a b c : α) : (cyc a b c)⁻¹ = swap b c * swap a b := by
  rw [cyc, mul_inv_rev, swap_inv, swap_inv]

/-- Two double transpositions with a common transposition. -/
lemma dt_mul_dt_eq_cyc {a b c d e : α} (h : Four a b c d) (ce : c ≠ e) (de : d ≠ e) :
    dt a b c d * dt a b c e = cyc c e d := by
  rw [← swap_mul_swap_eq_cyc h.cd ce de, dt, dt, mul_assoc, ← mul_assoc (swap c d),
    swap_right_comm h, mul_assoc, ← mul_assoc (swap a b), swap_mul_self, one_mul]

lemma conj_dt (g : Perm α) (a b c d : α) :
    g * dt a b c d * g⁻¹ = dt (g a) (g b) (g c) (g d) := by
  rw [dt, dt, swap_apply_apply, swap_apply_apply]
  group

/-! ### Seven points: a 3-cycle exists -/

/-- Closes conjunctions of statements `i ≠ j` from the context. -/
local macro "distinct" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first
    | assumption
    | exact Ne.symm (by assumption)
    | decide)

/-- `C i j k` stands for "the element chosen for `{0, i, j, k}` pairs `0` with `i`". On seven
points every choice has two elements that have a transposition in common and whose other
transpositions meet in one point. -/
lemma no_choice (C : Fin 7 → Fin 7 → Fin 7 → Prop) (sym : ∀ i j k, C i j k → C i k j)
    (choice : ∀ i j k, (i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k) →
      C i j k ∨ C j i k ∨ C k i j)
    (clash : ∀ i j k l, (i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ l ≠ 0 ∧ i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
      k ≠ l) → C i j k → C i j l → False) : False := by
  have core (k l m : Fin 7) (h : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ l ≠ 0 ∧ l ≠ 1 ∧ l ≠ 2 ∧ m ≠ 0 ∧ m ≠ 1 ∧
      m ≠ 2 ∧ k ≠ l ∧ k ≠ m ∧ l ≠ m) (hk : C k 1 2) (hl : C l 1 2) : False := by
    obtain ⟨k0, k1, k2, l0, l1, l2, m0, m1, m2, kl, km, lm⟩ := h
    have h1 : C 1 k l := by
      rcases choice 1 k l (by distinct) with h | h | h
      · exact h
      · exact (clash k 1 2 l (by distinct) hk h).elim
      · exact (clash l 1 2 k (by distinct) hl h).elim
    have h2 : C m 1 k := by
      rcases choice 1 k m (by distinct) with h | h | h
      · exact (clash 1 k l m (by distinct) h1 h).elim
      · exact (clash k 1 2 m (by distinct) hk h).elim
      · exact h
    have h3 : C m 1 l := by
      rcases choice 1 l m (by distinct) with h | h | h
      · exact (clash 1 l k m (by distinct) (sym _ _ _ h1) h).elim
      · exact (clash l 1 2 m (by distinct) hl h).elim
      · exact h
    exact clash m 1 k l (by distinct) h2 h3
  have three (k l m : Fin 7) (h : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ l ≠ 0 ∧ l ≠ 1 ∧ l ≠ 2 ∧ m ≠ 0 ∧ m ≠ 1 ∧
      m ≠ 2 ∧ k ≠ l ∧ k ≠ m ∧ l ≠ m) : C k 1 2 ∨ C l 1 2 ∨ C m 1 2 := by
    obtain ⟨k0, k1, k2, l0, l1, l2, m0, m1, m2, kl, km, lm⟩ := h
    have a1 (h : C 1 2 k) (h' : C 1 2 l) : False := clash 1 2 k l (by distinct) h h'
    have a2 (h : C 1 2 k) (h' : C 1 2 m) : False := clash 1 2 k m (by distinct) h h'
    have a3 (h : C 1 2 l) (h' : C 1 2 m) : False := clash 1 2 l m (by distinct) h h'
    have b1 (h : C 2 1 k) (h' : C 2 1 l) : False := clash 2 1 k l (by distinct) h h'
    have b2 (h : C 2 1 k) (h' : C 2 1 m) : False := clash 2 1 k m (by distinct) h h'
    have b3 (h : C 2 1 l) (h' : C 2 1 m) : False := clash 2 1 l m (by distinct) h h'
    have ck := choice 1 2 k (by distinct)
    have cl := choice 1 2 l (by distinct)
    have cm := choice 1 2 m (by distinct)
    rcases ck with hk | hk | hk
    · rcases cl with hl | hl | hl
      · exact (a1 hk hl).elim
      · rcases cm with hm | hm | hm
        · exact (a2 hk hm).elim
        · exact (b3 hl hm).elim
        · exact Or.inr (Or.inr hm)
      · exact Or.inr (Or.inl hl)
    · rcases cl with hl | hl | hl
      · rcases cm with hm | hm | hm
        · exact (a3 hl hm).elim
        · exact (b2 hk hm).elim
        · exact Or.inr (Or.inr hm)
      · exact (b1 hk hl).elim
      · exact Or.inr (Or.inl hl)
    · exact Or.inl hk
  rcases three 3 4 5 (by distinct) with h | h | h
  · rcases three 4 5 6 (by distinct) with h' | h' | h'
    · exact core 3 4 5 (by distinct) h h'
    · exact core 3 5 4 (by distinct) h h'
    · exact core 3 6 4 (by distinct) h h'
  · rcases three 3 5 6 (by distinct) with h' | h' | h'
    · exact core 4 3 5 (by distinct) h h'
    · exact core 4 5 3 (by distinct) h h'
    · exact core 4 6 3 (by distinct) h h'
  · rcases three 3 4 6 (by distinct) with h' | h' | h'
    · exact core 5 3 4 (by distinct) h h'
    · exact core 5 4 3 (by distinct) h h'
    · exact core 5 6 3 (by distinct) h h'

/-! ### The four-group and its conjugates -/

/-- `x = (0 1)(2 3)` -/
def kleinX (p : Fin 7 ↪ α) : Perm α := dt (p 0) (p 1) (p 2) (p 3)

/-- `y = (0 2)(1 3)` -/
def kleinY (p : Fin 7 ↪ α) : Perm α := dt (p 0) (p 2) (p 1) (p 3)

/-- The 3-cycle `(4 5 6)`, which commutes with `x` and `y`. -/
def farCycle (p : Fin 7 ↪ α) : Perm α := cyc (p 4) (p 5) (p 6)

omit [DecidableEq α] in
lemma four_map (p : Fin 7 ↪ α) {i j k l : Fin 7} (h : Four i j k l) :
    Four (p i) (p j) (p k) (p l) :=
  ⟨p.injective.ne h.ab, p.injective.ne h.ac, p.injective.ne h.ad, p.injective.ne h.bc,
    p.injective.ne h.bd, p.injective.ne h.cd⟩

lemma four_zero : Four (0 : Fin 7) 1 2 3 := by constructor <;> decide

lemma four_zero' : Four (0 : Fin 7) 2 1 3 := by constructor <;> decide

lemma kleinX_mul_self (p : Fin 7 ↪ α) : kleinX p * kleinX p = 1 :=
  dt_mul_self (four_map p four_zero)

lemma kleinY_mul_self (p : Fin 7 ↪ α) : kleinY p * kleinY p = 1 :=
  dt_mul_self (four_map p four_zero')

lemma kleinX_mul_kleinY (p : Fin 7 ↪ α) : kleinX p * kleinY p = kleinY p * kleinX p :=
  dt_comm (four_map p four_zero)

/-- Disjoint transpositions commute, so `(4 5 6)` commutes with `(i j)(k l)` for `i, j, k, l < 4`.
-/
lemma farCycle_comm (p : Fin 7 ↪ α) {i j k l : Fin 7}
    (h1 : Four i j 4 5) (h2 : Four i j 5 6) (h3 : Four k l 4 5) (h4 : Four k l 5 6) :
    farCycle p * dt (p i) (p j) (p k) (p l) = dt (p i) (p j) (p k) (p l) * farCycle p := by
  have e1 := swap_right_comm (four_map p h1)
  have e2 := swap_right_comm (four_map p h2)
  have e3 := swap_right_comm (four_map p h3)
  have e4 := swap_right_comm (four_map p h4)
  have c1 : Commute (farCycle p) (swap (p i) (p j)) := Commute.mul_left e1 e2
  have c2 : Commute (farCycle p) (swap (p k) (p l)) := Commute.mul_left e3 e4
  exact Commute.mul_right c1 c2

lemma farCycle_kleinX (p : Fin 7 ↪ α) : farCycle p * kleinX p = kleinX p * farCycle p :=
  farCycle_comm p (by constructor <;> decide) (by constructor <;> decide)
    (by constructor <;> decide) (by constructor <;> decide)

lemma farCycle_kleinY (p : Fin 7 ↪ α) : farCycle p * kleinY p = kleinY p * farCycle p :=
  farCycle_comm p (by constructor <;> decide) (by constructor <;> decide)
    (by constructor <;> decide) (by constructor <;> decide)

lemma farCycle_cube (p : Fin 7 ↪ α) : farCycle p * (farCycle p * farCycle p) = 1 := by
  have h1 : p 4 ≠ p 5 := p.injective.ne (by decide)
  have h2 : p 4 ≠ p 6 := p.injective.ne (by decide)
  have h3 : p 5 ≠ p 6 := p.injective.ne (by decide)
  have h1' := h1.symm; have h2' := h2.symm; have h3' := h3.symm
  refine perm_ext_four (p 4) (p 5) (p 6) (p 6) ?_ ?_ ?_ ?_ ?_ <;> intros <;>
    simp [farCycle, cyc, swap_apply_def, *]

/-- `S` meets every conjugate of the four-group `{1, x, y, xy}` nontrivially. -/
def MeetsConjugates (p : Fin 7 ↪ α) (S : Subgroup (Perm α)) : Prop :=
  ∀ g : Perm α, g * kleinX p * g⁻¹ ∈ S ∨ g * kleinY p * g⁻¹ ∈ S ∨
    g * (kleinX p * kleinY p) * g⁻¹ ∈ S

/-- A group that meets every conjugate has a double transposition on each four-element set. -/
lemma MeetsConjugates.dt_mem {p : Fin 7 ↪ α} {S : Subgroup (Perm α)} (hS : MeetsConjugates p S)
    {a b c d : α} (h : Four a b c d) : dt a b c d ∈ S ∨ dt a c b d ∈ S ∨ dt a d b c ∈ S := by
  have inj : Function.Injective ![a, b, c, d] := by
    obtain ⟨ab, ac, ad, bc, bd, cd⟩ := h
    have ba := ab.symm; have ca := ac.symm; have da := ad.symm
    have cb := bc.symm; have db := bd.symm; have dc := cd.symm
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨g, hg⟩ := Equiv.Perm.exists_extending_pair
    (fun i : Fin 4 => p (Fin.castLE (by norm_num) i)) ![a, b, c, d]
    (p.injective.comp (Fin.castLE_injective (by norm_num : 4 ≤ 7))) inj
  have g0 : g (p 0) = a := hg 0
  have g1 : g (p 1) = b := hg 1
  have g2 : g (p 2) = c := hg 2
  have g3 : g (p 3) = d := hg 3
  rcases hS g with h | h | h
  · left
    rwa [kleinX, conj_dt, g0, g1, g2, g3] at h
  · right; left
    rwa [kleinY, conj_dt, g0, g1, g2, g3] at h
  · right; right
    rwa [kleinX, kleinY, dt_mul_dt (four_map p four_zero), conj_dt, g0, g1, g2, g3] at h

/-- With seven points, a group that meets every conjugate contains a 3-cycle. -/
lemma MeetsConjugates.exists_cyc {p : Fin 7 ↪ α} {S : Subgroup (Perm α)}
    (hS : MeetsConjugates p S) : ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ cyc a b c ∈ S := by
  by_contra hno
  have sym (i j k : Fin 7) (h : dt (p 0) (p i) (p j) (p k) ∈ S) :
      dt (p 0) (p i) (p k) (p j) ∈ S := by
    unfold dt at h ⊢
    rwa [swap_comm (p k) (p j)]
  have choice (i j k : Fin 7) (h : i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k) :
      dt (p 0) (p i) (p j) (p k) ∈ S ∨ dt (p 0) (p j) (p i) (p k) ∈ S ∨
        dt (p 0) (p k) (p i) (p j) ∈ S := by
    obtain ⟨i0, j0, k0, ij, ik, jk⟩ := h
    exact hS.dt_mem (four_map p ⟨i0.symm, j0.symm, k0.symm, ij, ik, jk⟩)
  have clash (i j k l : Fin 7) (hd : i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ l ≠ 0 ∧ i ≠ j ∧ i ≠ k ∧ i ≠ l ∧
      j ≠ k ∧ j ≠ l ∧ k ≠ l) (h : dt (p 0) (p i) (p j) (p k) ∈ S)
      (h' : dt (p 0) (p i) (p j) (p l) ∈ S) : False := by
    obtain ⟨i0, j0, k0, l0, ij, ik, il, jk, jl, kl⟩ := hd
    have e := dt_mul_dt_eq_cyc (e := p l) (four_map p ⟨i0.symm, j0.symm, k0.symm, ij, ik, jk⟩)
      (p.injective.ne jl) (p.injective.ne kl)
    refine hno ⟨p j, p l, p k, p.injective.ne jl, p.injective.ne jk, p.injective.ne kl.symm, ?_⟩
    rw [← e]
    exact S.mul_mem h h'
  exact no_choice (fun i j k => dt (p 0) (p i) (p j) (p k) ∈ S) sym choice clash

/-! ### From one 3-cycle to all -/

/-- `(a b c) ∈ S` gives `(a b t) ∈ S`. -/
lemma MeetsConjugates.cyc_step {p : Fin 7 ↪ α} {S : Subgroup (Perm α)} (hS : MeetsConjugates p S)
    {a b c t : α} (h : Four a b c t) (hc : cyc a b c ∈ S) : cyc a b t ∈ S := by
  have hi : swap b c * swap a b ∈ S := by
    rw [← cyc_inv]
    exact S.inv_mem hc
  have key (hd : dt a b c t ∈ S) : cyc a b t ∈ S := by
    rw [cyc_eq_of_first h]
    exact S.mul_mem (S.mul_mem hd hi) hd
  rcases hS.dt_mem h with hd | hd | hd
  · exact key hd
  · refine key ?_
    rw [dt_eq_of_second h]
    exact S.mul_mem hi (S.mul_mem (S.mul_mem hd hc) hd)
  · refine key ?_
    rw [dt_eq_of_third h]
    exact S.mul_mem hc (S.mul_mem (S.mul_mem hd hi) hd)

/-- All 3-cycles that begin with `a ↦ b`. -/
def AllFrom (S : Subgroup (Perm α)) (a b : α) : Prop :=
  a ≠ b ∧ ∀ t, a ≠ t → b ≠ t → cyc a b t ∈ S

lemma MeetsConjugates.allFrom {p : Fin 7 ↪ α} {S : Subgroup (Perm α)} (hS : MeetsConjugates p S)
    {a b c : α} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hc : cyc a b c ∈ S) : AllFrom S a b := by
  refine ⟨ab, fun t hat hbt => ?_⟩
  by_cases h : c = t
  · rwa [← h]
  · exact hS.cyc_step ⟨ab, ac, hat, bc, hbt, h⟩ hc

omit [DecidableEq α] in
/-- Seven points contain one that is different from two given ones. -/
lemma exists_third (p : Fin 7 ↪ α) (a b : α) : ∃ t, a ≠ t ∧ b ≠ t := by
  by_contra h
  have h' (t : α) (ha : a ≠ t) : b = t := by
    by_contra hb
    exact h ⟨t, ha, hb⟩
  have h01 : p 0 ≠ p 1 := p.injective.ne (by decide)
  have h02 : p 0 ≠ p 2 := p.injective.ne (by decide)
  have h12 : p 1 ≠ p 2 := p.injective.ne (by decide)
  by_cases h0 : a = p 0
  · subst h0
    exact h12 ((h' (p 1) h01).symm.trans (h' (p 2) h02))
  · by_cases h1 : a = p 1
    · subst h1
      exact h02 ((h' (p 0) h0).symm.trans (h' (p 2) h12))
    · exact h01 ((h' (p 0) h0).symm.trans (h' (p 1) h1))

lemma AllFrom.symm {S : Subgroup (Perm α)} {a b : α} (h : AllFrom S a b) : AllFrom S b a := by
  refine ⟨h.1.symm, fun t hbt hat => ?_⟩
  rw [cyc_flip h.1 hat hbt, ← cyc_inv]
  exact S.inv_mem (h.2 t hat hbt)

lemma MeetsConjugates.allFrom_right {p : Fin 7 ↪ α} {S : Subgroup (Perm α)}
    (hS : MeetsConjugates p S) {a b : α} (h : AllFrom S a b) (c : α) (bc : b ≠ c) :
    AllFrom S b c := by
  by_cases hac : a = c
  · exact hac ▸ h.symm
  · refine hS.allFrom bc h.1.symm (Ne.symm hac) ?_
    rw [← cyc_rotate h.1 hac bc]
    exact h.2 c hac bc

lemma MeetsConjugates.cyc_mem {p : Fin 7 ↪ α} {S : Subgroup (Perm α)} (hS : MeetsConjugates p S)
    {a b c : α} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : cyc a b c ∈ S := by
  obtain ⟨u, v, w, uv, uw, vw, h⟩ := hS.exists_cyc
  have h1 : AllFrom S u v := hS.allFrom uv uw vw h
  have h2 : AllFrom S a b := by
    by_cases hva : v = a
    · subst hva
      exact hS.allFrom_right h1 b ab
    · exact hS.allFrom_right (hS.allFrom_right h1 a hva) b ab
  exact h2.2 c ac bc

variable [Fintype α]

/-- **The combinatorial half.** On at least seven points, a permutation group that meets every
conjugate of the four-group `{1, x, y, xy}` nontrivially contains the alternating group. -/
theorem MeetsConjugates.alternatingGroup_le {p : Fin 7 ↪ α} {S : Subgroup (Perm α)}
    (hS : MeetsConjugates p S) : alternatingGroup α ≤ S := by
  rw [← closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro g hg
  have hg3 : g.IsThreeCycle := hg
  obtain ⟨a, ha⟩ := hg3.isCycle.nonempty_support
  have e := hg3.eq_swap_mul_swap_iff_mem_support.mpr ha
  have n := hg3.nodup_iff_mem_support.mpr ha
  have n1 : a ≠ g a := by
    intro e
    rw [← e] at n
    simp at n
  have n2 : a ≠ g (g a) := by
    intro e
    rw [← e] at n
    simp at n
  have n3 : g a ≠ g (g a) := by
    intro e
    rw [← e] at n
    simp at n
  have h : cyc a (g a) (g (g a)) ∈ S := hS.cyc_mem n1 n2 n3
  rw [cyc, ← e] at h
  exact h

lemma isThreeCycle_cyc {a b c : α} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (cyc a b c).IsThreeCycle := by
  rw [← swap_mul_swap_eq_cyc ac ab bc.symm]
  exact isThreeCycle_swap_mul_swap_same ac ab bc.symm

lemma isThreeCycle_farCycle (p : Fin 7 ↪ α) : (farCycle p).IsThreeCycle :=
  isThreeCycle_cyc (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide))

lemma dt_mem_alternatingGroup {a b c d : α} (h : Four a b c d) :
    dt a b c d ∈ alternatingGroup α := by
  rw [mem_alternatingGroup, dt, map_mul, sign_swap h.ab, sign_swap h.cd, neg_mul_neg, one_mul]

lemma kleinX_mem (p : Fin 7 ↪ α) : kleinX p ∈ alternatingGroup α :=
  dt_mem_alternatingGroup (four_map p four_zero)

lemma kleinY_mem (p : Fin 7 ↪ α) : kleinY p ∈ alternatingGroup α :=
  dt_mem_alternatingGroup (four_map p four_zero')

omit [Fintype α] in
lemma kleinX_ne_one (p : Fin 7 ↪ α) : kleinX p ≠ 1 := by
  intro h
  have h1 : p 0 ≠ p 1 := p.injective.ne (by decide)
  have h2 : p 0 ≠ p 2 := p.injective.ne (by decide)
  have h3 : p 0 ≠ p 3 := p.injective.ne (by decide)
  have e : kleinX p (p 0) = p 0 := by rw [h, Perm.one_apply]
  rw [kleinX, dt, Perm.mul_apply, swap_apply_of_ne_of_ne h2 h3, swap_apply_left] at e
  exact h1 e.symm

/-- A subgroup that contains `(4 5 6)` and is normalised by the alternating group contains the
alternating group. -/
theorem alternatingGroup_le_of_farCycle {p : Fin 7 ↪ α} {S : Subgroup (Perm α)}
    (hc : farCycle p ∈ S)
    (hn : ∀ g ∈ S, ∀ h ∈ alternatingGroup α, h * g * h⁻¹ ∈ S) : alternatingGroup α ≤ S := by
  rw [← closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro g hg
  have hg3 : g.IsThreeCycle := hg
  have card : 5 ≤ Nat.card α := by
    have h := Fintype.card_le_of_embedding p
    rw [Fintype.card_fin] at h
    rw [Nat.card_eq_fintype_card]
    omega
  have hconj := alternatingGroup.isThreeCycle_isConj card
    (σ := ⟨farCycle p, (isThreeCycle_farCycle p).mem_alternatingGroup⟩)
    (τ := ⟨g, hg3.mem_alternatingGroup⟩) (isThreeCycle_farCycle p) hg3
  obtain ⟨h, hh⟩ := isConj_iff.mp hconj
  have e : (h : Perm α) * farCycle p * (h : Perm α)⁻¹ = g := congrArg Subtype.val hh
  have := hn (farCycle p) hc h h.2
  rwa [e] at this

end TwistedSymmetricGroups
