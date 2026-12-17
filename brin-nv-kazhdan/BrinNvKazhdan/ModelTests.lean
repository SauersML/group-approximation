/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BrinNvKazhdan.Patterns
import BrinNvKazhdan.Solution

/-!
# Tests of the definitions

* `prepend` puts a word in front of a sequence;
* the elements of `brinV n` are the permutations of the cube given by a table on a finite grid; an exchange of two halves
  is one, and flipping every letter of one tape is not;
* `brinV 1` and `brinV 2` in terms of single sequences and of pairs of sequences;
* finite groups have property (T), and the infinite cyclic group does not; `0V` is trivial and has it;
* in a commutative group the involutions have cheap copies, namely themselves, and a generator which is already among the
  `k s` has a spreading family; so the criterion applies to every finite commutative group of exponent two;
* the generator of the infinite cyclic group has no cheap copies, and a new generator has no spreading family over the
  identity.

That `brinV n` agrees with Brin's own definition by pairs of patterns is `mem_brinV_iff_patterns` in
`BrinNvKazhdan/Patterns.lean`. Nothing here is part of the compared statements.
-/

set_option autoImplicit false

namespace BrinNvKazhdan

/-! ### Prefixes -/

example (x : Tape) : prepend [true, false] x 0 = true := rfl

example (x : Tape) : prepend [true, false] x 1 = false := rfl

example (x : Tape) : prepend [true, false] x 2 = x 0 := rfl

/-! ### The groups `nV` -/

/-- **The local definition agrees with the definition by finite tables**: a permutation of the cube belongs to `brinV n`
exactly when, for some `N`, it moves each cell of the grid with words of length `N` by one prefix replacement. -/
theorem mem_brinV_iff_grid {n : ℕ} (f : Equiv.Perm (Cube n)) : f ∈ brinV n ↔
    ∃ N : ℕ, ∀ p : Address n, (∀ i, (p i).length = N) → ∃ a, ReplacesPrefixes f p a := by
  constructor
  · intro hf
    obtain ⟨N, hN⟩ := exists_depth ⟨f, hf⟩
    exact ⟨N, fun p hp ↦ hN p fun i ↦ (hp i).ge⟩
  · rintro ⟨N, h⟩
    refine mem_brinV_of_local fun x ↦ ?_
    obtain ⟨p, u, hp, hx⟩ := exists_fill (fun _ ↦ N) x
    obtain ⟨a, ha⟩ := h p hp
    exact ⟨p, a, ⟨u, hx.symm⟩, ha⟩

/-- The exchange of the two halves of the cube on tape `i` is a nontrivial element. -/
example {n : ℕ} (i : Fin n) :
    ∃ f ∈ brinV n, f ≠ 1 ∧ ReplacesPrefixes f (one i [false]) (one i [true]) := by
  have hd : Disjoint (brick (one i [false])) (brick (one i [true])) := disjoint_one i (by decide)
  have h := exch_left hd
  refine ⟨(exch (one i [false]) (one i [true])).1, (exch (one i [false]) (one i [true])).2, ?_, h⟩
  intro h1
  rw [h1] at h
  refine Set.disjoint_left.1 hd (fill_mem_brick _ fun _ _ ↦ false) ?_
  exact ⟨fun _ _ ↦ false, (h _).symm⟩

/-- Flip every letter of tape `i`. -/
def flipTape {n : ℕ} (i : Fin n) : Equiv.Perm (Cube n) where
  toFun x j k := if j = i then !x j k else x j k
  invFun x j k := if j = i then !x j k else x j k
  left_inv x := by
    funext j k
    by_cases h : j = i <;> simp [h]
  right_inv x := by
    funext j k
    by_cases h : j = i <;> simp [h]

/-- Flipping every letter of a tape is a homeomorphism of the cube, but not an element of `nV`. -/
theorem flipTape_notMem {n : ℕ} (i : Fin n) : flipTape i ∉ brinV n := by
  intro h
  have h' : IsLocalReplacement (flipTape i) := h
  obtain ⟨p, a, _, -, hf⟩ := h' fun _ _ ↦ false
  have h1 : (if i = i then !prepend (p i) (fun _ ↦ true) ((p i).length + (a i).length)
      else prepend (p i) (fun _ ↦ true) ((p i).length + (a i).length)) =
        prepend (a i) (fun _ ↦ true) ((p i).length + (a i).length) :=
    congrFun (congrFun (hf fun _ _ ↦ true) i) ((p i).length + (a i).length)
  rw [ite_eq_left rfl, prepend_of_not_lt (p i) _ (by omega), prepend_of_not_lt (a i) _ (by omega)] at h1
  exact Bool.false_ne_true h1

/-- `1V` in terms of single sequences: Thompson's group `V`. -/
theorem mem_brinV_one_iff (f : Equiv.Perm (Cube 1)) : f ∈ brinV 1 ↔
    ∀ x : Tape, ∃ (p a : List Bool) (u : Tape), x = prepend p u ∧
      ∀ v : Tape, f (fun _ ↦ prepend p v) = fun _ ↦ prepend a v := by
  have e : ∀ (p : Address 1) (u : Cube 1), fill p u = fun _ ↦ prepend (p 0) (u 0) := fun p u ↦
    funext fun i ↦ by
      rw [Subsingleton.elim i 0]
      rfl
  constructor
  · intro h x
    obtain ⟨p, a, u, hx, hf⟩ := (show IsLocalReplacement f from h) fun _ ↦ x
    refine ⟨p 0, a 0, u 0, congrFun hx 0, fun v ↦ ?_⟩
    have h1 := hf fun _ ↦ v
    rw [e, e] at h1
    exact h1
  · intro h
    show IsLocalReplacement f
    intro x
    obtain ⟨p, a, u, hx, hf⟩ := h (x 0)
    refine ⟨fun _ ↦ p, fun _ ↦ a, fun _ ↦ u, ?_, fun v ↦ ?_⟩
    · rw [e]
      funext i
      rw [Subsingleton.elim i 0]
      exact hx
    · rw [e, e]
      exact hf (v 0)

/-- `2V` in terms of pairs of sequences. -/
theorem mem_brinV_two_iff (f : Equiv.Perm (Cube 2)) : f ∈ brinV 2 ↔
    ∀ x y : Tape, ∃ (p q a b : List Bool) (u v : Tape), x = prepend p u ∧ y = prepend q v ∧
      ∀ u v : Tape, f ![prepend p u, prepend q v] = ![prepend a u, prepend b v] := by
  have e : ∀ (p : Address 2) (u : Cube 2), fill p u = ![prepend (p 0) (u 0), prepend (p 1) (u 1)] := fun p u ↦
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  constructor
  · intro h x y
    obtain ⟨p, a, u, hx, hf⟩ := (show IsLocalReplacement f from h) ![x, y]
    refine ⟨p 0, p 1, a 0, a 1, u 0, u 1, congrFun hx 0, congrFun hx 1, fun v w ↦ ?_⟩
    have h1 := hf ![v, w]
    rw [e, e] at h1
    exact h1
  · intro h
    show IsLocalReplacement f
    intro x
    obtain ⟨p, q, a, b, u, v, h0, h1, hf⟩ := h (x 0) (x 1)
    refine ⟨![p, q], ![a, b], ![u, v], ?_, fun w ↦ ?_⟩
    · rw [e]
      exact funext (Fin.forall_fin_two.2 ⟨h0, h1⟩)
    · rw [e, e]
      exact hf (w 0) (w 1)

/-! ### Property (T) -/

/-- Finite groups have property (T). -/
theorem hasPropertyT_of_fintype (G : Type) [Group G] [Fintype G] : HasPropertyT G := by
  refine ⟨Finset.univ, 1, one_pos, fun E _ _ _ ρ x hx hQ ↦ ⟨∑ g, ρ g x, fun h0 ↦ ?_, fun h ↦ ?_⟩⟩
  · have h1 : ‖∑ g, (ρ g x - x)‖ < Fintype.card G := by
      refine lt_of_le_of_lt (norm_sum_le _ _) ?_
      refine lt_of_lt_of_eq (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        fun g hg ↦ hQ g hg) ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    rw [Finset.sum_sub_distrib, h0, zero_sub, norm_neg, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, norm_smul, hx, mul_one, Complex.norm_natCast] at h1
    exact lt_irrefl _ h1
  · have h1 : ∀ g, ρ h (ρ g x) = ρ (h * g) x := by
      intro g
      rw [map_mul]
      rfl
    rw [map_sum, Finset.sum_congr rfl fun g _ ↦ h1 g]
    exact Equiv.sum_comp (Equiv.mulLeft h) fun g ↦ ρ g x

/-- The number `exp (i θ n)`. -/
noncomputable def phase (θ : ℝ) (n : ℤ) : ℂ := Complex.exp (Complex.I * ((θ * n : ℝ) : ℂ))

theorem phase_zero (θ : ℝ) : phase θ 0 = 1 := by
  rw [phase, Int.cast_zero, mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

theorem phase_add (θ : ℝ) (m n : ℤ) : phase θ (m + n) = phase θ m * phase θ n := by
  rw [phase, phase, phase, ← Complex.exp_add, Int.cast_add, mul_add, Complex.ofReal_add, mul_add]

theorem norm_phase (θ : ℝ) (n : ℤ) : ‖phase θ n‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem phase_neg_mul (θ : ℝ) (n : ℤ) : phase θ (-n) * phase θ n = 1 := by
  rw [← phase_add, neg_add_cancel, phase_zero]

/-- The representation of the infinite cyclic group on `ℂ` in which the generator turns by the angle `θ`. -/
noncomputable def turn (θ : ℝ) : Multiplicative ℤ →* (ℂ ≃ₗᵢ[ℂ] ℂ) where
  toFun n :=
    { toFun := fun y ↦ phase θ n.toAdd * y
      map_add' := fun y z ↦ mul_add _ y z
      map_smul' := fun r y ↦ mul_left_comm _ r y
      invFun := fun y ↦ phase θ (-n.toAdd) * y
      left_inv := fun y ↦ by
        show phase θ (-n.toAdd) * (phase θ n.toAdd * y) = y
        rw [← mul_assoc, phase_neg_mul, one_mul]
      right_inv := fun y ↦ by
        show phase θ n.toAdd * (phase θ (-n.toAdd) * y) = y
        rw [← mul_assoc, mul_comm (phase θ n.toAdd), phase_neg_mul, one_mul]
      norm_map' := fun y ↦ by
        show ‖phase θ n.toAdd * y‖ = ‖y‖
        rw [norm_mul, norm_phase, one_mul] }
  map_one' := by
    refine LinearIsometryEquiv.ext fun y ↦ ?_
    show phase θ 0 * y = y
    rw [phase_zero, one_mul]
  map_mul' m n := by
    refine LinearIsometryEquiv.ext fun y ↦ ?_
    show phase θ (m.toAdd + n.toAdd) * y = phase θ m.toAdd * (phase θ n.toAdd * y)
    rw [phase_add, mul_assoc]

/-- The infinite cyclic group does not have property (T): turning by a small angle moves a unit vector a little, and
fixes no nonzero vector. -/
theorem not_hasPropertyT_int : ¬ HasPropertyT (Multiplicative ℤ) := by
  rintro ⟨Q, ε, hε, h⟩
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℝ, 0 ≤ N ∧ ∀ q ∈ Q, |((q.toAdd : ℤ) : ℝ)| ≤ N :=
    ⟨∑ q ∈ Q, |((q.toAdd : ℤ) : ℝ)|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun q hq ↦
      Finset.single_le_sum (f := fun q : Multiplicative ℤ ↦ |((q.toAdd : ℤ) : ℝ)|)
        (fun _ _ ↦ abs_nonneg _) hq⟩
  have hN1 : 0 < N + 1 := by linarith
  obtain ⟨θ, hθ0, hθ1, hθ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ * N < ε := by
    refine ⟨min 1 (ε / (N + 1)), lt_min one_pos (div_pos hε hN1), min_le_left _ _, ?_⟩
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) hN0) ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ hN1]
    nlinarith
  obtain ⟨y, hy, hfix⟩ := h ℂ (turn θ) 1 norm_one fun q hq ↦ by
    show ‖phase θ q.toAdd * 1 - 1‖ < ε
    rw [mul_one]
    refine lt_of_le_of_lt Real.norm_exp_I_mul_ofReal_sub_one_le ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hθ0]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hN q hq) hθ0.le) hθ
  have h1 : phase θ 1 * y = y := hfix (Multiplicative.ofAdd 1)
  have h2 : phase θ 1 = 1 := mul_right_cancel₀ hy (by rw [h1, one_mul])
  have h3 : Real.sin θ = 0 := by
    rw [phase, Int.cast_one, mul_one, mul_comm] at h2
    rw [← Complex.exp_ofReal_mul_I_im, h2, Complex.one_im]
  have h4 := Real.sin_pos_of_pos_of_lt_pi hθ0 (lt_of_le_of_lt hθ1 (by linarith [Real.two_le_pi]))
  exact h4.ne' h3

/-! ### The hypotheses of the criterion -/

/-- In a commutative group involutions are cheap copies of themselves: the product of `2 ^ m` equal copies is one letter
for `m = 0` and the identity for all other `m`. -/
theorem cheapCopies_of_comm {G σ : Type*} [CommGroup G] {k : σ → G} (hk : ∀ s, k s * k s = 1) : CheapCopies k 1 := by
  intro m
  refine ⟨fun _ s ↦ k s, fun _ ↦ 1, fun _ s ↦ hk s, fun _ _ _ s t ↦ Commute.all (k s) (k t),
    fun _ s ↦ (mul_one (k s)).trans (one_mul (k s)).symm, fun _ s ↦ ⟨1, wordLE_gen k s⟩, fun s ↦ ?_⟩
  have h1 : ((Finset.univ : Finset (Fin m → Bool)).toList.map fun _ ↦ k s).prod = k s ^ 2 ^ m := by
    rw [List.map_const', List.prod_replicate, Finset.length_toList, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  show WordLE k (1 * (m + 1)) (((Finset.univ : Finset (Fin m → Bool)).toList.map fun _ ↦ k s).prod)
  rw [h1]
  cases m with
  | zero =>
    rw [pow_zero, pow_one]
    exact (wordLE_gen k s).mono (by omega)
  | succ m =>
    rw [show (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m from pow_succ' 2 m, pow_mul, pow_two, hk s, one_pow]
    exact wordLE_one k _

/-- A generator which is already among the `k s` has a spreading family over them. -/
theorem spreadingFamily_self {G σ : Type*} [Group G] (k : σ → G) (s : σ) : SpreadingFamily (k s) k 1 := by
  intro r
  refine ⟨fun _ ↦ 1, fun _ ↦ wordLE_one _ _, fun _ ↦ ?_, fun t ↦ Or.inl fun _ ↦ Commute.one_right (k t)⟩
  show WordLE k (1 * (r + 1)) ((1 : G)⁻¹ * k s * 1)
  rw [inv_one, one_mul (k s), mul_one (k s)]
  exact (wordLE_gen k s).mono (by omega)

/-- The criterion applies to a commutative group which is generated by finitely many involutions. -/
example {G σ : Type} [CommGroup G] [Finite σ] [Nonempty σ] {k : σ → G} (hk : ∀ s, k s * k s = 1)
    (hgen : Subgroup.closure (Set.range k) = ⊤) : HasPropertyT G := by
  obtain ⟨s⟩ := ‹Nonempty σ›
  have : Nonempty σ := ⟨s⟩
  refine hasPropertyT_of_cheapCopies (cheapCopies_of_comm hk) (spreadingFamily_self k s) ?_
  rw [Set.insert_eq_of_mem (Set.mem_range_self (f := k) s)]
  exact hgen

/-- The generator of the infinite cyclic group has no cheap copies, because it is not an involution. -/
theorem not_cheapCopies_int (C : ℕ) : ¬ CheapCopies (fun _ : Unit ↦ Multiplicative.ofAdd (1 : ℤ)) C := by
  intro h
  have h1 : Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (1 : ℤ) = 1 := h.mul_self ()
  have h2 := congrArg Multiplicative.toAdd h1
  change (1 : ℤ) + 1 = 0 at h2
  omega

/-- An element other than the identity has no spreading family over the identity: it would be conjugate to a word in the
identity. -/
theorem not_spreadingFamily {G : Type*} [Group G] {g : G} (hg : g ≠ 1) (C : ℕ) :
    ¬ SpreadingFamily g (fun _ : Unit ↦ (1 : G)) C := by
  intro h
  obtain ⟨q, -, hq, -⟩ := h 0
  let i : Fin 0 → Bool := fun j ↦ j.elim0
  obtain ⟨w, -, hw⟩ := hq i
  have h1 : (w.map fun _ ↦ (1 : G)).prod = 1 := by rw [List.map_const', List.prod_replicate, one_pow]
  have h2 : (q i)⁻¹ * g * q i = 1 := hw.symm.trans h1
  apply hg
  calc g = q i * ((q i)⁻¹ * g * q i) * (q i)⁻¹ := by group
    _ = 1 := by rw [h2, mul_one, mul_inv_cancel]

/-! ### No tape -/

/-- `0V` is trivial and has property (T), so the equivalence `hasPropertyT_brinV_iff` needs `1 ≤ n`. -/
example : HasPropertyT (brinV 0) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype (brinV 0)
  exact hasPropertyT_of_fintype (brinV 0)

end BrinNvKazhdan
