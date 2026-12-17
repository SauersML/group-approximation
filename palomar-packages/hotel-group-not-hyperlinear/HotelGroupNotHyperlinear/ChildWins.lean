/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import HotelGroupNotHyperlinear.Matrices
public import HotelGroupNotHyperlinear.Corner
public import HotelGroupNotHyperlinear.Models
public import HotelGroupNotHyperlinear.Games
public import HotelGroupNotHyperlinear.Rules
public import HotelGroupNotHyperlinear.OneRoom
public import HotelGroupNotHyperlinear.Child

/-!
# The child is quiet and beats the family

The parents live in the rooms `k` and `k'`, and the opponent lives in the room `i`.

* `energy_child_le`: **the programs hardly move the child.**  A program that is seen through `σ p i` works in the room `i`.  It
  notices neither the lamp nor the check, and it moves the parents only as much as its copy in the room `i` moves the averaged
  list.  This room is silent.  Both parents change, so the brood moves at most twice as much, and the newcomer costs a factor
  `1 / √h`;
* `le_duel_child`: **the child wins as often as the litter of the two parents,** up to small errors and the share `h` of the
  newcomer.  The averages hardly change the family, and the check hardly moves what hangs in the rooms, but it notices the lamp.
  So the brood is almost the litter.

The first part is about lists alone.  The litter is an average over the lamp and the order of the parents
(`litter_eq_lavg`), so an estimate for one sort of products is an estimate for the litter.
-/

@[expose] public section

-- Some terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

set_option autoImplicit false

set_option linter.unusedSectionVars false

open scoped Matrix

namespace HotelGroupNotHyperlinear.Proof.Silent

open Hotel Labels

open Crew (halves halves_sub signed lnorm_halves_le lnorm_halves_sub_le lnorm_halves_comm_le)

noncomputable section

section Lists

variable {d : ℕ} {ι κ S : Type*} [Fintype ι] [Fintype κ] [Fintype S]

/-! ### The four sorts of products -/

/-- What stands between the two parents. -/
private def lamp (x : UMat d) (θ : Bool) : UMat d := cond θ x 1

private theorem conj_lamp_false (v x : UMat d) : v * lamp x false * v⁻¹ = 1 := by
  show v * 1 * v⁻¹ = 1
  rw [mul_one, mul_inv_cancel]

/-- All products `u m v`. -/
private def between (m : Mat d) (A B : ι → Mat d) : ι × ι → Mat d := lmul (fun i => A i * m) B

/-- The products of one sort, without the factor `1 / 2`.  The first sign says what stands in the middle, the second one gives
the order of the parents. -/
private def quarter (m : Bool → Mat d) (A B : ι → Mat d) (θ o : Bool) : ι × ι → Mat d :=
  cond o (between (m θ) B A) (between (m θ) A B)

private theorem quarter_smul (m : Bool → Mat d) (A B : ι → Mat d) (θ o : Bool) (p : ι × ι) :
    quarter (fun θ => sign θ • m θ) A B θ o p = sign θ • quarter m A B θ o p := by
  cases o
  · show A p.1 * (sign θ • m θ) * B p.2 = sign θ • (A p.1 * m θ * B p.2)
    rw [Matrix.mul_smul, Matrix.smul_mul]
  · show B p.1 * (sign θ • m θ) * A p.2 = sign θ • (B p.1 * m θ * A p.2)
    rw [Matrix.mul_smul, Matrix.smul_mul]

private theorem half_eq : (√(Fintype.card Bool : ℝ))⁻¹ * (√(Fintype.card Bool : ℝ))⁻¹ = 1 / 2 := by
  have h := inv_sqrt_card_sq Bool
  rw [sq] at h
  rw [h, Fintype.card_bool]
  norm_num

/-- The litter is an average over the lamp and the order of the parents. -/
private theorem litter_eq_lavg (x : UMat d) (A B : ι → Mat d) :
    litter x A B = lavg fun θ => lavg (quarter (fun θ => (lamp x θ : Mat d)) A B θ) := by
  funext q
  obtain ⟨θ, o, p⟩ := q
  have e : litter x A B (θ, o, p) = (1 / 2 : ℝ) • quarter (fun θ => (lamp x θ : Mat d)) A B θ o p := by
    cases θ <;> cases o
    · show (1 / 2 : ℝ) • (A p.1 * B p.2) = (1 / 2 : ℝ) • (A p.1 * (1 : Mat d) * B p.2)
      rw [Matrix.mul_one]
    · show (1 / 2 : ℝ) • (B p.1 * A p.2) = (1 / 2 : ℝ) • (B p.1 * (1 : Mat d) * A p.2)
      rw [Matrix.mul_one]
    · rfl
    · rfl
  rw [e, ← half_eq, ← smul_smul]
  rfl

private theorem full_litter {A B : ι → Mat d} (hA : Full A) (hB : Full B) (x : UMat d) : Full (litter x A B) := by
  rw [litter_eq_lavg]
  refine Full.lavg fun θ => Full.lavg fun o => ?_
  cases o
  · exact (full_mulu hA (lamp x θ)).lmul hB
  · exact (full_mulu hB (lamp x θ)).lmul hA

private theorem bdd_litter {A B : ι → Mat d} (hA : Bdd A) (hB : Bdd B) (x : UMat d) : Bdd (litter x A B) := by
  rw [litter_eq_lavg]
  refine Bdd.lavg fun θ => Bdd.lavg fun o => ?_
  cases o
  · exact (bdd_mulu hA (lamp x θ)).lmul hB
  · exact (bdd_mulu hB (lamp x θ)).lmul hA

/-! ### Two litters are close if the parents and the middles are close -/

private theorem lnorm_between_sub_le {A A' B B' : ι → Mat d} (hA : Bdd A) (hA' : Bdd A') (hB : Bdd B) (m : Mat d) (m' : UMat d) :
    lnorm (between m A B - between (m' : Mat d) A' B') ≤ lnorm (A - A') + lnorm (B - B') + mnorm (m - (m' : Mat d)) := by
  have h1 : lnorm (between m A B - between (m' : Mat d) A' B')
      ≤ lnorm ((fun i => A i * m) - fun i => A' i * (m' : Mat d)) + lnorm (B - B') :=
    lnorm_lmul_sub_le (bdd_mulu hA' m') hB
  have h2 := right_close m m' hA A'
  linarith

private theorem lnorm_lavg_sub_litter_le {A A' B B' : ι → Mat d} (hA : Bdd A) (hA' : Bdd A') (hB : Bdd B) (hB' : Bdd B')
    {m : Bool → Mat d} {x : UMat d} {a b ε : ℝ} (h1 : lnorm (A - A') ≤ a) (h2 : lnorm (B - B') ≤ b)
    (h3 : ∀ θ, mnorm (m θ - (lamp x θ : Mat d)) ≤ ε) :
    lnorm ((lavg fun θ => lavg (quarter m A B θ)) - litter x A' B') ≤ a + b + ε := by
  have ha : 0 ≤ a := (lnorm_nonneg _).trans h1
  have hb : 0 ≤ b := (lnorm_nonneg _).trans h2
  have hε : 0 ≤ ε := (mnorm_nonneg _).trans (h3 true)
  have h0 : 0 ≤ a + b + ε := add_nonneg (add_nonneg ha hb) hε
  rw [litter_eq_lavg]
  refine lnorm_lavg_sub_le h0 fun θ => lnorm_lavg_sub_le h0 fun o => ?_
  have h4 := h3 θ
  cases o
  · have h5 := lnorm_between_sub_le (B' := B') hA hA' hB (m θ) (lamp x θ)
    show lnorm (between (m θ) A B - between (lamp x θ : Mat d) A' B') ≤ a + b + ε
    linarith
  · have h5 := lnorm_between_sub_le (B' := A') hB hB' hA (m θ) (lamp x θ)
    show lnorm (between (m θ) B A - between (lamp x θ : Mat d) B' A') ≤ a + b + ε
    linarith

/-! ### Moves -/

private theorem lconj_between (v m : UMat d) (A B : ι → Mat d) :
    lconj v (between (m : Mat d) A B) = between ((v * m * v⁻¹ : UMat d) : Mat d) (lconj v A) (lconj v B) :=
  (lconj_lmul v (fun i => A i * (m : Mat d)) B).trans
    (congrArg (fun Z : ι → Mat d => lmul Z (lconj v B)) (lconj_mulu v m A))

private theorem lconj_litter (v x : UMat d) (A B : ι → Mat d) :
    lconj v (litter x A B)
      = lavg fun θ => lavg (quarter (fun θ => ((v * lamp x θ * v⁻¹ : UMat d) : Mat d)) (lconj v A) (lconj v B) θ) := by
  rw [litter_eq_lavg, lconj_lavg]
  refine congrArg lavg (funext fun θ => ?_)
  show lconj v (lavg (quarter (fun θ => (lamp x θ : Mat d)) A B θ))
    = lavg (quarter (fun θ => ((v * lamp x θ * v⁻¹ : UMat d) : Mat d)) (lconj v A) (lconj v B) θ)
  rw [lconj_lavg]
  refine congrArg lavg (funext fun o => ?_)
  cases o
  · exact lconj_between v (lamp x θ) A B
  · exact lconj_between v (lamp x θ) B A

/-- A move that hardly notices the lamp moves the litter only as much as both parents together. -/
private theorem lnorm_move_litter_le {A B : ι → Mat d} (hA : Bdd A) (hB : Bdd B) {v x : UMat d} {a b ε : ℝ}
    (h1 : lnorm (lconj v A - A) ≤ a) (h2 : lnorm (lconj v B - B) ≤ b)
    (h3 : mnorm (((v * x * v⁻¹ : UMat d) : Mat d) - (x : Mat d)) ≤ ε) :
    lnorm (lconj v (litter x A B) - litter x A B) ≤ a + b + ε := by
  rw [lconj_litter]
  refine lnorm_lavg_sub_litter_le (hA.lconj v) hA (hB.lconj v) hB h1 h2 fun θ => ?_
  cases θ
  · have e : ((v * lamp x false * v⁻¹ : UMat d) : Mat d) - (lamp x false : Mat d) = 0 := by
      rw [conj_lamp_false]
      exact sub_self (1 : Mat d)
    show mnorm (((v * lamp x false * v⁻¹ : UMat d) : Mat d) - (lamp x false : Mat d)) ≤ ε
    rw [e, mnorm_zero]
    exact (mnorm_nonneg _).trans h3
  · exact h3

/-! ### The check -/

private theorem smul_rot (s c : ℝ) (m : Mat d) : s • c • c • m = c • c • s • m := by
  rw [smul_comm s c (c • m), smul_comm s c m]

private theorem signed_lconj_litter (w x : UMat d) (A B : ι → Mat d) :
    signed (fun q : Bool × Bool × (ι × ι) => q.1) (lconj w (litter x A B))
      = lavg fun θ => lavg
        (quarter (fun θ => sign θ • ((w * lamp x θ * w⁻¹ : UMat d) : Mat d)) (lconj w A) (lconj w B) θ) := by
  rw [lconj_litter]
  funext q
  obtain ⟨θ, o, p⟩ := q
  have e := quarter_smul (fun θ => ((w * lamp x θ * w⁻¹ : UMat d) : Mat d)) (lconj w A) (lconj w B) θ o p
  show sign θ • (√(Fintype.card Bool : ℝ))⁻¹ • (√(Fintype.card Bool : ℝ))⁻¹
      • quarter (fun θ => ((w * lamp x θ * w⁻¹ : UMat d) : Mat d)) (lconj w A) (lconj w B) θ o p
    = (√(Fintype.card Bool : ℝ))⁻¹ • (√(Fintype.card Bool : ℝ))⁻¹
      • quarter (fun θ => sign θ • ((w * lamp x θ * w⁻¹ : UMat d) : Mat d)) (lconj w A) (lconj w B) θ o p
  rw [e]
  exact smul_rot _ _ _

private theorem mnorm_neg_eq (m : Mat d) : mnorm (-m) = mnorm m := by
  have h := mnorm_sub_rev (0 : Mat d) m
  rwa [zero_sub, sub_zero] at h

/-- If the check hardly moves the parents and turns the lamp into its negative, then the members of the litter answer it by the
lamp. -/
private theorem lnorm_signed_litter_le {A B : ι → Mat d} (hA : Bdd A) (hB : Bdd B) {w x : UMat d} {a b ε : ℝ}
    (h1 : lnorm (lconj w A - A) ≤ a) (h2 : lnorm (lconj w B - B) ≤ b)
    (h3 : mnorm (((w * x * w⁻¹ : UMat d) : Mat d) + (x : Mat d)) ≤ ε) :
    lnorm (signed (fun q : Bool × Bool × (ι × ι) => q.1) (lconj w (litter x A B)) - litter x A B) ≤ a + b + ε := by
  rw [signed_lconj_litter]
  refine lnorm_lavg_sub_litter_le (hA.lconj w) hA (hB.lconj w) hB h1 h2 fun θ => ?_
  cases θ
  · have e : sign false • ((w * lamp x false * w⁻¹ : UMat d) : Mat d) - (lamp x false : Mat d) = 0 := by
      rw [conj_lamp_false, show Labels.sign false = 1 from if_neg Bool.false_ne_true, one_smul]
      exact sub_self (1 : Mat d)
    show mnorm (sign false • ((w * lamp x false * w⁻¹ : UMat d) : Mat d) - (lamp x false : Mat d)) ≤ ε
    rw [e, mnorm_zero]
    exact (mnorm_nonneg _).trans h3
  · have e : sign true • ((w * lamp x true * w⁻¹ : UMat d) : Mat d) - (lamp x true : Mat d)
        = -(((w * lamp x true * w⁻¹ : UMat d) : Mat d) + (lamp x true : Mat d)) := by
      rw [show Labels.sign true = -1 from if_pos rfl, neg_one_smul]
      abel
    show mnorm (sign true • ((w * lamp x true * w⁻¹ : UMat d) : Mat d) - (lamp x true : Mat d)) ≤ ε
    rw [e, mnorm_neg_eq]
    exact h3

/-! ### The brood -/

private theorem brood_eq (w x : UMat d) (A B : ι → Mat d) :
    brood w x A B = halves (fun q : Bool × Bool × (ι × ι) => q.1) w (litter x A B) := rfl

/-- **A move that hardly notices the check and the lamp** moves the brood only as much as both parents together. -/
private theorem lnorm_move_brood_le {A B : ι → Mat d} (hA : Bdd A) (hB : Bdd B) {v w x : UMat d} {a b ε : ℝ}
    (h1 : lnorm (lconj v A - A) ≤ a) (h2 : lnorm (lconj v B - B) ≤ b)
    (hw : mnorm (((v * w * v⁻¹ : UMat d) : Mat d) - (w : Mat d)) ≤ ε)
    (hx : mnorm (((v * x * v⁻¹ : UMat d) : Mat d) - (x : Mat d)) ≤ ε) :
    lnorm (lconj v (brood w x A B) - brood w x A B) ≤ a + b + 2 * ε := by
  have h3 := (lnorm_halves_comm_le (fun q : Bool × Bool × (ι × ι) => q.1) v w (bdd_litter hA hB x)).trans hw
  have h4 := lnorm_halves_le (fun q : Bool × Bool × (ι × ι) => q.1) w (lconj v (litter x A B) - litter x A B)
  rw [← halves_sub] at h4
  have h5 := lnorm_move_litter_le hA hB h1 h2 hx
  have h6 := lnorm_sub_le (lconj v (halves (fun q : Bool × Bool × (ι × ι) => q.1) w (litter x A B)))
    (halves (fun q : Bool × Bool × (ι × ι) => q.1) w (lconj v (litter x A B)))
    (halves (fun q : Bool × Bool × (ι × ι) => q.1) w (litter x A B))
  rw [brood_eq]
  linarith

/-- **The brood is almost the litter** of parents that are close, if the check hardly moves these and notices the lamp. -/
private theorem lnorm_brood_sub_litter_le {A A' B B' : ι → Mat d} (hA : Bdd A) (hA' : Bdd A') (hB : Bdd B) (hB' : Bdd B')
    {w x : UMat d} {a ε : ℝ} (h1 : lnorm (A - A') ≤ a) (h2 : lnorm (B - B') ≤ a) (h3 : lnorm (lconj w A' - A') ≤ a)
    (h4 : lnorm (lconj w B' - B') ≤ a) (h5 : mnorm (((w * x * w⁻¹ : UMat d) : Mat d) + (x : Mat d)) ≤ ε) :
    lnorm (brood w x A B - litter x A' B') ≤ 3 * a + ε / 2 := by
  have h6 : lnorm (litter x A B - litter x A' B') ≤ a + a + 0 := by
    rw [litter_eq_lavg x A B]
    exact lnorm_lavg_sub_litter_le hA hA' hB hB' h1 h2 fun θ => le_of_eq (by rw [sub_self, mnorm_zero])
  have h7 := lnorm_halves_le (fun q : Bool × Bool × (ι × ι) => q.1) w (litter x A B - litter x A' B')
  rw [← halves_sub] at h7
  have h8 := lnorm_halves_sub_le (lnorm_signed_litter_le hA' hB' h3 h4 h5)
  have h9 := lnorm_sub_le (halves (fun q : Bool × Bool × (ι × ι) => q.1) w (litter x A B))
    (halves (fun q : Bool × Bool × (ι × ι) => q.1) w (litter x A' B')) (litter x A' B')
  rw [brood_eq]
  linarith

/-! ### Energies -/

/-- To move a list that was carried away by `s` is to move the list by the programs, seen through `s`. -/
private theorem energy_lconj (g : S → UMat d) (s : UMat d) (B : κ → Mat d) :
    energy g (lconj s B) = energy (fun t => s⁻¹ * g t * s) B := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun t _ => ?_)
  show lsq (lconj (g t) (lconj s B) - lconj s B) = lsq (lconj (s⁻¹ * g t * s) B - B)
  have e1 : s * (s⁻¹ * g t * s) = g t * s := by rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  have e2 : lconj (g t) (lconj s B) - lconj s B = lconj s (lconj (s⁻¹ * g t * s) B - B) := by
    rw [lconj_sub, ← lconj_mul (g t) s B, ← lconj_mul s (s⁻¹ * g t * s) B, e1]
  rw [e2, lsq_lconj]

/-- The newcomer has almost no choice. -/
private theorem energy_fill_le {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) {Z : κ → Mat d} (hB : Bdd Z) (hs : LSym Z) (g : S → UMat d) :
    energy g (fill h Z) ≤ energy g Z / √h := by
  have h2 := Real.sqrt_le_sqrt (esq_fill_le h0 h1 hB hs g)
  rw [Real.sqrt_mul (inv_nonneg.2 h0.le), Real.sqrt_inv] at h2
  rw [div_eq_inv_mul]
  exact h2

/-- If every program moves the list by at most `2 ν + δ`, and the squares of the `ν` add up to at most `E ^ 2`, then the energy
is at most `2 E`, up to an error. -/
private theorem energy_le_of_moves {v : S → UMat d} {B : κ → Mat d} {ν : S → ℝ} {E δ : ℝ} (hE : 0 ≤ E) (hδ : 0 ≤ δ)
    (hν : ∑ t, ν t ^ 2 ≤ E ^ 2) (h : ∀ t, lnorm (lconj (v t) B - B) ≤ 2 * ν t + δ) :
    energy v B ≤ 2 * E + (Fintype.card S + 1) * δ := by
  have hc : (0 : ℝ) ≤ Fintype.card S := Nat.cast_nonneg _
  have h1 : ∀ t, ν t ≤ E := fun t => by
    have h2 : ν t ^ 2 ≤ ∑ t, ν t ^ 2 := Finset.single_le_sum (fun t _ => sq_nonneg (ν t)) (Finset.mem_univ t)
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq (h2.trans hν) hE)
  refine Real.sqrt_le_iff.2
    ⟨add_nonneg (mul_nonneg zero_le_two hE) (mul_nonneg (add_nonneg hc zero_le_one) hδ), ?_⟩
  calc esq v B ≤ ∑ t, (4 * ν t ^ 2 + (4 * E * δ + δ ^ 2)) := Finset.sum_le_sum fun t _ => by
        show lsq (lconj (v t) B - B) ≤ 4 * ν t ^ 2 + (4 * E * δ + δ ^ 2)
        rw [← lnorm_sq]
        have h2 := pow_le_pow_left₀ (lnorm_nonneg _) (h t) 2
        have h3 : ν t * δ ≤ E * δ := mul_le_mul_of_nonneg_right (h1 t) hδ
        have h4 : (2 * ν t + δ) ^ 2 = 4 * ν t ^ 2 + 4 * (ν t * δ) + δ ^ 2 := by ring
        rw [h4] at h2
        linarith
    _ = 4 * ∑ t, ν t ^ 2 + Fintype.card S * (4 * E * δ + δ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (2 * E + (Fintype.card S + 1) * δ) ^ 2 := by
        have h2 : 0 ≤ E * δ := mul_nonneg hE hδ
        have h3 : 0 ≤ (Fintype.card S : ℝ) * δ ^ 2 := mul_nonneg hc (sq_nonneg δ)
        have h4 : 0 ≤ (Fintype.card S : ℝ) ^ 2 * δ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg δ)
        have h5 : (2 * E + (Fintype.card S + 1) * δ) ^ 2 = 4 * E ^ 2 + Fintype.card S * (4 * E * δ + δ ^ 2)
            + (4 * (E * δ) + (Fintype.card S : ℝ) ^ 2 * δ ^ 2 + (Fintype.card S : ℝ) * δ ^ 2 + δ ^ 2) := by ring
        rw [h5]
        linarith [sq_nonneg δ]

/-! ### The game -/

/-- A list `B` that is close to a full list `L` is moved by `u r` and filled up.  Against `X` it gains almost as much as `L` gains
against `r X`, and the newcomer costs at most its own share. -/
private theorem le_duel_fill {M : ℕ} (hd : 0 < d) (l : ι → Fin (M + 1)) {X : ι → Mat d} (hX : Full X) (l' : κ → Fin (M + 1))
    {B L : κ → Mat d} (hB : Bdd B) (hL : Full L) {u r : UMat d} (hu : u * u = 1) (hr : r * r = 1) {h δ : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1) (hδ : lnorm (B - L) ≤ δ) :
    (1 - h) * gain l (lconj r X) l' L - h - 4 * δ ≤ duel u l X (fillLab l') (fill h (lconj (u * r) B)) := by
  have hδ0 : 0 ≤ δ := (lnorm_nonneg _).trans hδ
  have hLn : lnorm L = 1 := lnorm_full hd.ne' hL
  have hBn : lnorm B ≤ 1 := hB.lnorm_le
  have h1' : 0 ≤ 1 - h := sub_nonneg.2 h1
  -- the swaps are undone
  have e : lconj u (lconj (u * r) B) = lconj r B := by rw [← lconj_mul, ← mul_assoc, hu, one_mul]
  have h2 := le_gain_fill l hX l' (lconj (u * r) B) h1 u
  rw [e, gain_move l X l' B hr, msq_root hd (hB.lconj (u * r)) h0 h1, lsq_lconj] at h2
  -- the game hardly notices the difference
  have h3 := gain_sub_le l (hX.lconj r) l' B L
  have h4 : lnorm (B - L) * (lnorm B + lnorm L) ≤ δ * 2 :=
    mul_le_mul hδ (by linarith) (add_nonneg (lnorm_nonneg _) (lnorm_nonneg _)) hδ0
  -- the newcomer is short
  have h5 : 1 - 2 * δ ≤ lsq B := by
    have h6 := lnorm_le_add L B
    rw [hLn, lnorm_sub_rev] at h6
    rw [← lnorm_sq]
    have h7 : 0 ≤ (lnorm B - 1) ^ 2 := sq_nonneg _
    have h8 : (lnorm B - 1) ^ 2 = lnorm B ^ 2 - 2 * lnorm B + 1 := by ring
    linarith
  have h6 := mul_le_mul_of_nonneg_left (h3.trans h4) h1'
  have h7 := mul_le_mul_of_nonneg_left h5 h1'
  have h8 : 0 ≤ h * δ := mul_nonneg h0 hδ0
  rw [mul_sub] at h6
  have h9 : (1 - h) * (1 - 2 * δ) = 1 - h - 2 * δ + 2 * (h * δ) := by ring
  have h10 : (1 - h) * (δ * 2) = 2 * δ - 2 * (h * δ) := by ring
  rw [h9] at h7
  rw [h10] at h6
  rw [duel_eq_gain]
  linarith

end Lists

/-! ### The child -/

section Child

variable {S : Type} [Fintype S] {d n M : ℕ} {η C ε h : ℝ} (R : SilentRooms S d n η C ε) {i k k' : Fin n}
  {ι : Type} [Fintype ι] {X : ι → Mat d}

/-- **The child is quiet.** -/
theorem energy_child_le (hε : 0 ≤ ε) (hk : k ≠ i) (hk' : k' ≠ i) (hX : Bdd X) (h0 : 0 < h) (h1 : h ≤ 1)
    (hB : Bdd (brood R.w R.x (R.parent i k X) (R.parent i k' X)))
    (hs : LSym (brood R.w R.x (R.parent i k X) (R.parent i k' X))) :
    energy R.g (child h (R.u * R.r i) R.w R.x (R.parent i k X) (R.parent i k' X))
      ≤ (2 * η * energy R.g X + 10 * (Fintype.card S + 1) * ε) / √h := by
  have hZ : Bdd fun j => R.L i (X j) := R.L_bdd i ι X hX
  have hP : Bdd (R.parent i k X) := hZ.lconj _
  have hP' : Bdd (R.parent i k' X) := hZ.lconj _
  -- one program
  have h2 : ∀ t, lnorm (lconj ((R.u * R.r i)⁻¹ * R.g t * (R.u * R.r i)) (brood R.w R.x (R.parent i k X) (R.parent i k' X))
      - brood R.w R.x (R.parent i k X) (R.parent i k' X))
        ≤ 2 * lnorm (lconj (R.c i t) (fun j => R.L i (X j)) - fun j => R.L i (X j)) + 4 * ε := fun t => by
    have h3 : lnorm (lconj ((R.u * R.r i)⁻¹ * R.g t * (R.u * R.r i)) (R.parent i k X) - R.parent i k X)
        ≤ lnorm (lconj (R.c i t) (fun j => R.L i (X j)) - fun j => R.L i (X j)) + ε :=
      R.hang i k hk t ι (fun j => R.L i (X j)) hZ
    have h4 : lnorm (lconj ((R.u * R.r i)⁻¹ * R.g t * (R.u * R.r i)) (R.parent i k' X) - R.parent i k' X)
        ≤ lnorm (lconj (R.c i t) (fun j => R.L i (X j)) - fun j => R.L i (X j)) + ε :=
      R.hang i k' hk' t ι (fun j => R.L i (X j)) hZ
    have h5 := lnorm_move_brood_le hP hP' h3 h4 (R.blind_w i t) (R.blind_x i t)
    linarith
  -- all programs
  have h3 : ∑ t, lnorm (lconj (R.c i t) (fun j => R.L i (X j)) - fun j => R.L i (X j)) ^ 2
      ≤ energy (R.c i) (fun j => R.L i (X j)) ^ 2 := by
    rw [energy_sq]
    exact le_of_eq (Finset.sum_congr rfl fun t _ => lnorm_sq _)
  have h4 := energy_le_of_moves (energy_nonneg (R.c i) fun j => R.L i (X j)) (mul_nonneg zero_le_four hε) h3 h2
  have h5 := R.silent i ι X hX
  have h6 : 0 ≤ (Fintype.card S : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  -- the newcomer
  have h7 : energy R.g (child h (R.u * R.r i) R.w R.x (R.parent i k X) (R.parent i k' X))
      ≤ energy R.g (lconj (R.u * R.r i) (brood R.w R.x (R.parent i k X) (R.parent i k' X))) / √h :=
    energy_fill_le h0 h1 (hB.lconj _) (hs.lconj _) R.g
  refine h7.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg h))
  rw [energy_lconj]
  refine h4.trans ?_
  have h8 : ((Fintype.card S : ℝ) + 1) * (4 * ε) = 4 * (Fintype.card S * ε) + 4 * ε := by ring
  have h9 : 10 * ((Fintype.card S : ℝ) + 1) * ε = 10 * (Fintype.card S * ε) + 10 * ε := by ring
  rw [h8, h9]
  linarith

/-- **The child beats the family,** if the litter of the two parents does. -/
theorem le_duel_child (hd : 0 < d) (hC : 0 ≤ C) (hε : 0 ≤ ε) {l : ι → Fin (M + 1)} (hX : Full X)
    (h0 : 0 < h) (h1 : h ≤ 1) (hB : Bdd (brood R.w R.x (R.parent i k X) (R.parent i k' X))) :
    (1 - h) * gain l (lconj (R.r i) X) (litterGen l) (litter R.x (lconj (R.r k) X) (lconj (R.r k') X))
        - h - 20 * (C * energy R.g X + ε)
      ≤ duel R.u l X (fillLab (litterGen l))
          (child h (R.u * R.r i) R.w R.x (R.parent i k X) (R.parent i k' X)) := by
  have hb : Bdd X := hX.bdd
  have hZ : Bdd fun j => R.L i (X j) := R.L_bdd i ι X hb
  have hP : ∀ q : Fin n, Bdd (R.parent i q X) := fun q => hZ.lconj _
  -- the averages hardly change the parents
  have h2 : ∀ q : Fin n, lnorm (R.parent i q X - lconj (R.r q) X) ≤ C * energy R.g X + ε := fun q => by
    have e : R.parent i q X - lconj (R.r q) X = lconj (R.r q) ((fun j => R.L i (X j)) - X) :=
      (lconj_sub (R.r q) (fun j => R.L i (X j)) X).symm
    rw [e, lnorm_lconj]
    exact R.near i ι X hb
  -- the check hardly moves them
  have h3 : ∀ q : Fin n, lnorm (lconj R.w (lconj (R.r q) X) - lconj (R.r q) X) ≤ C * energy R.g X + ε :=
    fun q => R.check q ι X hb
  have h4 := lnorm_brood_sub_litter_le (hP k) (hb.lconj (R.r k)) (hP k') (hb.lconj (R.r k')) (h2 k) (h2 k') (h3 k) (h3 k')
    R.notice
  have h5 : 0 ≤ C * energy R.g X := mul_nonneg hC (energy_nonneg _ _)
  refine le_trans ?_ (le_duel_fill hd l hX (litterGen l) hB (full_litter (hX.lconj (R.r k)) (hX.lconj (R.r k')) R.x) R.u_sq
    (R.r_sq i) h0.le h1 h4)
  linarith

end Child

end

end HotelGroupNotHyperlinear.Proof.Silent
