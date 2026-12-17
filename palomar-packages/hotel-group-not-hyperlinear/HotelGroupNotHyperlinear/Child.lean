/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import HotelGroupNotHyperlinear.Matrices
public import HotelGroupNotHyperlinear.Models
public import HotelGroupNotHyperlinear.Games
public import HotelGroupNotHyperlinear.Rules
public import HotelGroupNotHyperlinear.OneRoom

/-!
# The child of a family

`A` and `B` are two bounded lists, in two rooms, and `l` gives the generations of their members.

* `litter x A B`: all products of two parents, one in each room, in both orders, and with the lamp `x` between them or not.
  An index is `(lamp, order, a, b)`, where `lamp = true` means that the lamp is on;
* `litterGen l`: a product is one generation later than the later one of its parents, but never later than `M`;
* `brood w x A B`: of a product without the lamp we keep the part that the check `w` leaves alone, and of a product with the
  lamp the part that `w` turns into its negative;
* `child h t w x A B`: the brood is moved by `t`, it gets the share `1 - h`, and one newcomer fills up the rest.  The newcomer has
  the generation `0`;
* `SilentRooms.parent R i k X`: the list `X`, made quiet for the room `i` by the average `R.L i`, and then carried to the room `k`.

The child of `A` and `B` is again a full list, its members come in pairs `u`, `u*` of the same generation, and its late generations
are thin:

* `bdd_brood`: the products of two parents form four bounded lists, each with the factor `1 / 2`, and the projections by the check
  keep them bounded;
* `brood_pairs`, `child_pairs`: the adjoint of the product of `a` and `b` is the product of `b*` and `a*` in the other order;
* `full_child`: so the brood is symmetric, and one newcomer makes it full;
* `thin_child`: a product of the generation `m + 1` or later has a parent of the generation `m` or later.  This happens in two
  ways, for the first parent and for the second one.  The four sorts of products share the matrix `r`: the two sorts without the
  lamp see one part of it, the two sorts with the lamp see the other part, and each sort has the weight `1 / 4`.  So the two ways
  cost nothing.  The share `1 - h` of the brood is the step from `(1 - h) ^ m` to `(1 - h) ^ (m + 1)`.
-/

@[expose] public section

-- Some terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

/-! ## The part that a check keeps -/

section

open Matrix

open scoped ComplexOrder

namespace HotelGroupNotHyperlinear.Proof.Crew

open Labels Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-! ### A check, and an answer for each member -/

/-- Every member keeps the part that answers the check `w` as `θ` says. -/
def halves (θ : κ → Bool) (w : UMat d) (Z : κ → Mat d) : κ → Mat d := fun k => half (θ k) w (Z k)

theorem msq_half_le (θ : Bool) (w : UMat d) (m : Mat d) : msq (half θ w m) ≤ msq m := by
  have h := msq_half w m
  cases θ
  · linarith [msq_nonneg (half true w m)]
  · linarith [msq_nonneg (half false w m)]

theorem lnorm_halves_le (θ : κ → Bool) (w : UMat d) (Z : κ → Mat d) : lnorm (halves θ w Z) ≤ lnorm Z :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun _ _ => msq_half_le _ _ _)

theorem halves_sub (θ : κ → Bool) (w : UMat d) (Z Z' : κ → Mat d) :
    halves θ w Z - halves θ w Z' = halves θ w (Z - Z') := funext fun k => (map_sub (half (θ k) w) (Z k) (Z' k)).symm

/-- A list with other signs. -/
def signed (θ : κ → Bool) (Z : κ → Mat d) : κ → Mat d := fun k => sign (θ k) • Z k

theorem halves_eq (θ : κ → Bool) (w : UMat d) (Z : κ → Mat d) :
    halves θ w Z = (1 / 2 : ℝ) • (Z + signed θ (lconj w Z)) := rfl

theorem lnorm_signed (θ : κ → Bool) (Z : κ → Mat d) : lnorm (signed θ Z) = lnorm Z := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun k _ => ?_)
  show msq (sign (θ k) • Z k) = msq (Z k)
  rw [msq_real_smul, sign_sq, one_mul]

/-- If the members answer the check as `θ` says, up to `ρ`, then the list changes by at most `ρ / 2`. -/
theorem lnorm_halves_sub_le {θ : κ → Bool} {w : UMat d} {Z : κ → Mat d} {ρ : ℝ}
    (h : lnorm (signed θ (lconj w Z) - Z) ≤ ρ) : lnorm (halves θ w Z - Z) ≤ ρ / 2 := by
  have e : halves θ w Z - Z = (1 / 2 : ℝ) • (signed θ (lconj w Z) - Z) := by
    rw [halves_eq]
    module
  rw [e, lnorm_rsmul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- A move `v` that nearly commutes with the check nearly commutes with `halves`. -/
theorem lnorm_halves_comm_le (θ : κ → Bool) (v w : UMat d) {Z : κ → Mat d} (hZ : Bdd Z) :
    lnorm (lconj v (halves θ w Z) - halves θ w (lconj v Z))
      ≤ mnorm (((v * w * v⁻¹ : UMat d) : Mat d) - (w : Mat d)) := by
  have e1 : lconj v (lconj w Z) = lconj (v * w * v⁻¹) (lconj v Z) := by
    rw [← lconj_mul, ← lconj_mul, inv_mul_cancel_right]
  have e2 : lconj v (signed θ (lconj w Z)) = signed θ (lconj v (lconj w Z)) := by
    funext k
    show (v : Mat d) * (sign (θ k) • lconj w Z k) * (v : Mat d)ᴴ = sign (θ k) • ((v : Mat d) * lconj w Z k * (v : Mat d)ᴴ)
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have e3 : ∀ A B : κ → Mat d, signed θ A - signed θ B = signed θ (A - B) := fun A B =>
    funext fun k => (smul_sub (sign (θ k)) (A k) (B k)).symm
  have e : lconj v (halves θ w Z) - halves θ w (lconj v Z)
      = (1 / 2 : ℝ) • signed θ (lconj (v * w * v⁻¹) (lconj v Z) - lconj w (lconj v Z)) := by
    rw [halves_eq θ w Z, halves_eq θ w (lconj v Z), lconj_rsmul, lconj_add, e2, e1, ← e3]
    module
  have h := lnorm_lconj_sub_le (v * w * v⁻¹) w (hZ.lconj v)
  rw [e, lnorm_rsmul, lnorm_signed, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

end

end HotelGroupNotHyperlinear.Proof.Crew

end

/-! ## Definitions -/

section

set_option autoImplicit false

open scoped Matrix

namespace HotelGroupNotHyperlinear.Proof.Silent

open Hotel Labels

noncomputable section

variable {d M : ℕ} {ι : Type*} [Fintype ι]

/-- The products of two parents.  The sum of the squares is again `1`, because there are four sorts of them, and each has the
factor `1 / 2`. -/
def litter (x : UMat d) (A B : ι → Mat d) : Bool × Bool × (ι × ι) → Mat d
  | (false, false, q) => (1 / 2 : ℝ) • (A q.1 * B q.2)
  | (false, true, q) => (1 / 2 : ℝ) • (B q.1 * A q.2)
  | (true, false, q) => (1 / 2 : ℝ) • (A q.1 * (x : Mat d) * B q.2)
  | (true, true, q) => (1 / 2 : ℝ) • (B q.1 * (x : Mat d) * A q.2)

/-- One generation later than both parents. -/
def litterGen (l : ι → Fin (M + 1)) (q : Bool × Bool × (ι × ι)) : Fin (M + 1) := up (max (l q.2.2.1) (l q.2.2.2))

/-- What the check leaves alone, if the lamp is off, and what it turns into its negative, if the lamp is on. -/
def brood (w x : UMat d) (A B : ι → Mat d) (q : Bool × Bool × (ι × ι)) : Mat d := half q.1 w (litter x A B q)

/-- The child: the brood and one newcomer. -/
def child (h : ℝ) (t w x : UMat d) (A B : ι → Mat d) : (Bool × Bool × (ι × ι)) ⊕ Unit → Mat d :=
  fill h (lconj t (brood w x A B))

/-- The parents in the room `k`, quiet for the room `i`. -/
def SilentRooms.parent {S : Type} [Fintype S] {n : ℕ} {η C ε : ℝ} (R : SilentRooms S d n η C ε) (i k : Fin n)
    (X : ι → Mat d) : ι → Mat d := lconj (R.r k) fun j => R.L i (X j)

end

end HotelGroupNotHyperlinear.Proof.Silent

end

/-! ## The child is a family -/

section

set_option autoImplicit false

open Matrix

open scoped Matrix

namespace HotelGroupNotHyperlinear.Proof.Silent

open Hotel Labels

set_option linter.unusedSectionVars false

noncomputable section

variable {d M : ℕ} {ι : Type*} [Fintype ι] {A B : ι → Mat d} {l : ι → Fin (M + 1)} {e : ι ≃ ι} {w x : UMat d} {h : ℝ}

/-! ### The four sorts of products -/

theorem half_rsmul (θ : Bool) (w : UMat d) (c : ℝ) (m : Mat d) : half θ w (c • m) = c • half θ w m := by
  rw [half_apply, half_apply, Matrix.mul_smul, Matrix.smul_mul]
  module

/-- The products of one sort, without the factor `1 / 2`. -/
def products (x : UMat d) (A B : ι → Mat d) : Bool → Bool → ι × ι → Mat d
  | false, false => lmul A B
  | false, true => lmul B A
  | true, false => lmul (fun i => A i * (x : Mat d)) B
  | true, true => lmul (fun i => B i * (x : Mat d)) A

omit [Fintype ι] in
theorem litter_eq (x : UMat d) (A B : ι → Mat d) (θ o : Bool) (p : ι × ι) :
    litter x A B (θ, o, p) = (1 / 2 : ℝ) • products x A B θ o p := by
  cases θ <;> cases o <;> rfl

theorem bdd_products (hA : Bdd A) (hB : Bdd B) (x : UMat d) (θ o : Bool) : Bdd (products x A B θ o) := by
  cases θ <;> cases o
  · exact hA.lmul hB
  · exact hB.lmul hA
  · exact (bdd_mulu hA x).lmul hB
  · exact (bdd_mulu hB x).lmul hA

theorem bdd_brood (hA : Bdd A) (hB : Bdd B) (w x : UMat d) : Bdd (brood w x A B) := by
  have h1 : Bdd (lavg fun θ : Bool => lavg fun o : Bool => fun p => half θ w (products x A B θ o p)) :=
    Bdd.lavg fun θ => Bdd.lavg fun o => bdd_half θ w (bdd_products hA hB x θ o)
  have h2 : ((√(Fintype.card Bool : ℝ))⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_sqrt_card_sq, Fintype.card_bool]
    norm_num
  have h3 : brood w x A B = lavg fun θ : Bool => lavg fun o : Bool => fun p => half θ w (products x A B θ o p) := by
    funext q
    obtain ⟨θ, o, p⟩ := q
    show half θ w (litter x A B (θ, o, p))
      = (√(Fintype.card Bool : ℝ))⁻¹ • ((√(Fintype.card Bool : ℝ))⁻¹ • half θ w (products x A B θ o p))
    rw [litter_eq, half_rsmul, smul_smul, ← sq, h2]
  rw [h3]
  exact h1

/-! ### Pairs -/

/-- The place of the adjoint: the other order, and the partners of the two parents. -/
def partner (e : ι ≃ ι) : Bool × Bool × (ι × ι) ≃ Bool × Bool × (ι × ι) where
  toFun q := (q.1, !q.2.1, (e q.2.2.2, e q.2.2.1))
  invFun q := (q.1, !q.2.1, (e.symm q.2.2.2, e.symm q.2.2.1))
  left_inv q := by simp
  right_inv q := by simp

omit [Fintype ι] in
theorem litter_partner (hx : x * x = 1) (hAe : ∀ i, A (e i) = (A i)ᴴ) (hBe : ∀ i, B (e i) = (B i)ᴴ)
    (q : Bool × Bool × (ι × ι)) : litter x A B (partner e q) = (litter x A B q)ᴴ := by
  have hx' : (x : Mat d)ᴴ = (x : Mat d) := by rw [← coe_inv_eq, inv_eq_of_mul_eq_one_left hx]
  obtain ⟨θ, o, i, j⟩ := q
  cases θ <;> cases o
  · show (1 / 2 : ℝ) • (B (e j) * A (e i)) = ((1 / 2 : ℝ) • (A i * B j))ᴴ
    rw [conjTranspose_smul, star_trivial, conjTranspose_mul, hAe, hBe]
  · show (1 / 2 : ℝ) • (A (e j) * B (e i)) = ((1 / 2 : ℝ) • (B i * A j))ᴴ
    rw [conjTranspose_smul, star_trivial, conjTranspose_mul, hAe, hBe]
  · show (1 / 2 : ℝ) • (B (e j) * (x : Mat d) * A (e i)) = ((1 / 2 : ℝ) • (A i * (x : Mat d) * B j))ᴴ
    rw [conjTranspose_smul, star_trivial, conjTranspose_mul, conjTranspose_mul, hx', hAe, hBe, Matrix.mul_assoc]
  · show (1 / 2 : ℝ) • (A (e j) * (x : Mat d) * B (e i)) = ((1 / 2 : ℝ) • (B i * (x : Mat d) * A j))ᴴ
    rw [conjTranspose_smul, star_trivial, conjTranspose_mul, conjTranspose_mul, hx', hAe, hBe, Matrix.mul_assoc]

omit [Fintype ι] in
theorem brood_partner (hx : x * x = 1) (hAe : ∀ i, A (e i) = (A i)ᴴ) (hBe : ∀ i, B (e i) = (B i)ᴴ) (w : UMat d)
    (q : Bool × Bool × (ι × ι)) : brood w x A B (partner e q) = (brood w x A B q)ᴴ := by
  show half q.1 w (litter x A B (partner e q)) = (half q.1 w (litter x A B q))ᴴ
  rw [litter_partner hx hAe hBe, half_star]

omit [Fintype ι] in
/-- The products `a b` and `b* a*` have the same generation. -/
theorem brood_pairs (hx : x * x = 1) (hAe : ∀ i, A (e i) = (A i)ᴴ) (hBe : ∀ i, B (e i) = (B i)ᴴ)
    (hl : ∀ i, l (e i) = l i) (w : UMat d) :
    ∃ e' : Bool × Bool × (ι × ι) ≃ Bool × Bool × (ι × ι),
      ∀ q, brood w x A B (e' q) = (brood w x A B q)ᴴ ∧ litterGen l (e' q) = litterGen l q := by
  refine ⟨partner e, fun q => ⟨brood_partner hx hAe hBe w q, ?_⟩⟩
  show up (max (l (e q.2.2.2)) (l (e q.2.2.1))) = up (max (l q.2.2.1) (l q.2.2.2))
  rw [hl, hl]
  exact congrArg up (max_comm _ _)

theorem lsym_brood (hx : x * x = 1) (hAe : ∀ i, A (e i) = (A i)ᴴ) (hBe : ∀ i, B (e i) = (B i)ᴴ) (w : UMat d) :
    LSym (brood w x A B) := by
  have h1 : ladj (brood w x A B) = fun q => brood w x A B (partner e q) :=
    funext fun q => (brood_partner hx hAe hBe w q).symm
  rw [LSym, h1]
  exact cov_comp_equiv (partner e) (brood w x A B)

/-- **The child is full.** -/
theorem full_child (h0 : 0 < h) (h1 : h < 1) (hx : x * x = 1) (hA : Bdd A) (hB : Bdd B)
    (hAe : ∀ i, A (e i) = (A i)ᴴ) (hBe : ∀ i, B (e i) = (B i)ᴴ) (t w : UMat d) : Full (child h t w x A B) :=
  full_fill h0 h1.le ((bdd_brood hA hB w x).lconj t) ((lsym_brood hx hAe hBe w).lconj t)

/-- **The members of the child come in pairs.**  The newcomer is its own partner. -/
theorem child_pairs (h0 : 0 < h) (h1 : h < 1) (hx : x * x = 1) (hA : Bdd A) (hB : Bdd B)
    (hAe : ∀ i, A (e i) = (A i)ᴴ) (hBe : ∀ i, B (e i) = (B i)ᴴ) (hl : ∀ i, l (e i) = l i) (t w : UMat d) :
    ∃ e' : (Bool × Bool × (ι × ι)) ⊕ Unit ≃ (Bool × Bool × (ι × ι)) ⊕ Unit,
      ∀ q, child h t w x A B (e' q) = (child h t w x A B q)ᴴ ∧ fillLab (litterGen l) (e' q) = fillLab (litterGen l) q := by
  obtain ⟨f, hf⟩ := brood_pairs hx hAe hBe hl w
  refine ⟨Equiv.sumCongr f (Equiv.refl Unit), ?_⟩
  rintro (q | _)
  · refine ⟨?_, (hf q).2⟩
    have h2 : lconj t (brood w x A B) (f q) = (lconj t (brood w x A B) q)ᴴ := by
      show (t : Mat d) * brood w x A B (f q) * (t : Mat d)ᴴ = ((t : Mat d) * brood w x A B q * (t : Mat d)ᴴ)ᴴ
      rw [(hf q).1, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    show √(1 - h) • lconj t (brood w x A B) (f q) = (√(1 - h) • lconj t (brood w x A B) q)ᴴ
    rw [h2, conjTranspose_smul, star_trivial]
  · exact ⟨(root_spec ((bdd_brood hA hB w x).lconj t) h0.le h1.le).1.symm, rfl⟩

/-! ### Late generations are thin -/

/-- For the generations from `0` on, "thin" says no more than "bounded". -/
theorem honest_of_thin (hA : Bdd A) (hAt : Thin h l A) (n : ℕ) : Honest A fun i => thinWeight h n (l i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro r
    have h1 : ∀ i, thinWeight h 0 (l i) * hit (A i) r ≤ msq (A i) * msq r := fun i => by
      have h2 : thinWeight h 0 (l i) = 1 := by
        unfold thinWeight
        rw [if_pos (Nat.zero_le _), pow_zero, inv_one]
      rw [h2, one_mul]
      exact hit_le _ _
    calc ∑ i, thinWeight h 0 (l i) * hit (A i) r ≤ ∑ i, msq (A i) * msq r := Finset.sum_le_sum fun i _ => h1 i
      _ = lsq A * msq r := (Finset.sum_mul _ _ _).symm
      _ ≤ msq r := mul_le_of_le_one_left (msq_nonneg r) hA.lsq_le
  · exact hAt n hn

/-- If a product is late, then one of its parents is late, by one generation less.  The share `1 - h` pays for this step. -/
theorem thinWeight_up_le (h1 : h < 1) (n : ℕ) (a b : Fin (M + 1)) :
    (1 - h) * thinWeight h (n + 1) (up (max a b)) ≤ thinWeight h n a + thinWeight h n b := by
  have h2 : 0 < 1 - h := by linarith
  have h3 : 0 ≤ ((1 - h) ^ n)⁻¹ := (inv_pos.2 (pow_pos h2 n)).le
  have h4 : ∀ c : Fin (M + 1), 0 ≤ thinWeight h n c := fun c => by
    unfold thinWeight
    split_ifs
    · exact h3
    · exact le_rfl
  have ha := h4 a
  have hb := h4 b
  by_cases h5 : n + 1 ≤ ((up (max a b) : Fin (M + 1)) : ℕ)
  · have h6 : (1 - h) * thinWeight h (n + 1) (up (max a b)) = ((1 - h) ^ n)⁻¹ := by
      unfold thinWeight
      rw [if_pos h5, pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul]
    have h7 : ∀ c : Fin (M + 1), n + 1 ≤ ((up c : Fin (M + 1)) : ℕ) → thinWeight h n c = ((1 - h) ^ n)⁻¹ := fun c hc => by
      have h8 : n + 1 ≤ min M ((c : ℕ) + 1) := hc
      have h9 : n ≤ (c : ℕ) := by omega
      unfold thinWeight
      rw [if_pos h9]
    have h10 : max a b = a ∨ max a b = b := max_choice a b
    rw [h6]
    rcases h10 with h11 | h11
    · rw [h11] at h5
      have h12 := h7 a h5
      linarith
    · rw [h11] at h5
      have h12 := h7 b h5
      linarith
  · have h6 : (1 - h) * thinWeight h (n + 1) (up (max a b)) = 0 := by
      unfold thinWeight
      rw [if_neg h5, mul_zero]
    rw [h6]
    linarith

/-- Two parents, each with honest weights: together they count at most twice. -/
theorem two_parents_le {X Y : ι → Mat d} {v : ι → ℝ} (hX : Honest X v) (hY : Honest Y v) (bX : Bdd X) (bY : Bdd Y)
    (s : Mat d) : ∑ p : ι × ι, (v p.1 + v p.2) * hit (lmul X Y p) s ≤ 2 * msq s := by
  have h1 : ∑ p : ι × ι, v p.1 * hit (lmul X Y p) s ≤ msq s := honest_lmul_left hX bY s
  have h2 : ∑ p : ι × ι, v p.2 * hit (lmul X Y p) s ≤ msq s := honest_lmul_right hY bX s
  have h3 : ∑ p : ι × ι, (v p.1 + v p.2) * hit (lmul X Y p) s
      = ∑ p : ι × ι, v p.1 * hit (lmul X Y p) s + ∑ p : ι × ι, v p.2 * hit (lmul X Y p) s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => add_mul _ _ _
  rw [h3]
  linarith

theorem products_le {v : ι → ℝ} (hA : Bdd A) (hB : Bdd B) (hAv : Honest A v) (hBv : Honest B v) (x : UMat d) (θ o : Bool)
    (s : Mat d) : ∑ p : ι × ι, (v p.1 + v p.2) * hit (products x A B θ o p) s ≤ 2 * msq s := by
  cases θ <;> cases o
  · exact two_parents_le hAv hBv hA hB s
  · exact two_parents_le hBv hAv hB hA s
  · exact two_parents_le (honest_mulu hAv x) hBv (bdd_mulu hA x) hB s
  · exact two_parents_le (honest_mulu hBv x) hAv (bdd_mulu hB x) hA s

omit [Fintype ι] in
/-- A product sees only its own part of the matrix `r`. -/
theorem hit_brood (hw : (w : Mat d)ᴴ = (w : Mat d)) (x : UMat d) (A B : ι → Mat d) (θ o : Bool) (p : ι × ι) (r : Mat d) :
    hit (brood w x A B (θ, o, p)) r = 1 / 4 * hit (products x A B θ o p) (half θ w r) := by
  show hit (half θ w (litter x A B (θ, o, p))) r = _
  rw [hit_half θ hw, litter_eq, hit_rsmul]
  ring

/-- The brood, with its share `1 - h`, one generation later than the parents. -/
theorem honest_brood (h1 : h < 1) (hw : w * w = 1) (hA : Bdd A) (hB : Bdd B) (hAt : Thin h l A) (hBt : Thin h l B)
    (x : UMat d) (n : ℕ) : Honest (brood w x A B) fun q => (1 - h) * thinWeight h (n + 1) (litterGen l q) := by
  intro r
  have hw' : (w : Mat d)ᴴ = (w : Mat d) := by rw [← coe_inv_eq, inv_eq_of_mul_eq_one_left hw]
  obtain ⟨v, hv⟩ : ∃ v : ι → ℝ, v = fun i => thinWeight h n (l i) := ⟨_, rfl⟩
  have hAv : Honest A v := by
    rw [hv]
    exact honest_of_thin hA hAt n
  have hBv : Honest B v := by
    rw [hv]
    exact honest_of_thin hB hBt n
  have h2 : ∀ (θ o : Bool) (p : ι × ι), (1 - h) * thinWeight h (n + 1) (litterGen l (θ, o, p)) * hit (brood w x A B (θ, o, p)) r
      ≤ 1 / 4 * ((v p.1 + v p.2) * hit (products x A B θ o p) (half θ w r)) := fun θ o p => by
    have h3 : (1 - h) * thinWeight h (n + 1) (litterGen l (θ, o, p)) ≤ v p.1 + v p.2 := by
      rw [hv]
      exact thinWeight_up_le h1 n (l p.1) (l p.2)
    have h4 := mul_le_mul_of_nonneg_right h3 (hit_nonneg (products x A B θ o p) (half θ w r))
    rw [hit_brood hw']
    linarith
  have h5 : ∀ θ o : Bool, ∑ p : ι × ι, (1 - h) * thinWeight h (n + 1) (litterGen l (θ, o, p)) * hit (brood w x A B (θ, o, p)) r
      ≤ 1 / 2 * msq (half θ w r) := fun θ o => by
    have h6 := products_le hA hB hAv hBv x θ o (half θ w r)
    refine (Finset.sum_le_sum fun p _ => h2 θ o p).trans ?_
    rw [← Finset.mul_sum]
    linarith
  calc ∑ q : Bool × Bool × (ι × ι), (1 - h) * thinWeight h (n + 1) (litterGen l q) * hit (brood w x A B q) r
      = ∑ θ : Bool, ∑ o : Bool, ∑ p : ι × ι,
          (1 - h) * thinWeight h (n + 1) (litterGen l (θ, o, p)) * hit (brood w x A B (θ, o, p)) r := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun θ _ => Fintype.sum_prod_type _
    _ ≤ ∑ θ : Bool, ∑ _o : Bool, 1 / 2 * msq (half θ w r) :=
        Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun o _ => h5 θ o
    _ = msq (half true w r) + msq (half false w r) := by
        simp only [Fintype.sum_bool]
        ring
    _ = msq r := msq_half w r

/-- The newcomer has the generation `0`, so it does not count among the late generations. -/
theorem thinWeight_zero (h : ℝ) (n : ℕ) : thinWeight h (n + 1) (0 : Fin (M + 1)) = 0 := by
  unfold thinWeight
  exact if_neg (by simp)

/-- **Late generations of the child are thin.** -/
theorem thin_child (_h0 : 0 < h) (h1 : h < 1) (hw : w * w = 1) (hA : Bdd A) (hB : Bdd B)
    (hAt : Thin h l A) (hBt : Thin h l B) (t : UMat d) : Thin h (fillLab (litterGen l)) (child h t w x A B) := by
  intro m hm r
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h2 : ∑ q, (1 - h) * thinWeight h (n + 1) (litterGen l q) * hit (lconj t (brood w x A B) q) r ≤ msq r :=
    honest_lconj (honest_brood h1 hw hA hB hAt hBt x n) t r
  have h3 : thinWeight h (n + 1) (fillLab (litterGen l) (Sum.inr ())) = 0 := thinWeight_zero h n
  have h4 : ∀ q, thinWeight h (n + 1) (fillLab (litterGen l) (Sum.inl q)) * hit (child h t w x A B (Sum.inl q)) r
      = (1 - h) * thinWeight h (n + 1) (litterGen l q) * hit (lconj t (brood w x A B) q) r := fun q => by
    show thinWeight h (n + 1) (litterGen l q) * hit (√(1 - h) • lconj t (brood w x A B) q) r = _
    rw [hit_rsmul, Real.sq_sqrt (by linarith)]
    ring
  calc ∑ i, thinWeight h (n + 1) (fillLab (litterGen l) i) * hit (child h t w x A B i) r
      = ∑ q, thinWeight h (n + 1) (fillLab (litterGen l) (Sum.inl q)) * hit (child h t w x A B (Sum.inl q)) r
        + thinWeight h (n + 1) (fillLab (litterGen l) (Sum.inr ())) * hit (child h t w x A B (Sum.inr ())) r := by
        rw [Fintype.sum_sum_type, sum_unit]
    _ = ∑ q, (1 - h) * thinWeight h (n + 1) (litterGen l q) * hit (lconj t (brood w x A B) q) r := by
        rw [h3, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun q _ => h4 q
    _ ≤ msq r := h2

end

end HotelGroupNotHyperlinear.Proof.Silent

end
