import GroupApproximation.Stirring.Det.Algebra
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# One permutation, pins, and a determinant

The deterministic half of Proposition 4.3 of OpenAI, *Spontaneous magnetization in the quantum
Heisenberg ferromagnet* (2026). Let `W` be a matrix on the pins `J`, and `dil J W` its extension by
the identity on the nonpins. For one permutation `π` with matrix `P`,

`det (1 - dil J W * P) = det (1 - W * S)` if every cycle of `π` meets `J`, and `0` otherwise,

where `S` is the matrix of the next pin.
-/

set_option autoImplicit false

open scoped Matrix

noncomputable section

namespace GroupApproximation.Stirring

variable {V : Type*}

/-! ### Extension by the identity, and block elimination -/

/-- The matrix `W` on the pins, extended by the identity on the nonpins. -/
def dil [DecidableEq V] (J : Finset V) (W : Matrix {v // v ∈ J} {v // v ∈ J} ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun i k =>
    if hi : i ∈ J then (if hk : k ∈ J then W ⟨i, hi⟩ ⟨k, hk⟩ else 0) else if i = k then 1 else 0

theorem dil_in_in [DecidableEq V] (J : Finset V) (W : Matrix {v // v ∈ J} {v // v ∈ J} ℝ)
    (i k : {v // v ∈ J}) : dil J W i k = W i k := by
  simp [dil]

theorem dil_in_out [DecidableEq V] (J : Finset V) (W : Matrix {v // v ∈ J} {v // v ∈ J} ℝ)
    {i k : V} (hi : i ∈ J) (hk : k ∉ J) : dil J W i k = 0 := by
  simp [dil, hi, hk]

theorem dil_out [DecidableEq V] (J : Finset V) (W : Matrix {v // v ∈ J} {v // v ∈ J} ℝ)
    {i : V} (hi : i ∉ J) (k : V) : dil J W i k = if i = k then 1 else 0 := by
  simp [dil, hi]

theorem sum_split [Fintype V] [DecidableEq V] (J : Finset V) (F : V → ℝ) :
    ∑ v, F v = ∑ l : {v // v ∈ J}, F l + ∑ l : {v // v ∉ J}, F l := by
  rw [← Finset.sum_add_sum_compl J F, Finset.sum_subtype J (fun _ => Iff.rfl) F,
    Finset.sum_subtype Jᶜ (fun _ => Finset.mem_compl) F]

theorem dil_mul_in [Fintype V] [DecidableEq V] (J : Finset V)
    (W : Matrix {v // v ∈ J} {v // v ∈ J} ℝ) (A : Matrix V V ℝ) (i : {v // v ∈ J}) (k : V) :
    (dil J W * A) i k = ∑ l : {v // v ∈ J}, W i l * A l k := by
  have h : ∑ l : {v // v ∉ J}, dil J W i l * A l k = 0 :=
    Finset.sum_eq_zero fun l _ => by rw [dil_in_out J W i.2 l.2, zero_mul]
  rw [Matrix.mul_apply, sum_split J, h, add_zero]
  exact Finset.sum_congr rfl fun l _ => by rw [dil_in_in]

theorem dil_mul_out [Fintype V] [DecidableEq V] (J : Finset V)
    (W : Matrix {v // v ∈ J} {v // v ∈ J} ℝ) (A : Matrix V V ℝ) {i : V} (hi : i ∉ J) (k : V) :
    (dil J W * A) i k = A i k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [dil_out J W hi, if_pos rfl, one_mul]
  · intro l _ hl
    rw [dil_out J W hi, if_neg (Ne.symm hl), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem one_val [DecidableEq V] {q : V → Prop} (i k : {v // q v}) :
    (1 : Matrix V V ℝ) i k = (1 : Matrix {v // q v} {v // q v} ℝ) i k := by
  rw [Matrix.one_apply, Matrix.one_apply]
  by_cases h : i = k
  · rw [if_pos h, if_pos (congrArg Subtype.val h)]
  · rw [if_neg h, if_neg fun e => h (Subtype.ext e)]

theorem det_dil [Fintype V] [DecidableEq V] (J : Finset V)
    (W : Matrix {v // v ∈ J} {v // v ∈ J} ℝ) (A : Matrix V V ℝ) :
    (1 - dil J W * A).det =
      (Matrix.fromBlocks (1 - W * inIn J A) (-(W * inOut J A)) (-outIn J A)
        (1 - outOut J A)).det := by
  have h11 : ∀ i k : {v // v ∈ J}, (1 - dil J W * A) (i : V) (k : V) =
      (1 - W * inIn J A) i k := fun i k => by
    rw [Matrix.sub_apply, Matrix.sub_apply, one_val, dil_mul_in, Matrix.mul_apply]
    rfl
  have h12 : ∀ (i : {v // v ∈ J}) (k : {v // v ∉ J}), (1 - dil J W * A) (i : V) (k : V) =
      (-(W * inOut J A)) i k := fun i k => by
    have hne : (i : V) ≠ (k : V) := fun e => k.2 (e ▸ i.2)
    rw [Matrix.sub_apply, Matrix.one_apply_ne hne, dil_mul_in, zero_sub, Matrix.neg_apply,
      Matrix.mul_apply]
    rfl
  have h21 : ∀ (i : {v // v ∉ J}) (k : {v // v ∈ J}), (1 - dil J W * A) (i : V) (k : V) =
      (-outIn J A) i k := fun i k => by
    have hne : (i : V) ≠ (k : V) := fun e => i.2 (e ▸ k.2)
    rw [Matrix.sub_apply, Matrix.one_apply_ne hne, dil_mul_out J W A i.2, zero_sub]
    rfl
  have h22 : ∀ i k : {v // v ∉ J}, (1 - dil J W * A) (i : V) (k : V) =
      (1 - outOut J A) i k := fun i k => by
    rw [Matrix.sub_apply, Matrix.sub_apply, one_val, dil_mul_out J W A i.2]
    rfl
  let e : {v // v ∈ J} ⊕ {v // v ∉ J} ≃ V := Equiv.sumCompl fun v => v ∈ J
  rw [← Matrix.det_submatrix_equiv_self e (1 - dil J W * A)]
  refine congrArg Matrix.det ?_
  ext a b
  rcases a with i | i <;> rcases b with k | k
  · exact h11 i k
  · exact h12 i k
  · exact h21 i k
  · exact h22 i k

theorem det_dil_zero [Fintype V] [DecidableEq V] (J : Finset V) (A : Matrix V V ℝ) :
    (1 - dil J 0 * A).det = (1 - outOut J A).det := by
  rw [det_dil, Matrix.zero_mul, Matrix.zero_mul, sub_zero, neg_zero,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

theorem det_dil_schur [Fintype V] [DecidableEq V] (J : Finset V)
    (W : Matrix {v // v ∈ J} {v // v ∈ J} ℝ) (A : Matrix V V ℝ)
    (hu : IsUnit (1 - outOut J A).det) :
    (1 - dil J W * A).det = (1 - outOut J A).det * (1 - W * firstHit J A).det := by
  letI := Matrix.invertibleOfIsUnitDet _ hu
  rw [det_dil, Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]
  refine congrArg (fun M : Matrix {v // v ∈ J} {v // v ∈ J} ℝ =>
    (1 - outOut J A).det * M.det) ?_
  rw [firstHit]
  simp only [Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  abel

/-! ### A permutation all of whose cycles meet the pins -/

/-- The number of steps to the pins. -/
def level [DecidableEq V] {J : Finset V} {π : Equiv.Perm V} (h : AllHit J π) (v : V) : ℕ :=
  Nat.find (h v)

theorem level_lt [DecidableEq V] {J : Finset V} {π : Equiv.Perm V} (h : AllHit J π) {v : V}
    (hv : v ∉ J) : level h (π v) < level h v := by
  have hs : (π ^ Nat.find (h v)) v ∈ J := Nat.find_spec (h v)
  have hne : Nat.find (h v) ≠ 0 := fun h0 => hv (by
    rw [h0, pow_zero, Equiv.Perm.one_apply] at hs
    exact hs)
  obtain ⟨m, hm⟩ : ∃ m, Nat.find (h v) = m + 1 := ⟨Nat.find (h v) - 1, by omega⟩
  rw [hm, pow_succ, Equiv.Perm.mul_apply] at hs
  have hle : level h (π v) ≤ m := Nat.find_min' (h (π v)) hs
  have hm' : level h v = m + 1 := hm
  omega

theorem det_outOut_permMat [Fintype V] [DecidableEq V] {J : Finset V} {π : Equiv.Perm V}
    (h : AllHit J π) : (1 - outOut J (permMat π)).det = 1 := by
  have ent : ∀ i j : {v // v ∉ J}, (1 - outOut J (permMat π)) i j =
      (if i = j then 1 else 0) - (if π (j : V) = (i : V) then 1 else 0) := fun i j => by
    rw [Matrix.sub_apply, Matrix.one_apply]
    rfl
  have tri : (1 - outOut J (permMat π)).BlockTriangular
      (fun v : {v // v ∉ J} => level h (v : V)) := by
    intro i j hij
    have hij' : level h (j : V) < level h (i : V) := hij
    have h1 : ¬i = j := fun e => by
      rw [e] at hij'
      exact lt_irrefl _ hij'
    have h2 : ¬π (j : V) = (i : V) := fun e => by
      have hlt := level_lt h j.2
      rw [e] at hlt
      exact lt_asymm hij' hlt
    rw [ent, if_neg h1, if_neg h2, sub_zero]
  rw [tri.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have hone : (1 - outOut J (permMat π)).toSquareBlock
      (fun v : {v // v ∉ J} => level h (v : V)) a = 1 := by
    ext i j
    have hi : level h ((i : {v // v ∉ J}) : V) = a := i.2
    have hj : level h ((j : {v // v ∉ J}) : V) = a := j.2
    have h2 : ¬π ((j : {v // v ∉ J}) : V) = ((i : {v // v ∉ J}) : V) := fun e => by
      have hlt := level_lt h (j : {v // v ∉ J}).2
      rw [e] at hlt
      omega
    rw [Matrix.toSquareBlock_def, Matrix.of_apply, ent, Matrix.one_apply, if_neg h2, sub_zero]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos (congrArg Subtype.val hij)]
    · rw [if_neg hij, if_neg fun e => hij (Subtype.ext e)]
  rw [hone, Matrix.det_one]

/-! ### A permutation with a cycle that misses the pins -/

theorem det_dil_eq_zero [Fintype V] [DecidableEq V] {J : Finset V} {π : Equiv.Perm V}
    (h : ¬AllHit J π) (W : Matrix {v // v ∈ J} {v // v ∈ J} ℝ) :
    (1 - dil J W * permMat π).det = 0 := by
  classical
  simp only [AllHit, not_forall, not_exists] at h
  obtain ⟨v, hv⟩ := h
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  let x : V → ℝ := fun u => if π.SameCycle v u then 1 else 0
  have hxJ : ∀ u ∈ J, x u = 0 := fun u hu => if_neg fun hs => by
    obtain ⟨n, _, hn⟩ := hs.exists_pow_eq'
    exact hv n (hn.symm ▸ hu)
  have hP : permMat π *ᵥ x = x := by
    ext i
    obtain ⟨w, rfl⟩ := π.surjective i
    change ∑ k, permMat π (π w) k * x k = x (π w)
    rw [Finset.sum_eq_single w]
    · rw [permMat_apply, if_pos rfl, one_mul]
      exact if_congr Equiv.Perm.sameCycle_apply_right.symm rfl rfl
    · intro b _ hb
      rw [permMat_apply, if_neg fun e => hb (π.injective e), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hD : dil J W *ᵥ x = x := by
    ext i
    change ∑ k, dil J W i k * x k = x i
    by_cases hi : i ∈ J
    · rw [hxJ i hi]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k ∈ J
      · rw [hxJ k hk, mul_zero]
      · rw [dil_in_out J W hi hk, zero_mul]
    · rw [Finset.sum_eq_single i]
      · rw [dil_out J W hi, if_pos rfl, one_mul]
      · intro k _ hk
        rw [dil_out J W hi, if_neg (Ne.symm hk), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
  refine ⟨x, fun h0 => ?_, ?_⟩
  · have e1 : x v = 1 := if_pos (Equiv.Perm.SameCycle.refl π v)
    have e0 : x v = 0 := congrFun h0 v
    exact one_ne_zero (e1.symm.trans e0)
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hP, hD, sub_self]

/-! ### The excursion from a pin to the next pin -/

/-- `v` is on the way from `j` to its next pin (that pin included). -/
def Exc (J : Finset V) (π : Equiv.Perm V) (j v : V) : Prop :=
  ∃ n : ℕ, (π ^ (n + 1)) j = v ∧ ∀ m < n, (π ^ (m + 1)) j ∉ J

theorem exc_step {J : Finset V} {π : Equiv.Perm V} {j : V} (hj : j ∈ J) (w : V) :
    Exc J π j (π w) ↔ w = j ∨ (w ∉ J ∧ Exc J π j w) := by
  constructor
  · rintro ⟨n, hn, hm⟩
    cases n with
    | zero =>
      left
      rw [zero_add, pow_one] at hn
      exact (π.injective hn).symm
    | succ n =>
      right
      rw [pow_succ', Equiv.Perm.mul_apply] at hn
      have hw : (π ^ (n + 1)) j = w := π.injective hn
      exact ⟨hw ▸ hm n (by omega), n, hw, fun m h => hm m (by omega)⟩
  · rintro (h | ⟨hw, n, hn, hm⟩)
    · exact ⟨0, by rw [zero_add, pow_one, h], fun m h => absurd h (Nat.not_lt_zero m)⟩
    · refine ⟨n + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hn], fun m h => ?_⟩
      rcases (show m < n ∨ m = n by omega) with h | h
      · exact hm m h
      · rw [h, hn]
        exact hw

theorem exc_iff_nextPin [Finite V] [DecidableEq V] (J : Finset V) (π : Equiv.Perm V)
    (j i : {v // v ∈ J}) : Exc J π j i ↔ nextPin J π j = i := by
  have hs : (π ^ (Nat.find (exists_return J π j) + 1)) (j : V) ∈ J :=
    Nat.find_spec (exists_return J π j)
  constructor
  · rintro ⟨n, hn, hm⟩
    have h1 : Nat.find (exists_return J π j) ≤ n :=
      Nat.find_min' (exists_return J π j) (hn.symm ▸ i.2)
    have h2 : Nat.find (exists_return J π j) = n :=
      le_antisymm h1 (not_lt.1 fun h => hm _ h hs)
    exact Subtype.ext ((congrArg (fun k => (π ^ (k + 1)) (j : V)) h2).trans hn)
  · intro h
    rw [← h]
    exact ⟨Nat.find (exists_return J π j), rfl, fun m hm => Nat.find_min (exists_return J π j) hm⟩

open Classical in
/-- The indicator of `Exc`. -/
def exc (J : Finset V) (π : Equiv.Perm V) (j v : V) : ℝ :=
  if Exc J π j v then 1 else 0

theorem sum_out_eq [Fintype V] [DecidableEq V] (J : Finset V) (π : Equiv.Perm V) (g : V → ℝ)
    (w : V) :
    ∑ l : {v // v ∉ J}, (if π (l : V) = π w then 1 else 0) * g l = if w ∉ J then g w else 0 := by
  by_cases h : w ∉ J
  · rw [if_pos h, Finset.sum_eq_single (⟨w, h⟩ : {v // v ∉ J})]
    · rw [if_pos rfl, one_mul]
    · intro b _ hb
      rw [if_neg fun e => hb (Subtype.ext (π.injective e)), zero_mul]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [if_neg fun e => h (π.injective e ▸ l.2), zero_mul]

theorem exc_eq [Fintype V] [DecidableEq V] {J : Finset V} (π : Equiv.Perm V) {j : V} (hj : j ∈ J)
    (v : V) :
    exc J π j v = (if π j = v then 1 else 0) +
      ∑ l : {v // v ∉ J}, (if π (l : V) = v then 1 else 0) * exc J π j l := by
  obtain ⟨w, rfl⟩ := π.surjective v
  have key := exc_step (π := π) hj w
  rw [sum_out_eq J π (exc J π j) w]
  by_cases h1 : w = j
  · rw [if_pos (congrArg π h1.symm), if_neg (not_not.2 (h1.symm ▸ hj)), add_zero]
    exact if_pos (key.2 (Or.inl h1))
  · rw [if_neg fun e => h1 (π.injective e).symm, zero_add]
    by_cases h2 : w ∈ J
    · rw [if_neg (not_not.2 h2)]
      exact if_neg fun h => (key.1 h).elim h1 fun h => h.1 h2
    · rw [if_pos h2]
      exact if_congr (key.trans
        ⟨fun h => h.elim (fun e => absurd e h1) And.right, fun h => Or.inr ⟨h2, h⟩⟩) rfl rfl

/-- For one permutation the matrix `firstHit` is the matrix of the next pin. -/
theorem firstHit_permMat [Fintype V] [DecidableEq V] {J : Finset V} {π : Equiv.Perm V}
    (h : (1 - outOut J (permMat π)).det = 1) : firstHit J (permMat π) = nextMat J π := by
  let E : Matrix {v // v ∉ J} {v // v ∈ J} ℝ := Matrix.of fun v j => exc J π j v
  have h1 : outIn J (permMat π) = (1 - outOut J (permMat π)) * E := by
    ext v j
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]
    change (if π (j : V) = (v : V) then 1 else 0) = exc J π j v -
      ∑ l : {v // v ∉ J}, (if π (l : V) = (v : V) then 1 else 0) * exc J π j l
    rw [exc_eq π j.2 (v : V), add_sub_cancel_right]
  have h2 : (1 - outOut J (permMat π))⁻¹ * outIn J (permMat π) = E := by
    rw [h1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (by rw [h]; exact isUnit_one),
      Matrix.one_mul]
  ext i j
  rw [firstHit, Matrix.mul_assoc, h2, Matrix.add_apply, Matrix.mul_apply]
  change (if π (j : V) = (i : V) then 1 else 0) +
      ∑ l : {v // v ∉ J}, (if π (l : V) = (i : V) then 1 else 0) * exc J π j l =
    if nextPin J π j = i then 1 else 0
  rw [← exc_eq π j.2 (i : V)]
  exact if_congr (exc_iff_nextPin J π j i) rfl rfl

open Classical in
/-- The determinant of one permutation: it sees the next pins if every cycle meets the pins, and
vanishes otherwise. -/
theorem det_dil_permMat [Fintype V] [DecidableEq V] (J : Finset V) (π : Equiv.Perm V)
    (W : Matrix {v // v ∈ J} {v // v ∈ J} ℝ) :
    (1 - dil J W * permMat π).det = if AllHit J π then (1 - W * nextMat J π).det else 0 := by
  by_cases h : AllHit J π
  · have h1 := det_outOut_permMat h
    rw [if_pos h, det_dil_schur J W _ (by rw [h1]; exact isUnit_one), h1, one_mul,
      firstHit_permMat h1]
  · rw [if_neg h]
    exact det_dil_eq_zero h W

end GroupApproximation.Stirring
