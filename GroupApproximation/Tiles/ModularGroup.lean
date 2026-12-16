import GroupApproximation.Tiles.PingPong
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# Many independent directions in `PSL₂(ℤ)`

`PSL₂(ℤ)` is the group `SL₂(ℤ)` modulo its center `{1, -1}` (`card_center`).

`exists_directions`: for every finite subset `B` of `PSL₂(ℤ)`, every `K` and every countable `ι` there are `Directions`,
as in `PingPong.lean`.

The proof looks only at the first column `(x, y)` of a matrix.  It is determined up to its sign.  The matrix is in the
*cone* of `n` if `2 |x - n y| < |y|`, so `x / y` is close to `n`.  The elements are `z = Tⁿ Aᵏ T⁻ⁿ'` with
`T = (1 1; 0 1)` and `A = (1 0; 1 1)` and a very large `k`.

* `cone_push`: `z` maps every column outside of the cone of `n'` into the cone of `n` and makes it much longer.
* `cone_apart`: let `n` and `n'` be large compared with the entries of a matrix `g`.  If `g` maps a column in the cone of
  `n` to a column in the cone of `n'`, then the lower left entry of `g` is `0`, and `g` is `T` to the power `n' - n`, up
  to the sign.

The length of an element is the logarithm of `|x| + |y|`.
-/

set_option autoImplicit false

namespace GroupApproximation.Tiles.Modular

/-! ### Columns -/

/-- The column `(x, y)` is in the cone of `n`: the quotient `x / y` is close to `n`. -/
def Cone (n : ℕ) (x y : ℤ) : Prop := 2 * (x - n * y).natAbs < y.natAbs

theorem natAbs_natCast_mul (n : ℕ) (y : ℤ) : ((n : ℤ) * y).natAbs = n * y.natAbs := Int.natAbs_mul n y

theorem size_le {U x y n : ℕ} (h : x ≤ U + n * y) (h' : y ≤ 2 * U) : x + y ≤ (2 * n + 3) * U := by
  have h1 : n * y ≤ n * (2 * U) := Nat.mul_le_mul_left _ h'
  have e : (2 * n + 3) * U = n * (2 * U) + 3 * U := by ring
  omega

/-- The matrix `Tⁿ Aᵏ T⁻ⁿ'` maps a column outside of the cone of `n'` into the cone of `n` and makes it longer. -/
theorem cone_push {n n' P : ℕ} {k x y : ℤ} (h0 : x ≠ 0 ∨ y ≠ 0) (hc : ¬ Cone n' x y)
    (hk : P * (2 * n' + 3) + 5 ≤ k.natAbs) :
    Cone n (x - n' * y + n * (k * (x - n' * y) + y)) (k * (x - n' * y) + y) ∧
      P * (x.natAbs + y.natAbs) ≤
        (x - n' * y + n * (k * (x - n' * y) + y)).natAbs + (k * (x - n' * y) + y).natAbs := by
  have hc' : y.natAbs ≤ 2 * (x - n' * y).natAbs := not_lt.1 hc
  obtain ⟨u, hu⟩ : ∃ u, u = x - n' * y := ⟨_, rfl⟩
  rw [← hu] at hc' ⊢
  obtain ⟨Y, hY⟩ : ∃ Y, Y = k * u + y := ⟨_, rfl⟩
  rw [← hY]
  have hu0 : 1 ≤ u.natAbs := by
    by_contra h
    have hu1 : u = 0 := by omega
    have hy1 : y = 0 := by omega
    rw [hu1, hy1, mul_zero, sub_zero] at hu
    rcases h0 with h0 | h0
    · exact h0 hu.symm
    · exact h0 hy1
  have h1 : k.natAbs * u.natAbs ≤ Y.natAbs + y.natAbs := by
    rw [← Int.natAbs_mul]
    omega
  have h2 : (P * (2 * n' + 3) + 5) * u.natAbs ≤ k.natAbs * u.natAbs := Nat.mul_le_mul_right _ hk
  rw [Nat.add_mul, Nat.mul_assoc] at h2
  have h3 : x.natAbs ≤ u.natAbs + n' * y.natAbs := by
    rw [← natAbs_natCast_mul]
    omega
  have h4 : P * (x.natAbs + y.natAbs) ≤ P * ((2 * n' + 3) * u.natAbs) := Nat.mul_le_mul_left _ (size_le h3 hc')
  refine ⟨?_, ?_⟩
  · show 2 * (u + n * Y - n * Y).natAbs < Y.natAbs
    rw [add_sub_cancel_right]
    omega
  · omega

theorem eq_zero_of_natAbs_mul_lt {t y : ℤ} (h : (t * y).natAbs < y.natAbs) : t = 0 := by
  by_contra ht
  have h1 : 1 ≤ t.natAbs := by omega
  have h2 : 1 * y.natAbs ≤ t.natAbs * y.natAbs := Nat.mul_le_mul_right _ h1
  rw [Int.natAbs_mul] at h
  omega

/-- A matrix with small entries that moves the cone of a large `n` to a place where it meets the cone of a large `n'` is
a power of `T`, up to the sign. -/
theorem cone_apart {m n n' : ℕ} {a b c d x y : ℤ} (ha : a.natAbs ≤ m) (hb : b.natAbs ≤ m) (hd : d.natAbs ≤ m)
    (hdet : a * d - b * c = 1) (hn : 2 * m + 3 ≤ n) (hn' : 2 * m + 3 ≤ n') (h : Cone n x y)
    (h' : Cone n' (a * x + b * y) (c * x + d * y)) :
    c = 0 ∧ ((a = 1 ∧ d = 1 ∧ b = (n' : ℤ) - n) ∨ (a = -1 ∧ d = -1 ∧ b = (n : ℤ) - n')) := by
  have h1 : 2 * (x - n * y).natAbs < y.natAbs := h
  have h2 : 2 * (a * x + b * y - n' * (c * x + d * y)).natAbs < (c * x + d * y).natAbs := h'
  obtain ⟨r, hr⟩ : ∃ r, r = x - n * y := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = a * x + b * y := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = c * x + d * y := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = X - n' * Y := ⟨_, rfl⟩
  rw [← hr] at h1
  rw [← hX, ← hY, ← hs] at h2
  have hc : c = 0 := by
    by_contra hc
    have hc1 : 1 ≤ c.natAbs := by omega
    have i1 : n * y.natAbs ≤ x.natAbs + r.natAbs := by
      rw [← natAbs_natCast_mul]
      omega
    have i2 : (2 * m + 3) * y.natAbs ≤ n * y.natAbs := Nat.mul_le_mul_right _ hn
    have e2 : (2 * m + 3) * y.natAbs = 2 * (m * y.natAbs) + 3 * y.natAbs := by ring
    have i3 : 1 * x.natAbs ≤ c.natAbs * x.natAbs := Nat.mul_le_mul_right _ hc1
    have i4 : c.natAbs * x.natAbs ≤ Y.natAbs + d.natAbs * y.natAbs := by
      rw [← Int.natAbs_mul, ← Int.natAbs_mul]
      omega
    have i5 : d.natAbs * y.natAbs ≤ m * y.natAbs := Nat.mul_le_mul_right _ hd
    have i6 : X.natAbs ≤ a.natAbs * x.natAbs + b.natAbs * y.natAbs := by
      rw [← Int.natAbs_mul, ← Int.natAbs_mul]
      omega
    have i7 : a.natAbs * x.natAbs ≤ m * x.natAbs := Nat.mul_le_mul_right _ ha
    have i8 : b.natAbs * y.natAbs ≤ m * y.natAbs := Nat.mul_le_mul_right _ hb
    have i9 : x.natAbs ≤ 2 * Y.natAbs := by omega
    have i10 : m * x.natAbs ≤ m * (2 * Y.natAbs) := Nat.mul_le_mul_left _ i9
    have e10 : m * (2 * Y.natAbs) = 2 * (m * Y.natAbs) := by ring
    have i11 : n' * Y.natAbs ≤ X.natAbs + s.natAbs := by
      rw [← natAbs_natCast_mul]
      omega
    have i12 : (2 * m + 3) * Y.natAbs ≤ n' * Y.natAbs := Nat.mul_le_mul_right _ hn'
    have e12 : (2 * m + 3) * Y.natAbs = 2 * (m * Y.natAbs) + 3 * Y.natAbs := by ring
    omega
  refine ⟨hc, ?_⟩
  rw [hc, mul_zero, sub_zero] at hdet
  rw [hc, zero_mul, zero_add] at hY
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hdet with ⟨ha1, hd1⟩ | ⟨ha1, hd1⟩
  · rw [hd1, one_mul] at hY
    rw [ha1, one_mul] at hX
    refine Or.inl ⟨ha1, hd1, ?_⟩
    have h3 : ((n : ℤ) + b - n') * y = s - r := by
      rw [hs, hr, hX, hY]
      ring
    have h4 : (n : ℤ) + b - n' = 0 := eq_zero_of_natAbs_mul_lt (y := y) (by
      rw [h3]
      rw [hY] at h2
      omega)
    omega
  · rw [hd1, neg_one_mul] at hY
    rw [ha1, neg_one_mul] at hX
    refine Or.inr ⟨ha1, hd1, ?_⟩
    have h3 : (b + (n' : ℤ) - n) * y = s + r := by
      rw [hs, hr, hX, hY]
      ring
    have h4 : b + (n' : ℤ) - n = 0 := eq_zero_of_natAbs_mul_lt (y := y) (by
      rw [h3]
      rw [hY] at h2
      omega)
    omega

/-! ### Matrices -/

/-- The group `SL₂(ℤ)`. -/
local notation "SL" => Matrix.SpecialLinearGroup (Fin 2) ℤ

theorem mul_entry (g h : SL) (i j : Fin 2) : (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  show ((g : Matrix (Fin 2) (Fin 2) ℤ) * (h : Matrix (Fin 2) (Fin 2) ℤ)) i j = _
  exact Matrix.mul_apply.trans (Fin.sum_univ_two _)

theorem det_eq (g : SL) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 :=
  (Matrix.det_fin_two (g : Matrix (Fin 2) (Fin 2) ℤ)).symm.trans g.det_coe

theorem ext_entries {g h : SL} (h00 : g 0 0 = h 0 0) (h01 : g 0 1 = h 0 1) (h10 : g 1 0 = h 1 0)
    (h11 : g 1 1 = h 1 1) : g = h :=
  Matrix.SpecialLinearGroup.ext _ _
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨h00, h01⟩, Fin.forall_fin_two.2 ⟨h10, h11⟩⟩)

/-- The matrix `(1 n; 0 1)`. -/
def upper (n : ℤ) : SL := ⟨!![1, n; 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩

/-- The matrix `(1 0; k 1)`. -/
def lower (k : ℤ) : SL := ⟨!![1, 0; k, 1], by rw [Matrix.det_fin_two_of]; ring⟩

theorem upper_mul_zero (n : ℤ) (g : SL) (j : Fin 2) : (upper n * g) 0 j = g 0 j + n * g 1 j := by
  rw [mul_entry]
  show 1 * g 0 j + n * g 1 j = _
  rw [one_mul]

theorem upper_mul_one (n : ℤ) (g : SL) (j : Fin 2) : (upper n * g) 1 j = g 1 j := by
  rw [mul_entry]
  show 0 * g 0 j + 1 * g 1 j = _
  rw [zero_mul, zero_add, one_mul]

theorem lower_mul_zero (k : ℤ) (g : SL) (j : Fin 2) : (lower k * g) 0 j = g 0 j := by
  rw [mul_entry]
  show 1 * g 0 j + 0 * g 1 j = _
  rw [zero_mul, add_zero, one_mul]

theorem lower_mul_one (k : ℤ) (g : SL) (j : Fin 2) : (lower k * g) 1 j = k * g 0 j + g 1 j := by
  rw [mul_entry]
  show k * g 0 j + 1 * g 1 j = _
  rw [one_mul]

theorem upper_inv (n : ℤ) : (upper n)⁻¹ = upper (-n) := by
  refine inv_eq_of_mul_eq_one_right (ext_entries ?_ ?_ ?_ ?_)
  · rw [upper_mul_zero]
    show 1 + n * 0 = 1
    ring
  · rw [upper_mul_zero]
    show -n + n * 1 = 0
    ring
  · rw [upper_mul_one]
    rfl
  · rw [upper_mul_one]
    rfl

theorem lower_inv (k : ℤ) : (lower k)⁻¹ = lower (-k) := by
  refine inv_eq_of_mul_eq_one_right (ext_entries ?_ ?_ ?_ ?_)
  · rw [lower_mul_zero]
    rfl
  · rw [lower_mul_zero]
    rfl
  · rw [lower_mul_one]
    show k * 1 + -k = 0
    ring
  · rw [lower_mul_one]
    show k * 0 + 1 = 1
    ring

/-- The matrix `Tⁿ Aᵏ T⁻ⁿ'`. -/
def elt (n n' : ℕ) (k : ℤ) : SL := upper n * (lower k * upper (-n'))

theorem elt_inv (n n' : ℕ) (k : ℤ) : (elt n n' k)⁻¹ = elt n' n (-k) := by
  unfold elt
  rw [mul_inv_rev, mul_inv_rev, upper_inv, upper_inv, lower_inv, neg_neg, mul_assoc]

theorem elt_mul_one (n n' : ℕ) (k : ℤ) (g : SL) :
    (elt n n' k * g) 1 0 = k * (g 0 0 - n' * g 1 0) + g 1 0 := by
  unfold elt
  rw [mul_assoc, mul_assoc, upper_mul_one, lower_mul_one, upper_mul_zero, upper_mul_one]
  ring

theorem elt_mul_zero (n n' : ℕ) (k : ℤ) (g : SL) :
    (elt n n' k * g) 0 0 = g 0 0 - n' * g 1 0 + n * (k * (g 0 0 - n' * g 1 0) + g 1 0) := by
  unfold elt
  rw [mul_assoc, mul_assoc, upper_mul_zero, lower_mul_zero, lower_mul_one, upper_mul_zero, upper_mul_one]
  ring

/-! ### The center -/

theorem mem_center_of {g : SL} {r : ℤ} (h00 : g 0 0 = r) (h01 : g 0 1 = 0) (h10 : g 1 0 = 0) (h11 : g 1 1 = r) :
    g ∈ Subgroup.center SL := by
  refine Subgroup.mem_center_iff.2 fun h => ext_entries ?_ ?_ ?_ ?_ <;>
    simp only [mul_entry, h00, h01, h10, h11] <;> ring

theorem of_mem_center {g : SL} (hg : g ∈ Subgroup.center SL) :
    ∃ r : ℤ, (r = 1 ∨ r = -1) ∧ g 0 0 = r ∧ g 0 1 = 0 ∧ g 1 0 = 0 ∧ g 1 1 = r := by
  have e := Subgroup.mem_center_iff.1 hg (upper 1)
  have e' := Subgroup.mem_center_iff.1 hg (lower 1)
  have h10 : g 1 0 = 0 := by
    have h : (upper 1 * g) 0 0 = (g * upper 1) 0 0 := by rw [e]
    rw [upper_mul_zero, mul_entry] at h
    have h' : g 0 0 + 1 * g 1 0 = g 0 0 * 1 + g 0 1 * 0 := h
    omega
  have h11 : g 1 1 = g 0 0 := by
    have h : (upper 1 * g) 0 1 = (g * upper 1) 0 1 := by rw [e]
    rw [upper_mul_zero, mul_entry] at h
    have h' : g 0 1 + 1 * g 1 1 = g 0 0 * 1 + g 0 1 * 1 := h
    omega
  have h01 : g 0 1 = 0 := by
    have h : (lower 1 * g) 0 0 = (g * lower 1) 0 0 := by rw [e']
    rw [lower_mul_zero, mul_entry] at h
    have h' : g 0 0 = g 0 0 * 1 + g 0 1 * 1 := h
    omega
  have hdet := det_eq g
  rw [h10, h11, mul_zero, sub_zero] at hdet
  exact ⟨g 0 0, mul_self_eq_one_iff.1 hdet, rfl, h01, h10, h11⟩

/-- The matrix `-1`. -/
def negOne : SL := ⟨!![-1, 0; 0, -1], by rw [Matrix.det_fin_two_of]; ring⟩

/-- The center of `SL₂(ℤ)` has two elements. -/
theorem card_center : Nat.card (Subgroup.center SL) = 2 := by
  refine Nat.card_eq_two_iff.2 ⟨1, ⟨negOne, mem_center_of (r := -1) rfl rfl rfl rfl⟩, fun h => ?_, ?_⟩
  · have h1 : (1 : SL) = negOne := congrArg Subtype.val h
    have h2 : (1 : SL) 0 0 = negOne 0 0 := by rw [h1]
    have h3 : (1 : ℤ) = -1 := h2
    omega
  · refine Set.eq_univ_of_forall fun g => ?_
    obtain ⟨r, hr, h00, h01, h10, h11⟩ := of_mem_center g.2
    rcases hr with rfl | rfl
    · exact Or.inl (Subtype.ext (ext_entries h00 h01 h10 h11))
    · exact Or.inr (Subtype.ext (ext_entries h00 h01 h10 h11))

/-! ### The quotient by the center -/

/-- The group `PSL₂(ℤ)`. -/
local notation "PSL" => Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ)

/-- A matrix for an element of `PSL₂(ℤ)`. -/
noncomputable def rep (q : PSL) : SL := q.out

theorem mk_rep (q : PSL) : (rep q : PSL) = q := QuotientGroup.out_eq' q

theorem rep_mk (g : SL) : ∃ r : ℤ, (r = 1 ∨ r = -1) ∧ ∀ i, rep (g : PSL) i 0 = r * g i 0 := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center SL) g
  obtain ⟨r, hr, h00, -, h10, -⟩ := of_mem_center h.2
  have hh' : rep (g : PSL) = g * h := hh
  refine ⟨r, hr, fun i => ?_⟩
  rw [hh', mul_entry, h00, h10]
  ring

/-- The size of the first column. -/
def size (g : SL) : ℕ := (g 0 0).natAbs + (g 1 0).natAbs

theorem col_ne (g : SL) : g 0 0 ≠ 0 ∨ g 1 0 ≠ 0 := by
  by_contra h
  have h0 : g 0 0 = 0 := by
    by_contra h0
    exact h (Or.inl h0)
  have h1 : g 1 0 = 0 := by
    by_contra h1
    exact h (Or.inr h1)
  have hdet := det_eq g
  rw [h0, h1, zero_mul, mul_zero, sub_zero] at hdet
  omega

theorem size_ne (g : SL) : size g ≠ 0 := by
  have h : (g 0 0).natAbs + (g 1 0).natAbs = size g := rfl
  rcases col_ne g with h1 | h1 <;> omega

theorem size_rep (g : SL) : size (rep (g : PSL)) = size g := by
  obtain ⟨r, hr, h⟩ := rep_mk g
  unfold size
  rw [h 0, h 1]
  rcases hr with rfl | rfl
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, Int.natAbs_neg, Int.natAbs_neg]

/-- The first column of `g` is in the cone of `n`. -/
def InCone (n : ℕ) (g : SL) : Prop := Cone n (g 0 0) (g 1 0)

theorem inCone_rep (n : ℕ) (g : SL) : InCone n (rep (g : PSL)) ↔ InCone n g := by
  obtain ⟨r, hr, h⟩ := rep_mk g
  unfold InCone Cone
  rw [h 0, h 1]
  rcases hr with rfl | rfl
  · rw [one_mul, one_mul]
  · have e : -1 * g 0 0 - n * (-1 * g 1 0) = -(g 0 0 - n * g 1 0) := by ring
    rw [e, neg_one_mul, Int.natAbs_neg, Int.natAbs_neg]

theorem mul_eq_mk (p q : PSL) : p * q = ((rep p * rep q : SL) : PSL) := by
  rw [QuotientGroup.mk_mul, mk_rep, mk_rep]

/-- The length of an element of `PSL₂(ℤ)`: the logarithm of the size of its first column. -/
noncomputable def len (q : PSL) : ℕ := Nat.log 2 (size (rep q))

/-- Multiplication by a fixed element changes the length only by a bounded amount. -/
theorem len_le (b : PSL) : ∃ M, ∀ q, len q ≤ len (b * q) + M := by
  obtain ⟨g, hg⟩ : ∃ g, g = rep b⁻¹ := ⟨_, rfl⟩
  refine ⟨(g 0 0).natAbs + (g 0 1).natAbs + ((g 1 0).natAbs + (g 1 1).natAbs), fun q => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (g 0 0).natAbs + (g 0 1).natAbs + ((g 1 0).natAbs + (g 1 1).natAbs) := ⟨_, rfl⟩
  rw [← hM]
  obtain ⟨h, hh⟩ : ∃ h, h = rep (b * q) := ⟨_, rfl⟩
  have h1 : size (rep q) = size (g * h) := by
    rw [← size_rep (g * h), hg, hh, ← mul_eq_mk, inv_mul_cancel_left]
  have h2 : size (g * h) ≤ M * size h := by
    have e : size (g * h) = (g 0 0 * h 0 0 + g 0 1 * h 1 0).natAbs + (g 1 0 * h 0 0 + g 1 1 * h 1 0).natAbs := by
      unfold size
      rw [mul_entry, mul_entry]
    have e' : size h = (h 0 0).natAbs + (h 1 0).natAbs := rfl
    have j0 : (g 0 0 * h 0 0 + g 0 1 * h 1 0).natAbs ≤
        (g 0 0).natAbs * (h 0 0).natAbs + (g 0 1).natAbs * (h 1 0).natAbs := by
      rw [← Int.natAbs_mul, ← Int.natAbs_mul]
      omega
    have j1 : (g 1 0 * h 0 0 + g 1 1 * h 1 0).natAbs ≤
        (g 1 0).natAbs * (h 0 0).natAbs + (g 1 1).natAbs * (h 1 0).natAbs := by
      rw [← Int.natAbs_mul, ← Int.natAbs_mul]
      omega
    have k00 : (g 0 0).natAbs * (h 0 0).natAbs ≤ (g 0 0).natAbs * size h := Nat.mul_le_mul_left _ (by omega)
    have k01 : (g 0 1).natAbs * (h 1 0).natAbs ≤ (g 0 1).natAbs * size h := Nat.mul_le_mul_left _ (by omega)
    have k10 : (g 1 0).natAbs * (h 0 0).natAbs ≤ (g 1 0).natAbs * size h := Nat.mul_le_mul_left _ (by omega)
    have k11 : (g 1 1).natAbs * (h 1 0).natAbs ≤ (g 1 1).natAbs * size h := Nat.mul_le_mul_left _ (by omega)
    rw [hM, Nat.add_mul, Nat.add_mul, Nat.add_mul, e]
    omega
  have h3 : size (rep q) < 2 ^ (Nat.log 2 (size h) + 1 + M) := by
    have i1 : size h < 2 ^ (Nat.log 2 (size h) + 1) := Nat.lt_pow_succ_log_self (by omega) _
    have i2 : M ≤ 2 ^ M := (@Nat.lt_two_pow_self M).le
    calc size (rep q) ≤ M * size h := by rw [h1]; exact h2
      _ ≤ 2 ^ M * size h := Nat.mul_le_mul_right _ i2
      _ < 2 ^ M * 2 ^ (Nat.log 2 (size h) + 1) := mul_lt_mul_of_pos_left i1 (Nat.two_pow_pos M)
      _ = 2 ^ (Nat.log 2 (size h) + 1 + M) := by rw [← pow_add, add_comm M]
  have h4 := Nat.log_lt_of_lt_pow (size_ne _) h3
  have h5 : len q = Nat.log 2 (size (rep q)) := rfl
  have h6 : len (b * q) = Nat.log 2 (size h) := by rw [hh]; rfl
  omega

/-! ### The directions -/

/-- Large numbers for the directions, any two of them far apart. -/
theorem exists_numbers (ι : Type*) [Countable ι] (m N : ℕ) : ∃ n : ι → Bool → ℕ, (∀ i e, N ≤ n i e) ∧
    ∀ i j e e', ((n j e' : ℤ) - n i e).natAbs ≤ m → i = j ∧ e = e' := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  let t : ι → Bool → ℕ := fun i e => 2 * f i + cond e 0 1
  have ht : ∀ i j e e', t i e = t j e' → i = j ∧ e = e' := by
    intro i j e e' h
    have h1 : 2 * f i + cond e 0 1 = 2 * f j + cond e' 0 1 := h
    cases e with
    | false =>
      cases e' with
      | false =>
        have h2 : 2 * f i + 1 = 2 * f j + 1 := h1
        exact ⟨hf (by omega), rfl⟩
      | true =>
        have h2 : 2 * f i + 1 = 2 * f j + 0 := h1
        exfalso
        omega
    | true =>
      cases e' with
      | false =>
        have h2 : 2 * f i + 0 = 2 * f j + 1 := h1
        exfalso
        omega
      | true =>
        have h2 : 2 * f i + 0 = 2 * f j + 0 := h1
        exact ⟨hf (by omega), rfl⟩
  refine ⟨fun i e => (m + 1) * t i e + N, fun i e => Nat.le_add_left _ _, fun i j e e' h => ht i j e e' ?_⟩
  have h1 : ((((m + 1) * t j e' + N : ℕ) : ℤ) - ((m + 1) * t i e + N : ℕ)).natAbs ≤ m := h
  by_contra hne
  rcases lt_or_gt_of_ne hne with h2 | h2
  · have h3 : (m + 1) * (t i e + 1) ≤ (m + 1) * t j e' := Nat.mul_le_mul_left _ h2
    rw [Nat.mul_add, Nat.mul_one] at h3
    omega
  · have h3 : (m + 1) * (t j e' + 1) ≤ (m + 1) * t i e := Nat.mul_le_mul_left _ h2
    rw [Nat.mul_add, Nat.mul_one] at h3
    omega

/-- One step: `elt n n' k` maps everything outside of the cone of `n'` into the cone of `n` and makes it longer. -/
theorem elt_push {n n' K : ℕ} {k : ℤ} (hk : 2 ^ K * (2 * n' + 3) + 5 ≤ k.natAbs) {q : PSL}
    (hq : ¬ InCone n' (rep q)) :
    InCone n (rep ((elt n n' k : PSL) * q)) ∧ len q + K ≤ len ((elt n n' k : PSL) * q) := by
  have e : (elt n n' k : PSL) * q = ((elt n n' k * rep q : SL) : PSL) := by
    rw [QuotientGroup.mk_mul, mk_rep]
  obtain ⟨h1, h2⟩ := cone_push (n := n) (col_ne (rep q)) hq hk
  rw [← elt_mul_zero, ← elt_mul_one n] at h1 h2
  have h2' : 2 ^ K * size (rep q) ≤ size (elt n n' k * rep q) := h2
  refine ⟨?_, ?_⟩
  · rw [e, inCone_rep]
    exact h1
  · show Nat.log 2 (size (rep q)) + K ≤ Nat.log 2 (size (rep ((elt n n' k : PSL) * q)))
    rw [e, size_rep]
    refine Nat.le_log_of_pow_le (by omega) ?_
    calc 2 ^ (Nat.log 2 (size (rep q)) + K) = 2 ^ K * 2 ^ Nat.log 2 (size (rep q)) := by rw [pow_add, mul_comm]
      _ ≤ 2 ^ K * size (rep q) := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (size_ne _))
      _ ≤ _ := h2'

/-- **Many independent directions in `PSL₂(ℤ)`.** -/
theorem exists_directions {B : Set PSL} (hB : B.Finite) (K : ℕ) (ι : Type*) [Countable ι] :
    Nonempty (Directions len B K ι) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ g ∈ B, (rep g 0 0).natAbs + (rep g 0 1).natAbs + (rep g 1 1).natAbs ≤ m := by
    obtain ⟨m, hm⟩ := (hB.image fun g => (rep g 0 0).natAbs + (rep g 0 1).natAbs + (rep g 1 1).natAbs).bddAbove
    exact ⟨m, fun g hg => hm (Set.mem_image_of_mem _ hg)⟩
  obtain ⟨n, hn, hnn⟩ := exists_numbers ι m (2 * m + 3)
  let k : ι → ℕ := fun i => 2 ^ K * (2 * (n i true + n i false) + 3) + 5
  have hk : ∀ i e, 2 ^ K * (2 * n i e + 3) + 5 ≤ k i := by
    intro i e
    have h1 : n i e ≤ n i true + n i false := by
      cases e with
      | false => exact Nat.le_add_left _ _
      | true => exact Nat.le_add_right _ _
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 5
  refine ⟨{
    z := fun i => (elt (n i true) (n i false) (k i) : PSL)
    V := fun i e => {q | InCone (n i e) (rep q)}
    apart := ?_
    push := fun i q hq => elt_push (n := n i true) (n' := n i false) (k := k i) (by
      have h1 := hk i false
      omega) hq
    pull := fun i q hq => ?_ }⟩
  · intro g hg i j e e' hne q hq hgq
    have h1 : InCone (n i e) (rep q) := hq
    have h2 : InCone (n j e') (rep (g * q)) := hgq
    rw [mul_eq_mk, inCone_rep] at h2
    unfold InCone at h1 h2
    rw [mul_entry, mul_entry] at h2
    have hgm := hm g hg
    obtain ⟨h10, h3⟩ := cone_apart (m := m) (by omega) (by omega) (by omega) (det_eq (rep g)) (hn i e) (hn j e') h1 h2
    have h4 : ((n j e' : ℤ) - n i e).natAbs ≤ m := by
      rcases h3 with ⟨-, -, hb⟩ | ⟨-, -, hb⟩ <;> omega
    obtain ⟨rfl, rfl⟩ := hnn i j e e' h4
    rcases hne with h | h | h
    · refine h ?_
      rw [← mk_rep g]
      refine (QuotientGroup.eq_one_iff _).2 ?_
      rcases h3 with ⟨ha, hd, hb⟩ | ⟨ha, hd, hb⟩
      · exact mem_center_of ha (by rw [hb, sub_self]) h10 hd
      · exact mem_center_of ha (by rw [hb, sub_self]) h10 hd
    · exact h rfl
    · exact h rfl
  · show InCone (n i false) (rep ((elt (n i true) (n i false) (k i) : PSL)⁻¹ * q)) ∧
      len q + K ≤ len ((elt (n i true) (n i false) (k i) : PSL)⁻¹ * q)
    rw [← QuotientGroup.mk_inv, elt_inv]
    exact elt_push (n := n i false) (n' := n i true) (k := -(k i : ℤ)) (by
      have h1 := hk i true
      omega) hq

end GroupApproximation.Tiles.Modular
