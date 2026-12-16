import GroupApproximation.Meta.AxiomGuard
import GroupApproximation.Stability.LinearMetricApproximation
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.NumberTheory.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# A quotient of Abels' group: approximated by finite `q`-groups, not residually finite

Let `p` and `q` be primes with `q ∣ p - 1`.  Abels' group is the group of matrices

    [ 1   *    *    *  ]
    [ 0  p^k   *    *  ]
    [ 0   0   p^l   *  ]        entries * in ℤ[1/p],  k, l in ℤ,
    [ 0   0    0    1  ]

and `Γ` is its quotient by the central copy of `ℤ` in the upper right corner.

* `isSolvable_quotient`, `not_residuallyFinite_quotient`: `Γ` is solvable and not residually
  finite.
* `approximatedByPGroups_quotient`: `Γ` is approximated by finite `q`-groups with bi-invariant
  metrics, in the sense of Nikolov, Schneider and Thom.
* `not_stable_quotient`: `Γ` is not stable with respect to these groups.
* `quotient_answers_question`: if Abels' group is finitely presented, then `Γ` is finitely
  presented, solvable, approximated by finite `q`-groups, by finite nilpotent groups and by finite
  solvable groups, and not residually finite.

That Abels' group is finitely presented is a theorem of H. Abels (LMS Lecture Note Series 36,
1979).  It is not proved here; it is the explicit hypothesis `AbelsTheorem p`, and it is used only
for the finite presentation of `Γ`.

The question is A. Thom, *Finitary approximations of groups and their applications*,
arXiv:1712.01052, Question 2.5: "Is every finitely presented and Sol-approximated group residually
finite-solvable?"  Here Sol is the class of finite solvable groups.  The answer is no, given Abels'
theorem.  Two small steps lead from the statements here to the printed words.  A group that is
residually finite-solvable is residually finite, so `Γ` is not residually finite-solvable.  And
`IsApproximatedByClass` is equivalent to Definition 1.1 there, although it asks of the function `δ`
only that it is positive off the identity.
-/

namespace GroupApproximation
namespace AbelsNilApproximation

open Filter
open scoped commutatorElement

/-! ## Triangular matrices -/

/-- The upper triangular `4 × 4` matrices with diagonal `1, u, v, 1`, where `u` and `v` are powers
of a fixed unit `π`.  The fields are the entries of the matrix; see `toMatrix` and
`exists_toMatrix_eq_iff`. -/
@[ext]
structure Triangular (R : Type*) [CommRing R] (π : Rˣ) where
  /-- The entry in row 1 and column 2. -/
  a : R
  /-- The entry in row 1 and column 3. -/
  b : R
  /-- The entry in row 1 and column 4. -/
  c : R
  /-- The entry in row 2 and column 3. -/
  d : R
  /-- The entry in row 2 and column 4. -/
  e : R
  /-- The entry in row 3 and column 4. -/
  f : R
  /-- The second diagonal entry. -/
  u : Subgroup.zpowers π
  /-- The third diagonal entry. -/
  v : Subgroup.zpowers π

namespace Triangular

section Group

variable {R : Type*} [CommRing R] {π : Rˣ}

/-- A diagonal entry as an element of the ring. -/
def val (w : Subgroup.zpowers π) : R := ((w : Rˣ) : R)

theorem val_mul (w w' : Subgroup.zpowers π) : val (w * w') = val w * val w' := rfl

theorem val_one : val (1 : Subgroup.zpowers π) = 1 := rfl

theorem val_inv_mul (w : Subgroup.zpowers π) : val w⁻¹ * val w = 1 := by
  rw [← val_mul, inv_mul_cancel, val_one]

theorem val_injective : Function.Injective (val : Subgroup.zpowers π → R) :=
  fun _ _ h ↦ Subtype.ext (Units.ext h)

instance : Mul (Triangular R π) where
  mul g h :=
    { a := h.a + g.a * val h.u
      b := h.b + g.a * h.d + g.b * val h.v
      c := h.c + g.a * h.e + g.b * h.f + g.c
      d := val g.u * h.d + g.d * val h.v
      e := val g.u * h.e + g.d * h.f + g.e
      f := val g.v * h.f + g.f
      u := g.u * h.u
      v := g.v * h.v }

instance : One (Triangular R π) where
  one := { a := 0, b := 0, c := 0, d := 0, e := 0, f := 0, u := 1, v := 1 }

instance : Inv (Triangular R π) where
  inv g :=
    { a := -(g.a * val g.u⁻¹)
      b := g.a * val g.u⁻¹ * g.d * val g.v⁻¹ - g.b * val g.v⁻¹
      c := -g.c + g.a * val g.u⁻¹ * g.e + g.b * val g.v⁻¹ * g.f
        - g.a * val g.u⁻¹ * g.d * val g.v⁻¹ * g.f
      d := -(val g.u⁻¹ * g.d * val g.v⁻¹)
      e := val g.u⁻¹ * g.d * val g.v⁻¹ * g.f - val g.u⁻¹ * g.e
      f := -(val g.v⁻¹ * g.f)
      u := g.u⁻¹
      v := g.v⁻¹ }

theorem mul_a (g h : Triangular R π) : (g * h).a = h.a + g.a * val h.u := rfl
theorem mul_b (g h : Triangular R π) :
    (g * h).b = h.b + g.a * h.d + g.b * val h.v := rfl
theorem mul_c (g h : Triangular R π) :
    (g * h).c = h.c + g.a * h.e + g.b * h.f + g.c := rfl
theorem mul_d (g h : Triangular R π) : (g * h).d = val g.u * h.d + g.d * val h.v := rfl
theorem mul_e (g h : Triangular R π) :
    (g * h).e = val g.u * h.e + g.d * h.f + g.e := rfl
theorem mul_f (g h : Triangular R π) : (g * h).f = val g.v * h.f + g.f := rfl
theorem mul_u (g h : Triangular R π) : (g * h).u = g.u * h.u := rfl
theorem mul_v (g h : Triangular R π) : (g * h).v = g.v * h.v := rfl

theorem one_a : (1 : Triangular R π).a = 0 := rfl
theorem one_b : (1 : Triangular R π).b = 0 := rfl
theorem one_c : (1 : Triangular R π).c = 0 := rfl
theorem one_d : (1 : Triangular R π).d = 0 := rfl
theorem one_e : (1 : Triangular R π).e = 0 := rfl
theorem one_f : (1 : Triangular R π).f = 0 := rfl
theorem one_u : (1 : Triangular R π).u = 1 := rfl
theorem one_v : (1 : Triangular R π).v = 1 := rfl

protected theorem mul_assoc' (g h k : Triangular R π) : g * h * k = g * (h * k) := by
  refine Triangular.ext ?_ ?_ ?_ ?_ ?_ ?_ (mul_assoc g.u h.u k.u) (mul_assoc g.v h.v k.v)
  · rw [mul_a, mul_a, mul_a, mul_a, mul_u, val_mul]; ring
  · rw [mul_b, mul_b, mul_b, mul_b, mul_a, mul_d, mul_v, val_mul]; ring
  · rw [mul_c, mul_c, mul_c, mul_c, mul_a, mul_b, mul_e, mul_f]; ring
  · rw [mul_d, mul_d, mul_d, mul_d, mul_u, mul_v, val_mul, val_mul]; ring
  · rw [mul_e, mul_e, mul_e, mul_e, mul_u, mul_d, mul_f, val_mul]; ring
  · rw [mul_f, mul_f, mul_f, mul_f, mul_v, val_mul]; ring

protected theorem one_mul' (g : Triangular R π) : 1 * g = g := by
  refine Triangular.ext ?_ ?_ ?_ ?_ ?_ ?_ (one_mul g.u) (one_mul g.v)
  · rw [mul_a, one_a]; ring
  · rw [mul_b, one_a, one_b]; ring
  · rw [mul_c, one_a, one_b, one_c]; ring
  · rw [mul_d, one_d, one_u, val_one]; ring
  · rw [mul_e, one_d, one_e, one_u, val_one]; ring
  · rw [mul_f, one_f, one_v, val_one]; ring

protected theorem mul_one' (g : Triangular R π) : g * 1 = g := by
  refine Triangular.ext ?_ ?_ ?_ ?_ ?_ ?_ (mul_one g.u) (mul_one g.v)
  · rw [mul_a, one_a, one_u, val_one]; ring
  · rw [mul_b, one_b, one_d, one_v, val_one]; ring
  · rw [mul_c, one_c, one_e, one_f]; ring
  · rw [mul_d, one_d, one_v, val_one]; ring
  · rw [mul_e, one_e, one_f]; ring
  · rw [mul_f, one_f]; ring

protected theorem inv_mul_cancel' (g : Triangular R π) : g⁻¹ * g = 1 := by
  have hu := val_inv_mul g.u
  have hv := val_inv_mul g.v
  refine Triangular.ext ?_ ?_ ?_ ?_ ?_ ?_ (inv_mul_cancel g.u) (inv_mul_cancel g.v)
  · change g.a + -(g.a * val g.u⁻¹) * val g.u = 0
    linear_combination (-g.a) * hu
  · change g.b + -(g.a * val g.u⁻¹) * g.d
      + (g.a * val g.u⁻¹ * g.d * val g.v⁻¹ - g.b * val g.v⁻¹) * val g.v = 0
    linear_combination (g.a * val g.u⁻¹ * g.d - g.b) * hv
  · change g.c + -(g.a * val g.u⁻¹) * g.e
      + (g.a * val g.u⁻¹ * g.d * val g.v⁻¹ - g.b * val g.v⁻¹) * g.f
      + (-g.c + g.a * val g.u⁻¹ * g.e + g.b * val g.v⁻¹ * g.f
        - g.a * val g.u⁻¹ * g.d * val g.v⁻¹ * g.f) = 0
    ring
  · change val g.u⁻¹ * g.d + -(val g.u⁻¹ * g.d * val g.v⁻¹) * val g.v = 0
    linear_combination (-(val g.u⁻¹ * g.d)) * hv
  · change val g.u⁻¹ * g.e + -(val g.u⁻¹ * g.d * val g.v⁻¹) * g.f
      + (val g.u⁻¹ * g.d * val g.v⁻¹ * g.f - val g.u⁻¹ * g.e) = 0
    ring
  · change val g.v⁻¹ * g.f + -(val g.v⁻¹ * g.f) = 0
    ring

instance : Group (Triangular R π) where
  mul_assoc := Triangular.mul_assoc'
  one_mul := Triangular.one_mul'
  mul_one := Triangular.mul_one'
  inv_mul_cancel := Triangular.inv_mul_cancel'

/-! ### The matrices -/

/-- The matrix with the given entries. -/
def toMatrix (g : Triangular R π) : Matrix (Fin 4) (Fin 4) R :=
  !![1, g.a, g.b, g.c;
     0, val g.u, g.d, g.e;
     0, 0, val g.v, g.f;
     0, 0, 0, 1]

/-- The multiplication is matrix multiplication. -/
theorem toMatrix_mul (g h : Triangular R π) :
    toMatrix (g * h) = toMatrix g * toMatrix h := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [toMatrix, mul_a, mul_b, mul_c, mul_d, mul_e, mul_f, mul_u, mul_v, val_mul]

theorem toMatrix_injective : Function.Injective (toMatrix : Triangular R π → _) := by
  intro g h H
  have hij : ∀ i j, toMatrix g i j = toMatrix h i j := fun i j ↦ congrFun (congrFun H i) j
  exact Triangular.ext (hij 0 1) (hij 0 2) (hij 0 3) (hij 1 2) (hij 1 3) (hij 2 3)
    (val_injective (hij 1 1)) (val_injective (hij 2 2))

/-- The matrices obtained are exactly the upper triangular ones with diagonal
`1, π ^ k, π ^ l, 1`. -/
theorem exists_toMatrix_eq_iff (M : Matrix (Fin 4) (Fin 4) R) :
    (∃ g : Triangular R π, toMatrix g = M) ↔
      (∀ i j, j < i → M i j = 0) ∧ M 0 0 = 1 ∧ M 3 3 = 1 ∧
        (∃ k : ℤ, M 1 1 = ((π ^ k : Rˣ) : R)) ∧ ∃ l : ℤ, M 2 2 = ((π ^ l : Rˣ) : R) := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 g.u.2
    obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 g.v.2
    refine ⟨?_, rfl, rfl, ⟨k, congrArg Units.val hk.symm⟩, ⟨l, congrArg Units.val hl.symm⟩⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  · rintro ⟨hlow, h00, h33, ⟨k, hk⟩, l, hl⟩
    refine ⟨{ a := M 0 1, b := M 0 2, c := M 0 3, d := M 1 2, e := M 1 3, f := M 2 3
              u := ⟨π ^ k, Subgroup.mem_zpowers_iff.2 ⟨k, rfl⟩⟩
              v := ⟨π ^ l, Subgroup.mem_zpowers_iff.2 ⟨l, rfl⟩⟩ }, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | exact h00.symm
        | exact h33.symm
        | exact hk.symm
        | exact hl.symm
        | exact (hlow _ _ (by decide)).symm

/-! ### The central subgroup in the corner -/

/-- The matrix `1 + x E₁₄`. -/
def z (x : R) : Triangular R π :=
  { a := 0, b := 0, c := x, d := 0, e := 0, f := 0, u := 1, v := 1 }

theorem z_zero : (z 0 : Triangular R π) = 1 := rfl

theorem z_mul (x y : R) : (z x * z y : Triangular R π) = z (x + y) := by
  refine Triangular.ext ?_ ?_ ?_ ?_ ?_ ?_ (one_mul 1) (one_mul 1)
  · change (0 : R) + 0 * val (1 : Subgroup.zpowers π) = 0; ring
  · change (0 : R) + 0 * 0 + 0 * val (1 : Subgroup.zpowers π) = 0; ring
  · change y + 0 * 0 + 0 * 0 + x = x + y; ring
  · change val (1 : Subgroup.zpowers π) * 0 + 0 * val (1 : Subgroup.zpowers π) = 0; ring
  · change val (1 : Subgroup.zpowers π) * 0 + 0 * 0 + 0 = 0; ring
  · change val (1 : Subgroup.zpowers π) * 0 + 0 = 0; ring

theorem z_comm (x : R) (g : Triangular R π) : z x * g = g * z x := by
  refine Triangular.ext ?_ ?_ ?_ ?_ ?_ ?_ ((one_mul g.u).trans (mul_one g.u).symm)
    ((one_mul g.v).trans (mul_one g.v).symm)
  · change g.a + 0 * val g.u = 0 + g.a * 1; ring
  · change g.b + 0 * g.d + 0 * val g.v = 0 + g.a * 0 + g.b * 1; ring
  · change g.c + 0 * g.e + 0 * g.f + x = x + g.a * 0 + g.b * 0 + g.c; ring
  · change 1 * g.d + 0 * val g.v = val g.u * 0 + g.d * 1; ring
  · change 1 * g.e + 0 * g.f + 0 = val g.u * 0 + g.d * 0 + g.e; ring
  · change 1 * g.f + 0 = val g.v * 0 + g.f; ring

theorem z_inv (x : R) : (z x : Triangular R π)⁻¹ = z (-x) := by
  apply inv_eq_of_mul_eq_one_right
  rw [z_mul, add_neg_cancel, z_zero]

theorem conj_z (k : Triangular R π) (x : R) : k * z x * k⁻¹ = z x := by
  rw [← z_comm, mul_assoc, mul_inv_cancel, mul_one]

theorem z_pow (x : R) (n : ℕ) : (z x : Triangular R π) ^ n = z ((n : R) * x) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, z_zero]
  | succ n ih =>
    rw [pow_succ, ih, z_mul, Nat.cast_succ]
    congr 1
    ring

theorem eq_z_of_eq {g : Triangular R π} {x : R} (h : g = z x) : g = z g.c := by
  subst h
  rfl

/-- The homomorphism `x ↦ 1 + x E₁₄`. -/
def zHom : Multiplicative R →* Triangular R π :=
  MonoidHom.mk' (fun x ↦ z (Multiplicative.toAdd x)) fun _ _ ↦ (z_mul _ _).symm

/-! ### Solvability -/

/-- The unitriangular matrices whose three entries next to the diagonal vanish. -/
def corner : Subgroup (Triangular R π) where
  carrier := {g | g.u = 1 ∧ g.v = 1 ∧ g.a = 0 ∧ g.d = 0 ∧ g.f = 0}
  one_mem' := ⟨rfl, rfl, rfl, rfl, rfl⟩
  mul_mem' := by
    rintro g h ⟨h1, h2, h3, h4, h5⟩ ⟨h1', h2', h3', h4', h5'⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [mul_u, h1, h1', one_mul]
    · rw [mul_v, h2, h2', one_mul]
    · rw [mul_a, h3, h3']; ring
    · rw [mul_d, h4, h4']; ring
    · rw [mul_f, h5, h5']; ring
  inv_mem' := by
    rintro g ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change g.u⁻¹ = 1
      rw [h1, inv_one]
    · change g.v⁻¹ = 1
      rw [h2, inv_one]
    · change -(g.a * val g.u⁻¹) = 0
      rw [h3]; ring
    · change -(val g.u⁻¹ * g.d * val g.v⁻¹) = 0
      rw [h4]; ring
    · change -(val g.v⁻¹ * g.f) = 0
      rw [h5]; ring

/-- The two inner diagonal entries. -/
def diagHom : Triangular R π →* Subgroup.zpowers π × Subgroup.zpowers π :=
  MonoidHom.mk' (fun g ↦ (g.u, g.v)) fun _ _ ↦ rfl

theorem commutator_mul_swap (g h : Triangular R π) : ⁅g, h⁆ * (h * g) = g * h := by
  rw [commutatorElement_def]
  group

theorem derivedSeries_one_le : derivedSeries (Triangular R π) 1 ≤ diagHom.ker := by
  change ⁅(⊤ : Subgroup (Triangular R π)), ⊤⁆ ≤ diagHom.ker
  refine Subgroup.commutator_le.2 fun g _ h _ ↦ ?_
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact mul_comm _ _

theorem derivedSeries_two_le : derivedSeries (Triangular R π) 2 ≤ corner := by
  change ⁅derivedSeries (Triangular R π) 1, derivedSeries (Triangular R π) 1⁆ ≤ corner
  refine Subgroup.commutator_le.2 fun g hg h hh ↦ ?_
  have hg' := MonoidHom.mem_ker.1 (derivedSeries_one_le hg)
  have hh' := MonoidHom.mem_ker.1 (derivedSeries_one_le hh)
  have hgu : g.u = 1 := congrArg Prod.fst hg'
  have hgv : g.v = 1 := congrArg Prod.snd hg'
  have hhu : h.u = 1 := congrArg Prod.fst hh'
  have hhv : h.v = 1 := congrArg Prod.snd hh'
  have hc := commutator_mul_swap g h
  have hcu : ⁅g, h⁆.u = 1 := by
    have H := congrArg Triangular.u hc
    rw [mul_u, mul_u, mul_u, hgu, hhu, mul_one, mul_one] at H
    exact H
  have hcv : ⁅g, h⁆.v = 1 := by
    have H := congrArg Triangular.v hc
    rw [mul_v, mul_v, mul_v, hgv, hhv, mul_one, mul_one] at H
    exact H
  refine ⟨hcu, hcv, ?_, ?_, ?_⟩
  · have H := congrArg Triangular.a hc
    rw [mul_a, mul_a, mul_a, mul_u, hgu, hhu, val_mul, val_one] at H
    linear_combination H
  · have H := congrArg Triangular.d hc
    rw [mul_d, mul_d, mul_d, mul_v, hcu, hgu, hgv, hhu, hhv, val_mul, val_one] at H
    linear_combination H
  · have H := congrArg Triangular.f hc
    rw [mul_f, mul_f, mul_f, hcv, hgv, hhv, val_one] at H
    linear_combination H

theorem isSolvable : IsSolvable (Triangular R π) := by
  refine ⟨⟨3, ?_⟩⟩
  change ⁅derivedSeries (Triangular R π) 2, derivedSeries (Triangular R π) 2⁆ = ⊥
  rw [eq_bot_iff]
  refine Subgroup.commutator_le.2 fun g hg h hh ↦ ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := derivedSeries_two_le hg
  obtain ⟨h1', h2', h3', h4', h5'⟩ := derivedSeries_two_le hh
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  refine Triangular.ext ?_ ?_ ?_ ?_ ?_ ?_ (mul_comm g.u h.u) (mul_comm g.v h.v)
  · rw [mul_a, mul_a, h3, h3']; ring
  · rw [mul_b, mul_b, h3, h3', h2, h2', val_one]; ring
  · rw [mul_c, mul_c, h3, h3', h5, h5']; ring
  · rw [mul_d, mul_d, h4, h4']; ring
  · rw [mul_e, mul_e, h4, h4', h1, h1', val_one]; ring
  · rw [mul_f, mul_f, h5, h5']; ring

end Group

/-! ### Change of rings -/

section Map

variable {R S : Type*} [CommRing R] [CommRing S] {π : Rˣ} {ϖ : Sˣ}

/-- The map on diagonal entries induced by a ring homomorphism. -/
def mapDiag (φ : R →+* S) (h : Units.map (φ : R →* S) π = ϖ) (w : Subgroup.zpowers π) :
    Subgroup.zpowers ϖ :=
  ⟨Units.map (φ : R →* S) (w : Rˣ), by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 w.2
    refine Subgroup.mem_zpowers_iff.2 ⟨k, ?_⟩
    rw [← h, ← map_zpow, hk]⟩

theorem val_mapDiag (φ : R →+* S) (h : Units.map (φ : R →* S) π = ϖ)
    (w : Subgroup.zpowers π) : val (mapDiag φ h w) = φ (val w) := rfl

/-- Reduction of the entries along a ring homomorphism. -/
def map (φ : R →+* S) (h : Units.map (φ : R →* S) π = ϖ) :
    Triangular R π →* Triangular S ϖ :=
  MonoidHom.mk'
    (fun g ↦
      { a := φ g.a, b := φ g.b, c := φ g.c, d := φ g.d, e := φ g.e, f := φ g.f
        u := mapDiag φ h g.u, v := mapDiag φ h g.v })
    (fun g k ↦ by
      refine Triangular.ext ?_ ?_ ?_ ?_ ?_ ?_
        (Subtype.ext (map_mul (Units.map (φ : R →* S)) (g.u : Rˣ) (k.u : Rˣ)))
        (Subtype.ext (map_mul (Units.map (φ : R →* S)) (g.v : Rˣ) (k.v : Rˣ)))
      · change φ (k.a + g.a * val k.u) = φ k.a + φ g.a * φ (val k.u)
        rw [map_add, map_mul]
      · change φ (k.b + g.a * k.d + g.b * val k.v)
          = φ k.b + φ g.a * φ k.d + φ g.b * φ (val k.v)
        rw [map_add, map_add, map_mul, map_mul]
      · change φ (k.c + g.a * k.e + g.b * k.f + g.c)
          = φ k.c + φ g.a * φ k.e + φ g.b * φ k.f + φ g.c
        rw [map_add, map_add, map_add, map_mul, map_mul]
      · change φ (val g.u * k.d + g.d * val k.v) = φ (val g.u) * φ k.d + φ g.d * φ (val k.v)
        rw [map_add, map_mul, map_mul]
      · change φ (val g.u * k.e + g.d * k.f + g.e)
          = φ (val g.u) * φ k.e + φ g.d * φ k.f + φ g.e
        rw [map_add, map_add, map_mul, map_mul]
      · change φ (val g.v * k.f + g.f) = φ (val g.v) * φ k.f + φ g.f
        rw [map_add, map_mul])

theorem map_z (φ : R →+* S) (h : Units.map (φ : R →* S) π = ϖ) (x : R) :
    map φ h (z x) = z (φ x) :=
  Triangular.ext (map_zero φ) (map_zero φ) rfl (map_zero φ) (map_zero φ) (map_zero φ)
    (Subtype.ext (map_one (Units.map (φ : R →* S))))
    (Subtype.ext (map_one (Units.map (φ : R →* S))))

end Map

/-! ### Finite rings -/

section Finite

variable {R : Type*} [CommRing R] {π : Rˣ}

/-- The entries as a tuple. -/
def equivProd : Triangular R π ≃
    (R × R × R × R × R × R) × (Subgroup.zpowers π × Subgroup.zpowers π) where
  toFun g := ((g.a, g.b, g.c, g.d, g.e, g.f), (g.u, g.v))
  invFun t :=
    { a := t.1.1, b := t.1.2.1, c := t.1.2.2.1, d := t.1.2.2.2.1, e := t.1.2.2.2.2.1
      f := t.1.2.2.2.2.2, u := t.2.1, v := t.2.2 }
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite R] : Finite (Triangular R π) := Finite.of_equiv _ equivProd.symm

theorem natCard_eq : Nat.card (Triangular R π) = Nat.card R ^ 6 * orderOf π ^ 2 := by
  rw [Nat.card_congr equivProd]
  simp only [Nat.card_prod, Nat.card_zpowers]
  ring

end Finite

/-! ### The length function -/

section Length

/-- The distance from `x / m` to the nearest integer, for `x` in `ℤ / m`. -/
noncomputable def zlen {m : ℕ} (x : ZMod m) : ℝ := (x.valMinAbs.natAbs : ℝ) / (m : ℝ)

variable {m : ℕ} {π : (ZMod m)ˣ}

theorem zlen_nonneg (x : ZMod m) : 0 ≤ zlen x := by
  unfold zlen
  positivity

theorem zlen_neg (x : ZMod m) : zlen (-x) = zlen x := by
  unfold zlen
  rw [ZMod.natAbs_valMinAbs_neg]

theorem zlen_zero : zlen (0 : ZMod m) = 0 := by
  unfold zlen
  rw [ZMod.valMinAbs_zero, Int.natAbs_zero, Nat.cast_zero, zero_div]

open Classical in
/-- The length: `zlen` on the central subgroup in the corner, and `1` outside of it. -/
noncomputable def len (g : Triangular (ZMod m) π) : ℝ := if g = z g.c then zlen g.c else 1

theorem len_z (x : ZMod m) : len (z x : Triangular (ZMod m) π) = zlen x := if_pos rfl

theorem len_of_ne {g : Triangular (ZMod m) π} (h : g ≠ z g.c) : len g = 1 := if_neg h

theorem len_one : len (1 : Triangular (ZMod m) π) = 0 := by
  rw [← z_zero, len_z, zlen_zero]

theorem len_nonneg (g : Triangular (ZMod m) π) : 0 ≤ len g := by
  by_cases h : g = z g.c
  · rw [h, len_z]
    exact zlen_nonneg _
  · rw [len_of_ne h]
    exact zero_le_one

theorem len_inv (g : Triangular (ZMod m) π) : len g⁻¹ = len g := by
  by_cases h : g = z g.c
  · rw [h, z_inv, len_z, len_z, zlen_neg]
  · have h' : g⁻¹ ≠ z g⁻¹.c := by
      intro H
      refine h (eq_z_of_eq (x := -g⁻¹.c) ?_)
      rw [← z_inv, ← H, inv_inv]
    rw [len_of_ne h, len_of_ne h']

theorem len_conj (k g : Triangular (ZMod m) π) : len (k * g * k⁻¹) = len g := by
  by_cases h : g = z g.c
  · rw [h, conj_z]
  · have h' : k * g * k⁻¹ ≠ z (k * g * k⁻¹).c := by
      intro H
      refine h (eq_z_of_eq (x := (k * g * k⁻¹).c) ?_)
      calc g = k⁻¹ * (k * g * k⁻¹) * k⁻¹⁻¹ := by group
        _ = k⁻¹ * z (k * g * k⁻¹).c * k⁻¹⁻¹ := by rw [← H]
        _ = z (k * g * k⁻¹).c := conj_z _ _
    rw [len_of_ne h, len_of_ne h']

variable [NeZero m]

theorem modulus_pos : (0 : ℝ) < (m : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)

theorem zlen_le_one (x : ZMod m) : zlen x ≤ 1 := by
  unfold zlen
  rw [div_le_one modulus_pos]
  exact_mod_cast (ZMod.natAbs_valMinAbs_le x).trans (Nat.div_le_self m 2)

theorem zlen_add_le (x y : ZMod m) : zlen (x + y) ≤ zlen x + zlen y := by
  unfold zlen
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ modulus_pos.le
  exact_mod_cast (ZMod.natAbs_valMinAbs_add_le x y).trans (Int.natAbs_add_le _ _)

theorem eq_zero_of_zlen_eq_zero {x : ZMod m} (h : zlen x = 0) : x = 0 := by
  unfold zlen at h
  have h1 : (x.valMinAbs.natAbs : ℝ) = 0 := by
    rcases div_eq_zero_iff.1 h with h | h
    · exact h
    · exact absurd h modulus_pos.ne'
  have h2 : x.valMinAbs.natAbs = 0 := by exact_mod_cast h1
  exact (ZMod.valMinAbs_eq_zero x).1 (Int.natAbs_eq_zero.1 h2)

theorem len_le_one (g : Triangular (ZMod m) π) : len g ≤ 1 := by
  by_cases h : g = z g.c
  · rw [h, len_z]
    exact zlen_le_one _
  · rw [len_of_ne h]

theorem len_mul_le (g h : Triangular (ZMod m) π) : len (g * h) ≤ len g + len h := by
  by_cases hg : g = z g.c
  · by_cases hh : h = z h.c
    · rw [hg, hh, z_mul, len_z, len_z, len_z]
      exact zlen_add_le _ _
    · rw [len_of_ne hh]
      linarith [len_le_one (g * h), len_nonneg g]
  · rw [len_of_ne hg]
    linarith [len_le_one (g * h), len_nonneg h]

theorem eq_one_of_len_eq_zero {g : Triangular (ZMod m) π} (h : len g = 0) : g = 1 := by
  by_cases hg : g = z g.c
  · rw [hg, len_z] at h
    rw [hg, eq_zero_of_zlen_eq_zero h, z_zero]
  · rw [len_of_ne hg] at h
    exact absurd h one_ne_zero

/-- The metric of the length function. -/
noncomputable instance : MetricSpace (Triangular (ZMod m) π) where
  dist g h := len (g⁻¹ * h)
  dist_self g := by
    rw [inv_mul_cancel, len_one]
  dist_comm g h := by
    rw [← len_inv (g⁻¹ * h), mul_inv_rev, inv_inv]
  dist_triangle g h k := by
    have hghk : g⁻¹ * k = g⁻¹ * h * (h⁻¹ * k) := by group
    rw [hghk]
    exact len_mul_le _ _
  eq_of_dist_eq_zero := by
    intro g h H
    exact inv_mul_eq_one.1 (eq_one_of_len_eq_zero H)

theorem dist_def (g h : Triangular (ZMod m) π) : dist g h = len (g⁻¹ * h) := rfl

theorem dist_mul_left' (k g h : Triangular (ZMod m) π) : dist (k * g) (k * h) = dist g h := by
  rw [dist_def, dist_def]
  have hk : (k * g)⁻¹ * (k * h) = g⁻¹ * h := by group
  rw [hk]

theorem dist_mul_right' (g h k : Triangular (ZMod m) π) : dist (g * k) (h * k) = dist g h := by
  rw [dist_def, dist_def]
  have hk : (g * k)⁻¹ * (h * k) = k⁻¹ * (g⁻¹ * h) * k⁻¹⁻¹ := by group
  rw [hk, len_conj]

end Length

end Triangular

open Triangular

/-! ## Abels' group and its quotient -/

section Abels

variable (p : ℕ)

/-- The ring `ℤ[1/p]`. -/
abbrev ZInv : Type := Localization.Away (p : ℤ)

theorem isUnit_p : IsUnit (algebraMap ℤ (ZInv p) (p : ℤ)) :=
  IsLocalization.Away.algebraMap_isUnit (p : ℤ)

/-- The unit `p` of `ℤ[1/p]`. -/
noncomputable def pUnit : (ZInv p)ˣ := (isUnit_p p).unit

theorem coe_pUnit : ((pUnit p : (ZInv p)ˣ) : ZInv p) = algebraMap ℤ (ZInv p) (p : ℤ) :=
  (isUnit_p p).unit_spec

/-- **Abels' group.** -/
abbrev Abels : Type := Triangular (ZInv p) (pUnit p)

/-- The central infinite cyclic subgroup, as the normal closure of one element. -/
noncomputable def centralInt : Subgroup (Abels p) := Subgroup.normalClosure {z 1}

instance : (centralInt p).Normal := Subgroup.normalClosure_normal

/-- The quotient of Abels' group by the central integers. -/
abbrev AbelsQuotient : Type := Abels p ⧸ centralInt p

/-- The theorem of H. Abels, used as a hypothesis: for a prime `p`, Abels' group
is finitely presented. -/
def AbelsTheorem : Prop := Group.IsFinitelyPresented (Abels p)

theorem isFinitelyPresented_quotient (h : AbelsTheorem p) :
    Group.IsFinitelyPresented (AbelsQuotient p) := by
  haveI : Group.IsFinitelyPresented (Abels p) := h
  exact Group.IsFinitelyPresented.quotient (centralInt p)
    ⟨{z 1}, Set.finite_singleton _, rfl⟩

theorem isSolvable_quotient : IsSolvable (AbelsQuotient p) := by
  haveI : IsSolvable (Abels p) := Triangular.isSolvable
  infer_instance

/-- The elements `1 + a E₁₄` with `a` an integer form a normal subgroup. -/
def intSubgroup : Subgroup (Abels p) where
  carrier := {g | ∃ a : ℤ, g = z (algebraMap ℤ (ZInv p) a)}
  one_mem' := ⟨0, by rw [map_zero, z_zero]⟩
  mul_mem' := by
    rintro g h ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by rw [z_mul, map_add]⟩
  inv_mem' := by
    rintro g ⟨a, rfl⟩
    exact ⟨-a, by rw [z_inv, map_neg]⟩

instance : (intSubgroup p).Normal where
  conj_mem := by
    rintro g ⟨a, rfl⟩ k
    exact ⟨a, conj_z k _⟩

theorem mem_centralInt_iff (g : Abels p) :
    g ∈ centralInt p ↔ ∃ a : ℤ, g = z (algebraMap ℤ (ZInv p) a) := by
  constructor
  · intro hg
    have hle : centralInt p ≤ intSubgroup p := by
      refine Subgroup.normalClosure_le_normal ?_
      rw [Set.singleton_subset_iff]
      exact ⟨1, by rw [map_one]⟩
    exact hle hg
  · rintro ⟨a, rfl⟩
    have h1 : (z 1 : Abels p) ∈ centralInt p :=
      Subgroup.subset_normalClosure (Set.mem_singleton _)
    have h2 : (z (algebraMap ℤ (ZInv p) a) : Abels p) = z 1 ^ a := by
      have h3 : algebraMap ℤ (ZInv p) a = a • (1 : ZInv p) := by
        rw [zsmul_one]
        exact eq_intCast _ a
      have h4 := map_zpow (zHom : Multiplicative (ZInv p) →* Abels p)
        (Multiplicative.ofAdd (1 : ZInv p)) a
      rw [← ofAdd_zsmul] at h4
      rw [h3]
      exact h4
    rw [h2]
    exact Subgroup.zpow_mem _ h1 a

/-! ### Failure of residual finiteness -/

/-- The image in the quotient of the matrix `1 + (1/p) E₁₄`. -/
noncomputable def hidden : AbelsQuotient p :=
  QuotientGroup.mk (z (((pUnit p)⁻¹ : (ZInv p)ˣ) : ZInv p))

variable [Fact p.Prime]

theorem hidden_ne_one : hidden p ≠ 1 := by
  intro h
  have hmem := (QuotientGroup.eq_one_iff _).1 h
  obtain ⟨a, ha⟩ := (mem_centralInt_iff p _).1 hmem
  have hc : (((pUnit p)⁻¹ : (ZInv p)ˣ) : ZInv p) = algebraMap ℤ (ZInv p) a :=
    congrArg Triangular.c ha
  have h1 : algebraMap ℤ (ZInv p) ((p : ℤ) * a) = algebraMap ℤ (ZInv p) 1 := by
    rw [map_mul, ← coe_pUnit p, ← hc, Units.mul_inv, map_one]
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hinj : Function.Injective (algebraMap ℤ (ZInv p)) :=
    IsLocalization.injective (ZInv p) (powers_le_nonZeroDivisors_of_noZeroDivisors hp)
  have h2 : (p : ℤ) * a = 1 := hinj h1
  have h3 : (p : ℤ) ∣ 1 := ⟨a, h2.symm⟩
  have h4 : p ∣ 1 := by exact_mod_cast h3
  exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 h4)

/-- Every homomorphism to a finite group kills the hidden element, because it has `p`-power roots
of every level whose orders are powers of `p`. -/
theorem map_hidden_eq_one {F : Type*} [Group F] [Finite F] (ψ : AbelsQuotient p →* F) :
    ψ (hidden p) = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = Nat.card F := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ZInv p, y = (((pUnit p)⁻¹ ^ (M + 1) : (ZInv p)ˣ) : ZInv p) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : AbelsQuotient p, w = QuotientGroup.mk (z y) := ⟨_, rfl⟩
  have hpow : ∀ n : ℕ, w ^ n = QuotientGroup.mk (z ((n : ZInv p) * y)) := by
    intro n
    rw [← z_pow, QuotientGroup.mk_pow, hw]
  have hcast : ((p : ℕ) : ZInv p) = ((pUnit p : (ZInv p)ˣ) : ZInv p) := by
    rw [coe_pUnit p, map_natCast]
  have h1 : w ^ p ^ M = hidden p := by
    have hy1 : ((p ^ M : ℕ) : ZInv p) * y = (((pUnit p)⁻¹ : (ZInv p)ˣ) : ZInv p) := by
      have hunit : pUnit p ^ M * (pUnit p)⁻¹ ^ (M + 1) = (pUnit p)⁻¹ := by
        rw [pow_succ, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
      rw [hy, Nat.cast_pow, hcast, ← Units.val_pow_eq_pow_val, ← Units.val_mul, hunit]
    exact (hpow _).trans
      (congrArg (fun t ↦ (QuotientGroup.mk (z t) : AbelsQuotient p)) hy1)
  have h2 : w ^ p ^ (M + 1) = 1 := by
    have hy1 : ((p ^ (M + 1) : ℕ) : ZInv p) * y = 1 := by
      have hunit : pUnit p ^ (M + 1) * (pUnit p)⁻¹ ^ (M + 1) = 1 := by
        rw [inv_pow, mul_inv_cancel]
      rw [hy, Nat.cast_pow, hcast, ← Units.val_pow_eq_pow_val, ← Units.val_mul, hunit,
        Units.val_one]
    rw [hpow, hy1, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure (Set.mem_singleton _)
  have h3 : orderOf (ψ w) ∣ p ^ (M + 1) :=
    orderOf_dvd_of_pow_eq_one (by rw [← map_pow, h2, map_one])
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 h3
  have h4 : orderOf (ψ w) ≤ M := by
    rw [hM]
    exact orderOf_le_card
  have h5 : p ^ j < p ^ M := by
    rw [← hj]
    exact h4.trans_lt (Nat.lt_pow_self hp.one_lt)
  have h6 : j < M := (Nat.pow_lt_pow_iff_right hp.one_lt).1 h5
  have h7 : orderOf (ψ w) ∣ p ^ M := by
    rw [hj]
    exact pow_dvd_pow p h6.le
  rw [← h1, map_pow]
  exact orderOf_dvd_iff_pow_eq_one.1 h7

theorem not_residuallyFinite_quotient : ¬ Group.ResiduallyFinite (AbelsQuotient p) := by
  intro h
  obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (hidden p) (hidden_ne_one p)
  letI := N.isNormal'
  letI := N.isFiniteIndex'
  apply hN
  exact (QuotientGroup.eq_one_iff (hidden p)).1
    (map_hidden_eq_one p (QuotientGroup.mk' N.toSubgroup))

end Abels

/-! ## Reduction modulo powers of `q` -/

section Reduction

variable {p q : ℕ}

instance modulus_neZero (q n : ℕ) [Fact q.Prime] : NeZero (q ^ (n + 1)) :=
  ⟨pow_ne_zero _ (Fact.out : q.Prime).ne_zero⟩

theorem eventually_lt_modulus (q : ℕ) [Fact q.Prime] (N : ℕ) :
    ∀ᶠ n in atTop, N < q ^ (n + 1) := by
  refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
  exact lt_of_le_of_lt hn
    ((Nat.lt_succ_self n).trans (Nat.lt_pow_self (Fact.out : q.Prime).one_lt))

/-- The unit `p` modulo `q ^ (n + 1)`. -/
def pMod (hcop : Nat.Coprime p q) (n : ℕ) : (ZMod (q ^ (n + 1)))ˣ :=
  ZMod.unitOfCoprime p (hcop.pow_right (n + 1))

theorem coe_pMod (hcop : Nat.Coprime p q) (n : ℕ) :
    ((pMod hcop n : (ZMod (q ^ (n + 1)))ˣ) : ZMod (q ^ (n + 1))) = (p : ZMod (q ^ (n + 1))) :=
  ZMod.coe_unitOfCoprime p _

/-- Reduction `ℤ[1/p] → ℤ/q^(n+1)`. -/
noncomputable def redRing (hcop : Nat.Coprime p q) (n : ℕ) : ZInv p →+* ZMod (q ^ (n + 1)) :=
  IsLocalization.Away.lift (p : ℤ) (g := Int.castRingHom (ZMod (q ^ (n + 1)))) (by
    refine ⟨pMod hcop n, ?_⟩
    rw [coe_pMod, eq_intCast, Int.cast_natCast])

theorem redRing_int (hcop : Nat.Coprime p q) (n : ℕ) (a : ℤ) :
    redRing hcop n (algebraMap ℤ (ZInv p) a) = (a : ZMod (q ^ (n + 1))) :=
  IsLocalization.Away.lift_eq (p : ℤ) _ a

theorem redRing_unit (hcop : Nat.Coprime p q) (n : ℕ) :
    Units.map (redRing hcop n : ZInv p →* ZMod (q ^ (n + 1))) (pUnit p) = pMod hcop n := by
  apply Units.ext
  change redRing hcop n ((pUnit p : (ZInv p)ˣ) : ZInv p) = _
  rw [coe_pUnit, redRing_int, coe_pMod, Int.cast_natCast]

/-- The finite groups. -/
abbrev Model (hcop : Nat.Coprime p q) (n : ℕ) : Type :=
  Triangular (ZMod (q ^ (n + 1))) (pMod hcop n)

/-- Reduction of Abels' group. -/
noncomputable def red (hcop : Nat.Coprime p q) (n : ℕ) : Abels p →* Model hcop n :=
  Triangular.map (redRing hcop n) (redRing_unit hcop n)

/-- A set-theoretic section of the quotient map. -/
noncomputable def sec (g : AbelsQuotient p) : Abels p :=
  Function.surjInv (QuotientGroup.mk'_surjective (centralInt p)) g

theorem mk_sec (g : AbelsQuotient p) : (QuotientGroup.mk (sec g) : AbelsQuotient p) = g :=
  Function.surjInv_eq (QuotientGroup.mk'_surjective (centralInt p)) g

theorem sec_defect_mem (g h : AbelsQuotient p) :
    (sec g * sec h)⁻¹ * sec (g * h) ∈ centralInt p := by
  refine QuotientGroup.eq.1 ?_
  rw [mk_sec, QuotientGroup.mk_mul, mk_sec, mk_sec]

/-! ### Elements that survive and elements that die -/

variable [Fact q.Prime]

/-- A nonzero element of `ℤ[1/p]` is nonzero modulo large powers of `q`. -/
theorem eventually_redRing_ne_zero (hcop : Nat.Coprime p q) {x : ZInv p} (hx : x ≠ 0) :
    ∀ᶠ n in atTop, redRing hcop n x ≠ 0 := by
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (p : ℤ) x
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact hx (((isUnit_p p).pow k).mul_left_eq_zero.1 ha)
  filter_upwards [eventually_lt_modulus q a.natAbs] with n hn h
  have h1 := congrArg (redRing hcop n) ha
  rw [map_mul, h, zero_mul, redRing_int] at h1
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd a (q ^ (n + 1))).1 h1.symm
  have h3 := Nat.le_of_dvd (Int.natAbs_pos.2 ha0) (Int.natCast_dvd.1 h2)
  exact absurd hn (not_lt.2 h3)

/-- An integer has length tending to zero. -/
theorem eventually_zlen_int_lt (hcop : Nat.Coprime p q) (a : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, zlen (redRing hcop n (algebraMap ℤ (ZInv p) a)) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((a.natAbs : ℝ) / ε)
  filter_upwards [eventually_lt_modulus q (2 * a.natAbs), eventually_lt_modulus q N] with n hn hn'
  have h1 : (a : ZMod (q ^ (n + 1))).valMinAbs = a := by
    refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
    have h : 2 * |a| < ((q ^ (n + 1) : ℕ) : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hn
    rw [Set.mem_Ioc]
    constructor <;> linarith [neg_abs_le a, le_abs_self a]
  unfold zlen
  rw [redRing_int, h1, div_lt_iff₀ modulus_pos]
  have h2 : (N : ℝ) < ((q ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast hn'
  have h3 := (div_lt_iff₀ hε).1 (hN.trans h2)
  linarith

theorem eventually_len_lt (hcop : Nat.Coprime p q) {g : Abels p} (hg : g ∈ centralInt p)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, len (red hcop n g) < ε := by
  obtain ⟨a, rfl⟩ := (mem_centralInt_iff p g).1 hg
  filter_upwards [eventually_zlen_int_lt hcop a hε] with n hn
  have h : red hcop n (z (algebraMap ℤ (ZInv p) a))
      = z (redRing hcop n (algebraMap ℤ (ZInv p) a)) := map_z _ _ _
  rw [h, len_z]
  exact hn

theorem eventually_defect_lt (hcop : Nat.Coprime p q) (g h : AbelsQuotient p) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      dist (red hcop n (sec g) * red hcop n (sec h)) (red hcop n (sec (g * h))) < ε := by
  filter_upwards [eventually_len_lt hcop (sec_defect_mem g h) hε] with n hn
  rw [Triangular.dist_def, ← map_mul, ← map_inv, ← map_mul]
  exact hn

variable [Fact p.Prime]

/-- The finite groups are `q`-groups, because `p` is `1` modulo `q`. -/
theorem isPGroup_model (hcop : Nat.Coprime p q) (hpq : q ∣ p - 1) (n : ℕ) :
    IsPGroup q (Model hcop n) := by
  have hq : q.Prime := Fact.out
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have h1 : (q : ℤ) ∣ (p : ℤ) - 1 := by
    have h : ((q : ℕ) : ℤ) ∣ ((p - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hpq
    rwa [Nat.cast_sub hp1, Nat.cast_one] at h
  have h2 : ((q : ℤ)) ^ (n + 1) ∣ (p : ℤ) ^ q ^ n - 1 := by
    have h := dvd_sub_pow_of_dvd_sub h1 n
    rwa [one_pow] at h
  have h3 : pMod hcop n ^ q ^ n = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, coe_pMod, Units.val_one]
    have h4 : (((p : ℤ) ^ q ^ n - 1 : ℤ) : ZMod (q ^ (n + 1))) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast h2
    push_cast at h4
    exact sub_eq_zero.1 h4
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hq).1 (orderOf_dvd_of_pow_eq_one h3)
  refine IsPGroup.of_card (n := (n + 1) * 6 + j * 2) ?_
  rw [Triangular.natCard_eq, Nat.card_zmod, hj, ← pow_mul, ← pow_mul, ← pow_add]

/-- An element of `ℤ[1/p]` that is not an integer has length bounded below modulo all large
powers of `q`. -/
theorem exists_zlen_ge (hcop : Nat.Coprime p q) {x : ZInv p}
    (hx : ∀ a : ℤ, x ≠ algebraMap ℤ (ZInv p) a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ zlen (redRing hcop n x) := by
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (p : ℤ) x
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hndvd : ¬ ((p : ℤ) ^ k) ∣ a := by
    rintro ⟨b, rfl⟩
    refine hx b (((isUnit_p p).pow k).mul_right_cancel ?_)
    rw [ha, map_mul, map_pow, mul_comm]
  have hP : (0 : ℝ) < 2 * (p : ℝ) ^ k := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
    positivity
  refine ⟨1 / (2 * (p : ℝ) ^ k), one_div_pos.2 hP, ?_⟩
  filter_upwards [eventually_lt_modulus q (2 * a.natAbs)] with n hn
  by_contra hlt
  have hlt' := not_le.1 hlt
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = (redRing hcop n x).valMinAbs := ⟨_, rfl⟩
  have hjx : (j : ZMod (q ^ (n + 1))) = redRing hcop n x := by
    rw [hj, ZMod.coe_valMinAbs]
  have h1 : 2 * (p ^ k * j.natAbs) < q ^ (n + 1) := by
    unfold zlen at hlt'
    rw [← hj, div_lt_div_iff₀ modulus_pos hP, one_mul] at hlt'
    have h : j.natAbs * (2 * p ^ k) < q ^ (n + 1) := by exact_mod_cast hlt'
    calc 2 * (p ^ k * j.natAbs) = j.natAbs * (2 * p ^ k) := by ring
      _ < q ^ (n + 1) := h
  have h2 : redRing hcop n x * (p : ZMod (q ^ (n + 1))) ^ k = (a : ZMod (q ^ (n + 1))) := by
    have h := congrArg (redRing hcop n) ha
    rw [map_mul, map_pow, redRing_int, redRing_int, Int.cast_natCast] at h
    exact h
  have h3 : (((p : ℤ) ^ k * j - a : ℤ) : ZMod (q ^ (n + 1))) = 0 := by
    push_cast
    rw [hjx, ← h2]
    ring
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ (n + 1))).1 h3
  have h5 : 2 * |(p : ℤ) ^ k * j| < ((q ^ (n + 1) : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact_mod_cast h1
  have h6 : 2 * |a| < ((q ^ (n + 1) : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hn
  have h7 : |(p : ℤ) ^ k * j - a| < ((q ^ (n + 1) : ℕ) : ℤ) := by
    rw [abs_lt]
    constructor <;>
      linarith [neg_abs_le ((p : ℤ) ^ k * j), le_abs_self ((p : ℤ) ^ k * j), neg_abs_le a,
        le_abs_self a]
  have h8 := Int.eq_zero_of_abs_lt_dvd h4 h7
  exact hndvd ⟨j, (sub_eq_zero.1 h8).symm⟩

theorem exists_len_ge (hcop : Nat.Coprime p q) {g : Abels p} (hg : g ∉ centralInt p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ len (red hcop n g) := by
  by_cases h : g = z g.c
  · have hx : ∀ a : ℤ, g.c ≠ algebraMap ℤ (ZInv p) a := by
      intro a ha
      exact hg ((mem_centralInt_iff p g).2 ⟨a, by rw [← ha]; exact h⟩)
    obtain ⟨δ, hδ, hev⟩ := exists_zlen_ge hcop hx
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hev] with n hn
    have hz : red hcop n g = z (redRing hcop n g.c) :=
      (congrArg (red hcop n) h).trans (map_z _ _ _)
    rw [hz, len_z]
    exact hn
  · refine ⟨1, one_pos, ?_⟩
    have hcases : g.a ≠ 0 ∨ g.b ≠ 0 ∨ g.d ≠ 0 ∨ g.e ≠ 0 ∨ g.f ≠ 0 ∨
        val g.u - 1 ≠ 0 ∨ val g.v - 1 ≠ 0 := by
      by_contra H
      simp only [ne_eq, not_or, not_not] at H
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := H
      exact h (Triangular.ext h1 h2 rfl h3 h4 h5
        (val_injective ((sub_eq_zero.1 h6).trans val_one.symm))
        (val_injective ((sub_eq_zero.1 h7).trans val_one.symm)))
    have key : ∀ x : ZInv p, x ≠ 0 →
        (∀ n, red hcop n g = z (red hcop n g).c → redRing hcop n x = 0) →
          ∀ᶠ n in atTop, (1 : ℝ) ≤ len (red hcop n g) := by
      intro x hx himp
      filter_upwards [eventually_redRing_ne_zero hcop hx] with n hn
      rw [len_of_ne fun H ↦ hn (himp n H)]
    rcases hcases with h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact key _ h1 fun n H ↦ congrArg Triangular.a H
    · exact key _ h1 fun n H ↦ congrArg Triangular.b H
    · exact key _ h1 fun n H ↦ congrArg Triangular.d H
    · exact key _ h1 fun n H ↦ congrArg Triangular.e H
    · exact key _ h1 fun n H ↦ congrArg Triangular.f H
    · refine key _ h1 fun n H ↦ ?_
      have h1u : (red hcop n g).u = 1 := congrArg Triangular.u H
      have h2u : val (red hcop n g).u = val (1 : Subgroup.zpowers (pMod hcop n)) :=
        congrArg val h1u
      have hu : redRing hcop n (val g.u) = 1 := h2u
      rw [map_sub, map_one, hu, sub_self]
    · refine key _ h1 fun n H ↦ ?_
      have h1v : (red hcop n g).v = 1 := congrArg Triangular.v H
      have h2v : val (red hcop n g).v = val (1 : Subgroup.zpowers (pMod hcop n)) :=
        congrArg val h1v
      have hv : redRing hcop n (val g.v) = 1 := h2v
      rw [map_sub, map_one, hv, sub_self]

/-! ### The approximation -/

theorem exists_dist_ge (hcop : Nat.Coprime p q) {g : AbelsQuotient p} (hg : g ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ dist 1 (red hcop n (sec g)) := by
  have hmem : sec g ∉ centralInt p := by
    intro h
    apply hg
    rw [← mk_sec g]
    exact (QuotientGroup.eq_one_iff _).2 h
  obtain ⟨δ, hδ, hev⟩ := exists_len_ge hcop hmem
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev] with n hn
  rw [Triangular.dist_def, inv_one, one_mul]
  exact hn

end Reduction

/-- **Approximation by finite groups from a class `C`** (Nikolov, Schneider, Thom).  There is a
function `δ`, positive off the identity, such that for every finite set `S` and every `ε > 0` there
are a finite group in `C`, a bi-invariant metric on it, and a map into it which is multiplicative on
`S` up to `ε` and moves every `g` in `S` at least by `δ g`. -/
def IsApproximatedByClass (C : ∀ (H : Type) [Group H], Prop) (G : Type) [Group G] : Prop :=
  ∃ δ : G → ℝ, (∀ g, 0 ≤ δ g) ∧ (∀ g, g ≠ 1 → 0 < δ g) ∧
    ∀ (S : Finset G) (ε : ℝ), 0 < ε →
      ∃ (H : Type) (_ : Group H) (_ : MetricSpace H),
        C H ∧ Finite H ∧
        (∀ x y w : H, dist (x * y) (x * w) = dist y w) ∧
        (∀ x y w : H, dist (x * w) (y * w) = dist x y) ∧
        ∃ φ : G → H,
          (∀ g ∈ S, ∀ h ∈ S, dist (φ g * φ h) (φ (g * h)) < ε) ∧
          ∀ g ∈ S, δ g ≤ dist 1 (φ g)

theorem IsApproximatedByClass.mono {C D : ∀ (H : Type) [Group H], Prop} {G : Type} [Group G]
    (hCD : ∀ (H : Type) [Group H] [Finite H], C H → D H) (h : IsApproximatedByClass C G) :
    IsApproximatedByClass D G := by
  obtain ⟨δ, h0, h1, h2⟩ := h
  refine ⟨δ, h0, h1, fun S ε hε ↦ ?_⟩
  obtain ⟨H, i1, i2, hC, hfin, hl, hr, φ, h3, h4⟩ := h2 S ε hε
  exact ⟨H, i1, i2, hCD H hC, hfin, hl, hr, φ, h3, h4⟩

theorem coprime_of_dvd_sub_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : q ∣ p - 1) :
    Nat.Coprime p q := by
  refine (Nat.coprime_primes hp hq).2 ?_
  rintro rfl
  have h1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hpq
  have h2 := hp.one_lt
  omega

/-- **The quotient of Abels' group is approximated by finite `q`-groups.** -/
theorem approximatedByPGroups_quotient (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : q ∣ p - 1) :
    IsApproximatedByClass (fun H _ ↦ IsPGroup q H) (AbelsQuotient p) := by
  have hcop : Nat.Coprime p q := coprime_of_dvd_sub_one Fact.out Fact.out hpq
  have hδ : ∀ g : AbelsQuotient p, ∃ δ : ℝ, 0 ≤ δ ∧ (g ≠ 1 → 0 < δ) ∧
      ∀ᶠ n in atTop, δ ≤ dist 1 (red hcop n (sec g)) := by
    intro g
    by_cases hg : g = 1
    · exact ⟨0, le_rfl, fun h ↦ absurd hg h, Eventually.of_forall fun n ↦ dist_nonneg⟩
    · obtain ⟨δ, h1, h2⟩ := exists_dist_ge hcop hg
      exact ⟨δ, h1.le, fun _ ↦ h1, h2⟩
  choose δ h0 h1 h2 using hδ
  refine ⟨δ, h0, h1, fun S ε hε ↦ ?_⟩
  have e1 : ∀ᶠ n in atTop, ∀ g ∈ S, ∀ h ∈ S,
      dist (red hcop n (sec g) * red hcop n (sec h)) (red hcop n (sec (g * h))) < ε :=
    (Filter.eventually_all_finset S).2 fun g _ ↦
      (Filter.eventually_all_finset S).2 fun h _ ↦ eventually_defect_lt hcop g h hε
  have e2 : ∀ᶠ n in atTop, ∀ g ∈ S, δ g ≤ dist 1 (red hcop n (sec g)) :=
    (Filter.eventually_all_finset S).2 fun g _ ↦ h2 g
  obtain ⟨n, hn1, hn2⟩ := (e1.and e2).exists
  exact ⟨Model hcop n, inferInstance, inferInstance, isPGroup_model hcop hpq n, inferInstance,
    fun x y w ↦ Triangular.dist_mul_left' x y w, fun x y w ↦ Triangular.dist_mul_right' x y w,
    fun g ↦ red hcop n (sec g), hn1, hn2⟩

/-- **The quotient of Abels' group is not stable** with respect to the finite `q`-groups `Model`
with their bi-invariant metrics. -/
theorem not_stable_quotient (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : q ∣ p - 1) :
    ¬ LinearMetricApproximation.IsStableWithRespectTo (I := ℕ)
      (M := Model (coprime_of_dvd_sub_one (Fact.out : p.Prime) (Fact.out : q.Prime) hpq))
      (AbelsQuotient p) := by
  intro hstable
  have hcop : Nat.Coprime p q := coprime_of_dvd_sub_one Fact.out Fact.out hpq
  obtain ⟨ψ, hψ⟩ := hstable
    { index := fun n ↦ n
      map := fun n g ↦ red hcop n (sec g)
      asymptoticallyMultiplicative := by
        intro g h ε hε
        obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_defect_lt hcop g h hε)
        exact ⟨N, fun n hn ↦ by rw [dist_comm]; exact hN n hn⟩ }
  obtain ⟨δ, hδ, hev⟩ := exists_dist_ge hcop (hidden_ne_one p)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨N', hN'⟩ := hψ (hidden p) δ hδ
  have h1 := hN (max N N') (le_max_left _ _)
  have h2 : dist (red hcop (max N N') (sec (hidden p))) (ψ (max N N') (hidden p)) < δ :=
    hN' (max N N') (le_max_right _ _)
  have h3 : ψ (max N N') (hidden p) = 1 :=
    map_hidden_eq_one p (F := Model hcop (max N N')) (ψ (max N N'))
  rw [h3, dist_comm] at h2
  exact absurd h2 (not_lt.2 h1)

/-- **A finitely presented solvable group approximated by finite `q`-groups that is not residually
finite**, given Abels' theorem that Abels' group is finitely presented.  In particular it is
approximated by finite nilpotent and by finite solvable groups. -/
theorem quotient_answers_question (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : q ∣ p - 1)
    (hAbels : AbelsTheorem p) :
    Group.IsFinitelyPresented (AbelsQuotient p) ∧
    IsSolvable (AbelsQuotient p) ∧
    IsApproximatedByClass (fun H _ ↦ IsPGroup q H) (AbelsQuotient p) ∧
    IsApproximatedByClass (fun H _ ↦ Group.IsNilpotent H) (AbelsQuotient p) ∧
    IsApproximatedByClass (fun H _ ↦ IsSolvable H) (AbelsQuotient p) ∧
    ¬ Group.ResiduallyFinite (AbelsQuotient p) := by
  have h := approximatedByPGroups_quotient p q hpq
  have hnil : IsApproximatedByClass (fun H _ ↦ Group.IsNilpotent H) (AbelsQuotient p) :=
    h.mono fun H _ _ hH ↦ IsPGroup.isNilpotent hH
  refine ⟨isFinitelyPresented_quotient p hAbels, isSolvable_quotient p, h, hnil, ?_,
    not_residuallyFinite_quotient p⟩
  refine hnil.mono fun H _ _ hH ↦ ?_
  haveI : Group.IsNilpotent H := hH
  infer_instance

#audit_axioms approximatedByPGroups_quotient
#audit_axioms not_residuallyFinite_quotient
#audit_axioms not_stable_quotient
#audit_axioms quotient_answers_question

end AbelsNilApproximation
end GroupApproximation
