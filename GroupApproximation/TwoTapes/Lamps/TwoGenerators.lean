import GroupApproximation.TwoTapes.Lamps.Main
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Two generators

Every countable group is a subgroup of a group with two generators (Higman, Neumann and Neumann, 1949).
Here is a direct proof with permutations of `ℤ × ℤ × G`.  Let `a` be the shift of the first number.  Let
`b` act on the points with first number `u` as follows: for `u = 0` it shifts the second number, for
`u = 2 n + 1` with `n ≥ 0` it multiplies the third entry by the `n`-th element of `G` if the second number is
at least `0`, and for all other `u` it does nothing.  Both `b` and its conjugate by `a ^ (2 n + 1)` move points
over `u` only for `u = 0`, because the sum of two odd numbers is even.  So their commutator is one copy of the
`n`-th element of `G`, at the place `(0, 0)`.

* `exists_two_generator`: the embedding;
* `exists_two_generator_not_hyperlinear`: a group with two generators that is not sofic, not hyperlinear and
  not MF.
-/

namespace GroupApproximation.TwoTapes.Lamps

open Equiv (Perm)

noncomputable section

/-- Act over the number `u` by the permutation `f u`. -/
def fib (X : Type) : (ℤ → Perm X) →* Perm (ℤ × X) where
  toFun f := Equiv.prodCongrRight f
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

theorem fib_apply {X : Type} (f : ℤ → Perm X) (p : ℤ × X) : fib X f p = (p.1, f p.1 p.2) := rfl

/-- The shift of the number. -/
def shift (X : Type) : Perm (ℤ × X) where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem shift_apply {X : Type} (p : ℤ × X) : shift X p = (p.1 + 1, p.2) := rfl

theorem shift_pow {X : Type} (m : ℕ) (p : ℤ × X) : (shift X ^ m) p = (p.1 + m, p.2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, shift_apply]
    push_cast
    rw [add_assoc]

/-- Conjugating by a power of the shift moves the pattern. -/
theorem conj_shift {X : Type} (m : ℕ) (f : ℤ → Perm X) :
    (shift X ^ m)⁻¹ * fib X f * shift X ^ m = fib X fun u => f (u + m) := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  refine Equiv.ext fun p => ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, shift_pow, shift_pow, fib_apply, fib_apply]

/-- `h` over all numbers that are at least `0`. -/
def half (X : Type) (h : Perm X) : Perm (ℤ × X) := fib X fun v => if 0 ≤ v then h else 1

/-- `h` over the number `0` only. -/
def single (X : Type) : Perm X →* Perm (ℤ × X) := (fib X).comp (MonoidHom.mulSingle (fun _ : ℤ => Perm X) 0)

theorem single_eq {X : Type} (h : Perm X) : single X h = fib X (Pi.mulSingle 0 h) := rfl

theorem single_injective (X : Type) : Function.Injective (single X) := by
  intro h h' e
  refine Equiv.ext fun x => ?_
  have h1 : (Pi.mulSingle (0 : ℤ) h : ℤ → Perm X) 0 x = (Pi.mulSingle (0 : ℤ) h' : ℤ → Perm X) 0 x :=
    congrArg (fun q : Perm (ℤ × X) => (q (0, x)).2) e
  rwa [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same] at h1

/-- The commutator of `half h` with the shift is one copy of `h`. -/
theorem comm_half {X : Type} (h : Perm X) :
    half X h * shift X * (half X h)⁻¹ * (shift X)⁻¹ = single X h := by
  have key : ∀ v : ℤ, (if 0 ≤ v + 1 then h else 1)
      = (Pi.mulSingle (0 : ℤ) h : ℤ → Perm X) (v + 1) * (if 0 ≤ v then h else 1) := by
    intro v
    by_cases h0 : v + 1 = 0
    · rw [if_pos h0.ge, if_neg (by omega), h0, Pi.mulSingle_eq_same, mul_one]
    · rw [Pi.mulSingle_eq_of_ne h0, one_mul]
      by_cases h1 : 0 ≤ v
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  refine Equiv.ext fun p => ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, half, shift_apply, fib_apply, fib_apply,
    shift_apply, single_eq, fib_apply]
  refine Prod.ext rfl ?_
  show (if 0 ≤ p.1 + 1 then h else 1) p.2
    = ((Pi.mulSingle (0 : ℤ) h : ℤ → Perm X) (p.1 + 1)) ((if 0 ≤ p.1 then h else 1) p.2)
  rw [key, Equiv.Perm.mul_apply]

/-- The pattern of the second generator. -/
def pattern {X : Type} (g : ℕ → Perm X) (u : ℤ) : Perm (ℤ × X) :=
  if u = 0 then shift X else if 0 < u ∧ u % 2 = 1 then half X (g (u / 2).toNat) else 1

theorem pattern_odd {X : Type} (g : ℕ → Perm X) (n : ℕ) : pattern g ((2 * n + 1 : ℕ) : ℤ) = half X (g n) := by
  have h1 : (((2 * n + 1 : ℕ) : ℤ) / 2).toNat = n := by omega
  rw [pattern, if_neg (by omega), if_pos (by omega), h1]

/-- One copy of the `n`-th permutation is a commutator of words in the two generators. -/
theorem comm_pattern {X : Type} (g : ℕ → Perm X) (n : ℕ) :
    (shift (ℤ × X) ^ (2 * n + 1))⁻¹ * fib _ (pattern g) * shift (ℤ × X) ^ (2 * n + 1) * fib _ (pattern g)
      * ((shift (ℤ × X) ^ (2 * n + 1))⁻¹ * fib _ (pattern g) * shift (ℤ × X) ^ (2 * n + 1))⁻¹
      * (fib _ (pattern g))⁻¹ = single (ℤ × X) (single X (g n)) := by
  rw [conj_shift, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, single_eq]
  congr 1
  funext u
  show pattern g (u + ((2 * n + 1 : ℕ) : ℤ)) * pattern g u * (pattern g (u + ((2 * n + 1 : ℕ) : ℤ)))⁻¹
    * (pattern g u)⁻¹ = (Pi.mulSingle (0 : ℤ) (single X (g n)) : ℤ → Perm (ℤ × X)) u
  by_cases h0 : u = 0
  · have h1 : pattern g 0 = shift X := if_pos rfl
    rw [h0, zero_add, pattern_odd, h1, comm_half, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne h0]
    by_cases h1 : 0 < u ∧ u % 2 = 1
    · have h2 : pattern g (u + ((2 * n + 1 : ℕ) : ℤ)) = 1 := by
        rw [pattern, if_neg (by omega), if_neg (by omega)]
      rw [h2, one_mul, inv_one, mul_one, mul_inv_cancel]
    · have h2 : pattern g u = 1 := by rw [pattern, if_neg h0, if_neg h1]
      rw [h2, mul_one, inv_one, mul_one, mul_inv_cancel]

/-- **Every countable group is a subgroup of a group with two generators.** -/
theorem exists_two_generator (G : Type) [Group G] [Countable G] : ∃ (H : Type) (_ : Group H) (ι : G →* H)
    (a b : H), Function.Injective ι ∧ Subgroup.closure {a, b} = ⊤ := by
  obtain ⟨g, hg⟩ := exists_surjective_nat G
  let L : G →* Perm G := MulAction.toPermHom G G
  have hL : Function.Injective L := fun x y h => by
    have h1 : x * 1 = y * 1 := congrArg (fun q : Perm G => q 1) h
    rwa [mul_one, mul_one] at h1
  let a : Perm (ℤ × ℤ × G) := shift (ℤ × G)
  let b : Perm (ℤ × ℤ × G) := fib _ (pattern fun n => L (g n))
  let place : G →* Perm (ℤ × ℤ × G) := (single (ℤ × G)).comp ((single G).comp L)
  have ha : a ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (Or.inl rfl)
  have hb : b ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (Or.inr rfl)
  have hmem : ∀ x, place x ∈ Subgroup.closure {a, b} := by
    intro x
    obtain ⟨n, rfl⟩ := hg x
    have h1 : (a ^ (2 * n + 1))⁻¹ * b * a ^ (2 * n + 1) ∈ Subgroup.closure {a, b} :=
      mul_mem (mul_mem (inv_mem (pow_mem ha _)) hb) (pow_mem ha _)
    have h2 := mul_mem (mul_mem (mul_mem h1 hb) (inv_mem h1)) (inv_mem hb)
    have h3 := comm_pattern (fun n => L (g n)) n
    exact h3 ▸ h2
  refine ⟨Subgroup.closure {a, b}, inferInstance, place.codRestrict _ hmem, ⟨a, ha⟩, ⟨b, hb⟩, ?_, ?_⟩
  · intro x y h
    have h1 : place x = place y := congrArg Subtype.val h
    exact hL (single_injective _ (single_injective _ h1))
  · rw [← Subgroup.closure_closure_coe_preimage (k := {a, b})]
    congr 1
    ext ⟨x, hx⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_preimage, Subtype.mk.injEq]

/-- **Theorem.**  There is a group with two generators that is not sofic, not hyperlinear and not MF. -/
theorem exists_two_generator_not_hyperlinear : ∃ (H : Type) (_ : Group H) (a b : H),
    Subgroup.closure {a, b} = ⊤ ∧ ¬ IsSofic H ∧ ¬ IsHyperlinear H ∧ ¬ IsOperatorMF H := by
  obtain ⟨G, _, _, _, h2, h3⟩ := exists_countable_not_hyperlinear
  obtain ⟨H, _, ι, a, b, hι, hab⟩ := exists_two_generator G
  have h4 : ¬ IsHyperlinear H := fun h => h2 (isHyperlinear_of_injective ι hι h)
  refine ⟨H, inferInstance, a, b, hab, not_isSofic_of_not_isHyperlinear h4, h4, ?_⟩
  rintro ⟨X, hX, ρ, hρ⟩
  exact h3 ⟨X, hX, ρ.comp ι, hρ.comp hι⟩

end

end GroupApproximation.TwoTapes.Lamps
