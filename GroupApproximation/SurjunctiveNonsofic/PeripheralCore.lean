import GroupApproximation.SurjunctiveNonsofic.LaurentPairInfranormal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Order.Group.Int
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.LinearCombination

/-!
# The peripheral subgroup contains no nontrivial normal subgroup

`Peripheral = EL₃(𝔽₂[x₁, x₂, x₃])` is a subgroup of
`Ambient = EL₃(𝔽₂[x₁^±¹, x₂^±¹, x₃^±¹]) ⋊ EL₃(ℤ)`.  If all conjugates of `g ∈ Ambient` lie in
`Peripheral`, then `g = 1` (`eq_one_of_forall_conj_mem_peripheral`).  So `Ambient` acts faithfully
on its cosets modulo `Peripheral`.

**Proof.**  Such a `g` is given by a matrix `C` over the Laurent polynomials.  For every Laurent
polynomial `a` and `i ≠ j` the commutator of `C` with `1 + a E_ij` lies in `Peripheral`, so its
entries are polynomials.  They are linear or quadratic in `a`, and a Laurent polynomial `u` with
`a u` a polynomial for all `a` is zero.  This makes `C` a scalar matrix
(`eq_diagonal_of_commutator`).  Its determinant is one, so the scalar `d` satisfies `d³ = 1`.  Then
`d = 1`, because `d² + d + 1` has the value `1` at the point `(1, 1, 1)`, and so it is not zero.
-/

namespace GroupApproximation.SurjunctiveNonsofic

/-! ## Matrices whose commutators with elementary matrices have small entries -/

section Scalar

variable {n L : Type*} [Fintype n] [DecidableEq n] [CommRing L]

/-- The entries of `C (a E_ij) D`. -/
theorem mul_single_mul_apply (C D : Matrix n n L) (i j : n) (a : L) (k l : n) :
    (C * Matrix.single i j a * D) k l = C k i * a * D j l := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same]
  · intro b _ hb
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The commutator of `C` with an elementary matrix, multiplied out. -/
theorem commutator_eq {C D : Matrix n n L} (hCD : C * D = 1) (i j : n) (a : L) :
    C * (1 + Matrix.single i j a) * D * (1 - Matrix.single i j a) =
      1 + C * Matrix.single i j a * D - Matrix.single i j a -
        C * Matrix.single i j a * D * Matrix.single i j a := by
  rw [mul_add, mul_one, add_mul, hCD, mul_sub, mul_one, add_mul, one_mul]
  abel

theorem commutator_apply_of_ne {C D : Matrix n n L} (hCD : C * D = 1) (i j : n) (a : L)
    (k l : n) (hl : l ≠ j) :
    (C * (1 + Matrix.single i j a) * D * (1 - Matrix.single i j a)) k l =
      (1 : Matrix n n L) k l + C k i * a * D j l := by
  rw [commutator_eq hCD, Matrix.sub_apply, Matrix.sub_apply, Matrix.add_apply,
    mul_single_mul_apply, Matrix.mul_single_apply_of_ne _ _ _ _ _ hl,
    Matrix.single_apply_of_col_ne _ _ hl.symm, sub_zero, sub_zero]

theorem commutator_apply_self {C D : Matrix n n L} (hCD : C * D = 1) (i j : n) (hij : i ≠ j)
    (a : L) :
    (C * (1 + Matrix.single i j a) * D * (1 - Matrix.single i j a)) i j =
      C i i * a * D j j - a - C i i * a * D j i * a := by
  rw [commutator_eq hCD, Matrix.sub_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.mul_single_apply_same, mul_single_mul_apply, mul_single_mul_apply,
    Matrix.single_apply_same, Matrix.one_apply_ne hij, zero_add]

/-- Let `P` be a subring such that `u = 0` is the only element with `a u ∈ P` for all `a`.  If all
commutators of an invertible matrix `C` with elementary matrices have entries in `P`, then `C` is a
scalar matrix. -/
theorem eq_diagonal_of_commutator [IsDomain L] [Nontrivial n] (P : Subring L)
    (hP : ∀ u : L, (∀ a : L, a * u ∈ P) → u = 0) {C D : Matrix n n L}
    (hCD : C * D = 1) (hDC : D * C = 1)
    (h : ∀ i j : n, i ≠ j → ∀ (a : L) (k l : n),
      (C * (1 + Matrix.single i j a) * D * (1 - Matrix.single i j a)) k l ∈ P) :
    ∃ d : L, C = Matrix.diagonal fun _ => d := by
  have hoff : ∀ j l : n, l ≠ j → D j l = 0 := by
    intro j l hlj
    obtain ⟨i, hij⟩ := exists_ne j
    have hprod : ∀ k, C k i * D j l = 0 := by
      intro k
      refine hP _ fun a => ?_
      have h1 := h i j hij a k l
      rw [commutator_apply_of_ne hCD i j a k l hlj] at h1
      have h2 : (1 : Matrix n n L) k l ∈ P := by
        rw [Matrix.one_apply]
        split_ifs
        · exact P.one_mem
        · exact P.zero_mem
      have h3 : a * (C k i * D j l) =
          (1 : Matrix n n L) k l + C k i * a * D j l - (1 : Matrix n n L) k l := by ring
      rw [h3]
      exact P.sub_mem h1 h2
    have hne : ∃ k, C k i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h1 : (D * C) i i = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ => by rw [hcon k, mul_zero]
      rw [hDC, Matrix.one_apply_eq] at h1
      exact one_ne_zero h1
    obtain ⟨k, hk⟩ := hne
    exact (mul_eq_zero.mp (hprod k)).resolve_left hk
  have hentry : ∀ k l : n, C k l * D l l = (1 : Matrix n n L) k l := by
    intro k l
    have hsum : (C * D) k l = C k l * D l l := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_single l (fun b _ hb => ?_) fun hl => absurd (Finset.mem_univ l) hl
      rw [hoff b l hb.symm, mul_zero]
    rw [← hsum, hCD]
  have hDne : ∀ l : n, D l l ≠ 0 := by
    intro l h0
    have h1 := hentry l l
    rw [h0, mul_zero, Matrix.one_apply_eq] at h1
    exact zero_ne_one h1
  have hCoff : ∀ k l : n, k ≠ l → C k l = 0 := by
    intro k l hkl
    have h1 := hentry k l
    rw [Matrix.one_apply_ne hkl] at h1
    exact (mul_eq_zero.mp h1).resolve_right (hDne l)
  have hdiag : ∀ i j : n, i ≠ j → C i i = C j j := by
    intro i j hij
    have h1 : C i i * D j j - 1 = 0 := by
      refine hP _ fun a => ?_
      have h2 := h i j hij a i j
      rw [commutator_apply_self hCD i j hij a, hoff j i hij] at h2
      have h3 : a * (C i i * D j j - 1) =
          C i i * a * D j j - a - C i i * a * 0 * a := by ring
      rw [h3]
      exact h2
    have h4 : C i i * D j j = C j j * D j j := by
      rw [sub_eq_zero.mp h1, hentry j j, Matrix.one_apply_eq]
    exact mul_right_cancel₀ (hDne j) h4
  obtain ⟨i₀⟩ : Nonempty n := inferInstance
  refine ⟨C i₀ i₀, Matrix.ext fun k l => ?_⟩
  by_cases hkl : k = l
  · rw [hkl, Matrix.diagonal_apply_eq]
    by_cases hl : l = i₀
    · rw [hl]
    · exact hdiag l i₀ hl
  · rw [Matrix.diagonal_apply_ne _ hkl, hCoff k l hkl]

/-- Elementary matrices, and so all elements of the group they generate, have determinant one. -/
theorem det_eq_one_of_mem_elementaryGroup {u : (Matrix n n L)ˣ} (hu : u ∈ elementaryGroup n L) :
    (u : Matrix n n L).det = 1 := by
  have hle : elementaryGroup n L ≤ (Units.map (Matrix.detMonoidHom : Matrix n n L →* L)).ker := by
    rw [elementaryGroup, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, a, rfl⟩
    exact MonoidHom.mem_ker.mpr (Units.ext (Matrix.det_transvection_of_ne i j hij a))
  exact congrArg Units.val (MonoidHom.mem_ker.mp (hle hu))

end Scalar

/-! ## Laurent polynomials -/

/-- A polynomial has no monomials with a negative exponent. -/
theorem coeff_polyToLaurent_of_neg (p : Poly) {v : Fin 3 → ℤ} {i : Fin 3} (hi : v i < 0) :
    (polyToLaurent p).coeff v = 0 := by
  have hcoeff : (polyToLaurent p).coeff v = Finsupp.mapDomain exponentCast p.coeff v := rfl
  rw [hcoeff, Finsupp.mapDomain_notin_range]
  rintro ⟨w, rfl⟩
  rw [exponentCast_apply] at hi
  omega

/-- If all multiples of a Laurent polynomial are polynomials, then it is zero. -/
theorem eq_zero_of_forall_mul_mem_range (u : Laurent)
    (h : ∀ a : Laurent, a * u ∈ polyToLaurent.range) : u = 0 := by
  by_contra hu
  have hsupp : ∃ v, u.coeff v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hu (AddMonoidAlgebra.coeff_eq_zero.mp (Finsupp.ext hcon))
  obtain ⟨v, hv⟩ := hsupp
  obtain ⟨p, hp⟩ := RingHom.mem_range.mp
    (h (AddMonoidAlgebra.single (-v - Pi.single 0 1) 1))
  have h1 : (AddMonoidAlgebra.single (-v - Pi.single 0 1) (1 : ZMod 2) * u).coeff
      (-v - Pi.single 0 1 + v) = u.coeff v := by
    rw [AddMonoidAlgebra.coeff_single_mul_add, one_mul]
  have hneg : (-v - Pi.single 0 1 + v : Fin 3 → ℤ) 0 < 0 := by
    have hval : (-v - Pi.single 0 1 + v : Fin 3 → ℤ) 0 = -1 := by
      rw [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.single_eq_same]
      ring
    rw [hval]
    decide
  rw [← hp, coeff_polyToLaurent_of_neg p hneg] at h1
  exact hv h1.symm

/-- The only cube root of one among the Laurent polynomials over `𝔽₂` is one. -/
theorem eq_one_of_pow_three_eq_one {d : Laurent} (hd : d ^ 3 = 1) : d = 1 := by
  have hprod : (d - 1) * (d ^ 2 + d + 1) = 0 := by
    linear_combination hd
  rcases mul_eq_zero.mp hprod with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    let e : Laurent →ₐ[ZMod 2] ZMod 2 :=
      AddMonoidAlgebra.lift _ _ _ (1 : Multiplicative (Fin 3 → ℤ) →* ZMod 2)
    have hval : e d * e d + e d + 1 = 0 := by
      have h1 := congrArg e h
      rwa [map_add, map_add, map_pow, map_one, map_zero, pow_two] at h1
    have key : ∀ t : ZMod 2, t * t + t + 1 ≠ 0 := by decide
    exact key _ hval

/-! ## The core of the peripheral subgroup -/

/-- The entries of a matrix in the peripheral subgroup are polynomials. -/
theorem entry_mem_range_of_inl_mem {x : ↥(elementaryGroup (Fin 3) Laurent)}
    (hx : (SemidirectProduct.inl x : Ambient) ∈ Peripheral) (k l : Fin 3) :
    ((x : (Matrix (Fin 3) (Fin 3) Laurent)ˣ) : Matrix (Fin 3) (Fin 3) Laurent) k l ∈
      polyToLaurent.range := by
  obtain ⟨A, hA⟩ := mem_peripheral_iff.mp hx
  have hleft : (peripheralHom A).left = x := congrArg SemidirectProduct.left hA
  rw [← hleft, peripheralHom_left_coe_apply]
  exact ⟨_, rfl⟩

/-- **The peripheral subgroup has trivial core.**  An element of `Ambient` whose conjugates all lie
in `Peripheral` is trivial. -/
theorem eq_one_of_forall_conj_mem_peripheral {g : Ambient}
    (h : ∀ t : Ambient, t⁻¹ * g * t ∈ Peripheral) : g = 1 := by
  have hg : g ∈ Peripheral := by
    have h1 := h 1
    rwa [inv_one, one_mul, mul_one] at h1
  have hright : g.right = 1 := by
    obtain ⟨A, hA⟩ := mem_peripheral_iff.mp hg
    rw [← hA, peripheralHom_right]
  obtain ⟨c, rfl⟩ : ∃ c : ↥(elementaryGroup (Fin 3) Laurent),
      (SemidirectProduct.inl c : Ambient) = g :=
    ⟨g.left, SemidirectProduct.ext rfl hright.symm⟩
  have hcomm : ∀ b : ↥(elementaryGroup (Fin 3) Laurent),
      (SemidirectProduct.inl (c * b * c⁻¹ * b⁻¹) : Ambient) ∈ Peripheral := by
    intro b
    have h1 := h (SemidirectProduct.inl b)⁻¹
    have h2 : (SemidirectProduct.inl (c * b * c⁻¹ * b⁻¹) : Ambient) =
        SemidirectProduct.inl c * ((SemidirectProduct.inl b)⁻¹⁻¹ * SemidirectProduct.inl c *
          (SemidirectProduct.inl b)⁻¹)⁻¹ := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      group
    rw [h2]
    exact Peripheral.mul_mem hg (Peripheral.inv_mem h1)
  obtain ⟨d, hd⟩ := eq_diagonal_of_commutator polyToLaurent.range eq_zero_of_forall_mul_mem_range
    (C := ((c : (Matrix (Fin 3) (Fin 3) Laurent)ˣ) : Matrix (Fin 3) (Fin 3) Laurent))
    (D := (((c : (Matrix (Fin 3) (Fin 3) Laurent)ˣ)⁻¹ : (Matrix (Fin 3) (Fin 3) Laurent)ˣ) :
      Matrix (Fin 3) (Fin 3) Laurent))
    (Units.mul_inv _) (Units.inv_mul _)
    fun i j hij a k l => entry_mem_range_of_inl_mem (hcomm (elemL i j hij a)) k l
  have hdet := det_eq_one_of_mem_elementaryGroup c.2
  rw [hd, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hdet
  have hmat : ((c : (Matrix (Fin 3) (Fin 3) Laurent)ˣ) : Matrix (Fin 3) (Fin 3) Laurent) = 1 := by
    rw [hd, eq_one_of_pow_three_eq_one hdet, Matrix.diagonal_one]
  have hone : c = 1 := Subtype.ext (Units.ext hmat)
  rw [hone, map_one]

end GroupApproximation.SurjunctiveNonsofic
