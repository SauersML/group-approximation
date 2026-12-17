/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BieriCentre.TriFP

/-!
# The groups `Tri P T` for the powers of `p`

`R` is a commutative ring of characteristic zero in which the natural number `p` is a unit of
infinite order and every element becomes an integer after multiplication by a power of `p`. The
example is `ℤ[1/p]` for `p ≥ 2`; `p` need not be a prime number. `P` is the group of powers of `p`.
Then `Tri P T` is of type `FP_n` for all finite `T` and all `n`.
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

open Finsupp

section RowVec

variable {ι R : Type} [CommRing R]

/-- A row with entries at the members of `D`. -/
noncomputable def rowVec {D : Finset ι} (a : {x // x ∈ D} → R) : ι →₀ R := ∑ x, single x.1 (a x)

lemma rowVec_of_mem {D : Finset ι} (a : {x // x ∈ D} → R) {y : ι} (hy : y ∈ D) :
    rowVec a y = a ⟨y, hy⟩ := by
  rw [rowVec, Finsupp.finsetSum_apply]
  refine (Finset.sum_eq_single (⟨y, hy⟩ : {x // x ∈ D}) (fun z _ hz => ?_) fun h => ?_).trans ?_
  · exact Finsupp.single_eq_of_ne' fun h => hz (Subtype.ext h)
  · exact absurd (Finset.mem_univ _) h
  · exact Finsupp.single_eq_same

lemma rowVec_notMem {D : Finset ι} (a : {x // x ∈ D} → R) {y : ι} (hy : y ∉ D) :
    rowVec a y = 0 := by
  rw [rowVec, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun x _ => Finsupp.single_eq_of_ne' fun h => hy ?_
  rw [← h]
  exact x.2

lemma rowVec_add {D : Finset ι} (a b : {x // x ∈ D} → R) :
    rowVec (a + b) = rowVec a + rowVec b := by
  refine Finsupp.ext fun y => ?_
  rw [Finsupp.add_apply]
  by_cases hy : y ∈ D
  · rw [rowVec_of_mem _ hy, rowVec_of_mem _ hy, rowVec_of_mem _ hy, Pi.add_apply]
  · rw [rowVec_notMem _ hy, rowVec_notMem _ hy, rowVec_notMem _ hy, add_zero]

lemma rowVec_smul {D : Finset ι} (r : R) (a : {x // x ∈ D} → R) :
    rowVec (fun x => r * a x) = r • rowVec a := by
  refine Finsupp.ext fun y => ?_
  rw [Finsupp.smul_apply, smul_eq_mul]
  by_cases hy : y ∈ D
  · rw [rowVec_of_mem _ hy, rowVec_of_mem _ hy]
  · rw [rowVec_notMem _ hy, rowVec_notMem _ hy, mul_zero]

end RowVec

variable {ι R : Type} [LinearOrder ι] [CommRing R]

/-- The powers of a unit. -/
def Pow (π : Rˣ) : Subgroup Rˣ := (zpowersHom Rˣ π).range

lemma mem_pow_iff {π c : Rˣ} : c ∈ Pow π ↔ ∃ m : ℤ, π ^ m = c := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨Multiplicative.toAdd m, rfl⟩
  · rintro ⟨m, rfl⟩
    exact ⟨Multiplicative.ofAdd m, rfl⟩

/-- The diagonal entry at `t`. -/
noncomputable def diagHom (P : Subgroup Rˣ) (T : Finset ι) (t : ι) :
    (Tri P T : Subgroup (Amb ι R)) →* R where
  toFun g := (g : Amb ι R).1 (e t) t
  map_one' := e_same t
  map_mul' g h := by
    change ((g : Amb ι R) * (h : Amb ι R)).1 (e t) t =
      (g : Amb ι R).1 (e t) t * (h : Amb ι R).1 (e t) t
    rw [mul_fst, low_diag (upper_low g.2.1) (upper_low h.2.1 t), mul_comm]

section Row

variable {P : Subgroup Rˣ} {T : Finset ι} {t : ι}

/-- The matrix of a member of `rowSub`. -/
def mat (g : (rowSub P T t : Subgroup (Tri P T : Subgroup (Amb ι R)))) : Amb ι R := g.1.1

lemma mat_mul (g h : (rowSub P T t : Subgroup (Tri P T : Subgroup (Amb ι R)))) (v : ι →₀ R) :
    (mat (g * h)).1 v = (mat g).1 ((mat h).1 v) := rfl

/-- Members of `rowSub` are equal if they are equal as matrices. -/
lemma row_ext {g h : (rowSub P T t : Subgroup (Tri P T : Subgroup (Amb ι R)))}
    (H : ∀ x, (mat g).1 (e x) = (mat h).1 (e x)) : g = h :=
  Subtype.ext (Subtype.ext (pres_ext g.1.2.1.1 h.1.2.1.1 H))

/-- A member of `rowSub` from its row. -/
noncomputable def mkRow (ht : t ∈ T) (hmin : ∀ x ∈ T, t ≤ x) (a : ι →₀ R)
    (haT : ∀ x, x ∉ T → a x = 0) (c : Rˣ) (hc : c ∈ P) (h : 1 + pair a (e t) = (c : R)) :
    (rowSub P T t : Subgroup (Tri P T : Subgroup (Amb ι R))) :=
  ⟨⟨one a (e t) c h, row_mem ht hmin haT hc h⟩, fun v => ⟨_, one_fst a (e t) c h v⟩⟩

lemma mkRow_fst (ht : t ∈ T) (hmin : ∀ x ∈ T, t ≤ x) (a : ι →₀ R)
    (haT : ∀ x, x ∉ T → a x = 0) (c : Rˣ) (hc : c ∈ P) (h : 1 + pair a (e t) = (c : R))
    (v : ι →₀ R) : (mat (mkRow ht hmin a haT c hc h)).1 v = v + pair a v • e t :=
  rfl

lemma rowVec_self (a : {x // x ∈ T.erase t} → R) : rowVec a t = 0 :=
  rowVec_notMem a (Finset.notMem_erase t T)

lemma rowVec_out (a : {x // x ∈ T.erase t} → R) (x : ι) (hx : x ∉ T) : rowVec a x = 0 :=
  rowVec_notMem a fun h => hx (Finset.mem_of_mem_erase h)

lemma rowVec_unit (a : {x // x ∈ T.erase t} → R) :
    1 + pair (rowVec a) (e t) = ((1 : Rˣ) : R) := by
  rw [pair_e_right, rowVec_self a, add_zero, Units.val_one]

/-- The row `a`, with diagonal entry `1`. -/
noncomputable def rowFun (ht : t ∈ T) (hmin : ∀ x ∈ T, t ≤ x) (a : {x // x ∈ T.erase t} → R) :
    (rowSub P T t : Subgroup (Tri P T : Subgroup (Amb ι R))) :=
  mkRow ht hmin (rowVec a) (rowVec_out a) 1 P.one_mem (rowVec_unit a)

lemma rowFun_fst (ht : t ∈ T) (hmin : ∀ x ∈ T, t ≤ x) (a : {x // x ∈ T.erase t} → R)
    (v : ι →₀ R) : (mat (rowFun (P := P) ht hmin a)).1 v = v + pair (rowVec a) v • e t := rfl

lemma rowFun_add (ht : t ∈ T) (hmin : ∀ x ∈ T, t ≤ x) (a b : {x // x ∈ T.erase t} → R) :
    rowFun (P := P) ht hmin (a + b) = rowFun ht hmin a * rowFun ht hmin b := by
  refine row_ext fun x => ?_
  have h1 : pair (rowVec a) ((e x : ι →₀ R) + pair (rowVec b) (e x) • e t) =
      pair (rowVec a) (e x) := by
    rw [pair_add_right, pair_smul_right, pair_e_right t (rowVec a), rowVec_self a, mul_zero,
      add_zero]
  rw [mat_mul, rowFun_fst, rowFun_fst, rowFun_fst, h1, rowVec_add, pair_add_left, add_smul,
    add_assoc, add_comm (pair (rowVec a) (e x) • (e t : ι →₀ R))]

/-- The rows with diagonal entry `1`, as a homomorphism. -/
noncomputable def rowHom (ht : t ∈ T) (hmin : ∀ x ∈ T, t ≤ x) :
    Multiplicative ({x // x ∈ T.erase t} → R) →*
      (rowSub P T t : Subgroup (Tri P T : Subgroup (Amb ι R))) :=
  MonoidHom.mk' (fun a => rowFun ht hmin (Multiplicative.toAdd a))
    fun a b => rowFun_add ht hmin (Multiplicative.toAdd a) (Multiplicative.toAdd b)

lemma rowHom_ofAdd (ht : t ∈ T) (hmin : ∀ x ∈ T, t ≤ x) (a : {x // x ∈ T.erase t} → R) :
    rowHom (P := P) ht hmin (Multiplicative.ofAdd a) = rowFun ht hmin a := rfl

/-- The entry of a row. -/
lemma rowFun_entry (ht : t ∈ T) (hmin : ∀ x ∈ T, t ≤ x) (a : {x // x ∈ T.erase t} → R)
    (x : {x // x ∈ T.erase t}) : (mat (rowFun (P := P) ht hmin a)).1 (e x.1) t = a x := by
  rw [rowFun_fst, pair_e_right, rowVec_of_mem a x.2, Finsupp.add_apply, Finsupp.smul_apply,
    e_same, e_ne (Finset.ne_of_mem_erase x.2), zero_add, smul_eq_mul, mul_one]

/-- A member of `rowSub` with diagonal entry `1` is a row. -/
lemma exists_row (ht : t ∈ T) (hmin : ∀ x ∈ T, t ≤ x)
    (g : (rowSub P T t : Subgroup (Tri P T : Subgroup (Amb ι R))))
    (hg : (mat g).1 (e t) t = 1) :
    ∃ a : {x // x ∈ T.erase t} → R, g = rowFun ht hmin a := by
  refine ⟨fun x => (mat g).1 (e x.1) t, row_ext fun x => ?_⟩
  rw [rowFun_fst, pair_e_right]
  obtain ⟨b, hb⟩ : ∃ b : R, (mat g).1 (e x) = (e x : ι →₀ R) + b • e t := g.2 (e x)
  by_cases hx : x ∈ T.erase t
  · have h1 : rowVec (fun x : {x // x ∈ T.erase t} => (mat g).1 (e x.1) t) x =
        (mat g).1 (e x) t := rowVec_of_mem _ hx
    have h2 : (mat g).1 (e x) t = b := by
      rw [hb, Finsupp.add_apply, Finsupp.smul_apply, e_same, e_ne (Finset.ne_of_mem_erase hx),
        zero_add, smul_eq_mul, mul_one]
    rw [h1, h2, hb]
  · rw [rowVec_notMem _ hx, zero_smul, add_zero]
    by_cases hxt : x = t
    · have h2 : b = 0 := by
        rw [hxt] at hb
        rw [hb, Finsupp.add_apply, Finsupp.smul_apply, e_same, smul_eq_mul, mul_one,
          add_eq_left] at hg
        exact hg
      rw [hb, h2, zero_smul, add_zero]
    · exact (g.1.2.2 x fun h => hx (Finset.mem_erase.2 ⟨hxt, h⟩)).1

end Row

/-- **One row over `ℤ[1/p]`.** -/
theorem rowSub_fp [CharZero R] (p : ℕ) (π : Rˣ) (hπ : (π : R) = p)
    (hinj : ∀ m : ℤ, π ^ m = 1 → m = 0)
    (hp : ∀ r : R, ∃ (i : ℕ) (z : ℤ), (p : R) ^ i * r = z)
    (T : Finset ι) (t : ι) (ht : t ∈ T) (hmin : ∀ x ∈ T, t ≤ x) (n : ℕ) :
    GroupFP n (rowSub (Pow π) T t : Subgroup (Tri (Pow π) T : Subgroup (Amb ι R))) := by
  have hz : Function.Injective (zpowersHom Rˣ π) := by
    rw [injective_iff_map_eq_one]
    intro m hm
    have h : Multiplicative.toAdd m = 0 := hinj (Multiplicative.toAdd m) hm
    exact Multiplicative.toAdd.injective (h.trans toAdd_one.symm)
  -- the exponent of the diagonal entry
  let δ : (rowSub (Pow π) T t : Subgroup (Tri (Pow π) T : Subgroup (Amb ι R))) →* Rˣ :=
    MonoidHom.toHomUnits (MonoidHom.comp (diagHom (Pow π) T t) (Subgroup.subtype _))
  have hδ : ∀ g, ((δ g : Rˣ) : R) = (mat g).1 (e t) t := fun g => rfl
  have hδP : ∀ g, δ g ∈ (zpowersHom Rˣ π).range := by
    intro g
    obtain ⟨c, hc, h1, _⟩ := upper_diag g.1.2.1 t
    have h2 : δ g = c := Units.ext ((hδ g).trans h1)
    rw [h2]
    exact hc
  let χ : (rowSub (Pow π) T t : Subgroup (Tri (Pow π) T : Subgroup (Amb ι R))) →*
      Multiplicative ℤ :=
    MonoidHom.comp (MonoidHom.ofInjective hz).symm.toMonoidHom
      (δ.codRestrict (zpowersHom Rˣ π).range hδP)
  have hχ : ∀ g (m : ℤ), δ g = π ^ m → χ g = Multiplicative.ofAdd m := by
    intro g m hm
    change (MonoidHom.ofInjective hz).symm ⟨δ g, hδP g⟩ = Multiplicative.ofAdd m
    rw [MulEquiv.symm_apply_eq]
    exact Subtype.ext hm
  -- the diagonal matrix with entry `p`
  have hne : ∀ x, x ∉ T → t ≠ x := fun x hx h => hx (h ▸ ht)
  have hs1 : 1 + pair (((p : R) - 1) • e t) (e t) = (π : R) := by
    rw [pair_e_right, Finsupp.smul_apply, e_same, smul_eq_mul, hπ]
    ring
  have hs2 : ∀ x, x ∉ T → (((p : R) - 1) • e t : ι →₀ R) x = 0 := by
    intro x hx
    rw [Finsupp.smul_apply, e_ne (hne x hx), smul_zero]
  obtain ⟨s, hsv⟩ : ∃ s : (rowSub (Pow π) T t : Subgroup (Tri (Pow π) T : Subgroup (Amb ι R))),
      ∀ v, (mat s).1 v = v + (((p : R) - 1) * v t) • e t := by
    refine ⟨mkRow ht hmin (((p : R) - 1) • e t) hs2 π (mem_pow_iff.2 ⟨1, zpow_one π⟩) hs1,
      fun v => ?_⟩
    rw [mkRow_fst, pair_smul_left, pair_e_left]
  have hδs : δ s = π := by
    refine Units.ext ((hδ s).trans ?_)
    rw [hsv, Finsupp.add_apply, Finsupp.smul_apply, e_same, smul_eq_mul, hπ]
    ring
  refine GroupFP.row p (rowHom ht hmin) ?_ s ?_ χ ?_ ?_ ?_ hp n
  · -- a row is determined by its matrix
    intro a b hab
    have hab' : rowFun (P := Pow π) ht hmin (Multiplicative.toAdd a) =
        rowFun ht hmin (Multiplicative.toAdd b) := hab
    apply Multiplicative.toAdd.injective
    funext x
    rw [← rowFun_entry (P := Pow π) ht hmin (Multiplicative.toAdd a) x, hab', rowFun_entry]
  · -- `s` multiplies rows by `p`
    intro a
    rw [mul_inv_eq_iff_eq_mul, rowHom_ofAdd, rowHom_ofAdd]
    refine row_ext fun x => ?_
    have h1 : pair (rowVec fun x => (p : R) * a x)
        ((e x : ι →₀ R) + (((p : R) - 1) * (e x : ι →₀ R) t) • e t) =
          p * pair (rowVec a) (e x) := by
      rw [rowVec_smul (p : R) a, pair_smul_left, pair_add_right, pair_smul_right,
        pair_e_right t (rowVec a), rowVec_self a, mul_zero, add_zero]
    have h2 : (e x + pair (rowVec a) (e x) • e t : ι →₀ R) t =
        (e x : ι →₀ R) t + pair (rowVec a) (e x) := by
      rw [Finsupp.add_apply, Finsupp.smul_apply, e_same, smul_eq_mul, mul_one]
    rw [mat_mul, mat_mul, rowFun_fst ht hmin a, hsv, hsv (e x), rowFun_fst, h1, h2, add_assoc,
      add_assoc, ← add_smul, ← add_smul]
    refine congrArg (fun r : R => (e x + r • e t : ι →₀ R)) ?_
    ring
  · intro a
    refine (hχ (rowHom ht hmin a) 0 (Units.ext ((hδ _).trans ?_))).trans ofAdd_zero
    change (mat (rowFun (P := Pow π) ht hmin (Multiplicative.toAdd a))).1 (e t) t = _
    rw [rowFun_fst, pair_e_right, rowVec_self (Multiplicative.toAdd a), zero_smul, add_zero,
      e_same, zpow_zero, Units.val_one]
  · exact hχ s 1 (by rw [hδs, zpow_one])
  · intro g
    obtain ⟨m, hm⟩ := (mem_pow_iff (π := π)).1 (hδP g)
    have h1 : δ (g * (s ^ m)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_zpow, hδs, hm, mul_inv_cancel]
    obtain ⟨a, ha⟩ := exists_row ht hmin (g * (s ^ m)⁻¹) (by rw [← hδ, h1, Units.val_one])
    exact ⟨m, a, by rw [rowHom_ofAdd, ← ha, inv_mul_cancel_right]⟩

/-- **The triangular groups over `ℤ[1/p]` are of type `FP_n` for all `n`.** -/
theorem tri_fp [CharZero R] (p : ℕ) (π : Rˣ) (hπ : (π : R) = p)
    (hinj : ∀ m : ℤ, π ^ m = 1 → m = 0)
    (hp : ∀ r : R, ∃ (i : ℕ) (z : ℤ), (p : R) ^ i * r = z) (T : Finset ι) (n : ℕ) :
    GroupFP n (Tri (Pow π) T : Subgroup (Amb ι R)) :=
  tri_fp_of_row (fun T t ht hmin n => rowSub_fp p π hπ hinj hp T t ht hmin n) T n

end BieriCentre
