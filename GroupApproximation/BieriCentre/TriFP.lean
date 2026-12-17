/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GroupApproximation.BieriCentre.FPGroup
import GroupApproximation.BieriCentre.Pairs
import Mathlib.LinearAlgebra.Pi

/-!
# Triangular groups are of type `FP_n` for all `n`, if this holds for one row

* `GroupFP.int_pow`: free abelian groups of finite rank.
* `GroupFP.row`: a group in which every element is a product of a row and a power of one element
  that multiplies all rows by `p`; it is an ascending HNN extension of a free abelian group.
* `tri_fp_of_row`: the groups `Tri P T`, by induction on `T`, if the matrices that differ from the
  identity only in the first row form a group of type `FP_n` for all `n`. They form a normal
  subgroup, and the quotient is `Tri P (T - min T)`.

The case of one row over `ℤ[1/p]`, and with it the theorem `tri_fp`, is in the file `RowFP`.
-/

set_option autoImplicit false

namespace BieriCentre

open Finsupp

/-- A form of `GroupFP.of_ascending` with a shorter condition on generators. -/
theorem GroupFP.of_ascending' {G : Type} [Group G] (A : Subgroup G) (t : G)
    (ht : ∀ a ∈ A, t * a * t⁻¹ ∈ A) (χ : G →* Multiplicative ℤ)
    (hA : ∀ a ∈ A, χ a = 1) (hχ : χ t = Multiplicative.ofAdd 1)
    (hgen : ∀ g : G, ∃ i j : ℕ, t ^ i * g * (t ^ j)⁻¹ ∈ A)
    (h : ∀ n, GroupFP n A) (n : ℕ) : GroupFP n G := by
  refine GroupFP.of_ascending A t ht χ hA hχ (fun g => ?_) h n
  obtain ⟨i, j, hij⟩ := hgen g
  refine ⟨i, j, _, hij, ?_⟩
  rw [inv_pow]
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

/-- Free abelian groups of finite rank. -/
theorem GroupFP.int_pow (m : ℕ) : ∀ n, GroupFP n (Multiplicative (Fin m → ℤ)) := by
  induction m with
  | zero =>
    intro n
    have : Subsingleton (Multiplicative (Fin 0 → ℤ)) :=
      ⟨fun a b => Multiplicative.toAdd.injective (Subsingleton.elim _ _)⟩
    exact GroupFP.of_subsingleton n
  | succ m ih =>
    let χ : Multiplicative (Fin (m + 1) → ℤ) →* Multiplicative ℤ :=
      AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin (m + 1) => ℤ) 0)
    let tl : (Fin (m + 1) → ℤ) →+ (Fin m → ℤ) :=
      { toFun := fun a i => a i.succ, map_zero' := rfl, map_add' := fun _ _ => rfl }
    let e : χ.ker →* Multiplicative (Fin m → ℤ) :=
      MonoidHom.comp (AddMonoidHom.toMultiplicative tl) χ.ker.subtype
    have he : Function.Bijective e := by
      constructor
      · intro a b hab
        apply Subtype.ext
        apply Multiplicative.toAdd.injective
        funext i
        have h0 : ∀ c : χ.ker,
            Multiplicative.toAdd (c : Multiplicative (Fin (m + 1) → ℤ)) 0 = 0 := by
          intro c
          have h := congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1 c.2)
          exact h
        have h1 := congrArg Multiplicative.toAdd hab
        refine Fin.cases ?_ (fun i => ?_) i
        · rw [h0 a, h0 b]
        · exact congrFun h1 i
      · intro b
        refine ⟨⟨Multiplicative.ofAdd
          (Fin.cons 0 (Multiplicative.toAdd b) : Fin (m + 1) → ℤ), ?_⟩, ?_⟩
        · rw [MonoidHom.mem_ker]
          rfl
        · rfl
    let t : Multiplicative (Fin (m + 1) → ℤ) := Multiplicative.ofAdd (Pi.single 0 1)
    have hχt : χ t = Multiplicative.ofAdd 1 := by
      change Multiplicative.ofAdd ((Pi.single 0 1 : Fin (m + 1) → ℤ) 0) = _
      rw [Pi.single_eq_same]
    refine GroupFP.of_ascending' χ.ker t (fun a ha => ?_) χ (fun a ha => MonoidHom.mem_ker.1 ha)
      hχt (fun g => ?_) (fun n => GroupFP.of_mulEquiv (MulEquiv.ofBijective e he) (ih n))
    · rwa [mul_inv_cancel_comm]
    · refine ⟨(-(Multiplicative.toAdd (χ g))).toNat, (Multiplicative.toAdd (χ g)).toNat, ?_⟩
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_pow, map_pow, hχt]
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_pow, toAdd_inv, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, mul_one]
      omega

/-- The same for any finite index set. -/
theorem GroupFP.int_pi (D : Type) [Fintype D] (n : ℕ) : GroupFP n (Multiplicative (D → ℤ)) :=
  GroupFP.of_mulEquiv (AddEquiv.toMultiplicative
    (LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFin D).symm).toAddEquiv)
    (GroupFP.int_pow (Fintype.card D) n)

/-- **One row.** A group in which every element is a product of a row `E a` with entries in `R` and
a power of an element `s` that multiplies all rows by `p`, where every element of `R` becomes an
integer after multiplication by a power of `p`. -/
theorem GroupFP.row {G : Type} [Group G] {D : Type} [Fintype D] {R : Type} [CommRing R]
    [CharZero R] (p : ℕ) (E : Multiplicative (D → R) →* G) (hE : Function.Injective E) (s : G)
    (hs : ∀ a : D → R, s * E (Multiplicative.ofAdd a) * s⁻¹ =
      E (Multiplicative.ofAdd fun x => (p : R) * a x))
    (χ : G →* Multiplicative ℤ) (hχE : ∀ a, χ (E a) = 1) (hχs : χ s = Multiplicative.ofAdd 1)
    (hgen : ∀ g, ∃ (k : ℤ) (a : D → R), g = E (Multiplicative.ofAdd a) * s ^ k)
    (hp : ∀ r : R, ∃ (i : ℕ) (z : ℤ), (p : R) ^ i * r = z) (n : ℕ) : GroupFP n G := by
  let co : (D → ℤ) →+ (D → R) :=
    { toFun := fun m x => (m x : R)
      map_zero' := by funext x; exact Int.cast_zero
      map_add' := fun m m' => by funext x; exact Int.cast_add _ _ }
  let ψ : Multiplicative (D → ℤ) →* G := E.comp (AddMonoidHom.toMultiplicative co)
  have hψ : ∀ m : D → ℤ, ψ (Multiplicative.ofAdd m) =
      E (Multiplicative.ofAdd fun x => (m x : R)) := fun m => rfl
  have hψ' : ∀ m, ψ m = E (Multiplicative.ofAdd fun x => ((Multiplicative.toAdd m x : ℤ) : R)) :=
    fun m => rfl
  have hψi : Function.Injective ψ := by
    intro a b hab
    rw [hψ', hψ'] at hab
    have h1 := congrArg Multiplicative.toAdd (hE hab)
    apply Multiplicative.toAdd.injective
    funext x
    have h2 : ((Multiplicative.toAdd a x : ℤ) : R) = ((Multiplicative.toAdd b x : ℤ) : R) :=
      congrFun h1 x
    exact Int.cast_injective h2
  -- conjugation by a power of `s`
  have hpow : ∀ (i : ℕ) (a : D → R), s ^ i * E (Multiplicative.ofAdd a) * (s ^ i)⁻¹ =
      E (Multiplicative.ofAdd fun x => (p : R) ^ i * a x) := by
    intro i
    induction i with
    | zero =>
      intro a
      simp only [pow_zero, one_mul, inv_one, mul_one]
    | succ i ih =>
      intro a
      have h1 : s ^ (i + 1) * E (Multiplicative.ofAdd a) * (s ^ (i + 1))⁻¹ =
          s * (s ^ i * E (Multiplicative.ofAdd a) * (s ^ i)⁻¹) * s⁻¹ := by
        simp only [pow_succ', mul_inv_rev, mul_assoc]
      rw [h1, ih, hs]
      refine congrArg (fun b : D → R => E (Multiplicative.ofAdd b)) (funext fun x => ?_)
      ring
  -- a common power of `p` for all entries of a row
  have hcom : ∀ a : D → R, ∃ i : ℕ, ∀ j, i ≤ j → ∃ m : D → ℤ, ∀ x, (p : R) ^ j * a x = m x := by
    intro a
    choose i z hz using fun x => hp (a x)
    refine ⟨∑ x, i x, fun j hj => ⟨fun x => (p : ℤ) ^ (j - i x) * z x, fun x => ?_⟩⟩
    change (p : R) ^ j * a x = (((p : ℤ) ^ (j - i x) * z x : ℤ) : R)
    have h1 : i x ≤ j :=
      (Finset.single_le_sum (fun y _ => Nat.zero_le (i y)) (Finset.mem_univ x)).trans hj
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← hz x, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel h1]
  refine GroupFP.of_ascending' ψ.range s ?_ χ ?_ hχs (fun g => ?_)
    (fun n => GroupFP.of_mulEquiv (MonoidHom.ofInjective hψi).symm (GroupFP.int_pi D n)) n
  · rintro _ ⟨m, rfl⟩
    refine ⟨Multiplicative.ofAdd fun x => (p : ℤ) * Multiplicative.toAdd m x, ?_⟩
    rw [hψ fun x => (p : ℤ) * Multiplicative.toAdd m x, hψ' m, hs]
    refine congrArg (fun b : D → R => E (Multiplicative.ofAdd b)) (funext fun x => ?_)
    rw [Int.cast_mul, Int.cast_natCast]
  · rintro _ ⟨m, rfl⟩
    rw [hψ' m]
    exact hχE _
  · obtain ⟨k, a, rfl⟩ := hgen g
    obtain ⟨i, hi⟩ := hcom a
    obtain ⟨m, hm⟩ := hi (i + (-k).toNat) (Nat.le_add_right _ _)
    refine ⟨i + (-k).toNat, (((i + (-k).toNat : ℕ) : ℤ) + k).toNat, Multiplicative.ofAdd m, ?_⟩
    have h1 : ((((((i + (-k).toNat : ℕ) : ℤ) + k).toNat : ℕ)) : ℤ) =
        ((i + (-k).toNat : ℕ) : ℤ) + k := by omega
    have h2 : s ^ (((i + (-k).toNat : ℕ) : ℤ) + k).toNat = s ^ (i + (-k).toNat) * s ^ k := by
      rw [← zpow_natCast, h1, zpow_add, zpow_natCast]
    have h3 : s ^ (i + (-k).toNat) * (E (Multiplicative.ofAdd a) * s ^ k) *
        (s ^ (i + (-k).toNat) * s ^ k)⁻¹ =
        s ^ (i + (-k).toNat) * E (Multiplicative.ofAdd a) * (s ^ (i + (-k).toNat))⁻¹ := by
      rw [mul_inv_rev]
      simp only [mul_assoc, mul_inv_cancel_left]
    rw [h2, h3, hpow, hψ]
    exact congrArg (fun b : D → R => E (Multiplicative.ofAdd b)) (funext fun x => (hm x).symm)

/-! ## The induction on `T` -/

section Induction

variable {ι R : Type} [LinearOrder ι] [CommRing R]

/-- Triangular matrices on the empty set. -/
lemma tri_empty {P : Subgroup Rˣ} : Subsingleton (Tri P (∅ : Finset ι) : Subgroup (Amb ι R)) := by
  refine ⟨fun a b => Subtype.ext (pres_ext a.2.1.1 b.2.1.1 fun x => ?_)⟩
  rw [(a.2.2 x (Finset.notMem_empty x)).1, (b.2.2 x (Finset.notMem_empty x)).1]

/-- The first basis vector is an eigenvector. -/
lemma tri_first {P : Subgroup Rˣ} {T : Finset ι} {t : ι} (hmin : ∀ x ∈ T, t ≤ x) {g : Amb ι R}
    (hg : g ∈ Tri P T) : ∃ c ∈ P, g.1 (e t) = ((c : Rˣ) : R) • e t ∧
      g.2 (e t) t = ((c⁻¹ : Rˣ) : R) := by
  obtain ⟨c, hc, h1, h2⟩ := upper_diag hg.1 t
  refine ⟨c, hc, Finsupp.ext fun s => ?_, h2⟩
  rw [Finsupp.smul_apply, smul_eq_mul]
  rcases lt_trichotomy s t with h | h | h
  · rw [fst_coord hg.1.1 (hg.2 s fun hs => not_lt.2 (hmin s hs) h).2, e_ne (ne_of_gt h), mul_zero]
  · subst h
    rw [h1, e_same, mul_one]
  · rw [upper_low hg.1 t s h, e_ne (ne_of_lt h), mul_zero]

/-- The matrices in `Tri P T` that differ from the identity only in the row `t`. -/
def rowSub (P : Subgroup Rˣ) (T : Finset ι) (t : ι) : Subgroup (Tri P T : Subgroup (Amb ι R)) where
  carrier := {g | ∀ v, ∃ a : R, (g : Amb ι R).1 v = v + a • e t}
  one_mem' := fun v => ⟨0, by rw [zero_smul, add_zero]; rfl⟩
  mul_mem' := by
    intro g h hg hh v
    obtain ⟨a, ha⟩ := hh v
    obtain ⟨b, hb⟩ := hg (v + a • e t)
    refine ⟨a + b, ?_⟩
    rw [Subgroup.coe_mul, mul_fst, ha, hb, add_smul, add_assoc]
  inv_mem' := by
    intro g hg v
    obtain ⟨a, ha⟩ := hg (((g : Amb ι R)⁻¹).1 v)
    refine ⟨-a, ?_⟩
    rw [fst_inv] at ha
    rw [Subgroup.coe_inv, neg_smul, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq ha.symm

lemma rowSub_normal {P : Subgroup Rˣ} {T : Finset ι} {t : ι} (hmin : ∀ x ∈ T, t ≤ x) :
    (rowSub P T t : Subgroup (Tri P T : Subgroup (Amb ι R))).Normal := by
  refine ⟨fun g hg h v => ?_⟩
  obtain ⟨a, ha⟩ := hg (((h : Amb ι R)⁻¹).1 v)
  obtain ⟨c, _, hc, _⟩ := tri_first hmin h.2
  refine ⟨a * c, ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_fst, mul_fst, ha, map_add,
    fst_inv, map_smul, hc, smul_smul]

/-- The row matrix with row `a` and diagonal entry `c`. -/
lemma row_mem {P : Subgroup Rˣ} {T : Finset ι} {t : ι} (ht : t ∈ T) (hmin : ∀ x ∈ T, t ≤ x)
    {a : ι →₀ R} (haT : ∀ x, x ∉ T → a x = 0) {c : Rˣ} (hc : c ∈ P)
    (h : 1 + pair a (e t) = (c : R)) : one a (e t) c h ∈ (Tri P T : Subgroup (Amb ι R)) := by
  refine ⟨one_mem_upper fun x => ?_, one_mem_fix fun x hx =>
    ⟨haT x hx, e_ne fun h => hx (h ▸ ht)⟩⟩
  rcases lt_trichotomy x t with h1 | h1 | h1
  · exact Or.inl (haT x fun hx => not_lt.2 (hmin x hx) h1)
  · subst h1
    refine Or.inr ⟨low_e x, c, hc, ?_⟩
    rw [e_same, mul_one, ← h, pair_e_right]
  · refine Or.inr ⟨fun s hs => low_e t s (h1.trans hs), 1, P.one_mem, ?_⟩
    rw [e_ne (ne_of_lt h1), mul_zero, add_zero, Units.val_one]

/-- Every triangular matrix is a row matrix times one without the row `t`. -/
lemma tri_split {P : Subgroup Rˣ} {T : Finset ι} {t : ι} (ht : t ∈ T) (hmin : ∀ x ∈ T, t ≤ x)
    (g : (Tri P T : Subgroup (Amb ι R))) : ∃ h ∈ (Tri P (T.erase t) : Subgroup (Amb ι R)),
      ∃ k ∈ (rowSub P T t : Subgroup (Tri P T : Subgroup (Amb ι R))),
        (g : Amb ι R) = (k : Amb ι R) * h := by
  obtain ⟨c, hc, h1, h2⟩ := tri_first hmin g.2
  have hcc : (c : R) * ((c⁻¹ : Rˣ) : R) = 1 := Units.mul_inv c
  have hd : 1 + pair ((c : R) • (e t - (g : Amb ι R).2 (e t))) (e t) = (c : R) := by
    rw [pair_e_right, Finsupp.smul_apply, Finsupp.sub_apply, h2, e_same, smul_eq_mul]
    linear_combination -hcc
  have hk := row_mem (P := P) ht hmin (a := (c : R) • (e t - (g : Amb ι R).2 (e t)))
    (fun x hx => by
      rw [Finsupp.smul_apply, Finsupp.sub_apply, snd_coord g.2.1.1 (g.2.2 x hx).1, sub_self,
        smul_zero]) hc hd
  have hk1 : (one _ _ c hd).1 (e t) = (g : Amb ι R).1 (e t) := by
    rw [one_fst, h1, pair_e_right, Finsupp.smul_apply, Finsupp.sub_apply, h2, e_same, smul_eq_mul]
    have h3 : (c : R) * (1 - ((c⁻¹ : Rˣ) : R)) = c - 1 := by linear_combination -hcc
    rw [h3, sub_smul, one_smul, add_sub_cancel]
  have hk2 : (one _ _ c hd).2 (e t) = (g : Amb ι R).2 (e t) := by
    rw [one_snd, pair_e_left, e_same, mul_one, smul_smul, Units.inv_mul, one_smul, sub_sub_cancel]
  obtain ⟨k, hkT, hkr, h3, h4⟩ : ∃ k ∈ (Tri P T : Subgroup (Amb ι R)),
      (∀ v, ∃ a : R, k.1 v = v + a • e t) ∧ k.1 (e t) = (g : Amb ι R).1 (e t) ∧
        k.2 (e t) = (g : Amb ι R).2 (e t) :=
    ⟨one _ _ c hd, hk, fun v => ⟨_, one_fst _ _ c hd v⟩, hk1, hk2⟩
  refine ⟨k⁻¹ * g, mem_tri_erase (Subgroup.mul_mem _ (Subgroup.inv_mem _ hkT) g.2) ?_ ?_,
    ⟨k, hkT⟩, hkr, (mul_inv_cancel_left k _).symm⟩
  · rw [mul_fst, ← h3, inv_fst]
  · rw [mul_snd, ← h4, inv_snd]

/-- The triangular groups, from the case of one row. -/
theorem tri_fp_of_row {P : Subgroup Rˣ}
    (hrow : ∀ (T : Finset ι) (t : ι), t ∈ T → (∀ x ∈ T, t ≤ x) →
      ∀ n, GroupFP n (rowSub P T t : Subgroup (Tri P T : Subgroup (Amb ι R))))
    (T : Finset ι) (n : ℕ) : GroupFP n (Tri P T : Subgroup (Amb ι R)) := by
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hne
    · have := tri_empty (ι := ι) (R := R) (P := P)
      exact GroupFP.of_subsingleton n
    · have ht : T.min' hne ∈ T := T.min'_mem hne
      have hmin : ∀ x ∈ T, T.min' hne ≤ x := fun x hx => T.min'_le x hx
      let K := (rowSub P T (T.min' hne) : Subgroup (Tri P T : Subgroup (Amb ι R)))
      have hN : K.Normal := rowSub_normal hmin
      let j : (Tri P (T.erase (T.min' hne)) : Subgroup (Amb ι R)) →*
          (Tri P T : Subgroup (Amb ι R)) :=
        Subgroup.inclusion (tri_mono (T.erase_subset _))
      have hbij : Function.Bijective ((QuotientGroup.mk' K).comp j) := by
        constructor
        · rw [injective_iff_map_eq_one]
          intro h hh
          have h1 : j h ∈ K := (QuotientGroup.eq_one_iff (j h)).1 hh
          refine Subtype.ext (pres_ext h.2.1.1 (Subgroup.one_mem _) fun x => ?_)
          obtain ⟨a, ha⟩ := h1 (e x)
          have h2 : (h : Amb ι R).1 (e x) = e x + a • e (T.min' hne) := ha
          have h3 := fst_coord h.2.1.1 (h.2.2 _ (Finset.notMem_erase (T.min' hne) T)).2 (e x)
          rw [h2, Finsupp.add_apply, Finsupp.smul_apply, e_same, smul_eq_mul, mul_one,
            add_eq_left] at h3
          rw [h2, h3, zero_smul, add_zero]
          rfl
        · intro y
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K y
          obtain ⟨h, hh, k, hk, hg⟩ := tri_split ht hmin g
          refine ⟨⟨h, hh⟩, ?_⟩
          have h1 : g = k * j ⟨h, hh⟩ := Subtype.ext hg
          have h2 : QuotientGroup.mk' K k = 1 := (QuotientGroup.eq_one_iff k).2 hk
          rw [h1, map_mul, h2, one_mul]
          rfl
      refine GroupFP.of_extension (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
        (fun m => ?_) (GroupFP.of_mulEquiv (MulEquiv.ofBijective _ hbij).symm
          (ih _ (Finset.erase_ssubset ht)))
      rw [QuotientGroup.ker_mk']
      exact hrow T _ ht hmin m

end Induction

end BieriCentre
