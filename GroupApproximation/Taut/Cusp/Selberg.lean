import GroupApproximation.Algebra.MalcevLinear
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.FiniteType

/-!
# Selberg's lemma

Every finitely generated subgroup of `GL_d (F)`, `F` a field of characteristic 0, has a normal
subgroup of finite index in which only 1 has finite order (`exists_normal_finiteIndex`). This is a
theorem of A. Selberg (*On discontinuous groups in higher-dimensional symmetric spaces*, 1960).

The entries of the matrices lie in a finitely generated domain `R`. Take a homomorphism of `R` to a
finite field and let `1 + M` be a matrix that it sends to 1. If `(1 + M) ^ l = 1`, and `l` is not 0
in the field, then `M = 0` (`eq_zero_of_pow_eq_one`): from `l M = - M² S` it follows that the
entries of `M` lie in every power of the kernel, and by W. Krull's theorem they are 0. So a matrix
of prime order `l` in the kernel shows that `l` is the characteristic of the field. Two fields with
different characteristics leave no matrix of finite order other than 1.

There is an earlier proof of Selberg's lemma in Lean in the library facebookresearch/atlas-lean.
This file was written without use of it.
-/

set_option autoImplicit false

open Matrix

universe u

namespace GroupApproximation.Selberg

/-! ### Matrices with entries in an ideal -/

section Entries

variable {R : Type*} [CommRing R] {d : ℕ}

/-- All entries of the matrix lie in the ideal. -/
def EntriesIn (J : Ideal R) (A : Matrix (Fin d) (Fin d) R) : Prop := ∀ i j, A i j ∈ J

theorem EntriesIn.mul {J K : Ideal R} {A B : Matrix (Fin d) (Fin d) R} (hA : EntriesIn J A)
    (hB : EntriesIn K B) : EntriesIn (J * K) (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (hA i k) (hB k j)

theorem EntriesIn.mul_right {J : Ideal R} {A : Matrix (Fin d) (Fin d) R} (hA : EntriesIn J A)
    (B : Matrix (Fin d) (Fin d) R) : EntriesIn J (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ J (hA i k)

/-- The first two terms of the binomial formula. -/
theorem exists_one_add_pow (M : Matrix (Fin d) (Fin d) R) (n : ℕ) :
    ∃ S, (1 + M) ^ n = 1 + (n : R) • M + M * M * S := by
  induction n with
  | zero => exact ⟨0, by rw [pow_zero, Nat.cast_zero, zero_smul, mul_zero, add_zero, add_zero]⟩
  | succ n ih =>
    obtain ⟨S, hS⟩ := ih
    refine ⟨S + (n : R) • 1 + S * M, ?_⟩
    have h1 : (1 + (n : R) • M + M * M * S) * M = M + (n : R) • (M * M) + M * M * S * M := by
      rw [add_mul, add_mul, one_mul, smul_mul_assoc]
    have h2 : M * M * (S + (n : R) • 1 + S * M) =
        M * M * S + (n : R) • (M * M) + M * M * S * M := by
      rw [mul_add, mul_add, mul_smul_comm, mul_one, ← mul_assoc]
    rw [pow_succ, hS, mul_add, mul_one, h1, h2, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    abel

end Entries

/-! ### One residue field -/

section Residue

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] {k : Type*} [Field k]
  [Finite k] {d : ℕ}

/-- **A matrix `1 + M` with `(1 + M) ^ l = 1` that is 1 in a residue field is 1**, if `l` is not 0
in this field. -/
theorem eq_zero_of_pow_eq_one (f : R →+* k) {M : Matrix (Fin d) (Fin d) R}
    (hM : ∀ i j, f (M i j) = 0) {l : ℕ} (hl : (l : k) ≠ 0) (h : (1 + M) ^ l = 1) : M = 0 := by
  obtain ⟨I, hI⟩ : ∃ I, I = RingHom.ker f := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (l : k) ^ (n + 1) = 1 := by
    haveI := Fintype.ofFinite k
    have h1 : 1 < Fintype.card k := Fintype.one_lt_card
    have h2 : Fintype.card k - 2 + 1 = Fintype.card k - 1 := by omega
    refine ⟨Fintype.card k - 2, ?_⟩
    rw [h2]
    exact FiniteField.pow_card_sub_one_eq_one _ hl
  obtain ⟨S, hS⟩ := exists_one_add_pow M l
  have h2 : (l : R) • M = -(M * M * S) := by
    rw [h, add_assoc] at hS
    exact eq_neg_of_add_eq_zero_left (left_eq_add.1 hS)
  -- the entries lie in all powers of the kernel
  have key : ∀ e : ℕ, EntriesIn (I ^ (e + 1)) M := by
    intro e
    induction e with
    | zero =>
      intro i j
      rw [zero_add, pow_one, hI, RingHom.mem_ker]
      exact hM i j
    | succ e ih =>
      intro i j
      have h3 : (l : R) * M i j ∈ I ^ (e + 1 + 1) := by
        have h4 : (l : R) * M i j = -(M * M * S) i j := congrFun (congrFun h2 i) j
        have h5 := (ih.mul ih).mul_right S i j
        rw [← pow_add] at h5
        rw [h4]
        exact neg_mem (Ideal.pow_le_pow_right (by omega) h5)
      have h6 : (l : R) ^ (n + 1) * M i j ∈ I ^ (e + 1 + 1) := by
        rw [pow_succ (l : R), mul_assoc]
        exact Ideal.mul_mem_left _ _ h3
      have h7 : ((l : R) ^ (n + 1) - 1) * M i j ∈ I ^ (e + 1 + 1) := by
        rw [pow_succ' I]
        refine Ideal.mul_mem_mul ?_ (ih i j)
        rw [hI, RingHom.mem_ker, map_sub, map_pow, map_natCast, hn, map_one, sub_self]
      have h8 : (l : R) ^ (n + 1) * M i j - ((l : R) ^ (n + 1) - 1) * M i j = M i j := by ring
      have h9 := sub_mem h6 h7
      rwa [h8] at h9
  have hne : I ≠ ⊤ := by
    rw [hI]
    exact RingHom.ker_ne_top f
  have h9 : ⨅ e : ℕ, I ^ e = ⊥ := Ideal.iInf_pow_eq_bot_of_isDomain I hne
  ext i j
  have h10 : M i j ∈ ⨅ e : ℕ, I ^ e := Ideal.mem_iInf.2 fun e =>
    Ideal.pow_le_pow_right (Nat.le_succ e) (key e i j)
  rw [h9] at h10
  exact Ideal.mem_bot.1 h10

theorem eq_one_of_pow_eq_one (f : R →+* k) {g : GeneralLinearGroup (Fin d) R}
    (hg : GeneralLinearGroup.map f g = 1) {l : ℕ} (hl : (l : k) ≠ 0) (h : g ^ l = 1) : g = 1 := by
  have h1 : ∀ i j, f ((g.val - 1) i j) = 0 := fun i j => by
    have h2 : f (g.val i j) = (1 : Matrix (Fin d) (Fin d) k) i j :=
      congrArg (fun u : GeneralLinearGroup (Fin d) k => u.val i j) hg
    have h3 : f ((1 : Matrix (Fin d) (Fin d) R) i j) = (1 : Matrix (Fin d) (Fin d) k) i j := by
      rw [Matrix.one_apply, Matrix.one_apply]
      by_cases hij : i = j
      · rw [if_pos hij, if_pos hij, map_one]
      · rw [if_neg hij, if_neg hij, map_zero]
    rw [Matrix.sub_apply, map_sub, h2, h3, sub_self]
  have h4 : (1 + (g.val - 1)) ^ l = 1 := by
    rw [add_sub_cancel]
    exact (Units.val_pow_eq_pow_val g l).symm.trans (congrArg Units.val h)
  exact Units.ext (sub_eq_zero.1 (eq_zero_of_pow_eq_one f h1 hl h4))

end Residue

/-! ### Two residue fields -/

/-- The group `GL_d (R)` over a finitely generated domain of characteristic 0 has a homomorphism to
a finite group with no element of finite order in the kernel, apart from 1. -/
theorem exists_finite_hom (R : Type u) [CommRing R] [IsDomain R] [CharZero R]
    [Algebra.FiniteType ℤ R] (d : ℕ) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q) (φ : GeneralLinearGroup (Fin d) R →* Q),
      ∀ g, φ g = 1 → IsOfFinOrder g → g = 1 := by
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  obtain ⟨k₁, i₁, i₂, f₁, -⟩ := exists_finite_field_hom_of_ne_zero R (one_ne_zero : (1 : R) ≠ 0)
  letI := i₁
  haveI := i₂
  have hp : (ringChar k₁).Prime := CharP.char_is_prime k₁ (ringChar k₁)
  have hp0 : ((ringChar k₁ : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨k₂, j₁, j₂, f₂, hf⟩ := exists_finite_field_hom_of_ne_zero R hp0
  letI := j₁
  haveI := j₂
  refine ⟨GeneralLinearGroup (Fin d) k₁ × GeneralLinearGroup (Fin d) k₂, inferInstance,
    inferInstance, (GeneralLinearGroup.map f₁).prod (GeneralLinearGroup.map f₂), fun g hg ho => ?_⟩
  have h1 : GeneralLinearGroup.map f₁ g = 1 := congrArg Prod.fst hg
  have h2 : GeneralLinearGroup.map f₂ g = 1 := congrArg Prod.snd hg
  by_contra hne
  -- a power of `g` has prime order
  obtain ⟨l, hl, c, hc⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 hne)
  have hpow : (g ^ c) ^ l = 1 := by
    rw [← pow_mul, mul_comm, ← hc]
    exact pow_orderOf_eq_one g
  have hne' : g ^ c ≠ 1 := fun h => by
    have h3 : 0 < l * c := by
      rw [← hc]
      exact ho.orderOf_pos
    have h4 : 0 < c := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at h3
      exact lt_irrefl 0 h3
    have h5 := Nat.le_of_dvd h4 (orderOf_dvd_of_pow_eq_one h)
    have h6 := Nat.mul_le_mul_right c hl.two_le
    rw [hc] at h5
    linarith
  have k1 : GeneralLinearGroup.map f₁ (g ^ c) = 1 := by rw [map_pow, h1, one_pow]
  have k2 : GeneralLinearGroup.map f₂ (g ^ c) = 1 := by rw [map_pow, h2, one_pow]
  have h7 : (l : k₁) = 0 := by_contra fun h => hne' (eq_one_of_pow_eq_one f₁ k1 h hpow)
  have h8 : (l : k₂) = 0 := by_contra fun h => hne' (eq_one_of_pow_eq_one f₂ k2 h hpow)
  have h9 : ringChar k₁ = l := (Nat.prime_dvd_prime_iff_eq hp hl).1 (ringChar.dvd h7)
  exact hf (by rw [map_natCast, h9, h8])

/-! ### Finitely generated groups -/

/-- The entries of the matrices of a finitely generated group, and those of their inverses, lie in a
finitely generated ring. -/
theorem exists_subring {F : Type u} [Field F] {d : ℕ} (H : Subgroup (GeneralLinearGroup (Fin d) F))
    (hfg : H.FG) :
    ∃ R : Subring F, Algebra.FiniteType ℤ R ∧ H ≤ MalcevLinear.entriesSubgroup (d := d) R := by
  obtain ⟨T, hT⟩ := hfg
  obtain ⟨E, hE⟩ : ∃ E : Set F, E = ⋃ s ∈ (T : Set (GeneralLinearGroup (Fin d) F)),
      ((Set.range fun p : Fin d × Fin d => s.val p.1 p.2) ∪
        Set.range fun p : Fin d × Fin d => s.inv p.1 p.2) := ⟨_, rfl⟩
  have hEf : E.Finite := by
    rw [hE]
    exact T.finite_toSet.biUnion fun s _ => (Set.finite_range _).union (Set.finite_range _)
  refine ⟨Subring.closure E, ?_, ?_⟩
  · haveI : Algebra.FiniteType ℤ (Algebra.adjoin ℤ E) := Algebra.FiniteType.adjoin_of_finite hEf
    exact Algebra.FiniteType.of_surjective (Subring.closureEquivAdjoinInt E).symm.toAlgHom
      (Subring.closureEquivAdjoinInt E).symm.surjective
  · rw [← hT, Subgroup.closure_le]
    intro s hs
    refine ⟨fun i j => Subring.subset_closure ?_, fun i j => Subring.subset_closure ?_⟩
    · rw [hE]
      exact Set.mem_biUnion hs (Or.inl ⟨(i, j), rfl⟩)
    · rw [hE]
      exact Set.mem_biUnion hs (Or.inr ⟨(i, j), rfl⟩)

/-- **Selberg's lemma.** A finitely generated group of matrices over a field of characteristic 0 has
a normal subgroup of finite index in which only 1 has finite order. -/
theorem exists_normal_finiteIndex {F : Type u} [Field F] [CharZero F] {d : ℕ}
    (H : Subgroup (GeneralLinearGroup (Fin d) F)) (hfg : H.FG) :
    ∃ N : Subgroup H, N.Normal ∧ N.FiniteIndex ∧ ∀ g ∈ N, IsOfFinOrder g → g = 1 := by
  obtain ⟨R, hR, hle⟩ := exists_subring H hfg
  haveI := hR
  haveI : CharZero R := ⟨fun a b h => Nat.cast_injective (R := F) (congrArg Subtype.val h)⟩
  obtain ⟨Q, i₁, i₂, φ, hφ⟩ := exists_finite_hom R d
  letI := i₁
  haveI := i₂
  obtain ⟨ψ, hψ⟩ : ∃ ψ : H →* GeneralLinearGroup (Fin d) R, Function.Injective ψ :=
    ⟨(MalcevLinear.toGLHom R).comp (Subgroup.inclusion hle), fun _ _ h =>
      Subgroup.inclusion_injective hle (MalcevLinear.toGLHom_injective R h)⟩
  refine ⟨(φ.comp ψ).ker, inferInstance, inferInstance, fun g hg ho => hψ ?_⟩
  rw [map_one]
  exact hφ (ψ g) (MonoidHom.mem_ker.1 hg) (ψ.isOfFinOrder ho)

/-- Selberg's lemma for a finitely generated group with an injective homomorphism to matrices. -/
theorem exists_normal_finiteIndex_of_injective {G : Type*} [Group G] [Group.FG G] {F : Type u}
    [Field F] [CharZero F] {d : ℕ} (ρ : G →* GeneralLinearGroup (Fin d) F)
    (hρ : Function.Injective ρ) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ g ∈ N, IsOfFinOrder g → g = 1 := by
  obtain ⟨N, h1, h2, h3⟩ := exists_normal_finiteIndex ρ.range
    ((Group.fg_iff_subgroup_fg ρ.range).1 inferInstance)
  have h4 : (N.comap ρ.rangeRestrict).index = N.index :=
    Subgroup.index_comap_of_surjective (H := N) ρ.rangeRestrict_surjective
  refine ⟨N.comap ρ.rangeRestrict, h1.comap _, ⟨h4.trans_ne h2.index_ne_zero⟩,
    fun g hg ho => hρ ?_⟩
  rw [map_one]
  exact congrArg Subtype.val (h3 (ρ.rangeRestrict g) hg (ρ.rangeRestrict.isOfFinOrder ho))

end GroupApproximation.Selberg
