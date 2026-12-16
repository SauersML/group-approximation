/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.OfFn
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Tactic

/-!
# A linear group of exponential growth with polynomial sofic profile: proofs

This file proves the three theorems stated in `SoficProfile/Challenge.lean`. The
shared block repeats the definitions of that file byte for byte, because the
registry compares the two files constant by constant and the Challenge may
import only Mathlib.

## The proof

Every element of the group is a matrix `!![t^k, P; 0, 1]` with `k` an integer and
`P` a Laurent polynomial with integer coefficients (`IsForm`, `exists_form`). For
an element of the ball of radius `L`, `|k| ≤ L`, and `P` has exponents in
`[-L, L]` and coefficients of absolute value at most `L` (`Small`, `word_form`).

*Sofic profile.* Let `p` be a prime. The group acts on the pairs `(s, x)` with `s`
a unit of `ZMod p` and `x` in `ZMod p`: put `t = s` and apply the affine map to
`x` (`act`). A nontrivial element of the ball of radius `L < p` acts as the
identity on the fibre over `s` for at most `2 L` values of `s`, the roots of a
nonzero polynomial of degree at most `2 L` (`card_zeros_le`), and it fixes at most
one point of every other fibre (`card_fixed_le`). By Bertrand's postulate there is
a prime with `8 n² + 1 < p ≤ 16 n² + 2`, and it makes different elements of the
ball of radius `n` differ on more than `(1 - 1/n) (p - 1) p` points
(`exists_prime_action`).

*Growth.* The products of `m` factors, each of them `scale` or `shift * scale`,
are different for different choices (`word_injective`).

*LEF growth.* The same action embeds the ball into a finite group, and any such
group has at least as many elements as the ball (`growth_le_lefGrowth`).
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `SoficProfile/Challenge.lean` and `SoficProfile/Solution.lean`)

set_option autoImplicit false

namespace SoficProfile

section Definitions

variable {G : Type} [Group G]

/-- The ball `B_{G,S}(n)`: all products of at most `n` factors, each of which is
an element of `S` or the inverse of one. -/
def wordBall (S : Set G) (n : ℕ) : Set G :=
  {g | ∃ l : List G, l.length ≤ n ∧ (∀ s ∈ l, s ∈ S ∨ s⁻¹ ∈ S) ∧ l.prod = g}

/-- The growth function `β_{G,S}(n)`: the number of elements of the ball. -/
noncomputable def growth (S : Set G) (n : ℕ) : ℕ∞ :=
  (wordBall S n).encard

/-- The normalised Hamming distance on `Sym(k)`: the number of points at which
the two permutations differ, divided by `k`. -/
noncomputable def hammingDistance {k : ℕ} (σ τ : Equiv.Perm (Fin k)) : ℝ :=
  ((Finset.univ.filter fun i => σ i ≠ τ i).card : ℝ) / k

/-- An `(n, 1)`-approximation of `(G, S)` by `Sym(k)` (Definition 2.1 with the
family of Definition 3.1): `π` is multiplicative on the ball of radius `n` up to
distance less than `1/n`, and it sends different elements of the ball to
permutations at distance more than `1 - 1/n`. -/
def IsSoficApproximation (S : Set G) (n : ℕ) {k : ℕ} (π : G → Equiv.Perm (Fin k)) : Prop :=
  (∀ g ∈ wordBall S n, ∀ h ∈ wordBall S n, g * h ∈ wordBall S n →
    hammingDistance (π g * π h) (π (g * h)) < 1 / n) ∧
  (∀ g ∈ wordBall S n, ∀ h ∈ wordBall S n, g ≠ h →
    1 - 1 / n < hammingDistance (π g) (π h))

/-- `G` is sofic with respect to the finite generating set `S`: there is an
`(n, 1)`-approximation for every `n ≥ 1` (Definitions 2.1 and 3.1). -/
def IsSofic (S : Set G) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 0 < k ∧ ∃ π : G → Equiv.Perm (Fin k), IsSoficApproximation S n π

/-- The sofic profile `D^sof_{G,S}(n)`: the least `k ≥ 1` for which there is an
`(n, 1)`-approximation by `Sym(k)`, and `∞` if there is none (Definitions 2.2
and 3.1). -/
noncomputable def soficProfile (S : Set G) (n : ℕ) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : 0 < k ∧ ∃ π : G → Equiv.Perm (Fin k), IsSoficApproximation S n π), (k : ℕ∞)

/-- The relation `D₁ ≼ D₂` of Arzhantseva and Cherix: there is a constant `C`
with `D₁(n) ≤ C D₂(C n)` for every `n ≥ 1`. -/
def GrowthLE (D₁ D₂ : ℕ → ℕ∞) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → D₁ n ≤ C * D₂ (C * n)

/-- A local embedding of the set `F` into the group `Q`: a map that is injective
on `F` and multiplicative there (Bradford, Definition 2.1). -/
def IsLocalEmbedding {Q : Type} [Group Q] (F : Set G) (π : G → Q) : Prop :=
  (∀ g ∈ F, ∀ h ∈ F, π g = π h → g = h) ∧
  (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → π (g * h) = π g * π h)

/-- `G` is locally embeddable into finite groups (Bradford, Definition 2.1). -/
def IsLEF (G : Type) [Group G] : Prop :=
  ∀ F : Set G, F.Finite →
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (π : G → Q), IsLocalEmbedding F π

/-- The LEF growth `L_{G,S}(n)`: the least order of a finite group into which the
ball of radius `n` has a local embedding (Bradford, Definition 2.3). -/
noncomputable def lefGrowth (S : Set G) (n : ℕ) : ℕ∞ :=
  ⨅ (q : ℕ) (_ : ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (π : G → Q),
    Nat.card Q = q ∧ IsLocalEmbedding (wordBall S n) π), (q : ℕ∞)

/-- Bradford's relation `f₁ ≾ f₂` (Definition 2.5): there is a real `C > 0` with
`f₁(x) ≤ f₂(C x)` for all real `x > 0`, where a function on the positive integers
is extended to be constant on each interval `(n, n + 1]`, so that its value at
`x` is its value at `⌈x⌉`. -/
def RescaledLE (f₁ f₂ : ℕ → ℕ∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → f₁ ⌈x⌉₊ ≤ f₂ ⌈C * x⌉₊

end Definitions

/-- The matrix of `x ↦ t x`, an element of `GL₂(ℚ(t))`. -/
noncomputable def scale : GL (Fin 2) (RatFunc ℚ) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![RatFunc.X, 0; 0, 1]
    (by rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]; exact RatFunc.X_ne_zero)

/-- The matrix of `x ↦ x + 1`, an element of `GL₂(ℚ(t))`. -/
noncomputable def shift : GL (Fin 2) (RatFunc ℚ) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1]
    (by rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]; exact one_ne_zero)

/-- The linear group generated by the two matrices. -/
abbrev LinearGroup : Type :=
  Subgroup.closure ({scale, shift} : Set (GL (Fin 2) (RatFunc ℚ)))

/-- The two generators, as elements of the group that they generate. -/
def generators : Set LinearGroup :=
  Subtype.val ⁻¹' ({scale, shift} : Set (GL (Fin 2) (RatFunc ℚ)))

-- END SHARED BLOCK

open Polynomial (toLaurent)
open LaurentPolynomial (T)

/-! ### The ball of the word metric -/

section Balls

variable {G : Type} [Group G] {S : Set G}

theorem mem_wordBall {g : G} {n : ℕ} :
    g ∈ wordBall S n ↔
      ∃ l : List G, l.length ≤ n ∧ (∀ s ∈ l, s ∈ S ∨ s⁻¹ ∈ S) ∧ l.prod = g :=
  Iff.rfl

theorem one_mem_wordBall (n : ℕ) : (1 : G) ∈ wordBall S n :=
  mem_wordBall.2 ⟨[], Nat.zero_le n, by simp, by simp⟩

theorem mem_wordBall_one {s : G} (hs : s ∈ S) : s ∈ wordBall S 1 :=
  mem_wordBall.2 ⟨[s], by simp, by simp [hs], by simp⟩

theorem wordBall_mul {g h : G} {m n : ℕ} (hg : g ∈ wordBall S m) (hh : h ∈ wordBall S n) :
    g * h ∈ wordBall S (m + n) := by
  obtain ⟨l, hl, hlS, rfl⟩ := mem_wordBall.1 hg
  obtain ⟨l', hl', hlS', rfl⟩ := mem_wordBall.1 hh
  refine mem_wordBall.2 ⟨l ++ l', ?_, ?_, by simp⟩
  · rw [List.length_append]
    omega
  · intro s hs
    rcases List.mem_append.1 hs with h | h
    · exact hlS s h
    · exact hlS' s h

theorem wordBall_inv {g : G} {n : ℕ} (hg : g ∈ wordBall S n) : g⁻¹ ∈ wordBall S n := by
  obtain ⟨l, hl, hlS, rfl⟩ := mem_wordBall.1 hg
  refine mem_wordBall.2 ⟨(l.map fun x => x⁻¹).reverse, ?_, ?_, (List.prod_inv_reverse l).symm⟩
  · rw [List.length_reverse, List.length_map]
    exact hl
  · intro s hs
    rw [List.mem_reverse, List.mem_map] at hs
    obtain ⟨x, hx, rfl⟩ := hs
    rcases hlS x hx with h | h
    · right
      rw [inv_inv]
      exact h
    · exact Or.inl h

theorem wordBall_mono {g : G} {m n : ℕ} (hmn : m ≤ n) (hg : g ∈ wordBall S m) :
    g ∈ wordBall S n := by
  obtain ⟨l, hl, hlS, hg'⟩ := mem_wordBall.1 hg
  exact mem_wordBall.2 ⟨l, hl.trans hmn, hlS, hg'⟩

theorem exists_mem_wordBall (hS : Subgroup.closure S = ⊤) (g : G) : ∃ n, g ∈ wordBall S n := by
  have hg : g ∈ Subgroup.closure S := by
    rw [hS]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨1, mem_wordBall_one hx⟩
  | one => exact ⟨0, one_mem_wordBall 0⟩
  | mul x y hx hy h₁ h₂ =>
    obtain ⟨m, hm⟩ := h₁
    obtain ⟨n, hn⟩ := h₂
    exact ⟨m + n, wordBall_mul hm hn⟩
  | inv x hx h =>
    obtain ⟨n, hn⟩ := h
    exact ⟨n, wordBall_inv hn⟩

end Balls

/-! ### Bounds for the sofic profile and for the LEF growth -/

section Bounds

variable {G : Type} [Group G] {S : Set G}

theorem hammingDistance_self {k : ℕ} (σ : Equiv.Perm (Fin k)) : hammingDistance σ σ = 0 := by
  simp [hammingDistance]

theorem separation_aux {n A B N : ℕ} (hn : 1 ≤ n) (h₁ : A + B = N) (h₂ : n * A < N) :
    1 - 1 / (n : ℝ) < (B : ℝ) / (N : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt h₂
  have h₁' : (A : ℝ) + B = N := by exact_mod_cast h₁
  have h₂' : (n : ℝ) * A < N := by exact_mod_cast h₂
  have h₃ : (A : ℝ) < 1 / (n : ℝ) * N := by
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hn', mul_comm]
    exact h₂'
  rw [lt_div_iff₀ hN, sub_mul, one_mul]
  linarith

/-- A map into the permutations of a finite set `Ω` that is multiplicative on the
ball, and under which two different elements of the ball agree on fewer than
`|Ω| / n` points, gives an approximation by `Sym(|Ω|)`. -/
theorem exists_approximation {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n : ℕ} (hn : 1 ≤ n)
    (π : G → Equiv.Perm Ω)
    (hmul : ∀ g ∈ wordBall S n, ∀ h ∈ wordBall S n, g * h ∈ wordBall S n →
      π (g * h) = π g * π h)
    (hsep : ∀ g ∈ wordBall S n, ∀ h ∈ wordBall S n, g ≠ h →
      n * (Finset.univ.filter fun z => π g z = π h z).card < Fintype.card Ω) :
    ∃ ρ : G → Equiv.Perm (Fin (Fintype.card Ω)), IsSoficApproximation S n ρ := by
  obtain ⟨e⟩ : Nonempty (Ω ≃ Fin (Fintype.card Ω)) := ⟨Fintype.equivFin Ω⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun g => e.permCongr (π g), And.intro ?_ ?_⟩
  · intro g hg h hh hgh
    show hammingDistance (e.permCongr (π g) * e.permCongr (π h)) (e.permCongr (π (g * h)))
      < 1 / (n : ℝ)
    rw [hmul g hg h hh hgh, Equiv.permCongr_mul, hammingDistance_self]
    exact one_div_pos.2 hn'
  · intro g hg h hh hgh
    show 1 - 1 / (n : ℝ) < hammingDistance (e.permCongr (π g)) (e.permCongr (π h))
    have hcard : (Finset.univ.filter fun i => e.permCongr (π g) i ≠ e.permCongr (π h) i).card
        = (Finset.univ.filter fun z => ¬ (π g z = π h z)).card := by
      refine Finset.card_equiv e.symm ?_
      intro i
      simp [Equiv.permCongr_apply]
    have hsum : (Finset.univ.filter fun z => π g z = π h z).card
        + (Finset.univ.filter fun z => ¬ (π g z = π h z)).card = Fintype.card Ω := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
    have key := separation_aux hn hsum (hsep g hg h hh hgh)
    rw [← hcard] at key
    exact key

theorem soficProfile_le {n k : ℕ} (hk : 0 < k) {π : G → Equiv.Perm (Fin k)}
    (h : IsSoficApproximation S n π) : soficProfile S n ≤ (k : ℕ∞) := by
  unfold soficProfile
  exact iInf₂_le k ⟨hk, π, h⟩

/-- A finite group into which the ball embeds locally has at least as many elements
as the ball. -/
theorem growth_le_lefGrowth (n : ℕ) : growth S n ≤ lefGrowth S n := by
  unfold lefGrowth
  refine le_iInf₂ fun q hq => ?_
  obtain ⟨Q, iG, iF, π, rfl, hinj, -⟩ := hq
  have hinj' : Set.InjOn π (wordBall S n) := fun g hg h hh e => hinj g hg h hh e
  calc growth S n = (π '' wordBall S n).encard := hinj'.encard_image.symm
    _ ≤ (Set.univ : Set Q).encard := Set.encard_le_encard (Set.subset_univ _)
    _ = (Nat.card Q : ℕ∞) := by rw [Set.encard_univ, ENat.card_eq_coe_natCard]

/-- The sofic profile is at most the LEF growth: let the finite group act on itself
by left multiplication. -/
theorem soficProfile_le_lefGrowth {n : ℕ} (hn : 1 ≤ n) : soficProfile S n ≤ lefGrowth S n := by
  classical
  unfold lefGrowth
  refine le_iInf₂ fun q hq => ?_
  obtain ⟨Q, iG, iF, π, rfl, hinj, hmul⟩ := hq
  haveI : Fintype Q := Fintype.ofFinite Q
  have h₁ : ∀ g ∈ wordBall S n, ∀ h ∈ wordBall S n, g * h ∈ wordBall S n →
      Equiv.mulLeft (π (g * h)) = Equiv.mulLeft (π g) * Equiv.mulLeft (π h) := by
    intro g hg h hh hgh
    refine Equiv.ext fun z => ?_
    show π (g * h) * z = π g * (π h * z)
    rw [hmul g hg h hh hgh, mul_assoc]
  have h₂ : ∀ g ∈ wordBall S n, ∀ h ∈ wordBall S n, g ≠ h →
      n * (Finset.univ.filter fun z => Equiv.mulLeft (π g) z = Equiv.mulLeft (π h) z).card
        < Fintype.card Q := by
    intro g hg h hh hgh
    have hempty : (Finset.univ.filter fun z => Equiv.mulLeft (π g) z = Equiv.mulLeft (π h) z)
        = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun z _ hz => ?_
      have hz' : π g * z = π h * z := hz
      exact hgh (hinj g hg h hh (mul_right_cancel hz'))
    rw [hempty, Finset.card_empty, mul_zero]
    exact Fintype.card_pos
  obtain ⟨ρ, hρ⟩ := exists_approximation (S := S) hn (fun g => Equiv.mulLeft (π g)) h₁ h₂
  rw [Nat.card_eq_fintype_card]
  exact soficProfile_le Fintype.card_pos hρ

end Bounds

/-! ### Laurent polynomials inside the rational functions -/

/-- The inclusion of `ℤ[t, t⁻¹]` in `ℚ(t)`. -/
noncomputable def incl : LaurentPolynomial ℤ →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

theorem incl_T_one : incl (T 1) = RatFunc.X := by
  unfold incl
  rw [LaurentPolynomial.eval₂_T, zpow_one, Units.val_mk0]

theorem incl_toLaurent (q : Polynomial ℤ) :
    incl (toLaurent q)
      = algebraMap (Polynomial ℚ) (RatFunc ℚ) (q.map (Int.castRingHom ℚ)) := by
  have h : incl.comp (toLaurent : Polynomial ℤ →+* LaurentPolynomial ℤ)
      = (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp
        (Polynomial.mapRingHom (Int.castRingHom ℚ)) := by
    apply Polynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.toLaurent_X, incl_T_one,
        Polynomial.coe_mapRingHom, Polynomial.map_X, RatFunc.algebraMap_X]
  exact DFunLike.congr_fun h q

theorem T_neg_mul_T_mul (n : ℤ) (f : LaurentPolynomial ℤ) : T (-n) * (T n * f) = f := by
  rw [← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_mul]

theorem incl_injective : Function.Injective incl := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, q, hq⟩ := LaurentPolynomial.exists_T_pow f
  have h0 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (q.map (Int.castRingHom ℚ)) = 0 := by
    rw [← incl_toLaurent, hq, map_mul, hf, zero_mul]
  have h1 : q.map (Int.castRingHom ℚ) = 0 :=
    RatFunc.algebraMap_injective ℚ (h0.trans (map_zero _).symm)
  have h2 : q = 0 := (Polynomial.map_eq_zero_iff (RingHom.injective_int _)).1 h1
  rw [h2, map_zero] at hq
  have h3 := T_neg_mul_T_mul (n : ℤ) f
  rw [mul_comm (T (n : ℤ)) f, ← hq, mul_zero] at h3
  exact h3.symm

theorem T_injective {k l : ℤ} (h : (T k : LaurentPolynomial ℤ) = T l) : k = l := by
  have h' := congrArg LaurentPolynomial.degree h
  rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_T] at h'
  first
    | exact WithBot.coe_injective h'
    | exact_mod_cast h'

/-! ### The shape of the elements of the group -/

/-- `g` is the matrix of the affine map `x ↦ t^k x + P`. -/
def IsForm (g : GL (Fin 2) (RatFunc ℚ)) (k : ℤ) (P : LaurentPolynomial ℤ) : Prop :=
  (g : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) = !![incl (T k), incl P; 0, 1]

theorem matrix_congr {a b c d a' b' c' d' : RatFunc ℚ} (ha : a = a') (hb : b = b')
    (hc : c = c') (hd : d = d') : !![a, b; c, d] = !![a', b'; c', d'] := by
  rw [ha, hb, hc, hd]

theorem IsForm.one : IsForm 1 0 0 := by
  unfold IsForm
  rw [Units.val_one, Matrix.one_fin_two]
  exact matrix_congr (by rw [LaurentPolynomial.T_zero, map_one]) (by rw [map_zero]) rfl rfl

theorem IsForm.mul {g h : GL (Fin 2) (RatFunc ℚ)} {k l : ℤ} {P Q : LaurentPolynomial ℤ}
    (hg : IsForm g k P) (hh : IsForm h l Q) : IsForm (g * h) (k + l) (T k * Q + P) := by
  unfold IsForm at hg hh ⊢
  rw [Units.val_mul, hg, hh, Matrix.mul_fin_two]
  refine matrix_congr ?_ ?_ ?_ ?_
  · rw [LaurentPolynomial.T_add, map_mul, mul_zero, add_zero]
  · rw [map_add, map_mul, mul_one]
  · rw [zero_mul, mul_zero, add_zero]
  · rw [zero_mul, mul_one, zero_add]

theorem IsForm.inv {g : GL (Fin 2) (RatFunc ℚ)} {k : ℤ} {P : LaurentPolynomial ℤ}
    (hg : IsForm g k P) : IsForm g⁻¹ (-k) (-(T (-k) * P)) := by
  unfold IsForm at hg ⊢
  apply Units.inv_eq_of_mul_eq_one_right
  rw [hg, Matrix.mul_fin_two, Matrix.one_fin_two]
  refine matrix_congr ?_ ?_ ?_ ?_
  · rw [mul_zero, add_zero, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero, map_one]
  · rw [mul_one, ← map_mul, mul_neg, ← mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero, one_mul, map_neg, neg_add_cancel]
  · rw [zero_mul, mul_zero, add_zero]
  · rw [zero_mul, mul_one, zero_add]

theorem IsForm.unique {g : GL (Fin 2) (RatFunc ℚ)} {k l : ℤ} {P Q : LaurentPolynomial ℤ}
    (hg : IsForm g k P) (hh : IsForm g l Q) : k = l ∧ P = Q := by
  unfold IsForm at hg hh
  have h := hg.symm.trans hh
  have h00 : incl (T k) = incl (T l) := congrFun (congrFun h 0) 0
  have h01 : incl P = incl Q := congrFun (congrFun h 0) 1
  exact ⟨T_injective (incl_injective h00), incl_injective h01⟩

theorem scale_form : IsForm scale 1 0 := by
  have h : (scale : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) = !![RatFunc.X, 0; 0, 1] := rfl
  unfold IsForm
  rw [h, incl_T_one, map_zero]

theorem shift_form : IsForm shift 0 1 := by
  have h : (shift : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) = !![1, 1; 0, 1] := rfl
  unfold IsForm
  rw [h, LaurentPolynomial.T_zero, map_one]

theorem scale_inv_form : IsForm scale⁻¹ (-1) 0 := by
  have h := scale_form.inv
  rwa [mul_zero, neg_zero] at h

theorem shift_inv_form : IsForm shift⁻¹ 0 (-1) := by
  have h := shift_form.inv
  rwa [neg_zero, LaurentPolynomial.T_zero, mul_one] at h

theorem exists_form {g : GL (Fin 2) (RatFunc ℚ)}
    (hg : g ∈ Subgroup.closure ({scale, shift} : Set (GL (Fin 2) (RatFunc ℚ)))) :
    ∃ (k : ℤ) (P : LaurentPolynomial ℤ), IsForm g k P := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases Set.mem_insert_iff.1 hx with h | h
    · exact ⟨1, 0, by rw [h]; exact scale_form⟩
    · exact ⟨0, 1, by rw [Set.mem_singleton_iff.1 h]; exact shift_form⟩
  | one => exact ⟨0, 0, IsForm.one⟩
  | mul x y hx hy h₁ h₂ =>
    obtain ⟨k, P, hP⟩ := h₁
    obtain ⟨l, Q, hQ⟩ := h₂
    exact ⟨_, _, hP.mul hQ⟩
  | inv x hx h =>
    obtain ⟨k, P, hP⟩ := h
    exact ⟨_, _, hP.inv⟩

/-- The exponent `k` of an element `x ↦ t^k x + P` of the group. -/
noncomputable def expo (g : LinearGroup) : ℤ := (exists_form g.property).choose

/-- The translation part `P` of an element `x ↦ t^k x + P` of the group. -/
noncomputable def transl (g : LinearGroup) : LaurentPolynomial ℤ :=
  (exists_form g.property).choose_spec.choose

theorem form_spec (g : LinearGroup) :
    IsForm (g : GL (Fin 2) (RatFunc ℚ)) (expo g) (transl g) :=
  (exists_form g.property).choose_spec.choose_spec

theorem expo_transl_mul (g h : LinearGroup) :
    expo (g * h) = expo g + expo h ∧ transl (g * h) = T (expo g) * transl h + transl g := by
  have h₁ := form_spec (g * h)
  rw [Subgroup.coe_mul] at h₁
  exact h₁.unique ((form_spec g).mul (form_spec h))

theorem expo_transl_one : expo 1 = 0 ∧ transl 1 = 0 := by
  have h₁ := form_spec 1
  rw [Subgroup.coe_one] at h₁
  exact h₁.unique IsForm.one

/-! ### The action modulo a prime -/

section Action

variable (p : ℕ) [Fact p.Prime]

/-- Evaluation of a Laurent polynomial at the unit `s` of `ZMod p`. -/
noncomputable def ev (s : (ZMod p)ˣ) : LaurentPolynomial ℤ →+* ZMod p :=
  LaurentPolynomial.eval₂ (Int.castRingHom (ZMod p)) s

/-- The element `x ↦ t^k x + P` sends `(s, x)` to `(s, s^k x + P(s))`. -/
noncomputable def act (g : LinearGroup) (z : (ZMod p)ˣ × ZMod p) : (ZMod p)ˣ × ZMod p :=
  (z.1, ev p z.1 (T (expo g)) * z.2 + ev p z.1 (transl g))

theorem act_mul (g h : LinearGroup) (z : (ZMod p)ˣ × ZMod p) :
    act p (g * h) z = act p g (act p h z) := by
  refine Prod.ext rfl ?_
  show ev p z.1 (T (expo (g * h))) * z.2 + ev p z.1 (transl (g * h))
    = ev p z.1 (T (expo g)) * (ev p z.1 (T (expo h)) * z.2 + ev p z.1 (transl h))
      + ev p z.1 (transl g)
  rw [(expo_transl_mul g h).1, (expo_transl_mul g h).2, LaurentPolynomial.T_add]
  simp only [map_mul, map_add]
  ring

theorem act_one (z : (ZMod p)ˣ × ZMod p) : act p 1 z = z := by
  refine Prod.ext rfl ?_
  show ev p z.1 (T (expo 1)) * z.2 + ev p z.1 (transl 1) = z.2
  rw [expo_transl_one.1, expo_transl_one.2, LaurentPolynomial.T_zero, map_one, map_zero, one_mul,
    add_zero]

/-- The action as a permutation. -/
noncomputable def perm (g : LinearGroup) : Equiv.Perm ((ZMod p)ˣ × ZMod p) where
  toFun := act p g
  invFun := act p g⁻¹
  left_inv z := by rw [← act_mul, inv_mul_cancel, act_one]
  right_inv z := by rw [← act_mul, mul_inv_cancel, act_one]

theorem perm_mul (g h : LinearGroup) : perm p (g * h) = perm p g * perm p h :=
  Equiv.ext fun z => act_mul p g h z

end Action

/-! ### Laurent polynomials with small exponents and coefficients -/

/-- `P` has exponents in `[-L, L]` and coefficients of absolute value at most `L`,
written with the polynomial `T^L P`. -/
def Small (L : ℕ) (P : LaurentPolynomial ℤ) : Prop :=
  ∃ Q : Polynomial ℤ, Q.natDegree ≤ 2 * L ∧ (∀ i, |Q.coeff i| ≤ (L : ℤ)) ∧
    toLaurent Q = T (L : ℤ) * P

theorem small_zero : Small 0 0 :=
  ⟨0, by simp, by simp, by simp⟩

theorem Small.scale_mul {L : ℕ} {P : LaurentPolynomial ℤ} (h : Small L P) :
    Small (L + 1) (T 1 * P) := by
  obtain ⟨Q, hd, hc, hl⟩ := h
  have hL : (L : ℤ) ≤ ((L + 1 : ℕ) : ℤ) := by
    push_cast
    omega
  refine ⟨Polynomial.X ^ 2 * Q, ?_, ?_, ?_⟩
  · exact (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_X_pow_le 2) hd).trans
      (by omega)
  · intro i
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact (hc _).trans hL
    · rw [abs_zero]
      exact Int.natCast_nonneg _
  · have e : ((2 : ℕ) : ℤ) + (L : ℤ) = ((L + 1 : ℕ) : ℤ) + 1 := by
      push_cast
      ring
    rw [map_mul, Polynomial.toLaurent_X_pow, hl, ← mul_assoc, ← mul_assoc,
      ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, e]

theorem Small.scale_inv_mul {L : ℕ} {P : LaurentPolynomial ℤ} (h : Small L P) :
    Small (L + 1) (T (-1) * P) := by
  obtain ⟨Q, hd, hc, hl⟩ := h
  have hL : (L : ℤ) ≤ ((L + 1 : ℕ) : ℤ) := by
    push_cast
    omega
  refine ⟨Q, hd.trans (by omega), fun i => (hc i).trans hL, ?_⟩
  have e : ((L + 1 : ℕ) : ℤ) + -1 = (L : ℤ) := by
    push_cast
    ring
  rw [hl, ← mul_assoc, ← LaurentPolynomial.T_add, e]

theorem Small.add_const {L : ℕ} {P : LaurentPolynomial ℤ} (h : Small L P) {e : ℤ}
    (he : |e| ≤ 1) : Small (L + 1) (P + LaurentPolynomial.C e) := by
  obtain ⟨Q, hd, hc, hl⟩ := h
  refine ⟨Polynomial.X ^ 1 * Q + Polynomial.C e * Polynomial.X ^ (L + 1), ?_, ?_, ?_⟩
  · refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
    · exact (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_X_pow_le 1) hd).trans
        (by omega)
    · exact (Polynomial.natDegree_C_mul_X_pow_le e (L + 1)).trans (by omega)
  · intro i
    have h₁ := abs_le.1 (hc (i - 1))
    have h₂ := abs_le.1 he
    have h₃ : (0 : ℤ) ≤ (L : ℤ) := Int.natCast_nonneg L
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', Polynomial.coeff_C_mul_X_pow, abs_le]
    push_cast
    split_ifs <;> constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  · have e₁ : ((1 : ℕ) : ℤ) + (L : ℤ) = ((L + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [map_add, map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C_mul_X_pow, hl,
      ← mul_assoc, ← LaurentPolynomial.T_add, e₁, mul_add,
      mul_comm (LaurentPolynomial.C e)]

theorem small_T_sub_one {L : ℕ} {k : ℤ} (hk : |k| ≤ (L : ℤ)) (hL : 1 ≤ L) :
    Small L (T k - 1) := by
  have hk' := abs_le.1 hk
  have h0 : 0 ≤ k + (L : ℤ) := by linarith [hk'.1]
  have hL' : (1 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
  have h1 : (k + (L : ℤ)).toNat ≤ 2 * L := by
    have := hk'.2
    omega
  refine ⟨Polynomial.X ^ (k + (L : ℤ)).toNat - Polynomial.X ^ L, ?_, ?_, ?_⟩
  · exact (Polynomial.natDegree_sub_le_of_le (Polynomial.natDegree_X_pow_le _)
      (Polynomial.natDegree_X_pow_le _)).trans (max_le h1 (by omega))
  · intro i
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow, abs_le]
    split_ifs <;> constructor <;> linarith
  · rw [map_sub, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_X_pow, Int.toNat_of_nonneg h0,
      LaurentPolynomial.T_add, mul_sub, mul_one, mul_comm (T k)]

/-! ### Words in the generators -/

theorem mem_generators {x : LinearGroup} :
    x ∈ generators ↔ (x : GL (Fin 2) (RatFunc ℚ)) = scale
      ∨ (x : GL (Fin 2) (RatFunc ℚ)) = shift := by
  unfold generators
  rw [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- A generator or the inverse of one, applied to the left of an element, keeps the
exponent and the translation part small. -/
theorem letter_form {x : LinearGroup} (hx : x ∈ generators ∨ x⁻¹ ∈ generators)
    {g : LinearGroup} {k : ℤ} {P : LaurentPolynomial ℤ} {L : ℕ}
    (hg : IsForm (g : GL (Fin 2) (RatFunc ℚ)) k P) (hk : |k| ≤ (L : ℤ)) (hP : Small L P) :
    ∃ (k' : ℤ) (P' : LaurentPolynomial ℤ),
      IsForm ((x * g : LinearGroup) : GL (Fin 2) (RatFunc ℚ)) k' P' ∧
        |k'| ≤ ((L + 1 : ℕ) : ℤ) ∧ Small (L + 1) P' := by
  have hk' := abs_le.1 hk
  have hb : ∀ j : ℤ, -1 ≤ j → j ≤ 1 → |j + k| ≤ ((L + 1 : ℕ) : ℤ) := by
    intro j h₁ h₂
    rw [abs_le]
    push_cast
    constructor <;> linarith [hk'.1, hk'.2]
  rw [Subgroup.coe_mul]
  rcases hx with hx | hx
  · rcases mem_generators.1 hx with h | h
    · rw [h]
      refine ⟨_, _, scale_form.mul hg, hb 1 (by norm_num) le_rfl, ?_⟩
      rw [add_zero (T 1 * P)]
      exact hP.scale_mul
    · rw [h]
      refine ⟨_, _, shift_form.mul hg, hb 0 (by norm_num) (by norm_num), ?_⟩
      have h₁ := hP.add_const (e := 1) (by norm_num)
      rw [map_one] at h₁
      rw [LaurentPolynomial.T_zero, one_mul]
      exact h₁
  · rcases mem_generators.1 hx with h | h
    · rw [Subgroup.coe_inv, inv_eq_iff_eq_inv] at h
      rw [h]
      refine ⟨_, _, scale_inv_form.mul hg, hb (-1) le_rfl (by norm_num), ?_⟩
      rw [add_zero (T (-1) * P)]
      exact hP.scale_inv_mul
    · rw [Subgroup.coe_inv, inv_eq_iff_eq_inv] at h
      rw [h]
      refine ⟨_, _, shift_inv_form.mul hg, hb 0 (by norm_num) (by norm_num), ?_⟩
      have h₁ := hP.add_const (e := -1) (by norm_num)
      rw [map_neg, map_one] at h₁
      rw [LaurentPolynomial.T_zero, one_mul]
      exact h₁

theorem word_form (l : List LinearGroup) (hl : ∀ s ∈ l, s ∈ generators ∨ s⁻¹ ∈ generators) :
    ∃ (k : ℤ) (P : LaurentPolynomial ℤ),
      IsForm ((l.prod : LinearGroup) : GL (Fin 2) (RatFunc ℚ)) k P ∧
        |k| ≤ (l.length : ℤ) ∧ Small l.length P := by
  induction l with
  | nil =>
    refine ⟨0, 0, ?_, by simp, small_zero⟩
    rw [List.prod_nil, Subgroup.coe_one]
    exact IsForm.one
  | cons x l ih =>
    obtain ⟨k, P, hf, hk, hP⟩ := ih fun s hs => hl s (by simp [hs])
    rw [List.prod_cons, List.length_cons]
    exact letter_form (hl x (by simp)) hf hk hP

/-! ### Counting the fixed points -/

section Count

variable (p : ℕ) [Fact p.Prime]

theorem card_zeros_le {L : ℕ} {E : LaurentPolynomial ℤ} (hE : E ≠ 0) (hS : Small L E)
    (hp : L < p) :
    (Finset.univ.filter fun s : (ZMod p)ˣ => ev p s E = 0).card ≤ 2 * L := by
  obtain ⟨Q, hd, hc, hl⟩ := hS
  have hQ : Q ≠ 0 := by
    intro h
    rw [h, map_zero] at hl
    have h' := T_neg_mul_T_mul (L : ℤ) E
    rw [← hl, mul_zero] at h'
    exact hE h'.symm
  have hQp : Q.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro h
    apply hQ
    refine Polynomial.ext fun i => ?_
    have h₁ : (Q.map (Int.castRingHom (ZMod p))).coeff i = 0 := by
      rw [h, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, eq_intCast] at h₁
    have h₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h₁
    rw [Polynomial.coeff_zero]
    exact Int.eq_zero_of_abs_lt_dvd h₂ ((hc i).trans_lt (by exact_mod_cast hp))
  calc (Finset.univ.filter fun s : (ZMod p)ˣ => ev p s E = 0).card
      ≤ (Q.map (Int.castRingHom (ZMod p))).roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun s => (s : ZMod p)) ?_ ?_
        · intro s hs
          have hs' : ev p s E = 0 := (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2
          refine Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hQp).2 ?_))
          show Polynomial.eval (s : ZMod p) (Q.map (Int.castRingHom (ZMod p))) = 0
          have h₁ : ev p s (toLaurent Q)
              = Polynomial.eval₂ (Int.castRingHom (ZMod p)) (s : ZMod p) Q :=
            LaurentPolynomial.eval₂_toLaurent _ _ _
          rw [Polynomial.eval_map, ← h₁, hl, map_mul, hs', mul_zero]
        · intro a _ b _ h
          exact Units.ext h
    _ ≤ Multiset.card (Q.map (Int.castRingHom (ZMod p))).roots := Multiset.toFinset_card_le _
    _ ≤ (Q.map (Int.castRingHom (ZMod p))).natDegree := Polynomial.card_roots' _
    _ ≤ Q.natDegree := Polynomial.natDegree_map_le
    _ ≤ 2 * L := hd

/-- For an element different from the identity, all `s` over whose fibre it acts as
the identity are zeros of one small nonzero Laurent polynomial. -/
theorem exists_witness {w : GL (Fin 2) (RatFunc ℚ)} {k : ℤ} {P : LaurentPolynomial ℤ} {L : ℕ}
    (hw : w ≠ 1) (hf : IsForm w k P) (hk : |k| ≤ (L : ℤ)) (hP : Small L P) (hL : 1 ≤ L) :
    ∃ E : LaurentPolynomial ℤ, E ≠ 0 ∧ Small L E ∧
      ∀ s : (ZMod p)ˣ, ev p s (T k) = 1 → ev p s P = 0 → ev p s E = 0 := by
  by_cases hP0 : P = 0
  · refine ⟨T k - 1, ?_, small_T_sub_one hk hL, ?_⟩
    · intro h
      have h₁ : (T k : LaurentPolynomial ℤ) = T 0 := by
        rw [LaurentPolynomial.T_zero]
        exact sub_eq_zero.1 h
      have h₂ : k = 0 := T_injective h₁
      apply hw
      rw [h₂, hP0] at hf
      unfold IsForm at hf
      have h₃ := IsForm.one
      unfold IsForm at h₃
      exact Units.ext (hf.trans h₃.symm)
    · intro s hs _
      rw [map_sub, map_one, hs, sub_self]
  · exact ⟨P, hP0, hP, fun s _ hs => hs⟩

theorem card_fixed_le {L : ℕ} {w : LinearGroup} (hw : w ≠ 1) (hwB : w ∈ wordBall generators L)
    (hp : L < p) :
    (Finset.univ.filter fun z : (ZMod p)ˣ × ZMod p => act p w z = z).card
      ≤ 2 * L * p + (p - 1) := by
  obtain ⟨l, hlen, hlS, hprod⟩ := mem_wordBall.1 hwB
  obtain ⟨k, P, hf, hk, hP⟩ := word_form l hlS
  rw [hprod] at hf
  have hl1 : 1 ≤ l.length := by
    rcases Nat.eq_zero_or_pos l.length with h | h
    · exfalso
      apply hw
      rw [← hprod, List.length_eq_zero_iff.1 h, List.prod_nil]
    · exact h
  have hw' : (w : GL (Fin 2) (RatFunc ℚ)) ≠ 1 := fun h => hw (Subtype.ext h)
  obtain ⟨E, hE, hES, hEv⟩ := exists_witness p hw' hf hk hP hl1
  obtain ⟨hexp, htr⟩ := (form_spec w).unique hf
  have hB : (Finset.univ.filter fun s : (ZMod p)ˣ => ev p s E = 0).card ≤ 2 * l.length :=
    card_zeros_le p hE hES (hlen.trans_lt hp)
  have hsub : (Finset.univ.filter fun z : (ZMod p)ˣ × ZMod p => act p w z = z)
      ⊆ ((Finset.univ.filter fun s : (ZMod p)ˣ => ev p s E = 0)
          ×ˢ (Finset.univ : Finset (ZMod p)))
        ∪ (Finset.univ.filter fun z : (ZMod p)ˣ × ZMod p => act p w z = z ∧ ev p z.1 E ≠ 0) := by
    intro z hz
    have hz' : act p w z = z := (Finset.mem_filter.1 hz).2
    by_cases hb : ev p z.1 E = 0
    · exact Finset.mem_union_left _
        (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩, Finset.mem_univ _⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz', hb⟩)
  have hgood : (Finset.univ.filter fun z : (ZMod p)ˣ × ZMod p =>
      act p w z = z ∧ ev p z.1 E ≠ 0).card ≤ p - 1 := by
    rw [← ZMod.card_units p, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn Prod.fst
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    rintro ⟨s, x⟩ hx ⟨s', y⟩ hy h
    have hs : s = s' := h
    subst hs
    obtain ⟨hx₁, hx₂⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    obtain ⟨hy₁, -⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    have fx : ev p s (T (expo w)) * x + ev p s (transl w) = x := congrArg Prod.snd hx₁
    have fy : ev p s (T (expo w)) * y + ev p s (transl w) = y := congrArg Prod.snd hy₁
    rw [hexp, htr] at fx fy
    by_contra hne
    have hxy : x ≠ y := fun e => hne (by rw [e])
    have h₃ : (ev p s (T k) - 1) * (x - y) = 0 := by linear_combination fx - fy
    have h₄ : ev p s (T k) = 1 := by
      rcases mul_eq_zero.1 h₃ with h | h
      · exact sub_eq_zero.1 h
      · exact absurd (sub_eq_zero.1 h) hxy
    have h₅ : ev p s P = 0 := by
      rw [h₄] at fx
      linear_combination fx
    exact hx₂ (hEv s h₄ h₅)
  calc (Finset.univ.filter fun z : (ZMod p)ˣ × ZMod p => act p w z = z).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 * L * p + (p - 1) := by
        rw [Finset.card_product, Finset.card_univ, ZMod.card]
        exact Nat.add_le_add
          (Nat.mul_le_mul_right p (hB.trans (Nat.mul_le_mul_left 2 hlen))) hgood

end Count

/-! ### The approximation -/

theorem count_aux {n p A : ℕ} (hn : 1 ≤ n) (hp : 8 * n ^ 2 + 1 < p)
    (hA : A ≤ 2 * (2 * n) * p + (p - 1)) : n * A < (p - 1) * p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hA ⊢
  have hnn : n ≤ n ^ 2 := by nlinarith
  have h5 : 5 * n ^ 2 < q := by first | omega | nlinarith [Nat.zero_le (n ^ 2)]
  calc n * A ≤ n * (2 * (2 * n) * (q + 1) + q) := Nat.mul_le_mul_left n hA
    _ ≤ 5 * n ^ 2 * (q + 1) := by nlinarith [Nat.mul_le_mul_right q hnn, Nat.zero_le (n ^ 2)]
    _ < q * (q + 1) := mul_lt_mul_of_pos_right h5 (Nat.succ_pos q)

/-- The main construction: one prime, and an action of the whole group. -/
theorem exists_prime_action {n : ℕ} (hn : 1 ≤ n) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      Fintype.card ((ZMod p)ˣ × ZMod p) ≤ (16 * n ^ 2 + 2) ^ 2 ∧
      ∀ g ∈ wordBall generators n, ∀ h ∈ wordBall generators n, g ≠ h →
        n * (Finset.univ.filter fun z => perm p g z = perm p h z).card
          < Fintype.card ((ZMod p)ˣ × ZMod p) := by
  obtain ⟨p, hp, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (8 * n ^ 2 + 1) (Nat.succ_ne_zero _)
  have hF : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card ((ZMod p)ˣ × ZMod p) = (p - 1) * p := by
    rw [Fintype.card_prod, ZMod.card_units, ZMod.card]
  have hnn : n ≤ n ^ 2 := by nlinarith
  refine ⟨p, hF, ?_, ?_⟩
  · rw [hcard]
    calc (p - 1) * p ≤ p * p := Nat.mul_le_mul_right p (Nat.sub_le p 1)
      _ = p ^ 2 := (sq p).symm
      _ ≤ (16 * n ^ 2 + 2) ^ 2 := Nat.pow_le_pow_left (by linarith) 2
  · intro g hg h hh hgh
    rw [hcard]
    have hw : h⁻¹ * g ≠ 1 := fun e => hgh (inv_mul_eq_one.1 e).symm
    have hwB : h⁻¹ * g ∈ wordBall generators (2 * n) := by
      rw [two_mul]
      exact wordBall_mul (wordBall_inv hh) hg
    have hfix := card_fixed_le p hw hwB (by first | omega | nlinarith)
    refine count_aux hn hlt (le_trans (Finset.card_le_card ?_) hfix)
    intro z hz
    have hz' : act p g z = act p h z := (Finset.mem_filter.1 hz).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [act_mul, hz', ← act_mul, inv_mul_cancel, act_one]

theorem exists_good_approximation {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, 0 < k ∧ k ≤ (16 * n ^ 2 + 2) ^ 2 ∧
      ∃ π : LinearGroup → Equiv.Perm (Fin k), IsSoficApproximation generators n π := by
  obtain ⟨p, hp, hle, hsep⟩ := exists_prime_action hn
  exact ⟨Fintype.card ((ZMod p)ˣ × ZMod p), Fintype.card_pos, hle,
    exists_approximation hn (perm p) (fun g _ h _ _ => perm_mul p g h) hsep⟩

theorem soficProfile_generators_le {n : ℕ} (hn : 1 ≤ n) :
    soficProfile generators n ≤ (((16 * n ^ 2 + 2) ^ 2 : ℕ) : ℕ∞) := by
  obtain ⟨k, hk, hle, π, hπ⟩ := exists_good_approximation hn
  exact (soficProfile_le hk hπ).trans (by exact_mod_cast hle)

/-! ### Generation, and local embeddings into finite groups -/

theorem closure_generators : Subgroup.closure generators = ⊤ :=
  Subgroup.closure_closure_coe_preimage

theorem isLEF_linearGroup : IsLEF LinearGroup := by
  intro F hF
  choose r hr using exists_mem_wordBall closure_generators
  have hn : 1 ≤ hF.toFinset.sup r + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hFn : ∀ g ∈ F, g ∈ wordBall generators (hF.toFinset.sup r + 1) := fun g hg =>
    wordBall_mono ((Finset.le_sup (f := r) (hF.mem_toFinset.2 hg)).trans (Nat.le_succ _)) (hr g)
  obtain ⟨p, hp, -, hsep⟩ := exists_prime_action hn
  refine ⟨Equiv.Perm ((ZMod p)ˣ × ZMod p), inferInstance, inferInstance, perm p,
    And.intro ?_ fun g _ h _ _ => perm_mul p g h⟩
  intro g hg h hh e
  by_contra hne
  have h₁ := hsep g (hFn g hg) h (hFn h hh) hne
  have h₂ : (Finset.univ.filter fun z => perm p g z = perm p h z) = Finset.univ :=
    Finset.filter_true_of_mem fun z _ => by rw [e]
  rw [h₂, Finset.card_univ] at h₁
  exact absurd h₁ (not_lt.2 (le_mul_of_one_le_left (Nat.zero_le _) hn))

/-! ### Exponential growth -/

/-- `scale` as an element of the group. -/
noncomputable def scaleG : LinearGroup :=
  ⟨scale, Subgroup.subset_closure (Set.mem_insert _ _)⟩

/-- `shift` as an element of the group. -/
noncomputable def shiftG : LinearGroup :=
  ⟨shift, Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

/-- The product over the list of the factors `shift * scale` (for `true`) and
`scale` (for `false`). -/
noncomputable def word : List Bool → LinearGroup
  | [] => 1
  | e :: l => (if e then shiftG else 1) * (scaleG * word l)

/-- The polynomial with the entries of the list as coefficients. -/
noncomputable def digits : List Bool → Polynomial ℤ
  | [] => 0
  | e :: l => Polynomial.C (if e then 1 else 0) + Polynomial.X * digits l

theorem word_isForm (l : List Bool) :
    IsForm (word l : GL (Fin 2) (RatFunc ℚ)) (l.length : ℤ) (toLaurent (digits l)) := by
  induction l with
  | nil =>
    simp only [word, digits, List.length_nil, Nat.cast_zero, map_zero, Subgroup.coe_one]
    exact IsForm.one
  | cons e l ih =>
    have he : IsForm ((if e then shiftG else 1 : LinearGroup) : GL (Fin 2) (RatFunc ℚ)) 0
        (toLaurent (Polynomial.C (if e then 1 else 0))) := by
      cases e
      · have h := IsForm.one
        simpa using h
      · have h := shift_form
        simpa [shiftG] using h
    have h := he.mul (scale_form.mul ih)
    have h₁ : (0 : ℤ) + (1 + (l.length : ℤ)) = ((e :: l).length : ℤ) := by
      rw [List.length_cons]
      push_cast
      ring
    have h₂ : (T 0 : LaurentPolynomial ℤ) * (T 1 * toLaurent (digits l) + 0)
        + toLaurent (Polynomial.C (if e then 1 else 0)) = toLaurent (digits (e :: l)) := by
      simp only [digits]
      rw [map_add, map_mul, Polynomial.toLaurent_X, LaurentPolynomial.T_zero, one_mul, add_zero,
        add_comm]
    rw [h₁, h₂] at h
    have h₃ : ((word (e :: l) : LinearGroup) : GL (Fin 2) (RatFunc ℚ))
        = ((if e then shiftG else 1 : LinearGroup) : GL (Fin 2) (RatFunc ℚ))
          * (scale * (word l : GL (Fin 2) (RatFunc ℚ))) := by
      first
        | rfl
        | simp [word, scaleG]
    rw [h₃]
    exact h

theorem digits_injective : ∀ l l' : List Bool, l.length = l'.length → digits l = digits l' →
    l = l' := by
  intro l
  induction l with
  | nil =>
    intro l' hl _
    exact (List.length_eq_zero_iff.1 hl.symm).symm
  | cons e l ih =>
    intro l' hl h
    cases l' with
    | nil => simp at hl
    | cons e' l' =>
      simp only [digits] at h
      have h₀ := congrArg (fun q : Polynomial ℤ => q.coeff 0) h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.mul_coeff_zero,
        Polynomial.coeff_X_zero, zero_mul, add_zero] at h₀
      have he : e = e' := by
        revert h₀
        cases e <;> cases e' <;> simp
      subst he
      have h₁ : digits l = digits l' :=
        mul_left_cancel₀ Polynomial.X_ne_zero (add_left_cancel h)
      rw [ih l' (by simpa using hl) h₁]

theorem word_injective {l l' : List Bool} (hl : l.length = l'.length) (h : word l = word l') :
    l = l' := by
  have h₁ := word_isForm l
  rw [h] at h₁
  exact digits_injective l l' hl
    (Polynomial.toLaurent_injective (h₁.unique (word_isForm l')).2)

theorem word_mem_wordBall (l : List Bool) : word l ∈ wordBall generators (2 * l.length) := by
  induction l with
  | nil => exact one_mem_wordBall _
  | cons e l ih =>
    have h₁ : (if e then shiftG else 1 : LinearGroup) ∈ wordBall generators 1 := by
      cases e
      · simpa using one_mem_wordBall (S := generators) 1
      · simpa using mem_wordBall_one (mem_generators.2 (Or.inr (rfl : (shiftG : GL _ _) = shift)))
    have h₂ : scaleG ∈ wordBall generators 1 := mem_wordBall_one (mem_generators.2 (Or.inl rfl))
    have h₃ := wordBall_mul h₁ (wordBall_mul h₂ ih)
    refine wordBall_mono ?_ h₃
    rw [List.length_cons]
    omega

theorem two_pow_le_growth (n : ℕ) : ((2 ^ (n / 2) : ℕ) : ℕ∞) ≤ growth generators n := by
  classical
  have hinj : Function.Injective fun v : Fin (n / 2) → Bool => word (List.ofFn v) := by
    intro v v' h
    exact List.ofFn_injective (word_injective (by simp) h)
  have hsub : ((Finset.univ.image fun v : Fin (n / 2) → Bool => word (List.ofFn v) :
      Finset LinearGroup) : Set LinearGroup) ⊆ wordBall generators n := by
    intro g hg
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
    refine wordBall_mono ?_ (word_mem_wordBall (List.ofFn v))
    rw [List.length_ofFn]
    omega
  have h := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  exact h

/-! ### Exponential functions outgrow polynomials -/

theorem no_polynomial_bound (C : ℕ) :
    ¬ ∀ n : ℕ, 1 ≤ n → 2 ^ (n / 2) ≤ C * (16 * (C * n) ^ 2 + 2) ^ 2 := by
  intro h
  rcases Nat.eq_zero_or_pos C with hC | hC
  · have h₁ := h 1 le_rfl
    rw [hC, zero_mul] at h₁
    exact absurd h₁ (not_le.2 (pow_pos two_pos _))
  · have hlim := tendsto_pow_const_div_const_pow_of_one_lt 4 (one_lt_two : (1 : ℝ) < 2)
    have hε : (0 : ℝ) < 1 / (4356 * (C : ℝ) ^ 5 + 1) := by positivity
    obtain ⟨m, hm₁, hm₂⟩ :=
      ((hlim.eventually (gt_mem_nhds hε)).and (Filter.eventually_ge_atTop 1)).exists
    have hpos : (0 : ℝ) < 2 ^ m := by positivity
    have hden : (0 : ℝ) < 4356 * (C : ℝ) ^ 5 + 1 := by positivity
    have h₁ : (m : ℝ) ^ 4 * (4356 * (C : ℝ) ^ 5 + 1) < 1 * 2 ^ m :=
      (div_lt_div_iff₀ hpos hden).1 hm₁
    have h₂ := h (2 * m) (by omega)
    rw [Nat.mul_div_cancel_left m two_pos] at h₂
    have hCm : 1 ≤ (C * m) ^ 2 := pow_pos (Nat.mul_pos hC hm₂) 2
    have h₃ : 16 * (C * (2 * m)) ^ 2 + 2 ≤ 66 * (C * m) ^ 2 := by
      have e : (C * (2 * m)) ^ 2 = 4 * (C * m) ^ 2 := by ring
      rw [e]
      linarith
    have h₄ : 2 ^ m ≤ 4356 * C ^ 5 * m ^ 4 := by
      calc 2 ^ m ≤ C * (16 * (C * (2 * m)) ^ 2 + 2) ^ 2 := h₂
        _ ≤ C * (66 * (C * m) ^ 2) ^ 2 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left h₃ 2)
        _ = 4356 * C ^ 5 * m ^ 4 := by ring
    have h₅ : (2 : ℝ) ^ m ≤ 4356 * (C : ℝ) ^ 5 * (m : ℝ) ^ 4 := by exact_mod_cast h₄
    have h₆ : (0 : ℝ) ≤ (m : ℝ) ^ 4 := by positivity
    nlinarith

/-! ### The three theorems -/

/-- **Question 6.13: yes.** `LinearGroup`, a subgroup of `GL₂(ℚ(t))`, is
generated by a finite set. Its growth is exponential, because the ball of radius
`n` has at least `2^⌊n/2⌋` elements, and its sofic profile is bounded by the
polynomial `(16 n² + 2)²`. -/
theorem exponential_growth_and_polynomial_sofic_profile :
    generators.Finite ∧ Subgroup.closure generators = ⊤ ∧
      (∀ n : ℕ, 2 ^ (n / 2) ≤ growth generators n) ∧
      (∀ n : ℕ, 1 ≤ n → soficProfile generators n ≤ (16 * n ^ 2 + 2) ^ 2) := by
  refine ⟨Set.Finite.preimage Subtype.val_injective.injOn (Set.toFinite _), closure_generators,
    ?_, ?_⟩
  · intro n
    exact_mod_cast two_pow_le_growth n
  · intro n hn
    exact_mod_cast soficProfile_generators_le hn

/-- **Question 6.11: not in general.** `LinearGroup` is sofic, and its growth
function is not bounded by its sofic profile. -/
theorem growth_not_le_sofic_profile :
    IsSofic generators ∧ ¬ GrowthLE (growth generators) (soficProfile generators) := by
  constructor
  · intro n hn
    obtain ⟨k, hk, -, h⟩ := exists_good_approximation hn
    exact ⟨k, hk, h⟩
  · rintro ⟨C, hC⟩
    apply no_polynomial_bound C
    intro n hn
    have h₁ := (two_pow_le_growth n).trans (hC n hn)
    rcases Nat.eq_zero_or_pos C with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_mul] at h₁
      have h₂ : 2 ^ (n / 2) ≤ 0 := by exact_mod_cast h₁
      exact h₂.trans (Nat.zero_le _)
    · have h₂ := soficProfile_generators_le (Nat.mul_pos hpos hn)
      have h₃ := h₁.trans (mul_le_mul' (le_refl (C : ℕ∞)) h₂)
      exact_mod_cast h₃

/-- **Question 7.7, first sentence: yes.** `LinearGroup` is LEF, its sofic
profile is bounded by its LEF growth, and the two are not equivalent. -/
theorem sofic_profile_strictly_below_lef_growth :
    IsLEF LinearGroup ∧ RescaledLE (soficProfile generators) (lefGrowth generators) ∧
      ¬ RescaledLE (lefGrowth generators) (soficProfile generators) := by
  refine ⟨isLEF_linearGroup, ⟨1, one_pos, ?_⟩, ?_⟩
  · intro x hx
    rw [one_mul]
    exact soficProfile_le_lefGrowth (Nat.ceil_pos.2 hx)
  · rintro ⟨C, hC, h⟩
    apply no_polynomial_bound ⌈C⌉₊
    intro n hn
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hC' : 0 < ⌈C⌉₊ := Nat.ceil_pos.2 hC
    have h₁ := h (n : ℝ) hn'
    rw [Nat.ceil_natCast] at h₁
    have hN₁ : 1 ≤ ⌈C * (n : ℝ)⌉₊ := Nat.ceil_pos.2 (mul_pos hC hn')
    have hN₂ : ⌈C * (n : ℝ)⌉₊ ≤ ⌈C⌉₊ * n := by
      refine Nat.ceil_le.2 ?_
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) hn'.le
    have h₂ := ((two_pow_le_growth n).trans (growth_le_lefGrowth n)).trans
      (h₁.trans (soficProfile_generators_le hN₁))
    have h₃ : 2 ^ (n / 2) ≤ (16 * ⌈C * (n : ℝ)⌉₊ ^ 2 + 2) ^ 2 := by exact_mod_cast h₂
    calc 2 ^ (n / 2) ≤ (16 * ⌈C * (n : ℝ)⌉₊ ^ 2 + 2) ^ 2 := h₃
      _ ≤ (16 * (⌈C⌉₊ * n) ^ 2 + 2) ^ 2 :=
        Nat.pow_le_pow_left
          (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hN₂ 2)) 2) 2
      _ ≤ ⌈C⌉₊ * (16 * (⌈C⌉₊ * n) ^ 2 + 2) ^ 2 := le_mul_of_one_le_left (Nat.zero_le _) hC'

end SoficProfile
