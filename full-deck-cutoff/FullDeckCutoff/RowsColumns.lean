/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FullDeckCutoff.GoldenThompson
public import FullDeckCutoff.OneCard
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rows and columns

The places of a product of two networks form a table. The deck on the table moves within the rows and within the
columns. If it moved in the rows only, the rows would be independent decks. The Golden-Thompson inequality compares the
return trace of the whole deck with the product of these two traces, and a permutation that preserves all rows and all
columns is the identity (`returnTrace_two_le`). In logarithms, per place, the loss is at most `2`
(`log_returnTrace_two_le`).

Split into `q` blocks of factors, the logarithm of the return trace of a product is at most `4 q N`, if the return trace
of every block is at most `4` (`log_returnTrace_blocks`).
-/

@[expose] public section


set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix
open Equiv (Perm swap)

namespace FullDeckCutoff

noncomputable section

/-! ### Restriction along an injective map -/

/-- If the restriction to `Y` turns `A` into `B`, then `exp B` is a part of `exp A`. -/
theorem exp_apply_of_comp {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X X ℝ} {B : Matrix Y Y ℝ} (hA : A.IsSymm) {j : Y → X} (hj : Function.Injective j)
    (h : ∀ (f : X → ℝ) (y : Y), (A *ᵥ f) (j y) = (B *ᵥ (f ∘ j)) y) (y y' : Y) :
    NormedSpace.exp A (j y) (j y') = NormedSpace.exp B y y' := by
  obtain ⟨n, e, μ, he, hes⟩ := exists_eigenFamily_top hA
  have hB : ∀ i, NormedSpace.exp B *ᵥ (e i ∘ j) = Real.exp (μ i) • (e i ∘ j) := by
    intro i
    refine exp_mulVec_of_eig ?_
    ext z
    rw [← h, he.eig]
    rfl
  set f : X → ℝ := Pi.single (j y') 1 with hf
  have hfj : f ∘ j = Pi.single y' 1 := by
    ext z
    simp [hf, Pi.single_apply, hj.eq_iff]
  have hsum := eq_sum_of_mem_span he.orth (hes f)
  have hsumj : f ∘ j = ∑ i, (e i ⬝ᵥ f) • (e i ∘ j) := by
    ext z
    have h1 := congrFun hsum (j z)
    simpa [Finset.sum_apply] using h1
  have h1 : (NormedSpace.exp A *ᵥ f) (j y) = ∑ i, (e i ⬝ᵥ f) * (Real.exp (μ i) * e i (j y)) := by
    conv_lhs => rw [hsum]
    rw [mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_smul, exp_mulVec_of_eig (he.eig i)]
    simp only [Pi.smul_apply, smul_eq_mul]
  have h2 : (NormedSpace.exp B *ᵥ (f ∘ j)) y = ∑ i, (e i ⬝ᵥ f) * (Real.exp (μ i) * e i (j y)) := by
    rw [hsumj, mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_smul, hB i]
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  have h3 : (NormedSpace.exp A *ᵥ f) (j y) = NormedSpace.exp A (j y) (j y') := by
    rw [hf, mulVec_single_one, Matrix.col_apply]
  have h4 : (NormedSpace.exp B *ᵥ (f ∘ j)) y = NormedSpace.exp B y y' := by
    rw [hfj, mulVec_single_one, Matrix.col_apply]
  rw [← h3, ← h4, h1, h2]

/-- The exponential of a sum of operators in different coordinates. -/
theorem exp_piSum_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ι → Type*} [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] {A : ∀ i, Matrix (W i) (W i) ℝ} (hA : ∀ i, (A i).IsSymm)
    (x y : ∀ i, W i) :
    NormedSpace.exp (piSum A) x y = ∏ i, NormedSpace.exp (A i) (x i) (y i) := by
  choose n e μ he hes using fun i => exists_eigenFamily_top (hA i)
  rw [exp_apply_eq_sum (isEigenFamily_piFun he) (piFun_span he hes),
    Finset.prod_congr rfl fun i _ => exp_apply_eq_sum (he i) (hes i) (x i) (y i),
    Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Real.exp_sum, piFun, piFun]

/-! ### Other names for the places -/

section Relabel

variable {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

lemma permCongr_mul_swap (e : V ≃ V') (σ : Perm V) (x y : V) :
    e.permCongr (σ * swap x y) = e.permCongr σ * swap (e x) (e y) := by
  ext z
  obtain ⟨a, rfl⟩ := e.surjective z
  rw [Equiv.permCongr_apply, Perm.mul_apply, Perm.mul_apply, e.injective.swap_apply,
    Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

lemma permCongr_one (e : V ≃ V') : e.permCongr (1 : Perm V) = 1 := by
  ext z
  rw [Equiv.permCongr_apply, Perm.one_apply, Equiv.apply_symm_apply, Perm.one_apply]

/-- The chance to be back does not depend on the names of the places. -/
lemma deckHeat_one_congr (e : V ≃ V') {w : V → V → ℝ} {w' : V' → V' → ℝ}
    (h : ∀ x y, w' (e x) (e y) = w x y) (c : ℝ) : deckHeat w' c 1 1 = deckHeat w c 1 1 := by
  have h1 := exp_apply_of_comp (A := c • deckLap w') (B := c • deckLap w)
    ((deckLap_isSymm w').smul c) (j := e.permCongr) e.permCongr.injective (fun f σ => ?_) 1 1
  · rw [permCongr_one] at h1
    exact h1
  · rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, deckLap_mulVec,
      deckLap_mulVec]
    congr 2
    refine (Fintype.sum_equiv e _ _ fun x => ?_).symm
    refine Fintype.sum_equiv e _ _ fun y => ?_
    rw [h, Function.comp_apply, Function.comp_apply, permCongr_mul_swap]

lemma returnTrace_congr (e : V ≃ V') {w : V → V → ℝ} {w' : V' → V' → ℝ}
    (h : ∀ x y, w' (e x) (e y) = w x y) (T : ℝ) : returnTrace w' T = returnTrace w T := by
  rw [returnTrace_eq, returnTrace_eq, deckHeat_one_congr e h, Fintype.card_congr e]

lemma returnTrace_of_subsingleton [Subsingleton V] (w : V → V → ℝ) (T : ℝ) : returnTrace w T = 1 := by
  have h1 : (Fintype.card V).factorial = 1 :=
    Nat.factorial_eq_one.2 (Fintype.card_le_one_iff_subsingleton.2 inferInstance)
  have h2 := sum_deckHeat w (-(2 * T)) 1
  rw [Fintype.sum_subsingleton _ (1 : Perm V)] at h2
  rw [returnTrace_eq, h1, h2, Nat.cast_one, one_mul]

end Relabel

/-! ### Two supports with trivial intersection -/

section Support

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma deckLap_add (w w' : V → V → ℝ) :
    deckLap (fun x y => w x y + w' x y) = deckLap w + deckLap w' := by
  ext σ τ
  simp only [deckLap, deckGenerator, Matrix.neg_apply, Matrix.add_apply, Matrix.of_apply,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

lemma deckLap_mem_supportedOn {w : V → V → ℝ} {H : Subgroup (Perm V)}
    (h : ∀ x y, w x y ≠ 0 → swap x y ∈ H) : deckLap w ∈ supportedOn H := by
  rw [mem_supportedOn]
  intro σ τ hστ
  have h1 : τ ≠ σ := by
    rintro rfl
    exact hστ (by simp)
  simp only [deckLap, deckGenerator, Matrix.neg_apply, Matrix.of_apply]
  rw [Finset.sum_eq_zero, mul_zero, neg_zero]
  intro x _
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hw : w x y = 0
  · rw [hw, zero_mul]
  · have h2 : τ ≠ σ * swap x y := by
      rintro rfl
      exact hστ (by simpa using h x y hw)
    rw [if_neg h1, if_neg h2, sub_zero, mul_zero]

lemma deckHeat_mem_supportedOn {w : V → V → ℝ} {H : Subgroup (Perm V)}
    (h : ∀ x y, w x y ≠ 0 → swap x y ∈ H) (c : ℝ) : deckHeat w c ∈ supportedOn H :=
  NormedSpace.exp_mem (R := ℝ) (isClosed_supportedOn H)
    ((supportedOn H).smul_mem (deckLap_mem_supportedOn h) c)

/-- The trace of a product of two matrices whose supports have only the identity in common. -/
lemma trace_mul_of_disjoint {M N : Matrix (Perm V) (Perm V) ℝ} {R C : Subgroup (Perm V)}
    (hRC : ∀ π, π ∈ R → π ∈ C → π = 1) (hM : M ∈ supportedOn R) (hN : N ∈ supportedOn C)
    (hM' : M ∈ renamingInvariant V) (hN' : N ∈ renamingInvariant V) :
    trace (M * N) = (Fintype.card V).factorial * (M 1 1 * N 1 1) := by
  have hdiag : ∀ {P : Matrix (Perm V) (Perm V) ℝ}, P ∈ renamingInvariant V → ∀ σ, P σ σ = P 1 1 := by
    intro P hP σ
    have h := mem_renamingInvariant.1 hP σ 1 1
    simpa using h
  have h1 : ∀ σ, (M * N) σ σ = M 1 1 * N 1 1 := by
    intro σ
    rw [Matrix.mul_apply, Finset.sum_eq_single σ]
    · rw [hdiag hM', hdiag hN']
    · intro τ _ hτ
      by_cases h2 : σ⁻¹ * τ ∈ R
      · by_cases h3 : τ⁻¹ * σ ∈ C
        · have h4 : σ⁻¹ * τ ∈ C := by simpa [_root_.mul_inv_rev] using C.inv_mem h3
          have h5 := hRC _ h2 h4
          exact absurd (inv_mul_eq_one.1 h5).symm hτ
        · rw [mem_supportedOn.1 hN _ _ h3, mul_zero]
      · rw [mem_supportedOn.1 hM _ _ h2, zero_mul]
    · intro h; exact absurd (Finset.mem_univ σ) h
  simp only [Matrix.trace, Matrix.diag_apply, h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

end Support

/-! ### Tables -/

section Table

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The rates within the rows of the table `A × B`: the second coordinate stays. -/
def rowRates (B : Type*) [DecidableEq B] (w : A → A → ℝ) (x y : A × B) : ℝ :=
  if x.2 = y.2 then w x.1 y.1 else 0

/-- The rates within the columns: the first coordinate stays. -/
def colRates (A : Type*) [DecidableEq A] (w : B → B → ℝ) (x y : A × B) : ℝ :=
  if x.1 = y.1 then w x.2 y.2 else 0

/-- The product of two networks. -/
def twoRates (w : A → A → ℝ) (w' : B → B → ℝ) (x y : A × B) : ℝ :=
  rowRates B w x y + colRates A w' x y

/-- The permutations of the table that keep every card in its row. -/
def rowGroup (A B : Type*) : Subgroup (Perm (A × B)) where
  carrier := {π | ∀ x, (π x).2 = x.2}
  mul_mem' := by
    intro π ρ hπ hρ x
    rw [Perm.mul_apply, hπ, hρ]
  one_mem' := fun _ => rfl
  inv_mem' := by
    intro π hπ x
    have h := hπ (π⁻¹ x)
    rw [perm_apply_inv] at h
    exact h.symm

/-- The permutations of the table that keep every card in its column. -/
def colGroup (A B : Type*) : Subgroup (Perm (A × B)) where
  carrier := {π | ∀ x, (π x).1 = x.1}
  mul_mem' := by
    intro π ρ hπ hρ x
    rw [Perm.mul_apply, hπ, hρ]
  one_mem' := fun _ => rfl
  inv_mem' := by
    intro π hπ x
    have h := hπ (π⁻¹ x)
    rw [perm_apply_inv] at h
    exact h.symm

lemma mem_rowGroup {π : Perm (A × B)} : π ∈ rowGroup A B ↔ ∀ x, (π x).2 = x.2 := Iff.rfl

lemma mem_colGroup {π : Perm (A × B)} : π ∈ colGroup A B ↔ ∀ x, (π x).1 = x.1 := Iff.rfl

lemma swap_mem_rowGroup {x y : A × B} (h : x.2 = y.2) : swap x y ∈ rowGroup A B := by
  refine mem_rowGroup.2 fun z => ?_
  rcases eq_or_ne z x with rfl | hx
  · rw [Equiv.swap_apply_left, h]
  · rcases eq_or_ne z y with rfl | hy
    · rw [Equiv.swap_apply_right, h]
    · rw [Equiv.swap_apply_of_ne_of_ne hx hy]

lemma swap_mem_colGroup {x y : A × B} (h : x.1 = y.1) : swap x y ∈ colGroup A B := by
  refine mem_colGroup.2 fun z => ?_
  rcases eq_or_ne z x with rfl | hx
  · rw [Equiv.swap_apply_left, h]
  · rcases eq_or_ne z y with rfl | hy
    · rw [Equiv.swap_apply_right, h]
    · rw [Equiv.swap_apply_of_ne_of_ne hx hy]

/-- Independent permutations of the rows. -/
def ofRows (ρ : B → Perm A) : Perm (A × B) := Equiv.prodCongrLeft ρ

lemma ofRows_apply (ρ : B → Perm A) (a : A) (b : B) : ofRows ρ (a, b) = (ρ b a, b) := rfl

lemma ofRows_injective : Function.Injective (ofRows : (B → Perm A) → Perm (A × B)) := by
  intro ρ ρ' h
  funext b
  ext a
  have h1 := congrArg (fun π : Perm (A × B) => (π (a, b)).1) h
  simpa only [ofRows_apply] using h1

lemma ofRows_one : ofRows (fun _ : B => (1 : Perm A)) = 1 := by
  ext ⟨a, b⟩ <;> rfl

lemma ofRows_update_mul_swap (ρ : B → Perm A) (b : B) (a a' : A) :
    ofRows (Function.update ρ b (ρ b * swap a a')) = ofRows ρ * swap (a, b) (a', b) := by
  have h1 : ∀ z : A × B, ofRows (Function.update ρ b (ρ b * swap a a')) z =
      (ofRows ρ * swap (a, b) (a', b)) z := by
    rintro ⟨u, v⟩
    rw [Perm.mul_apply, ofRows_apply]
    rcases eq_or_ne v b with rfl | hv
    · have h2 : swap (a, v) (a', v) (u, v) = (swap a a' u, v) :=
        Function.Injective.swap_apply (f := fun c : A => (c, v))
          (fun c c' h => congrArg Prod.fst h) a a' u
      rw [Function.update_self, h2, ofRows_apply, Perm.mul_apply]
    · have h2 : swap (a, b) (a', b) (u, v) = (u, v) :=
        Equiv.swap_apply_of_ne_of_ne (fun h => hv (congrArg Prod.snd h))
          fun h => hv (congrArg Prod.snd h)
      rw [Function.update_of_ne hv, h2, ofRows_apply]
  exact Equiv.ext h1

/-- The rows are independent decks. -/
lemma deckHeat_rowRates (w : A → A → ℝ) (c : ℝ) :
    deckHeat (rowRates B w) c 1 1 = deckHeat w c 1 1 ^ Fintype.card B := by
  have hsum : c • (piSum fun _ : B => deckLap w) = piSum fun _ : B => c • deckLap w := by
    ext x y
    simp only [piSum, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have h1 := exp_apply_of_comp (A := c • deckLap (rowRates B w))
    (B := c • piSum fun _ : B => deckLap w) ((deckLap_isSymm _).smul c) (j := ofRows)
    ofRows_injective (fun f ρ => ?_) (fun _ => 1) (fun _ => 1)
  · rw [ofRows_one, hsum, exp_piSum_apply fun _ => (deckLap_isSymm w).smul c] at h1
    rw [deckHeat, h1, Finset.prod_const, Finset.card_univ]
    rfl
  · rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply]
    congr 1
    rw [deckLap_mulVec, piSum_mulVec]
    have h2 : ∀ b : B, ∑ z, deckLap w (ρ b) z * (f ∘ ofRows) (Function.update ρ b z) =
        (1 / 2) * ∑ a, ∑ a', w a a' * (f (ofRows ρ) - f (ofRows ρ * swap (a, b) (a', b))) := by
      intro b
      have h3 := deckLap_mulVec w (fun z => f (ofRows (Function.update ρ b z))) (ρ b)
      simp only [Function.update_eq_self, ofRows_update_mul_swap] at h3
      exact h3
    simp only [h2]
    rw [← Finset.mul_sum, Fintype.sum_prod_type_right]
    congr 1
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp [rowRates, ite_mul]

/-- The columns are independent decks. -/
lemma deckHeat_colRates (w : B → B → ℝ) (c : ℝ) :
    deckHeat (colRates A w) c 1 1 = deckHeat w c 1 1 ^ Fintype.card A := by
  rw [← deckHeat_rowRates (B := A) w c]
  exact deckHeat_one_congr (Equiv.prodComm B A) (fun _ _ => rfl) c

lemma deckHeat_one_one (w : A → A → ℝ) (T : ℝ) :
    deckHeat w (-(2 * T)) 1 1 = returnTrace w T / (Fintype.card A).factorial := by
  have h : ((Fintype.card A).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [returnTrace_eq, mul_div_cancel_left₀ _ h]

/-- The return trace of a product of two networks. -/
theorem returnTrace_two_le (w : A → A → ℝ) (w' : B → B → ℝ) (T : ℝ) :
    returnTrace (twoRates w w') T ≤ (Fintype.card (A × B)).factorial *
      ((returnTrace w T / (Fintype.card A).factorial) ^ Fintype.card B *
        (returnTrace w' T / (Fintype.card B).factorial) ^ Fintype.card A) := by
  have hrow : ∀ x y, rowRates B w x y ≠ 0 → swap x y ∈ rowGroup A B := fun x y h =>
    swap_mem_rowGroup (by_contra fun h1 => h (if_neg h1))
  have hcol : ∀ x y, colRates A w' x y ≠ 0 → swap x y ∈ colGroup A B := fun x y h =>
    swap_mem_colGroup (by_contra fun h1 => h (if_neg h1))
  have hsum : deckLap (twoRates w w') = deckLap (rowRates B w) + deckLap (colRates A w') :=
    deckLap_add _ _
  have h1 : returnTrace (twoRates w w') T ≤
      trace (deckHeat (rowRates B w) (-(2 * T)) * deckHeat (colRates A w') (-(2 * T))) := by
    rw [returnTrace, deckHeat, hsum, smul_add]
    exact trace_exp_add_le ((deckLap_isSymm _).smul _) ((deckLap_isSymm _).smul _)
  have h2 := trace_mul_of_disjoint (R := rowGroup A B) (C := colGroup A B)
    (fun π hr hc => Equiv.ext fun x => Prod.ext (mem_colGroup.1 hc x) (mem_rowGroup.1 hr x))
    (deckHeat_mem_supportedOn hrow (-(2 * T))) (deckHeat_mem_supportedOn hcol (-(2 * T)))
    (deckHeat_mem_renamingInvariant _ _) (deckHeat_mem_renamingInvariant _ _)
  rw [h2, deckHeat_rowRates, deckHeat_colRates, deckHeat_one_one, deckHeat_one_one] at h1
  exact h1

/-- `log m! ≥ m log m - m`. -/
lemma le_log_factorial {m : ℕ} (hm : 0 < m) :
    (m : ℝ) * Real.log m - m ≤ Real.log (m.factorial : ℝ) := by
  have h0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (m : ℝ) ^ m / m.factorial ≤ Real.exp m := Real.pow_div_factorial_le_exp m h0.le m
  have h2 : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h3 := Real.log_le_log (by positivity) h1
  rw [Real.log_exp, Real.log_div (by positivity) h2.ne', Real.log_pow] at h3
  linarith

lemma log_factorial_le (m : ℕ) : Real.log (m.factorial : ℝ) ≤ m * Real.log m := by
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have h2 : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h3 := Real.log_le_log h2 h1
  rwa [Real.log_pow] at h3

/-- In logarithms, the loss is at most `2` for each place. -/
theorem log_returnTrace_two_le [Nonempty A] [Nonempty B] (w : A → A → ℝ) (w' : B → B → ℝ) (T : ℝ) :
    Real.log (returnTrace (twoRates w w') T) ≤ 2 * ((Fintype.card A : ℝ) * Fintype.card B) +
      Fintype.card B * Real.log (returnTrace w T) + Fintype.card A * Real.log (returnTrace w' T) := by
  set a : ℝ := (Fintype.card A : ℝ) with ha
  set b : ℝ := (Fintype.card B : ℝ) with hb
  have ha0 : 0 < a := by rw [ha]; exact_mod_cast Fintype.card_pos
  have hb0 : 0 < b := by rw [hb]; exact_mod_cast Fintype.card_pos
  have hZ : 0 < returnTrace (twoRates w w') T := zero_lt_one.trans_le (one_le_returnTrace _ _)
  have hZ1 : 0 < returnTrace w T := zero_lt_one.trans_le (one_le_returnTrace _ _)
  have hZ2 : 0 < returnTrace w' T := zero_lt_one.trans_le (one_le_returnTrace _ _)
  have hfac : ∀ m : ℕ, (0 : ℝ) < m.factorial := fun m => by exact_mod_cast Nat.factorial_pos m
  have h1 := Real.log_le_log hZ (returnTrace_two_le w w' T)
  have hA := hfac (Fintype.card A)
  have hB := hfac (Fintype.card B)
  have hAB := hfac (Fintype.card (A × B))
  rw [Real.log_mul hAB.ne' (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow, Real.log_div hZ1.ne' hA.ne', Real.log_div hZ2.ne' hB.ne'] at h1
  have h2 := log_factorial_le (Fintype.card (A × B))
  have h3 : ((Fintype.card (A × B) : ℕ) : ℝ) = a * b := by
    rw [Fintype.card_prod, Nat.cast_mul]
  rw [h3, Real.log_mul ha0.ne' hb0.ne'] at h2
  have h4 := mul_le_mul_of_nonneg_left (le_log_factorial (Fintype.card_pos (α := A))) hb0.le
  have h5 := mul_le_mul_of_nonneg_left (le_log_factorial (Fintype.card_pos (α := B))) ha0.le
  rw [← ha] at h1 h4
  rw [← hb] at h1 h5
  nlinarith

end Table

/-! ### Blocks of factors -/

universe u v

/-- A connected network with at most `ℓ` places and with a gap of at least `g`. -/
structure IsFactor {V : Type*} [Fintype V] [DecidableEq V] (g : ℝ) (ℓ : ℕ) (w : V → V → ℝ) : Prop where
  net : IsNetwork w
  gap : GapAtLeast w g
  card_le : Fintype.card V ≤ ℓ

section Split

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {W : ι → Type u} [∀ i, Fintype (W i)]
  [∀ i, DecidableEq (W i)]

/-- A product of networks is the product of the two products over complementary sets of factors. -/
lemma twoRates_split (w : ∀ i, W i → W i → ℝ) (p : ι → Prop) [DecidablePred p] (x y : ∀ i, W i) :
    twoRates (productRates fun i : {i // p i} => w i) (productRates fun i : {i // ¬ p i} => w i)
      (Equiv.piEquivPiSubtypeProd p W x) (Equiv.piEquivPiSubtypeProd p W y) = productRates w x y := by
  simp only [twoRates, rowRates, colRates, productRates, Equiv.piEquivPiSubtypeProd_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype p
    fun i => if ∀ j, j ≠ i → x j = y j then w i (x i) (y i) else 0]
  congr 1
  · split_ifs with h
    · refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      constructor
      · intro h1 j hj
        by_cases hp : p j
        · exact h1 ⟨j, hp⟩ fun h2 => hj (congrArg Subtype.val h2)
        · exact congrFun h ⟨j, hp⟩
      · intro h1 j hj
        exact h1 j fun h2 => hj (Subtype.ext h2)
    · refine (Finset.sum_eq_zero fun i _ => if_neg fun h1 => h ?_).symm
      funext j
      exact h1 j fun h2 => j.2 (h2 ▸ i.2)
  · split_ifs with h
    · refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      constructor
      · intro h1 j hj
        by_cases hp : p j
        · exact congrFun h ⟨j, hp⟩
        · exact h1 ⟨j, hp⟩ fun h2 => hj (congrArg Subtype.val h2)
      · intro h1 j hj
        exact h1 j fun h2 => hj (Subtype.ext h2)
    · refine (Finset.sum_eq_zero fun i _ => if_neg fun h1 => h ?_).symm
      funext j
      exact h1 j fun h2 => i.2 (h2 ▸ j.2)

end Split

lemma log_le_two_of_le_four {x : ℝ} (h0 : 0 < x) (h : x ≤ 4) : Real.log x ≤ 2 := by
  have h1 := Real.log_le_log h0 h
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h3 := Real.log_two_lt_d9
  linarith

/-- The arithmetic of one step: a block of size `a` and a rest of size `b`. -/
lemma block_step {a b L L₁ L₂ q : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (h : L ≤ 2 * (a * b) + b * L₁ + a * L₂) (h1 : L₁ ≤ 2) (h2 : L₂ ≤ 4 * q * b) :
    L ≤ 4 * (q + 1) * (a * b) := by
  have h3 : b * L₁ ≤ b * 2 := mul_le_mul_of_nonneg_left h1 hb
  have h4 : a * L₂ ≤ a * (4 * q * b) := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans ha)
  have h5 : b ≤ a * b := le_mul_of_one_le_left hb ha
  calc L ≤ 2 * (a * b) + 2 * (a * b) + a * (4 * q * b) := by linarith
    _ = 4 * (q + 1) * (a * b) := by ring

/-- The factors can be cut into a block of at most `m` factors and a rest that has `m` factors less, or none. -/
lemma exists_cut (ι : Type*) [Fintype ι] (m : ℕ) : ∃ (p : ι → Prop) (_ : DecidablePred p),
    Fintype.card {i // p i} ≤ m ∧ Fintype.card {i // ¬ p i} ≤ Fintype.card ι - m := by
  obtain ⟨I, -, hI⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (n := min (Fintype.card ι) m) (by rw [Finset.card_univ]; exact min_le_left _ _)
  obtain ⟨p, hd, hp⟩ : ∃ (p : ι → Prop) (_ : DecidablePred p), ∀ i, p i ↔ i ∈ I :=
    ⟨fun i => i ∈ I, fun _ => Classical.propDecidable _, fun _ => Iff.rfl⟩
  have h1 : Fintype.card {i // p i} = min (Fintype.card ι) m := by
    rw [Fintype.card_subtype, ← hI]
    congr 1
    ext i
    simp [hp]
  have h2 : Fintype.card {i // ¬ p i} = Fintype.card ι - min (Fintype.card ι) m := by
    rw [Fintype.card_subtype_compl, h1]
  refine ⟨p, hd, ?_, ?_⟩
  · rw [h1]
    exact min_le_right _ _
  · rw [h2]
    omega

/-- One step: a product of factors is cut into a block with return trace at most `4` and the rest. -/
lemma log_returnTrace_split_le {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, Nonempty (W i)] (w : ∀ i, W i → W i → ℝ)
    (p : ι → Prop) [DecidablePred p] {T : ℝ} {q : ℕ}
    (h1 : returnTrace (productRates fun i : {i // p i} => w i) T ≤ 4)
    (h2 : Real.log (returnTrace (productRates fun i : {i // ¬ p i} => w i) T) ≤
      4 * q * Fintype.card (∀ i : {i // ¬ p i}, W i)) :
    Real.log (returnTrace (productRates w) T) ≤ 4 * (q + 1 : ℕ) * Fintype.card (∀ i, W i) := by
  have h3 := log_returnTrace_two_le (productRates fun i : {i // p i} => w i)
    (productRates fun i : {i // ¬ p i} => w i) T
  rw [← returnTrace_congr (Equiv.piEquivPiSubtypeProd p W) (twoRates_split w p) T]
  have hN : ((Fintype.card (∀ i, W i) : ℕ) : ℝ) =
      (Fintype.card (∀ i : {i // p i}, W i) : ℝ) * Fintype.card (∀ i : {i // ¬ p i}, W i) := by
    rw [Fintype.card_congr (Equiv.piEquivPiSubtypeProd p W), Fintype.card_prod, Nat.cast_mul]
  have ha : (1 : ℝ) ≤ Fintype.card (∀ i : {i // p i}, W i) := by exact_mod_cast Fintype.card_pos
  have h4 := log_le_two_of_le_four (zero_lt_one.trans_le (one_le_returnTrace _ _)) h1
  rw [hN, Nat.cast_add_one q]
  exact block_step ha (Nat.cast_nonneg _) h3 h4 h2

/-- If the return trace of every product of at most `m` factors is at most `4`, then the logarithm of the return trace
of a product of at most `q m` factors is at most `4 q N`. -/
theorem log_returnTrace_blocks {g T : ℝ} {ℓ m : ℕ}
    (hblock : ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (W : ι → Type u) [∀ i, Fintype (W i)]
      [∀ i, DecidableEq (W i)] (w : ∀ i, W i → W i → ℝ), (∀ i, IsFactor g ℓ (w i)) →
      Fintype.card ι ≤ m → returnTrace (productRates w) T ≤ 4) (q : ℕ) :
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (W : ι → Type u) [∀ i, Fintype (W i)]
      [∀ i, DecidableEq (W i)] (w : ∀ i, W i → W i → ℝ), (∀ i, IsFactor g ℓ (w i)) →
      Fintype.card ι ≤ q * m →
      Real.log (returnTrace (productRates w) T) ≤ 4 * q * Fintype.card (∀ i, W i) := by
  induction q with
  | zero =>
    intro ι _ _ W _ _ w _ hι
    have h1 : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by omega)
    rw [returnTrace_of_subsingleton, Real.log_one]
    simp
  | succ q ih =>
    intro ι _ _ W _ _ w hw hι
    have hne : ∀ i, Nonempty (W i) := fun i => (hw i).net.connected.nonempty
    obtain ⟨p, _, hc1, hc2⟩ := exists_cut ι m
    have hι' : Fintype.card ι ≤ q * m + m := by rw [← Nat.succ_mul]; exact hι
    have h1 := hblock {i // p i} (fun i => W i) (fun i => w i) (fun i => hw i) hc1
    have h2 := ih {i // ¬ p i} (fun i => W i) (fun i => w i) (fun i => hw i)
      (hc2.trans (Nat.sub_le_iff_le_add.2 hι'))
    exact log_returnTrace_split_le w p h1 h2

end

end FullDeckCutoff
