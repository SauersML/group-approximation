/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FullDeckCutoff.OneCard
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Small sets on a product of networks expand

Let `H t` be the heat kernel of one card on a product of networks with at most `ℓ` places each, and `g` a lower bound
for the gaps. For a set `B` that contains a small part of all places, one card that starts in `B` has left `B` with a
probability close to one already after a small multiple `u / g` of the relaxation time (`small_sets`).

The proof has two steps.

* At a time `t` with `ℓ exp (-2 t g) ≤ 1 / 4` each factor maps `L²` to `L⁴` with norm one, for the uniform probability
  measures. This property passes to products. So at this time the chance to be in `B` again is at most `(|B| / N) ^ (1/4)`.
* The chance to be in `B` again is an average of exponentials `exp (-t μ)`. By the inequality between power means the
  chance at time `t` is at most the `p`-th root of the chance at time `p t`.
-/

@[expose] public section


set_option autoImplicit false

open Matrix

namespace FullDeckCutoff

noncomputable section

/-! ### From `L²` to `L⁴` -/

/-- The matrix `h` maps `L²` to `L⁴` with norm at most one, for the uniform probability measure on `X`. -/
def IsContractionTwoFour {X : Type*} [Fintype X] (h : Matrix X X ℝ) : Prop :=
  ∀ f : X → ℝ, (Fintype.card X : ℝ) * ∑ x, (h *ᵥ f) x ^ 4 ≤ (f ⬝ᵥ f) ^ 2

section

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Minkowski's inequality in the form that is needed for products. -/
lemma sum_sq_sum_le {a : X → Y → ℝ} {b : X → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x, 0 ≤ b x) (h : ∀ x, M * ∑ y, a x y ^ 2 ≤ b x ^ 2) :
    M * ∑ y, (∑ x, a x y) ^ 2 ≤ (∑ x, b x) ^ 2 := by
  have h1 : M * ∑ y, (∑ x, a x y) ^ 2 = ∑ x, ∑ x', M * ∑ y, a x y * a x' y := by
    have e : ∀ y, (∑ x, a x y) ^ 2 = ∑ x, ∑ x', a x y * a x' y := fun y => by
      rw [sq, Finset.sum_mul_sum]
    simp only [e]
    rw [← sum_rotate]
    simp only [Finset.mul_sum]
  have h2 : ∀ x x', M * ∑ y, a x y * a x' y ≤ b x * b x' := by
    intro x x'
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg (hb x) (hb x')))
    calc (M * ∑ y, a x y * a x' y) ^ 2 = M ^ 2 * (∑ y, a x y * a x' y) ^ 2 := by ring
      _ ≤ M ^ 2 * ((∑ y, a x y ^ 2) * ∑ y, a x' y ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg M)
      _ = (M * ∑ y, a x y ^ 2) * (M * ∑ y, a x' y ^ 2) := by ring
      _ ≤ b x ^ 2 * b x' ^ 2 :=
          mul_le_mul (h x) (h x') (mul_nonneg hM (Finset.sum_nonneg fun y _ => sq_nonneg _))
            (sq_nonneg _)
      _ = (b x * b x') ^ 2 := by ring
  rw [h1, sq, Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => h2 x x'

/-- The property passes to products of two spaces. -/
lemma IsContractionTwoFour.prod {h : Matrix X X ℝ} {h' : Matrix Y Y ℝ} (hh : IsContractionTwoFour h)
    (hh' : IsContractionTwoFour h') :
    IsContractionTwoFour (Matrix.of fun p q : X × Y => h p.1 q.1 * h' p.2 q.2) := by
  intro f
  set G : X → Y → ℝ := fun x y => (h' *ᵥ fun y' => f (x, y')) y with hG
  have h1 : ∀ x y, ((Matrix.of fun p q : X × Y => h p.1 q.1 * h' p.2 q.2) *ᵥ f) (x, y) =
      (h *ᵥ fun x' => G x' y) x := by
    intro x y
    simp only [mulVec, dotProduct, Matrix.of_apply, hG, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => by ring
  have h2 : (Fintype.card Y : ℝ) * ∑ y, (∑ x, G x y ^ 2) ^ 2 ≤ (∑ x, ∑ y, f (x, y) ^ 2) ^ 2 := by
    refine sum_sq_sum_le (Nat.cast_nonneg _) (fun x => Finset.sum_nonneg fun y _ => sq_nonneg _)
      fun x => ?_
    have h3 := hh' fun y => f (x, y)
    have e : ∀ r : ℝ, (r ^ 2) ^ 2 = r ^ 4 := fun r => by ring
    simp only [dotProduct, ← sq] at h3
    simp only [hG, e]
    exact h3
  have h4 : f ⬝ᵥ f = ∑ x, ∑ y, f (x, y) ^ 2 := by
    simp only [dotProduct, Fintype.sum_prod_type, sq]
  rw [h4, Fintype.card_prod, Nat.cast_mul]
  refine le_trans ?_ h2
  rw [Fintype.sum_prod_type_right]
  calc (Fintype.card X : ℝ) * Fintype.card Y * ∑ y, ∑ x,
        ((Matrix.of fun p q : X × Y => h p.1 q.1 * h' p.2 q.2) *ᵥ f) (x, y) ^ 4
      = Fintype.card Y * ∑ y, (Fintype.card X : ℝ) * ∑ x, (h *ᵥ fun x' => G x' y) x ^ 4 := by
        simp only [h1, ← Finset.mul_sum]; ring
    _ ≤ Fintype.card Y * ∑ y, (∑ x, G x y ^ 2) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (Nat.cast_nonneg _)
        have h5 := hh fun x' => G x' y
        simpa only [dotProduct, ← sq] using h5

/-- The property does not depend on the names of the points. -/
lemma IsContractionTwoFour.of_equiv {h : Matrix X X ℝ} {h' : Matrix Y Y ℝ} (e : X ≃ Y)
    (he : ∀ a b, h' (e a) (e b) = h a b) (hh : IsContractionTwoFour h) : IsContractionTwoFour h' := by
  intro f
  have h1 := hh (f ∘ e)
  have h2 : ∀ x, (h' *ᵥ f) (e x) = (h *ᵥ (f ∘ e)) x := by
    intro x
    simp only [mulVec, dotProduct]
    exact (Fintype.sum_equiv e _ _ fun y => by
      simp only [he, Function.comp_apply]).symm
  have h3 : ∑ y, (h' *ᵥ f) y ^ 4 = ∑ x, (h *ᵥ (f ∘ e)) x ^ 4 :=
    (Fintype.sum_equiv e _ _ fun x => by rw [h2]).symm
  have h4 : f ⬝ᵥ f = (f ∘ e) ⬝ᵥ (f ∘ e) := (Fintype.sum_equiv e _ _ fun x => rfl).symm
  rw [h3, h4, ← Fintype.card_congr e]
  exact h1

end

/-- The property passes to products of `n` spaces. -/
lemma isContractionTwoFour_pi : ∀ {n : ℕ} {W : Fin n → Type*} [∀ i, Fintype (W i)]
    {h : ∀ i, Matrix (W i) (W i) ℝ}, (∀ i, IsContractionTwoFour (h i)) →
    IsContractionTwoFour (Matrix.of fun x y : ∀ i, W i => ∏ i, h i (x i) (y i)) := by
  intro n
  induction n with
  | zero =>
    intro W _ h _ f
    have e1 : ∀ g : (∀ i : Fin 0, W i) → ℝ, ∑ x, g x = g default := fun g => Fintype.sum_unique g
    have e2 : Fintype.card (∀ i : Fin 0, W i) = 1 := Fintype.card_unique
    refine le_of_eq ?_
    simp only [mulVec, dotProduct, e1, e2, Matrix.of_apply, Finset.univ_eq_empty, Finset.prod_empty,
      Nat.cast_one, one_mul]
    ring
  | succ n ih =>
    intro W _ h hh
    refine IsContractionTwoFour.of_equiv (Fin.consEquiv W) (fun a b => ?_)
      ((hh 0).prod (ih fun i => hh i.succ))
    simp [Matrix.of_apply, Fin.prod_univ_succ, Fin.consEquiv]

/-- One factor, at a time with `ℓ exp (-2 t g) ≤ 1 / 4`. -/
lemma isContractionTwoFour_cardHeat {W : Type*} [Fintype W] [DecidableEq W] {w : W → W → ℝ}
    (hw : IsNetwork w) {g t : ℝ} (hg : GapAtLeast w g) (ht : 0 ≤ t)
    (hs : (Fintype.card W : ℝ) * Real.exp (-t * g) ^ 2 ≤ 1 / 4) :
    IsContractionTwoFour (cardHeat w t) := by
  intro f
  obtain ⟨x0⟩ : Nonempty W := hw.connected.nonempty
  set m : ℝ := (Fintype.card W : ℝ) with hm
  have hm0 : 0 < m := by
    have : Nonempty W := ⟨x0⟩
    rw [hm]; exact_mod_cast Fintype.card_pos
  have hcard : ∀ r : ℝ, ∑ _x : W, r = m * r := fun r => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set c : ℝ := (∑ x, f x) / m with hc
  set φ : W → ℝ := f - fun _ => c with hφ
  have hφ0 : ∑ x, φ x = 0 := by
    simp only [hφ, Pi.sub_apply, Finset.sum_sub_distrib, hcard]
    rw [hc]; field_simp; ring
  set v : ℝ := φ ⬝ᵥ φ with hv
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun x _ => mul_self_nonneg _
  have hff : f ⬝ᵥ f = m * c ^ 2 + v := by
    have h1 : ∀ x, f x * f x = c ^ 2 + 2 * c * φ x + φ x * φ x := by
      intro x; simp only [hφ, Pi.sub_apply]; ring
    simp only [dotProduct, h1, Finset.sum_add_distrib, ← Finset.mul_sum, hφ0, hcard, hv]
    ring
  set ψ : W → ℝ := cardHeat w t *ᵥ φ with hψ
  have hHf : ∀ x, (cardHeat w t *ᵥ f) x = c + ψ x := by
    intro x
    have h1 : f = (fun _ => c) + φ := by rw [hφ]; abel
    conv_lhs => rw [h1]
    rw [mulVec_add, Pi.add_apply]
    congr 1
    simp only [mulVec, dotProduct, ← Finset.sum_mul, sum_cardHeat, one_mul]
  have hψ0 : ∑ x, ψ x = 0 := by
    simp only [hψ, mulVec, dotProduct]
    rw [Finset.sum_comm]
    have h1 : ∀ y, ∑ x, cardHeat w t x y * φ y = φ y := by
      intro y
      rw [← Finset.sum_mul]
      have h2 : ∑ x, cardHeat w t x y = 1 := by
        rw [← sum_cardHeat w t y]
        exact Finset.sum_congr rfl fun x _ => (cardHeat_isSymm hw.symm t).apply y x
      rw [h2, one_mul]
    simp only [h1, hφ0]
  set q : ℝ := Real.exp (-t * g) ^ 2 with hq
  have hq0 : 0 ≤ q := sq_nonneg _
  have hψq : ∀ x, ψ x ^ 2 ≤ q * v := by
    intro x
    have h1 := heat_abs_le hw hg ht hφ0 x
    have h2 : ψ x ^ 2 ≤ (Real.exp (-t * g) * √(φ ⬝ᵥ φ)) ^ 2 := by
      rw [← sq_abs (ψ x)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [mul_pow, Real.sq_sqrt hv0] at h2
  have hpt : ∀ x, (c + ψ x) ^ 4 ≤ c ^ 4 + 4 * c ^ 3 * ψ x + (8 * c ^ 2 * (q * v) + 3 * (q * v) ^ 2) := by
    intro x
    have h1 : (c + ψ x) ^ 4 ≤ c ^ 4 + 4 * c ^ 3 * ψ x + (8 * c ^ 2 * ψ x ^ 2 + 3 * (ψ x ^ 2) ^ 2) := by
      nlinarith [sq_nonneg (ψ x * (c - ψ x))]
    refine h1.trans ?_
    have h2 := hψq x
    have h3 : (ψ x ^ 2) ^ 2 ≤ (q * v) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
    have h4 : 8 * c ^ 2 * ψ x ^ 2 ≤ 8 * c ^ 2 * (q * v) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hsum : ∑ x, (cardHeat w t *ᵥ f) x ^ 4 ≤
      m * (c ^ 4 + (8 * c ^ 2 * (q * v) + 3 * (q * v) ^ 2)) := by
    simp only [hHf]
    refine (Finset.sum_le_sum fun x _ => hpt x).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hψ0, hcard]
    ring
  have hmq : m * q ≤ 1 / 4 := hs
  have hmq0 : 0 ≤ m * q := mul_nonneg hm0.le hq0
  calc m * ∑ x, (cardHeat w t *ᵥ f) x ^ 4
      ≤ m * (m * (c ^ 4 + (8 * c ^ 2 * (q * v) + 3 * (q * v) ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum hm0.le
    _ = m ^ 2 * c ^ 4 + 8 * (m * c ^ 2 * v) * (m * q) + 3 * v ^ 2 * (m * q) ^ 2 := by ring
    _ ≤ m ^ 2 * c ^ 4 + 8 * (m * c ^ 2 * v) * (1 / 4) + 3 * v ^ 2 * (1 / 4) ^ 2 := by gcongr
    _ ≤ (m * c ^ 2 + v) ^ 2 := by nlinarith [sq_nonneg v]
    _ = (f ⬝ᵥ f) ^ 2 := by rw [hff]

/-! ### The chance to be in a set again -/

section Return

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The indicator of a set. -/
def ind (B : Finset X) : X → ℝ := fun x => if x ∈ B then 1 else 0

lemma ind_dotProduct (B : Finset X) (f : X → ℝ) : ind B ⬝ᵥ f = ∑ x ∈ B, f x := by
  simp [ind, dotProduct, Finset.sum_ite_mem]

lemma ind_dotProduct_mulVec (B : Finset X) (M : Matrix X X ℝ) :
    ind B ⬝ᵥ (M *ᵥ ind B) = ∑ x ∈ B, ∑ y ∈ B, M x y := by
  rw [ind_dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mulVec, dotProduct_comm, ind_dotProduct]

lemma ind_dotProduct_self (B : Finset X) : ind B ⬝ᵥ ind B = B.card := by
  rw [ind_dotProduct]
  simp [ind]

/-- After a time where the heat kernel maps `L²` to `L⁴`, a small set is left. -/
lemma return_pow_four_le {h : Matrix X X ℝ} (hh : IsContractionTwoFour h) (B : Finset X) :
    (Fintype.card X : ℝ) * (∑ x ∈ B, ∑ y ∈ B, h x y) ^ 4 ≤ (B.card : ℝ) ^ 5 := by
  set ψ := h *ᵥ ind B with hψ
  have h0 : ∑ x ∈ B, ∑ y ∈ B, h x y = ∑ x ∈ B, ψ x := by
    rw [← ind_dotProduct_mulVec, ind_dotProduct]
  have h1 : (∑ x ∈ B, ψ x) ^ 2 ≤ B.card * ∑ x ∈ B, ψ x ^ 2 := sq_sum_le_card_mul_sum_sq
  have h2 : (∑ x ∈ B, ψ x ^ 2) ^ 2 ≤ B.card * ∑ x ∈ B, (ψ x ^ 2) ^ 2 := sq_sum_le_card_mul_sum_sq
  have h3 : ∑ x ∈ B, (ψ x ^ 2) ^ 2 ≤ ∑ x, ψ x ^ 4 := by
    simp only [← pow_mul, Nat.reduceMul]
    exact Finset.sum_le_univ_sum_of_nonneg fun x => by positivity
  have h4 := hh (ind B)
  rw [ind_dotProduct_self] at h4
  have hb : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hN : (0 : ℝ) ≤ Fintype.card X := Nat.cast_nonneg _
  rw [h0]
  calc (Fintype.card X : ℝ) * (∑ x ∈ B, ψ x) ^ 4
      = Fintype.card X * ((∑ x ∈ B, ψ x) ^ 2) ^ 2 := by ring
    _ ≤ Fintype.card X * (B.card * ∑ x ∈ B, ψ x ^ 2) ^ 2 := by gcongr
    _ = Fintype.card X * ((B.card : ℝ) ^ 2 * (∑ x ∈ B, ψ x ^ 2) ^ 2) := by ring
    _ ≤ Fintype.card X * ((B.card : ℝ) ^ 2 * (B.card * ∑ x, ψ x ^ 4)) := by
        have h5 := h2.trans (mul_le_mul_of_nonneg_left h3 hb)
        gcongr
    _ = (B.card : ℝ) ^ 3 * (Fintype.card X * ∑ x, ψ x ^ 4) := by ring
    _ ≤ (B.card : ℝ) ^ 3 * ((B.card : ℝ)) ^ 2 := by gcongr
    _ = (B.card : ℝ) ^ 5 := by ring

/-- The chance to be in `B` again at time `t`, to the power `p`, is at most the chance at time `p t`. -/
lemma return_pow_le {w : X → X → ℝ} (hw : ∀ x y, w x y = w y x) (B : Finset X) (t : ℝ) (p : ℕ) :
    (∑ x ∈ B, ∑ y ∈ B, cardHeat w t x y) ^ p * B.card ≤
      (∑ x ∈ B, ∑ y ∈ B, cardHeat w (p * t) x y) * (B.card : ℝ) ^ p := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  obtain ⟨n, e, μ, he, hs⟩ := exists_eigenFamily_top (lapMatrix_isSymm hw)
  set a : Fin n → ℝ := fun j => (e j ⬝ᵥ ind B) ^ 2 / B.card with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => by positivity
  have ha1 : ∑ j, a j = 1 := by
    rw [ha, ← Finset.sum_div, ← dotProduct_self_eq_sum_sq he.orth (hs _), ind_dotProduct_self,
      div_self hb.ne']
  have hval : ∀ r : ℝ, ∑ x ∈ B, ∑ y ∈ B, cardHeat w r x y =
      B.card * ∑ j, a j * Real.exp (-r * μ j) := by
    intro r
    have h1 : IsEigenFamily (cardHeat w r) e fun j => Real.exp (-r * μ j) :=
      ⟨he.orth, fun j => cardHeat_mulVec_eig (he.eig j) r⟩
    rw [← ind_dotProduct_mulVec, energy_eq_sum h1 (hs _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ha]; field_simp
  have hjensen := Real.pow_arith_mean_le_arith_mean_pow Finset.univ a
    (fun j => Real.exp (-t * μ j)) (fun j _ => ha0 j) ha1 (fun j _ => (Real.exp_pos _).le) p
  have hpow : ∀ j, Real.exp (-t * μ j) ^ p = Real.exp (-(p * t) * μ j) := by
    intro j
    rw [← Real.exp_nat_mul]; congr 1; ring
  simp only [hpow] at hjensen
  rw [hval t, hval (p * t), mul_pow]
  calc (B.card : ℝ) ^ p * (∑ j, a j * Real.exp (-t * μ j)) ^ p * B.card
      ≤ (B.card : ℝ) ^ p * (∑ j, a j * Real.exp (-(p * t) * μ j)) * B.card := by gcongr
    _ = _ := by ring

end Return

/-- **Small sets expand.** Let `B` be a set of at most `η ^ (4 p) N` places of a product of networks with at most `ℓ`
places each, where `p u ≥ log (2 ℓ)`. Then a card that starts at a uniform place of `B` is in `B` again at the time
`u / g` with a probability of at most `η`. -/
theorem small_sets {n : ℕ} {W : Fin n → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    {w : ∀ i, W i → W i → ℝ} (hw : ∀ i, IsNetwork (w i)) {g : ℝ} (hg0 : 0 < g)
    (hg : ∀ i, GapAtLeast (w i) g) {ℓ : ℝ} (hℓ1 : 1 ≤ ℓ) (hℓ : ∀ i, (Fintype.card (W i) : ℝ) ≤ ℓ)
    {u : ℝ} (hu : 0 < u) {p : ℕ} (hp0 : 0 < p) (hp : Real.log (2 * ℓ) ≤ p * u) {η : ℝ} (hη : 0 ≤ η)
    (B : Finset (∀ i, W i)) (hB : (B.card : ℝ) ≤ η ^ (4 * p) * Fintype.card (∀ i, W i)) :
    ∑ x ∈ B, ∑ y ∈ B, cardHeat (productRates w) (u / g) x y ≤ η * B.card := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · simp
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hBne.card_pos
  set T : ℝ := p * (u / g) with hT
  have hT0 : 0 ≤ T := by positivity
  have hTg : T * g = p * u := by rw [hT]; field_simp
  have hfac : ∀ i, IsContractionTwoFour (cardHeat (w i) T) := by
    intro i
    refine isContractionTwoFour_cardHeat (hw i) (hg i) hT0 ?_
    have h1 : Real.exp (-T * g) ≤ (2 * ℓ)⁻¹ := by
      rw [neg_mul, hTg, Real.exp_neg]
      refine inv_anti₀ (by positivity) ?_
      calc 2 * ℓ = Real.exp (Real.log (2 * ℓ)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (p * u) := Real.exp_le_exp.2 hp
    calc (Fintype.card (W i) : ℝ) * Real.exp (-T * g) ^ 2 ≤ ℓ * ((2 * ℓ)⁻¹) ^ 2 := by
          have h2 := hℓ i
          gcongr
      _ = 1 / (4 * ℓ) := by field_simp; ring
      _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hprod : IsContractionTwoFour (cardHeat (productRates w) T) := by
    have h1 := isContractionTwoFour_pi hfac
    have h2 : (Matrix.of fun x y : ∀ i, W i => ∏ i, cardHeat (w i) T (x i) (y i)) =
        cardHeat (productRates w) T := by
      ext x y; rw [Matrix.of_apply, cardHeat_product hw]
    rwa [h2] at h1
  have h4 := return_pow_four_le hprod B
  have hpw := return_pow_le (productRates_symm hw) B (u / g) p
  set r : ℝ := ∑ x ∈ B, ∑ y ∈ B, cardHeat (productRates w) (u / g) x y with hr
  set R : ℝ := ∑ x ∈ B, ∑ y ∈ B, cardHeat (productRates w) T x y with hR
  have hnn : ∀ {s : ℝ}, 0 ≤ s → 0 ≤ ∑ x ∈ B, ∑ y ∈ B, cardHeat (productRates w) s x y := fun hs =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      cardHeat_nonneg (productRates_nonneg hw) hs x y
  have hr0 : 0 ≤ r := hnn (by positivity)
  have hR0 : 0 ≤ R := hnn hT0
  have hN : (0 : ℝ) < Fintype.card (∀ i, W i) := by
    obtain ⟨x, _⟩ := hBne
    have : Nonempty (∀ i, W i) := ⟨x⟩
    exact_mod_cast Fintype.card_pos
  -- `(r / b) ^ (4 p) ≤ (R / b) ^ 4 ≤ b / N ≤ η ^ (4 p)`
  have hRb : (R / B.card) ^ 4 ≤ η ^ (4 * p) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h5 : (Fintype.card (∀ i, W i) : ℝ) * R ^ 4 ≤
        Fintype.card (∀ i, W i) * (η ^ (4 * p) * (B.card : ℝ) ^ 4) := by
      refine h4.trans ?_
      calc (B.card : ℝ) ^ 5 = B.card * (B.card : ℝ) ^ 4 := by ring
        _ ≤ (η ^ (4 * p) * Fintype.card (∀ i, W i)) * (B.card : ℝ) ^ 4 := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h5 hN
  have hrb : (r / B.card) ^ p ≤ R / B.card := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hb]
    exact hpw
  have hfin : (r / B.card) ^ (4 * p) ≤ η ^ (4 * p) := by
    calc (r / B.card) ^ (4 * p) = ((r / B.card) ^ p) ^ 4 := by rw [← pow_mul, mul_comm]
      _ ≤ (R / B.card) ^ 4 := pow_le_pow_left₀ (by positivity) hrb 4
      _ ≤ _ := hRb
  have h6 : r / B.card ≤ η := le_of_pow_le_pow_left₀ (by omega) hη hfin
  rwa [div_le_iff₀ hb] at h6

end

end FullDeckCutoff
