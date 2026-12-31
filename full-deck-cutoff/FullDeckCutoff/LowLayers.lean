/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FullDeckCutoff.OneCard
public import FullDeckCutoff.Cards

/-!
# A few cards of the deck against independent cards

Let `S` be a set of `k` cards. A function in `pure S` depends on the places of these cards only. `lift S` turns it into
a function of `k` arbitrary places, equal to zero where two places agree, with the same norm.

* `independent_le`: the energy of `k` independent cards that jump with a kernel `Q` is at most the energy of the deck
  with the rates `Q`, plus `η k`, if no set of `k` places keeps more than the part `η` of its cards.
* `trace_pure_le`: with `Q` the heat kernel at time `s` and the inequality `HeatComparison`, the eigenvalues `λ j` of `L`
  on `pure S` satisfy `∑ j, exp (-2 T λ j) ≤ (exp (2 T η / s) Φ) ^ k`, where `Φ` is a sum over the nonzero eigenvalues of
  one card.
* `cardSum_le`: a bound for `Φ` by the trace of the heat kernel of one card.

All this holds for every network.
-/

@[expose] public section


set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix
open Equiv (Perm swap)

namespace FullDeckCutoff

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The inequality between the deck with the rates `w` and the deck whose rates are the heat kernel of one card. -/
def HeatComparison (w : V → V → ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ f : Perm V → ℝ,
    f ⬝ᵥ (deckLap (fun x y => cardHeat w s x y) *ᵥ f) ≤ s * (f ⬝ᵥ (deckLap w *ᵥ f))

/-! ### Functions of `k` places -/

section Lift

variable (S : Finset V)

/-- The places of the cards in `S`. -/
def places (σ : Perm V) : S → V := fun s => σ⁻¹ (s : V)

lemma places_injective (σ : Perm V) : Function.Injective (places S σ) := fun _ _ h =>
  Subtype.ext ((σ⁻¹).injective h)

/-- The number of permutations that fix every card in `S`. -/
def fixCount : ℝ := ∑ π : Perm V, if ∀ c ∈ S, π c = c then 1 else 0

lemma fixCount_pos : 0 < fixCount S :=
  Finset.sum_pos' (fun π _ => by split_ifs <;> norm_num) ⟨1, Finset.mem_univ _, by simp⟩

/-- A function of the deck as a function of the places of the cards in `S`. -/
def lift (f : Perm V → ℝ) (x : S → V) : ℝ :=
  (√(fixCount S))⁻¹ * ∑ σ, if places S σ = x then f σ else 0

lemma sum_lift_mul (f : Perm V → ℝ) (G : (S → V) → ℝ) :
    lift S f ⬝ᵥ G = (√(fixCount S))⁻¹ * ∑ σ, f σ * G (places S σ) := by
  simp only [dotProduct, lift, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => by simp [ite_mul]

lemma places_mul_eq_iff (π σ : Perm V) : places S (π * σ) = places S σ ↔ ∀ c ∈ S, π c = c := by
  constructor
  · intro h c hc
    have h1 : (π * σ)⁻¹ c = σ⁻¹ c := congrFun h ⟨c, hc⟩
    rw [_root_.mul_inv_rev, Perm.mul_apply] at h1
    have h2 : π⁻¹ c = c := (σ⁻¹).injective h1
    rw [Perm.inv_eq_iff_eq] at h2
    exact h2.symm
  · intro h
    funext s
    change (π * σ)⁻¹ (s : V) = σ⁻¹ (s : V)
    rw [_root_.mul_inv_rev, Perm.mul_apply]
    congr 1
    rw [Perm.inv_eq_iff_eq]
    exact (h s s.2).symm

variable {S}

lemma lift_places {f : Perm V → ℝ} (hf : f ∈ dependsOn S) (σ : Perm V) :
    lift S f (places S σ) = √(fixCount S) * f σ := by
  have h1 : (∑ τ, if places S τ = places S σ then f τ else 0) = fixCount S * f σ := by
    rw [fixCount, Finset.sum_mul]
    refine (Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun π => ?_).symm
    rw [Equiv.coe_mulRight, if_congr (places_mul_eq_iff S π σ) rfl rfl]
    split_ifs with h
    · rw [one_mul, mem_dependsOn.1 hf π h]
    · rw [zero_mul]
  have h2 : √(fixCount S) ≠ 0 := (Real.sqrt_pos.2 (fixCount_pos S)).ne'
  have h3 : √(fixCount S) * √(fixCount S) = fixCount S := Real.mul_self_sqrt (fixCount_pos S).le
  rw [lift, h1]
  nth_rewrite 2 [← h3]
  field_simp

lemma lift_eq_zero (f : Perm V → ℝ) {x : S → V} (hx : ¬ Function.Injective x) : lift S f x = 0 := by
  rw [lift, Finset.sum_eq_zero, mul_zero]
  intro σ _
  rw [if_neg]
  rintro rfl
  exact hx (places_injective S σ)

lemma lift_dotProduct (f : Perm V → ℝ) {f' : Perm V → ℝ} (hf' : f' ∈ dependsOn S) :
    lift S f ⬝ᵥ lift S f' = f ⬝ᵥ f' := by
  have h2 : √(fixCount S) ≠ 0 := (Real.sqrt_pos.2 (fixCount_pos S)).ne'
  rw [sum_lift_mul, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [lift_places hf']
  field_simp

/-- The card `s` jumps to the place of the card `d`. -/
lemma update_places (σ : Perm V) (s : S) {d : V} (hd : d ∉ S.erase s) :
    Function.update (places S σ) s (σ⁻¹ d) = places S (swap (s : V) d * σ) := by
  rw [Function.update_eq_iff]
  constructor
  · change σ⁻¹ d = (swap (s : V) d * σ)⁻¹ (s : V)
    rw [_root_.mul_inv_rev, Perm.mul_apply, Equiv.swap_inv, Equiv.swap_apply_left]
  · intro c hc
    change σ⁻¹ (c : V) = (swap (s : V) d * σ)⁻¹ (c : V)
    have h1 : (c : V) ≠ s := fun h => hc (Subtype.ext h)
    have h2 : (c : V) ≠ d := fun h => hd (h ▸ Finset.mem_erase.2 ⟨h1, c.2⟩)
    rw [_root_.mul_inv_rev, Perm.mul_apply, Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma update_places_not_injective (σ : Perm V) (s : S) {d : V} (hd : d ∈ S.erase s) :
    ¬ Function.Injective (Function.update (places S σ) s (σ⁻¹ d)) := by
  intro h
  obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hd
  have h3 : (⟨d, h2⟩ : S) ≠ s := fun h4 => h1 (congrArg Subtype.val h4)
  apply h3
  apply h
  rw [Function.update_of_ne h3, Function.update_self]
  rfl

end Lift

/-! ### Comparison with independent cards -/

/-- The energy of the deck, written with cards instead of places. -/
lemma deckLap_energy_cards (Q : V → V → ℝ) (f : Perm V → ℝ) :
    f ⬝ᵥ (deckLap Q *ᵥ f) =
      (1 / 2) * ∑ c, ∑ d, ∑ σ, Q (σ⁻¹ c) (σ⁻¹ d) * (f σ * (f σ - f (swap c d * σ))) := by
  have h1 : ∀ σ : Perm V, f σ * (deckLap Q *ᵥ f) σ =
      ∑ c, ∑ d, (1 / 2) * (Q (σ⁻¹ c) (σ⁻¹ d) * (f σ * (f σ - f (swap c d * σ)))) := by
    intro σ
    rw [deckLap_mulVec]
    have h2 : ∑ x, ∑ y, Q x y * (f σ - f (σ * swap x y)) =
        ∑ c, ∑ d, Q (σ⁻¹ c) (σ⁻¹ d) * (f σ - f (swap c d * σ)) := by
      refine Fintype.sum_equiv σ _ _ fun x => ?_
      refine Fintype.sum_equiv σ _ _ fun y => ?_
      rw [perm_inv_apply, perm_inv_apply, Equiv.mul_swap_eq_swap_mul]
    rw [h2]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  simp only [dotProduct, h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]

/-- The pairs with one card in `S` and one card outside give a part of the energy. -/
lemma sum_cross_le {B : V → V → ℝ} (h0 : ∀ c d, 0 ≤ B c d) (hs : ∀ c d, B c d = B d c) (S : Finset V) :
    ∑ s ∈ S, ∑ u ∈ Sᶜ, B s u ≤ (1 / 2) * ∑ c, ∑ d, B c d := by
  have hsplit : ∑ s ∈ S, ∑ u ∈ Sᶜ, B s u + ∑ u ∈ Sᶜ, ∑ s ∈ S, B u s ≤ ∑ c, ∑ d, B c d := by
    rw [← Finset.sum_add_sum_compl S fun c => ∑ d, B c d]
    refine add_le_add (Finset.sum_le_sum fun s _ => ?_) (Finset.sum_le_sum fun u _ => ?_)
    · exact Finset.sum_le_univ_sum_of_nonneg fun d => h0 s d
    · exact Finset.sum_le_univ_sum_of_nonneg fun d => h0 u d
  have hswap : ∑ u ∈ Sᶜ, ∑ s ∈ S, B u s = ∑ s ∈ S, ∑ u ∈ Sᶜ, B s u := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => hs u s
  rw [hswap] at hsplit
  linarith

section Independent

variable {S : Finset V} {Q : Matrix V V ℝ}

/-- The energy of independent cards is at most the energy of the deck, up to the pairs of places in small sets. -/
theorem independent_le (hQs : ∀ x y, Q x y = Q y x) (hQ0 : ∀ x y, 0 ≤ Q x y)
    (hQ1 : ∀ x, ∑ y, Q x y = 1) {η : ℝ}
    (hη : ∀ B : Finset V, B.card = S.card → ∑ x ∈ B, ∑ y ∈ B, Q x y ≤ η * B.card)
    {f : Perm V → ℝ} (hf : f ∈ dependsOn S) :
    lift S f ⬝ᵥ ((piSum fun _ : S => (1 - Q : Matrix V V ℝ)) *ᵥ lift S f) ≤
      f ⬝ᵥ (deckLap (fun x y => Q x y) *ᵥ f) + η * S.card * (f ⬝ᵥ f) := by
  set r : ℝ := √(fixCount S) with hr
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 (fixCount_pos S)).ne'
  set B : V → V → ℝ := fun c d => ∑ σ : Perm V,
    Q (σ⁻¹ c) (σ⁻¹ d) * (f σ * (f σ - f (swap c d * σ))) with hB
  -- `B` is symmetric and not negative
  have hBsq : ∀ c d, B c d = (1 / 2) * ∑ σ : Perm V,
      Q (σ⁻¹ c) (σ⁻¹ d) * (f σ - f (swap c d * σ)) ^ 2 := by
    intro c d
    have h1 : B c d = ∑ σ : Perm V,
        Q (σ⁻¹ c) (σ⁻¹ d) * (f (swap c d * σ) * (f (swap c d * σ) - f σ)) := by
      simp only [hB]
      rw [← sum_mul_left (swap c d) fun σ : Perm V =>
        Q (σ⁻¹ c) (σ⁻¹ d) * (f σ * (f σ - f (swap c d * σ)))]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Equiv.swap_mul_self_mul, _root_.mul_inv_rev, Perm.mul_apply, Perm.mul_apply, Equiv.swap_inv,
        Equiv.swap_apply_left, Equiv.swap_apply_right, hQs]
    have h2 : B c d + B c d = ∑ σ : Perm V,
        Q (σ⁻¹ c) (σ⁻¹ d) * (f σ - f (swap c d * σ)) ^ 2 := by
      nth_rewrite 2 [h1]
      simp only [hB]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ => by ring
    linarith
  have hB0 : ∀ c d, 0 ≤ B c d := fun c d => by
    rw [hBsq]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun σ _ => mul_nonneg (hQ0 _ _) (sq_nonneg _))
  have hBs : ∀ c d, B c d = B d c := fun c d => by
    simp only [hB]
    exact Finset.sum_congr rfl fun σ _ => by rw [hQs, Equiv.swap_comm]
  have hdeck : ∑ s ∈ S, ∑ u ∈ Sᶜ, B s u ≤ f ⬝ᵥ (deckLap (fun x y => Q x y) *ᵥ f) := by
    rw [deckLap_energy_cards]
    exact sum_cross_le hB0 hBs S
  -- the energy of the independent cards
  have hval : ∀ σ : Perm V, ((piSum fun _ : S => (1 - Q : Matrix V V ℝ)) *ᵥ lift S f) (places S σ) =
      r * ∑ s ∈ S, (∑ u ∈ Sᶜ, Q (σ⁻¹ s) (σ⁻¹ u) * (f σ - f (swap s u * σ)) +
        ∑ d ∈ S.erase s, Q (σ⁻¹ s) (σ⁻¹ d) * f σ) := by
    intro σ
    rw [piSum_mulVec, Finset.mul_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun s _ => ?_
    -- all jumps of the card `s`
    have h1 : ∑ z, (1 - Q : Matrix V V ℝ) (places S σ s) z *
        lift S f (Function.update (places S σ) s z) =
        lift S f (places S σ) - ∑ z, Q (places S σ s) z *
          lift S f (Function.update (places S σ) s z) := by
      simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Function.update_eq_self]
    have h2 : ∑ z, Q (places S σ s) z * lift S f (Function.update (places S σ) s z) =
        ∑ d, Q (σ⁻¹ s) (σ⁻¹ d) * lift S f (Function.update (places S σ) s (σ⁻¹ d)) :=
      (Fintype.sum_equiv σ⁻¹ _ _ fun d => rfl).symm
    have h3 : lift S f (places S σ) = ∑ d, Q (σ⁻¹ s) (σ⁻¹ d) * (r * f σ) := by
      rw [← Finset.sum_mul, lift_places hf]
      have h4 : ∑ d, Q (σ⁻¹ s) (σ⁻¹ d) = 1 := by
        rw [← hQ1 (σ⁻¹ s)]
        exact Fintype.sum_equiv σ⁻¹ _ _ fun d => rfl
      rw [h4, one_mul]
    rw [h1, h2, h3, ← Finset.sum_sub_distrib]
    have h5 : ∀ d, Q (σ⁻¹ s) (σ⁻¹ d) * (r * f σ) -
        Q (σ⁻¹ s) (σ⁻¹ d) * lift S f (Function.update (places S σ) s (σ⁻¹ d)) =
        r * (Q (σ⁻¹ s) (σ⁻¹ d) * (f σ - if d ∈ S.erase s then 0 else f (swap (s : V) d * σ))) := by
      intro d
      split_ifs with hd
      · rw [lift_eq_zero f (update_places_not_injective σ s hd)]; ring
      · rw [update_places σ s hd, lift_places hf]; ring
    simp only [h5]
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_compl_add_sum S, ← Finset.add_sum_erase S _ s.2]
    congr 1
    · refine Finset.sum_congr rfl fun d hd => ?_
      rw [if_neg fun h => (Finset.mem_compl.1 hd) (Finset.mem_of_mem_erase h)]
    · have h6 : swap (s : V) (s : V) * σ = σ := by rw [Equiv.swap_self]; rfl
      rw [if_neg (Finset.notMem_erase _ _), h6, sub_self, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun d hd => by rw [if_pos hd, sub_zero]
  have hind : lift S f ⬝ᵥ ((piSum fun _ : S => (1 - Q : Matrix V V ℝ)) *ᵥ lift S f) =
      ∑ s ∈ S, ∑ u ∈ Sᶜ, B s u +
        ∑ σ : Perm V, f σ ^ 2 * ∑ s ∈ S, ∑ d ∈ S.erase s, Q (σ⁻¹ s) (σ⁻¹ d) := by
    have h1 : ∑ s ∈ S, ∑ u ∈ Sᶜ, B s u = ∑ σ : Perm V, ∑ s ∈ S, ∑ u ∈ Sᶜ,
        Q (σ⁻¹ s) (σ⁻¹ u) * (f σ * (f σ - f (swap s u * σ))) := by
      simp only [hB]
      exact sum_rotate _ _ _ _
    rw [sum_lift_mul, h1, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hval σ, ← hr]
    have h2 : r⁻¹ * (f σ * (r * ∑ s ∈ S, (∑ u ∈ Sᶜ, Q (σ⁻¹ s) (σ⁻¹ u) * (f σ - f (swap s u * σ)) +
        ∑ d ∈ S.erase s, Q (σ⁻¹ s) (σ⁻¹ d) * f σ))) =
        f σ * ∑ s ∈ S, (∑ u ∈ Sᶜ, Q (σ⁻¹ s) (σ⁻¹ u) * (f σ - f (swap s u * σ)) +
        ∑ d ∈ S.erase s, Q (σ⁻¹ s) (σ⁻¹ d) * f σ) := by
      field_simp
    rw [h2, Finset.sum_add_distrib, mul_add]
    congr 1
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => by ring
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => by ring
  -- the pairs of places in a small set
  have hsmall : ∀ σ : Perm V, ∑ s ∈ S, ∑ d ∈ S.erase s, Q (σ⁻¹ s) (σ⁻¹ d) ≤ η * S.card := by
    intro σ
    have hinj : ∀ x ∈ S, ∀ y ∈ S, σ⁻¹ x = σ⁻¹ y → x = y := fun x _ y _ h => (σ⁻¹).injective h
    have hcard : (S.image fun s => σ⁻¹ s).card = S.card :=
      Finset.card_image_of_injective S (σ⁻¹).injective
    have h1 := hη (S.image fun s => σ⁻¹ s) hcard
    rw [hcard, Finset.sum_image hinj] at h1
    refine le_trans (Finset.sum_le_sum fun s _ => ?_) h1
    rw [Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun d _ _ => hQ0 _ _
  rw [hind]
  refine add_le_add hdeck ?_
  calc ∑ σ : Perm V, f σ ^ 2 * ∑ s ∈ S, ∑ d ∈ S.erase s, Q (σ⁻¹ s) (σ⁻¹ d)
      ≤ ∑ σ : Perm V, f σ ^ 2 * (η * S.card) :=
        Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hsmall σ) (sq_nonneg _)
    _ = η * S.card * (f ⬝ᵥ f) := by
        rw [← Finset.sum_mul, mul_comm]
        simp only [dotProduct, sq]

end Independent

/-! ### The trace over the functions of `k` cards -/

/-- The sum over the nonzero eigenvalues `μ i` of one card. -/
def cardSum {n : ℕ} (μ : Fin n → ℝ) (s a : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter fun i => μ i ≠ 0, Real.exp (-(a * (1 - Real.exp (-s * μ i))))

lemma cardSum_nonneg {n : ℕ} (μ : Fin n → ℝ) (s a : ℝ) : 0 ≤ cardSum μ s a :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem trace_pure_le {w : V → V → ℝ} (hw : IsNetwork w) (hH : HeatComparison w) {n : ℕ}
    {e : Fin n → V → ℝ} {μ : Fin n → ℝ} (he : IsEigenFamily (lapMatrix w) e μ)
    (hes : ∀ f, f ∈ Submodule.span ℝ (Set.range e)) {s T η : ℝ} (hs : 0 < s) (hT : 0 ≤ T)
    {S : Finset V}
    (hη : ∀ B : Finset V, B.card = S.card → ∑ x ∈ B, ∑ y ∈ B, cardHeat w s x y ≤ η * B.card)
    {k : ℕ} {v : Fin k → Perm V → ℝ} {ν : Fin k → ℝ} (hv : IsEigenFamily (deckLap w) v ν)
    (hvS : ∀ j, v j ∈ pure S) :
    ∑ j, Real.exp (-(2 * T) * ν j) ≤
      (Real.exp (2 * T / s * η) * cardSum μ s (2 * T / s)) ^ S.card := by
  classical
  set a : ℝ := 2 * T / s with ha
  have ha0 : 0 ≤ a := by positivity
  have has : a * s = 2 * T := by rw [ha]; field_simp
  set Q : Matrix V V ℝ := cardHeat w s with hQ
  have hdep : ∀ j, v j ∈ dependsOn S := fun j => (mem_pure.1 (hvS j)).1
  -- the eigenvectors for `k` independent cards
  have h1 : ∀ _ : S, IsEigenFamily (a • (1 - Q) : Matrix V V ℝ) e
      (fun i => a * (1 - Real.exp (-s * μ i))) := by
    intro _
    refine ⟨he.orth, fun i => ?_⟩
    rw [Matrix.smul_mulVec, sub_mulVec, one_mulVec, hQ, cardHeat_mulVec_eig (he.eig i)]
    ext x
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hA := isEigenFamily_piFun h1
  have hAs := piFun_span h1 fun _ => hes
  have hAeq : (piSum fun _ : S => (a • (1 - Q) : Matrix V V ℝ)) =
      a • piSum fun _ : S => (1 - Q : Matrix V V ℝ) := by
    ext x y
    simp only [piSum, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  set K : Finset (S → Fin n) := Fintype.piFinset fun _ => Finset.univ.filter fun i => μ i ≠ 0 with hK
  -- a function in `pure S` is orthogonal to the products with a constant factor
  have horth : ∀ j, ∀ ω ∉ K, piFun (fun _ : S => e) ω ⬝ᵥ lift S (v j) = 0 := by
    intro j ω hω
    have h2 : ∃ s0 : S, μ (ω s0) = 0 := by
      by_contra hall
      push Not at hall
      exact hω (Fintype.mem_piFinset.2 fun c => Finset.mem_filter.2 ⟨Finset.mem_univ _, hall c⟩)
    obtain ⟨s0, hs0⟩ := h2
    have hconst : ∀ x y, e (ω s0) x = e (ω s0) y :=
      hw.const_of_lap_eq_zero (by rw [he.eig, hs0, zero_smul])
    have hG : (fun σ => piFun (fun _ : S => e) ω (places S σ)) ∈ dependsOn (S.erase s0) := by
      refine mem_dependsOn.2 fun π hπ σ => ?_
      refine Finset.prod_congr rfl fun c _ => ?_
      by_cases hc : c = s0
      · rw [hc]; exact hconst _ _
      · have h3 : π (c : V) = c :=
          hπ c (Finset.mem_erase.2 ⟨fun h => hc (Subtype.ext h), c.2⟩)
        have h4 : places S (π * σ) c = places S σ c := by
          change (π * σ)⁻¹ (c : V) = σ⁻¹ (c : V)
          rw [_root_.mul_inv_rev, Perm.mul_apply]
          congr 1
          rw [Perm.inv_eq_iff_eq]
          exact h3.symm
        rw [h4]
    rw [dotProduct_comm, sum_lift_mul]
    have h5 := (mem_pure.1 (hvS j)).2 s0 s0.2 _ hG
    rw [show (∑ σ, v j σ * piFun (fun _ : S => e) ω (places S σ)) = 0 from h5, mul_zero]
  have hg : ∀ i j, lift S (v i) ⬝ᵥ lift S (v j) = if i = j then 1 else 0 := fun i j => by
    rw [lift_dotProduct _ (hdep j), hv.orth]
  have hpeierls := sum_exp_neg_energy_le hA hAs K hg horth
  -- the right side is a power
  have hprod : ∑ ω ∈ K, Real.exp (-∑ c : S, a * (1 - Real.exp (-s * μ (ω c)))) =
      cardSum μ s a ^ S.card := by
    have h2 : cardSum μ s a ^ S.card = ∏ _c : S, cardSum μ s a := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [h2]
    simp only [cardSum]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
  rw [hprod] at hpeierls
  -- the eigenvalues
  have hν : ∀ j, Real.exp (-(2 * T) * ν j) ≤ Real.exp (a * η) ^ S.card *
      Real.exp (-(lift S (v j) ⬝ᵥ ((piSum fun _ : S => (a • (1 - Q) : Matrix V V ℝ)) *ᵥ
        lift S (v j)))) := by
    intro j
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 := independent_le (S := S) (Q := Q) (η := η)
      (fun x y => (cardHeat_isSymm hw.symm s).apply y x) (cardHeat_nonneg hw.nonneg hs.le)
      (sum_cardHeat w s) hη (hdep j)
    have h3 := hH s hs.le (v j)
    have h4 : v j ⬝ᵥ v j = 1 := by rw [hv.orth, if_pos rfl]
    have h5 : v j ⬝ᵥ (deckLap w *ᵥ v j) = ν j := by
      rw [hv.eig, dotProduct_smul, h4, smul_eq_mul, mul_one]
    rw [h5] at h3
    rw [h4, mul_one] at h2
    rw [hAeq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h6 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add h3 le_rfl)) ha0
    have h7 : a * (s * ν j + η * S.card) = 2 * T * ν j + S.card * (a * η) := by
      rw [← has]; ring
    rw [h7] at h6
    linarith
  calc ∑ j, Real.exp (-(2 * T) * ν j)
      ≤ ∑ j, Real.exp (a * η) ^ S.card *
        Real.exp (-(lift S (v j) ⬝ᵥ ((piSum fun _ : S => (a • (1 - Q) : Matrix V V ℝ)) *ᵥ
          lift S (v j)))) := Finset.sum_le_sum fun j _ => hν j
    _ ≤ Real.exp (a * η) ^ S.card * cardSum μ s a ^ S.card := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hpeierls (by positivity)
    _ = _ := by rw [mul_pow]

/-! ### The sum over the eigenvalues of one card -/

/-- The nonzero eigenvalues contribute at most `θ` to the trace of the heat kernel, if the trace is at most `1 + θ`. -/
lemma sum_exp_nonzero_le {w : V → V → ℝ} [Nonempty V] {n : ℕ} {e : Fin n → V → ℝ} {μ : Fin n → ℝ}
    (hw : ∀ x y, w x y = w y x) (he : IsEigenFamily (lapMatrix w) e μ)
    (hes : ∀ f, f ∈ Submodule.span ℝ (Set.range e)) {t θ : ℝ} (ht : trace (cardHeat w t) ≤ 1 + θ) :
    ∑ i ∈ Finset.univ.filter fun i => μ i ≠ 0, Real.exp (-t * μ i) ≤ θ := by
  have h1 : trace (cardHeat w t) = ∑ i, Real.exp (-t * μ i) := by
    have h2 : IsEigenFamily (-t • lapMatrix w) e fun i => -t * μ i :=
      ⟨he.orth, fun i => by rw [Matrix.smul_mulVec, he.eig, smul_smul]⟩
    exact trace_exp_eq_sum h2 hes
  -- some eigenvalue is zero
  have h3 : ∃ i, μ i = 0 := by
    by_contra hall
    push Not at hall
    have h4 : ∀ i, e i ⬝ᵥ (fun _ => (1 : ℝ)) = 0 := by
      intro i
      have h5 := dotProduct_mulVec_comm (lapMatrix_isSymm hw) (e i) fun _ => (1 : ℝ)
      rw [he.eig, lapMatrix_mulVec_const, dotProduct_zero, smul_dotProduct, smul_eq_mul] at h5
      exact (mul_eq_zero.1 h5).resolve_left (hall i)
    have h6 := congrFun (eq_sum_of_mem_span he.orth (hes fun _ => (1 : ℝ))) (Classical.arbitrary V)
    simp [h4] at h6
  obtain ⟨i0, hi0⟩ := h3
  have h4 : 1 ≤ ∑ i ∈ Finset.univ.filter fun i => ¬ μ i ≠ 0, Real.exp (-t * μ i) := by
    have h5 := Finset.single_le_sum (s := Finset.univ.filter fun i => ¬ μ i ≠ 0)
      (f := fun i => Real.exp (-t * μ i)) (fun i _ => (Real.exp_pos _).le) (a := i0) (by simp [hi0])
    simpa [hi0] using h5
  have h5 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => μ i ≠ 0)
    fun i => Real.exp (-t * μ i)
  rw [h1, ← h5] at ht
  linarith

/-- The number of eigenvectors in a family that spans everything. -/
lemma card_eigenFamily {n : ℕ} {e : Fin n → V → ℝ} {μ : Fin n → ℝ} {A : Matrix V V ℝ}
    (he : IsEigenFamily A e μ) (hes : ∀ f, f ∈ Submodule.span ℝ (Set.range e)) :
    (n : ℝ) = Fintype.card V := by
  have h1 := trace_eq_sum_dotProduct he.orth hes (1 : Matrix V V ℝ)
  simp only [one_mulVec, he.orth, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Matrix.trace_one] at h1
  exact h1.symm

/-- A bound for the sum over the nonzero eigenvalues, from the trace of the heat kernel at the time `r s`. -/
theorem cardSum_le {w : V → V → ℝ} [Nonempty V] (hw : IsNetwork w) {g : ℝ} (hg : GapAtLeast w g)
    {n : ℕ} {e : Fin n → V → ℝ} {μ : Fin n → ℝ} (he : IsEigenFamily (lapMatrix w) e μ)
    (hes : ∀ f, f ∈ Submodule.span ℝ (Set.range e)) {s a r θ : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (hr : 0 ≤ r) (hθ : trace (cardHeat w (r * s)) ≤ 1 + θ) :
    cardSum μ s a ≤ θ * (Real.exp (4 * (s * g) * r) * Real.exp (-(a * (1 - Real.exp (-(s * g)))))) +
      Fintype.card V * Real.exp (-(a * (1 - Real.exp (-(4 * (s * g)))))) := by
  set A := Real.exp (4 * (s * g) * r) * Real.exp (-(a * (1 - Real.exp (-(s * g))))) with hA
  set C := Real.exp (-(a * (1 - Real.exp (-(4 * (s * g)))))) with hC
  have hne : ∀ i, e i ≠ 0 := fun i h0 => by
    have h := he.orth i i
    rw [h0, dotProduct_zero, if_pos rfl] at h
    exact zero_ne_one h
  have hterm : ∀ i ∈ Finset.univ.filter fun i => μ i ≠ 0,
      Real.exp (-(a * (1 - Real.exp (-s * μ i)))) ≤ A * Real.exp (-(r * s) * μ i) + C := by
    intro i hi
    have hμ : g ≤ μ i := hg (e i) (μ i) (hne i) (he.eig i) (Finset.mem_filter.1 hi).2
    rcases le_total (4 * (s * g)) (s * μ i) with h | h
    · have h1 : Real.exp (-(a * (1 - Real.exp (-s * μ i)))) ≤ C := by
        refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ ha))
        have h2 : Real.exp (-s * μ i) ≤ Real.exp (-(4 * (s * g))) := Real.exp_le_exp.2 (by linarith)
        linarith
      have h3 : 0 ≤ A * Real.exp (-(r * s) * μ i) := by positivity
      linarith
    · have h1 : Real.exp (-(a * (1 - Real.exp (-s * μ i)))) ≤
          Real.exp (-(a * (1 - Real.exp (-(s * g))))) := by
        refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ ha))
        have h2 : Real.exp (-s * μ i) ≤ Real.exp (-(s * g)) :=
          Real.exp_le_exp.2 (by nlinarith)
        linarith
      have h2 : 1 ≤ Real.exp (4 * (s * g) * r) * Real.exp (-(r * s) * μ i) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        nlinarith
      have h3 : A * Real.exp (-(r * s) * μ i) =
          Real.exp (-(a * (1 - Real.exp (-(s * g))))) *
            (Real.exp (4 * (s * g) * r) * Real.exp (-(r * s) * μ i)) := by rw [hA]; ring
      have h4 : 0 ≤ C := (Real.exp_pos _).le
      have h5 := le_mul_of_one_le_right
        (Real.exp_pos (-(a * (1 - Real.exp (-(s * g)))))).le h2
      rw [h3]
      linarith
  have hsum := sum_exp_nonzero_le hw.symm he hes hθ
  calc cardSum μ s a
      ≤ ∑ i ∈ Finset.univ.filter fun i => μ i ≠ 0, (A * Real.exp (-(r * s) * μ i) + C) :=
        Finset.sum_le_sum hterm
    _ = A * ∑ i ∈ Finset.univ.filter fun i => μ i ≠ 0, Real.exp (-(r * s) * μ i) +
        (Finset.univ.filter fun i => μ i ≠ 0).card * C := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ A * θ + Fintype.card V * C := by
        refine add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity))
          (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        rw [← card_eigenFamily he hes]
        have h1 := Finset.card_filter_le (Finset.univ : Finset (Fin n)) fun i => μ i ≠ 0
        rw [Finset.card_univ, Fintype.card_fin] at h1
        exact_mod_cast h1
    _ = _ := by ring

/-! ### All layers together -/

/-- The trace is at most the sum over the pure functions of at most `K` cards and over the high layers. -/
theorem returnTrace_le_layers (w : V → V → ℝ) (T : ℝ) (K : ℕ) {b C : ℝ} (hb : 0 ≤ b)
    (hlow : ∀ S : Finset V, S.card ≤ K → ∀ (n : ℕ) (v : Fin n → Perm V → ℝ) (ν : Fin n → ℝ),
      IsEigenFamily (deckLap w) v ν → (∀ j, v j ∈ pure S) →
        ∑ j, Real.exp (-(2 * T) * ν j) ≤ b ^ S.card)
    (hhigh : ∀ (n : ℕ) (v : Fin n → Perm V → ℝ) (ν : Fin n → ℝ),
      IsEigenFamily (deckLap w) v ν → (∀ j, v j ∈ highLayers V K) →
        ∑ j, Real.exp (-(2 * T) * ν j) ≤ C) :
    returnTrace w T ≤ Real.exp (Fintype.card V * b) + C := by
  classical
  choose n v ν hv hvS hspan using fun S : Finset V =>
    exists_eigenFamily (deckLap_isSymm w) (pure S) fun f hf => mulVec_mem_pure w hf
  obtain ⟨m, u, κ, hu, huK, huspan⟩ :=
    exists_eigenFamily (deckLap_isSymm w) (highLayers V K) fun f hf => mulVec_mem_highLayers w hf
  obtain ⟨p, e, μ, he, hes⟩ := exists_eigenFamily_top (deckLap_isSymm w)
  -- all these eigenvectors together
  let I := (Σ S : {S : Finset V // S.card ≤ K}, Fin (n S)) ⊕ Fin m
  let β : I → Perm V → ℝ := Sum.elim (fun i => v i.1 i.2) u
  let ξ : I → ℝ := Sum.elim (fun i => ν i.1 i.2) κ
  have hβ : ∀ i, deckLap w *ᵥ β i = ξ i • β i := by
    rintro (i | i)
    · exact (hv i.1).eig i.2
    · exact hu.eig i
  have hβspan : ∀ f, f ∈ Submodule.span ℝ (Set.range β) := by
    have hle : (⨆ T : {T : Finset V // T.card ≤ K}, pure (T : Finset V)) ⊔ highLayers V K ≤
        Submodule.span ℝ (Set.range β) := by
      refine sup_le (iSup_le fun S => ?_) ?_
      · refine (hspan S).trans (Submodule.span_le.2 ?_)
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨Sum.inl ⟨S, j⟩, rfl⟩
      · refine huspan.trans (Submodule.span_le.2 ?_)
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨Sum.inr j, rfl⟩
    exact fun f => hle (mem_iSup_pure_sup_highLayers K f)
  have htrace : returnTrace w T = ∑ j, Real.exp (-(2 * T) * μ j) := by
    have h1 : IsEigenFamily (-(2 * T) • deckLap w) e fun j => -(2 * T) * μ j :=
      ⟨he.orth, fun j => by rw [Matrix.smul_mulVec, he.eig, smul_smul]⟩
    exact trace_exp_eq_sum h1 hes
  have h1 := sum_le_sum_of_mem_span (deckLap_isSymm w) he hβ (fun j => hβspan (e j))
    (φ := fun t => Real.exp (-(2 * T) * t)) fun t => (Real.exp_pos _).le
  rw [htrace]
  refine h1.trans ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  refine add_le_add ?_ (hhigh m u κ hu huK)
  calc ∑ S : {S : Finset V // S.card ≤ K}, ∑ j, Real.exp (-(2 * T) * ν S j)
      ≤ ∑ S : {S : Finset V // S.card ≤ K}, b ^ (S : Finset V).card :=
        Finset.sum_le_sum fun S _ => hlow S S.2 _ _ _ (hv S) (hvS S)
    _ ≤ ∑ S : Finset V, b ^ S.card := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun S : Finset V => S.card ≤ K)
          (fun S => by simp) fun S : Finset V => b ^ S.card]
        exact Finset.sum_le_univ_sum_of_nonneg fun S => by positivity
    _ = (b + 1) ^ Fintype.card V := by
        rw [← Fintype.sum_pow_mul_eq_add_pow V b 1]
        simp
    _ ≤ Real.exp b ^ Fintype.card V := by
        gcongr
        exact Real.add_one_le_exp b
    _ = Real.exp (Fintype.card V * b) := by rw [← Real.exp_nat_mul]

end

end FullDeckCutoff
