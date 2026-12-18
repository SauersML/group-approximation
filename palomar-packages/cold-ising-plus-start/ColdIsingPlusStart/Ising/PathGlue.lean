/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.ConditionalMeans

/-!
# Two families of paths of sets, one after the other

`Bubbles.sum_paths_le_of_labels` compares conditional means along paths of sets whose steps have
labels.  Often such a path is made of two parts, for which the conditions are proved separately.
Here the two parts are joined.

* `Labelled`: the conditions of `sum_paths_le_of_labels` for a family of paths, with one number `K`.
* `Labelled.sum_le`: what this theorem gives for the family.
* `Labelled.mono`: the number may be increased.
* `joined`: first one sequence, then the other one.
* `Labelled.glue`: **if each path of the second family begins where the path of the first family
  with the same index ends, the joined paths satisfy the same conditions**, with the number
  `(K₁ + 1) * (K₂ + 1)`.  The labels of the two parts are kept apart.  In each part the loss of
  probability is measured from the beginning of this part.
* `joined_first`, `joined_last`: where the joined paths begin and end.
-/

@[expose] public section

set_option autoImplicit false

namespace Bubbles

open Contours

variable {d : ℕ}

/-! ## 1. Families of paths with labels -/

section Families

variable {ι Lab : Type*}

open scoped Classical in
/-- **Paths of sets whose steps have labels.**  The path `i` leads from `U i 0` to `U i (len i)`.
In each step the set stays the same or changes at one site.  The number `K` bounds the lengths, the
loss of probability, and the numbers of steps, labels and sets that are counted in the last three
conditions. -/
structure Labelled (β : ℝ) (η : Site d → ZMod 2) (Λ : Finset (Site d)) (s : Finset ι) (K : ℕ)
    (len : ι → ℕ) (U : ι → ℕ → Finset (Site d)) (v : ι → ℕ → Site d) (label : ι → ℕ → Lab) :
    Prop where
  short : ∀ i ∈ s, len i ≤ K
  inside : ∀ i ∈ s, ∀ j ≤ len i, U i j ⊆ Λ
  step : ∀ i ∈ s, ∀ j < len i, U i (j + 1) = U i j ∨
    v i j ∈ Λ ∧ U i (j + 1) = symmDiff (U i j) {v i j}
  mass : ∀ i ∈ s, ∀ j ≤ len i, massOf β η Λ (U i 0) ≤ K * massOf β η Λ (U i j)
  /-- At most `K` steps have a given label and begin at a given set; the same for the ends. -/
  starts : ∀ r : ℕ, r ≤ 1 → ∀ (l : Lab) (V : Finset (Site d)),
    ((s.sigma fun i ↦ Finset.range (len i)).filter fun q ↦
      label q.1 q.2 = l ∧ U q.1 (q.2 + r) = V).card ≤ K
  /-- At most `K` labels belong to steps that change a given site. -/
  labels : ∀ x ∈ Λ, (((s.sigma fun i ↦ Finset.range (len i)).filter fun q ↦
    U q.1 (q.2 + 1) ≠ U q.1 q.2 ∧ v q.1 q.2 = x).image fun q ↦ label q.1 q.2).card ≤ K
  /-- A configuration contains at most `K` of the sets at which the steps with a given label begin;
  the same for the ends. -/
  sets : ∀ r : ℕ, r ≤ 1 → ∀ W ⊆ Λ, ∀ l : Lab,
    (((s.sigma fun i ↦ Finset.range (len i)).filter fun q ↦
      label q.1 q.2 = l ∧ Carries η W (U q.1 (q.2 + r))).image fun q ↦ U q.1 (q.2 + r)).card ≤ K

variable {β : ℝ} {η : Site d → ZMod 2} {Λ : Finset (Site d)} {s : Finset ι} {K : ℕ} {len : ι → ℕ}
  {U : ι → ℕ → Finset (Site d)} {v : ι → ℕ → Site d} {label : ι → ℕ → Lab}

/-- The theorem on paths with labels, for a family in this form. -/
theorem Labelled.sum_le (h : Labelled β η Λ s K len U v label) (hd : 2 ≤ d) (hβ : coldFrom d ≤ β)
    (hΛ : Escapes η Λ) {f : Finset (Site d) → ℝ} {a b : ℝ} (hf : ∀ W ⊆ Λ, a ≤ f W ∧ f W ≤ b)
    {n : ℕ} (hn : 2 * d ≤ n) :
    ∑ i ∈ s, massOf β η Λ (U i 0) *
        (meanOf β η Λ f (U i 0) - meanOf β η Λ f (U i (len i))) ^ 2 ≤
      6 * (K : ℝ) ^ 5 * (6 * (Λ.card : ℝ) ^ 3 * Real.exp (3 * β * n) * flipEnergy β η Λ f +
        2 * (Λ.card : ℝ) ^ 2 * Real.exp (-(β - coldFrom d) * n) * (b - a) ^ 2) :=
  sum_paths_le_of_labels hd hβ hΛ hf hn s label h.short h.inside h.step h.mass h.starts h.labels
    h.sets

theorem Labelled.mono (h : Labelled β η Λ s K len U v label) {K' : ℕ} (hK : K ≤ K') :
    Labelled β η Λ s K' len U v label where
  short i hi := (h.short i hi).trans hK
  inside := h.inside
  step := h.step
  mass i hi j hj := (h.mass i hi j hj).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hK) (massOf_pos _).le)
  starts r hr l V := (h.starts r hr l V).trans hK
  labels x hx := (h.labels x hx).trans hK
  sets r hr W hW l := (h.sets r hr W hW l).trans hK

theorem mem_steps {m : ι → ℕ} {q : (_ : ι) × ℕ} :
    q ∈ s.sigma (fun i ↦ Finset.range (m i)) ↔ q.1 ∈ s ∧ q.2 < m q.1 := by
  rw [Finset.mem_sigma, Finset.mem_range]

end Families

/-! ## 2. Joining two sequences -/

section Joined

variable {ι α : Type*} {m : ι → ℕ} {x y : ι → ℕ → α} {i : ι}

/-- The first `m i` terms of `x i`, and then the terms of `y i`. -/
def joined (m : ι → ℕ) (x y : ι → ℕ → α) (i : ι) (j : ℕ) : α :=
  if j < m i then x i j else y i (j - m i)

theorem joined_lt {j : ℕ} (h : j < m i) : joined m x y i j = x i j := ite_eq_left h

theorem joined_add (r : ℕ) : joined m x y i (m i + r) = y i r := by
  have h : ¬ m i + r < m i := by omega
  unfold joined
  rw [ite_eq_right h, Nat.add_sub_cancel_left]

/-- If the second sequence begins with the last term of the first one, this holds for the last term
too. -/
theorem joined_le (hxy : x i (m i) = y i 0) {j : ℕ} (h : j ≤ m i) : joined m x y i j = x i j := by
  rcases Nat.lt_or_ge j (m i) with h' | h'
  · exact joined_lt h'
  · have e : j = m i + 0 := by omega
    rw [e, joined_add, Nat.add_zero, hxy]

/-- The joined sequence begins with the first term of the first sequence. -/
theorem joined_first (hxy : x i (m i) = y i 0) : joined m x y i 0 = x i 0 :=
  joined_le hxy (Nat.zero_le _)

/-- The joined sequence ends with the last term of the second sequence. -/
theorem joined_last (n : ι → ℕ) : joined m x y i (m i + n i) = y i (n i) :=
  joined_add (n i)

end Joined

/-! ## 3. Joining two families of paths -/

section Glue

variable {ι Lab₁ Lab₂ : Type*} {β : ℝ} {η : Site d → ZMod 2} {Λ : Finset (Site d)} {s : Finset ι}
  {K₁ K₂ : ℕ} {m n : ι → ℕ} {U₁ U₂ : ι → ℕ → Finset (Site d)} {v₁ v₂ : ι → ℕ → Site d}
  {label₁ : ι → ℕ → Lab₁} {label₂ : ι → ℕ → Lab₂}

/-- **Two families of paths with labels, one after the other.** -/
theorem Labelled.glue (h₁ : Labelled β η Λ s K₁ m U₁ v₁ label₁)
    (h₂ : Labelled β η Λ s K₂ n U₂ v₂ label₂) (h : ∀ i ∈ s, U₁ i (m i) = U₂ i 0) :
    Labelled β η Λ s ((K₁ + 1) * (K₂ + 1)) (fun i ↦ m i + n i) (joined m U₁ U₂) (joined m v₁ v₂)
      (joined m (fun i j ↦ (Sum.inl (label₁ i j) : Lab₁ ⊕ Lab₂))
        fun i j ↦ Sum.inr (label₂ i j)) := by
  classical
  -- the numbers
  obtain ⟨K, hK⟩ : ∃ K, K = (K₁ + 1) * (K₂ + 1) := ⟨_, rfl⟩
  have hKe : K = K₁ * K₂ + K₁ + K₂ + 1 := by
    rw [hK]
    ring
  have hK₁₂ : K₁ * K₂ ≤ K := by
    rw [hKe, Nat.add_assoc, Nat.add_assoc]
    exact Nat.le_add_right _ _
  have hsum : K₁ + K₂ ≤ K := by
    obtain ⟨P, hP⟩ : ∃ P, P = K₁ * K₂ := ⟨_, rfl⟩
    rw [← hP] at hKe
    omega
  have hK₁ : K₁ ≤ K := (Nat.le_add_right _ _).trans hsum
  have hK₂ : K₂ ≤ K := (Nat.le_add_left _ _).trans hsum
  rw [← hK]
  -- the joined sequences, by their properties
  obtain ⟨U, hU⟩ : ∃ U, U = joined m U₁ U₂ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = joined m v₁ v₂ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = joined m (fun i j ↦ (Sum.inl (label₁ i j) : Lab₁ ⊕ Lab₂))
    fun i j ↦ Sum.inr (label₂ i j) := ⟨_, rfl⟩
  rw [← hU, ← hv, ← hL]
  have Ul : ∀ i ∈ s, ∀ j ≤ m i, U i j = U₁ i j := by
    intro i hi j hj
    rw [hU]
    exact joined_le (h i hi) hj
  have Ur : ∀ i r, U i (m i + r) = U₂ i r := by
    intro i r
    rw [hU]
    exact joined_add r
  have vl : ∀ i j, j < m i → v i j = v₁ i j := by
    intro i j hj
    rw [hv]
    exact joined_lt hj
  have vr : ∀ i r, v i (m i + r) = v₂ i r := by
    intro i r
    rw [hv]
    exact joined_add r
  have Ll : ∀ i j, j < m i → L i j = Sum.inl (label₁ i j) := by
    intro i j hj
    rw [hL]
    exact joined_lt hj
  have Lr : ∀ i r, L i (m i + r) = Sum.inr (label₂ i r) := by
    intro i r
    rw [hL]
    exact joined_add r
  clear hU hv hL
  -- a step belongs to the first or to the second part
  have key : ∀ q : (_ : ι) × ℕ, q ∈ s.sigma (fun i ↦ Finset.range (m i + n i)) → q.1 ∈ s ∧
      (q.2 < m q.1 ∨ ∃ t, q.2 = m q.1 + t ∧ t < n q.1) := by
    intro q hq
    obtain ⟨hs, hlt⟩ := mem_steps.1 hq
    have hlt' : q.2 < m q.1 + n q.1 := hlt
    refine ⟨hs, ?_⟩
    rcases Nat.lt_or_ge q.2 (m q.1) with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨q.2 - m q.1, by omega, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the lengths
    intro i hi
    exact (Nat.add_le_add (h₁.short i hi) (h₂.short i hi)).trans hsum
  · -- the sets lie in `Λ`
    intro i hi j hj
    have hj' : j ≤ m i + n i := hj
    rcases Nat.le_total j (m i) with h' | h'
    · rw [Ul i hi j h']
      exact h₁.inside i hi j h'
    · obtain ⟨r, e⟩ : ∃ r, j = m i + r := ⟨j - m i, by omega⟩
      rw [e, Ur]
      exact h₂.inside i hi r (by omega)
  · -- each step changes at most one site
    intro i hi j hj
    have hj' : j < m i + n i := hj
    rcases Nat.lt_or_ge j (m i) with h' | h'
    · rw [Ul i hi j h'.le, Ul i hi (j + 1) h', vl i j h']
      exact h₁.step i hi j h'
    · obtain ⟨r, e⟩ : ∃ r, j = m i + r := ⟨j - m i, by omega⟩
      have e' : j + 1 = m i + (r + 1) := by omega
      rw [e', e, Ur i (r + 1), Ur i r, vr i r]
      exact h₂.step i hi r (by omega)
  · -- the loss of probability
    intro i hi j hj
    have hj' : j ≤ m i + n i := hj
    have hp : ∀ W, 0 ≤ massOf β η Λ W := fun W ↦ (massOf_pos W).le
    rw [Ul i hi 0 (Nat.zero_le _)]
    rcases Nat.le_total j (m i) with h' | h'
    · rw [Ul i hi j h']
      exact (h₁.mass i hi j h').trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hK₁) (hp _))
    · obtain ⟨r, e⟩ : ∃ r, j = m i + r := ⟨j - m i, by omega⟩
      rw [e, Ur]
      have a₁ := h₁.mass i hi (m i) le_rfl
      have a₂ := h₂.mass i hi r (by omega)
      have a₃ : (K₁ : ℝ) * K₂ ≤ K := by exact_mod_cast hK₁₂
      rw [h i hi] at a₁
      calc massOf β η Λ (U₁ i 0) ≤ K₁ * massOf β η Λ (U₂ i 0) := a₁
        _ ≤ K₁ * (K₂ * massOf β η Λ (U₂ i r)) := mul_le_mul_of_nonneg_left a₂ (Nat.cast_nonneg _)
        _ = K₁ * K₂ * massOf β η Λ (U₂ i r) := (mul_assoc _ _ _).symm
        _ ≤ K * massOf β η Λ (U₂ i r) := mul_le_mul_of_nonneg_right a₃ (hp _)
  · -- steps with a given label that begin or end at a given set
    intro r hr l V
    rcases l with l | l
    · refine (Finset.card_le_card fun q hq ↦ ?_).trans ((h₁.starts r hr l V).trans hK₁)
      obtain ⟨hq₁, hq₂, hq₃⟩ := (@Finset.mem_filter _ _ (_) _ _).1 hq
      obtain ⟨hs, h' | ⟨t, ht, _⟩⟩ := key q hq₁
      · rw [Ll _ _ h'] at hq₂
        rw [Ul _ hs (q.2 + r) (by omega)] at hq₃
        exact Finset.mem_filter.2 ⟨mem_steps.2 ⟨hs, h'⟩, Sum.inl_injective hq₂, hq₃⟩
      · rw [ht, Lr] at hq₂
        exact absurd hq₂ Sum.inr_ne_inl
    · refine le_trans (Finset.card_le_card (t := ((s.sigma fun i ↦ Finset.range (n i)).filter
        fun q ↦ label₂ q.1 q.2 = l ∧ U₂ q.1 (q.2 + r) = V).image
          fun p ↦ (⟨p.1, m p.1 + p.2⟩ : (_ : ι) × ℕ)) fun q hq ↦ ?_)
        (Finset.card_image_le.trans (le_trans ?_ hK₂))
      · obtain ⟨hq₁, hq₂, hq₃⟩ := (@Finset.mem_filter _ _ (_) _ _).1 hq
        obtain ⟨hs, h' | ⟨t, ht, ht'⟩⟩ := key q hq₁
        · rw [Ll _ _ h'] at hq₂
          exact absurd hq₂ Sum.inl_ne_inr
        · have e : q.2 + r = m q.1 + (t + r) := by omega
          rw [ht, Lr] at hq₂
          rw [e, Ur] at hq₃
          exact Finset.mem_image.2 ⟨⟨q.1, t⟩, Finset.mem_filter.2
            ⟨mem_steps.2 ⟨hs, ht'⟩, Sum.inr_injective hq₂, hq₃⟩,
              congrArg (fun z : ℕ ↦ (⟨q.1, z⟩ : (_ : ι) × ℕ)) ht.symm⟩
      · refine le_trans (Finset.card_le_card fun q hq ↦ ?_) (h₂.starts r hr l V)
        have hq' := Finset.mem_filter.1 hq
        exact Finset.mem_filter.2 ⟨hq'.1, hq'.2⟩
  · -- labels of steps that change a given site
    intro x hx
    obtain ⟨A₁, hA₁⟩ : ∃ A, A = ((s.sigma fun i ↦ Finset.range (m i)).filter fun q ↦
      U₁ q.1 (q.2 + 1) ≠ U₁ q.1 q.2 ∧ v₁ q.1 q.2 = x).image fun q ↦ label₁ q.1 q.2 := ⟨_, rfl⟩
    obtain ⟨A₂, hA₂⟩ : ∃ A, A = ((s.sigma fun i ↦ Finset.range (n i)).filter fun q ↦
      U₂ q.1 (q.2 + 1) ≠ U₂ q.1 q.2 ∧ v₂ q.1 q.2 = x).image fun q ↦ label₂ q.1 q.2 := ⟨_, rfl⟩
    have c₁ : A₁.card ≤ K₁ := by
      refine le_trans (Finset.card_le_card fun l hl ↦ ?_) (h₁.labels x hx)
      rw [hA₁] at hl
      obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hl
      have hq' := Finset.mem_filter.1 hq
      exact Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq'.1, hq'.2⟩, e⟩
    have c₂ : A₂.card ≤ K₂ := by
      refine le_trans (Finset.card_le_card fun l hl ↦ ?_) (h₂.labels x hx)
      rw [hA₂] at hl
      obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hl
      have hq' := Finset.mem_filter.1 hq
      exact Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq'.1, hq'.2⟩, e⟩
    refine le_trans (Finset.card_le_card
      (t := (A₁.image Sum.inl ∪ A₂.image Sum.inr : Finset (Lab₁ ⊕ Lab₂))) fun l hl ↦ ?_)
      ((Finset.card_union_le _ _).trans ((Nat.add_le_add (Finset.card_image_le.trans c₁)
        (Finset.card_image_le.trans c₂)).trans hsum))
    obtain ⟨q, hq, e⟩ := (@Finset.mem_image _ _ (_) _ _ _).1 hl
    obtain ⟨hq₁, hq₂, hq₃⟩ := Finset.mem_filter.1 hq
    obtain ⟨hs, h' | ⟨t, ht, ht'⟩⟩ := key q hq₁
    · rw [Ul _ hs (q.2 + 1) h', Ul _ hs q.2 h'.le] at hq₂
      rw [vl _ _ h'] at hq₃
      rw [Ll _ _ h'] at e
      refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨label₁ q.1 q.2, ?_, e⟩)
      rw [hA₁]
      exact Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨mem_steps.2 ⟨hs, h'⟩, hq₂, hq₃⟩, rfl⟩
    · have e' : q.2 + 1 = m q.1 + (t + 1) := by omega
      rw [e', ht, Ur q.1 (t + 1), Ur q.1 t] at hq₂
      rw [ht, vr] at hq₃
      rw [ht, Lr] at e
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨label₂ q.1 t, ?_, e⟩)
      rw [hA₂]
      exact Finset.mem_image.2 ⟨⟨q.1, t⟩, Finset.mem_filter.2
        ⟨mem_steps.2 ⟨hs, ht'⟩, hq₂, hq₃⟩, rfl⟩
  · -- sets that belong to a given label and are contained in a given configuration
    intro r hr W hW l
    rcases l with l | l
    · refine (Finset.card_le_card fun V hV ↦ ?_).trans ((h₁.sets r hr W hW l).trans hK₁)
      obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hV
      obtain ⟨hq₁, hq₂, hq₃⟩ := (@Finset.mem_filter _ _ (_) _ _).1 hq
      obtain ⟨hs, h' | ⟨t, ht, _⟩⟩ := key q hq₁
      · rw [Ll _ _ h'] at hq₂
        rw [Ul _ hs (q.2 + r) (by omega)] at hq₃ e
        exact Finset.mem_image.2 ⟨q, Finset.mem_filter.2
          ⟨mem_steps.2 ⟨hs, h'⟩, Sum.inl_injective hq₂, hq₃⟩, e⟩
      · rw [ht, Lr] at hq₂
        exact absurd hq₂ Sum.inr_ne_inl
    · refine (Finset.card_le_card fun V hV ↦ ?_).trans ((h₂.sets r hr W hW l).trans hK₂)
      obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hV
      obtain ⟨hq₁, hq₂, hq₃⟩ := (@Finset.mem_filter _ _ (_) _ _).1 hq
      obtain ⟨hs, h' | ⟨t, ht, ht'⟩⟩ := key q hq₁
      · rw [Ll _ _ h'] at hq₂
        exact absurd hq₂ Sum.inl_ne_inr
      · have e' : q.2 + r = m q.1 + (t + r) := by omega
        rw [ht, Lr] at hq₂
        rw [e', Ur] at hq₃ e
        exact Finset.mem_image.2 ⟨⟨q.1, t⟩, Finset.mem_filter.2
          ⟨mem_steps.2 ⟨hs, ht'⟩, Sum.inr_injective hq₂, hq₃⟩, e⟩

end Glue

end Bubbles
