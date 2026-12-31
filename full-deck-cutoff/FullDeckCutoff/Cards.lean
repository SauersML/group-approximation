/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FullDeckCutoff.Core

/-!
# Functions of few cards

* `dependsOn S`: the functions of the deck that depend only on the places of the cards in `S`.
* `pure S`: those that are orthogonal to every `dependsOn (S.erase s)`, `s ∈ S`. Their sum over the possible places
  of one card of `S`, with the other cards of `S` fixed, is zero (`sum_swap_eq_zero`).
* `dependsOn_le_iSup_pure`: `dependsOn S` is the sum of the `pure T` with `T ⊆ S`.
* `highLayers K`: the functions that are orthogonal to all functions of at most `K` cards.
* `complete V`: the operator `L` of the complete graph. On `pure S` with `k` cards its energy is at least
  `k (N - k + 1)`; on `highLayers K` it is at least `(N / 2) min (K + 1) (N / 2)`.

In terms of representations of the symmetric group, `pure S` with `k` cards consists of the shapes with `k` boxes
below the first row. No representation theory is used.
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

/-! ### A projection on a subspace -/

/-- Orthogonal decomposition with respect to the dot product. -/
lemma exists_orth_proj {X : Type*} [Fintype X] [DecidableEq X] (U : Submodule ℝ (X → ℝ)) (f : X → ℝ) :
    ∃ p ∈ U, ∀ g ∈ U, (f - p) ⬝ᵥ g = 0 := by
  obtain ⟨n, e, μ, he, heU, hs⟩ := exists_eigenFamily (A := (0 : Matrix X X ℝ))
    (by simp [Matrix.IsSymm]) U (fun f _ => by rw [zero_mulVec]; exact U.zero_mem)
  refine ⟨∑ j, (e j ⬝ᵥ f) • e j, U.sum_mem fun j _ => U.smul_mem _ (heU j), fun g hg => ?_⟩
  rw [eq_sum_of_mem_span he.orth (hs hg), dotProduct_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h : (f - ∑ i, (e i ⬝ᵥ f) • e i) ⬝ᵥ e j = 0 := by
    rw [dotProduct_comm, dotProduct_sub, dotProduct_sum_smul he.orth, sub_self]
  rw [dotProduct_smul, h, smul_zero]

/-! ### Functions of the places of some cards -/

/-- The functions of the deck that depend only on the places of the cards in `S`. -/
def dependsOn (S : Finset V) : Submodule ℝ (Perm V → ℝ) where
  carrier := {f | ∀ π : Perm V, (∀ c ∈ S, π c = c) → ∀ σ, f (π * σ) = f σ}
  add_mem' := by
    intro f g hf hg π hπ σ
    rw [Pi.add_apply, Pi.add_apply, hf π hπ, hg π hπ]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := by
    intro r f hf π hπ σ
    rw [Pi.smul_apply, Pi.smul_apply, hf π hπ]

lemma mem_dependsOn {S : Finset V} {f : Perm V → ℝ} :
    f ∈ dependsOn S ↔ ∀ π : Perm V, (∀ c ∈ S, π c = c) → ∀ σ, f (π * σ) = f σ := Iff.rfl

lemma dependsOn_mono {S T : Finset V} (h : S ⊆ T) : dependsOn S ≤ dependsOn T :=
  fun _ hf => mem_dependsOn.2 fun π hπ => mem_dependsOn.1 hf π fun c hc => hπ c (h hc)

lemma mulVec_mem_dependsOn (w : V → V → ℝ) {S : Finset V} {f : Perm V → ℝ} (hf : f ∈ dependsOn S) :
    deckLap w *ᵥ f ∈ dependsOn S := by
  refine mem_dependsOn.2 fun π hπ σ => ?_
  rw [deckLap_mulVec, deckLap_mulVec]
  simp only [mul_assoc, mem_dependsOn.1 hf π hπ]

/-- If at most one card is missing in `S`, the places of the cards in `S` determine the deck. -/
lemma dependsOn_eq_top {S : Finset V} (h : Fintype.card V ≤ S.card + 1) (f : Perm V → ℝ) :
    f ∈ dependsOn S := by
  refine mem_dependsOn.2 fun π hπ σ => ?_
  have hc : Sᶜ.card ≤ 1 := by rw [Finset.card_compl]; omega
  have h1 : π = 1 := by
    ext c
    by_cases hcS : c ∈ S
    · exact hπ c hcS
    · have h2 : π c ∉ S := fun h3 => hcS (by
        have h4 := π.injective (hπ _ h3)
        rwa [h4] at h3)
      exact Finset.card_le_one.1 hc _ (Finset.mem_compl.2 h2) _ (Finset.mem_compl.2 hcS)
  rw [h1, one_mul]

/-- The functions of the places of the cards in `S` that are orthogonal to the functions of fewer of these cards. -/
def pure (S : Finset V) : Submodule ℝ (Perm V → ℝ) where
  carrier := {f | f ∈ dependsOn S ∧ ∀ s ∈ S, ∀ g ∈ dependsOn (S.erase s), f ⬝ᵥ g = 0}
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨(dependsOn S).add_mem hf hg, fun s hs h hh => by
      rw [add_dotProduct, hf' s hs h hh, hg' s hs h hh, add_zero]⟩
  zero_mem' := ⟨(dependsOn S).zero_mem, fun _ _ _ _ => zero_dotProduct _⟩
  smul_mem' := by
    rintro r f ⟨hf, hf'⟩
    exact ⟨(dependsOn S).smul_mem r hf, fun s hs h hh => by
      rw [smul_dotProduct, hf' s hs h hh, smul_zero]⟩

lemma mem_pure {S : Finset V} {f : Perm V → ℝ} :
    f ∈ pure S ↔ f ∈ dependsOn S ∧ ∀ s ∈ S, ∀ g ∈ dependsOn (S.erase s), f ⬝ᵥ g = 0 := Iff.rfl

lemma mulVec_mem_pure (w : V → V → ℝ) {S : Finset V} {f : Perm V → ℝ} (hf : f ∈ pure S) :
    deckLap w *ᵥ f ∈ pure S := by
  refine mem_pure.2 ⟨mulVec_mem_dependsOn w (mem_pure.1 hf).1, fun s hs g hg => ?_⟩
  rw [dotProduct_mulVec_comm (deckLap_isSymm w)]
  exact (mem_pure.1 hf).2 s hs _ (mulVec_mem_dependsOn w hg)

lemma sum_mul_left (π : Perm V) (F : Perm V → ℝ) : ∑ σ, F (π * σ) = ∑ σ, F σ :=
  Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun _ => rfl

/-- The sum over the possible places of the card `s`, with the other cards of `S` fixed, is zero. -/
lemma sum_swap_eq_zero {S : Finset V} {f : Perm V → ℝ} (hf : f ∈ pure S) {s : V} (hs : s ∈ S)
    (σ : Perm V) : ∑ u ∈ (S.erase s)ᶜ, f (swap s u * σ) = 0 := by
  obtain ⟨hf1, hf2⟩ := mem_pure.1 hf
  set g : Perm V → ℝ := fun σ => ∑ u ∈ (S.erase s)ᶜ, f (swap s u * σ) with hg
  have hgdep : g ∈ dependsOn (S.erase s) := by
    refine mem_dependsOn.2 fun π hπ σ => ?_
    simp only [hg]
    have hπ' : ∀ u, u ∈ (S.erase s)ᶜ → π⁻¹ u ∈ (S.erase s)ᶜ := by
      intro u hu
      rw [Finset.mem_compl] at hu ⊢
      intro h
      have h1 := hπ _ h
      rw [perm_apply_inv] at h1
      exact hu (by rw [h1]; exact h)
    have hπ'' : ∀ u, u ∈ (S.erase s)ᶜ → π u ∈ (S.erase s)ᶜ := by
      intro u hu
      rw [Finset.mem_compl] at hu ⊢
      intro h
      have h1 := π.injective (hπ _ h)
      exact hu (h1 ▸ h)
    refine Finset.sum_nbij' (fun u => π⁻¹ u) (fun u => π u) hπ' hπ'' (fun u _ => by simp)
      (fun u _ => by simp) fun u hu => ?_
    -- the two arrangements differ by a renaming that fixes `S`
    set u' := π⁻¹ u with hu'
    have hκ : swap s u * (π * σ) = (swap s u * π * swap s u') * (swap s u' * σ) := by
      have h1 : swap s u' * (swap s u' * σ) = σ := Equiv.swap_mul_self_mul s u' σ
      rw [mul_assoc (swap s u * π), h1, mul_assoc]
    rw [hκ]
    refine mem_dependsOn.1 hf1 _ (fun c hc => ?_) _
    rcases eq_or_ne c s with rfl | hcs
    · simp [hu']
    · have hc' : c ∈ S.erase s := Finset.mem_erase.2 ⟨hcs, hc⟩
      have h1 : c ≠ u' := fun h => (Finset.mem_compl.1 (hπ' u hu)) (show u' ∈ S.erase s from h ▸ hc')
      have h2 : c ≠ u := fun h => (Finset.mem_compl.1 hu) (h ▸ hc')
      rw [Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hcs h1, hπ c hc',
        Equiv.swap_apply_of_ne_of_ne hcs h2]
  have hgg : g ⬝ᵥ g = 0 := by
    have h1 : g ⬝ᵥ g = ∑ u ∈ (S.erase s)ᶜ, ∑ σ, g σ * f (swap s u * σ) := by
      simp only [dotProduct]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun σ _ => by rw [← Finset.mul_sum]
    rw [h1]
    refine Finset.sum_eq_zero fun u hu => ?_
    have h2 : ∑ σ, g σ * f (swap s u * σ) = ∑ σ, g σ * f σ := by
      rw [← sum_mul_left (swap s u) fun σ => g σ * f σ]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [mem_dependsOn.1 hgdep (swap s u) (fun c hc => ?_) σ]
      exact Equiv.swap_apply_of_ne_of_ne (Finset.ne_of_mem_erase hc)
        fun h => (Finset.mem_compl.1 hu) (h ▸ hc)
    rw [h2]
    have h3 := hf2 s hs g hgdep
    rw [dotProduct_comm] at h3
    exact h3
  have hg0 : g σ = 0 := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ => mul_self_nonneg (g σ)).1 hgg σ
      (Finset.mem_univ σ)
    exact mul_self_eq_zero.1 h1
  exact hg0

/-- Every function of the cards in `S` is a sum of pure functions of subsets of `S`. -/
lemma dependsOn_le_iSup_pure (S : Finset V) :
    dependsOn S ≤ ⨆ T : {T : Finset V // T ⊆ S}, pure (T : Finset V) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro f hf
    set W : Submodule ℝ (Perm V → ℝ) := ⨆ s : {s // s ∈ S}, dependsOn (S.erase s) with hW
    have hWle : W ≤ dependsOn S := iSup_le fun s => dependsOn_mono (Finset.erase_subset _ _)
    obtain ⟨p, hp, horth⟩ := exists_orth_proj W f
    have h1 : f - p ∈ pure S := by
      refine mem_pure.2 ⟨(dependsOn S).sub_mem hf (hWle hp), fun s hs g hg => horth g ?_⟩
      exact le_iSup (fun s : {s // s ∈ S} => dependsOn (S.erase s)) ⟨s, hs⟩ hg
    have h2 : W ≤ ⨆ T : {T : Finset V // T ⊆ S}, pure (T : Finset V) := by
      refine iSup_le fun s => (ih (S.erase s) (Finset.erase_ssubset s.2)).trans ?_
      refine iSup_le fun T => ?_
      exact le_iSup (fun T : {T : Finset V // T ⊆ S} => pure (T : Finset V))
        ⟨T, T.2.trans (Finset.erase_subset _ _)⟩
    have h3 : f = (f - p) + p := by abel
    rw [h3]
    exact Submodule.add_mem _
      (le_iSup (fun T : {T : Finset V // T ⊆ S} => pure (T : Finset V)) ⟨S, subset_rfl⟩ h1) (h2 hp)

/-! ### High layers -/

/-- The functions that are orthogonal to all functions of at most `K` cards. -/
def highLayers (V : Type u) [Fintype V] [DecidableEq V] (K : ℕ) : Submodule ℝ (Perm V → ℝ) where
  carrier := {f | ∀ S : Finset V, S.card ≤ K → ∀ g ∈ dependsOn S, f ⬝ᵥ g = 0}
  add_mem' := by
    intro f g hf hg S hS h hh
    rw [add_dotProduct, hf S hS h hh, hg S hS h hh, add_zero]
  zero_mem' := fun _ _ _ _ => zero_dotProduct _
  smul_mem' := by
    intro r f hf S hS h hh
    rw [smul_dotProduct, hf S hS h hh, smul_zero]

lemma mem_highLayers {K : ℕ} {f : Perm V → ℝ} :
    f ∈ highLayers V K ↔ ∀ S : Finset V, S.card ≤ K → ∀ g ∈ dependsOn S, f ⬝ᵥ g = 0 := Iff.rfl

lemma mulVec_mem_highLayers (w : V → V → ℝ) {K : ℕ} {f : Perm V → ℝ} (hf : f ∈ highLayers V K) :
    deckLap w *ᵥ f ∈ highLayers V K := by
  refine mem_highLayers.2 fun S hS g hg => ?_
  rw [dotProduct_mulVec_comm (deckLap_isSymm w)]
  exact mem_highLayers.1 hf S hS _ (mulVec_mem_dependsOn w hg)

/-- If a function is orthogonal to the pure functions of at most `K` cards, it lies in the high layers. -/
lemma mem_highLayers_of_pure {K : ℕ} {f : Perm V → ℝ}
    (h : ∀ T : Finset V, T.card ≤ K → ∀ g ∈ pure T, f ⬝ᵥ g = 0) : f ∈ highLayers V K := by
  refine mem_highLayers.2 fun S hS g hg => ?_
  have h1 := dependsOn_le_iSup_pure S hg
  refine Submodule.iSup_induction _ (motive := fun g => f ⬝ᵥ g = 0) h1 (fun T g hg => ?_)
    (dotProduct_zero _) (fun g g' hg hg' => by rw [dotProduct_add, hg, hg', add_zero])
  exact h T ((Finset.card_le_card T.2).trans hS) g hg

/-- Every function is a sum of pure functions of at most `K` cards and a function in the high layers. -/
lemma mem_iSup_pure_sup_highLayers (K : ℕ) (f : Perm V → ℝ) :
    f ∈ (⨆ T : {T : Finset V // T.card ≤ K}, pure (T : Finset V)) ⊔ highLayers V K := by
  obtain ⟨p, hp, horth⟩ := exists_orth_proj (⨆ T : {T : Finset V // T.card ≤ K}, pure (T : Finset V)) f
  have h1 : f - p ∈ highLayers V K := mem_highLayers_of_pure fun T hT g hg =>
    horth g (le_iSup (fun T : {T : Finset V // T.card ≤ K} => pure (T : Finset V)) ⟨T, hT⟩ hg)
  have h2 : f = p + (f - p) := by abel
  rw [h2]
  exact Submodule.add_mem_sup hp h1

/-! ### The complete graph -/

/-- The operator `L` of the complete graph: every pair of places rings at rate one. -/
def complete (V : Type u) [Fintype V] [DecidableEq V] : Matrix (Perm V) (Perm V) ℝ :=
  deckLap fun _ _ : V => 1

/-- On the complete graph one may exchange cards instead of places. -/
lemma complete_energy (f : Perm V → ℝ) :
    f ⬝ᵥ (complete V *ᵥ f) = (1 / 2) * ∑ c, ∑ d, ∑ σ, f σ * (f σ - f (swap c d * σ)) := by
  have h1 : ∀ σ : Perm V, f σ * (complete V *ᵥ f) σ =
      ∑ c, ∑ d, (1 / 2) * (f σ * (f σ - f (swap c d * σ))) := by
    intro σ
    rw [complete, deckLap_mulVec]
    have h2 : ∑ x, ∑ y, (1 : ℝ) * (f σ - f (σ * swap x y)) =
        ∑ c, ∑ d, (f σ - f (swap c d * σ)) := by
      refine Fintype.sum_equiv σ _ _ fun x => ?_
      refine Fintype.sum_equiv σ _ _ fun y => ?_
      rw [one_mul, Equiv.mul_swap_eq_swap_mul]
    rw [h2]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  simp only [dotProduct, h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]

lemma sum_mul_sub_swap_left_nonneg (f : Perm V → ℝ) (c d : V) :
    0 ≤ ∑ σ, f σ * (f σ - f (swap c d * σ)) := by
  have h1 : ∑ σ : Perm V, f (swap c d * σ) ^ 2 = ∑ σ : Perm V, f σ ^ 2 :=
    sum_mul_left (swap c d) fun σ => f σ ^ 2
  have h2 : ∑ σ, f σ * (f σ - f (swap c d * σ)) = (1 / 2) * ∑ σ, (f σ - f (swap c d * σ)) ^ 2 := by
    have h3 : ∑ σ, (f σ - f (swap c d * σ)) ^ 2 =
        2 * ∑ σ, f σ * (f σ - f (swap c d * σ)) - ∑ σ, f σ ^ 2 + ∑ σ, f (swap c d * σ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [h3, h1]; ring
  rw [h2]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun σ _ => sq_nonneg _)

/-- The energy of the complete graph on pure functions of `k` cards is at least `k (N - k + 1)`. -/
lemma complete_energy_pure {S : Finset V} {f : Perm V → ℝ} (hf : f ∈ pure S) :
    (S.card : ℝ) * (Fintype.card V - S.card + 1) * (f ⬝ᵥ f) ≤ f ⬝ᵥ (complete V *ᵥ f) := by
  set A : V → V → ℝ := fun c d => ∑ σ, f σ * (f σ - f (swap c d * σ)) with hA
  have hA0 : ∀ c d, 0 ≤ A c d := sum_mul_sub_swap_left_nonneg f
  have hAsymm : ∀ c d, A c d = A d c := fun c d => by simp only [hA, Equiv.swap_comm c d]
  have hAdiag : ∀ c, A c c = 0 := fun c => by
    simp only [hA, swap_self_mul, sub_self, mul_zero, Finset.sum_const_zero]
  -- one card of `S`
  have hone : ∀ s ∈ S, ∑ u ∈ Sᶜ, A s u = (Fintype.card V - S.card + 1) * (f ⬝ᵥ f) := by
    intro s hs
    have h1 : (S.erase s)ᶜ = insert s Sᶜ := by
      rw [Finset.compl_erase]
    have h2 : ∑ u ∈ (S.erase s)ᶜ, A s u = ∑ u ∈ Sᶜ, A s u := by
      rw [h1, Finset.sum_insert (by simp [hs]), hAdiag, zero_add]
    rw [← h2]
    simp only [hA]
    rw [Finset.sum_comm]
    have h3 : ∀ σ, ∑ u ∈ (S.erase s)ᶜ, f σ * (f σ - f (swap s u * σ)) =
        (Fintype.card V - S.card + 1) * (f σ * f σ) := by
      intro σ
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_swap_eq_zero hf hs, sub_zero,
        Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Finset.card_erase_of_mem hs]
      have h4 : 1 ≤ S.card := Finset.card_pos.2 ⟨s, hs⟩
      have h5 : S.card ≤ Fintype.card V := Finset.card_le_univ S
      rw [Nat.cast_sub (by omega), Nat.cast_sub h4]
      push_cast; ring
    simp only [h3, ← Finset.mul_sum]
    rfl
  have hsplit : ∑ c, ∑ d, A c d ≥ ∑ s ∈ S, ∑ u ∈ Sᶜ, A s u + ∑ u ∈ Sᶜ, ∑ s ∈ S, A u s := by
    rw [← Finset.sum_add_sum_compl S fun c => ∑ d, A c d]
    refine add_le_add (Finset.sum_le_sum fun s _ => ?_) (Finset.sum_le_sum fun u _ => ?_)
    · exact Finset.sum_le_univ_sum_of_nonneg fun d => hA0 s d
    · exact Finset.sum_le_univ_sum_of_nonneg fun d => hA0 u d
  have hswap : ∑ u ∈ Sᶜ, ∑ s ∈ S, A u s = ∑ s ∈ S, ∑ u ∈ Sᶜ, A s u := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => hAsymm u s
  have htot : ∑ s ∈ S, ∑ u ∈ Sᶜ, A s u =
      (S.card : ℝ) * (Fintype.card V - S.card + 1) * (f ⬝ᵥ f) := by
    rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul]; ring
  rw [complete_energy]
  change _ ≤ (1 / 2) * ∑ c, ∑ d, A c d
  rw [hswap, htot] at hsplit
  linarith

/-! ### Taking out one place -/

section OnePlace

variable (v : V)

/-- A permutation of the places other than `v`, together with the card at `v`. -/
def joinAt (c : V) (π : Perm {x // x ≠ v}) : Perm V := swap c v * Perm.ofSubtype π

lemma joinAt_apply_self (c : V) (π : Perm {x // x ≠ v}) : joinAt v c π v = c := by
  rw [joinAt, Perm.mul_apply, Perm.ofSubtype_apply_of_not_mem π (by simp), Equiv.swap_apply_right]

lemma sum_joinAt (F : Perm V → ℝ) : ∑ σ, F σ = ∑ c, ∑ π, F (joinAt v c π) := by
  have hbij : Function.Bijective fun p : V × Perm {x // x ≠ v} => joinAt v p.1 p.2 := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ⟨c, π⟩ ⟨c', π'⟩ h
      have hc : c = c' := by
        have h1 := congrArg (fun σ : Perm V => σ v) h
        simpa only [joinAt_apply_self] using h1
      subst hc
      have h2 : Perm.ofSubtype π = Perm.ofSubtype π' := mul_left_cancel h
      rw [Perm.ofSubtype_injective h2]
    · have h1 : Fintype.card {x // x ≠ v} = Fintype.card V - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have h2 : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
      rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, h1]
      exact Nat.mul_factorial_pred h2.ne'
  rw [← Fintype.sum_prod_type' fun c π => F (joinAt v c π)]
  exact (hbij.sum_comp F).symm

lemma joinAt_mul_swap (c : V) (π : Perm {x // x ≠ v}) (x y : {x // x ≠ v}) :
    joinAt v c (π * swap x y) = joinAt v c π * swap (x : V) (y : V) := by
  rw [joinAt, joinAt, map_mul, Perm.ofSubtype_swap_eq, mul_assoc]

/-- The part of a function where the card `c` lies at `v`. -/
def partAt (f : Perm V → ℝ) (c : V) (π : Perm {x // x ≠ v}) : ℝ := f (joinAt v c π)

lemma partAt_mem_highLayers {K : ℕ} {f : Perm V → ℝ} (hf : f ∈ highLayers V (K + 1)) (c : V) :
    partAt v f c ∈ highLayers {x // x ≠ v} K := by
  refine mem_highLayers.2 fun S hS g hg => ?_
  set S' : Finset V := insert c (S.image fun x : {x // x ≠ v} => swap c v (x : V)) with hS'
  have hcard : S'.card ≤ K + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans hS))
  set G : Perm V → ℝ := fun σ => ∑ π, if σ = joinAt v c π then g π else 0 with hG
  have hGdep : G ∈ dependsOn S' := by
    refine mem_dependsOn.2 fun κ hκ σ => ?_
    -- the renaming of the other cards
    set κ' : Perm V := swap c v * κ * swap c v with hκ'
    have hκv : κ' v = v := by
      rw [hκ', Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_right,
        hκ c (Finset.mem_insert_self _ _), Equiv.swap_apply_left]
    have hp : ∀ x, κ' x ≠ v ↔ x ≠ v := fun x => by
      rw [not_iff_not]
      exact ⟨fun h => κ'.injective (h.trans hκv.symm), fun h => by rw [h, hκv]⟩
    set ρ : Perm {x // x ≠ v} := κ'.subtypePerm hp with hρ
    have hρκ : Perm.ofSubtype ρ = κ' := Perm.ofSubtype_subtypePerm hp fun x hx h => hx (by rw [h, hκv])
    have hjoin : ∀ π, κ * joinAt v c π = joinAt v c (ρ * π) := by
      intro π
      rw [joinAt, joinAt, map_mul, hρκ, hκ']
      have h1 : swap c v * (swap c v * κ * swap c v * Perm.ofSubtype π) =
          κ * (swap c v * Perm.ofSubtype π) := by
        rw [mul_assoc, mul_assoc, Equiv.swap_mul_self_mul]
      exact h1.symm
    have hgρ : ∀ π, g (ρ * π) = g π := by
      refine mem_dependsOn.1 hg ρ fun s hs => Subtype.ext ?_
      have h1 : κ (swap c v (s : V)) = swap c v (s : V) :=
        hκ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs))
      change κ' (s : V) = s
      rw [hκ', Perm.mul_apply, Perm.mul_apply, h1, Equiv.swap_apply_self]
    simp only [hG]
    refine (Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun π => ?_).symm
    rw [Equiv.coe_mulLeft, hgρ, ← hjoin]
    exact if_congr (mul_right_inj κ).symm rfl rfl
  have h1 := mem_highLayers.1 hf S' hcard G hGdep
  rw [← h1]
  simp only [dotProduct, hG, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [partAt]

/-- The energy of the complete graph on the places other than `v`. -/
lemma sum_partAt_energy (f : Perm V → ℝ) :
    ∑ c, partAt v f c ⬝ᵥ (complete {x // x ≠ v} *ᵥ partAt v f c) =
      (1 / 4) * ∑ x, ∑ y, if x ≠ v ∧ y ≠ v then ∑ σ, (f σ - f (σ * swap x y)) ^ 2 else 0 := by
  have h1 : ∀ c, partAt v f c ⬝ᵥ (complete {x // x ≠ v} *ᵥ partAt v f c) =
      (1 / 4) * ∑ x : {x // x ≠ v}, ∑ y : {x // x ≠ v}, ∑ π,
        (f (joinAt v c π) - f (joinAt v c π * swap (x : V) (y : V))) ^ 2 := by
    intro c
    rw [complete, deckLap_energy]
    simp only [one_mul, partAt, joinAt_mul_swap]
  have h2 : ∀ F : V → V → ℝ, ∑ x : {x // x ≠ v}, ∑ y : {x // x ≠ v}, F x y =
      ∑ x, ∑ y, if x ≠ v ∧ y ≠ v then F x y else 0 := by
    intro F
    have h3 : ∀ H : V → ℝ, ∑ y : {x // x ≠ v}, H y = ∑ y, if y ≠ v then H y else 0 := by
      intro H
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (fun x => by simp) H).symm
    rw [h3 fun x => ∑ y : {x // x ≠ v}, F x y]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = v
    · simp [hx]
    · simp only [ne_eq, hx, not_false_eq_true, true_and, if_true]
      exact h3 (F x)
  rw [Finset.sum_congr rfl fun c _ => h1 c, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  rw [← h2 fun x y => ∑ σ, (f σ - f (σ * swap x y)) ^ 2]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact (sum_joinAt v fun σ => (f σ - f (σ * swap (x : V) (y : V))) ^ 2).symm

end OnePlace

/-- Averaging over the place that is taken out. -/
lemma sum_sum_partAt_energy (f : Perm V → ℝ) :
    ∑ v, ∑ c, partAt v f c ⬝ᵥ (complete {x // x ≠ v} *ᵥ partAt v f c) =
      (Fintype.card V - 2) * (f ⬝ᵥ (complete V *ᵥ f)) := by
  simp only [sum_partAt_energy]
  rw [complete, deckLap_energy, ← Finset.mul_sum, mul_left_comm]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases eq_or_ne x y with rfl | hxy
  · have h0 : ∑ σ : Perm V, (f σ - f (σ * swap x x)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun σ _ => by rw [mul_swap_self, sub_self, sq, mul_zero]
    simp only [h0, mul_zero, ite_self, Finset.sum_const_zero]
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, one_mul]
    congr 1
    have h1 : (Finset.univ.filter fun v => x ≠ v ∧ y ≠ v) = ({x, y} : Finset V)ᶜ := by
      ext v; simp [eq_comm]
    have h2 : 2 ≤ Fintype.card V := by
      rw [← Finset.card_pair hxy]; exact Finset.card_le_univ _
    rw [h1, Finset.card_compl, Finset.card_pair hxy, Nat.cast_sub h2]
    norm_num

/-- An eigenvector that is not orthogonal to an invariant subspace has an eigenvalue of that subspace. -/
lemma le_eigenvalue_of_not_orth {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ}
    (hA : A.IsSymm) {U : Submodule ℝ (X → ℝ)} (hU : ∀ f ∈ U, A *ᵥ f ∈ U) {b : ℝ}
    (hb : ∀ f ∈ U, b * (f ⬝ᵥ f) ≤ f ⬝ᵥ (A *ᵥ f)) {e : X → ℝ} {μ : ℝ} (he : A *ᵥ e = μ • e)
    {g : X → ℝ} (hg : g ∈ U) (hne : e ⬝ᵥ g ≠ 0) : b ≤ μ := by
  obtain ⟨n, v, ν, hv, hvU, hs⟩ := exists_eigenFamily hA U hU
  have hex : ∃ j, e ⬝ᵥ v j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [eq_sum_of_mem_span hv.orth (hs hg), dotProduct_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [dotProduct_smul, hall j, smul_zero]
  obtain ⟨j, hj⟩ := hex
  have h1 := dotProduct_mulVec_comm hA e (v j)
  rw [he, hv.eig, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
  have h2 : μ = ν j := mul_right_cancel₀ hj h1
  have h3 := hb (v j) (hvU j)
  rw [hv.eig, dotProduct_smul, hv.orth, if_pos rfl, smul_eq_mul, mul_one, mul_one] at h3
  rw [h2]; exact h3

/-- A lower bound for the eigenvalues on an invariant subspace bounds the energy. -/
lemma energy_ge_of_eigenvalues {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ}
    (hA : A.IsSymm) {U : Submodule ℝ (X → ℝ)} (hU : ∀ f ∈ U, A *ᵥ f ∈ U) {b : ℝ}
    (hb : ∀ (e : X → ℝ) (μ : ℝ), e ∈ U → e ⬝ᵥ e = 1 → A *ᵥ e = μ • e → b ≤ μ) {f : X → ℝ}
    (hf : f ∈ U) : b * (f ⬝ᵥ f) ≤ f ⬝ᵥ (A *ᵥ f) := by
  obtain ⟨n, v, ν, hv, hvU, hs⟩ := exists_eigenFamily hA U hU
  rw [energy_eq_sum hv (hs hf), dotProduct_self_eq_sum_sq hv.orth (hs hf), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (hb (v j) (ν j) (hvU j) (by rw [hv.orth, if_pos rfl]) (hv.eig j)) (sq_nonneg _)

lemma complete_isSymm : (complete V).IsSymm := deckLap_isSymm _

/-- The energy of the complete graph on the high layers. -/
theorem complete_energy_high (n : ℕ) : ∀ (V : Type u) [Fintype V] [DecidableEq V],
    Fintype.card V = n → ∀ (K : ℕ) (f : Perm V → ℝ), f ∈ highLayers V K →
      ((n : ℝ) / 2) * min ((K : ℝ) + 1) ((n : ℝ) / 2) * (f ⬝ᵥ f) ≤ f ⬝ᵥ (complete V *ᵥ f) := by
  induction n with
  | zero =>
    intro V _ _ hV K f _
    simp only [Nat.cast_zero, zero_div, zero_mul]
    exact deckLap_energy_nonneg (fun _ _ => zero_le_one) f
  | succ n ih =>
    intro V _ _ hV K f hf
    -- first the functions that are orthogonal to all functions of half of the cards
    have hhalf : ∀ e : Perm V → ℝ, e ∈ highLayers V ((n + 1) / 2) →
        (((n + 1 : ℕ) : ℝ) / 2) * (((n + 1 : ℕ) : ℝ) / 2) * (e ⬝ᵥ e) ≤ e ⬝ᵥ (complete V *ᵥ e) := by
      intro e he
      by_cases hn : n + 1 ≤ 2
      · -- then `e = 0`
        obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := (n + 1) / 2)
          (by rw [Finset.card_univ, hV]; omega)
        have h1 := mem_highLayers.1 he S hS.2.le e (dependsOn_eq_top (by rw [hV, hS.2]; omega) e)
        rw [h1, mul_zero]
        exact deckLap_energy_nonneg (fun _ _ => zero_le_one) e
      · push Not at hn
        obtain ⟨m, hm⟩ : ∃ m, (n + 1) / 2 = m + 1 := ⟨(n + 1) / 2 - 1, by omega⟩
        have hm' : ((n : ℝ) / 2) ≤ (m : ℝ) + 1 := by
          have h1 : n ≤ 2 * (m + 1) := by omega
          have h2 : (n : ℝ) ≤ 2 * ((m : ℝ) + 1) := by exact_mod_cast h1
          linarith
        rw [hm] at he
        have hpart : ∀ v c, ((n : ℝ) / 2) * ((n : ℝ) / 2) * (partAt v e c ⬝ᵥ partAt v e c) ≤
            partAt v e c ⬝ᵥ (complete {x // x ≠ v} *ᵥ partAt v e c) := by
          intro v c
          have hcard : Fintype.card {x // x ≠ v} = n := by
            rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hV]; rfl
          have h1 := ih {x // x ≠ v} hcard m (partAt v e c) (partAt_mem_highLayers v he c)
          rwa [min_eq_right hm'] at h1
        have hnorm : ∀ v, ∑ c, partAt v e c ⬝ᵥ partAt v e c = e ⬝ᵥ e := by
          intro v
          exact (sum_joinAt v fun σ => e σ * e σ).symm
        have hsum : ((n + 1 : ℕ) : ℝ) * (((n : ℝ) / 2) * ((n : ℝ) / 2) * (e ⬝ᵥ e)) ≤
            (((n + 1 : ℕ) : ℝ) - 2) * (e ⬝ᵥ (complete V *ᵥ e)) := by
          rw [← hV, ← sum_sum_partAt_energy, hV]
          have h1 : ∀ v : V, ((n : ℝ) / 2) * ((n : ℝ) / 2) * (e ⬝ᵥ e) ≤
              ∑ c, partAt v e c ⬝ᵥ (complete {x // x ≠ v} *ᵥ partAt v e c) := by
            intro v
            rw [← hnorm v, Finset.mul_sum]
            exact Finset.sum_le_sum fun c _ => hpart v c
          have h2 := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset V)) => h1 v
          rwa [Finset.sum_const, Finset.card_univ, hV, nsmul_eq_mul] at h2
        have hee : 0 ≤ e ⬝ᵥ e := Finset.sum_nonneg fun σ _ => mul_self_nonneg _
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
        push_cast at hsum ⊢
        have hpos : (0 : ℝ) < (n : ℝ) + 1 - 2 := by linarith
        refine le_of_mul_le_mul_left ?_ hpos
        refine le_trans ?_ hsum
        have h3 : ((n : ℝ) + 1 - 2) * (((n : ℝ) + 1) / 2 * (((n : ℝ) + 1) / 2) * (e ⬝ᵥ e)) =
            (((n : ℝ) + 1) * (((n : ℝ) - 1) * ((n : ℝ) + 1)) / 4) * (e ⬝ᵥ e) := by ring
        have h4 : ((n : ℝ) + 1) * ((n : ℝ) / 2 * ((n : ℝ) / 2) * (e ⬝ᵥ e)) =
            (((n : ℝ) + 1) * ((n : ℝ) * (n : ℝ)) / 4) * (e ⬝ᵥ e) := by ring
        rw [h3, h4]
        refine mul_le_mul_of_nonneg_right ?_ hee
        nlinarith
    -- now eigenvectors
    refine energy_ge_of_eigenvalues complete_isSymm (U := highLayers V K)
      (fun f hf => mulVec_mem_highLayers _ hf) (fun e μ he hee heig => ?_) hf
    by_cases hh : e ∈ highLayers V ((n + 1) / 2)
    · have h1 := hhalf e hh
      rw [heig, dotProduct_smul, hee, smul_eq_mul, mul_one, mul_one] at h1
      refine le_trans ?_ h1
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    · -- some pure function of more than `K` and at most half of the cards is not orthogonal to `e`
      have hex : ∃ T : Finset V, T.card ≤ (n + 1) / 2 ∧ ∃ g ∈ pure T, e ⬝ᵥ g ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hh (mem_highLayers_of_pure hall)
      obtain ⟨T, hT, g, hg, hne⟩ := hex
      have hTK : K + 1 ≤ T.card := by
        by_contra hlt
        push Not at hlt
        exact hne (mem_highLayers.1 he T (by omega) g (mem_pure.1 hg).1)
      have h1 := le_eigenvalue_of_not_orth complete_isSymm (U := pure T)
        (fun f hf => mulVec_mem_pure _ hf) (fun f hf => complete_energy_pure hf) heig hg hne
      refine le_trans ?_ h1
      rw [hV]
      have h2 : (K : ℝ) + 1 ≤ T.card := by exact_mod_cast hTK
      have h3 : (T.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast (by omega : T.card * 2 ≤ n + 1)
      have h4 : min ((K : ℝ) + 1) (((n + 1 : ℕ) : ℝ) / 2) ≤ T.card := (min_le_left _ _).trans h2
      have h5 : (0 : ℝ) ≤ min ((K : ℝ) + 1) (((n + 1 : ℕ) : ℝ) / 2) := le_min (by positivity) (by positivity)
      calc ((n + 1 : ℕ) : ℝ) / 2 * min ((K : ℝ) + 1) (((n + 1 : ℕ) : ℝ) / 2)
          ≤ (((n + 1 : ℕ) : ℝ) - T.card + 1) * T.card :=
            mul_le_mul (by linarith) h4 h5 (by linarith)
        _ = _ := by ring

end

end FullDeckCutoff
