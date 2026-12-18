/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Compare

/-!
# Two changes of a surface at different places hardly influence each other

The law of an interface of the Ising model contains, besides its number of plaquettes, the sum of
the weights of the clusters of contours that touch it.  Here only clusters with at most `n`
plaquettes are counted, so that an interface in the middle of a high cylinder does not feel the
ends of the cylinder.

Suppose that a surface `τ₀` is changed over a set `Q` of cells, and that over all other cells it is
only shifted vertically.  A cluster with nothing over `Q` is then shifted as a whole and keeps its
weight.  So only the clusters over `Q` matter.

* `abs_cutSum_sub_le`: one change.  The sum changes by at most the sum of `|cluster K|` over the
  clusters `K` that touch one of the two surfaces and have a plaquette over `Q`.
* `abs_cutSum_double_le`: two changes, over `Q₁` and over `Q₂`.  What the second change does hardly
  depends on the first one: only the clusters count that have plaquettes over `Q₁` *and* over `Q₂`.
* `cutAbs_over_le`, `cutAbs_both_le`: these sums are small, because a cluster is linked.  It has at
  least as many plaquettes as the cells below it are apart.

The description of an interface by its walls, and the use of the cluster expansion for it, are due
to R. L. Dobrushin (1972).
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.GroupGas

open Contours LinkedSets TrueLaw Compare

variable {D : ℕ}

/-! ## 1. Shifted clusters -/

section Slide

theorem tail_slide (g : Site D → ℤ) (b : Bond (D + 1)) :
    Fin.tail (slide g b).1 = Fin.tail b.1 :=
  tail_vert _ _

theorem slide_injective (g : Site D → ℤ) : Function.Injective (slide g) := by
  intro a b h
  rw [← slide_neg g a, h, slide_neg]

theorem slideSet_injective (g : Site D → ℤ) : Function.Injective (slideSet g) := by
  intro A B h
  rw [← slideSet_neg g A, h, slideSet_neg]

theorem slideAll_neg' (g : Site D → ℤ) (K : Finset (Finset (Bond (D + 1)))) :
    slideAll g (slideAll (-g) K) = K := by
  have h := slideAll_neg (-g) K
  rwa [neg_neg] at h

/-- A shift keeps the number of plaquettes. -/
theorem size_slideAll (g : Site D → ℤ) (K : Finset (Finset (Bond (D + 1)))) :
    size (slideAll g K) = size K := by
  unfold size slideAll
  rw [Finset.sum_image (slideSet_injective g).injOn]
  exact Finset.sum_congr rfl fun Γ _ ↦ Finset.card_image_of_injective Γ (slide_injective g)

theorem mem_slideAll {g : Site D → ℤ} {K : Finset (Finset (Bond (D + 1)))} {b : Bond (D + 1)} :
    b ∈ (slideAll g K).biUnion id ↔ ∃ c ∈ K.biUnion id, slide g c = b := by
  constructor
  · intro hb
    obtain ⟨Γ', hΓ', hb'⟩ := Finset.mem_biUnion.1 hb
    have hΓ₁ : Γ' ∈ K.image (slideSet g) := hΓ'
    obtain ⟨Γ, hΓ, e⟩ := Finset.mem_image.1 hΓ₁
    have hb₁ : b ∈ Γ.image (slide g) := by
      have e' : Γ.image (slide g) = Γ' := e
      rw [e']
      exact hb'
    obtain ⟨c, hc, e'⟩ := Finset.mem_image.1 hb₁
    exact ⟨c, Finset.mem_biUnion.2 ⟨Γ, hΓ, hc⟩, e'⟩
  · rintro ⟨c, hc, e⟩
    obtain ⟨Γ, hΓ, hc'⟩ := Finset.mem_biUnion.1 hc
    have h₁ : slide g c ∈ slideSet g Γ := Finset.mem_image_of_mem (slide g) hc'
    rw [← e]
    exact Finset.mem_biUnion.2 ⟨slideSet g Γ, Finset.mem_image_of_mem (slideSet g) hΓ, h₁⟩

/-- The set `K` of contours has a plaquette over `Q`. -/
def Over (Q : Set (Site D)) (K : Finset (Finset (Bond (D + 1)))) : Prop :=
  ∃ b ∈ K.biUnion id, Fin.tail b.1 ∈ Q

/-- A vertical shift does not change what lies below. -/
theorem over_slideAll (Q : Set (Site D)) (g : Site D → ℤ) (K : Finset (Finset (Bond (D + 1)))) :
    Over Q (slideAll g K) ↔ Over Q K := by
  constructor
  · rintro ⟨b, hb, hbQ⟩
    obtain ⟨c, hc, e⟩ := mem_slideAll.1 hb
    rw [← e, tail_slide] at hbQ
    exact ⟨c, hc, hbQ⟩
  · rintro ⟨c, hc, hcQ⟩
    refine ⟨slide g c, mem_slideAll.2 ⟨c, hc, rfl⟩, ?_⟩
    rw [tail_slide]
    exact hcQ

end Slide

/-! ## 2. Sums over the clusters with at most `n` plaquettes -/

section Cut

variable {β : ℝ} {S : Finset (Finset (Bond (D + 1)))} {n : ℕ} {τ τ₀ : Site (D + 1) → ZMod 2}
  {p r s : Finset (Finset (Bond (D + 1))) → Prop}

open scoped Classical in
/-- The sum of the weights of the clusters in `S` that touch `τ`, have at most `n` plaquettes and
satisfy `p`. -/
noncomputable def cutSum (β : ℝ) (S : Finset (Finset (Bond (D + 1)))) (n : ℕ)
    (τ : Site (D + 1) → ZMod 2) (p : Finset (Finset (Bond (D + 1))) → Prop) : ℝ :=
  ∑ K ∈ S.powerset.filter (fun K ↦ size K ≤ n ∧ Sees τ K ∧ p K),
    PolymerGas.cluster Touch (contourWeight β) K

open scoped Classical in
/-- The same sum with the absolute values. -/
noncomputable def cutAbs (β : ℝ) (S : Finset (Finset (Bond (D + 1)))) (n : ℕ)
    (τ : Site (D + 1) → ZMod 2) (p : Finset (Finset (Bond (D + 1))) → Prop) : ℝ :=
  ∑ K ∈ S.powerset.filter (fun K ↦ size K ≤ n ∧ Sees τ K ∧ p K),
    |PolymerGas.cluster Touch (contourWeight β) K|

open scoped Classical in
/-- The clusters in these sums.  This is stated for any condition `p`, so that it does not matter
how a condition that is put together from others is decided. -/
theorem mem_cut {K : Finset (Finset (Bond (D + 1)))} :
    K ∈ S.powerset.filter (fun K ↦ size K ≤ n ∧ Sees τ K ∧ p K) ↔
      K ∈ S.powerset ∧ size K ≤ n ∧ Sees τ K ∧ p K :=
  Finset.mem_filter

theorem abs_cutSum_le : |cutSum β S n τ p| ≤ cutAbs β S n τ p :=
  Finset.abs_sum_le_sum_abs _ _

/-- A sum over two kinds of clusters. -/
theorem cutSum_split (h₁ : ∀ K, p K ↔ r K ∨ s K) (h₂ : ∀ K, ¬ (r K ∧ s K)) :
    cutSum β S n τ p = cutSum β S n τ r + cutSum β S n τ s := by
  classical
  unfold cutSum
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  by_cases hx : size K ≤ n ∧ Sees τ K
  · by_cases hr : r K
    · have a₁ : size K ≤ n ∧ Sees τ K ∧ p K := ⟨hx.1, hx.2, (h₁ K).2 (Or.inl hr)⟩
      have a₂ : size K ≤ n ∧ Sees τ K ∧ r K := ⟨hx.1, hx.2, hr⟩
      have a₃ : ¬ (size K ≤ n ∧ Sees τ K ∧ s K) := fun h ↦ h₂ K ⟨hr, h.2.2⟩
      rw [ite_eq_left a₁, ite_eq_left a₂, ite_eq_right a₃, add_zero]
    · have a₂ : ¬ (size K ≤ n ∧ Sees τ K ∧ r K) := fun h ↦ hr h.2.2
      by_cases hs : s K
      · have a₁ : size K ≤ n ∧ Sees τ K ∧ p K := ⟨hx.1, hx.2, (h₁ K).2 (Or.inr hs)⟩
        have a₃ : size K ≤ n ∧ Sees τ K ∧ s K := ⟨hx.1, hx.2, hs⟩
        rw [ite_eq_left a₁, ite_eq_right a₂, ite_eq_left a₃, zero_add]
      · have a₁ : ¬ (size K ≤ n ∧ Sees τ K ∧ p K) := fun h ↦ ((h₁ K).1 h.2.2).elim hr hs
        have a₃ : ¬ (size K ≤ n ∧ Sees τ K ∧ s K) := fun h ↦ hs h.2.2
        rw [ite_eq_right a₁, ite_eq_right a₂, ite_eq_right a₃, add_zero]
  · have a₁ : ¬ (size K ≤ n ∧ Sees τ K ∧ p K) := fun h ↦ hx ⟨h.1, h.2.1⟩
    have a₂ : ¬ (size K ≤ n ∧ Sees τ K ∧ r K) := fun h ↦ hx ⟨h.1, h.2.1⟩
    have a₃ : ¬ (size K ≤ n ∧ Sees τ K ∧ s K) := fun h ↦ hx ⟨h.1, h.2.1⟩
    rw [ite_eq_right a₁, ite_eq_right a₂, ite_eq_right a₃, add_zero]

/-- Small clusters that touch `τ` and have nothing over `Q` remain in `S` when they are shifted
by `g`. -/
def Stays (Q : Set (Site D)) (g : Site D → ℤ) (S : Finset (Finset (Bond (D + 1)))) (n : ℕ)
    (τ : Site (D + 1) → ZMod 2) : Prop :=
  ∀ K ⊆ S, Linked near (K.biUnion id) → size K ≤ n → Sees τ K → ¬ Over Q K → slideAll g K ⊆ S

variable {Q : Set (Site D)} {g : Site D → ℤ}

open scoped Classical in
/-- Away from `Q` only clusters that are carried over have a weight. -/
theorem cutSum_away (hS : ∀ Γ ∈ S, Linked near Γ) (h : Stays Q g S n τ) :
    cutSum β S n τ (fun K ↦ ¬ Over Q K ∧ p K) =
      ∑ K ∈ S.powerset.filter (fun K ↦ Carried Q g S τ K ∧ size K ≤ n ∧ p K),
        PolymerGas.cluster Touch (contourWeight β) K := by
  unfold cutSum
  symm
  refine Finset.sum_subset (fun K hK ↦ ?_) fun K hK hK' ↦ ?_
  · obtain ⟨hKS, hc, hn, hp⟩ := Finset.mem_filter.1 hK
    exact (mem_cut (p := fun K ↦ ¬ Over Q K ∧ p K)).2
      ⟨hKS, hn, hc.sees, fun ⟨b, hb, hbQ⟩ ↦ hc.away b hb hbQ, hp⟩
  · obtain ⟨hKS, hn, hsee, hQ, hp⟩ := (mem_cut (p := fun K ↦ ¬ Over Q K ∧ p K)).1 hK
    have hKS' := Finset.mem_powerset.1 hKS
    by_contra hne
    have hlink := linked_of_cluster_ne_zero (fun Γ hΓ ↦ hS Γ (hKS' hΓ)) hne
    exact hK' (Finset.mem_filter.2 ⟨hKS, ⟨hlink, fun b hb hbQ ↦ hQ ⟨b, hb, hbQ⟩,
      h K hKS' hlink hn hsee hQ, hsee, hKS'⟩, hn, hp⟩)

/-- **The clusters with nothing over `Q` do not notice the change**: the shift is a bijection that
keeps their weights.  This also holds for those among them that satisfy a condition `p` that does
not change under the shift. -/
theorem cutSum_away_eq (h : Shifted Q g τ₀ τ) (hS : ∀ Γ ∈ S, Linked near Γ)
    (h₁ : Stays Q g S n τ₀) (h₂ : Stays Q (-g) S n τ) (hp : ∀ K, p (slideAll g K) ↔ p K) :
    cutSum β S n τ₀ (fun K ↦ ¬ Over Q K ∧ p K) = cutSum β S n τ (fun K ↦ ¬ Over Q K ∧ p K) := by
  classical
  rw [cutSum_away hS h₁, cutSum_away hS h₂]
  refine Finset.sum_bij' (fun K _ ↦ slideAll g K) (fun K _ ↦ slideAll (-g) K) (fun K hK ↦ ?_)
    (fun K hK ↦ ?_) (fun K _ ↦ slideAll_neg g K) (fun K _ ↦ slideAll_neg' g K) fun K hK ↦ ?_
  · obtain ⟨-, hc, hn, hpK⟩ := Finset.mem_filter.1 hK
    have h₃ := (h.carried (β := β) hc).1
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h₃.sub, h₃, ?_, (hp K).2 hpK⟩
    rw [size_slideAll]
    exact hn
  · obtain ⟨-, hc, hn, hpK⟩ := Finset.mem_filter.1 hK
    have h₃ := (h.symm.carried (β := β) hc).1
    rw [neg_neg] at h₃
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h₃.sub, h₃, ?_, ?_⟩
    · rw [size_slideAll]
      exact hn
    · have h₄ := hp (slideAll (-g) K)
      rw [slideAll_neg'] at h₄
      exact h₄.1 hpK
  · exact (h.carried (Finset.mem_filter.1 hK).2.1).2.symm

/-- The clusters over `Q`, and the others. -/
theorem cutSum_over (Q : Set (Site D)) : cutSum β S n τ (fun _ ↦ True) =
    cutSum β S n τ (Over Q) + cutSum β S n τ fun K ↦ ¬ Over Q K ∧ True := by
  refine cutSum_split (fun K ↦ ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩) fun K h ↦ h.2.1 h.1
  by_cases h : Over Q K
  · exact Or.inl h
  · exact Or.inr ⟨h, trivial⟩

/-- **One change.**  Over the cells that are not in `Q` the surface `τ` is `τ₀`, shifted by `g`.
Then only the clusters over `Q` make a difference. -/
theorem abs_cutSum_sub_le (h : Shifted Q g τ₀ τ) (hS : ∀ Γ ∈ S, Linked near Γ)
    (h₁ : Stays Q g S n τ₀) (h₂ : Stays Q (-g) S n τ) :
    |cutSum β S n τ (fun _ ↦ True) - cutSum β S n τ₀ (fun _ ↦ True)| ≤
      cutAbs β S n τ (Over Q) + cutAbs β S n τ₀ (Over Q) := by
  have e := cutSum_away_eq (β := β) (p := fun _ ↦ True) h hS h₁ h₂ fun _ ↦ Iff.rfl
  have e₁ := cutSum_over (β := β) (S := S) (n := n) (τ := τ) Q
  have e₂ := cutSum_over (β := β) (S := S) (n := n) (τ := τ₀) Q
  have b₁ := abs_le.1 (abs_cutSum_le (β := β) (S := S) (n := n) (τ := τ) (p := Over Q))
  have b₂ := abs_le.1 (abs_cutSum_le (β := β) (S := S) (n := n) (τ := τ₀) (p := Over Q))
  rw [abs_le]
  constructor
  · linarith [b₁.1, b₂.2]
  · linarith [b₁.2, b₂.1]

variable {Q₁ Q₂ : Set (Site D)} {g₁ g₁' g₂ g₂' : Site D → ℤ}
  {τ₁ τ₂ τ₁₂ : Site (D + 1) → ZMod 2}

/-- The clusters over both sets, those with nothing over `Q₁`, and those over `Q₁` with nothing
over `Q₂`. -/
theorem cutSum_three (Q₁ Q₂ : Set (Site D)) : cutSum β S n τ (fun _ ↦ True) =
    cutSum β S n τ (fun K ↦ Over Q₁ K ∧ Over Q₂ K) +
      cutSum β S n τ (fun K ↦ ¬ Over Q₂ K ∧ Over Q₁ K) +
        cutSum β S n τ fun K ↦ ¬ Over Q₁ K ∧ True := by
  have h : cutSum β S n τ (Over Q₁) = cutSum β S n τ (fun K ↦ Over Q₁ K ∧ Over Q₂ K) +
      cutSum β S n τ fun K ↦ ¬ Over Q₂ K ∧ Over Q₁ K := by
    refine cutSum_split (fun K ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩) fun K h ↦ h.2.1 h.1.2
    · by_cases h' : Over Q₂ K
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h', h⟩
    · rcases h with h | h
      · exact h.1
      · exact h.2
  rw [cutSum_over Q₁, h]

/-- **Two changes.**  The surface `τ` differs from `τ₁` by a change over `Q₁`, and `τ₂` from `τ₁₂`
as well; `τ` differs from `τ₂` by a change over `Q₂`, and `τ₁` from `τ₁₂` as well.  Then the double
difference of the sums is bounded by the clusters over both sets. -/
theorem abs_cutSum_double_le (hS : ∀ Γ ∈ S, Linked near Γ)
    (h₁ : Shifted Q₁ g₁ τ₁ τ) (h₁' : Shifted Q₁ g₁' τ₁₂ τ₂)
    (h₂ : Shifted Q₂ g₂ τ₂ τ) (h₂' : Shifted Q₂ g₂' τ₁₂ τ₁)
    (s₁ : Stays Q₁ g₁ S n τ₁ ∧ Stays Q₁ (-g₁) S n τ)
    (s₁' : Stays Q₁ g₁' S n τ₁₂ ∧ Stays Q₁ (-g₁') S n τ₂)
    (s₂ : Stays Q₂ g₂ S n τ₂ ∧ Stays Q₂ (-g₂) S n τ)
    (s₂' : Stays Q₂ g₂' S n τ₁₂ ∧ Stays Q₂ (-g₂') S n τ₁) :
    |cutSum β S n τ (fun _ ↦ True) - cutSum β S n τ₁ (fun _ ↦ True) -
        cutSum β S n τ₂ (fun _ ↦ True) + cutSum β S n τ₁₂ (fun _ ↦ True)| ≤
      cutAbs β S n τ (fun K ↦ Over Q₁ K ∧ Over Q₂ K) +
        cutAbs β S n τ₁ (fun K ↦ Over Q₁ K ∧ Over Q₂ K) +
        cutAbs β S n τ₂ (fun K ↦ Over Q₁ K ∧ Over Q₂ K) +
        cutAbs β S n τ₁₂ fun K ↦ Over Q₁ K ∧ Over Q₂ K := by
  -- clusters with nothing over `Q₁`
  have a₁ := cutSum_away_eq (β := β) (p := fun _ ↦ True) h₁ hS s₁.1 s₁.2 fun _ ↦ Iff.rfl
  have a₂ := cutSum_away_eq (β := β) (p := fun _ ↦ True) h₁' hS s₁'.1 s₁'.2 fun _ ↦ Iff.rfl
  -- clusters over `Q₁` with nothing over `Q₂`
  have a₃ := cutSum_away_eq (β := β) (p := Over Q₁) h₂ hS s₂.1 s₂.2 (over_slideAll Q₁ g₂)
  have a₄ := cutSum_away_eq (β := β) (p := Over Q₁) h₂' hS s₂'.1 s₂'.2 (over_slideAll Q₁ g₂')
  have t := cutSum_three (β := β) (S := S) (n := n) (τ := τ) Q₁ Q₂
  have t₁ := cutSum_three (β := β) (S := S) (n := n) (τ := τ₁) Q₁ Q₂
  have t₂ := cutSum_three (β := β) (S := S) (n := n) (τ := τ₂) Q₁ Q₂
  have t₁₂ := cutSum_three (β := β) (S := S) (n := n) (τ := τ₁₂) Q₁ Q₂
  have b := abs_le.1 (abs_cutSum_le (β := β) (S := S) (n := n) (τ := τ)
    (p := fun K ↦ Over Q₁ K ∧ Over Q₂ K))
  have b₁ := abs_le.1 (abs_cutSum_le (β := β) (S := S) (n := n) (τ := τ₁)
    (p := fun K ↦ Over Q₁ K ∧ Over Q₂ K))
  have b₂ := abs_le.1 (abs_cutSum_le (β := β) (S := S) (n := n) (τ := τ₂)
    (p := fun K ↦ Over Q₁ K ∧ Over Q₂ K))
  have b₁₂ := abs_le.1 (abs_cutSum_le (β := β) (S := S) (n := n) (τ := τ₁₂)
    (p := fun K ↦ Over Q₁ K ∧ Over Q₂ K))
  rw [abs_le]
  constructor
  · linarith [b.1, b₁.2, b₂.2, b₁₂.1]
  · linarith [b.2, b₁.1, b₂.1, b₁₂.2]

end Cut

/-! ## 3. Clusters over given cells are rare -/

section Count

variable {Λ : Finset (Site (D + 1))} {β : ℝ} {n : ℕ} {τ : Site (D + 1) → ZMod 2}
  {p : Finset (Finset (Bond (D + 1))) → Prop}

/-- **A bound for the clusters with a property `p`.**  Suppose that `exp (-β / 4 * m)` is at most
`E b` if a cluster with this property comes near the plaquette `b` and has `m` plaquettes.  Then the
sum over these clusters is at most a constant times the sum of `E b` over the plaquettes of `τ`. -/
theorem cutAbs_le (hD : 1 ≤ D) (hβ : 64 * ((D + 1 : ℕ) : ℝ) ≤ β) {E : Bond (D + 1) → ℝ}
    (hE₀ : ∀ b, 0 ≤ E b)
    (hE : ∀ K, Linked near (K.biUnion id) → p K → ∀ a ∈ K.biUnion id, ∀ b ∈ near a,
      Real.exp (-β / 4 * ((K.biUnion id).card : ℝ)) ≤ E b) :
    cutAbs β (contours Λ) n τ p ≤ 16 * ((D + 1 : ℕ) : ℝ) * ∑ b ∈ visible Λ τ, E b := by
  classical
  have hd : 2 ≤ D + 1 := by omega
  obtain ⟨F, hF⟩ : ∃ F : Finset (Finset (Bond (D + 1))) → ℝ, ∀ K, F K =
      |PolymerGas.cluster Touch (contourWeight β) K| * sizeWeight β K := ⟨_, fun _ ↦ rfl⟩
  have hF₀ : ∀ K, 0 ≤ F K := fun K ↦ by
    rw [hF]
    exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  obtain ⟨G, hG⟩ : ∃ G : Bond (D + 1) → Finset (Finset (Bond (D + 1))) → ℝ, ∀ b K, G b K =
      if ∃ Γ ∈ K, ∃ a ∈ Γ, b ∈ near a then F K else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have hG₀ : ∀ b K, 0 ≤ G b K := by
    intro b K
    rw [hG]
    split_ifs
    · exact hF₀ K
    · exact le_rfl
  have hnn : ∀ K, ∀ b ∈ visible Λ τ, 0 ≤ G b K * E b := fun K b _ ↦
    mul_nonneg (hG₀ b K) (hE₀ b)
  have hterm : ∀ K ∈ (contours Λ).powerset.filter (fun K ↦ size K ≤ n ∧ Sees τ K ∧ p K),
      |PolymerGas.cluster Touch (contourWeight β) K| ≤ ∑ b ∈ visible Λ τ, G b K * E b := by
    intro K hK
    obtain ⟨hKS', -, hsee, hpK⟩ := Finset.mem_filter.1 hK
    have hKS := Finset.mem_powerset.1 hKS'
    by_cases hc : PolymerGas.cluster Touch (contourWeight β) K = 0
    · rw [hc, abs_zero]
      exact Finset.sum_nonneg (hnn K)
    have hlink := linked_of_cluster_ne_zero (fun Γ hΓ ↦ (mem_contours.1 (hKS hΓ)).2.2) hc
    have hsize : ((K.biUnion id).card : ℝ) ≤ size K := by
      have h₁ : (K.biUnion id).card ≤ size K := Finset.card_biUnion_le
      exact_mod_cast h₁
    obtain ⟨Γ, hΓ, a, ha, b, hb, hvis⟩ := exists_visible hKS hsee
    have haK : a ∈ K.biUnion id := Finset.mem_biUnion.2 ⟨Γ, hΓ, ha⟩
    have hGb : G b K = F K := by
      rw [hG]
      exact ite_eq_left ⟨Γ, hΓ, a, ha, hb⟩
    have hfin : |PolymerGas.cluster Touch (contourWeight β) K| ≤ G b K * E b := by
      rw [hGb, hF]
      exact abs_cluster_le hβ hsize (hE K hlink hpK a haK b hb)
    exact hfin.trans (Finset.single_le_sum (f := fun b ↦ G b K * E b) (hnn K) hvis)
  have hGsum : ∀ b, ∑ K ∈ (contours Λ).powerset, G b K ≤ 16 * ((D + 1 : ℕ) : ℝ) := by
    intro b
    rw [Finset.sum_congr rfl fun K _ ↦ hG b K, ← Finset.sum_filter,
      Finset.sum_congr rfl fun K _ ↦ hF K]
    exact sum_near_le hd hβ (fun Γ hΓ ↦ hΓ) b
  calc cutAbs β (contours Λ) n τ p
      ≤ ∑ K ∈ (contours Λ).powerset.filter (fun K ↦ size K ≤ n ∧ Sees τ K ∧ p K),
          ∑ b ∈ visible Λ τ, G b K * E b := Finset.sum_le_sum hterm
    _ ≤ ∑ K ∈ (contours Λ).powerset, ∑ b ∈ visible Λ τ, G b K * E b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun K _ _ ↦ Finset.sum_nonneg (hnn K)
    _ = ∑ b ∈ visible Λ τ, (∑ K ∈ (contours Λ).powerset, G b K) * E b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ b ∈ visible Λ τ, 16 * ((D + 1 : ℕ) : ℝ) * E b :=
        Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right (hGsum b) (hE₀ b)
    _ = 16 * ((D + 1 : ℕ) : ℝ) * ∑ b ∈ visible Λ τ, E b := (Finset.mul_sum _ _ _).symm

/-- A linked set that comes near `b` and contains `c` has at least as many plaquettes as the cells
below `b` and `c` are apart. -/
theorem dist_tail_le {A : Finset (Bond (D + 1))} (hA : Linked near A) {a b c : Bond (D + 1)}
    (ha : a ∈ A) (hc : c ∈ A) (hb : b ∈ near a) :
    dist (Fin.tail b.1) (Fin.tail c.1) ≤ (A.card : ℝ) := by
  refine (dist_pi_le_iff (Nat.cast_nonneg _)).2 fun j ↦ ?_
  have h₁ := le_card_of_near hA ha hc hb j.succ
  have h₂ : ((|b.1 j.succ - c.1 j.succ| : ℤ) : ℝ) ≤ ((A.card : ℤ) : ℝ) := Int.cast_le.2 h₁
  rw [Int.cast_abs, Int.cast_sub, Int.cast_natCast] at h₂
  change dist (b.1 j.succ) (c.1 j.succ) ≤ (A.card : ℝ)
  rw [Int.dist_eq]
  exact h₂

/-- The influence of the cells of `Q` on the cell `v`. -/
noncomputable def pull (α : ℝ) (Q : Finset (Site D)) (v : Site D) : ℝ :=
  ∑ q ∈ Q, Real.exp (-(α * dist v q))

theorem pull_nonneg (α : ℝ) (Q : Finset (Site D)) (v : Site D) : 0 ≤ pull α Q v :=
  Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

/-- A linked set over `Q` near the plaquette `b`. -/
theorem exp_card_le {α : ℝ} (hα : 0 ≤ α) {Q : Finset (Site D)}
    {K : Finset (Finset (Bond (D + 1)))} (hK : Linked near (K.biUnion id))
    (hQ : Over (↑Q : Set (Site D)) K) {a b : Bond (D + 1)} (ha : a ∈ K.biUnion id)
    (hb : b ∈ near a) :
    Real.exp (-(α * ((K.biUnion id).card : ℝ))) ≤ pull α Q (Fin.tail b.1) := by
  obtain ⟨c, hc, hcQ⟩ := hQ
  have h₁ := mul_le_mul_of_nonneg_left (dist_tail_le hK ha hc hb) hα
  have h₂ : Real.exp (-(α * dist (Fin.tail b.1) (Fin.tail c.1))) ≤ pull α Q (Fin.tail b.1) :=
    Finset.single_le_sum (f := fun q ↦ Real.exp (-(α * dist (Fin.tail b.1) q)))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_coe.1 hcQ)
  exact (Real.exp_le_exp.2 (neg_le_neg h₁)).trans h₂

/-- **The clusters over `Q`.**  The rate `α` may be chosen.  What it leaves of `β / 4` stands in
front, because a cluster has at least one plaquette. -/
theorem cutAbs_over_le (hD : 1 ≤ D) (hβ : 64 * ((D + 1 : ℕ) : ℝ) ≤ β) {α : ℝ} (hα : 0 ≤ α)
    (hα' : α ≤ β / 4) (Q : Finset (Site D)) :
    cutAbs β (contours Λ) n τ (Over (↑Q : Set (Site D))) ≤
      16 * ((D + 1 : ℕ) : ℝ) * Real.exp (-(β / 4 - α)) *
        ∑ b ∈ visible Λ τ, pull α Q (Fin.tail b.1) := by
  have key : cutAbs β (contours Λ) n τ (Over (↑Q : Set (Site D))) ≤
      16 * ((D + 1 : ℕ) : ℝ) *
        ∑ b ∈ visible Λ τ, Real.exp (-(β / 4 - α)) * pull α Q (Fin.tail b.1) := by
    refine cutAbs_le hD hβ (fun b ↦ mul_nonneg (Real.exp_pos _).le (pull_nonneg _ _ _))
      fun K hK hQ a ha b hb ↦ ?_
    have h₁ : (1 : ℝ) ≤ ((K.biUnion id).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 ⟨a, ha⟩
    have h₂ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hα')
    have h₃ : Real.exp (-β / 4 * ((K.biUnion id).card : ℝ)) ≤
        Real.exp (-(β / 4 - α)) * Real.exp (-(α * ((K.biUnion id).card : ℝ))) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    exact h₃.trans (mul_le_mul_of_nonneg_left (exp_card_le hα hK hQ ha hb) (Real.exp_pos _).le)
  rwa [← Finset.mul_sum, ← mul_assoc] at key

/-- **The clusters over `Q₁` and over `Q₂`.** -/
theorem cutAbs_both_le (hD : 1 ≤ D) (hβ : 64 * ((D + 1 : ℕ) : ℝ) ≤ β) {α : ℝ} (hα : 0 ≤ α)
    (hα' : 2 * α ≤ β / 4) (Q₁ Q₂ : Finset (Site D)) :
    cutAbs β (contours Λ) n τ
        (fun K ↦ Over (↑Q₁ : Set (Site D)) K ∧ Over (↑Q₂ : Set (Site D)) K) ≤
      16 * ((D + 1 : ℕ) : ℝ) * Real.exp (-(β / 4 - 2 * α)) * ∑ b ∈ visible Λ τ,
        pull α Q₁ (Fin.tail b.1) * pull α Q₂ (Fin.tail b.1) := by
  have key : cutAbs β (contours Λ) n τ
      (fun K ↦ Over (↑Q₁ : Set (Site D)) K ∧ Over (↑Q₂ : Set (Site D)) K) ≤
      16 * ((D + 1 : ℕ) : ℝ) * ∑ b ∈ visible Λ τ, Real.exp (-(β / 4 - 2 * α)) *
        (pull α Q₁ (Fin.tail b.1) * pull α Q₂ (Fin.tail b.1)) := by
    refine cutAbs_le hD hβ (fun b ↦ mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (pull_nonneg _ _ _) (pull_nonneg _ _ _))) fun K hK hQ a ha b hb ↦ ?_
    have h₁ : (1 : ℝ) ≤ ((K.biUnion id).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 ⟨a, ha⟩
    have h₂ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hα')
    have h₃ : Real.exp (-β / 4 * ((K.biUnion id).card : ℝ)) ≤
        Real.exp (-(β / 4 - 2 * α)) * (Real.exp (-(α * ((K.biUnion id).card : ℝ))) *
          Real.exp (-(α * ((K.biUnion id).card : ℝ)))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    exact h₃.trans (mul_le_mul_of_nonneg_left (mul_le_mul (exp_card_le hα hK hQ.1 ha hb)
      (exp_card_le hα hK hQ.2 ha hb) (Real.exp_pos _).le (pull_nonneg _ _ _)) (Real.exp_pos _).le)
  rwa [← Finset.mul_sum, ← mul_assoc] at key

end Count

end ColdIsing.GroupGas
