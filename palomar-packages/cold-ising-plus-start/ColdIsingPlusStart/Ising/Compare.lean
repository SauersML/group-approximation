/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.FarClusters

/-!
# Shifting parts of a surface hardly changes the partition function of the contours

Let `τ₀` and `τ` be two surfaces in `ℤ^(D+1)`, and let `Z(τ)` be the partition function of the
contours in `Λ` that are far from the plaquettes of `τ`.  Suppose that `τ` arises from `τ₀` by
vertical shifts: over the cell `v` by `g v`, where `g` is constant around each cell that does not
belong to a set `Q`.  Then `Z(τ)` and `Z(τ₀)` differ only by the clusters that come near `Q` or that
are so large that a shift may lead them out of `Λ`.

The reason: the plaquettes of a cluster form a linked set, so away from `Q` the whole cluster is
shifted by one number.  The shifted cluster has the same weight, and it touches `τ` if and only if
the cluster touches `τ₀`.

* `Shifted Q g τ₀ τ`: away from the cells of `Q` the surface `τ` is `τ₀`, shifted by `g`.
* `abs_log_sub_le`: the difference of the logarithms is at most the sum of `|cluster K|` over the
  clusters `K` that touch one of the surfaces and are `Lost`, that is, have a plaquette over `Q` or
  leave the given set of contours when they are shifted.
* `sum_near_le`: the clusters near a given plaquette have a bounded sum, even if each of them is
  multiplied by `exp ((β - 24 * d) * size)`.
* `abs_log_sub_slab_le`: if `Λ` contains all sites over a set `U` of cells up to the distance `r`
  from a level, then the difference is at most a constant times the sum, over the plaquettes `p` of
  the two surfaces, of `∑ q ∈ Q, exp (-β / 4 * dist p q)` and of `exp (-β / 4 * n)`.  Here `n` is
  the distance that a cluster has to bridge before a shift can lead it out of `Λ`.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Compare

open Contours LinkedSets TrueLaw

/-! ## 1. Translations -/

section Translate

variable {d : ℕ}

/-- The plaquette `b`, moved by the vector `w`. -/
def translate (w : Site d) (b : Bond d) : Bond d :=
  (b.1 + w, b.2)

theorem translate_neg (w : Site d) (b : Bond d) : translate (-w) (translate w b) = b :=
  Prod.ext (add_neg_cancel_right b.1 w) rfl

theorem translate_neg' (w : Site d) (b : Bond d) : translate w (translate (-w) b) = b := by
  have h := translate_neg (-w) b
  rwa [neg_neg] at h

theorem translate_injective (w : Site d) : Function.Injective (translate w) := by
  intro a b h
  rw [← translate_neg w a, h, translate_neg]

theorem translate_square {x : Site d} {i j : Fin d} {b : Bond d} (w : Site d)
    (h : b ∈ square x i j) : translate w b ∈ square (x + w) i j := by
  have e : ∀ k : Fin d, x + (Pi.single k 1 : Site d) + w = x + w + (Pi.single k 1 : Site d) :=
    fun k ↦ add_right_comm _ _ _
  rcases mem_square.1 h with h | h | h | h
  · rw [h]
    exact mem_square.2 (Or.inl rfl)
  · rw [h]
    exact mem_square.2 (Or.inr (Or.inl (Prod.ext (e i) rfl)))
  · rw [h]
    exact mem_square.2 (Or.inr (Or.inr (Or.inl rfl)))
  · rw [h]
    exact mem_square.2 (Or.inr (Or.inr (Or.inr (Prod.ext (e j) rfl))))

theorem translate_near {a b : Bond d} (w : Site d) (h : b ∈ near a) :
    translate w b ∈ near (translate w a) := by
  obtain ⟨x, i, j, hij, h₁, h₂⟩ := mem_near.1 h
  exact mem_near.2 ⟨_, i, j, hij, translate_square w h₁, translate_square w h₂⟩

theorem touch_translate (w : Site d) (A B : Finset (Bond d)) :
    Touch (A.image (translate w)) (B.image (translate w)) ↔ Touch A B := by
  constructor
  · rintro ⟨a', ha', b', hb', h⟩
    obtain ⟨a, ha, ea⟩ := Finset.mem_image.1 ha'
    obtain ⟨b, hb, eb⟩ := Finset.mem_image.1 hb'
    have h' := translate_near (-w) h
    rw [← ea, ← eb, translate_neg, translate_neg] at h'
    exact ⟨a, ha, b, hb, h'⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, _, Finset.mem_image_of_mem _ hb, translate_near w h⟩

/-- The weight of a cluster does not change if the cluster is moved. -/
theorem cluster_translate (β : ℝ) (w : Site d) (K : Finset (Finset (Bond d))) :
    PolymerGas.cluster Touch (contourWeight β) (K.image fun Γ ↦ Γ.image (translate w)) =
      PolymerGas.cluster Touch (contourWeight β) K := by
  have hinj : Function.Injective fun Γ : Finset (Bond d) ↦ Γ.image (translate w) :=
    Finset.image_injective (translate_injective w)
  have hw : ∀ Γ : Finset (Bond d),
      contourWeight β (Γ.image (translate w)) = contourWeight β Γ := by
    intro Γ
    change Real.exp (-β * ((Γ.image (translate w)).card : ℝ)) = Real.exp (-β * (Γ.card : ℝ))
    rw [Finset.card_image_of_injective _ (translate_injective w)]
  have h := PolymerGas.cluster_map (inc := Touch) (inc' := Touch) (w := contourWeight β)
    (w' := contourWeight β) ⟨_, hinj⟩ (fun A B ↦ touch_translate w A B) hw K
  rw [Finset.map_eq_image] at h
  exact h

/-- The boundary of a translated set. -/
theorem bdry_translate (w : Site d) (V : Finset (Site d)) :
    bdry (V.image fun x ↦ x + w) = (bdry V).image (translate w) := by
  have hind : ∀ x : Site d, ind (V.image fun x ↦ x + w) (x + w) = ind V x := by
    intro x
    by_cases hx : x ∈ V
    · have hm : x + w ∈ V.image fun x ↦ x + w := Finset.mem_image_of_mem (fun x ↦ x + w) hx
      rw [ind_of_mem hx, ind_of_mem hm]
    · have hm : x + w ∉ V.image fun x ↦ x + w := by
        intro h
        obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h
        have e' : y = x := add_right_cancel e
        rw [e'] at hy
        exact hx hy
      rw [ind_of_notMem hx, ind_of_notMem hm]
  have hbd : ∀ b : Bond d, bd (ind (V.image fun x ↦ x + w)) (translate w b) = bd (ind V) b := by
    intro b
    have e : b.1 + w + (Pi.single b.2 1 : Site d) = b.1 + (Pi.single b.2 1 : Site d) + w :=
      add_right_comm _ _ _
    change ind (V.image fun x ↦ x + w) (b.1 + w) +
        ind (V.image fun x ↦ x + w) (b.1 + w + (Pi.single b.2 1 : Site d)) =
      ind V b.1 + ind V (b.1 + (Pi.single b.2 1 : Site d))
    rw [e, hind, hind]
  refine Finset.ext fun c ↦ ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · refine Finset.mem_image.2 ⟨translate (-w) c, mem_bdry.2 ?_, translate_neg' w c⟩
    rw [← hbd, translate_neg']
    exact mem_bdry.1 hc
  · obtain ⟨b, hb, e⟩ := Finset.mem_image.1 hc
    rw [← e]
    refine mem_bdry.2 ?_
    rw [hbd]
    exact mem_bdry.1 hb

/-- The two sites of a plaquette of a unit square have coordinates between those of the corners. -/
theorem ends_square {x : Site d} {i j : Fin d} (hij : i ≠ j) {b : Bond d} (hb : b ∈ square x i j)
    (k : Fin d) : x k ≤ b.1 k ∧ b.1 k + (Pi.single b.2 1 : Site d) k ≤ x k + 1 := by
  have hi := single_bounds i k
  have hj := single_bounds j k
  have hs : (Pi.single i 1 : Site d) k + (Pi.single j 1 : Site d) k ≤ 1 := by
    by_cases h : k = i
    · have h' : k ≠ j := fun e ↦ hij (h.symm.trans e)
      rw [Pi.single_eq_of_ne h', add_zero]
      exact hi.2
    · rw [Pi.single_eq_of_ne h, zero_add]
      exact hj.2
  rcases mem_square.1 hb with e | e | e | e
  · rw [e]
    change x k ≤ x k ∧ x k + (Pi.single i 1 : Site d) k ≤ x k + 1
    constructor <;> omega
  · rw [e]
    change x k ≤ x k + (Pi.single i 1 : Site d) k ∧
      x k + (Pi.single i 1 : Site d) k + (Pi.single j 1 : Site d) k ≤ x k + 1
    constructor <;> omega
  · rw [e]
    change x k ≤ x k ∧ x k + (Pi.single j 1 : Site d) k ≤ x k + 1
    constructor <;> omega
  · rw [e]
    change x k ≤ x k + (Pi.single j 1 : Site d) k ∧
      x k + (Pi.single j 1 : Site d) k + (Pi.single i 1 : Site d) k ≤ x k + 1
    constructor <;> omega

/-- The two sites of a plaquette near `a` are at distance at most one from the first site of `a`. -/
theorem beside_near {a b : Bond d} (h : b ∈ near a) (k : Fin d) :
    |b.1 k - a.1 k| ≤ 1 ∧ |b.1 k + (Pi.single b.2 1 : Site d) k - a.1 k| ≤ 1 := by
  obtain ⟨x, i, j, hij, h₁, h₂⟩ := mem_near.1 h
  have h₃ := ends_square hij h₁ k
  have h₄ := ends_square hij h₂ k
  have h₅ := single_bounds a.2 k
  have h₆ := single_bounds b.2 k
  constructor
  · rw [abs_le]
    constructor <;> omega
  · rw [abs_le]
    constructor <;> omega

end Translate

/-! ## 2. Surfaces that arise from each other by vertical shifts -/

section Slide

variable {D : ℕ}

theorem tail_vert (x : Site (D + 1)) (t : ℤ) :
    Fin.tail (x + (Pi.single 0 t : Site (D + 1))) = Fin.tail x := by
  funext j
  change x j.succ + (Pi.single 0 t : Site (D + 1)) j.succ = x j.succ
  rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j), add_zero]

/-- The plaquette `b`, shifted vertically by the value of `g` at the cell of its first site. -/
def slide (g : Site D → ℤ) (b : Bond (D + 1)) : Bond (D + 1) :=
  translate (Pi.single 0 (g (Fin.tail b.1))) b

/-- All plaquettes of `Γ` are shifted. -/
def slideSet (g : Site D → ℤ) (Γ : Finset (Bond (D + 1))) : Finset (Bond (D + 1)) :=
  Γ.image (slide g)

/-- All contours of `K` are shifted. -/
def slideAll (g : Site D → ℤ) (K : Finset (Finset (Bond (D + 1)))) :
    Finset (Finset (Bond (D + 1))) :=
  K.image (slideSet g)

theorem slide_neg (g : Site D → ℤ) (b : Bond (D + 1)) : slide (-g) (slide g b) = b := by
  have h : Fin.tail (slide g b).1 = Fin.tail b.1 := tail_vert _ _
  have e : slide (-g) (slide g b) =
      translate (Pi.single 0 (-g (Fin.tail (slide g b).1))) (slide g b) := rfl
  rw [e, h]
  refine Prod.ext ?_ rfl
  change b.1 + (Pi.single 0 (g (Fin.tail b.1)) : Site (D + 1)) +
    (Pi.single 0 (-g (Fin.tail b.1)) : Site (D + 1)) = b.1
  rw [add_assoc, ← Pi.single_add, add_neg_cancel, Pi.single_zero, add_zero]

theorem slideSet_neg (g : Site D → ℤ) (Γ : Finset (Bond (D + 1))) :
    slideSet (-g) (slideSet g Γ) = Γ := by
  have e : slide (-g) ∘ slide g = id := funext (slide_neg g)
  unfold slideSet
  rw [Finset.image_image, e, Finset.image_id]

theorem slideAll_neg (g : Site D → ℤ) (K : Finset (Finset (Bond (D + 1)))) :
    slideAll (-g) (slideAll g K) = K := by
  have e : slideSet (-g) ∘ slideSet g = id := funext (slideSet_neg g)
  unfold slideAll
  rw [Finset.image_image, e, Finset.image_id]

/-- **Away from the cells of `Q` the surface `τ` is the surface `τ₀`, shifted vertically by `g`.**
For each cell `u` that is not in `Q`, the function `g` has the same value at `u` and at all cells
that have a vertex in common with `u`, and over these cells `τ` is `τ₀`, shifted by this value.  The
cells are points of `ℤ^D`, and `x j.succ` are the coordinates of the cell below the site `x`. -/
structure Shifted (Q : Set (Site D)) (g : Site D → ℤ) (τ₀ τ : Site (D + 1) → ZMod 2) : Prop where
  const : ∀ u ∉ Q, ∀ v : Site D, (∀ j, |v j - u j| ≤ 1) → g v = g u
  spin : ∀ u ∉ Q, ∀ x : Site (D + 1), (∀ j : Fin D, |x j.succ - u j| ≤ 1) →
    τ (x + (Pi.single 0 (g u) : Site (D + 1))) = τ₀ x

variable {Q : Set (Site D)} {g : Site D → ℤ} {τ₀ τ : Site (D + 1) → ZMod 2}

theorem Shifted.symm (h : Shifted Q g τ₀ τ) : Shifted Q (-g) τ τ₀ where
  const u hu v hv := congrArg Neg.neg (h.const u hu v hv)
  spin u hu x hx := by
    have h₁ := h.spin u hu (x + (Pi.single 0 (-g u) : Site (D + 1))) fun j ↦ by
      have e : (x + (Pi.single 0 (-g u) : Site (D + 1))) j.succ = x j.succ :=
        congrFun (tail_vert x (-g u)) j
      rw [e]
      exact hx j
    rw [add_assoc, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero] at h₁
    exact h₁.symm

/-- Near a plaquette `a` away from `Q` the plaquettes of `τ` are those of `τ₀`, shifted. -/
theorem Shifted.bd_eq (h : Shifted Q g τ₀ τ) {a b : Bond (D + 1)} (ha : Fin.tail a.1 ∉ Q)
    (hb : b ∈ near a) :
    bd τ (translate (Pi.single 0 (g (Fin.tail a.1))) b) = bd τ₀ b := by
  have h₁ := h.spin _ ha b.1 fun j ↦ (beside_near hb j.succ).1
  have h₂ := h.spin _ ha (b.1 + (Pi.single b.2 1 : Site (D + 1))) fun j ↦
    (beside_near hb j.succ).2
  have e : b.1 + (Pi.single 0 (g (Fin.tail a.1)) : Site (D + 1)) +
      (Pi.single b.2 1 : Site (D + 1)) = b.1 + (Pi.single b.2 1 : Site (D + 1)) +
        (Pi.single 0 (g (Fin.tail a.1)) : Site (D + 1)) := add_right_comm _ _ _
  change τ (b.1 + (Pi.single 0 (g (Fin.tail a.1)) : Site (D + 1))) +
      τ (b.1 + (Pi.single 0 (g (Fin.tail a.1)) : Site (D + 1)) +
        (Pi.single b.2 1 : Site (D + 1))) =
    τ₀ b.1 + τ₀ (b.1 + (Pi.single b.2 1 : Site (D + 1)))
  rw [e, h₁, h₂]

/-- On a linked set of plaquettes away from `Q` the function `g` is constant. -/
theorem Shifted.const_linked (h : Shifted Q g τ₀ τ) {A : Finset (Bond (D + 1))}
    (hA : Linked near A) (hQ : ∀ c ∈ A, Fin.tail c.1 ∉ Q) {a b : Bond (D + 1)} (ha : a ∈ A)
    (hb : b ∈ A) : g (Fin.tail b.1) = g (Fin.tail a.1) := by
  by_contra hne
  obtain ⟨x, hx, y, hy, hxy⟩ := hA (A.filter fun c ↦ g (Fin.tail c.1) = g (Fin.tail a.1))
    (Finset.filter_subset _ _) ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩
    ⟨b, Finset.mem_sdiff.2 ⟨hb, fun h' ↦ hne (Finset.mem_filter.1 h').2⟩⟩
  have hx' := Finset.mem_sdiff.1 hx
  have h₁ : g (Fin.tail y.1) = g (Fin.tail x.1) :=
    h.const _ (hQ x hx'.1) _ fun j ↦ (beside_near hxy j.succ).1
  exact hx'.2 (Finset.mem_filter.2 ⟨hx'.1, h₁.symm.trans (Finset.mem_filter.1 hy).2⟩)

/-- So the whole set is shifted by one number. -/
theorem Shifted.slide_eq (h : Shifted Q g τ₀ τ) {A : Finset (Bond (D + 1))} (hA : Linked near A)
    (hQ : ∀ c ∈ A, Fin.tail c.1 ∉ Q) {a b : Bond (D + 1)} (ha : a ∈ A) (hb : b ∈ A) :
    slide g b = translate (Pi.single 0 (g (Fin.tail a.1))) b := by
  unfold slide
  rw [h.const_linked hA hQ ha hb]

end Slide

/-! ## 3. Clusters that are carried over, and clusters that are lost -/

section Clusters

variable {D : ℕ}

/-- Some contour of `K` is not far from the plaquettes of `τ`. -/
def Sees {d : ℕ} (τ : Site d → ZMod 2) (K : Finset (Finset (Bond d))) : Prop :=
  ∃ Γ ∈ K, ∃ a ∈ Γ, ∃ b ∈ near a, bd τ b ≠ 0

theorem not_sees_iff {d : ℕ} {τ : Site d → ZMod 2} {K : Finset (Finset (Bond d))} :
    ¬ Sees τ K ↔ ∀ Γ ∈ K, Far (bd τ) Γ := by
  constructor
  · intro h Γ hΓ a ha b hb
    by_contra hne
    exact h ⟨Γ, hΓ, a, ha, b, hb, hne⟩
  · rintro h ⟨Γ, hΓ, a, ha, b, hb, hne⟩
    exact hne (h Γ hΓ a ha b hb)

/-- The cluster `K` touches `τ`, and it has a plaquette over `Q` or leaves the set `S` of contours
when it is shifted by `g`. -/
def Lost (Q : Set (Site D)) (g : Site D → ℤ) (S : Finset (Finset (Bond (D + 1))))
    (τ : Site (D + 1) → ZMod 2) (K : Finset (Finset (Bond (D + 1)))) : Prop :=
  Sees τ K ∧ ((∃ b ∈ K.biUnion id, Fin.tail b.1 ∈ Q) ∨ ¬ slideAll g K ⊆ S)

/-- The other clusters that touch `τ`. -/
structure Carried (Q : Set (Site D)) (g : Site D → ℤ) (S : Finset (Finset (Bond (D + 1))))
    (τ : Site (D + 1) → ZMod 2) (K : Finset (Finset (Bond (D + 1)))) : Prop where
  linked : Linked near (K.biUnion id)
  away : ∀ b ∈ K.biUnion id, Fin.tail b.1 ∉ Q
  stays : slideAll g K ⊆ S
  sees : Sees τ K
  sub : K ⊆ S

variable {Q : Set (Site D)} {g : Site D → ℤ} {τ₀ τ : Site (D + 1) → ZMod 2}
  {S K : Finset (Finset (Bond (D + 1)))} {β : ℝ}

/-- **A cluster away from `Q` that touches `τ₀` becomes, shifted, a cluster that touches `τ`, and it
keeps its weight.** -/
theorem Shifted.carried (h : Shifted Q g τ₀ τ) (hK : Carried Q g S τ₀ K) :
    Carried Q (-g) S τ (slideAll g K) ∧
      PolymerGas.cluster Touch (contourWeight β) (slideAll g K) =
        PolymerGas.cluster Touch (contourWeight β) K := by
  obtain ⟨Γ₀, hΓ₀, a, ha, b, hb, hne⟩ := hK.sees
  have hmem : ∀ Γ ∈ K, ∀ c ∈ Γ, c ∈ K.biUnion id := fun Γ hΓ c hc ↦
    Finset.mem_biUnion.2 ⟨Γ, hΓ, hc⟩
  have haK := hmem Γ₀ hΓ₀ a ha
  obtain ⟨w, hw⟩ : ∃ w : Site (D + 1), w = Pi.single 0 (g (Fin.tail a.1)) := ⟨_, rfl⟩
  have hset : ∀ Γ ∈ K, slideSet g Γ = Γ.image (translate w) := by
    intro Γ hΓ
    refine Finset.image_congr fun c hc ↦ ?_
    rw [hw]
    exact h.slide_eq hK.linked hK.away haK (hmem Γ hΓ c (Finset.mem_coe.1 hc))
  have hall : slideAll g K = K.image fun Γ ↦ Γ.image (translate w) :=
    Finset.image_congr fun Γ hΓ ↦ hset Γ (Finset.mem_coe.1 hΓ)
  have hunion : (slideAll g K).biUnion id = (K.biUnion id).image (translate w) := by
    rw [hall]
    refine Finset.ext fun c ↦ ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
    · obtain ⟨Γ', hΓ', hc'⟩ := Finset.mem_biUnion.1 hc
      obtain ⟨Γ, hΓ, e⟩ := Finset.mem_image.1 hΓ'
      have hc₁ : c ∈ Γ.image (translate w) := by
        have e' : Γ.image (translate w) = Γ' := e
        rw [e']
        exact hc'
      obtain ⟨c', hc₂, e'⟩ := Finset.mem_image.1 hc₁
      exact Finset.mem_image.2 ⟨c', hmem Γ hΓ c' hc₂, e'⟩
    · obtain ⟨c', hc₁, e⟩ := Finset.mem_image.1 hc
      obtain ⟨Γ, hΓ, hc₂⟩ := Finset.mem_biUnion.1 hc₁
      have hc₃ : c ∈ Γ.image (translate w) := Finset.mem_image.2 ⟨c', hc₂, e⟩
      exact Finset.mem_biUnion.2 ⟨Γ.image (translate w),
        Finset.mem_image_of_mem (fun Γ ↦ Γ.image (translate w)) hΓ, hc₃⟩
  refine ⟨⟨?_, fun c hc ↦ ?_, ?_, ?_, hK.stays⟩, ?_⟩
  · rw [hunion]
    exact linked_image (fun _ _ hab ↦ translate_near w hab) hK.linked
  · rw [hunion] at hc
    obtain ⟨c', hc', e⟩ := Finset.mem_image.1 hc
    have e' : Fin.tail c.1 = Fin.tail c'.1 := by
      rw [← e, hw]
      exact tail_vert _ _
    rw [e']
    exact hK.away c' hc'
  · rw [slideAll_neg]
    exact hK.sub
  · refine ⟨slideSet g Γ₀, Finset.mem_image_of_mem (slideSet g) hΓ₀, translate w a, ?_,
      translate w b, translate_near w hb, ?_⟩
    · rw [hset Γ₀ hΓ₀]
      exact Finset.mem_image_of_mem _ ha
    · rw [hw, h.bd_eq (hK.away a haK) hb]
      exact hne
  · rw [hall]
    exact cluster_translate β w K

open scoped Classical in
/-- The shift is a bijection between the clusters that are carried over. -/
theorem Shifted.sum_carried (h : Shifted Q g τ₀ τ) (S : Finset (Finset (Bond (D + 1)))) (β : ℝ) :
    ∑ K ∈ S.powerset.filter (Carried Q g S τ₀),
        PolymerGas.cluster Touch (contourWeight β) K =
      ∑ K ∈ S.powerset.filter (Carried Q (-g) S τ),
        PolymerGas.cluster Touch (contourWeight β) K := by
  refine Finset.sum_bij' (fun K _ ↦ slideAll g K) (fun K _ ↦ slideAll (-g) K) (fun K hK ↦ ?_)
    (fun K hK ↦ ?_) (fun K _ ↦ slideAll_neg g K) (fun K _ ↦ ?_) fun K hK ↦ ?_
  · have h₁ := (h.carried (β := β) (Finset.mem_filter.1 hK).2).1
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h₁.sub, h₁⟩
  · have h₁ := (h.symm.carried (β := β) (Finset.mem_filter.1 hK).2).1
    rw [neg_neg] at h₁
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h₁.sub, h₁⟩
  · have h₁ := slideAll_neg (-g) K
    rw [neg_neg] at h₁
    exact h₁
  · exact (h.carried (Finset.mem_filter.1 hK).2).2.symm

open scoped Classical in
/-- The clusters that touch `τ` are carried over or lost. -/
theorem log_sub_eq (hS : ∀ Γ ∈ S, Linked near Γ) (Q : Set (Site D)) (g : Site D → ℤ)
    (τ : Site (D + 1) → ZMod 2) (β : ℝ) :
    Real.log (PolymerGas.Z Touch (contourWeight β) S) -
        Real.log (PolymerGas.Z Touch (contourWeight β) (S.filter fun Γ ↦ Far (bd τ) Γ)) =
      ∑ K ∈ S.powerset.filter (Carried Q g S τ), PolymerGas.cluster Touch (contourWeight β) K +
        ∑ K ∈ S.powerset.filter (Lost Q g S τ),
          PolymerGas.cluster Touch (contourWeight β) K := by
  rw [PolymerGas.log_Z_sub, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  have hKS := Finset.mem_powerset.1 hK
  by_cases hs : Sees τ K
  · have h₀ : ¬ ∀ Γ ∈ K, Far (bd τ) Γ := fun h ↦ not_sees_iff.2 h hs
    rw [ite_eq_right h₀]
    by_cases hc : PolymerGas.cluster Touch (contourWeight β) K = 0
    · rw [hc, ite_self, ite_self, add_zero]
    · have hlink := linked_of_cluster_ne_zero (fun Γ hΓ ↦ hS Γ (hKS hΓ)) hc
      by_cases hl : Lost Q g S τ K
      · have h₁ : ¬ Carried Q g S τ K := by
          intro h
          rcases hl.2 with ⟨b, hb, hbQ⟩ | h'
          · exact h.away b hb hbQ
          · exact h' h.stays
        rw [ite_eq_right h₁, ite_eq_left hl, zero_add]
      · have h₁ : Carried Q g S τ K :=
          ⟨hlink, fun b hb hbQ ↦ hl ⟨hs, Or.inl ⟨b, hb, hbQ⟩⟩,
            by_contra fun h' ↦ hl ⟨hs, Or.inr h'⟩, hs, hKS⟩
        rw [ite_eq_left h₁, ite_eq_right hl, add_zero]
  · have h₁ : ¬ Carried Q g S τ K := fun h ↦ hs h.sees
    have h₂ : ¬ Lost Q g S τ K := fun h ↦ hs h.1
    rw [ite_eq_left (not_sees_iff.1 hs), ite_eq_right h₁, ite_eq_right h₂, add_zero]

open scoped Classical in
/-- **Only the lost clusters make a difference.**  Let `τ` be `τ₀`, shifted by `g` away from `Q`.
Then the partition functions of the contours of `S` that are far from `τ` and from `τ₀` differ at
most by the clusters that are lost, in one direction or in the other. -/
theorem abs_log_sub_le (h : Shifted Q g τ₀ τ) (hS : ∀ Γ ∈ S, Linked near Γ) (β : ℝ) :
    |Real.log (PolymerGas.Z Touch (contourWeight β) (S.filter fun Γ ↦ Far (bd τ) Γ)) -
        Real.log (PolymerGas.Z Touch (contourWeight β) (S.filter fun Γ ↦ Far (bd τ₀) Γ))| ≤
      ∑ K ∈ S.powerset.filter (Lost Q g S τ₀),
          |PolymerGas.cluster Touch (contourWeight β) K| +
        ∑ K ∈ S.powerset.filter (Lost Q (-g) S τ),
          |PolymerGas.cluster Touch (contourWeight β) K| := by
  have h₁ := log_sub_eq hS Q g τ₀ β
  have h₂ := log_sub_eq hS Q (-g) τ β
  have h₃ := h.sum_carried S β
  have h₄ := Finset.abs_sum_le_sum_abs (fun K ↦ PolymerGas.cluster Touch (contourWeight β) K)
    (S.powerset.filter (Lost Q g S τ₀))
  have h₅ := Finset.abs_sum_le_sum_abs (fun K ↦ PolymerGas.cluster Touch (contourWeight β) K)
    (S.powerset.filter (Lost Q (-g) S τ))
  have h₆ := abs_le.1 h₄
  have h₇ := abs_le.1 h₅
  rw [abs_le]
  constructor
  · linarith [h₆.1, h₇.2]
  · linarith [h₆.2, h₇.1]

end Clusters

/-! ## 4. Clusters near a plaquette -/

section Near

variable {d : ℕ} {Λ : Finset (Site d)} {β : ℝ}

open scoped Classical in
/-- **The clusters near a given plaquette.**  Their sum is bounded, even if each cluster is
multiplied by the exponential of `β - 24 * d` times its number of plaquettes. -/
theorem sum_near_le (hd : 2 ≤ d) (hβ : 64 * (d : ℝ) ≤ β) {S : Finset (Finset (Bond d))}
    (hS : ∀ Γ ∈ S, Γ ∈ contours Λ) (p : Bond d) :
    ∑ K ∈ S.powerset.filter (fun K ↦ ∃ Γ ∈ K, ∃ a ∈ Γ, p ∈ near a),
        |PolymerGas.cluster Touch (contourWeight β) K| * sizeWeight β K ≤ 16 * d := by
  obtain ⟨F, hF⟩ : ∃ F : Finset (Finset (Bond d)) → ℝ, ∀ K, F K =
      |PolymerGas.cluster Touch (contourWeight β) K| * sizeWeight β K := ⟨_, fun _ ↦ rfl⟩
  have hF₀ : ∀ K, 0 ≤ F K := fun K ↦ by
    rw [hF]
    exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hite : ∀ (Γ : Finset (Bond d)) (K : Finset (Finset (Bond d))),
      0 ≤ if Γ ∈ K then F K else 0 := by
    intro Γ K
    split_ifs
    · exact hF₀ K
    · exact le_rfl
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = S.filter fun Γ ↦ ∃ b ∈ near p, b ∈ Γ := ⟨_, rfl⟩
  have hS₀S : ∀ Γ ∈ S₀, Γ ∈ S := by
    intro Γ hΓ
    rw [hS₀] at hΓ
    exact (Finset.mem_filter.1 hΓ).1
  have hterm : ∀ K ∈ S.powerset.filter (fun K ↦ ∃ Γ ∈ K, ∃ a ∈ Γ, p ∈ near a),
      F K ≤ ∑ Γ ∈ S₀, if Γ ∈ K then F K else 0 := by
    intro K hK
    have hK' := Finset.mem_filter.1 hK
    obtain ⟨Γ, hΓ, a, ha, hpa⟩ := hK'.2
    have hΓS₀ : Γ ∈ S₀ := by
      rw [hS₀]
      exact Finset.mem_filter.2
        ⟨Finset.mem_powerset.1 hK'.1 hΓ, a, near_symm a p hpa, ha⟩
    calc F K = if Γ ∈ K then F K else 0 := (ite_eq_left hΓ).symm
      _ ≤ ∑ Γ ∈ S₀, if Γ ∈ K then F K else 0 :=
          Finset.single_le_sum (f := fun Γ ↦ if Γ ∈ K then F K else 0) (fun Γ _ ↦ hite Γ K) hΓS₀
  have hmeet : ∑ Γ ∈ S₀, Real.exp (-(8 * (d : ℝ))) ^ Γ.card ≤ ((near p).card : ℝ) := by
    refine sum_meeting_le (near p) (fun Γ hΓ ↦ hS Γ (hS₀S Γ hΓ)) fun Γ hΓ ↦ ?_
    rw [hS₀] at hΓ
    exact (Finset.mem_filter.1 hΓ).2
  have hcard : ((near p).card : ℝ) ≤ 8 * d := by exact_mod_cast card_near_le p
  have hd₀ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβ' : 24 * (d : ℝ) ≤ β := by linarith
  calc ∑ K ∈ S.powerset.filter (fun K ↦ ∃ Γ ∈ K, ∃ a ∈ Γ, p ∈ near a),
        |PolymerGas.cluster Touch (contourWeight β) K| * sizeWeight β K
      = ∑ K ∈ S.powerset.filter (fun K ↦ ∃ Γ ∈ K, ∃ a ∈ Γ, p ∈ near a), F K :=
        Finset.sum_congr rfl fun K _ ↦ (hF K).symm
    _ ≤ ∑ K ∈ S.powerset.filter (fun K ↦ ∃ Γ ∈ K, ∃ a ∈ Γ, p ∈ near a),
          ∑ Γ ∈ S₀, if Γ ∈ K then F K else 0 := Finset.sum_le_sum hterm
    _ ≤ ∑ K ∈ S.powerset, ∑ Γ ∈ S₀, if Γ ∈ K then F K else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun K _ _ ↦ Finset.sum_nonneg fun Γ _ ↦ hite Γ K
    _ = ∑ Γ ∈ S₀, ∑ K ∈ S.powerset, if Γ ∈ K then F K else 0 := Finset.sum_comm
    _ ≤ ∑ Γ ∈ S₀, 2 * Real.exp (-(8 * (d : ℝ))) ^ Γ.card := by
        refine Finset.sum_le_sum fun Γ hΓ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_congr rfl fun K _ ↦ hF K]
        exact sum_clusters_le hd hβ' hS (hS₀S Γ hΓ)
    _ = 2 * ∑ Γ ∈ S₀, Real.exp (-(8 * (d : ℝ))) ^ Γ.card := (Finset.mul_sum _ _ _).symm
    _ ≤ 16 * d := by linarith

/-- The plaquettes of `τ` that can be near a contour in `Λ`. -/
def visible (Λ : Finset (Site d)) (τ : Site d → ZMod 2) : Finset (Bond d) :=
  ((touching Λ).biUnion near).filter fun p ↦ bd τ p ≠ 0

theorem exists_visible {K : Finset (Finset (Bond d))} (hK : K ⊆ contours Λ) {τ : Site d → ZMod 2}
    (h : Sees τ K) : ∃ Γ ∈ K, ∃ a ∈ Γ, ∃ p ∈ near a, p ∈ visible Λ τ := by
  obtain ⟨Γ, hΓ, a, ha, p, hp, hne⟩ := h
  have ha' : a ∈ touching Λ := contour_subset_touching (Finset.Subset.refl Λ) (hK hΓ) ha
  exact ⟨Γ, hΓ, a, ha, p, hp, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨a, ha', hp⟩, hne⟩⟩

/-- A linked set that comes near `p` and contains `b` has at least as many elements as `p` and `b`
are apart in each direction. -/
theorem le_card_of_near {A : Finset (Bond d)} (hA : Linked near A) {a b p : Bond d} (ha : a ∈ A)
    (hb : b ∈ A) (hp : p ∈ near a) (k : Fin d) : |p.1 k - b.1 k| ≤ (A.card : ℤ) := by
  have h₁ := card_height k hA ha hb
  have h₂ := card_height k hA hb ha
  have h₃ := height_near k hp
  have h₄ := height_near k (near_symm a p hp)
  rw [abs_le]
  constructor <;> omega

/-- A cluster with at least `m` plaquettes is small. -/
theorem abs_cluster_le (hβ : 64 * (d : ℝ) ≤ β) {K : Finset (Finset (Bond d))} {m E : ℝ}
    (hm : m ≤ size K) (hE : Real.exp (-β / 4 * m) ≤ E) :
    |PolymerGas.cluster Touch (contourWeight β) K| ≤
      |PolymerGas.cluster Touch (contourWeight β) K| * sizeWeight β K * E := by
  have h₁ : 1 ≤ sizeWeight β K * Real.exp (-β / 4 * m) := by
    unfold sizeWeight
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have hd₀ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h₂ := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ β / 4)
    have h₄ := mul_le_mul_of_nonneg_right (by linarith : β / 4 ≤ β - 24 * d)
      (Nat.cast_nonneg (α := ℝ) (size K))
    linarith
  have h₃ : 0 ≤ sizeWeight β K := (Real.exp_pos _).le
  rw [mul_assoc]
  exact le_mul_of_one_le_right (abs_nonneg _) (h₁.trans (mul_le_mul_of_nonneg_left hE h₃))

end Near

/-! ## 5. The bound -/

section Bound

variable {D : ℕ} {Λ : Finset (Site (D + 1))} {β : ℝ} {Q : Finset (Site D)} {g : Site D → ℤ}
  {τ₀ τ : Site (D + 1) → ZMod 2}

/-- What the plaquettes in `P` contribute: `exp (-β / 4 * dist)` for each cell of `Q`, and
`exp (-β / 4 * n)` for the clusters that a shift may lead out of `Λ`.  The distance of two cells is
the largest difference of their coordinates. -/
noncomputable def loss (β : ℝ) (Q : Finset (Site D)) (n : ℕ) (P : Finset (Bond (D + 1))) : ℝ :=
  ∑ p ∈ P, (∑ q ∈ Q, Real.exp (-β / 4 * dist (Fin.tail p.1) q) + Real.exp (-β / 4 * n))

open scoped Classical in
/-- **The lost clusters.**  Suppose that each contour in `Λ` that has nothing over `Q` stays in `Λ`
when it is shifted, or contains a plaquette whose distance from all visible plaquettes of `τ` is at
least `n`. -/
theorem sum_lost_le (hD : 1 ≤ D) (hβ : 64 * ((D + 1 : ℕ) : ℝ) ≤ β) {n : ℕ}
    (hstay : ∀ Γ ∈ contours Λ, (∀ b ∈ Γ, Fin.tail b.1 ∉ Q) → slideSet g Γ ∈ contours Λ ∨
      ∃ b ∈ Γ, ∀ p ∈ visible Λ τ, ∃ k, (n : ℤ) ≤ |p.1 k - b.1 k|) :
    ∑ K ∈ (contours Λ).powerset.filter (Lost (↑Q) g (contours Λ) τ),
        |PolymerGas.cluster Touch (contourWeight β) K| ≤
      16 * ((D + 1 : ℕ) : ℝ) * loss β Q n (visible Λ τ) := by
  have hd : 2 ≤ D + 1 := by omega
  obtain ⟨E, hE⟩ : ∃ E : Bond (D + 1) → ℝ, ∀ p, E p =
      ∑ q ∈ Q, Real.exp (-β / 4 * dist (Fin.tail p.1) q) + Real.exp (-β / 4 * n) :=
    ⟨_, fun _ ↦ rfl⟩
  have hsum₀ : ∀ p : Bond (D + 1), 0 ≤ ∑ q ∈ Q, Real.exp (-β / 4 * dist (Fin.tail p.1) q) :=
    fun p ↦ Finset.sum_nonneg fun q _ ↦ (Real.exp_pos _).le
  have hE₀ : ∀ p, 0 ≤ E p := fun p ↦ by
    rw [hE]
    exact add_nonneg (hsum₀ p) (Real.exp_pos _).le
  obtain ⟨F, hF⟩ : ∃ F : Finset (Finset (Bond (D + 1))) → ℝ, ∀ K, F K =
      |PolymerGas.cluster Touch (contourWeight β) K| * sizeWeight β K := ⟨_, fun _ ↦ rfl⟩
  have hF₀ : ∀ K, 0 ≤ F K := fun K ↦ by
    rw [hF]
    exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  obtain ⟨G, hG⟩ : ∃ G : Bond (D + 1) → Finset (Finset (Bond (D + 1))) → ℝ, ∀ p K, G p K =
      if ∃ Γ ∈ K, ∃ a ∈ Γ, p ∈ near a then F K else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have hG₀ : ∀ p K, 0 ≤ G p K := by
    intro p K
    rw [hG]
    split_ifs
    · exact hF₀ K
    · exact le_rfl
  have hterm : ∀ K ∈ (contours Λ).powerset.filter (Lost (↑Q) g (contours Λ) τ),
      |PolymerGas.cluster Touch (contourWeight β) K| ≤ ∑ p ∈ visible Λ τ, G p K * E p := by
    intro K hK
    have hK' := Finset.mem_filter.1 hK
    have hKS := Finset.mem_powerset.1 hK'.1
    obtain ⟨hsee, hlost⟩ := hK'.2
    have hnn : ∀ p ∈ visible Λ τ, 0 ≤ G p K * E p := fun p _ ↦ mul_nonneg (hG₀ p K) (hE₀ p)
    by_cases hc : PolymerGas.cluster Touch (contourWeight β) K = 0
    · rw [hc, abs_zero]
      exact Finset.sum_nonneg hnn
    have hlink := linked_of_cluster_ne_zero (fun Γ hΓ ↦ (mem_contours.1 (hKS hΓ)).2.2) hc
    have hsize : ((K.biUnion id).card : ℝ) ≤ size K := by
      have h₁ : (K.biUnion id).card ≤ size K := Finset.card_biUnion_le
      exact_mod_cast h₁
    obtain ⟨Γ, hΓ, a, ha, p, hp, hvis⟩ := exists_visible hKS hsee
    have haK : a ∈ K.biUnion id := Finset.mem_biUnion.2 ⟨Γ, hΓ, ha⟩
    have hGp : G p K = F K := by
      rw [hG]
      exact ite_eq_left ⟨Γ, hΓ, a, ha, hp⟩
    have hfin : |PolymerGas.cluster Touch (contourWeight β) K| ≤ G p K * E p := by
      rw [hGp, hF]
      by_cases hQ : ∃ b ∈ K.biUnion id, Fin.tail b.1 ∈ Q
      · -- the cluster reaches from the surface to `Q`
        obtain ⟨b, hb, hbQ⟩ := hQ
        refine abs_cluster_le hβ (m := dist (Fin.tail p.1) (Fin.tail b.1)) (le_trans ?_ hsize) ?_
        · refine (dist_pi_le_iff (Nat.cast_nonneg _)).2 fun j ↦ ?_
          have h₁ := le_card_of_near hlink haK hb hp j.succ
          have h₂ : ((|p.1 j.succ - b.1 j.succ| : ℤ) : ℝ) ≤ (((K.biUnion id).card : ℤ) : ℝ) :=
            Int.cast_le.2 h₁
          rw [Int.cast_abs, Int.cast_sub, Int.cast_natCast] at h₂
          change dist (p.1 j.succ) (b.1 j.succ) ≤ ((K.biUnion id).card : ℝ)
          rw [Int.dist_eq]
          exact h₂
        · rw [hE]
          have h₁ := Finset.single_le_sum
            (f := fun q ↦ Real.exp (-β / 4 * dist (Fin.tail p.1) q))
            (fun q _ ↦ (Real.exp_pos _).le) hbQ
          exact h₁.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      · -- the cluster is long enough to leave `Λ`
        have hns : ¬ slideAll g K ⊆ contours Λ := hlost.resolve_left fun h ↦ by
          obtain ⟨b, hb, hbQ⟩ := h
          exact hQ ⟨b, hb, Finset.mem_coe.1 hbQ⟩
        obtain ⟨Γ', hΓ', hΓ₁⟩ := Finset.not_subset.1 hns
        obtain ⟨Δ, hΔ, e⟩ := Finset.mem_image.1 hΓ'
        have hΔQ : ∀ b ∈ Δ, Fin.tail b.1 ∉ Q := fun b hb h ↦
          hQ ⟨b, Finset.mem_biUnion.2 ⟨Δ, hΔ, hb⟩, h⟩
        rcases hstay Δ (hKS hΔ) hΔQ with h | ⟨b, hb, hfar⟩
        · rw [e] at h
          exact absurd h hΓ₁
        obtain ⟨k, hk⟩ := hfar p hvis
        have h₁ := hk.trans
          (le_card_of_near hlink haK (Finset.mem_biUnion.2 ⟨Δ, hΔ, hb⟩) hp k)
        have h₂ : n ≤ (K.biUnion id).card := by exact_mod_cast h₁
        have h₃ : (n : ℝ) ≤ ((K.biUnion id).card : ℝ) := by exact_mod_cast h₂
        refine abs_cluster_le hβ (m := (n : ℝ)) (h₃.trans hsize) ?_
        rw [hE]
        exact le_add_of_nonneg_left (hsum₀ p)
    exact hfin.trans (Finset.single_le_sum (f := fun p ↦ G p K * E p) hnn hvis)
  have hGsum : ∀ p, ∑ K ∈ (contours Λ).powerset, G p K ≤ 16 * ((D + 1 : ℕ) : ℝ) := by
    intro p
    rw [Finset.sum_congr rfl fun K _ ↦ hG p K, ← Finset.sum_filter,
      Finset.sum_congr rfl fun K _ ↦ hF K]
    exact sum_near_le hd hβ (fun Γ hΓ ↦ hΓ) p
  calc ∑ K ∈ (contours Λ).powerset.filter (Lost (↑Q) g (contours Λ) τ),
        |PolymerGas.cluster Touch (contourWeight β) K|
      ≤ ∑ K ∈ (contours Λ).powerset.filter (Lost (↑Q) g (contours Λ) τ),
          ∑ p ∈ visible Λ τ, G p K * E p := Finset.sum_le_sum hterm
    _ ≤ ∑ K ∈ (contours Λ).powerset, ∑ p ∈ visible Λ τ, G p K * E p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun K _ _ ↦ Finset.sum_nonneg fun p _ ↦ mul_nonneg (hG₀ p K) (hE₀ p)
    _ = ∑ p ∈ visible Λ τ, (∑ K ∈ (contours Λ).powerset, G p K) * E p := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ p ∈ visible Λ τ, 16 * ((D + 1 : ℕ) : ℝ) * E p :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hGsum p) (hE₀ p)
    _ = 16 * ((D + 1 : ℕ) : ℝ) * loss β Q n (visible Λ τ) := by
        unfold loss
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [hE]

/-- A contour away from `Q` stays in `Λ` when it is shifted, if it is not too high or too low. -/
theorem Shifted.slideSet_mem (hD : 1 ≤ D) {Q : Set (Site D)} (h : Shifted Q g τ₀ τ)
    {U : Set (Site D)} {ℓ r T : ℤ} (hΛU : ∀ x ∈ Λ, Fin.tail x ∈ U)
    (hUΛ : ∀ x : Site (D + 1), Fin.tail x ∈ U → |x 0 - ℓ| ≤ r → x ∈ Λ) (hg : ∀ v, |g v| ≤ T)
    {Γ : Finset (Bond (D + 1))} (hΓ : Γ ∈ contours Λ) (hQ : ∀ b ∈ Γ, Fin.tail b.1 ∉ Q)
    (hlow : ∀ b ∈ Γ, |b.1 0 - ℓ| ≤ r - T) : slideSet g Γ ∈ contours Λ := by
  obtain ⟨⟨V, hV, hVΓ⟩, ⟨a, ha⟩, hlink⟩ := mem_contours.1 hΓ
  obtain ⟨w, hw⟩ : ∃ w : Site (D + 1), w = Pi.single 0 (g (Fin.tail a.1)) := ⟨_, rfl⟩
  have hset : slideSet g Γ = Γ.image (translate w) := by
    refine Finset.image_congr fun c hc ↦ ?_
    rw [hw]
    exact h.slide_eq hlink hQ ha (Finset.mem_coe.1 hc)
  rw [hset]
  refine mem_contours.2 ⟨⟨V.image fun x ↦ x + w, fun y hy ↦ ?_, ?_⟩,
    ⟨_, Finset.mem_image_of_mem _ ha⟩, linked_image (fun _ _ hab ↦ translate_near w hab) hlink⟩
  · obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hy
    have e' : y = x + w := e.symm
    obtain ⟨b, hb, hbx, _⟩ := exists_side (by omega : 2 ≤ D + 1) 0 hx
    rw [hVΓ] at hb
    have h₁ := abs_le.1 (hlow b hb)
    rw [hbx] at h₁
    have h₂ := abs_le.1 (hg (Fin.tail a.1))
    have h₃ : (x + w) 0 = x 0 + g (Fin.tail a.1) := by
      rw [hw]
      exact add_single_same x 0 _
    rw [e']
    refine hUΛ (x + w) ?_ ?_
    · rw [hw, tail_vert]
      exact hΛU x (hV hx)
    · rw [h₃, abs_le]
      constructor <;> omega
  · rw [bdry_translate, hVΓ]

open scoped Classical in
/-- **Shifting parts of a surface hardly changes the partition function of the contours.**  Let `τ`
be `τ₀`, shifted by `g` away from the cells of `Q`, with `|g| ≤ T`.  Suppose that `Λ` lies over the
set `U` of cells and contains all sites over `U` whose height differs by at most `r` from the level
`ℓ`, and that the visible plaquettes of both surfaces are within `s` of this level.  If
`s + T + n ≤ r`, the logarithms of the two partition functions differ at most by a constant times
the sum of the losses of the two surfaces. -/
theorem abs_log_sub_slab_le (hD : 1 ≤ D) (hβ : 64 * ((D + 1 : ℕ) : ℝ) ≤ β)
    (h : Shifted (↑Q) g τ₀ τ) {U : Set (Site D)} {ℓ r s T : ℤ} {n : ℕ}
    (hΛU : ∀ x ∈ Λ, Fin.tail x ∈ U)
    (hUΛ : ∀ x : Site (D + 1), Fin.tail x ∈ U → |x 0 - ℓ| ≤ r → x ∈ Λ) (hg : ∀ v, |g v| ≤ T)
    (hτ₀ : ∀ p ∈ visible Λ τ₀, |p.1 0 - ℓ| ≤ s) (hτ : ∀ p ∈ visible Λ τ, |p.1 0 - ℓ| ≤ s)
    (hn : s + T + n ≤ r) :
    |Real.log (PolymerGas.Z Touch (contourWeight β)
          ((contours Λ).filter fun Γ ↦ Far (bd τ) Γ)) -
        Real.log (PolymerGas.Z Touch (contourWeight β)
          ((contours Λ).filter fun Γ ↦ Far (bd τ₀) Γ))| ≤
      16 * ((D + 1 : ℕ) : ℝ) * (loss β Q n (visible Λ τ₀) + loss β Q n (visible Λ τ)) := by
  have hstay : ∀ (g' : Site D → ℤ) (τ₁ τ₂ : Site (D + 1) → ZMod 2), Shifted (↑Q) g' τ₁ τ₂ →
      (∀ v, |g' v| ≤ T) → (∀ p ∈ visible Λ τ₁, |p.1 0 - ℓ| ≤ s) →
        ∀ Γ ∈ contours Λ, (∀ b ∈ Γ, Fin.tail b.1 ∉ Q) → slideSet g' Γ ∈ contours Λ ∨
          ∃ b ∈ Γ, ∀ p ∈ visible Λ τ₁, ∃ k, (n : ℤ) ≤ |p.1 k - b.1 k| := by
    intro g' τ₁ τ₂ h' hg' hτ' Γ hΓ hQ
    by_cases hlow : ∀ b ∈ Γ, |b.1 0 - ℓ| ≤ r - T
    · exact Or.inl (h'.slideSet_mem hD hΛU hUΛ hg' hΓ
        (fun b hb hb' ↦ hQ b hb (Finset.mem_coe.1 hb')) hlow)
    · obtain ⟨b, hb, hb'⟩ : ∃ b ∈ Γ, ¬ |b.1 0 - ℓ| ≤ r - T := by
        by_contra hcon
        exact hlow fun b hb ↦ by_contra fun h₁ ↦ hcon ⟨b, hb, h₁⟩
      refine Or.inr ⟨b, hb, fun p hp ↦ ⟨0, ?_⟩⟩
      have h₁ := abs_le.1 (hτ' p hp)
      rcases lt_abs.1 (not_le.1 hb') with h₂ | h₂
      · exact le_abs.2 (Or.inr (by omega))
      · exact le_abs.2 (Or.inl (by omega))
  have h₁ := sum_lost_le hD hβ (hstay g τ₀ τ h hg hτ₀)
  have hg' : ∀ v, |(-g) v| ≤ T := fun v ↦ by
    rw [Pi.neg_apply, abs_neg]
    exact hg v
  have h₂ := sum_lost_le hD hβ (hstay (-g) τ τ₀ h.symm hg' hτ)
  have h₃ := abs_log_sub_le h (S := contours Λ) (fun Γ hΓ ↦ (mem_contours.1 hΓ).2.2) β
  rw [mul_add]
  exact h₃.trans (add_le_add h₁ h₂)

end Bound

end ColdIsing.Compare
