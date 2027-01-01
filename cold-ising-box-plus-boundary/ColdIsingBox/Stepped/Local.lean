/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.TwoBox
public import ColdIsingBox.Stepped.Shift
public import ColdIsingBox.Stepped.Psi

/-!
# The relevance weights add up to a local sum

The exact identity of lemma L6 of `DESIGN-P7.md`: the sum over the small linked sets `R` of
`ψ_R n_R` is a sum over the wall plaquettes of a function of the piece under the plaquette, plus a
sum over the cells with a large load of a function of the load.  Both functions are invariant under
translations.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset
open Contours (Site)

variable {k : ℕ}

/-- The linked sets with at most `ρ₀` cells which come within `r` of `U`. -/
noncomputable def nearSets (r ρ₀ : ℕ) (U : Finset (Cell k)) : Finset (Finset (Cell k)) :=
  (U.biUnion fun u ↦ Groups.cube u (r + ρ₀)).powerset.filter fun R ↦
    FootLinked R ∧ R.card ≤ ρ₀ ∧ ∃ u ∈ U, ∃ w ∈ R, Groups.gap u w ≤ r

theorem gap_le_add (u w z : Cell k) : Groups.gap u z ≤ Groups.gap u w + Groups.gap w z := by
  refine Groups.gap_le_iff.2 fun i ↦ ?_
  have a := Groups.natAbs_le_gap u w i
  have b := Groups.natAbs_le_gap w z i
  omega

theorem mem_nearSets {r ρ₀ : ℕ} {U : Finset (Cell k)} {R : Finset (Cell k)} :
    R ∈ nearSets r ρ₀ U ↔
      FootLinked R ∧ R.card ≤ ρ₀ ∧ ∃ u ∈ U, ∃ w ∈ R, Groups.gap u w ≤ r := by
  unfold nearSets
  rw [mem_filter, mem_powerset]
  refine and_iff_right_of_imp fun h z hz ↦ ?_
  obtain ⟨hl, hc, u, hu, w, hw, hg⟩ := h
  refine mem_biUnion.2 ⟨u, hu, Groups.mem_cube.2 ?_⟩
  have long := gap_lt_card hl hw hz
  have := gap_le_add u w z
  omega

/-- The cells that have a vertex in common with the piece `p`. -/
noncomputable def pcells (p : Piece k) : Finset (Cell k) :=
  (ncard_near_le (Set.finite_singleton p)).1.toFinset

theorem mem_pcells {p : Piece k} {u : Cell k} : u ∈ pcells p ↔ u ∈ near {p} := by
  unfold pcells
  rw [Set.Finite.mem_toFinset]

variable (ψ : Finset (Cell k) → ℝ)

/-- The weight carried by a wall plaquette over the piece `p`. -/
noncomputable def psiBar (r ρ₀ : ℕ) (p : Piece k) : ℝ :=
  ∑ R ∈ nearSets r ρ₀ (pcells p), ψ R

/-- The weight carried by the cell `u` with the load `n`. -/
noncomputable def chi (ρ₀ : ℕ) (u : Cell k) (n : ℕ) : ℝ :=
  ∑ R ∈ nearSets (2 * n) ρ₀ {u},
    ψ R * (R.filter fun w ↦ (Groups.gap u w : ℝ) ≤ 2 * Real.sqrt n).card

theorem sum_relPlaq_eq {r ρ₀ : ℕ} {b : Cell k → Col} (P : Finset (Plaq k))
    (hP : ∀ q, q ∈ P ↔ q ∈ surface b ∧ q.under ∈ bad b) (𝓡 : Finset (Finset (Cell k)))
    (h𝓡 : ∀ R ∈ 𝓡, FootLinked R ∧ R.card ≤ ρ₀)
    (full : ∀ R : Finset (Cell k), FootLinked R → R.card ≤ ρ₀ → (relPlaq r R b).Nonempty →
      R ∈ 𝓡) :
    ∑ R ∈ 𝓡, ψ R * (relPlaq r R b).ncard = ∑ q ∈ P, psiBar ψ r ρ₀ q.under := by
  have count : ∀ R : Finset (Cell k), (relPlaq r R b).ncard =
      (P.filter fun q ↦ ∃ u ∈ pcells q.under, ∃ w ∈ R, Groups.gap u w ≤ r).card := by
    intro R
    rw [← Set.ncard_coe_finset]
    refine congrArg _ (Set.ext fun q ↦ ?_)
    rw [coe_filter]
    simp only [relPlaq, Set.mem_setOf_eq, hP, mem_pcells, and_assoc]
  have one : ∀ R ∈ 𝓡, ψ R * (relPlaq r R b).ncard =
      ∑ q ∈ P, if ∃ u ∈ pcells q.under, ∃ w ∈ R, Groups.gap u w ≤ r then ψ R else 0 := by
    intro R _
    rw [count, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl one, sum_comm]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [← sum_filter]
  refine sum_congr (ext fun R ↦ ?_) fun _ _ ↦ rfl
  rw [mem_filter, mem_nearSets]
  constructor
  · rintro ⟨hR, h⟩
    exact ⟨(h𝓡 R hR).1, (h𝓡 R hR).2, h⟩
  · rintro ⟨hl, hc, h⟩
    refine ⟨full R hl hc ⟨q, ?_⟩, h⟩
    obtain ⟨u, hu, w, hw, hg⟩ := h
    exact ⟨((hP q).1 hq).1, ((hP q).1 hq).2, u, mem_pcells.1 hu, w, hw, hg⟩

theorem sum_relBig_eq {ρ₀ N₀ : ℕ} {N : Cell k → ℕ} (B : Finset (Cell k))
    (hB : ∀ u, N₀ < N u → u ∈ B) (𝓡 : Finset (Finset (Cell k)))
    (h𝓡 : ∀ R ∈ 𝓡, FootLinked R ∧ R.card ≤ ρ₀)
    (full : ∀ R : Finset (Cell k), FootLinked R → R.card ≤ ρ₀ → (relBig N₀ R N).Nonempty →
      R ∈ 𝓡) :
    ∑ R ∈ 𝓡, ψ R * (relBig N₀ R N).ncard =
      ∑ u ∈ B.filter (fun u ↦ N₀ < N u), chi ψ ρ₀ u (N u) := by
  obtain ⟨m, hm⟩ : ∃ m : Finset (Cell k) → Cell k → ℕ, ∀ R u,
      m R u = (R.filter fun w ↦ (Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (N u)).card :=
    ⟨_, fun _ _ ↦ rfl⟩
  have count : ∀ R : Finset (Cell k), (relBig N₀ R N).ncard =
      ∑ u ∈ B.filter (fun u ↦ N₀ < N u), m R u := by
    intro R
    have e : relBig N₀ R N = ↑(((B.filter fun u ↦ N₀ < N u) ×ˢ R).filter fun p ↦
        (Groups.gap p.1 p.2 : ℝ) ≤ 2 * Real.sqrt (N p.1)) := by
      ext ⟨u, w⟩
      simp only [relBig, Set.mem_setOf_eq, coe_filter, mem_product, mem_filter]
      exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨⟨⟨hB u h₂, h₂⟩, h₁⟩, h₃⟩,
        fun ⟨⟨⟨_, h₂⟩, h₁⟩, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩
    rw [e, Set.ncard_coe_finset, card_filter, sum_product]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [hm, card_filter]
  have one : ∀ R ∈ 𝓡, ψ R * (relBig N₀ R N).ncard =
      ∑ u ∈ B.filter (fun u ↦ N₀ < N u), ψ R * m R u := by
    intro R _
    rw [count, Nat.cast_sum, mul_sum]
  rw [sum_congr rfl one, sum_comm]
  refine sum_congr rfl fun u hu ↦ ?_
  have big := (mem_filter.1 hu).2
  have root : Real.sqrt (N u) ≤ N u := by
    rcases Nat.eq_zero_or_pos (N u) with h | h
    · rw [h, Nat.cast_zero, Real.sqrt_zero]
    have one' : (1 : ℝ) ≤ N u := by exact_mod_cast h
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith
  have near : ∀ R : Finset (Cell k), m R u ≠ 0 →
      ∃ v ∈ ({u} : Finset (Cell k)), ∃ w ∈ R, Groups.gap v w ≤ 2 * N u := by
    intro R h
    rw [hm] at h
    obtain ⟨w, hw⟩ := card_ne_zero.1 h
    obtain ⟨hw, hg⟩ := mem_filter.1 hw
    refine ⟨u, mem_singleton_self u, w, hw, ?_⟩
    have : (Groups.gap u w : ℝ) ≤ ((2 * N u : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith
    exact_mod_cast this
  unfold chi
  have e : ∑ R ∈ nearSets (2 * N u) ρ₀ {u},
      ψ R * ((R.filter fun w ↦ (Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (N u)).card : ℝ) =
      ∑ R ∈ nearSets (2 * N u) ρ₀ {u}, ψ R * (m R u : ℝ) :=
    sum_congr rfl fun R _ ↦ by rw [hm]
  rw [e]
  have zero : ∀ R : Finset (Cell k), m R u = 0 → ψ R * (m R u : ℝ) = 0 := fun R h ↦ by
    rw [h, Nat.cast_zero, mul_zero]
  rw [← sum_filter_of_ne (s := 𝓡) (p := fun R ↦ m R u ≠ 0) fun R _ h h' ↦ h (zero R h'),
    ← sum_filter_of_ne (s := nearSets (2 * N u) ρ₀ {u}) (p := fun R ↦ m R u ≠ 0)
      fun R _ h h' ↦ h (zero R h')]
  refine sum_congr (ext fun R ↦ ?_) fun _ _ ↦ rfl
  rw [mem_filter, mem_filter, mem_nearSets]
  constructor
  · rintro ⟨hR, h⟩
    exact ⟨⟨(h𝓡 R hR).1, (h𝓡 R hR).2, near R h⟩, h⟩
  · rintro ⟨⟨hl, hc, -⟩, h⟩
    refine ⟨full R hl hc ?_, h⟩
    rw [hm] at h
    obtain ⟨w, hw⟩ := card_ne_zero.1 h
    obtain ⟨hw, hg⟩ := mem_filter.1 hw
    exact ⟨(u, w), hw, big, hg⟩

/-- **L6, the identity.**  `∑ ψ_R n_R` is a sum over the wall plaquettes and the large cells. -/
theorem sum_relevance_eq {r N₀ ρ₀ : ℕ} {b₀ : Cell k → Col} {S : Finset (Cell k → Col)}
    (P : (Cell k → Col) → Finset (Plaq k))
    (hP : ∀ b ∈ insert b₀ S, ∀ q, q ∈ P b ↔ q ∈ surface b ∧ q.under ∈ bad b)
    (B : Finset (Cell k)) (hB : ∀ u, N₀ < sload b₀ S u → u ∈ B)
    (hfin : ∀ b ∈ insert b₀ S, ∀ R : Finset (Cell k), (relPlaq r R b).Finite)
    (𝓡 : Finset (Finset (Cell k))) (h𝓡 : ∀ R ∈ 𝓡, FootLinked R ∧ R.card ≤ ρ₀)
    (full : ∀ R : Finset (Cell k), FootLinked R → R.card ≤ ρ₀ → relevance r N₀ b₀ S R ≠ 0 →
      R ∈ 𝓡) :
    ∑ R ∈ 𝓡, ψ R * relevance r N₀ b₀ S R =
      (∑ b ∈ insert b₀ S, ∑ q ∈ P b, psiBar ψ r ρ₀ q.under) +
        ∑ u ∈ B.filter (fun u ↦ N₀ < sload b₀ S u), chi ψ ρ₀ u (sload b₀ S u) := by
  have split : ∀ R ∈ 𝓡, ψ R * relevance r N₀ b₀ S R =
      (∑ b ∈ insert b₀ S, ψ R * (relPlaq r R b).ncard) +
        ψ R * (relBig N₀ R (sload b₀ S)).ncard := by
    intro R _
    unfold relevance
    rw [Nat.cast_add, Nat.cast_sum, mul_add, mul_sum]
  rw [sum_congr rfl split, sum_add_distrib, sum_comm]
  refine congrArg₂ _ (sum_congr rfl fun b hb ↦ ?_) ?_
  · refine sum_relPlaq_eq ψ (P b) (hP b hb) 𝓡 h𝓡 fun R hl hc ne ↦ full R hl hc fun h ↦ ?_
    have pos : (relPlaq r R b).ncard ≠ 0 := ((Set.ncard_pos (hfin b hb R)).2 ne).ne'
    unfold relevance at h
    have := sum_eq_zero_iff.1 (Nat.add_eq_zero_iff.1 h).1 b hb
    exact pos this
  · refine sum_relBig_eq ψ B hB 𝓡 h𝓡 fun R hl hc ne ↦ full R hl hc fun h ↦ ?_
    have fin : (relBig N₀ R (sload b₀ S)).Finite := by
      refine (B ×ˢ R).finite_toSet.subset fun p hp ↦ ?_
      exact mem_coe.2 (mem_product.2 ⟨hB _ hp.2.1, hp.1⟩)
    unfold relevance at h
    have := (Set.ncard_eq_zero fin).1 (Nat.add_eq_zero_iff.1 h).2
    rw [this] at ne
    exact Set.not_nonempty_empty ne

/-! ## Invariance under translations -/

theorem pcells_image (σ : CellSym k) (p : Piece k) : pcells (σ.π p) = (pcells p).image σ.ρ := by
  ext u
  obtain ⟨u, rfl⟩ := σ.ρ.surjective u
  rw [σ.ρ.injective.mem_finset_image, mem_pcells, mem_pcells, ← Set.image_singleton,
    σ.near_image, σ.ρ.injective.mem_set_image]

theorem nearSets_shift (w : Cell k) (r ρ₀ : ℕ) (U : Finset (Cell k)) :
    nearSets r ρ₀ (U.image fun x ↦ x + w) =
      (nearSets r ρ₀ U).image (image fun x ↦ x + w) := by
  have half : ∀ (w : Cell k) (U R : Finset (Cell k)), R ∈ nearSets r ρ₀ U →
      (R.image fun x ↦ x + w) ∈ nearSets r ρ₀ (U.image fun x ↦ x + w) := by
    intro w U R h
    obtain ⟨hl, hc, u, hu, z, hz, hg⟩ := mem_nearSets.1 h
    refine mem_nearSets.2 ⟨footLinked_shift w hl, card_image_le.trans hc, u + w,
      mem_image_of_mem _ hu, z + w, mem_image_of_mem _ hz, ?_⟩
    have := (CellSym.shiftBy w).gap u z
    change Groups.gap (u + w) (z + w) = Groups.gap u z at this
    rw [this]
    exact hg
  have back : ∀ A : Finset (Cell k), (A.image fun x ↦ x + -w).image (fun x ↦ x + w) = A := by
    intro A
    have := image_add_neg (-w) A
    rwa [neg_neg] at this
  ext R
  rw [mem_image]
  constructor
  · intro h
    refine ⟨R.image fun x ↦ x + -w, ?_, back R⟩
    have := half (-w) _ R h
    rwa [image_add_neg] at this
  · rintro ⟨R', h, rfl⟩
    exact half w U R' h

/-- A function of the shape gives a weight per plaquette which does not see translations. -/
theorem psiBar_shift (w : Cell k) (hψ : ∀ R : Finset (Cell k), ψ (R.image fun x ↦ x + w) = ψ R)
    (r ρ₀ : ℕ) (p : Piece k) : psiBar ψ r ρ₀ ((CellSym.shiftBy w).π p) = psiBar ψ r ρ₀ p := by
  unfold psiBar
  have e : (pcells p).image (CellSym.shiftBy w).ρ = (pcells p).image fun x ↦ x + w := rfl
  rw [pcells_image, e, nearSets_shift,
    sum_image (image_injective (add_left_injective w)).injOn]
  exact sum_congr rfl fun R _ ↦ hψ R

theorem chi_shift (w : Cell k) (hψ : ∀ R : Finset (Cell k), ψ (R.image fun x ↦ x + w) = ψ R)
    (ρ₀ : ℕ) (u : Cell k) (n : ℕ) : chi ψ ρ₀ (u + w) n = chi ψ ρ₀ u n := by
  have e : ({u + w} : Finset (Cell k)) = ({u} : Finset (Cell k)).image fun x ↦ x + w :=
    (image_singleton _ _).symm
  unfold chi
  rw [e, nearSets_shift, sum_image (image_injective (add_left_injective w)).injOn]
  refine sum_congr rfl fun R _ ↦ ?_
  rw [hψ, filter_image, card_image_of_injective _ (add_left_injective w)]
  refine congrArg _ (congrArg _ (congrArg card (filter_congr fun z _ ↦ ?_)))
  have := (CellSym.shiftBy w).gap u z
  change Groups.gap (u + w) (z + w) = Groups.gap u z at this
  rw [this]

/-! ## The sizes of the two weights (dimension three) -/

theorem card_pcells (p : Piece 2) : (pcells p).card ≤ 9 := by
  have h := (ncard_near_le (k := 2) (Set.finite_singleton p)).2
  rw [Set.ncard_singleton] at h
  unfold pcells
  rw [← Set.ncard_eq_toFinset_card _ (ncard_near_le (Set.finite_singleton p)).1]
  exact h

/-- A wall plaquette carries a small weight. -/
theorem psiBar_le {c : ℝ} (hc : 10 ≤ c) (r ρ₀ : ℕ) (p : Piece 2) :
    psiBar (fun R ↦ Real.exp (-(c / 2) * R.card)) r ρ₀ p ≤
      18 * (2 * r + 1) ^ 2 * Real.exp (-(c / 2)) := by
  obtain ⟨C, hC⟩ : ∃ C : Finset (Cell 2), C = (pcells p).biUnion fun u ↦ Groups.cube u r :=
    ⟨_, rfl⟩
  have card : C.card ≤ 9 * (2 * r + 1) ^ 2 := by
    rw [hC]
    refine card_biUnion_le.trans ?_
    rw [sum_congr rfl fun u _ ↦ Groups.card_cube u r, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_pcells p)
  have h : ∀ R ∈ nearSets r ρ₀ (pcells p), FootLinked R ∧ ∃ v ∈ C, v ∈ R := by
    intro R hR
    obtain ⟨hl, -, u, hu, w, hw, hg⟩ := mem_nearSets.1 hR
    exact ⟨hl, w, hC ▸ mem_biUnion.2 ⟨u, hu, Groups.mem_cube.2 hg⟩, hw⟩
  refine (sum_exp_linked_le hc C _ h).trans ?_
  have : (C.card : ℝ) ≤ 9 * (2 * r + 1) ^ 2 := by exact_mod_cast card
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  linarith

/-- A cell of load `n` carries a small multiple of `n`. -/
theorem chi_le {c : ℝ} (hc : 10 ≤ c) (ρ₀ : ℕ) (u : Cell 2) (n : ℕ) :
    chi (fun R ↦ Real.exp (-(c / 2) * R.card)) ρ₀ u n ≤
      2 * (4 * Nat.sqrt n + 3) ^ 2 * Real.exp (-(c / 2)) := by
  obtain ⟨D, hD⟩ : ∃ D : Finset (Cell 2), D = Groups.cube u (2 * Nat.sqrt n + 1) := ⟨_, rfl⟩
  have near : ∀ w : Cell 2, (Groups.gap u w : ℝ) ≤ 2 * Real.sqrt n → w ∈ D := by
    intro w hw
    rw [hD]
    refine Groups.mem_cube.2 ?_
    have a : Real.sqrt n < Nat.sqrt n + 1 := by
      have b : (n : ℝ) < (Nat.sqrt n + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' n
      exact (Real.sqrt_lt' (by positivity)).2 b
    have : (Groups.gap u w : ℝ) < ((2 * Nat.sqrt n + 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    have : Groups.gap u w < 2 * Nat.sqrt n + 2 := by exact_mod_cast this
    omega
  have swap : chi (fun R ↦ Real.exp (-(c / 2) * R.card)) ρ₀ u n ≤
      ∑ w ∈ D, ∑ R ∈ (nearSets (2 * n) ρ₀ {u}).filter (fun R ↦ w ∈ R),
        Real.exp (-(c / 2) * R.card) := by
    unfold chi
    have e : ∑ w ∈ D, ∑ R ∈ (nearSets (2 * n) ρ₀ {u}).filter (fun R ↦ w ∈ R),
        Real.exp (-(c / 2) * R.card) =
        ∑ R ∈ nearSets (2 * n) ρ₀ {u}, Real.exp (-(c / 2) * R.card) *
          (D.filter fun w ↦ w ∈ R).card := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun R _ ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [e]
    refine sum_le_sum fun R _ ↦ mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine Nat.cast_le.2 (card_le_card fun w hw ↦ ?_)
    obtain ⟨hw, hg⟩ := mem_filter.1 hw
    exact mem_filter.2 ⟨near w hg, hw⟩
  refine swap.trans ?_
  have one : ∀ w ∈ D, ∑ R ∈ (nearSets (2 * n) ρ₀ {u}).filter (fun R ↦ w ∈ R),
      Real.exp (-(c / 2) * R.card) ≤ 2 * Real.exp (-(c / 2)) := by
    intro w _
    have h : ∀ R ∈ (nearSets (2 * n) ρ₀ {u}).filter (fun R ↦ w ∈ R),
        FootLinked R ∧ ∃ v ∈ ({w} : Finset (Cell 2)), v ∈ R := by
      intro R hR
      obtain ⟨hR, hw⟩ := mem_filter.1 hR
      exact ⟨(mem_nearSets.1 hR).1, w, mem_singleton_self w, hw⟩
    have := sum_exp_linked_le hc {w} _ h
    rwa [card_singleton, Nat.cast_one, mul_one] at this
  refine (sum_le_sum one).trans (le_of_eq ?_)
  have card : D.card = (4 * Nat.sqrt n + 3) ^ 2 := by
    rw [hD, Groups.card_cube]
    ring
  rw [sum_const, card, nsmul_eq_mul]
  push_cast
  ring

end ColdIsing.Stepped
