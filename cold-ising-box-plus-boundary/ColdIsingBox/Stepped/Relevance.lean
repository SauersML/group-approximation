/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.ThetaSum

/-!
# The relevance weight, and the irrelevant sets

Lemma L3 of `DESIGN-P7.md`.  `relevance r N₀ b₀ S R` counts the bad plaquettes of the special walls
within `r` of `R`, and the pairs of a cell of `R` and a cell with a load `N > N₀` within `2 √N`.
If there are none, `Theta g Q H M β b₀ S R = 0`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset
open Contours (Site Bond)
open ColdIsing.Frame (IsAllowed)

variable {k H L M Rm : ℕ} {g : Cell k → ℤ} {Q : Finset (Site k)} {b₀ : Cell k → Col}
  {S : Finset (Cell k → Col)} {β : ℝ} {r N₀ : ℕ}

/-- The load of the special walls over a cell. -/
noncomputable abbrev sload (b₀ : Cell k → Col) (S : Finset (Cell k → Col)) (u : Cell k) : ℕ :=
  Groups.load Groups.plaqs (insert b₀ S) u

/-! ## The loads are bounded -/

theorem exists_plaqs_le {g : Cell k → ℤ} {b : Cell k → Col} (hg : ∀ x, g x = 0 ∨ g x = 1)
    (hb : IsConfig g b) : ∃ B : ℕ, ∀ u, Groups.plaqs b u ≤ B := by
  set E : Set (Cell k) := ⋃ x ∈ {x | b x ≠ flat (g x)}, ↑(Groups.cube x 2) with hE
  have Ef : E.Finite := hb.finite.biUnion fun x _ ↦ finite_toSet _
  obtain ⟨B, hB⟩ := (Ef.image (Groups.plaqs b)).bddAbove
  refine ⟨max B (3 ^ k * k), fun u ↦ ?_⟩
  by_cases hu : u ∈ E
  · exact (hB ⟨u, hu, rfl⟩).trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have ground : ∀ x, Groups.gap x u ≤ 2 → b x = flat (g x) := by
    intro x hx
    by_contra h
    exact hu (Set.mem_biUnion h (mem_coe.2 (Groups.mem_cube.2 hx)))
  have sub : {q ∈ surface b | q.under ∈ bad b ∧ u ∈ near {q.under}} ⊆
      ↑((Groups.cube u 1 ×ˢ (univ : Finset (Fin k))).image fun p ↦ Plaq.ver p.1 p.2 0) := by
    rintro q ⟨hs, hbad, v, ⟨p, hp, hvp⟩, hvu⟩
    rw [Set.mem_singleton_iff.1 hp] at hvp
    have hv : ∀ j, u j ≤ v j ∧ v j ≤ u j + 1 := hvu
    cases q with
    | hor x z =>
      have hx : ∀ j, x j ≤ v j ∧ v j ≤ x j + 1 := hvp
      have e := ground x (Groups.gap_le_iff.2 fun j ↦ by
        have := hx j
        have := hv j
        omega)
      exact absurd ⟨g x, e⟩ hbad
    | ver x i z =>
      have hx : ∀ j, x j ≤ v j ∧ v j ≤ x j + 1 := hvp.2
      have e₁ := ground x (Groups.gap_le_iff.2 fun j ↦ by
        have := hx j
        have := hv j
        omega)
      have e₂ := ground (x + dir i) (Groups.gap_le_iff.2 fun j ↦ by
        have := hx j
        have := hv j
        by_cases h : j = i
        · subst h
          rw [add_dir_same]
          omega
        · rw [add_dir_of_ne x h]
          omega)
      have hz : z = 0 := by
        have hs' : b x z ≠ b (x + dir i) z := hs
        rw [e₁, e₂] at hs'
        unfold flat at hs'
        rcases hg x with h₁ | h₁ <;> rcases hg (x + dir i) with h₂ | h₂ <;>
          rw [h₁, h₂] at hs' <;> split_ifs at hs' <;> first | omega | exact absurd rfl hs'
      rw [mem_coe, mem_image]
      refine ⟨(x, i), mem_product.2 ⟨Groups.mem_cube.2 (Groups.gap_le_iff.2 fun j ↦ ?_),
        mem_univ _⟩, by rw [hz]⟩
      change (u j - x j).natAbs ≤ 1
      have := hx j
      have := hv j
      omega
  refine (Set.ncard_le_ncard sub (finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine card_image_le.trans ?_
  rw [card_product, Groups.card_cube, card_univ, Fintype.card_fin]

theorem exists_sload_le (h : Env g Q H L M Rm b₀ S) : ∃ B : ℕ, ∀ u, sload b₀ S u ≤ B := by
  have h₀ := exists_plaqs_le h.data.zero_or_one h.special.family.config
  have hS : ∀ b ∈ S, ∃ B : ℕ, ∀ u, Groups.plaqs b u ≤ B := fun b hb ↦
    exists_plaqs_le (g := 0) (fun _ ↦ Or.inl rfl) (h.special.family.standard b hb).config
  have : ∀ b ∈ insert b₀ S, ∃ B : ℕ, ∀ u, Groups.plaqs b u ≤ B := fun b hb ↦ by
    rcases mem_insert.1 hb with e | e
    · exact e ▸ h₀
    · exact hS b e
  choose! B hB using this
  exact ⟨∑ b ∈ insert b₀ S, B b, fun u ↦ sum_le_sum fun b hb ↦ hB b hb u⟩

theorem special_column (h : Env g Q H L M Rm b₀ S) {b : Cell k → Col} (hb : b ∈ insert b₀ S) :
    ∀ x, IsColumn (b x) :=
  column_of_mem h.special.family hb

/-! ## The relevance weight -/

/-- The bad plaquettes of `b` within `r` of `R`. -/
def relPlaq (r : ℕ) (R : Finset (Cell k)) (b : Cell k → Col) : Set (Plaq k) :=
  {q | q ∈ surface b ∧ q.under ∈ bad b ∧ ∃ u ∈ near {q.under}, ∃ w ∈ R, Groups.gap u w ≤ r}

/-- The pairs of a cell of `R` and a cell with a large load nearby. -/
def relBig (N₀ : ℕ) (R : Finset (Cell k)) (N : Cell k → ℕ) : Set (Cell k × Cell k) :=
  {p | p.2 ∈ R ∧ N₀ < N p.1 ∧ (Groups.gap p.1 p.2 : ℝ) ≤ 2 * Real.sqrt (N p.1)}

/-- **The relevance weight** `n_R`. -/
noncomputable def relevance (r N₀ : ℕ) (b₀ : Cell k → Col) (S : Finset (Cell k → Col))
    (R : Finset (Cell k)) : ℕ :=
  (∑ b ∈ insert b₀ S, (relPlaq r R b).ncard) + (relBig N₀ R (sload b₀ S)).ncard

theorem finite_relPlaq {b : Cell k → Col} (hb : ∀ x, IsColumn (b x)) (r : ℕ) (R : Finset (Cell k)) :
    (relPlaq r R b).Finite := by
  refine ((R.biUnion fun w ↦ Groups.cube w r).finite_toSet.biUnion fun u _ ↦
    finite_plaqs hb u).subset ?_
  rintro q ⟨hs, hbad, u, hu, w, hw, hg⟩
  refine Set.mem_biUnion (x := u) (mem_coe.2 (mem_biUnion.2 ⟨w, hw, Groups.mem_cube.2 ?_⟩))
    ⟨hs, hbad, hu⟩
  rwa [Groups.gap_comm]

theorem finite_relBig {N : Cell k → ℕ} {B : ℕ} (hB : ∀ u, N u ≤ B) (N₀ : ℕ)
    (R : Finset (Cell k)) : (relBig N₀ R N).Finite := by
  refine (((R.biUnion fun w ↦ Groups.cube w (2 * B)) ×ˢ R).finite_toSet).subset fun p hp ↦ ?_
  obtain ⟨hw, -, hg⟩ := hp
  refine mem_coe.2 (mem_product.2 ⟨mem_biUnion.2 ⟨p.2, hw, Groups.mem_cube.2 ?_⟩, hw⟩)
  rw [Groups.gap_comm]
  have h₁ : Real.sqrt (N p.1) ≤ B := by
    refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast (hB p.1).trans (Nat.le_self_pow two_ne_zero _)
  have h₂ : (Groups.gap p.1 p.2 : ℝ) ≤ ((2 * B : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h₂

/-! ## Irrelevant sets -/

theorem root_two (m : ℕ) : Groups.root 2 m = Real.sqrt m := by
  unfold Groups.root
  rw [Real.sqrt_eq_rpow]
  norm_num

/-- With no relevance the foot `R` stays away from the special walls. -/
theorem not_meetsS_of_relevance (h : Env g Q H L M Rm b₀ S) {R : Finset (Site k)} (hr : 1 ≤ r)
    (h0 : relevance r N₀ b₀ S R = 0) : ¬MeetsS b₀ S R := by
  rintro ⟨x, hx, c, hc, w, hw, hg⟩
  obtain ⟨p, hp, hwp⟩ := Groups.mem_near_iff.1 hw
  have hcol := special_column h hc
  obtain ⟨q, hq⟩ := Set.nonempty_of_ncard_ne_zero
    (Nat.one_le_iff_ne_zero.1 (one_le_over hcol hp))
  have e : q.under = p := hq.2
  have mem : q ∈ relPlaq r R c :=
    ⟨hq.1, e ▸ hp, w, e ▸ hwp, x, hx, by rw [Groups.gap_comm]; exact hg.trans hr⟩
  have h₁ : (relPlaq r R c).ncard = 0 := by
    have := Nat.eq_zero_of_add_eq_zero_right h0
    exact Finset.sum_eq_zero_iff.1 this c hc
  rw [Set.ncard_eq_zero (finite_relPlaq hcol r R)] at h₁
  rw [h₁] at mem
  exact mem

/-- With no relevance the special walls are far from every group near `R`. -/
theorem farApart_of_relevance {H L M Rm r N₀ : ℕ} {g : Cell 2 → ℤ} {Q : Finset (Site 2)}
    {b₀ : Cell 2 → Col} {S : Finset (Cell 2 → Col)} (h : Env g Q H L M Rm b₀ S)
    {R : Finset (Site 2)} (hr : Nat.sqrt N₀ + 1 ≤ r) (h0 : relevance r N₀ b₀ S R = 0)
    {G : Finset (Cell 2 → Col)}
    (hfat : Groups.fat Groups.plaqs (Groups.root 2) Groups.support G ⊆ R)
    (hG : IsAllowed Q M G) :
    Groups.FarApart Groups.plaqs (Groups.root 2) (insert b₀ S) G := by
  intro b hb b' hb' u u' hu hu'
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨y, hy₁, hy₂⟩ := Groups.exists_common hcon
  have hyR : y ∈ R := by
    have hb'c : IsConfig 0 b' := (hG.separate.1 b' hb').config
    exact hfat (Groups.mem_fat.2 ⟨b', hb', u', (Groups.mem_support hb'c).2
      ((Groups.plaqs_ne_zero hb'c).1 hu'), hy₂⟩)
  rw [root_two, Real.nat_floor_real_sqrt_eq_nat_sqrt] at hy₁
  have hcol := special_column h hb
  by_cases hN : sload b₀ S u ≤ N₀
  · obtain ⟨q, hq⟩ := Set.nonempty_of_ncard_ne_zero hu
    have mem : q ∈ relPlaq r R b :=
      ⟨hq.1, hq.2.1, u, hq.2.2, y, hyR,
        hy₁.trans ((Nat.add_le_add_right (Nat.sqrt_le_sqrt hN) 1).trans hr)⟩
    have h₁ : (relPlaq r R b).ncard = 0 := by
      have := Nat.eq_zero_of_add_eq_zero_right h0
      exact Finset.sum_eq_zero_iff.1 this b hb
    rw [Set.ncard_eq_zero (finite_relPlaq hcol r R)] at h₁
    rw [h₁] at mem
    exact mem
  · rw [not_le] at hN
    obtain ⟨B, hB⟩ := exists_sload_le h
    have mem : (u, y) ∈ relBig N₀ R (sload b₀ S) := by
      refine ⟨hyR, hN, ?_⟩
      have h₁ : (Nat.sqrt (sload b₀ S u) : ℝ) ≤ Real.sqrt (sload b₀ S u) :=
        Real.nat_sqrt_le_real_sqrt
      have h₂ : 1 ≤ Real.sqrt (sload b₀ S u) := by
        rw [Real.one_le_sqrt]
        exact_mod_cast (show 1 ≤ sload b₀ S u by omega)
      have h₃ : (Groups.gap u y : ℝ) ≤ Nat.sqrt (sload b₀ S u) + 1 := by exact_mod_cast hy₁
      change (Groups.gap u y : ℝ) ≤ 2 * Real.sqrt (sload b₀ S u)
      linarith
    have h₁ : (relBig N₀ R (sload b₀ S)).ncard = 0 := Nat.eq_zero_of_add_eq_zero_left h0
    rw [Set.ncard_eq_zero (finite_relBig hB N₀ R)] at h₁
    rw [h₁] at mem
    exact mem

/-- Flat ground with a larger room for the special walls. -/
theorem flat_env_room (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) :
    Env (fun _ ↦ 0) Q H L M Rm (flatB : Cell k → Col) ∅ := by
  have h₁ := flat_env hk h
  refine ⟨h₁.data, h₁.sizes, h.room, h₁.special, fun x z hz ↦ h₁.low x z ?_⟩
  have := h.room.pos
  omega

/-- **L3, irrelevant sets.** -/
theorem theta_irrelevant {H L M Rm r N₀ : ℕ} {g : Cell 2 → ℤ} {Q : Finset (Site 2)}
    {b₀ : Cell 2 → Col} {S : Finset (Cell 2 → Col)} (h : Env g Q H L M Rm b₀ S) (β : ℝ)
    {R : Finset (Site 2)} (hr : Nat.sqrt N₀ + 1 ≤ r) (h0 : relevance r N₀ b₀ S R = 0) :
    Theta g Q H M β b₀ S R = 0 := by
  have h' := flat_env_room le_rfl h
  have hm : ¬MeetsS b₀ S R := not_meetsS_of_relevance h (le_trans (Nat.le_add_left 1 _) hr) h0
  rw [← theta_flat Q H M β R]
  refine theta_congr le_rfl h h' β R (fun _ ↦ ?_) (fun G hG hfat ↦ ?_)
    fun F _ hFR T hT hT' _ ↦ ?_
  · exact fC_flat le_rfl h (admissible_empty _ _) (admissible_empty _ _) hm
  · refine iff_of_true (farApart_of_relevance h hr h0 hfat hG) fun b hb b' _ u u' hu _ ↦ ?_
    rcases mem_insert.1 hb with e | e
    · rw [e, plaqs_flatB] at hu
      exact absurd rfl hu
    · exact absurd e (notMem_empty b)
  · have hF : ¬MeetsS b₀ S F := fun ⟨x, hx, hn⟩ ↦ hm ⟨x, hFR hx, hn⟩
    rw [fC_flat le_rfl h hT hT' hF,
      fC_flat le_rfl h (admissible_empty _ _) (admissible_empty _ _) hF]

end ColdIsing.Stepped
