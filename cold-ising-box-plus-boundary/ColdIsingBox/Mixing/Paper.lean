/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Mixing.Densities
public import ColdIsingBox.Mixing.Reduction

/-!
# The chain of equilibria of the paper

The dimension is `d = n + 2`. A site is `(y, q)` with `y` in `ℤ ^ n`, the *level*, and `q` in `ℤ²`.
`wide n L K` is the box `W`, longer than the box of side `L` in the `n` directions of `y`.

1. All spins of `W` are frozen at minus and freed one by one, in lexicographic order.
2. The boundary condition `(p, i)`: minus at the levels `≤ p`, plus above, and plus at the first `i`
   of the `4 L` neighbours of the square at the level `p`. `p` goes down in lexicographic order.
3. The boundary condition is plus; the sites of `W` outside the box are frozen to plus one by one.

`PaperInputs n` states what is not proved here: the relaxation of the stages of step 2
(Proposition 2 of the paper) and the closeness of the equilibria at the resets (Lemma 1).
`hasChain_of_paperInputs` builds the chain from it.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov
open Contours (Site Escapes)
open Bubbles (coldFrom)
open ColdIsing.Stages ColdIsing.Spins
open ColdIsing.PlusStart (frozen)
open ColdIsing.Frame (cube)

namespace ColdIsing.Mixing

noncomputable section

variable {n : ℕ}

/-- The first `n` coordinates of a site, ordered lexicographically. -/
def level (x : Site (n + 2)) : Lex (Fin n → ℤ) :=
  toLex fun j ↦ x (Fin.castAdd 2 j)

/-- The `4 L` neighbours of the square `{1, …, L}²`: first, alternately, the top side from right to
left and the right side from top to bottom; then, alternately, the left side from top to bottom and
the bottom side from right to left. -/
def side (L k : ℕ) : ℤ × ℤ :=
  if k < 2 * L then
    if k % 2 = 0 then ((L : ℤ) - (k / 2 : ℕ), (L : ℤ) + 1)
    else ((L : ℤ) + 1, (L : ℤ) - (k / 2 : ℕ))
  else
    if k % 2 = 0 then (0, (L : ℤ) - ((k - 2 * L) / 2 : ℕ))
    else ((L : ℤ) - ((k - 2 * L) / 2 : ℕ), 0)

/-- The site at the level `p` over the point `q` of the plane. -/
def siteAt (p : Lex (Fin n → ℤ)) (q : ℤ × ℤ) : Site (n + 2) :=
  Fin.append (ofLex p) ![q.1, q.2]

open scoped Classical in
/-- The boundary condition `(p, i)`. -/
def bdry (L : ℕ) (p : Lex (Fin n → ℤ)) (i : ℕ) (x : Site (n + 2)) : Bool :=
  decide (p < level x ∨ ∃ k < i, x = siteAt p (side L k))

/-- The lower and upper ends of `W` in the coordinate `j`. -/
def lo (n K : ℕ) (j : Fin (n + 2)) : ℤ :=
  if (j : ℕ) < n then -(4 * K : ℤ) else 1

def hi (n L K : ℕ) (j : Fin (n + 2)) : ℤ :=
  if (j : ℕ) < n then (L : ℤ) + 4 * K else L

/-- The long box `W`. -/
def wide (n L K : ℕ) : Finset (Site (n + 2)) :=
  Fintype.piFinset fun j ↦ Finset.Icc (lo n K j) (hi n L K j)

/-- The stage of the descent with the boundary condition `(p, i)`. -/
def desc (L K : ℕ) (p : Lex (Fin n → ℤ)) (i : ℕ) : Stage (n + 2) :=
  ⟨wide n L K, bdry L p i⟩

/-- The levels that are visited. -/
def levels (n L K : ℕ) : Finset (Lex (Fin n → ℤ)) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(2 * K : ℤ)) ((L : ℤ) + 2 * K)).image toLex

/-- The errors that are allowed. -/
def err (n L : ℕ) : ℝ :=
  (L : ℝ) ^ (-(2 * ((((n + 2 : ℕ) : ℝ) + 2) + ((n + 2 : ℕ) : ℝ) + 1)))

/-- **What is not proved here.** For a suitable length `K = C log₂ L` of `W`, for large `b` and all large
`L`: every stage of the descent satisfies a weak Poincaré inequality (Proposition 2 of the paper),
and at each reset the two equilibria almost agree in the box (Lemma 1). The resets are: from all
minus to the highest level, from each level to the next lower one, and from the lowest level to all
plus. -/
def PaperInputs (n : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∃ b₀ c₀ : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    (∀ p ∈ levels n L (C * Nat.log 2 L), ∀ i, 1 ≤ i → i ≤ 4 * L →
      Relaxes b ((L : ℝ) ^ (c₀ * b)) (err n L) (desc L (C * Nat.log 2 L) p i)) ∧
    (∀ p ∈ levels n L (C * Nat.log 2 L), (∀ r ∈ levels n L (C * Nat.log 2 L), r ≤ p) →
      Near b (err n L) (frozen (cube (n + 2) L)) ⟨wide n L (C * Nat.log 2 L), fun _ ↦ false⟩
        (desc L (C * Nat.log 2 L) p 0)) ∧
    (∀ p' ∈ levels n L (C * Nat.log 2 L), ∀ p ∈ levels n L (C * Nat.log 2 L), p' < p →
      (∀ r ∈ levels n L (C * Nat.log 2 L), p' < r → p ≤ r) →
        Near b (err n L) (frozen (cube (n + 2) L)) (desc L (C * Nat.log 2 L) p (4 * L))
          (desc L (C * Nat.log 2 L) p' 0)) ∧
    (∀ p ∈ levels n L (C * Nat.log 2 L), (∀ r ∈ levels n L (C * Nat.log 2 L), p ≤ r) →
      Near b (err n L) (frozen (cube (n + 2) L)) (desc L (C * Nat.log 2 L) p (4 * L))
        ⟨wide n L (C * Nat.log 2 L), fun _ ↦ true⟩)

/-! ## Geometry -/

theorem mem_wide {L K : ℕ} {x : Site (n + 2)} :
    x ∈ wide n L K ↔ ∀ j, lo n K j ≤ x j ∧ x j ≤ hi n L K j := by
  unfold wide
  rw [Fintype.mem_piFinset]
  exact forall_congr' fun j ↦ Finset.mem_Icc

theorem mem_box {L : ℕ} {x : Site (n + 2)} :
    x ∈ cube (n + 2) L ↔ ∀ j, 1 ≤ x j ∧ x j ≤ (L : ℤ) := by
  unfold cube
  rw [Fintype.mem_piFinset]
  exact forall_congr' fun j ↦ Finset.mem_Icc

theorem box_subset_wide (L K : ℕ) : cube (n + 2) L ⊆ wide n L K := by
  intro x hx
  refine mem_wide.2 fun j ↦ ?_
  have h := mem_box.1 hx j
  unfold lo hi
  split_ifs <;> omega

/-- A site that is outside of `W` in one coordinate stays outside on a line. -/
theorem escape_wide {L K : ℕ} (z : ZMod 2) {A : Finset (Site (n + 2))} (hA : A ⊆ wide n L K)
    {x : Site (n + 2)} (hx : x ∉ wide n L K) :
    ∃ i : Fin (n + 2),
      (∀ m : ℕ, x + (Pi.single i (m : ℤ) : Site (n + 2)) ∉ A ∧ z = z) ∨
        ∀ m : ℕ, x + (Pi.single i (-(m : ℤ)) : Site (n + 2)) ∉ A ∧ z = z := by
  rw [mem_wide, not_forall] at hx
  obtain ⟨j, hj⟩ := hx
  have key : ∀ t : ℤ, (x j + t < lo n K j ∨ hi n L K j < x j + t) →
      x + (Pi.single j t : Site (n + 2)) ∉ A := by
    intro t ht h
    have h1 := mem_wide.1 (hA h) j
    rw [Pi.add_apply, Pi.single_eq_same] at h1
    omega
  refine ⟨j, ?_⟩
  by_cases h : x j < lo n K j
  · exact Or.inr fun m ↦ ⟨key _ (Or.inl (by omega)), rfl⟩
  · exact Or.inl fun m ↦ ⟨key _ (Or.inr (by omega)), rfl⟩

/-! ## Step 1: freeing the sites of `W` -/

theorem chain_free {b α δ B ε : ℝ} (hb : 0 ≤ b) (hB : 1 + Real.exp (2 * (n + 2 : ℕ) * b) ≤ B)
    {c : Stage (n + 2)} {L K : ℕ}
    (hrel : ∀ A ⊆ wide n L K, Escapes (fun _ : Site (n + 2) ↦ (1 : ZMod 2)) A →
      Relaxes b α δ ⟨A, fun _ ↦ false⟩) :
    ∀ (m : ℕ) (A : Finset (Site (n + 2))), A.card = m → A ⊆ wide n L K →
      (∀ x ∈ wide n L K, ∀ y ∈ A, toLex x ≤ toLex y → x ∈ A) →
      Chain b α δ B ε c ⟨∅, fun _ ↦ false⟩ m ⟨A, fun _ ↦ false⟩ := by
  intro m
  induction m with
  | zero =>
    intro A hm _ _
    rw [card_eq_zero.1 hm]
    exact Chain.refl
  | succ m ih =>
    intro A hm hA hlow
    have hne : A.Nonempty := by
      rw [← card_pos, hm]
      exact Nat.succ_pos m
    obtain ⟨a, ha, hmax⟩ := exists_max_image A (fun x ↦ toLex x) hne
    have h1 : (A.erase a).card = m := by
      rw [card_erase_of_mem ha, hm, Nat.add_sub_cancel]
    have h2 : A.erase a ⊆ wide n L K := (erase_subset _ _).trans hA
    have h3 : ∀ x ∈ wide n L K, ∀ y ∈ A.erase a, toLex x ≤ toLex y → x ∈ A.erase a := by
      intro x hx y hy hxy
      obtain ⟨hya, hyA⟩ := mem_erase.1 hy
      refine mem_erase.2 ⟨fun e ↦ hya ?_, hlow x hx y hyA hxy⟩
      rw [e] at hxy
      exact toLex.injective (le_antisymm (hmax y hyA) hxy)
    have hw : Warm b B ⟨A.erase a, fun _ ↦ false⟩ ⟨A, fun _ ↦ false⟩ :=
      warm_insert hb hB (w := a) (notMem_erase a A) (insert_erase ha).symm rfl
    have hesc : Escapes (fun _ : Site (n + 2) ↦ (1 : ZMod 2)) A := by
      intro x hx
      by_cases hxW : x ∈ wide n L K
      · refine ⟨Fin.last (n + 1), Or.inl fun k ↦ ⟨fun h ↦ hx (hlow x hxW _ h ?_), rfl⟩⟩
        refine Pi.toLex_monotone (le_add_of_nonneg_right fun j ↦ ?_)
        rw [Pi.single_apply]
        split_ifs
        · exact Int.natCast_nonneg k
        · exact le_rfl
      · exact escape_wide 1 hA hxW
    exact Chain.warm (ih _ h1 h2 h3) hw (hrel A hA hesc) fun v _ _ ↦ rfl

/-! ## Step 2: the descent -/

theorem siteAt_notMem_wide {L K k : ℕ} (hk : k < 4 * L) (p : Lex (Fin n → ℤ)) :
    ∃ j : Fin (n + 2), (siteAt p (side L k) j = 0 ∨ siteAt p (side L k) j = (L : ℤ) + 1) ∧
      ∀ u ∈ wide n L K, 1 ≤ u j ∧ u j ≤ (L : ℤ) := by
  have hW : ∀ i : Fin 2, ∀ u ∈ wide n L K, 1 ≤ u (Fin.natAdd n i) ∧ u (Fin.natAdd n i) ≤ (L : ℤ) := by
    intro i u hu
    have h := mem_wide.1 hu (Fin.natAdd n i)
    have h1 : ¬((Fin.natAdd n i : Fin (n + 2)) : ℕ) < n := by
      rw [Fin.val_natAdd]
      omega
    unfold lo hi at h
    rwa [if_neg h1, if_neg h1] at h
  have h0 : siteAt p (side L k) (Fin.natAdd n 0) = (side L k).1 := by
    unfold siteAt
    rw [Fin.append_right]
    rfl
  have h1 : siteAt p (side L k) (Fin.natAdd n 1) = (side L k).2 := by
    unfold siteAt
    rw [Fin.append_right]
    rfl
  have h : ((side L k).1 = 0 ∨ (side L k).1 = (L : ℤ) + 1) ∨
      ((side L k).2 = 0 ∨ (side L k).2 = (L : ℤ) + 1) := by
    unfold side
    split_ifs
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
  rcases h with h | h
  · exact ⟨_, by rwa [h0], hW 0⟩
  · exact ⟨_, by rwa [h1], hW 1⟩

open scoped Classical in
theorem bdry_succ (L i : ℕ) (p : Lex (Fin n → ℤ)) :
    bdry L p (i + 1) = Function.update (bdry L p i) (siteAt p (side L i)) true := by
  funext x
  by_cases h : x = siteAt p (side L i)
  · rw [h, Function.update_self]
    exact decide_eq_true (Or.inr ⟨i, Nat.lt_succ_self i, rfl⟩)
  · rw [Function.update_of_ne h]
    refine decide_eq_decide.2 (or_congr_right ?_)
    constructor
    · rintro ⟨k, hk, e⟩
      refine ⟨k, lt_of_le_of_ne (Nat.le_of_lt_succ hk) fun hki ↦ h ?_, e⟩
      rw [e, hki]
    · rintro ⟨k, hk, e⟩
      exact ⟨k, Nat.lt_succ_of_lt hk, e⟩

theorem warm_desc {b B : ℝ} (hb : 0 ≤ b) (hB : Real.exp (2 * b) ≤ B) {L K i : ℕ}
    (hi : i < 4 * L) (p : Lex (Fin n → ℤ)) :
    Warm b B (desc L K p i) (desc L K p (i + 1)) := by
  refine warm_flip hb hB fun σ ↦ ?_
  obtain ⟨j, hj, hW⟩ := siteAt_notMem_wide (K := K) hi p
  have hv : siteAt p (side L i) ∉ wide n L K := by
    intro h
    have := hW _ h
    omega
  have e : glue (bdry L p (i + 1)) (wide n L K) σ =
      Function.update (glue (bdry L p i) (wide n L K) σ) (siteAt p (side L i)) true := by
    funext x
    by_cases hx : x ∈ wide n L K
    · rw [Function.update_of_ne (fun e : x = siteAt p (side L i) ↦ hv (e ▸ hx)),
        glue_of_mem σ hx, glue_of_mem σ hx]
    · rw [glue_of_notMem σ hx, bdry_succ]
      by_cases h : x = siteAt p (side L i)
      · rw [h, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne h, Function.update_of_ne h, glue_of_notMem σ hx]
  rw [e]
  exact unequal_flip_le hv L j hj hW true

theorem chain_descent {b α δ B ε : ℝ} (hb : 0 ≤ b) (hB : Real.exp (2 * b) ≤ B) {L K : ℕ}
    {c s₀ : Stage (n + 2)} (hc : c.free ⊆ wide n L K)
    (hrel : ∀ p ∈ levels n L K, ∀ i, 1 ≤ i → i ≤ 4 * L → Relaxes b α δ (desc L K p i))
    (hnext : ∀ p' ∈ levels n L K, ∀ p ∈ levels n L K, p' < p →
      (∀ r ∈ levels n L K, p' < r → p ≤ r) → Near b ε c (desc L K p (4 * L)) (desc L K p' 0))
    (hend : ∀ p ∈ levels n L K, (∀ r ∈ levels n L K, p ≤ r) →
      Near b ε c (desc L K p (4 * L)) ⟨wide n L K, fun _ ↦ true⟩) :
    ∀ (k : ℕ) (S : Finset (Lex (Fin n → ℤ))) (hS : S.Nonempty), S.card = k → S ⊆ levels n L K →
      (∀ x ∈ S, ∀ y ∈ levels n L K, y < x → y ∈ S) → ∀ m,
      Chain b α δ B ε c s₀ m (desc L K (S.max' hS) 0) →
        Chain b α δ B ε c s₀ (m + k * (4 * L + 1)) ⟨wide n L K, fun _ ↦ true⟩ := by
  have hlow : ∀ (s : Stage (n + 2)), s.free = wide n L K → Low c s := by
    intro s hs v hv hv'
    exact absurd (hs ▸ hc hv) hv'
  intro k
  induction k with
  | zero =>
    intro S hS hk
    exact absurd (card_eq_zero.1 hk) hS.ne_empty
  | succ k ih =>
    intro S hS hk hsub hdown m hch
    have haS : S.max' hS ∈ S := S.max'_mem hS
    have hal : S.max' hS ∈ levels n L K := hsub haS
    have hrun : ∀ i ≤ 4 * L, Chain b α δ B ε c s₀ (m + i) (desc L K (S.max' hS) i) := by
      intro i
      induction i with
      | zero =>
        intro _
        exact hch
      | succ i ih' =>
        intro hi
        exact Chain.warm (ih' (by omega)) (warm_desc hb hB (by omega) _)
          (hrel _ hal (i + 1) (by omega) hi) (hlow _ rfl)
    have h4 := hrun (4 * L) le_rfl
    have hcard : (S.erase (S.max' hS)).card = k := by
      rw [card_erase_of_mem haS, hk, Nat.add_sub_cancel]
    have e : m + (k + 1) * (4 * L + 1) = m + 4 * L + 1 + k * (4 * L + 1) := by ring
    rw [e]
    by_cases hne : (S.erase (S.max' hS)).Nonempty
    · have h'S := (S.erase (S.max' hS)).max'_mem hne
      obtain ⟨h'ne, h'mem⟩ := mem_erase.1 h'S
      have hlt : (S.erase (S.max' hS)).max' hne < S.max' hS :=
        lt_of_le_of_ne (S.le_max' _ h'mem) h'ne
      have hnear := hnext _ (hsub h'mem) _ hal hlt fun r hr hr' ↦ by
        by_contra hcon
        have hrS : r ∈ S.erase (S.max' hS) :=
          mem_erase.2 ⟨(not_le.1 hcon).ne, hdown _ haS r hr (not_le.1 hcon)⟩
        exact not_lt.2 ((S.erase (S.max' hS)).le_max' r hrS) hr'
      refine ih _ hne hcard ((erase_subset _ _).trans hsub) ?_ _
        (Chain.reset h4 hc hc hnear (hlow _ rfl))
      intro x hx y hy hyx
      obtain ⟨hxne, hxS⟩ := mem_erase.1 hx
      refine mem_erase.2 ⟨fun e' ↦ ?_, hdown x hxS y hy hyx⟩
      exact not_lt.2 (S.le_max' x hxS) (e' ▸ hyx)
    · have hk0 : k = 0 := by
        rw [← hcard, not_nonempty_iff_eq_empty.1 hne, card_empty]
      have hmin : ∀ r ∈ levels n L K, S.max' hS ≤ r := by
        intro r hr
        by_contra hcon
        exact hne ⟨r, mem_erase.2 ⟨(not_le.1 hcon).ne, hdown _ haS r hr (not_le.1 hcon)⟩⟩
      rw [hk0, zero_mul, add_zero]
      exact Chain.reset h4 hc hc (hend _ hal hmin) (hlow _ rfl)

/-! ## Step 3: freezing the sites outside the box -/

theorem chain_freeze {b α δ B ε : ℝ} (hb : 0 ≤ b) (hB : 1 + Real.exp (2 * (n + 2 : ℕ) * b) ≤ B)
    {L K : ℕ} {s₀ : Stage (n + 2)}
    (hrel : ∀ A ⊆ wide n L K, Escapes (fun _ : Site (n + 2) ↦ (0 : ZMod 2)) A →
      Relaxes b α δ ⟨A, fun _ ↦ true⟩) :
    ∀ (k : ℕ) (A : Finset (Site (n + 2))), (A \ cube (n + 2) L).card = k →
      cube (n + 2) L ⊆ A → A ⊆ wide n L K →
      Escapes (fun _ : Site (n + 2) ↦ (0 : ZMod 2)) A → ∀ m,
      Chain b α δ B ε (frozen (cube (n + 2) L)) s₀ m ⟨A, fun _ ↦ true⟩ →
        Chain b α δ B ε (frozen (cube (n + 2) L)) s₀ (m + k)
          ⟨cube (n + 2) L, fun _ ↦ true⟩ := by
  intro k
  induction k with
  | zero =>
    intro A hk hbox _ _ m h
    have e : A = cube (n + 2) L :=
      Subset.antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hk)) hbox
    rw [e] at h
    exact h
  | succ k ih =>
    intro A hk hbox hA hesc m h
    have hne : (A \ cube (n + 2) L).Nonempty := by
      rw [← card_pos, hk]
      exact Nat.succ_pos k
    obtain ⟨u, hu⟩ := hne
    obtain ⟨huA, hubox⟩ := mem_sdiff.1 hu
    rw [mem_box, not_forall] at hubox
    obtain ⟨j, hj⟩ := hubox
    obtain ⟨w, hwA, hmax⟩ := exists_max_image A (fun x ↦ |2 * x j - ((L : ℤ) + 1)|) ⟨u, huA⟩
    have hbig : (L : ℤ) + 1 ≤ |2 * w j - ((L : ℤ) + 1)| := by
      refine le_trans ?_ (hmax u huA)
      rw [le_abs]
      omega
    have hwj : w j < 1 ∨ (L : ℤ) < w j := by
      rcases le_abs.1 hbig with h' | h' <;> omega
    have hwbox : w ∉ cube (n + 2) L := by
      intro h'
      have := mem_box.1 h' j
      omega
    have hk' : (A.erase w \ cube (n + 2) L).card = k := by
      rw [erase_sdiff_comm, card_erase_of_mem (mem_sdiff.2 ⟨hwA, hwbox⟩), hk, Nat.add_sub_cancel]
    have hbox' : cube (n + 2) L ⊆ A.erase w :=
      fun x hx ↦ mem_erase.2 ⟨fun e ↦ hwbox (e ▸ hx), hbox hx⟩
    have hA' : A.erase w ⊆ wide n L K := (erase_subset _ _).trans hA
    have hesc' : Escapes (fun _ : Site (n + 2) ↦ (0 : ZMod 2)) (A.erase w) := by
      intro x hx
      by_cases hxA : x ∈ A
      · have hxw : x = w := by
          by_contra hne'
          exact hx (mem_erase.2 ⟨hne', hxA⟩)
        rw [hxw]
        have key : ∀ t : ℤ, |2 * w j - ((L : ℤ) + 1)| < |2 * (w j + t) - ((L : ℤ) + 1)| ∨ t = 0 →
            w + (Pi.single j t : Site (n + 2)) ∉ A.erase w := by
          intro t ht hmem
          obtain ⟨hne', hmemA⟩ := mem_erase.1 hmem
          rcases ht with ht | ht
          · have h1 := hmax _ hmemA
            rw [Pi.add_apply, Pi.single_eq_same] at h1
            omega
          · exact hne' (by rw [ht, Pi.single_zero, add_zero])
        refine ⟨j, ?_⟩
        rcases hwj with h' | h'
        · refine Or.inr fun t ↦ ⟨key _ ?_, rfl⟩
          rcases Nat.eq_zero_or_pos t with ht | ht
          · exact Or.inr (by rw [ht, Nat.cast_zero, neg_zero])
          · refine Or.inl ?_
            rw [abs_of_neg (by omega), abs_of_neg (by omega)]
            omega
        · refine Or.inl fun t ↦ ⟨key _ ?_, rfl⟩
          rcases Nat.eq_zero_or_pos t with ht | ht
          · exact Or.inr (by rw [ht, Nat.cast_zero])
          · refine Or.inl ?_
            rw [abs_of_pos (by omega), abs_of_pos (by omega)]
            omega
      · obtain ⟨i, h' | h'⟩ := hesc x hxA
        · exact ⟨i, Or.inl fun t ↦ ⟨fun hm ↦ (h' t).1 (mem_of_mem_erase hm), rfl⟩⟩
        · exact ⟨i, Or.inr fun t ↦ ⟨fun hm ↦ (h' t).1 (mem_of_mem_erase hm), rfl⟩⟩
    have hstep := Chain.warm h (warm_erase hb hB hwA) (hrel _ hA' hesc')
      (fun v hv hv' ↦ absurd (hbox' hv) hv')
    have e : m + (k + 1) = m + 1 + k := by ring
    rw [e]
    exact ih _ hk' hbox' hA' hesc' _ hstep

/-! ## The number of the sites -/

theorem card_wide_le {L C K : ℕ} (hL : 1 ≤ L) (hK : K ≤ C * L) :
    (wide n L K).card ≤ ((8 * C + 2) * L) ^ (n + 2) := by
  unfold wide
  rw [Fintype.card_piFinset]
  refine (prod_le_pow_card univ _ ((8 * C + 2) * L) fun j _ ↦ ?_).trans_eq
    (by rw [card_univ, Fintype.card_fin])
  rw [Int.card_Icc, Int.toNat_le]
  have e : (((8 * C + 2) * L : ℕ) : ℤ) = 8 * ((C * L : ℕ) : ℤ) + 2 * (L : ℤ) := by
    push_cast
    ring
  rw [e]
  have hK' : (K : ℤ) ≤ ((C * L : ℕ) : ℤ) := by exact_mod_cast hK
  unfold lo hi
  split_ifs <;> omega

theorem card_levels_le {L C K : ℕ} (hL : 1 ≤ L) (hK : K ≤ C * L) :
    (levels n L K).card ≤ ((8 * C + 2) * L) ^ n := by
  unfold levels
  refine card_image_le.trans ?_
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  refine Nat.pow_le_pow_left ?_ n
  rw [Int.card_Icc, Int.toNat_le]
  have e : (((8 * C + 2) * L : ℕ) : ℤ) = 8 * ((C * L : ℕ) : ℤ) + 2 * (L : ℤ) := by
    push_cast
    ring
  rw [e]
  have hK' : (K : ℤ) ≤ ((C * L : ℕ) : ℤ) := by exact_mod_cast hK
  omega

/-- The number of the steps of the chain. -/
theorem steps_le {L C w l : ℕ} (hC : 1 ≤ C) (hL : 4 * (8 * C + 2) ^ (n + 2) ≤ L)
    (hw : w ≤ ((8 * C + 2) * L) ^ (n + 2)) (hl : l ≤ ((8 * C + 2) * L) ^ n) {f : ℕ} (hf : f ≤ w) :
    w + 1 + l * (4 * L + 1) + f ≤ L ^ (n + 4) := by
  have hL1 : 1 ≤ L := le_trans (by
    have := Nat.one_le_pow (n + 2) (8 * C + 2) (by omega)
    omega) hL
  obtain ⟨M, hM⟩ : ∃ M, M = (8 * C + 2) * L := ⟨_, rfl⟩
  rw [← hM] at hw hl
  have h5 : 4 * L + 1 ≤ M := by
    have h := Nat.mul_le_mul_right L (show 10 ≤ 8 * C + 2 by omega)
    omega
  have hM1 : 1 ≤ M := by omega
  have h1 : l * (4 * L + 1) ≤ M ^ (n + 2) :=
    (Nat.mul_le_mul hl h5).trans (by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right hM1 (by omega))
  have h2 : 1 ≤ M ^ (n + 2) := Nat.one_le_pow _ _ hM1
  have h3 : 4 * M ^ (n + 2) ≤ L ^ (n + 4) := by
    have h4 : L ≤ L ^ 2 := Nat.le_self_pow two_ne_zero L
    calc 4 * M ^ (n + 2) = 4 * (8 * C + 2) ^ (n + 2) * L ^ (n + 2) := by
          rw [hM, mul_pow, mul_assoc]
      _ ≤ L ^ 2 * L ^ (n + 2) := Nat.mul_le_mul_right _ (hL.trans h4)
      _ = L ^ (n + 4) := by
          rw [← pow_add]
          congr 1
          omega
  omega

/-- The relaxation of a stage without interface, with numbers that are powers of `L`. -/
theorem relaxes_const_pow {d : ℕ} (hd : 2 ≤ d) {b D K x : ℝ} (hb : coldFrom d ≤ b)
    (hb1 : 1 ≤ b) (hb2 : 2 * coldFrom d ≤ b) (hD : 0 ≤ D) (hK : 0 ≤ K) (hx : 1 ≤ x)
    {A : Finset (Site d)} (hA : (A.card : ℝ) ≤ Real.exp (D * x)) (c : Bool)
    (hesc : Escapes (fun _ : Site d ↦ (if c then 0 else 1 : ZMod 2)) A) :
    Relaxes b (Real.exp (x * ((2 * D + 6 * (K + D) + 3) * b))) (Real.exp (x * -K))
      ⟨A, fun _ ↦ c⟩ := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hb0 : 0 ≤ b := zero_le_one.trans hb1
  have hKD : 0 ≤ 2 * (K + D) * x := mul_nonneg (by linarith) hx0
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈2 * (K + D) * x⌉₊ := ⟨_, rfl⟩
  have hm1 : 2 * (K + D) * x ≤ m := hm ▸ Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ 2 * (K + D) * x + 1 := hm ▸ (Nat.ceil_lt_add_one hKD).le
  have hα : (A.card : ℝ) ^ 2 * Real.exp (3 * b * m) ≤
      Real.exp (x * ((2 * D + 6 * (K + D) + 3) * b)) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hA 2)
      (Real.exp_pos _).le).trans ?_
    rw [pow_two, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ 3 * b by linarith)
    have h2 : 0 ≤ 2 * D * x * (b - 1) :=
      mul_nonneg (mul_nonneg (by linarith) hx0) (by linarith)
    have h3 : 0 ≤ 3 * b * (x - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hδ : (A.card : ℝ) * Real.exp (-(b - coldFrom d) * m) ≤ Real.exp (x * -K) := by
    refine (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : 1 / 2 * (m : ℝ) ≤ (b - coldFrom d) * m :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  exact ColdIsing.PlusStart.weakPoincare_mono (isProbability_law b _) (isGenerator_dyn b _) hα hδ
    (relaxes_const hd hb c hesc m)

/-- **The chain exists**, given the relaxation of the descent and the resets. -/
theorem hasChain_of_paperInputs (h : PaperInputs n) : HasChain (n + 2) := by
  obtain ⟨C, hC, b₀, c₀, h⟩ := h
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ((n + 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ Nat.cast_nonneg _
  have hd : 2 ≤ n + 2 := by omega
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = 2 * (D + 2) + 6 * (2 * ((D + 2) + D + 1) + (D + 2)) + 3 :=
    ⟨_, rfl⟩
  have hc₂0 : 0 ≤ c₂ := by
    rw [hc₂]
    linarith
  refine ⟨max b₀ (max 1 (2 * coldFrom (n + 2))), max c₀ c₂, D + 2, hc₂0.trans (le_max_right _ _),
    by linarith, fun b hb ↦ ?_⟩
  have hb0' : b₀ ≤ b := (le_max_left _ _).trans hb
  have hb1 : 1 ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hb2 : 2 * coldFrom (n + 2) ≤ b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have hb3 : coldFrom (n + 2) ≤ b := by
    have := Bubbles.coldFrom_nonneg (d := n + 2) (by omega)
    linarith
  have hb0 : 0 ≤ b := zero_le_one.trans hb1
  obtain ⟨L₁, h₁⟩ := h b hb0'
  refine ⟨max L₁ (max 3 (4 * (8 * C + 2) ^ (n + 2))), fun L hL ↦ ?_⟩
  have hLa : L₁ ≤ L := (le_max_left _ _).trans hL
  have hL3 : 3 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLb : 4 * (8 * C + 2) ^ (n + 2) ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL1 : 1 ≤ L := by omega
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hL0 : (0 : ℝ) < L := one_pos.trans_le hLr
  obtain ⟨hdesc, htop, hnext, hbottom⟩ := h₁ L hLa
  have hKle : C * Nat.log 2 L ≤ C * L := Nat.mul_le_mul_left C (Nat.log_le_self 2 L)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log L := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by
    rw [hx, Real.le_log_iff_exp_le hL0]
    refine le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (show (3 : ℝ) ≤ L by
      exact_mod_cast hL3))
  have hpow : ∀ y : ℝ, (L : ℝ) ^ y = Real.exp (x * y) := by
    intro y
    rw [hx, Real.rpow_def_of_pos hL0]
  have hcard : ∀ A ⊆ wide n L (C * Nat.log 2 L), (A.card : ℝ) ≤ Real.exp ((D + 2) * x) := by
    intro A hA
    have h1 : A.card ≤ L ^ (n + 4) := by
      have h2 := steps_le (n := n) (L := L) (C := C) (w := (wide n L (C * Nat.log 2 L)).card) (l := 0)
        hC hLb (card_wide_le hL1 hKle) (Nat.zero_le _) (f := 0) (Nat.zero_le _)
      have h3 := card_le_card hA
      omega
    have h4 : (A.card : ℝ) ≤ (L : ℝ) ^ (n + 4) := by exact_mod_cast h1
    have e : (D + 2) * x = x * ((n + 4 : ℕ) : ℝ) := by
      rw [hD]
      push_cast
      ring
    rwa [e, ← hpow, Real.rpow_natCast]
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (L : ℝ) ^ (max c₀ c₂ * b) := ⟨_, rfl⟩
  have herr : err n L = (L : ℝ) ^ (-(2 * ((D + 2) + D + 1))) := by
    rw [hD]
    rfl
  have hrel : ∀ (c : Bool) (A : Finset (Site (n + 2))), A ⊆ wide n L (C * Nat.log 2 L) →
      Escapes (fun _ : Site (n + 2) ↦ (if c then 0 else 1 : ZMod 2)) A →
      Relaxes b α (err n L) ⟨A, fun _ ↦ c⟩ := by
    intro c A hA hesc
    have h1 := relaxes_const_pow (D := D + 2) (K := 2 * ((D + 2) + D + 1)) (x := x) hd hb3 hb1 hb2
      (by linarith) (by linarith) hx1 (hcard A hA) c hesc
    rw [← hc₂] at h1
    refine ColdIsing.PlusStart.weakPoincare_mono (isProbability_law b _) (isGenerator_dyn b _)
      ?_ (le_of_eq ?_) h1
    · rw [hα, ← hpow]
      exact Real.rpow_le_rpow_of_exponent_le hLr
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hb0)
    · rw [herr, hpow]
  have hdesc' : ∀ p ∈ levels n L (C * Nat.log 2 L), ∀ i, 1 ≤ i → i ≤ 4 * L →
      Relaxes b α (err n L) (desc L (C * Nat.log 2 L) p i) := by
    intro p hp i hi hi'
    refine ColdIsing.PlusStart.weakPoincare_mono (isProbability_law b _) (isGenerator_dyn b _)
      ?_ le_rfl (hdesc p hp i hi hi')
    rw [hα]
    exact Real.rpow_le_rpow_of_exponent_le hLr (mul_le_mul_of_nonneg_right (le_max_left _ _) hb0)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 + Real.exp (2 * (n + 2 : ℕ) * b) := ⟨_, rfl⟩
  have hBflip : Real.exp (2 * b) ≤ B := by
    have h1 : Real.exp (2 * b) ≤ Real.exp (2 * (n + 2 : ℕ) * b) := by
      rw [Real.exp_le_exp]
      refine mul_le_mul_of_nonneg_right ?_ hb0
      have : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
      linarith
    rw [hB]
    linarith
  have hsub : (frozen (cube (n + 2) L)).free ⊆ wide n L (C * Nat.log 2 L) := box_subset_wide L (C * Nat.log 2 L)
  -- step 1
  have h1 := chain_free (α := α) (δ := err n L) (B := B) (ε := err n L)
    (c := frozen (cube (n + 2) L)) (L := L) (K := C * Nat.log 2 L) hb0 hB.ge
    (fun A hA hesc ↦ hrel false A hA hesc) _ (wide n L (C * Nat.log 2 L)) rfl (Subset.refl _)
    (fun x hx _ _ _ ↦ hx)
  -- the reset to the highest level
  have hne : (levels n L (C * Nat.log 2 L)).Nonempty := by
    refine Nonempty.image ⟨fun _ ↦ 0, Fintype.mem_piFinset.2 fun _ ↦ ?_⟩ _
    rw [mem_Icc]
    omega
  have htopmem := (levels n L (C * Nat.log 2 L)).max'_mem hne
  have h2 := Chain.reset (s' := desc L (C * Nat.log 2 L) ((levels n L (C * Nat.log 2 L)).max' hne) 0) h1 hsub hsub
    (htop _ htopmem fun r hr ↦ (levels n L (C * Nat.log 2 L)).le_max' r hr)
    (fun v hv hv' ↦ absurd (hsub hv) hv')
  -- step 2
  have h3 := chain_descent hb0 hBflip hsub hdesc' hnext hbottom _ _ hne rfl (Subset.refl _)
    (fun _ _ y hy _ ↦ hy) _ h2
  -- step 3
  have hesc : Escapes (fun _ : Site (n + 2) ↦ (0 : ZMod 2)) (wide n L (C * Nat.log 2 L)) :=
    fun x hx ↦ escape_wide 0 (Subset.refl _) hx
  have h4 := chain_freeze hb0 hB.ge (fun A hA he ↦ hrel true A hA he) _ (wide n L (C * Nat.log 2 L)) rfl
    (box_subset_wide L (C * Nat.log 2 L)) (Subset.refl _) hesc _ h3
  have eD : D + 2 + D = D + 2 + ((n + 2 : ℕ) : ℝ) := by rw [← hD]
  rw [hα, herr, hB, eD] at h4
  refine ⟨_, ⟨∅, fun _ ↦ false⟩, ?_, rfl, fun _ _ _ ↦ rfl, h4⟩
  have hcount := steps_le (n := n) (L := L) (C := C) (w := (wide n L (C * Nat.log 2 L)).card)
    (l := (levels n L (C * Nat.log 2 L)).card) hC hLb (card_wide_le hL1 hKle) (card_levels_le hL1 hKle)
    (f := (wide n L (C * Nat.log 2 L) \ cube (n + 2) L).card) (card_le_card sdiff_subset)
  have e : D + 2 = ((n + 4 : ℕ) : ℝ) := by
    rw [hD]
    push_cast
    ring
  rw [e, Real.rpow_natCast]
  exact_mod_cast hcount

end

end ColdIsing.Mixing
