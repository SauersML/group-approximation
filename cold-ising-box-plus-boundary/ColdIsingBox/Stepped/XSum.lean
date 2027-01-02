/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Window
public import ColdIsingBox.Stepped.Local
public import ColdIsingBox.Stepped.NearWeight
public import ColdIsingBox.Stepped.LogDiff

/-!
# The x-parts of a window against the sets inside it

The x-parts of the times of a window differ from the sum of `ψ_R n_R` over the sets inside the
window only by terms carried by the pieces near the two ends.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s j k A B δ : ℤ} {σ : ℤ → ℤ} {a : Cell 2 → Col} {rm N₀ Rw : ℕ} {c : ℝ}
  {S : Finset (Finset (Cell 2))}

/-- The set `R` comes within `rm` of the piece `p`. -/
def NearPc (rm : ℕ) (R : Finset (Cell 2)) (p : Piece 2) : Prop :=
  ∃ u ∈ near {p}, ∃ w ∈ R, Groups.gap u w ≤ rm

theorem tm_le_of_gap {u w : Cell 2} {d : ℕ} (h : Groups.gap u w ≤ d) :
    tm s w ≤ tm s u + 2 * d := by
  have g := Groups.gap_le_iff.1 h
  have g0 := g 0
  have g1 := g 1
  unfold tm
  omega

theorem tm_ge_of_gap {u w : Cell 2} {d : ℕ} (h : Groups.gap u w ≤ d) :
    tm s u - 2 * d ≤ tm s w := by
  have g := Groups.gap_le_iff.1 h
  have g0 := g 0
  have g1 := g 1
  unfold tm
  omega

/-- The cells of the time `t` with a large load are finitely many. -/
theorem finite_largeAt (h : NearPath s σ a) (t : ℤ) : (largeAt s N₀ a t).Finite := by
  have fin : (⋃ v ∈ Set.Icc (t - 3) (t + 2), ⋃ p ∈ tpieces s a v, near {p}).Finite :=
    (Set.finite_Icc _ _).biUnion fun v _ ↦
      (finite_tpieces h v).biUnion fun p _ ↦ (ncard_near_le (Set.finite_singleton p)).1
  refine fin.subset fun u hu ↦ ?_
  have big := hu.2
  rw [plaqs_eq_sum h] at big
  have ne : (badAround a u).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro e
    rw [e, sum_empty] at big
    omega
  obtain ⟨p, hp⟩ := ne
  rw [mem_badAround] at hp
  have near' := ptime_near (s := s) hp.2
  have e : tm s u = t := hu.1
  refine Set.mem_iUnion₂.2 ⟨ptime s p, ⟨by omega, by omega⟩, ?_⟩
  exact Set.mem_iUnion₂.2 ⟨p, ⟨hp.1, rfl⟩, hp.2⟩

/-- The plaquettes relevant to a set are the plaquettes over its near pieces. -/
theorem relPlaq_eq_sum (h : NearPath s σ a) (R : Finset (Cell 2)) (P : Finset (Piece 2))
    (bad' : ∀ p ∈ P, p ∈ bad a) (full : ∀ p ∈ bad a, NearPc rm R p → p ∈ P) :
    (relPlaq rm R a).ncard = ∑ p ∈ P.filter (NearPc rm R), platesOver a p := by
  rw [← ncard_eq_sum_over h.column]
  refine congrArg Set.ncard (Set.ext fun q ↦ ?_)
  constructor
  · rintro ⟨hq, hb, near'⟩
    exact ⟨hq, mem_filter.2 ⟨full _ hb near', near'⟩⟩
  · rintro ⟨hq, hp⟩
    obtain ⟨hp, near'⟩ := mem_filter.1 hp
    exact ⟨hq, bad' _ hp, near'⟩

/-- **The x-parts against the sets of the window.** -/
theorem sum_xT_sub_eq (h : NearPath s σ a)
    (hS : ∀ R ∈ S, FootLinked R ∧ R.card ≤ N₀ ∧ ∀ w ∈ R, A ≤ tm s w ∧ tm s w ≤ B)
    (full : ∀ R : Finset (Cell 2), FootLinked R → R.card ≤ N₀ →
      (∀ w ∈ R, A ≤ tm s w ∧ tm s w ≤ B) → 0 < nR rm N₀ a R → R ∈ S)
    (o₁ : j + 2 * rm + 4 ≤ A) (o₂ : B + 2 * rm + 4 ≤ k)
    (i₁ : A + 2 * rm + 2 * N₀ + 3 ≤ j + δ) (i₂ : k - δ + 2 * rm + 2 * N₀ + 3 ≤ B)
    (cj : Clear Rw N₀ s a ∅ j) (ck : Clear Rw N₀ s a ∅ k)
    (w₁ : A + 2 * N₀ ≤ j + Rw) (w₂ : k + 2 * N₀ ≤ B + Rw) :
    ∑ t ∈ Ico j k, xT rm N₀ N₀ c s a t - ∑ R ∈ S, psiR c R * nR rm N₀ a R =
      ∑ t ∈ (Ico j k).filter (fun t ↦ t < j + δ ∨ k - δ ≤ t),
        ∑ p ∈ (finite_tpieces h t).toFinset, (platesOver a p : ℝ) *
          (psiBar (psiR c) rm N₀ p - ∑ R ∈ S.filter (fun R ↦ NearPc rm R p), psiR c R) := by
  -- the pieces and the large cells of the window
  obtain ⟨tp, htp⟩ : ∃ tp : ℤ → Finset (Piece 2), ∀ t, tp t = (finite_tpieces h t).toFinset :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨lg, hlg⟩ : ∃ lg : ℤ → Finset (Cell 2), ∀ t,
      lg t = (finite_largeAt (N₀ := N₀) h t).toFinset := ⟨_, fun _ ↦ rfl⟩
  have mtp : ∀ t p, p ∈ tp t ↔ p ∈ bad a ∧ ptime s p = t := by
    intro t p
    rw [htp]
    exact mem_toFinset_tpieces h t p
  have mlg : ∀ t u, u ∈ lg t ↔ tm s u = t ∧ N₀ < Groups.plaqs a u := by
    intro t u
    rw [hlg, Set.Finite.mem_toFinset]
    rfl
  have djp : (Ico j k : Set ℤ).PairwiseDisjoint tp := by
    intro t _ t' _ ne
    change Disjoint (tp t) (tp t')
    rw [disjoint_left]
    intro p hp hp'
    exact ne (((mtp _ _).1 hp).2.symm.trans ((mtp _ _).1 hp').2)
  have djl : (Ico j k : Set ℤ).PairwiseDisjoint lg := by
    intro t _ t' _ ne
    change Disjoint (lg t) (lg t')
    rw [disjoint_left]
    intro u hu hu'
    exact ne (((mlg _ _).1 hu).1.symm.trans ((mlg _ _).1 hu').1)
  have xt : ∀ t, xT rm N₀ N₀ c s a t =
      ∑ p ∈ tp t, (platesOver a p : ℝ) * psiBar (psiR c) rm N₀ p +
        ∑ u ∈ lg t, chi (psiR c) N₀ u (Groups.plaqs a u) := by
    intro t
    unfold xT
    rw [htp, hlg, finsum_mem_eq_finite_toFinset_sum _ (finite_tpieces h t),
      finsum_mem_eq_finite_toFinset_sum _ (finite_largeAt h t)]
  -- the plaquette part of `n_R`
  have inP : ∀ R ∈ S, ∀ p ∈ bad a, NearPc rm R p → p ∈ (Ico j k).biUnion tp := by
    intro R hR p hp ⟨u, hu, w, hw, g⟩
    have t := ptime_near (s := s) hu
    have x := tm_le_of_gap (s := s) g
    have y := tm_ge_of_gap (s := s) g
    have z := (hS R hR).2.2 w hw
    refine mem_biUnion.2 ⟨ptime s p, Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
    exact (mtp _ _).2 ⟨hp, rfl⟩
  have plaq : ∑ R ∈ S, psiR c R * (relPlaq rm R a).ncard =
      ∑ t ∈ Ico j k, ∑ p ∈ tp t,
        (platesOver a p : ℝ) * ∑ R ∈ S.filter (fun R ↦ NearPc rm R p), psiR c R := by
    rw [← sum_biUnion djp]
    have one : ∀ R ∈ S, psiR c R * (relPlaq rm R a).ncard =
        ∑ p ∈ (Ico j k).biUnion tp,
          if NearPc rm R p then psiR c R * platesOver a p else 0 := by
      intro R hR
      rw [relPlaq_eq_sum h R ((Ico j k).biUnion tp) (fun p hp ↦ by
          obtain ⟨t, -, hp⟩ := mem_biUnion.1 hp
          exact ((mtp _ _).1 hp).1) (inP R hR), Nat.cast_sum, mul_sum, sum_filter]
    rw [sum_congr rfl one, sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [mul_sum, sum_filter]
    exact sum_congr rfl fun R _ ↦ by split_ifs <;> ring
  -- the part of the large cells
  have reach : ∀ R : Finset (Cell 2), (∀ w ∈ R, A ≤ tm s w ∧ tm s w ≤ B) →
      relBig N₀ R (Groups.plaqs a) = ↑(((Ico j k).biUnion lg).biUnion fun u ↦
        (R.filter fun w ↦ (Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u)).image
          (Prod.mk u)) := by
    intro R hR
    ext ⟨u, w⟩
    rw [coe_biUnion]
    simp only [coe_image, coe_filter, Set.mem_iUnion, Set.mem_image,
      Set.mem_setOf_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hw, big, g⟩
      change w ∈ R at hw
      change N₀ < Groups.plaqs a u at big
      change (Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u) at g
      have z := hR w hw
      have lo : j ≤ tm s u := by
        by_contra q
        have := cj.disc_left big (not_le.1 q) g
        omega
      have hi : tm s u < k := by
        by_contra q
        have := ck.disc_right big (not_lt.1 q) g
        omega
      refine ⟨u, ?_, w, ⟨hw, g⟩, rfl, rfl⟩
      exact Finset.mem_coe.2 (mem_biUnion.2
        ⟨tm s u, Finset.mem_Ico.2 ⟨lo, hi⟩, (mlg _ _).2 ⟨rfl, big⟩⟩)
    · rintro ⟨v, hv, y, ⟨hy, g⟩, rfl, rfl⟩
      obtain ⟨t, -, hv⟩ := mem_biUnion.1 (Finset.mem_coe.1 hv)
      exact ⟨hy, ((mlg _ _).1 hv).2, g⟩
  have count : ∀ R : Finset (Cell 2), (∀ w ∈ R, A ≤ tm s w ∧ tm s w ≤ B) →
      (relBig N₀ R (Groups.plaqs a)).ncard = ∑ u ∈ (Ico j k).biUnion lg,
        (R.filter fun w ↦ (Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u)).card := by
    intro R hR
    rw [reach R hR, Set.ncard_coe_finset, card_biUnion]
    · exact sum_congr rfl fun u _ ↦ card_image_of_injective _ fun x y e ↦ (Prod.mk.inj e).2
    · intro u _ v _ ne
      change Disjoint (image _ _) (image _ _)
      rw [disjoint_left]
      intro q hq hq'
      obtain ⟨x, -, e⟩ := mem_image.1 hq
      obtain ⟨y, -, e'⟩ := mem_image.1 hq'
      exact ne ((Prod.mk.inj e).1.trans (Prod.mk.inj e').1.symm)
  have big : ∑ R ∈ S, psiR c R * (relBig N₀ R (Groups.plaqs a)).ncard =
      ∑ t ∈ Ico j k, ∑ u ∈ lg t, chi (psiR c) N₀ u (Groups.plaqs a u) := by
    rw [← sum_biUnion djl]
    have one : ∀ R ∈ S, psiR c R * (relBig N₀ R (Groups.plaqs a)).ncard =
        ∑ u ∈ (Ico j k).biUnion lg, psiR c R *
          (R.filter fun w ↦ (Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u)).card := by
      intro R hR
      rw [count R (hS R hR).2.2, Nat.cast_sum, mul_sum]
    rw [sum_congr rfl one, sum_comm]
    refine sum_congr rfl fun u hu ↦ ?_
    obtain ⟨t, ht, hu⟩ := mem_biUnion.1 hu
    obtain ⟨tu, large⟩ := (mlg _ _).1 hu
    rw [Finset.mem_Ico] at ht
    unfold chi
    have some : ∀ R : Finset (Cell 2), psiR c R *
        (R.filter fun w ↦ (Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u)).card ≠ 0 →
        ∃ w ∈ R, (Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u) := by
      intro R ne
      have pos : (R.filter fun w ↦
          (Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u)).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro e
        rw [e, card_empty, Nat.cast_zero, mul_zero] at ne
        exact ne rfl
      obtain ⟨w, hw⟩ := pos
      rw [mem_filter] at hw
      exact ⟨w, hw⟩
    rw [← sum_filter_ne_zero, ← sum_filter_ne_zero
      (s := nearSets (2 * Groups.plaqs a u) N₀ {u})]
    refine sum_congr (Finset.ext fun R ↦ ?_) fun _ _ ↦ rfl
    rw [mem_filter, mem_filter, mem_nearSets]
    constructor
    · rintro ⟨hR, ne⟩
      obtain ⟨w, hw, g⟩ := some R ne
      refine ⟨⟨(hS R hR).1, (hS R hR).2.1, u, mem_singleton_self u, w, hw, ?_⟩, ne⟩
      have le : Real.sqrt (Groups.plaqs a u) ≤ (Groups.plaqs a u : ℝ) := by
        have one : (1 : ℝ) ≤ Groups.plaqs a u := by
          exact_mod_cast (show 1 ≤ Groups.plaqs a u by omega)
        exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
      have : (Groups.gap u w : ℝ) ≤ ((2 * Groups.plaqs a u : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    · rintro ⟨⟨linked, card, -⟩, ne⟩
      obtain ⟨w, hw, g⟩ := some R ne
      have lo := cj.disc_right large (by omega) g
      have hi := ck.disc_left large (by omega) g
      have inside : ∀ y ∈ R, A ≤ tm s y ∧ tm s y ≤ B := by
        intro y hy
        have x := tm_le_of_linked (s := s) linked hw hy
        have z := tm_le_of_linked (s := s) linked hy hw
        omega
      refine ⟨full R linked card inside ?_, ne⟩
      have pos : 0 < (relBig N₀ R (Groups.plaqs a)).ncard := by
        refine (Set.ncard_pos (by rw [reach R inside]; exact finite_toSet _)).2 ⟨(u, w), ?_⟩
        exact ⟨hw, large, g⟩
      unfold nR
      omega
  -- the middle times
  have middle : ∀ t ∈ Ico j k, ¬(t < j + δ ∨ k - δ ≤ t) → ∀ p ∈ tp t,
      (platesOver a p : ℝ) * (psiBar (psiR c) rm N₀ p -
        ∑ R ∈ S.filter (fun R ↦ NearPc rm R p), psiR c R) = 0 := by
    intro t _ mid p hp
    obtain ⟨hb, e⟩ := (mtp _ _).1 hp
    rcases Nat.eq_zero_or_pos (platesOver a p) with z | pos
    · rw [z, Nat.cast_zero, zero_mul]
    suffices S.filter (fun R ↦ NearPc rm R p) = nearSets rm N₀ (pcells p) by
      rw [this]
      unfold psiBar
      rw [sub_self, mul_zero]
    ext R
    rw [mem_filter, mem_nearSets]
    constructor
    · rintro ⟨hR, u, hu, w, hw, g⟩
      exact ⟨(hS R hR).1, (hS R hR).2.1, u, mem_pcells.2 hu, w, hw, g⟩
    · rintro ⟨linked, card, u, hu, w, hw, g⟩
      rw [mem_pcells] at hu
      have t' := ptime_near (s := s) hu
      have x := tm_le_of_gap (s := s) g
      have y := tm_ge_of_gap (s := s) g
      have inside : ∀ v ∈ R, A ≤ tm s v ∧ tm s v ≤ B := by
        intro v hv
        have x' := tm_le_of_linked (s := s) linked hw hv
        have z' := tm_le_of_linked (s := s) linked hv hw
        omega
      refine ⟨full R linked card inside ?_, u, hu, w, hw, g⟩
      have one : 0 < (relPlaq rm R a).ncard := by
        unfold platesOver at pos
        obtain ⟨q, hq, e'⟩ := Set.nonempty_of_ncard_ne_zero pos.ne'
        subst e'
        exact (Set.ncard_pos (finite_relPlaq h.column rm R)).2 ⟨q, hq, hb, u, hu, w, hw, g⟩
      unfold nR
      omega
  have split : ∑ R ∈ S, psiR c R * nR rm N₀ a R =
      ∑ R ∈ S, psiR c R * (relPlaq rm R a).ncard +
        ∑ R ∈ S, psiR c R * (relBig N₀ R (Groups.plaqs a)).ncard := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun R _ ↦ ?_
    unfold nR
    push_cast
    ring
  rw [split, plaq, big, sum_congr rfl fun t _ ↦ xt t, sum_add_distrib,
    add_sub_add_right_eq_sub, ← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun t ht ↦ ?_
  rw [← sum_sub_distrib]
  split_ifs with ends
  · rw [htp]
    exact sum_congr rfl fun p _ ↦ by ring
  · exact sum_eq_zero fun p hp ↦ by rw [← mul_sub]; exact middle t ht ends p hp

/-- Two fields which agree near both ends of the window have the same difference between
x-parts and sets. -/
theorem sum_xT_sub_congr {σ' : ℤ → ℤ} {a' : Cell 2 → Col} (h : NearPath s σ a)
    (h' : NearPath s σ' a')
    (hS : ∀ R ∈ S, FootLinked R ∧ R.card ≤ N₀ ∧ ∀ w ∈ R, A ≤ tm s w ∧ tm s w ≤ B)
    (full : ∀ R : Finset (Cell 2), FootLinked R → R.card ≤ N₀ →
      (∀ w ∈ R, A ≤ tm s w ∧ tm s w ≤ B) → 0 < nR rm N₀ a R → R ∈ S)
    (full' : ∀ R : Finset (Cell 2), FootLinked R → R.card ≤ N₀ →
      (∀ w ∈ R, A ≤ tm s w ∧ tm s w ≤ B) → 0 < nR rm N₀ a' R → R ∈ S)
    (o₁ : j + 2 * rm + 4 ≤ A) (o₂ : B + 2 * rm + 4 ≤ k)
    (i₁ : A + 2 * rm + 2 * N₀ + 3 ≤ j + δ) (i₂ : k - δ + 2 * rm + 2 * N₀ + 3 ≤ B)
    (cj : Clear Rw N₀ s a ∅ j) (ck : Clear Rw N₀ s a ∅ k)
    (cj' : Clear Rw N₀ s a' ∅ j) (ck' : Clear Rw N₀ s a' ∅ k)
    (w₁ : A + 2 * N₀ ≤ j + Rw) (w₂ : k + 2 * N₀ ≤ B + Rw)
    (agree₁ : ∀ x, tm s x ≤ j + δ → a x = a' x)
    (agree₂ : ∀ x, k - δ ≤ tm s x → a x = a' x) :
    ∑ t ∈ Ico j k, xT rm N₀ N₀ c s a t - ∑ R ∈ S, psiR c R * nR rm N₀ a R =
      ∑ t ∈ Ico j k, xT rm N₀ N₀ c s a' t - ∑ R ∈ S, psiR c R * nR rm N₀ a' R := by
  rw [sum_xT_sub_eq h hS full o₁ o₂ i₁ i₂ cj ck w₁ w₂,
    sum_xT_sub_eq h' hS full' o₁ o₂ i₁ i₂ cj' ck' w₁ w₂]
  refine sum_congr rfl fun t ht ↦ ?_
  have ends := (mem_filter.1 ht).2
  have same : ∀ p : Piece 2, ptime s p = t → ∀ x ∈ cellsOf p, a x = a' x := by
    intro p e x hx
    have c := tm_cellsOf (s := s) hx
    rcases ends with low | high
    · exact agree₁ x (by omega)
    · exact agree₂ x (by omega)
  have set : (finite_tpieces h t).toFinset = (finite_tpieces h' t).toFinset := by
    ext p
    rw [mem_toFinset_tpieces h t p, mem_toFinset_tpieces h' t p]
    exact and_congr_left fun e ↦ bad_congr (same p e)
  rw [set]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [plates_congr (same p ((mem_toFinset_tpieces h' t p).1 hp).2)]

end ColdIsing.Stepped
