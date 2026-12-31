/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Grid

/-!
# Clusters of rare bad squares are small

Let every square be bad with probability at most `p`, independently for squares which are far from
each other. Start with a connected set `S` and add, again and again, bad squares which are near the
set. The result has at least `n` squares with probability at most
`(2k+1) ^ (4n) * p ^ ((n - |S|) / (2r+1)²)`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace ProximityRoutesKPZ
namespace Grid

/-- A set of squares contains a fair proportion of squares which are far from each other. -/
lemma exists_separated (r : ℕ) (T : Finset (ℤ × ℤ)) :
    ∃ T' ⊆ T, (T' : Set (ℤ × ℤ)).Pairwise (fun a b => ¬ Near r a b) ∧
      T.card ≤ T'.card * (2 * r + 1) ^ 2 := by
  classical
  induction T using Finset.strongInduction with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    have hsub : T \ box r a ⊂ T := by
      refine Finset.sdiff_subset.ssubset_of_ne fun h => ?_
      have : a ∈ T \ box r a := h.symm ▸ ha
      exact (Finset.mem_sdiff.1 this).2 (mem_box.2 (near_refl r a))
    obtain ⟨T', h1, h2, h3⟩ := ih _ hsub
    have haT' : a ∉ T' := fun h => (Finset.mem_sdiff.1 (h1 h)).2 (mem_box.2 (near_refl r a))
    refine ⟨insert a T', Finset.insert_subset ha (h1.trans Finset.sdiff_subset), ?_, ?_⟩
    · rw [Finset.coe_insert, Set.pairwise_insert]
      refine ⟨h2, fun b hb _ => ?_⟩
      have hfar : ¬ Near r a b := fun h => (Finset.mem_sdiff.1 (h1 hb)).2 (mem_box.2 h)
      exact ⟨hfar, fun h => hfar h.symm⟩
    · rw [Finset.card_insert_of_notMem haT', add_one_mul]
      have h4 : (T ∩ box r a).card ≤ (2 * r + 1) ^ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (card_box r a).le
      have h5 := Finset.card_sdiff_add_card_inter T (box r a)
      omega

/-- The squares reached from `S` through near bad squares. -/
inductive Cluster (k : ℕ) (S : Finset (ℤ × ℤ)) (B : Set (ℤ × ℤ)) : ℤ × ℤ → Prop
  | base {q : ℤ × ℤ} : q ∈ S → Cluster k S B q
  | step {u w : ℤ × ℤ} : Cluster k S B u → w ∈ B → Near k u w → Cluster k S B w

/-- A large cluster contains grown sets of every size. -/
lemma exists_grown_of_le {k : ℕ} {S : Finset (ℤ × ℤ)} {B : Set (ℤ × ℤ)} {root : ℤ × ℤ}
    (hS : Grown k root S) {n : ℕ} (hn : S.card ≤ n)
    (hbig : (n : ℕ∞) ≤ {q | Cluster k S B q}.encard) :
    ∃ W : Finset (ℤ × ℤ), Grown k root W ∧ W.card = n ∧ S ⊆ W ∧ ∀ q ∈ W, q ∉ S → q ∈ B := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨S, hS, rfl, Finset.Subset.refl _, fun q hq h => (h hq).elim⟩
  | succ n hn ih =>
    obtain ⟨W, hW, hcard, hSW, hB⟩ := ih (le_trans (by exact_mod_cast Nat.le_succ n) hbig)
    have hex : ∃ u ∈ W, ∃ w, w ∉ W ∧ w ∈ B ∧ Near k u w := by
      by_contra hcon
      push Not at hcon
      have hall : ∀ q, Cluster k S B q → q ∈ W := by
        intro q hq
        induction hq with
        | base h => exact hSW h
        | @step u w _ hwB huw ih =>
          by_contra hwW
          exact hcon u ih w hwW hwB huw
      have : {q | Cluster k S B q}.encard ≤ (W.card : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard]
        exact Set.encard_le_encard hall
      have h := hbig.trans this
      rw [hcard] at h
      exact absurd (by exact_mod_cast h : n + 1 ≤ n) (by omega)
    obtain ⟨u, hu, w, hwW, hwB, huw⟩ := hex
    refine ⟨insert w W, hW.add hu hwW huw, ?_, hSW.trans (Finset.subset_insert _ _),
      fun q hq hqS => ?_⟩
    · rw [Finset.card_insert_of_notMem hwW, hcard]
    · rcases Finset.mem_insert.1 hq with rfl | hq
      · exact hwB
      · exact hB q hq hqS

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Clusters of rare bad squares are small.** -/
theorem measure_le_cluster {k r : ℕ} {S : Finset (ℤ × ℤ)} {root : ℤ × ℤ} (hS : Grown k root S)
    (bad : ℤ × ℤ → Set Ω) (p : ℝ≥0∞) (hp : p ≤ 1)
    (hind : ∀ T : Finset (ℤ × ℤ), (T : Set (ℤ × ℤ)).Pairwise (fun a b => ¬ Near r a b) →
      P (⋂ q ∈ T, bad q) ≤ p ^ T.card)
    {n : ℕ} (hn : S.card ≤ n) :
    P {a | (n : ℕ∞) ≤ {q | Cluster k S {q | a ∈ bad q} q}.encard}
      ≤ (2 * k + 1) ^ (4 * n) * p ^ ((n - S.card) / (2 * r + 1) ^ 2) := by
  classical
  obtain ⟨F, hF, hmem, hFcard⟩ := exists_finset_grown k n root
  have hsub : {a | (n : ℕ∞) ≤ {q | Cluster k S {q | a ∈ bad q} q}.encard}
      ⊆ ⋃ W ∈ F, ⋂ q ∈ W \ S, bad q := by
    intro a ha
    obtain ⟨W, hW, hc, _, hB⟩ := exists_grown_of_le hS hn ha
    refine mem_iUnion₂.2 ⟨W, hmem W hW hc, mem_iInter₂.2 fun q hq => ?_⟩
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hq
    exact hB q h1 h2
  have hterm : ∀ W ∈ F, P (⋂ q ∈ W \ S, bad q) ≤ p ^ ((n - S.card) / (2 * r + 1) ^ 2) := by
    intro W hW
    obtain ⟨T, hT, hsep, hcard⟩ := exists_separated r (W \ S)
    refine (measure_mono (biInter_subset_biInter_left (Finset.coe_subset.2 hT))).trans
      ((hind T hsep).trans (pow_le_pow_of_le_one zero_le hp ?_))
    refine Nat.div_le_of_le_mul ?_
    have h1 : n - S.card ≤ (W \ S).card := hFcard W hW ▸ Finset.le_card_sdiff S W
    rw [mul_comm]
    exact h1.trans hcard
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_left ?_ _
  exact_mod_cast hF

end Grid
end ProximityRoutesKPZ
