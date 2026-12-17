import GroupApproximation.DeepDeadEnds.Lamps
import GroupApproximation.DeepDeadEnds.Metric

/-!
# Our group satisfies the hypothesis of the criterion

Let `T` be a finite generating set of the free group `F`, and let `N` be its word length. For a
finite set `D` of lamps and a number `R` take the level

`Y = {(A, w) : A ⊆ D, N w = R}`,

and let `x` be the common pattern of all sets `A` together with one lamp at `pt Y (A, w)`. The
numbers `N (pt Y (A, w))` agree up to a constant that depends on `T` only, and by `exists_far_bound`
each set of lamps with the pattern `x` has a lamp at least as far away, up to such a constant.
-/

namespace DeadEnds

/-- The lamps in any subset of `D` can be traded for one far lamp. -/
theorem exists_far_lamps {T : Set F} (hfin : T.Finite) (hT : Subgroup.closure T = ⊤) :
    ∃ K : ℕ, ∀ (D : Finset F) (R : ℕ), ∃ (x : Pattern) (p : Finset F → F → F),
      ∀ A ⊆ D, ∀ w, wordLength T w = R →
        act (p A w) lamp * ∏ h ∈ A, act h lamp = x ∧
        wordLength T w + wordLength T (w⁻¹ * p A w) ≤ wordLength T (p A w) + K ∧
        ∀ B : Finset F, ∏ h ∈ B, act h lamp = x →
          ∃ h ∈ B, wordLength T (p A w) ≤ wordLength T h + K := by
  obtain ⟨C, μ, hG⟩ := exists_isGauge hfin hT
  obtain ⟨K, hK⟩ := exists_far_bound hG
  refine ⟨K + 16 * (C * μ) + 3 * C, fun D R => ?_⟩
  obtain ⟨W, hW⟩ := (finite_wordLength_le hfin hT R).exists_finset
  obtain ⟨w₀, hw₀⟩ := exists_wordLength_eq hfin hT R
  obtain ⟨Y, hY⟩ : ∃ Y : Level, ∀ i : Idx, i ∈ Y ↔ i.1 ⊆ D ∧ wordLength T i.2 = R := by
    refine ⟨(D.powerset ×ˢ W).filter fun i => wordLength T i.2 = R, fun i => ?_⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, hW]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩
  have h₀ : ((∅, w₀) : Idx) ∈ Y := (hY _).2 ⟨Finset.empty_subset D, hw₀⟩
  obtain ⟨n, hn⟩ : ∃ n, n = wordLength T (FreeGroup.mk (bs (len Y))) := ⟨_, rfl⟩
  have hbal : ∀ i ∈ Y, R + n ≤ wordLength T (pt Y i) + 12 * (C * μ) ∧
      wordLength T (pt Y i) ≤ R + n + 4 * (C * μ) + 3 * C := by
    intro i hi
    have h1 := hG.balance hi
    rwa [((hY i).1 hi).2, ← hn] at h1
  refine ⟨act (pt Y (∅, w₀)) lamp, fun A w => pt Y (A, w), fun A hA w hw => ?_⟩
  have hi : ((A, w) : Idx) ∈ Y := (hY _).2 ⟨hA, hw⟩
  refine ⟨?_, ?_, fun B hB => ?_⟩
  · have h1 : act (pt Y (A, w)) lamp * ∏ h ∈ A, act h lamp =
        act (pt Y (∅, w₀)) lamp * ∏ h ∈ (∅ : Finset F), act h lamp := relation hi h₀
    rw [Finset.prod_empty, mul_one] at h1
    exact h1
  · have h1 : wordLength T w + wordLength T (w⁻¹ * pt Y (A, w)) ≤
        wordLength T (pt Y (A, w)) + 2 * (C * μ) := hG.split (gp_pt Y (A, w))
    change wordLength T w + wordLength T (w⁻¹ * pt Y (A, w)) ≤
      wordLength T (pt Y (A, w)) + (K + 16 * (C * μ) + 3 * C)
    omega
  · obtain ⟨c, hgood, hone, hsupp⟩ := exists_conf Y
    have h1 : ∑ h ∈ B, c h = 1 := by
      have h2 := prod_lamp B ⟨c, hgood⟩
      rw [hB, act_lamp_apply] at h2
      have h3 : c (pt Y (∅, w₀)) + val c 1 (∅ : Finset F) = 1 := hone _ h₀
      have h4 : val c 1 (∅ : Finset F) = 0 := Finset.sum_empty
      rw [h4, add_zero] at h3
      exact (Multiplicative.ofAdd.injective h2).symm.trans h3
    have h5 : ∑ h ∈ B, c h ≠ 0 := by
      rw [h1]
      exact one_ne_zero
    obtain ⟨h, hh, hch⟩ := Finset.exists_ne_zero_of_sum_ne_zero h5
    have h6 : ∀ k ∈ Y, R + n - 12 * (C * μ) ≤ wordLength T (pt Y k) := by
      intro k hk
      have h7 := (hbal k hk).1
      omega
    have h7 := hK Y c _ hsupp h6 h hch
    have h8 := (hbal _ hi).2
    refine ⟨h, hh, ?_⟩
    change wordLength T (pt Y (A, w)) ≤ wordLength T h + (K + 16 * (C * μ) + 3 * C)
    omega

end DeadEnds
