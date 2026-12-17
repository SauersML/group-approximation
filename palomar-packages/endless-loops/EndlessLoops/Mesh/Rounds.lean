import EndlessLoops.Mesh.LineStatements
import ElboimSly.Foundations.Interchange.RingTimes
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# On a fine mesh every round contains at most one ring

In a good configuration of clocks (`ElboimSly.Good`) every edge has finitely many rings, and two
different edges never ring at the same time. A cube has finitely many edges, so all the rings on them
happen at finitely many times of the circle. Two times of the same round have distance at most
`β / (k+1)`. As soon as this is smaller than all distances between different ring times, two rings in
the same round happen at the same time, and so on the same edge.

That an edge has finitely many rings is `ElboimSly.Interchange.ringSet_finite` of Armstrong and
Bou-Rabee.
-/

namespace EndlessLoops

open MeasureTheory Filter OAI.Heisenberg

/-- Two times of the same round have distance at most the length of a round. -/
lemma dist_le_of_mem_round {β : ℝ} {k j : ℕ} {θ θ' : AddCircle β} (hθ : θ ∈ round β k j)
    (hθ' : θ' ∈ round β k j) : dist θ θ' ≤ β / (k + 1) := by
  obtain ⟨t, ht, rfl⟩ := hθ
  obtain ⟨s, hs, rfl⟩ := hθ'
  have hlen : ((j : ℝ) + 1) * β / (k + 1) = j * β / (k + 1) + β / (k + 1) := by ring
  rw [Set.mem_Ioc, hlen] at ht hs
  have hts : |t - s| ≤ β / (k + 1) :=
    abs_le.2 ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  change dist (t : AddCircle β) (s : AddCircle β) ≤ β / (k + 1)
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples β) (m := t - s)).trans hts

/-- A round gets shorter than the distance between two different times. -/
lemma eventually_round_lt_dist {β : ℝ} {θ θ' : AddCircle β} (h : θ ≠ θ') :
    ∀ᶠ k : ℕ in atTop, β / (k + 1) < dist θ θ' := by
  have hδ : 0 < dist θ θ' := dist_pos.2 h
  obtain ⟨N, hN⟩ := exists_nat_gt (β / dist θ θ')
  filter_upwards [eventually_ge_atTop N] with k hk
  have hNk : (N : ℝ) ≤ k + 1 := by
    have : N ≤ k + 1 := by omega
    exact_mod_cast this
  rw [div_lt_iff₀ (by positivity)]
  calc β < N * dist θ θ' := (div_lt_iff₀ hδ).1 hN
    _ ≤ (k + 1) * dist θ θ' := mul_le_mul_of_nonneg_right hNk hδ.le
    _ = dist θ θ' * (k + 1) := mul_comm _ _

/-- **On a fine mesh every round contains at most one ring on edges of the cube.** -/
theorem oneRingPerRound (d : ℕ) : OneRingPerRound d := by
  intro β _ ν hν n
  have hfin : (⋃ e : DirEdge d n, ElboimSly.ringSet ν (gridEdge e)).Finite :=
    Set.finite_iUnion fun e => ElboimSly.Interchange.ringSet_finite hν (gridEdge e)
  have hfine : ∀ᶠ k : ℕ in atTop,
      ∀ θ ∈ ⋃ e : DirEdge d n, ElboimSly.ringSet ν (gridEdge e),
        ∀ θ' ∈ ⋃ e : DirEdge d n, ElboimSly.ringSet ν (gridEdge e),
          θ ≠ θ' → β / (k + 1) < dist θ θ' := by
    refine (eventually_all_finite hfin).2 fun θ _ => (eventually_all_finite hfin).2 fun θ' _ => ?_
    by_cases h : θ = θ'
    · exact Eventually.of_forall fun _ hne => absurd h hne
    · exact (eventually_round_lt_dist h).mono fun _ hk _ => hk
  filter_upwards [hfine] with k hk
  intro j _ e f θ hθ θ' hθ' he hf
  have hsame : θ = θ' := by
    by_contra hne
    exact absurd (dist_le_of_mem_round hθ hθ') (not_le.2
      (hk θ (Set.mem_iUnion.2 ⟨e, he⟩) θ' (Set.mem_iUnion.2 ⟨f, hf⟩) hne))
  refine ⟨hsame, ?_⟩
  by_contra hne
  rw [← hsame] at hf
  exact Set.disjoint_left.1 (hν.2.2.1.2 _ _ hne) he hf

end EndlessLoops
