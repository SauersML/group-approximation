/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.General.Rule

/-!
# Window rules follow growth at local minima, on rings
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology Finset Matrix

namespace FiniteRangeExclusion.Growth.Window

open Rings (diff pick words)
open Sign (Bdd Factor J)

/-- The squeeze for a mixture, for a balanced perturbation. -/
theorem squeeze_of_balanced {m : ℕ} {V : Matrix (Steps m) (Steps m) ℝ} (hV : Balanced V) :
    ∃ C k₁ : ℝ, 0 < C ∧ 0 < k₁ ∧ ∀ (N : ℕ) [NeZero N], m + 1 < N → 2 < N → ∀ k : ℝ,
      0 ≤ k → k ≤ k₁ → ∀ (l : List ((RingHeight N → ℝ) × ℝ)) (G : RingHeight N → ℝ), Tests l G →
        J (fun _ ↦ 1) front (grow N + (1 - k + C * k) • total N (strong m - 1)) l G ≤
            J (fun _ ↦ 1) front ((1 - k) • (grow N + total N (strong m - 1)) +
              k • (grow N + total N V)) l G ∧
          J (fun _ ↦ 1) front ((1 - k) • (grow N + total N (strong m - 1)) +
              k • (grow N + total N V)) l G ≤
            J (fun _ ↦ 1) front (grow N + (1 - k - C * k) • total N (strong m - 1)) l G := by
  obtain ⟨C, k₀, hC, hk₀, h2⟩ := squeezed_holds m V hV
  have h3 : 0 < 1 + k₀ := by linarith
  have h4 : 0 < 1 + C := by linarith
  refine ⟨C, min (k₀ / (1 + k₀)) (1 / (1 + C)), hC,
    lt_min (div_pos hk₀ h3) (div_pos zero_lt_one h4), ?_⟩
  intro N _ hN hN' k hk hk' l G hl
  have h5 : k * (1 + k₀) ≤ k₀ := (le_div_iff₀ h3).1 (hk'.trans (min_le_left _ _))
  have h6 : k * (1 + C) ≤ 1 := (le_div_iff₀ h4).1 (hk'.trans (min_le_right _ _))
  have h7 := h2 N hN hN' (1 - k) k (by rw [abs_of_nonneg hk]; linarith)
    (by rw [abs_of_nonneg hk]; linarith) l G hl
  have e1 : (1 - k) • (grow N + total N (strong m - 1)) +
      k • (grow N + total N V) = perturbed N V (1 - k) k := by
    rw [perturbed]
    module
  have e2 : ∀ M : ℝ, perturbed N V M 0 = grow N + M • total N (strong m - 1) := fun M ↦ by
    rw [perturbed, zero_smul, add_zero]
  rw [e2, e2, abs_of_nonneg hk] at h7
  rw [e1]
  exact h7

/-- **A window rule and growth with strong moves are comparable**, uniformly in the size of the
ring. -/
theorem comparable_rule {μ m : ℕ} (W : WindowRule μ m) :
    ∃ (N₀ : ℕ) (ε C C' k₁ : ℝ), 0 < ε ∧ 0 < C ∧ 0 < C' ∧ 0 < k₁ ∧
      ∀ (N : ℕ) [NeZero N], N₀ < N →
        Rings.IsAdjoint (fun _ ↦ 1) (strongRule N m) (strongBack N m) 0 ∧
        Rings.IsAdjoint (fun _ ↦ 1) (windowRings N W.K) (windowRings N W.Kᵀ) 0 ∧
        (∀ G : RingHeight N → ℂ, (Summable fun h ↦ ‖G h‖ ^ 2) →
          ε * raiseEnergy N G ≤ 1 / 2 * ∑' e : RingHeight N × RingHeight N,
              (strongRule N m).kernel e.1 e.2 * ‖G e.2 - G e.1‖ ^ 2 ∧
            ε * raiseEnergy N G ≤ 1 / 2 * ∑' e : RingHeight N × RingHeight N,
              (windowRings N W.K).kernel e.1 e.2 * ‖G e.2 - G e.1‖ ^ 2 ∧
            ‖∑' h, inner ℂ (G h)
                (∑ j, ((windowRings N W.K).rate j : ℂ) * (G ((windowRings N W.K).move j h) - G h) -
                  ∑ i, ((strongRule N m).rate i : ℂ) * (G ((strongRule N m).move i h) - G h))‖ ≤
              C * raiseEnergy N G) ∧
        ∀ k : ℝ, 0 ≤ k → k ≤ k₁ → ∀ (l : List ((RingHeight N → ℝ) × ℝ)) (G : RingHeight N → ℝ),
          Tests l G →
            J (fun _ ↦ 1) front (grow N + (1 - k + C' * k) • total N (strong m - 1)) l G ≤
                J (fun _ ↦ 1) front ((strongRule N m).blend (windowRings N W.K) k).gen l G ∧
              J (fun _ ↦ 1) front ((strongRule N m).blend (windowRings N W.K) k).gen l G ≤
                J (fun _ ↦ 1) front (grow N + (1 - k - C' * k) • total N (strong m - 1)) l G := by
  have hV : Balanced W.V := W.balanced
  obtain ⟨C', k₁, hC', hk₁, h2⟩ := squeeze_of_balanced hV
  obtain ⟨n, ε, hε, h3⟩ := W.energy
  obtain ⟨n', ε', hε', h4⟩ := strong_energy
  obtain ⟨C, hC, h5⟩ := changed_holds m (W.V - (strong m - 1))
    (hV.sub (balanced_strong_sub_one m))
  refine ⟨W.N₀ + m + 2 + n + n', min ε ε', C * (2 * m) + 1, C', k₁, lt_min hε hε', by positivity,
    hC', hk₁, ?_⟩
  intro N _ hN
  have hN1 : m + 1 < N := by omega
  have hN2 : 2 < N := by omega
  have hN3 : W.N₀ < N := by omega
  have g1 := gen_strongRule (N := N) hN1 hN2
  have g2 := W.gen N hN3
  refine ⟨isAdjoint_strongRule hN1 hN2, W.isAdjoint hN3, fun G hG ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (raiseEnergy_nonneg G)).trans
      (h4 m N hN1 (by omega) G hG)
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (raiseEnergy_nonneg G)).trans
      (h3 N (by omega) G hG)
  · have hAB : (windowRings N W.K).gen - (strongRule N m).gen =
        total N (W.V - (strong m - 1)) := by
      rw [g1, g2, total_sub W.V (strong m - 1)]
      abel
    have h6 := h5 N hN1 G hG
    rw [sum_flips hN1 hN2 hG] at h6
    have e1 : ∀ h, inner ℂ (G h)
        (∑ j, ((windowRings N W.K).rate j : ℂ) * (G ((windowRings N W.K).move j h) - G h) -
          ∑ i, ((strongRule N m).rate i : ℂ) * (G ((strongRule N m).move i h) - G h)) =
        (starRingEnd ℂ) (G h) *
          ∑ x : ZMod N, ∑ s, ((W.V - (strong m - 1)) (stepsAt m x h) s : ℂ) *
            G (insertPath x s h) := by
      intro h
      rw [sub_eq_total hAB]
      exact (RCLike.inner_apply _ _).trans (mul_comm _ _)
    rw [tsum_congr e1]
    have h7 := raiseEnergy_nonneg G
    calc _ ≤ C * (2 * m * raiseEnergy N G) := h6
      _ ≤ (C * (2 * m) + 1) * raiseEnergy N G := by linarith
  · intro k hk hk' l G hl
    have h6 := h2 N hN1 hN2 k hk hk' l G hl
    rw [Rings.blend_gen, g1, g2]
    exact h6

set_option maxHeartbeats 1000000 in
-- a long application with many implicit functions
/-- **If window moves do not matter in the limit, the window rule follows growth.**  The
hypotheses are those of `exclusion_follows_growth`. -/
theorem rule_follows_growth {μ m : ℕ} (W : WindowRule μ m) :
    ∃ N₀ : ℕ, ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {size : ι → ℕ} [∀ i, NeZero (size i)]
      {n : ℕ} {c : ι → ℝ} {M : ℝ} {H H' : ∀ i, RingHeight (size i) → ℝ} {t : ι → ℝ}
      {L : ∀ i, List ((RingHeight (size i) → ℝ) × (RingHeight (size i) → ℝ) × ℝ)}
      {G G' : ∀ i, RingHeight (size i) → ℝ},
      (∀ i, N₀ < size i) → (∀ i, 0 ≤ c i) → (∀ i, (L i).length = n) →
      (∀ i, ∀ e ∈ (H i, H' i, t i) :: L i, (Climbs e.1 ∧ Climbs e.2.1) ∧ 0 ≤ e.2.2) →
      (∀ i, Climbs (G i) ∧ Climbs (G' i)) →
      (∀ i, (Summable fun h ↦ G i h - front h) ∧ Summable fun h ↦ G' i h - front h) →
      (∀ i, (Summable fun h ↦ (H i - H' i) h ^ 2) ∧ Summable fun h ↦ (G i - G' i) h ^ 2) →
      (∀ᶠ i in l, c i * (√(∑' h, (H i - H' i) h ^ 2) * √(∑' h, (G i - G' i) h ^ 2)) ≤ M) →
      (∀ M' : ℝ, 0 ≤ M' → ∀ w ∈ words (n + 1),
        Tendsto (fun i ↦ c i *
          (J (fun _ ↦ 1) front (grow (size i)) (pick w ((H i, H' i, t i) :: L i)) (G i) -
            J (fun _ ↦ 1) front (grow (size i) + M' • total (size i) (meanMat m - 1))
              (pick w ((H i, H' i, t i) :: L i)) (G i))) l (𝓝 0) ∧
        Tendsto (fun i ↦ c i *
          (J (fun _ ↦ 1) front (grow (size i)) (pick w ((H i, H' i, t i) :: L i)) (G' i) -
            J (fun _ ↦ 1) front (grow (size i) + M' • total (size i) (meanMat m - 1))
              (pick w ((H i, H' i, t i) :: L i)) (G' i))) l (𝓝 0)) →
      Tendsto (fun i ↦
        c i * ∑' h, Sign.chain (windowRings (size i) W.K).gen
            (diff ((H i, H' i, t i) :: L i)) (G i - G' i) h -
          c i * ∑' h, Sign.chain (grow (size i)) (diff ((H i, H' i, t i) :: L i)) (G i - G' i) h)
        l (𝓝 0) := by
  obtain ⟨N₀, ε, C, C', k₁, hε, hC, hC', hk₁, hcomp⟩ := comparable_rule W
  refine ⟨max N₀ (m + 2), ?_⟩
  intro ι l _ size _ n c M H H' t L G G' hsize' hc hn hL hG hGa hsq hM hwindow
  have hsize : ∀ i, m + 2 < size i := fun i ↦ (le_max_right _ _).trans_lt (hsize' i)
  have hN : ∀ i, m + 1 < size i := fun i ↦ Nat.lt_of_succ_lt (hsize i)
  have hN' : ∀ i, 2 < size i := fun i ↦ (Nat.le_add_left 2 m).trans_lt (hsize i)
  have h := fun i ↦ hcomp (size i) ((le_max_left _ _).trans_lt (hsize' i))
  have hgen : ∀ i, (exclusionRings (size i) (Finsupp.single 1 1)).gen = grow (size i) := fun i ↦
    gen_exclusion_single (hN' i)
  -- the squeeze for small `k`
  have hk₂ : 0 < min k₁ (1 / (1 + C')) := lt_min hk₁ (one_div_pos.2 (by linarith))
  have hrates : ∀ k ∈ Set.Icc (0 : ℝ) (min k₁ (1 / (1 + C'))),
      k ≤ k₁ ∧ 0 ≤ 1 - k - C' * k ∧ 0 ≤ 1 - k + C' * k := by
    intro k hk
    have h1 : k * (1 + C') ≤ 1 :=
      (le_div_iff₀ (by linarith)).1 (hk.2.trans (min_le_right _ _))
    have h2 : 0 ≤ C' * k := mul_nonneg hC'.le hk.1
    exact ⟨hk.2.trans (min_le_left _ _), by linarith, by linarith⟩
  have key : ∀ (F : ∀ i, RingHeight (size i) → ℝ) (w : List Bool),
      (∀ i, Tests (pick w ((H i, H' i, t i) :: L i)) (F i)) →
      (∀ M' : ℝ, 0 ≤ M' → Tendsto (fun i ↦ c i *
        (J (fun _ ↦ 1) front (grow (size i)) (pick w ((H i, H' i, t i) :: L i)) (F i) -
          J (fun _ ↦ 1) front (grow (size i) + M' • total (size i) (meanMat m - 1))
            (pick w ((H i, H' i, t i) :: L i)) (F i))) l (𝓝 0)) →
      ∀ k ∈ Set.Icc (0 : ℝ) (min k₁ (1 / (1 + C'))), Tendsto (fun i ↦ c i *
        (J (fun _ ↦ 1) front (exclusionRings (size i) (Finsupp.single 1 1)).gen
            (pick w ((H i, H' i, t i) :: L i)) (F i) -
          J (fun _ ↦ 1) front ((strongRule (size i) m).blend
            (windowRings (size i) W.K) k).gen
            (pick w ((H i, H' i, t i) :: L i)) (F i))) l (𝓝 0) := by
    intro F w hF hz k hk
    obtain ⟨h1, h2, h3⟩ := hrates k hk
    have hb := fun i ↦ (h i).2.2.2 k hk.1 h1 _ _ (hF i)
    simp only [hgen]
    refine squeeze_zero (fun i ↦ ?_) (fun i ↦ ?_) (hz _ h3)
    · exact mul_nonneg (hc i)
        (sub_nonneg.2 ((hb i).2.trans (strong_between (hN i) (hN' i) h2 (hF i)).2))
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_left
        ((strong_between (hN i) (hN' i) h3 (hF i)).1.trans (hb i).1) _) (hc i)
  have hmain := Rings.tendsto_sub_of_small_tests (l := l)
    (A := fun i ↦ strongRule (size i) m) (A' := fun i ↦ strongBack (size i) m)
    (B := fun i ↦ windowRings (size i) W.K)
    (B' := fun i ↦ windowRings (size i) W.Kᵀ)
    (R := fun i ↦ exclusionRings (size i) (Finsupp.single 1 1))
    (R' := fun i ↦ exclusionBack (size i) (Finsupp.single 1 1))
    (D := fun i ↦ raiseEnergy (size i)) (M := M)
    (a := fun i ↦ (front : RingHeight (size i) → ℝ)) (n := n) (H := H) (H' := H') (t := t)
    (L := L) (G := G) (G' := G') (c := c)
    (fun i ↦ (h i).1) (fun i ↦ (h i).2.1)
    (fun i ↦ isAdjoint_exclusion (r := 1) (q := Finsupp.single 1 1) (hN' i)
      fun _ h1 ↦ natAbs_le_of_single h1 le_rfl)
    (fun i ↦ strongRule_nonneg) (fun i ↦ windowRings_nonneg_of W.nonneg)
    (fun i ↦ exclusionRings_nonneg single_nonneg) hε hC
    (fun i F hF ↦ ((h i).2.2.1 F hF).1) (fun i F hF ↦ ((h i).2.2.1 F hF).2.1)
    (fun i F hF ↦ ((h i).2.2.1 F hF).2.2) (fun i k ↦ summable_blend_rule (N := size i) (m := m) W.K k)
    (fun i ↦ summable_gen_front (exclusionRings (size i) (Finsupp.single 1 1)) (c := 2)
      fun e g ↦ (abs_jumpPath_sub_le e.1 e.2.1 g 0).trans (by omega)) hn
    (fun i ↦ (hL i _ List.mem_cons_self).2)
    (fun i e he ↦ ⟨(hL i e (List.mem_cons_of_mem _ he)).2,
      (hL i e (List.mem_cons_of_mem _ he)).1.1.abs_sub_le
        (hL i e (List.mem_cons_of_mem _ he)).1.2⟩)
    (fun i e he ↦ ⟨(hL i e he).1.1.factor, (hL i e he).1.2.factor⟩)
    (fun i ↦ (hG i).1.bdd) (fun i ↦ (hG i).2.bdd)
    (fun i ↦ by simpa only [one_mul] using (hGa i).1)
    (fun i ↦ by simpa only [one_mul] using (hGa i).2)
    (fun i ↦ (hsq i).1) (fun i ↦ (hsq i).2)
    (hM.mono fun i h1 ↦ by rwa [abs_of_nonneg (hc i)]) hk₂
    (fun k hk w hw ↦ key G w (fun i ↦ tests_pick (hL i) (hG i).1 (hGa i).1 w)
      (fun M' hM' ↦ (hwindow M' hM' w hw).1) k hk)
    (fun k hk w hw ↦ key G' w (fun i ↦ tests_pick (hL i) (hG i).2 (hGa i).2 w)
      (fun M' hM' ↦ (hwindow M' hM' w hw).2) k hk)
    1 ⟨zero_le_one, le_rfl⟩
  -- for `k = 1` the mixture is the exclusion process
  have e : ∀ i, ((strongRule (size i) m).blend
      (windowRings (size i) W.K) 1).gen =
        (windowRings (size i) W.K).gen := fun i ↦ by
    rw [Rings.blend_gen, sub_self, zero_smul, zero_add, one_smul]
  simpa only [e, hgen] using hmain

end FiniteRangeExclusion.Growth.Window
