/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Loops.Chains
public import FiniteRangeExclusion.Growth.Loops.Tests
public import FiniteRangeExclusion.Growth.Window.Energy
public import FiniteRangeExclusion.Growth.Window.Rules

/-!
# The energies of the two rules

`comparable_holds`: see `Statement.comparable`.

* Raising a local minimum and lowering a local maximum are inverse to each other, so both have the same
  sum of squared differences (`tsum_back`), and the sum over all flips in all windows is `2 m` times the sum
  over all local minima (`sum_flips`).
* If the symmetrised jump law is irreducible, each local minimum is raised by a chain of moves of the exclusion
  process.  So the energy of this process is at least a constant times the sum over all local minima
  (`exclusion_energy`).  With the law that is `1` at `1` this holds for growth itself, and the strong moves
  only add to the energy.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Growth.Window

open Sign (J)

variable {N m r : ℕ}

theorem norm_sub_sq_le (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

variable [NeZero N]

/-! ### Raising and lowering -/

/-- The jump from `i` to `i + v` if it is possible, otherwise the jump back. -/
noncomputable def turnAt (i : ZMod N) (v : ℤ) (h : RingHeight N) : RingHeight N :=
  if Allowed i v h then jumpPath i v h else jumpPath (i + (v : ZMod N)) (-v) h

/-- After a jump back, the jump is possible. -/
theorem allowed_of_back (hr : r + 1 < N) {i : ZMod N} {v : ℤ} (hv : v.natAbs ≤ r) {h : RingHeight N}
    (e : Allowed (i + (v : ZMod N)) (-v) h) :
    Allowed i v (jumpPath (i + (v : ZMod N)) (-v) h) ∧
      jumpPath i v (jumpPath (i + (v : ZMod N)) (-v) h) = h := by
  have h1 := allowed_jumpPath hr (by rwa [Int.natAbs_neg]) e
  rw [add_cast_neg, neg_neg] at h1
  exact h1

theorem turnAt_involutive (hr : r + 1 < N) (i : ZMod N) {v : ℤ} (hv : v.natAbs ≤ r) :
    Function.Involutive (turnAt i v) := by
  intro h
  by_cases e : Allowed i v h
  · obtain ⟨h1, h2⟩ := allowed_jumpPath hr hv e
    have h3 : ¬ Allowed i v (jumpPath i v h) := fun h4 ↦ not_allowed_back h4 h1
    have h4 : turnAt i v h = jumpPath i v h := if_pos e
    rw [h4]
    exact (if_neg h3).trans h2
  · have h4 : turnAt i v h = jumpPath (i + (v : ZMod N)) (-v) h := if_neg e
    by_cases e' : Allowed (i + (v : ZMod N)) (-v) h
    · obtain ⟨h1, h2⟩ := allowed_of_back hr hv e'
      rw [h4]
      exact (if_pos h1).trans h2
    · have h5 : turnAt i v h = h := h4.trans (jumpPath_neg e')
      rw [h5, h5]

/-- The squared differences over a jump have a finite sum. -/
theorem summable_jump (hr : r + 1 < N) (i : ZMod N) {v : ℤ} (hv : v.natAbs ≤ r)
    {G : RingHeight N → ℂ} (hG : Summable fun h ↦ ‖G h‖ ^ 2) :
    Summable fun h ↦ ‖G (jumpPath i v h) - G h‖ ^ 2 := by
  have h1 : Summable fun h ↦ ‖G (turnAt i v h)‖ ^ 2 :=
    (Equiv.summable_iff (f := fun h ↦ ‖G h‖ ^ 2) ((turnAt_involutive hr i hv).toPerm _)).2 hG
  refine Summable.of_nonneg_of_le (fun h ↦ sq_nonneg _) (fun h ↦ ?_)
    ((h1.mul_left 2).add (hG.mul_left 2))
  by_cases e : Allowed i v h
  · have h4 : turnAt i v h = jumpPath i v h := if_pos e
    rw [h4]
    exact norm_sub_sq_le _ _
  · rw [jumpPath_neg e, sub_self, norm_zero, zero_pow two_ne_zero]
    exact add_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (mul_nonneg zero_le_two (sq_nonneg _))

/-- **A jump and the jump back have the same sum of squared differences.** -/
theorem tsum_back (hr : r + 1 < N) (i : ZMod N) {v : ℤ} (hv : v.natAbs ≤ r) (G : RingHeight N → ℂ) :
    ∑' h, ‖G (jumpPath (i + (v : ZMod N)) (-v) h) - G h‖ ^ 2 =
      ∑' h, ‖G (jumpPath i v h) - G h‖ ^ 2 := by
  refine (Equiv.tsum_eq ((turnAt_involutive hr i hv).toPerm _) fun h ↦
    ‖G (jumpPath (i + (v : ZMod N)) (-v) h) - G h‖ ^ 2).symm.trans (tsum_congr fun h ↦ ?_)
  change ‖G (jumpPath (i + (v : ZMod N)) (-v) (turnAt i v h)) - G (turnAt i v h)‖ ^ 2 =
    ‖G (jumpPath i v h) - G h‖ ^ 2
  by_cases e : Allowed i v h
  · have h4 : turnAt i v h = jumpPath i v h := if_pos e
    rw [h4, (allowed_jumpPath hr hv e).2, norm_sub_rev]
  · have h4 : turnAt i v h = jumpPath (i + (v : ZMod N)) (-v) h := if_neg e
    have h5 : jumpPath (i + (v : ZMod N)) (-v) (turnAt i v h) = turnAt i v h := by
      by_cases e' : Allowed (i + (v : ZMod N)) (-v) h
      · rw [h4]
        exact jumpPath_neg (not_allowed_back (allowed_of_back hr hv e').1)
      · have h6 : turnAt i v h = h := h4.trans (jumpPath_neg e')
        rw [h6]
        exact jumpPath_neg e'
    rw [h5, sub_self, jumpPath_neg e, sub_self]

/-! ### The flips in a window -/

omit [NeZero N] in
theorem cast_succ_place (x : ZMod N) (j : Fin m) :
    x + (((j.succ : Fin (m + 1)) : ℕ) : ZMod N) = x + ((j : ℕ) : ZMod N) + ((1 : ℤ) : ZMod N) := by
  change x + (((j : ℕ) + 1 : ℕ) : ZMod N) = _
  push_cast
  ring

/-- **A flip raises a local minimum or lowers a local maximum.** -/
theorem norm_flip_sq (hN : m + 1 < N) (hN' : 2 < N) (x : ZMod N) (j : Fin m) (G : RingHeight N → ℂ)
    (h : RingHeight N) :
    ‖G (insertPath x (flip j (stepsAt m x h)) h) - G h‖ ^ 2 =
      ‖G (jumpPath (x + ((j : ℕ) : ZMod N)) 1 h) - G h‖ ^ 2 +
        ‖G (jumpPath (x + ((j : ℕ) : ZMod N) + ((1 : ℤ) : ZMod N)) (-1) h) - G h‖ ^ 2 := by
  have h1 : (1 : ℤ).natAbs ≤ 1 := le_rfl
  have a1 : Allowed (x + ((j : ℕ) : ZMod N)) 1 h ↔
      stepsAt m x h j.castSucc = false ∧ stepsAt m x h j.succ = true := by
    refine and_congr (Loops.steps_eq_false h.2 x j.castSucc).symm ?_
    rw [← cast_succ_place]
    exact (Loops.steps_eq_true x j.succ).symm
  have a2 : Allowed (x + ((j : ℕ) : ZMod N) + ((1 : ℤ) : ZMod N)) (-1) h ↔
      stepsAt m x h j.succ = false ∧ stepsAt m x h j.castSucc = true := by
    refine and_congr ?_ ?_
    · rw [← cast_succ_place]
      exact (Loops.steps_eq_false h.2 x j.succ).symm
    · rw [add_cast_neg]
      exact (Loops.steps_eq_true x j.castSucc).symm
  have hz : ∀ i v, ¬ Allowed i v h → ‖G (jumpPath i v h) - G h‖ ^ 2 = 0 := fun i v e ↦ by
    rw [jumpPath_neg e, sub_self, norm_zero, zero_pow two_ne_zero]
  have hval := insertPath_val hN (sameEnds_flip j (stepsAt m x h))
  by_cases e1 : Allowed (x + ((j : ℕ) : ZMod N)) 1 h
  · rw [hz _ _ (not_allowed_back e1), add_zero]
    have e2 : insertPath x (flip j (stepsAt m x h)) h = jumpPath (x + ((j : ℕ) : ZMod N)) 1 h := by
      refine Subtype.ext ?_
      rw [hval, jumpPath_val (r := 1) hN' h1 e1]
      have e3 := Loops.put_swap h.2 hN x j.castSucc j.succ (a1.1 e1).1 (a1.1 e1).2
      have e4 : (((j.succ : Fin (m + 1)) : ℕ) : ℤ) - (((j.castSucc : Fin (m + 1)) : ℕ) : ℤ) = 1 := by
        change (((j : ℕ) + 1 : ℕ) : ℤ) - ((j : ℕ) : ℤ) = 1
        omega
      rw [e4] at e3
      exact e3
    rw [e2]
  · rw [hz _ _ e1, zero_add]
    by_cases e2 : Allowed (x + ((j : ℕ) : ZMod N) + ((1 : ℤ) : ZMod N)) (-1) h
    · have e3 : insertPath x (flip j (stepsAt m x h)) h =
          jumpPath (x + ((j : ℕ) : ZMod N) + ((1 : ℤ) : ZMod N)) (-1) h := by
        refine Subtype.ext ?_
        rw [hval, jumpPath_val (r := 1) hN' (le_of_eq (Int.natAbs_neg 1)) e2]
        have e3 := Loops.put_swap h.2 hN x j.succ j.castSucc (a2.1 e2).1 (a2.1 e2).2
        have e4 : (((j.castSucc : Fin (m + 1)) : ℕ) : ℤ) - (((j.succ : Fin (m + 1)) : ℕ) : ℤ) =
            -1 := by
          change ((j : ℕ) : ℤ) - (((j : ℕ) + 1 : ℕ) : ℤ) = -1
          omega
        rw [e4, cast_succ_place, Equiv.swap_comm] at e3
        exact e3
      rw [e3]
    · have e3 : stepsAt m x h j.castSucc = stepsAt m x h j.succ := by
        cases hc : stepsAt m x h j.castSucc <;> cases hd : stepsAt m x h j.succ
        · rfl
        · exact absurd (a1.2 ⟨hc, hd⟩) e1
        · exact absurd (a2.2 ⟨hd, hc⟩) e2
        · rfl
      rw [hz _ _ e2, flip_eq_self e3, insertPath_self hN, sub_self, norm_zero, zero_pow two_ne_zero]

theorem summable_flip (hN : m + 1 < N) (hN' : 2 < N) (x : ZMod N) (j : Fin m) {G : RingHeight N → ℂ}
    (hG : Summable fun h ↦ ‖G h‖ ^ 2) :
    Summable fun h ↦ ‖G (insertPath x (flip j (stepsAt m x h)) h) - G h‖ ^ 2 := by
  simp only [norm_flip_sq hN hN' x j G]
  exact (summable_jump (r := 1) (v := 1) hN' _ le_rfl hG).add
    (summable_jump (r := 1) (v := -1) hN' _ (le_of_eq (Int.natAbs_neg 1)) hG)

/-- **The sum over all flips in all windows is `2 m` times the sum over all local minima.** -/
theorem sum_flips (hN : m + 1 < N) (hN' : 2 < N) {G : RingHeight N → ℂ}
    (hG : Summable fun h ↦ ‖G h‖ ^ 2) :
    ∑' h, ∑ x : ZMod N, ∑ j : Fin m, ‖G (insertPath x (flip j (stepsAt m x h)) h) - G h‖ ^ 2 =
      2 * m * raiseEnergy N G := by
  obtain ⟨a, ha⟩ : ∃ a : ZMod N → ℝ, a = fun i ↦ ∑' h, ‖G (jumpPath i 1 h) - G h‖ ^ 2 := ⟨_, rfl⟩
  have h1 : ∀ (x : ZMod N) (j : Fin m),
      ∑' h, ‖G (insertPath x (flip j (stepsAt m x h)) h) - G h‖ ^ 2 =
        2 * a (x + ((j : ℕ) : ZMod N)) := by
    intro x j
    simp only [norm_flip_sq hN hN' x j G]
    rw [Summable.tsum_add (summable_jump (r := 1) (v := 1) hN' _ le_rfl hG)
      (summable_jump (r := 1) (v := -1) hN' _ (le_of_eq (Int.natAbs_neg 1)) hG),
      tsum_back (r := 1) (v := 1) hN' (x + ((j : ℕ) : ZMod N)) le_rfl G, ha]
    exact (two_mul _).symm
  have h2 : ∀ j : Fin m, ∑ x : ZMod N, a (x + ((j : ℕ) : ZMod N)) = ∑ x : ZMod N, a x := fun j ↦
    Equiv.sum_comp (Equiv.addRight (((j : ℕ) : ZMod N))) a
  have h3 : raiseEnergy N G = ∑ x : ZMod N, a x := by
    rw [ha]
    rfl
  have h4 : ∀ j : Fin m, ∑ x : ZMod N, 2 * a (x + ((j : ℕ) : ZMod N)) = 2 * ∑ x : ZMod N, a x := by
    intro j
    rw [← Finset.mul_sum, h2 j]
  have h5 : ∀ x : ZMod N,
      ∑' h, ∑ j : Fin m, ‖G (insertPath x (flip j (stepsAt m x h)) h) - G h‖ ^ 2 =
        ∑ j : Fin m, 2 * a (x + ((j : ℕ) : ZMod N)) := by
    intro x
    rw [Summable.tsum_finsetSum fun j _ ↦ summable_flip hN hN' x j hG]
    exact Finset.sum_congr rfl fun j _ ↦ h1 x j
  rw [Summable.tsum_finsetSum fun x _ ↦ summable_sum fun j _ ↦ summable_flip hN hN' x j hG,
    Finset.sum_congr rfl fun x _ ↦ h5 x, Finset.sum_comm, Finset.sum_congr rfl fun j _ ↦ h4 j,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h3]
  ring

/-! ### The energy of the exclusion process -/

theorem raiseEnergy_nonneg (G : RingHeight N → ℂ) : 0 ≤ raiseEnergy N G :=
  Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _

/-- Between two different height functions the clocks have the rate of the exclusion process. -/
theorem kernel_exclusion (q : ℤ →₀ ℝ) {h g : RingHeight N} (hne : h ≠ g) :
    (exclusionRings N q).kernel h g = Loops.rate q h.1 g.1 := by
  rw [Rings.kernel_of_ne _ hne]
  unfold Rings.jump
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine Eq.trans (Finset.sum_congr rfl fun v _ ↦ ?_) (Finset.sum_attach q.support fun v ↦
    if Loops.Down h.1 i ∧ Loops.Up h.1 (i + (v : ZMod N)) ∧ Loops.hop i v h.1 = g.1 then q v else 0)
  by_cases e : Loops.Down h.1 i ∧ Loops.Up h.1 (i + (v.1 : ZMod N)) ∧ Loops.hop i v.1 h.1 = g.1
  · have h1 : Loops.IsHeight (Loops.hop i v.1 h.1) := by
      rw [e.2.2]
      exact g.2
    have h3 : (exclusionRings N q).move (i, v) h = ⟨Loops.hop i v.1 h.1, h1⟩ :=
      jumpPath_pos ⟨⟨e.1, e.2.1⟩, h1⟩
    have h2 : (exclusionRings N q).move (i, v) h = g := h3.trans (Subtype.ext e.2.2)
    exact (if_pos h2).trans (if_pos e).symm
  · have h2 : ¬ (exclusionRings N q).move (i, v) h = g := by
      intro h3
      by_cases h4 : Allowed i v.1 h ∧ Loops.IsHeight (Loops.hop i v.1 h.1)
      · have h5 : (exclusionRings N q).move (i, v) h = ⟨Loops.hop i v.1 h.1, h4.2⟩ := jumpPath_pos h4
        exact e ⟨h4.1.1, h4.1.2, congrArg Subtype.val (h5.symm.trans h3)⟩
      · have h5 : (exclusionRings N q).move (i, v) h = h := dif_neg h4
        exact hne (h5.symm.trans h3)
    exact (if_neg h2).trans (if_neg e).symm

omit [NeZero N] in
theorem exclusionRings_nonneg {q : ℤ →₀ ℝ} (hq : ∀ v, 0 ≤ q v) : (exclusionRings N q).Nonneg :=
  fun e ↦ hq e.2.1

/-- **The energy of the exclusion process is at least a constant times the sum over all local minima.** -/
theorem exclusion_energy (p : ℤ →₀ ℝ) (hp : ∀ v, 0 ≤ p v) (hd : 0 < Loops.drift p)
    (hirr : Loops.SymmIrreducible p) :
    ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ (N : ℕ) [NeZero N], n < N → ∀ G : RingHeight N → ℂ,
      (Summable fun h ↦ ‖G h‖ ^ 2) →
        ε * raiseEnergy N G ≤ 1 / 2 * ∑' e : RingHeight N × RingHeight N,
          (exclusionRings N ((Loops.drift p)⁻¹ • p)).kernel e.1 e.2 * ‖G e.2 - G e.1‖ ^ 2 := by
  obtain ⟨n, ε, hε, h1⟩ := Loops.chainsOfMoves p hp hd hirr
  obtain ⟨q, hq⟩ : ∃ q : ℤ →₀ ℝ, q = (Loops.drift p)⁻¹ • p := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := Loops.exists_range q
  have hq0 : ∀ v, 0 ≤ q v := fun v ↦ by
    rw [hq, Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hd.le) (hp v)
  have hn : (0 : ℝ) < 2 * ((n : ℝ) ^ 3 + 1) := by positivity
  refine ⟨max n (r + 2), ε / (2 * ((n : ℝ) ^ 3 + 1)), div_pos hε hn, ?_⟩
  intro N _ hN G hG
  have hN1 : n < N := (le_max_left _ _).trans_lt hN
  have hN2 : r + 2 < N := (le_max_right _ _).trans_lt hN
  obtain ⟨_, g, h2, h3⟩ := h1 N hN1
  rw [← hq] at h2 ⊢
  have hadj := isAdjoint_exclusion (N := N) (r := r) (by omega) hr
  have hS := ((Rings.balanced_kernel hadj).energy hG).1
  obtain ⟨γ, hγ⟩ : ∃ γ : ZMod N × RingHeight N → ℕ → RingHeight N,
      ∀ e k, (γ e k).1 = g e.1 k e.2.1 :=
    ⟨fun e k ↦ ⟨g e.1 k e.2.1, ((h2 e.1 e.2.1 e.2.2).2.2 k).1⟩, fun e k ↦ rfl⟩
  have hk0 : ∀ a b : RingHeight N, a ≠ b → 0 ≤ (exclusionRings N q).kernel a b := by
    intro a b hab
    rw [Rings.kernel_of_ne _ hab]
    exact Rings.jump_nonneg (exclusionRings_nonneg hq0) a b
  have hstep : ∀ e, ∀ k < n, γ e k = γ e (k + 1) ∨
      ε ≤ ((exclusionRings N q).kernel (γ e k) (γ e (k + 1)) +
        (exclusionRings N q).kernel (γ e (k + 1)) (γ e k)) / 2 := by
    intro e k _
    by_cases h4 : γ e k = γ e (k + 1)
    · exact Or.inl h4
    · refine Or.inr ?_
      rw [kernel_exclusion q h4, kernel_exclusion q (Ne.symm h4), hγ, hγ]
      rcases ((h2 e.1 e.2.1 e.2.2).2.2 k).2.2 with h5 | h5
      · refine absurd (Subtype.ext ?_) h4
        rw [hγ, hγ, h5]
      · exact h5
  have hcount : ∀ k < n, ∀ a b : RingHeight N, a ≠ b → ∀ S : Finset (ZMod N × RingHeight N),
      (∀ e ∈ S, γ e k = a ∧ γ e (k + 1) = b) → S.card ≤ n := by
    intro k _ a b hab S hS'
    have hinj : Function.Injective fun e : ZMod N × RingHeight N ↦ (e.1, e.2.1) := by
      intro e e' h
      obtain ⟨e1, e2⟩ := Prod.mk.inj h
      exact Prod.ext e1 (Subtype.ext e2)
    have hmem : ∀ e ∈ S.map ⟨_, hinj⟩,
        Loops.IsHeight e.2 ∧ g e.1 k e.2 = a.1 ∧ g e.1 (k + 1) e.2 = b.1 := by
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_map.1 he
      refine ⟨e'.2.2, ?_, ?_⟩
      · exact (hγ e' k).symm.trans (congrArg Subtype.val (hS' e' he').1)
      · exact (hγ e' (k + 1)).symm.trans (congrArg Subtype.val (hS' e' he').2)
    have h4 := h3 k a.1 b.1 (fun e ↦ hab (Subtype.ext e)) _ hmem
    rwa [Finset.card_map] at h4
  obtain ⟨h4, h5⟩ := Analytic.chain_comparison hk0 hε hstep hcount hS
  have h6 : raiseEnergy N G ≤ ∑' e, ‖G (γ e n) - G (γ e 0)‖ ^ 2 := by
    rw [h4.tsum_prod, tsum_fintype]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hr1 : (1 : ℤ).natAbs ≤ r + 1 := Nat.le_add_left 1 r
    refine Summable.tsum_le_tsum (fun h ↦ ?_) (summable_jump (r := r + 1) hN2 i hr1 hG)
      (h4.prod_factor i)
    by_cases e : Allowed i 1 h
    · have h7 : γ (i, h) n = jumpPath i 1 h := by
        refine Subtype.ext ?_
        have hu := e.2
        rw [Int.cast_one] at hu
        rw [hγ, jumpPath_val (r := r + 1) hN2 hr1 e]
        exact (h2 i h.1 h.2).2.1 e.1 hu
      have h8 : γ (i, h) 0 = h := by
        refine Subtype.ext ?_
        rw [hγ]
        exact (h2 i h.1 h.2).1
      rw [h7, h8]
    · rw [jumpPath_neg e, sub_self, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
  have h7 : 0 ≤ ∑' e : RingHeight N × RingHeight N,
      (exclusionRings N q).kernel e.1 e.2 * ‖G e.2 - G e.1‖ ^ 2 := by
    refine tsum_nonneg fun e ↦ ?_
    by_cases h8 : e.1 = e.2
    · refine ge_of_eq ?_
      rw [h8, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    · exact mul_nonneg (hk0 _ _ h8) (sq_nonneg _)
  have h8 := mul_le_mul_of_nonneg_left h6 hε.le
  rw [div_mul_eq_mul_div, div_le_iff₀ hn]
  nlinarith [h8, h5, h7]

/-! ### Growth with strong moves -/

theorem single_nonneg (v : ℤ) : 0 ≤ Finsupp.single (1 : ℤ) (1 : ℝ) v := by
  rw [Finsupp.single_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem drift_single : Loops.drift (Finsupp.single 1 1) = 1 := by
  have e : (Finsupp.single (1 : ℤ) (1 : ℝ)).sum (fun v r ↦ r * (v : ℝ)) = 1 * ((1 : ℤ) : ℝ) :=
    Finsupp.sum_single_index (zero_mul _)
  rw [Loops.drift, e, Int.cast_one, one_mul]

theorem symmIrreducible_single : Loops.SymmIrreducible (Finsupp.single 1 1) := by
  rw [Loops.symmIrreducible_iff _ single_nonneg, eq_top_iff]
  intro x _
  have h1 : (1 : ℤ) ∈ AddSubgroup.closure {v : ℤ | Finsupp.single (1 : ℤ) (1 : ℝ) v ≠ 0} := by
    refine AddSubgroup.subset_closure ?_
    change Finsupp.single (1 : ℤ) (1 : ℝ) 1 ≠ 0
    rw [Finsupp.single_eq_same]
    exact one_ne_zero
  have h2 := zsmul_mem h1 x
  have e : x • (1 : ℤ) = x := by simp
  rwa [e] at h2

theorem strong_nonneg (s t : Steps m) : 0 ≤ strong m s t := by
  by_cases h : SameEnds s t
  · exact ((strongMove_holds m).1 s t h).le
  · exact ((strongMove_holds m).2.1 s t h).ge

omit [NeZero N] in
theorem windowRings_nonneg : (windowRings N (strong m - 1)).Nonneg := by
  rintro ⟨x, s, t⟩
  change 0 ≤ if s = t then 0 else (strong m - 1) s t
  split_ifs with h
  · exact le_rfl
  · rw [Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero]
    exact strong_nonneg s t

/-- **The energy of growth with strong moves.** -/
theorem strong_energy : ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ (m N : ℕ) [NeZero N], m + 1 < N → n < N →
    ∀ G : RingHeight N → ℂ, (Summable fun h ↦ ‖G h‖ ^ 2) →
      ε * raiseEnergy N G ≤ 1 / 2 * ∑' e : RingHeight N × RingHeight N,
        (strongRule N m).kernel e.1 e.2 * ‖G e.2 - G e.1‖ ^ 2 := by
  obtain ⟨n, ε, hε, h1⟩ := exclusion_energy (Finsupp.single 1 1) single_nonneg
    (by rw [drift_single]; exact zero_lt_one) symmIrreducible_single
  refine ⟨max n 2, ε, hε, ?_⟩
  intro m N _ hN hN' G hG
  have hN1 : n < N := (le_max_left _ _).trans_lt hN'
  have hN2 : 2 < N := (le_max_right _ _).trans_lt hN'
  have h2 := h1 N hN1 G hG
  rw [drift_single, inv_one, one_smul] at h2
  have s1 := ((Rings.balanced_kernel (isAdjoint_exclusion (N := N) (r := 1) (q := Finsupp.single 1 1) hN2
    fun _ h ↦ natAbs_le_of_single h le_rfl)).energy hG).1
  have s2 := ((Rings.balanced_kernel (isAdjoint_window hN (balanced_strong_sub_one m))).energy hG).1
  have h3 : 0 ≤ ∑' e : RingHeight N × RingHeight N,
      (windowRings N (strong m - 1)).kernel e.1 e.2 * ‖G e.2 - G e.1‖ ^ 2 := by
    refine tsum_nonneg fun e ↦ ?_
    by_cases h8 : e.1 = e.2
    · refine ge_of_eq ?_
      rw [h8, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    · rw [Rings.kernel_of_ne _ h8]
      exact mul_nonneg (Rings.jump_nonneg windowRings_nonneg _ _) (sq_nonneg _)
  have h4 : ∑' e : RingHeight N × RingHeight N,
      (strongRule N m).kernel e.1 e.2 * ‖G e.2 - G e.1‖ ^ 2 =
        ∑' e : RingHeight N × RingHeight N,
          (exclusionRings N (Finsupp.single 1 1)).kernel e.1 e.2 * ‖G e.2 - G e.1‖ ^ 2 +
        ∑' e : RingHeight N × RingHeight N,
          (windowRings N (strong m - 1)).kernel e.1 e.2 * ‖G e.2 - G e.1‖ ^ 2 := by
    rw [← Summable.tsum_add s1 s2]
    refine tsum_congr fun e ↦ ?_
    rw [strongRule, Rings.both_kernel, add_mul]
  rw [h4]
  linarith

/-! ### The difference of the generators -/

/-- A matrix in all windows acts on complex functions by real and imaginary part. -/
theorem total_complex (K : Matrix (Steps m) (Steps m) ℝ) (G : RingHeight N → ℂ) (h : RingHeight N) :
    ∑ x : ZMod N, ∑ s, (K (stepsAt m x h) s : ℂ) * G (insertPath x s h) =
      ⟨total N K (fun g ↦ (G g).re) h, total N K (fun g ↦ (G g).im) h⟩ := by
  refine Complex.ext ?_ ?_
  · rw [Complex.re_sum]
    refine Eq.trans (Finset.sum_congr rfl fun x _ ↦ ?_) (total_apply K _ h).symm
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun s _ ↦ Complex.re_ofReal_mul _ _
  · rw [Complex.im_sum]
    refine Eq.trans (Finset.sum_congr rfl fun x _ ↦ ?_) (total_apply K _ h).symm
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun s _ ↦ Complex.im_ofReal_mul _ _

theorem total_sub (K K' : Matrix (Steps m) (Steps m) ℝ) :
    total N (K - K') = total N K - total N K' := by
  rw [total, total, total, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ act_sub K K' x

theorem Balanced.sub {V W : Matrix (Steps m) (Steps m) ℝ} (hV : Balanced V) (hW : Balanced W) :
    Balanced (V - W) := by
  refine ⟨fun s t h ↦ ?_, fun s ↦ ?_, fun t ↦ ?_⟩
  · by_contra h1
    have h2 : V s t = 0 := not_not.1 fun h3 ↦ h1 (hV.sameEnds s t h3)
    have h3 : W s t = 0 := not_not.1 fun h4 ↦ h1 (hW.sameEnds s t h4)
    refine h ?_
    rw [Matrix.sub_apply, h2, h3, sub_self]
  · simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hV.row_sum, hW.row_sum, sub_self]
  · simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hV.col_sum, hW.col_sum, sub_self]

/-- The difference of the generators of two rules, if it is a matrix in all windows. -/
theorem sub_eq_total {I I' : Type*} [Fintype I] [Fintype I'] {A : Rings (RingHeight N) I}
    {B : Rings (RingHeight N) I'} {K : Matrix (Steps m) (Steps m) ℝ} (hAB : B.gen - A.gen = total N K)
    (G : RingHeight N → ℂ) (h : RingHeight N) :
    ∑ j, (B.rate j : ℂ) * (G (B.move j h) - G h) - ∑ i, (A.rate i : ℂ) * (G (A.move i h) - G h) =
      ∑ x : ZMod N, ∑ s, (K (stepsAt m x h) s : ℂ) * G (insertPath x s h) := by
  rw [Rings.sum_rate_complex B G h, Rings.sum_rate_complex A G h, total_complex, ← hAB]
  exact Complex.ext rfl rfl

/-- **The two rules are comparable**, see `Statement.comparable`. -/
theorem comparable_holds : Statement.comparable := by
  intro p hp hd hirr
  obtain ⟨m, V, hV, h1⟩ := exists_exclusionOp_eq p hp hd
  obtain ⟨C', k₁, hC', hk₁, h2⟩ := mixed_squeezed_of hV h1
  obtain ⟨n, ε, hε, h3⟩ := exclusion_energy p hp hd hirr
  obtain ⟨n', ε', hε', h4⟩ := strong_energy
  obtain ⟨C, hC, h5⟩ := changed_holds m (V - (strong m - 1)) (hV.sub (balanced_strong_sub_one m))
  obtain ⟨r, hr⟩ := Loops.exists_range ((Loops.drift p)⁻¹ • p)
  refine ⟨m, m + 1 + n + n' + r + 2, min ε ε', C * (2 * m) + 1, C', k₁, lt_min hε hε', by positivity,
    hC', hk₁, ?_⟩
  intro N _ hN q hq
  rw [← hq] at hr
  have hN1 : m + 1 < N := by omega
  have hN2 : 2 < N := by omega
  have hN3 : r + 1 < N := by omega
  have g1 := gen_strongRule (N := N) hN1 hN2
  have g2 := gen_exclusion (N := N) hN3 hr
  have g3 := h1 N hN1 hN2
  rw [← hq] at g3
  refine ⟨isAdjoint_strongRule hN1 hN2, isAdjoint_exclusion hN3 hr, fun G hG ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (raiseEnergy_nonneg G)).trans
      (h4 m N hN1 (by omega) G hG)
  · have h6 := h3 N (by omega) G hG
    rw [← hq] at h6
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (raiseEnergy_nonneg G)).trans h6
  · have hAB : (exclusionRings N q).gen - (strongRule N m).gen = total N (V - (strong m - 1)) := by
      rw [g1, g2, g3, total_sub V (strong m - 1)]
      abel
    have h6 := h5 N hN1 G hG
    rw [sum_flips hN1 hN2 hG] at h6
    have e1 : ∀ h, inner ℂ (G h)
        (∑ j, ((exclusionRings N q).rate j : ℂ) * (G ((exclusionRings N q).move j h) - G h) -
          ∑ i, ((strongRule N m).rate i : ℂ) * (G ((strongRule N m).move i h) - G h)) =
        (starRingEnd ℂ) (G h) *
          ∑ x : ZMod N, ∑ s, ((V - (strong m - 1)) (stepsAt m x h) s : ℂ) * G (insertPath x s h) := by
      intro h
      rw [sub_eq_total hAB]
      exact (RCLike.inner_apply _ _).trans (mul_comm _ _)
    rw [tsum_congr e1]
    have h7 := raiseEnergy_nonneg G
    calc _ ≤ C * (2 * m * raiseEnergy N G) := h6
      _ ≤ (C * (2 * m) + 1) * raiseEnergy N G := by linarith
  · intro k hk hk' l G hl
    have h6 := h2 N hN1 hN2 k hk hk' l G hl
    rw [← hq] at h6
    rw [Rings.blend_gen, g1, g2]
    exact h6

end FiniteRangeExclusion.Growth.Window
