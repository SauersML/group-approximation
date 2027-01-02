/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Line.Field
public import FiniteRangeExclusion.Growth.Line.States

/-!
# The front after finitely many rings: what it depends on

Let `Y` be the front after the rings of the finitely many clocks in `Λ` (`IsState`), and suppose that no
two rings happen at the same time.

* `IsState.congr`: the front at a moment depends on the earlier rings only.  In particular a ring may
  be left out before it happens (`IsState.drop`).
* `IsState.telescope`: the change of `G (Y c)` between two moments is the sum of its jumps at the rings
  in between.
* `IsState.agree`: the height at a site after the rings of `Λ` and after those of `Λ'` is the same, if
  both contain the clocks that change it, and these find the same heights in both cases.
* `IsState.eventually_eq`: the front is constant for a while after every time.
-/

@[expose] public section


set_option autoImplicit false

open Filter Set Topology
open scoped NNReal

namespace FiniteRangeExclusion.Growth.Line

variable {E : Type*}

/-! ### Leaving out one ring -/

theorem exists_dropRing_of_ne {r : Reading} {i j : Fin r.1} (h : j ≠ i) :
    ∃ l, (dropRing r i).2 l = r.2 j := by
  obtain ⟨k, g⟩ := r
  cases k with
  | zero => exact i.elim0
  | succ k =>
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq h
    exact ⟨l, congrArg g hl⟩

theorem of_exists_dropRing {r : Reading} {i : Fin r.1} {w : ℝ}
    (h : ∃ j, (dropRing r i).2 j = w) : ∃ j, r.2 j = w := by
  obtain ⟨k, g⟩ := r
  cases k with
  | zero => exact i.elim0
  | succ k =>
    obtain ⟨j, hj⟩ := h
    exact ⟨Fin.succAbove i j, hj⟩

theorem exists_dropRing {r : Reading} {i : Fin r.1} {w : ℝ} (hw : w ≠ r.2 i) :
    (∃ j, (dropRing r i).2 j = w) ↔ ∃ j, r.2 j = w := by
  refine ⟨of_exists_dropRing, fun ⟨j, hj⟩ ↦ ?_⟩
  obtain ⟨l, hl⟩ := exists_dropRing_of_ne (i := i) fun h : j = i ↦ hw (by rw [← hj, h])
  exact ⟨l, hl.trans hj⟩

theorem injective_dropRing {r : Reading} (i : Fin r.1) (h : Function.Injective r.2) :
    Function.Injective (dropRing r i).2 := by
  obtain ⟨k, g⟩ := r
  cases k with
  | zero => exact i.elim0
  | succ k => 
    exact fun j l hjl ↦ Fin.succAbove_right_injective
      (@h (Fin.succAbove i j) (Fin.succAbove i l) hjl)

section Drop

variable [DecidableEq E] {ω : E → Reading} {e : E} {i : Fin (ω e).1}

theorem rung_drop {e' : E} {w : ℝ} (hw : w ≠ (ω e).2 i) :
    Rung (drop ω e i) e' w ↔ Rung ω e' w := by
  unfold Rung drop
  by_cases h : e' = e
  · subst h
    rw [Function.update_self]
    exact exists_dropRing hw
  · rw [Function.update_of_ne h]

theorem rung_of_drop {e' : E} {w : ℝ} (hw : Rung (drop ω e i) e' w) : Rung ω e' w := by
  unfold Rung drop at hw
  by_cases h : e' = e
  · subst h
    rw [Function.update_self] at hw
    exact of_exists_dropRing hw
  · rwa [Function.update_of_ne h] at hw

theorem simple_drop (hω : Simple ω) : Simple (drop ω e i) where
  inj e' := by
    unfold drop
    by_cases h : e' = e
    · subst h
      rw [Function.update_self]
      exact injective_dropRing _ (hω.inj _)
    · rw [Function.update_of_ne h]
      exact hω.inj e'
  one e' e'' v h h' := hω.one e' e'' v (rung_of_drop h) (rung_of_drop h')

end Drop

/-! ### The past of a state -/

variable {mv : E → Front → Front} {h₀ : Front} {Λ : Finset E}
  {Y : ℝ × Bool → (E → Reading) → Front}

namespace IsState

/-- The front at a moment depends on the earlier rings only. -/
theorem congr (hY : IsState mv h₀ Λ Y) {ω ω' : E → Reading} (hω : Simple ω) (hω' : Simple ω') :
    ∀ c, (∀ e ∈ Λ, ∀ v, Before c v → (Rung ω e v ↔ Rung ω' e v)) → Y c ω = Y c ω' := by
  refine ring_induction Λ ω fun c ih h ↦ ?_
  rcases none_or_last Λ c ω with h1 | ⟨e, v, h1⟩
  · rw [hY.none c ω hω h1,
      hY.none c ω' hω' fun e he v hv hb ↦ h1 e he v ((h e he v hb).2 hv) hb]
  · have h2 : IsLast Λ c ω' e v := ⟨h1.mem, (h e h1.mem v h1.before).1 h1.rung, h1.before,
      fun e' he' w hw hb ↦ h1.le e' he' w ((h e' he' w hb).2 hw) hb⟩
    rw [hY.last c ω hω e v h1, hY.last c ω' hω' e v h2]
    exact congrArg (mv e) (ih e h1.mem v h1.rung h1.before fun e' he' w hw ↦
      h e' he' w (h1.before.trans hw))

/-- A ring may be left out before it happens. -/
theorem drop [DecidableEq E] (hY : IsState mv h₀ Λ Y) {ω : E → Reading} (hω : Simple ω) {e : E}
    {i : Fin (ω e).1} {c : ℝ × Bool} (hc : ¬ Before c ((ω e).2 i)) :
    Y c (Line.drop ω e i) = Y c ω :=
  hY.congr (simple_drop hω) hω c fun _ _ _ hb ↦ rung_drop fun h ↦ hc (h ▸ hb)

/-! ### The jumps -/

open Classical in
/-- **The change of a function of the front is the sum of its jumps.** -/
theorem telescope (hY : IsState mv h₀ Λ Y) {ω : E → Reading} (hω : Simple ω) (G : Front → ℝ)
    (c₀ : ℝ × Bool) : ∀ c, (∀ v, Before c₀ v → Before c v) →
      G (Y c ω) - G (Y c₀ ω) = ∑ e ∈ Λ, ∑ i : Fin (ω e).1,
        if Before c ((ω e).2 i) ∧ ¬ Before c₀ ((ω e).2 i) then
          G (mv e (Y ((ω e).2 i, false) ω)) - G (Y ((ω e).2 i, false) ω) else 0 := by
  refine ring_induction Λ ω fun c ih hc ↦ ?_
  rcases none_or_last Λ c ω with h1 | ⟨e, v, h1⟩
  · rw [hY.none c ω hω h1, hY.none c₀ ω hω fun e he v hv hb ↦ h1 e he v hv (hc v hb), sub_self]
    refine Eq.symm (Finset.sum_eq_zero fun e he ↦ Finset.sum_eq_zero fun i _ ↦ if_neg fun h2 ↦ ?_)
    exact h1 e he _ ⟨i, rfl⟩ h2.1
  · by_cases hv : Before c₀ v
    · have h2 : IsLast Λ c₀ ω e v :=
        ⟨h1.mem, h1.rung, hv, fun e' he' w hw hb ↦ h1.le e' he' w hw (hc w hb)⟩
      rw [hY.last c ω hω e v h1, hY.last c₀ ω hω e v h2, sub_self]
      refine Eq.symm
        (Finset.sum_eq_zero fun e' he' ↦ Finset.sum_eq_zero fun i _ ↦ if_neg fun h3 ↦ ?_)
      exact absurd (h1.le e' he' _ ⟨i, rfl⟩ h3.1) (not_le_of_gt (lt_of_before h3.2 hv))
    · have h2 := ih e h1.mem v h1.rung h1.before fun w hw ↦ before_false.2 (lt_of_before hv hw)
      obtain ⟨i₀, hi₀⟩ := h1.rung
      -- both sums as sums over all rings
      have h3 : ∀ f : (e : E) → Fin (ω e).1 → ℝ, ∑ e ∈ Λ, ∑ i : Fin (ω e).1, f e i =
          ∑ p ∈ Λ.sigma fun e ↦ (Finset.univ : Finset (Fin (ω e).1)), f p.1 p.2 := fun f ↦
        (Finset.sum_sigma _ _ fun p : Σ e, Fin (ω e).1 ↦ f p.1 p.2).symm
      have h4 : (⟨e, i₀⟩ : Σ e, Fin (ω e).1) ∈
          Λ.sigma fun e ↦ (Finset.univ : Finset (Fin (ω e).1)) :=
        Finset.mem_sigma.2 ⟨h1.mem, Finset.mem_univ _⟩
      have h5 : Before c ((ω e).2 i₀) ∧ ¬ Before c₀ ((ω e).2 i₀) := by
        rw [hi₀]
        exact ⟨h1.before, hv⟩
      have h6 : ¬ (Before (v, false) ((ω e).2 i₀) ∧ ¬ Before c₀ ((ω e).2 i₀)) := by
        rw [hi₀, before_false]
        exact fun h ↦ lt_irrefl v h.1
      have h7 : G (Y c ω) - G (Y (v, false) ω) =
          G (mv e (Y ((ω e).2 i₀, false) ω)) - G (Y ((ω e).2 i₀, false) ω) := by
        rw [hY.last c ω hω e v h1, hi₀]
      rw [← sub_add_sub_cancel (G (Y c ω)) (G (Y (v, false) ω)) (G (Y c₀ ω)), h2, h7, h3, h3,
        ← eq_sub_iff_add_eq, ← Finset.sum_sub_distrib]
      refine Eq.symm (Eq.trans (Finset.sum_eq_single_of_mem _ h4 fun p hpΛ hp ↦ ?_) ?_)
      · obtain ⟨e', i⟩ := p
        have h8 : (ω e').2 i ≠ v := fun h ↦ by
          obtain rfl := hω.one e' e v ⟨i, h⟩ ⟨i₀, hi₀⟩
          exact hp (congrArg (Sigma.mk _) (hω.inj _ (h.trans hi₀.symm)))
        have h9 : e' ∈ Λ := (Finset.mem_sigma.1 hpΛ).1
        dsimp only
        by_cases h10 : Before (v, false) ((ω e').2 i) ∧ ¬ Before c₀ ((ω e').2 i)
        · have h11 : Before c ((ω e').2 i) ∧ ¬ Before c₀ ((ω e').2 i) :=
            ⟨h1.before.trans h10.1, h10.2⟩
          rw [if_pos h10, if_pos h11, sub_self]
        · have h11 : ¬ (Before c ((ω e').2 i) ∧ ¬ Before c₀ ((ω e').2 i)) := fun h ↦ h10
            ⟨before_false.2 (lt_of_le_of_ne (h1.le e' h9 _ ⟨i, rfl⟩ h.1) h8), h.2⟩
          rw [if_neg h10, if_neg h11, sub_self]
      · dsimp only
        rw [if_pos h5, if_neg h6, sub_zero]

/-! ### The height at one site -/

section Site

variable {ω : E → Reading} {x : ℤ} {D : Finset E}

theorem site_none (hY : IsState mv h₀ Λ Y) (hω : Simple ω) : ∀ c,
    (∀ e ∉ D, ∀ v, Rung ω e v → Before c v → ∀ h : Front, mv e h x = h x) →
    (∀ e ∈ D, ∀ v, Rung ω e v → ¬ Before c v) → Y c ω x = h₀ x := by
  refine ring_induction Λ ω fun c ih hout hD ↦ ?_
  rcases none_or_last Λ c ω with h1 | ⟨e, v, h1⟩
  · rw [hY.none c ω hω h1]
  · have h2 : e ∉ D := fun h ↦ hD e h v h1.rung h1.before
    rw [hY.last c ω hω e v h1, hout e h2 v h1.rung h1.before]
    exact ih e h1.mem v h1.rung h1.before
      (fun e' he' w hw hb ↦ hout e' he' w hw (h1.before.trans hb))
      fun e' he' w hw hb ↦ hD e' he' w hw (h1.before.trans hb)

theorem site_last (hY : IsState mv h₀ Λ Y) (hω : Simple ω) (hDΛ : D ⊆ Λ) {e : E} {v : ℝ} : ∀ c,
    (∀ e ∉ D, ∀ v, Rung ω e v → Before c v → ∀ h : Front, mv e h x = h x) →
    IsLast D c ω e v → Y c ω x = mv e (Y (v, false) ω) x := by
  refine ring_induction Λ ω fun c ih hout hD ↦ ?_
  rcases none_or_last Λ c ω with h1 | ⟨e', v', h1⟩
  · exact (h1 e (hDΛ hD.mem) v hD.rung hD.before).elim
  · have h2 : v ≤ v' := h1.le e (hDΛ hD.mem) v hD.rung hD.before
    by_cases h3 : e' ∈ D
    · have h4 : v = v' := le_antisymm h2 (hD.le e' h3 v' h1.rung h1.before)
      have h5 : e' = e := hω.one e' e v' h1.rung (by
        rw [← h4]
        exact hD.rung)
      rw [hY.last c ω hω e' v' h1, h4, h5]
    · have h4 : v < v' := lt_of_le_of_ne h2 fun h ↦ h3 (by
        have h5 : e' = e := hω.one e' e v' h1.rung (by
          rw [← h]
          exact hD.rung)
        rw [h5]
        exact hD.mem)
      rw [hY.last c ω hω e' v' h1, hout e' h3 v' h1.rung h1.before]
      exact ih e' h1.mem v' h1.rung h1.before
        (fun e'' he'' w hw hb ↦ hout e'' he'' w hw (h1.before.trans hb))
        ⟨hD.mem, hD.rung, before_false.2 h4,
          fun e'' he'' w hw hb ↦ hD.le e'' he'' w hw (h1.before.trans hb)⟩

/-- **When two families of clocks give the same height.**  The clocks in `D` belong to both, the others
do not change the height at `x`, and at every ring in `D` the new height at `x` is the same. -/
theorem agree {Λ' : Finset E} {Y' : ℝ × Bool → (E → Reading) → Front} (hY : IsState mv h₀ Λ Y)
    (hY' : IsState mv h₀ Λ' Y') (hω : Simple ω) {c : ℝ × Bool} (hD : D ⊆ Λ) (hD' : D ⊆ Λ')
    (hout : ∀ e ∉ D, ∀ v, Rung ω e v → Before c v → ∀ h : Front, mv e h x = h x)
    (hin : ∀ e ∈ D, ∀ v, Rung ω e v → Before c v →
      mv e (Y (v, false) ω) x = mv e (Y' (v, false) ω) x) : Y c ω x = Y' c ω x := by
  rcases none_or_last D c ω with h | ⟨e, v, h⟩
  · rw [hY.site_none hω c hout h, hY'.site_none hω c hout h]
  · rw [hY.site_last hω hD c hout h, hY'.site_last hω hD' c hout h]
    exact hin e h.mem v h.rung h.before

end Site

/-! ### Constant for a while -/

/-- The front is the same at two moments if no ring lies between them. -/
theorem same (hY : IsState mv h₀ Λ Y) {ω : E → Reading} (hω : Simple ω) {c c' : ℝ × Bool}
    (h : ∀ e ∈ Λ, ∀ v, Rung ω e v → (Before c v ↔ Before c' v)) : Y c ω = Y c' ω := by
  rcases none_or_last Λ c' ω with h1 | ⟨e, v, h1⟩
  · rw [hY.none _ ω hω h1, hY.none _ ω hω fun e he v hv hb ↦ h1 e he v hv ((h e he v hv).1 hb)]
  · have h2 : IsLast Λ c ω e v := ⟨h1.mem, h1.rung, (h e h1.mem v h1.rung).2 h1.before,
      fun e' he' w hw hb ↦ h1.le e' he' w hw ((h e' he' w hw).1 hb)⟩
    rw [hY.last _ ω hω e v h1, hY.last _ ω hω e v h2]

theorem eventually_eq (hY : IsState mv h₀ Λ Y) {ω : E → Reading} (hω : Simple ω) (t : ℝ≥0) :
    ∀ᶠ s : ℝ≥0 in 𝓝[>] t, Y ((s : ℝ), true) ω = Y ((t : ℝ), true) ω := by
  have h1 : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, ∀ e ∈ Λ, ∀ i, (t : ℝ) < (ω e).2 i → (s : ℝ) < (ω e).2 i := by
    refine (eventually_all_finset Λ).2 fun e _ ↦ eventually_all.2 fun i ↦ ?_
    by_cases h : (t : ℝ) < (ω e).2 i
    · have h2 : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : ℝ) < (ω e).2 i :=
        (NNReal.continuous_coe.tendsto t).eventually (eventually_lt_nhds h)
      exact (h2.filter_mono nhdsWithin_le_nhds).mono fun _ hs _ ↦ hs
    · exact Eventually.of_forall fun _ h2 ↦ absurd h2 h
  filter_upwards [h1, self_mem_nhdsWithin] with s hs (hts : t < s)
  have hts' : (t : ℝ) ≤ s := NNReal.coe_le_coe.2 hts.le
  refine hY.same hω ?_
  rintro e he v ⟨i, rfl⟩
  rw [before_true, before_true]
  exact ⟨fun h ↦ le_of_not_gt fun h3 ↦ absurd h (not_le_of_gt (hs e he i h3)),
    fun h ↦ h.trans hts'⟩

end IsState

end FiniteRangeExclusion.Growth.Line
