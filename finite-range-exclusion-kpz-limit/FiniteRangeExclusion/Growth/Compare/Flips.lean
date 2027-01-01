/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Compare.Blocks

/-!
# From the lower to the upper state by flips at different sites

Two height functions `lo ≤ hi ≤ lo + 2` that agree outside `B` are joined by flips at different
sites of `B`: among the sites where they differ, one with the smallest height is a local minimum of
`lo`, and it can be raised first (`exists_flips`).  So the square of the difference of an increasing
function is at most the size of `B` times the sum of the squares over all flips in `B` with the same
surroundings (`sq_jump_le`).  Applied to the state that the rings make of a flip, this is
`sq_gap_le`.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace FiniteRangeExclusion.Growth.Compare

variable {V Ω I : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} {ht : Ω → V → ℤ}

omit [Fintype V] [DecidableEq V] in
theorem AgreeOff.symm {B : Finset V} {h g : Ω} (hg : AgreeOff ht B h g) : AgreeOff ht B g h :=
  fun y hy ↦ (hg y hy).symm

omit [Fintype V] [DecidableEq V] in
theorem AgreeOff.trans {B : Finset V} {h g k : Ω} (h1 : AgreeOff ht B h g)
    (h2 : AgreeOff ht B g k) : AgreeOff ht B h k :=
  fun y hy ↦ (h1 y hy).trans (h2 y hy)

omit [Fintype V] [DecidableEq V] in
theorem AgreeOff.mono {B C : Finset V} {h g : Ω} (hBC : B ⊆ C) (h1 : AgreeOff ht B h g) :
    AgreeOff ht C h g :=
  fun y hy ↦ h1 y fun hB ↦ hy (hBC hB)

omit [Fintype V] in
theorem Flip.hi_site (e : Flip ht) : ht e.hi e.site = ht e.lo e.site + 2 := by
  rw [e.raise, Function.update_self]

omit [Fintype V] in
theorem Flip.hi_of_ne (e : Flip ht) {y : V} (hy : y ≠ e.site) : ht e.hi y = ht e.lo y := by
  rw [e.raise, Function.update_of_ne hy]

omit [Fintype V] in
theorem Flip.lo_le (e : Flip ht) : ht e.lo ≤ ht e.hi := by
  have h : ∀ y, ht e.lo y ≤ ht e.hi y := by
    intro y
    by_cases hy : y = e.site
    · rw [hy, e.hi_site]
      omega
    · exact (e.hi_of_ne hy).ge
  exact h

omit [Fintype V] in
theorem Flip.hi_le (e : Flip ht) (y : V) : ht e.hi y ≤ ht e.lo y + 2 := by
  by_cases hy : y = e.site
  · rw [hy, e.hi_site]
  · rw [e.hi_of_ne hy]
    omega

omit [Fintype V] in
theorem Flip.agree (e : Flip ht) {B : Finset V} (he : e.site ∈ B) : AgreeOff ht B e.hi e.lo :=
  fun _ hy ↦ e.hi_of_ne fun h ↦ hy (h ▸ he)

omit [Fintype V] in
/-- **Flips at different sites.**  If `hi` is `lo` raised by two at the sites of `S`, then the
difference `G hi - G lo` is a sum of increments of `G` over flips, one at each site of `S`, all with
the heights of `lo` outside `S`. -/
theorem exists_flips (hh : IsHeights adj ht) (G : Ω → ℝ) (S : Finset V) (lo hi : Ω)
    (h : ∀ y, ht hi y = ht lo y + if y ∈ S then 2 else 0) :
    ∃ d : V → ℝ, G hi - G lo = ∑ z ∈ S, d z ∧
      ∀ z ∈ S, ∃ f : Flip ht, f.site = z ∧ AgreeOff ht S lo f.lo ∧ d z = G f.hi - G f.lo := by
  induction hn : S.card generalizing S lo with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.1 hn
    subst hS
    have e : hi = lo := hh.inj (funext fun y ↦ by simpa using h y)
    exact ⟨fun _ ↦ 0, by simp [e], fun z hz ↦ absurd hz (Finset.notMem_empty z)⟩
  | succ n ih =>
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image S (ht lo) hne
    have hloc : ∀ y, adj z y → ht lo y = ht lo z + 1 := by
      intro y hzy
      have h1 := hh.step lo z y hzy
      have h2 := hh.step hi z y hzy
      have h3 := h z
      have h4 := h y
      rw [if_pos hz] at h3
      by_cases hy : y ∈ S
      · have h5 := hmin y hy
        rcases (abs_eq (zero_le_one' ℤ)).1 h1 with h6 | h6 <;> omega
      · rw [if_neg hy] at h4
        rcases (abs_eq (zero_le_one' ℤ)).1 h1 with h6 | h6 <;>
          rcases (abs_eq (zero_le_one' ℤ)).1 h2 with h7 | h7 <;> omega
    obtain ⟨mid, hmid⟩ := hh.raise lo z hloc
    have hm : ∀ y, ht hi y = ht mid y + if y ∈ S.erase z then 2 else 0 := by
      intro y
      rw [h y, hmid]
      by_cases hy : y = z
      · rw [hy, Function.update_self, if_pos hz, if_neg (Finset.notMem_erase z S)]
        ring
      · rw [Function.update_of_ne hy]
        by_cases hyS : y ∈ S
        · rw [if_pos hyS, if_pos (Finset.mem_erase.2 ⟨hy, hyS⟩)]
        · rw [if_neg hyS, if_neg (show y ∉ S.erase z from fun h1 ↦
            hyS (Finset.mem_of_mem_erase h1))]
    obtain ⟨d, hd, hf⟩ := ih (S.erase z) mid hm (by rw [Finset.card_erase_of_mem hz]; omega)
    refine ⟨Function.update d z (G mid - G lo), ?_, fun y hy ↦ ?_⟩
    · rw [← Finset.add_sum_erase S _ hz, Function.update_self]
      have h1 : ∑ y ∈ S.erase z, Function.update d z (G mid - G lo) y = ∑ y ∈ S.erase z, d y :=
        Finset.sum_congr rfl fun y hy ↦ Function.update_of_ne (Finset.ne_of_mem_erase hy) _ _
      rw [h1, ← hd]
      ring
    · by_cases hyz : y = z
      · refine ⟨⟨z, lo, mid, hmid⟩, hyz.symm, fun _ _ ↦ rfl, ?_⟩
        rw [hyz, Function.update_self]
      · obtain ⟨f, hf1, hf2, hf3⟩ := hf y (Finset.mem_erase.2 ⟨hyz, hy⟩)
        refine ⟨f, hf1, fun x hx ↦ ?_, by rw [Function.update_of_ne hyz, hf3]⟩
        have hxz : x ≠ z := fun h1 ↦ hx (h1 ▸ hz)
        rw [← hf2 x fun h1 ↦ hx (Finset.mem_of_mem_erase h1), hmid, Function.update_of_ne hxz]

/-- The square of the difference of an increasing function between two states at distance at most
two that agree outside `B`. -/
theorem sq_jump_le (hh : IsHeights adj ht) {G : Ω → ℝ} (hG : UnitMono ht G) (B : Finset V)
    {lo hi h : Ω} (h1 : ht lo ≤ ht hi) (h2 : ∀ y, ht hi y ≤ ht lo y + 2)
    (h3 : AgreeOff ht B lo hi) (h4 : AgreeOff ht B h lo) :
    ENNReal.ofReal (G hi - G lo) ^ 2 ≤ B.card * winSum ht B h fun f ↦ f.jump G ^ 2 := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset V, ∀ y, y ∈ S ↔ ht lo y ≠ ht hi y :=
    ⟨Finset.univ.filter fun y ↦ ht lo y ≠ ht hi y, fun y ↦ by simp⟩
  have hSB : S ⊆ B := by
    intro y hy
    by_contra hyB
    exact (hS y).1 hy (h3 y hyB)
  have h5 : ∀ y, ht hi y = ht lo y + if y ∈ S then 2 else 0 := by
    intro y
    by_cases hy : y ∈ S
    · obtain ⟨k, hk⟩ := hh.parity hi lo y
      have h6 : ht lo y ≤ ht hi y := h1 y
      have h7 := h2 y
      have h8 := (hS y).1 hy
      rw [if_pos hy]
      omega
    · rw [if_neg hy, add_zero]
      by_contra h6
      exact hy ((hS y).2 fun h7 ↦ h6 h7.symm)
  obtain ⟨d, hd, hf⟩ := exists_flips hh G S lo hi h5
  choose f hf1 hf2 hf3 using hf
  have h6 : (G hi - G lo) ^ 2 ≤ B.card * ∑ z ∈ S, d z ^ 2 := by
    rw [hd]
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card hSB))
      (Finset.sum_nonneg fun z _ ↦ sq_nonneg _)
  have h7 : 0 ≤ G hi - G lo := sub_nonneg.2 (hG.mono _ _ h1)
  have h8 : ENNReal.ofReal (∑ z ∈ S, d z ^ 2) ≤ winSum ht B h fun f ↦ f.jump G ^ 2 := by
    rw [ENNReal.ofReal_sum_of_nonneg (f := fun z ↦ d z ^ 2) fun z _ ↦ sq_nonneg (d z),
      ← Finset.sum_attach]
    have hinj : Function.Injective fun z : {x // x ∈ S} ↦ f z.1 z.2 := by
      intro z w hzw
      have h9 := congrArg Flip.site hzw
      simp only [hf1] at h9
      exact Subtype.ext h9
    have h10 := ENNReal.tsum_comp_le_tsum_of_injective hinj
      fun e : Flip ht ↦ if e.site ∈ B ∧ AgreeOff ht B h e.lo then e.jump G ^ 2 else 0
    rw [tsum_fintype] at h10
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ ↦ ?_)) h10
    have h11 : (f z.1 z.2).site ∈ B ∧ AgreeOff ht B h (f z.1 z.2).lo := by
      refine ⟨?_, h4.trans ((hf2 z.1 z.2).mono hSB)⟩
      rw [hf1]
      exact hSB z.2
    change ENNReal.ofReal (d z.1 ^ 2) =
      if (f z.1 z.2).site ∈ B ∧ AgreeOff ht B h (f z.1 z.2).lo then (f z.1 z.2).jump G ^ 2 else 0
    rw [if_pos h11, hf3 z.1 z.2, Flip.jump,
      ENNReal.ofReal_pow (sub_nonneg.2 (hG.mono _ _ (f z.1 z.2).lo_le))]
  calc ENNReal.ofReal (G hi - G lo) ^ 2 = ENNReal.ofReal ((G hi - G lo) ^ 2) :=
        (ENNReal.ofReal_pow h7 2).symm
    _ ≤ ENNReal.ofReal (B.card * ∑ z ∈ S, d z ^ 2) := ENNReal.ofReal_le_ofReal h6
    _ = B.card * ENNReal.ofReal (∑ z ∈ S, d z ^ 2) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ B.card * winSum ht B h fun f ↦ f.jump G ^ 2 := by gcongr

variable {R : Rings Ω I} {supp : I → Finset V}

/-- The rings `l` make two states of a flip in the window `W`.  The square of the increment between
them is at most the size of the block times the sum over the flips in the block, where the heights
outside the block are those that the outside rings make of `h`. -/
theorem sq_gap_le (hh : IsHeights adj ht) (hR : IsLocal adj ht R supp) {G : Ω → ℝ}
    (hG : UnitMono ht G) {W B : Finset V} {l : List I} (hB : block adj supp W l = B) {h : Ω}
    {e : Flip ht} (he : e.site ∈ W) (heh : AgreeOff ht W h e.lo) :
    gap R G e l ^ 2 ≤ B.card *
      winSum ht B (R.run h (l.filter fun i ↦ ¬ supp i ⊆ B)) fun f ↦ f.jump G ^ 2 := by
  have hWB : W ⊆ B := by
    rw [← hB]
    exact subset_block
  have ho := ((block_eq_iff hR.conn).1 hB).2
  have hu : ∀ i ∈ l.filter (fun i ↦ supp i ⊆ B), supp i ⊆ B :=
    fun i hi ↦ by simpa using (List.mem_filter.1 hi).2
  have key : ∀ g : Ω, AgreeOff ht W h g →
      AgreeOff ht B (R.run h (l.filter fun i ↦ ¬ supp i ⊆ B)) (R.run g l) := by
    intro g hg
    rw [run_eq hh hR l ho g, run_append]
    refine agree_run_outer hh hR _ ho ?_
    exact (hg.mono hWB).trans (agree_run_inside hR _ hu g).symm
  have h1 := key e.lo heh
  have h2 := key e.hi (heh.trans (e.agree he).symm)
  exact sq_jump_le hh hG B (run_mono hR l e.lo_le) (run_le_add_two hh hR l e.hi_le)
    (h1.symm.trans h2) h1

end FiniteRangeExclusion.Growth.Compare
