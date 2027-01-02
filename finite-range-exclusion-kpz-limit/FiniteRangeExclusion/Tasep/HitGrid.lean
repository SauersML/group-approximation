/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Path
public import FiniteRangeExclusion.Tasep.Hitting

/-!
# Scattering on finer and finer grids
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal

namespace FiniteRangeExclusion.Tasep

/-- The walk is absorbed at the first time at which it is below the barrier. -/
theorem pathVal_of_first (c : ℝ) (b : ℕ → ℝ) (B : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (v : ℝ)
    (n j k : ℕ) (hk : k ≤ n) (hhit : v + c * x k ≤ b (j + k))
    (hfirst : ∀ m < k, b (j + m) < v + c * x m) :
    pathVal c b B n j (v + c * x 0) (fun i => x ((i : ℕ) + 1) - x (i : ℕ))
      = B (j + k) (v + c * x k) := by
  induction n generalizing j k x with
  | zero =>
    obtain rfl : k = 0 := by omega
    unfold pathVal
    rw [indicator_of_mem (mem_Iic.2 (by simpa using hhit))]
    rfl
  | succ n ih =>
    unfold pathVal
    rcases k with _ | k
    · rw [if_pos (by simpa using hhit)]
      rfl
    · have h0 := hfirst 0 (Nat.succ_pos k)
      rw [add_zero] at h0
      rw [if_neg (not_le.2 h0)]
      have e1 : v + c * x 0 + c * (x (((0 : Fin (n + 1)) : ℕ) + 1) - x ((0 : Fin (n + 1)) : ℕ))
          = v + c * x (0 + 1) := by
        simp only [Fin.val_zero]
        ring
      have e2 : Fin.tail (fun i : Fin (n + 1) => x ((i : ℕ) + 1) - x (i : ℕ))
          = fun i : Fin n => x ((i : ℕ) + 1 + 1) - x ((i : ℕ) + 1) := rfl
      rw [e1, e2]
      have e3 : j + (k + 1) = j + 1 + k := by omega
      rw [e3] at hhit ⊢
      exact ih (fun m => x (m + 1)) (j + 1) k (by omega) hhit fun m hm => by
        have := hfirst (m + 1) (by omega)
        rwa [show j + (m + 1) = j + 1 + m by omega] at this

theorem pathVal_of_not (c : ℝ) (b : ℕ → ℝ) (B : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (v : ℝ) (n j : ℕ)
    (h : ∀ m ≤ n, b (j + m) < v + c * x m) :
    pathVal c b B n j (v + c * x 0) (fun i => x ((i : ℕ) + 1) - x (i : ℕ)) = 0 := by
  induction n generalizing j x with
  | zero =>
    unfold pathVal
    exact indicator_of_notMem (mt mem_Iic.1 (not_le.2 (by simpa using h 0 le_rfl))) _
  | succ n ih =>
    unfold pathVal
    have h0 := h 0 (Nat.zero_le _)
    rw [add_zero] at h0
    rw [if_neg (not_le.2 h0)]
    have e1 : v + c * x 0 + c * (x (((0 : Fin (n + 1)) : ℕ) + 1) - x ((0 : Fin (n + 1)) : ℕ))
        = v + c * x (0 + 1) := by
      simp only [Fin.val_zero]
      ring
    have e2 : Fin.tail (fun i : Fin (n + 1) => x ((i : ℕ) + 1) - x (i : ℕ))
        = fun i : Fin n => x ((i : ℕ) + 1 + 1) - x ((i : ℕ) + 1) := rfl
    rw [e1, e2]
    refine ih (fun m => x (m + 1)) (j + 1) fun m hm => ?_
    have := h (m + 1) (by omega)
    rwa [show j + (m + 1) = j + 1 + m by omega] at this

set_option maxHeartbeats 1600000 in
/-- Scattering along a continuous path on finer and finer grids converges to the scattering at the
hitting time. -/
theorem tendsto_pathVal {ι : Type*} {l : Filter ι} {c v : ℝ} {w β : ℝ≥0 → ℝ}
    (hw : Continuous w) (hw0 : w 0 = 0) (hβ : Continuous β) {V : ℝ≥0 → ℝ → ℝ}
    (hV : Continuous (Function.uncurry V)) {s : ι → ℝ≥0} (hs : ∀ i, 0 < s i)
    (hs0 : Tendsto s l (𝓝 0)) {n : ι → ℕ} {T : ℝ≥0}
    (hT : Tendsto (fun i => (n i : ℝ≥0) * s i) l (𝓝 T))
    (hc : ContinuousAt (hit fun y => β y - c * w y) v)
    (hne : hit (fun y => β y - c * w y) v ≠ T) :
    Tendsto (fun i => pathVal c (fun k => β (k * s i)) (fun k => V (k * s i)) (n i) 0 v
        (fun k => w (((k : ℕ) + 1 : ℕ) * s i) - w ((k : ℕ) * s i))) l
      (𝓝 (if hit (fun y => β y - c * w y) v < T then
        V (hit (fun y => β y - c * w y) v).toNNReal
          (v + c * w (hit (fun y => β y - c * w y) v).toNNReal) else 0)) := by
  set g : ℝ≥0 → ℝ := fun y => β y - c * w y with hg
  have hgc : Continuous g := hβ.sub (continuous_const.mul hw)
  have hpos : ∀ y, v + c * w y ≤ β y ↔ v ≤ g y := fun y => by
    simp only [hg]
    constructor <;> intro h <;> linarith
  have hx : ∀ i, pathVal c (fun k => β (k * s i)) (fun k => V (k * s i)) (n i) 0 v
        (fun k => w (((k : ℕ) + 1 : ℕ) * s i) - w ((k : ℕ) * s i))
      = pathVal c (fun k => β (k * s i)) (fun k => V (k * s i)) (n i) 0
        (v + c * w (((0 : ℕ) : ℝ≥0) * s i))
        (fun k => w (((k : ℕ) + 1 : ℕ) * s i) - w ((k : ℕ) * s i)) := by
    intro i
    rw [Nat.cast_zero, zero_mul, hw0, mul_zero, add_zero]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  swap
  · rw [if_neg (not_lt.2 hgt.le)]
    obtain ⟨d, hTd, hdτ⟩ := exists_between hgt
    lift d to ℝ≥0 using (hdτ.trans_le le_top).ne
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hT.eventually_lt_const (ENNReal.coe_lt_coe.1 hTd)] with i hi
    rw [hx i]
    refine (pathVal_of_not c _ _ (fun k => w (k * s i)) v (n i) 0 fun m hm => ?_).symm
    rw [zero_add]
    refine not_le.1 fun h => ?_
    have h1 : hit g v ≤ ((m : ℝ≥0) * s i : ℝ≥0) := hit_le ((hpos _).1 h)
    have h2 : (m : ℝ≥0) * s i ≤ d :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) zero_le).trans hi.le
    exact absurd (h1.trans (ENNReal.coe_le_coe.2 h2)) (not_le.2 hdτ)
  rw [if_pos hlt]
  have hfin : hit g v ≠ ⊤ := (hlt.trans_le le_top).ne
  set S : ι → Set ℝ≥0 := fun i => range fun k : ℕ => (k : ℝ≥0) * s i with hS
  have hgrid : Tendsto (fun i => hitOn (S i) g v) l (𝓝 (hit g v)) := by
    refine tendsto_hitOn (gn := fun _ => g) (vn := fun _ => v) (fun b e he => ?_) (fun y => ?_)
      tendsto_const_nhds hc hgc
    · exact .of_forall fun i y _ _ => by simpa using he
    · refine ⟨fun i => (⌊y / s i⌋₊ : ℝ≥0) * s i, .of_forall fun i => ⟨_, rfl⟩, ?_⟩
      have hle : ∀ i, (⌊y / s i⌋₊ : ℝ≥0) * s i ≤ y := fun i =>
        (le_div_iff₀ (hs i)).1 (Nat.floor_le zero_le)
      have hge : ∀ i, y - s i ≤ (⌊y / s i⌋₊ : ℝ≥0) * s i := by
        intro i
        rw [tsub_le_iff_right]
        have h1 := (div_lt_iff₀ (hs i)).1 (Nat.lt_floor_add_one (y / s i))
        rw [add_mul, one_mul] at h1
        exact h1.le
      have h1 : Tendsto (fun i => y - s i) l (𝓝 y) := by
        have := (tendsto_const_nhds (x := y)).sub hs0
        rwa [tsub_zero] at this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds hge hle
  have hev : ∀ᶠ i in l, hitOn (S i) g v < ((n i : ℝ≥0) * s i : ℝ≥0) := by
    obtain ⟨d, hτd, hdT⟩ := exists_between hlt
    lift d to ℝ≥0 using (hdT.trans_le le_top).ne
    filter_upwards [hgrid.eventually_lt_const hτd,
      hT.eventually_const_lt (ENNReal.coe_lt_coe.1 hdT)] with i h1 h2
    exact h1.trans (ENNReal.coe_lt_coe.2 h2)
  -- the first grid time at which the walk is below the barrier
  set Q : ι → ℕ → Prop := fun i k =>
    pathVal c (fun k => β (k * s i)) (fun k => V (k * s i)) (n i) 0 v
        (fun k => w (((k : ℕ) + 1 : ℕ) * s i) - w ((k : ℕ) * s i))
        = V (k * s i) (v + c * w (k * s i))
      ∧ hit g v ≤ ((k : ℝ≥0) * s i : ℝ≥0)
      ∧ (((k : ℝ≥0) * s i : ℝ≥0) : ℝ≥0∞) ≤ hitOn (S i) g v with hQ
  have key : ∀ᶠ i in l, ∃ k : ℕ, Q i k := by
    filter_upwards [hev] with i hi
    obtain ⟨y, ⟨k0, rfl⟩, hy, hyn⟩ := hitOn_lt_iff.1 hi
    classical
    have hex : ∃ k : ℕ, v ≤ g (k * s i) := ⟨k0, hy.le⟩
    have hk0 : Nat.find hex ≤ k0 := Nat.find_min' hex hy.le
    have hk0n : k0 ≤ n i := by
      have := ENNReal.coe_lt_coe.1 hyn
      have := lt_of_mul_lt_mul_right this zero_le
      exact_mod_cast this.le
    refine ⟨Nat.find hex, ?_, hit_le (Nat.find_spec hex), ?_⟩
    · rw [hx i]
      have := pathVal_of_first c (fun k => β (k * s i)) (fun k => V (k * s i))
        (fun k => w (k * s i)) v (n i) 0 (Nat.find hex) (hk0.trans hk0n)
        (by rw [zero_add]; exact (hpos _).2 (Nat.find_spec hex))
        (fun m hm => by
          rw [zero_add]
          exact not_le.1 fun h => Nat.find_min hex hm ((hpos _).1 h))
      rwa [zero_add] at this
    · refine le_sInf ?_
      rintro _ ⟨z, ⟨⟨k, rfl⟩, hz⟩, rfl⟩
      exact ENNReal.coe_le_coe.2 (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.find_min' hex hz.le) zero_le)
  have hsk : ∀ i, ∃ k : ℕ, (∃ k', Q i k') → Q i k := by
    intro i
    by_cases h : ∃ k', Q i k'
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose k hk using hsk
  have hk' : ∀ᶠ i in l, Q i (k i) := key.mono fun i hi => hk i hi
  have htime : Tendsto (fun i => ((k i : ℝ≥0) * s i : ℝ≥0)) l (𝓝 (hit g v).toNNReal) := by
    rw [← ENNReal.tendsto_coe, ENNReal.coe_toNNReal hfin]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgrid
      (hk'.mono fun i hi => hi.2.1) (hk'.mono fun i hi => hi.2.2)
  have hval : Tendsto (fun i => V (k i * s i) (v + c * w (k i * s i))) l
      (𝓝 (V (hit g v).toNNReal (v + c * w (hit g v).toNNReal))) := by
    have hF : Continuous fun y : ℝ≥0 => V y (v + c * w y) :=
      hV.comp (continuous_id.prodMk (continuous_const.add (continuous_const.mul hw)))
    exact (hF.tendsto _).comp htime
  exact hval.congr' (hk'.mono fun i hi => hi.1.symm)

end FiniteRangeExclusion.Tasep
