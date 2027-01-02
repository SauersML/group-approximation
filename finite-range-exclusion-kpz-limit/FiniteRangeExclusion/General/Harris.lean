/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.General.Moves
public import FiniteRangeExclusion.General.Compare
public import FiniteRangeExclusion.Bridge.State

/-!
# The process of a rule `L + V` on the line (Harris)
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace FiniteRangeExclusion.Bridge.Dep

open Growth.General (wJump wJump_mem)

variable {m : ℕ} {V : Pattern m → Pattern m → ℝ}

/-! ## The clocks of a box -/

/-- The clocks of the box `|x| ≤ N`. -/
def boxSet (m N : ℕ) : Finset (ℤ × Lex (Pattern m)) := Finset.Icc (-(N : ℤ)) N ×ˢ moveTypes m

theorem boxSet_card (m N : ℕ) :
    (boxSet m N).card = (boxSet m N).card - 1 + 1 := by
  have : 0 < (boxSet m N).card :=
    Finset.card_pos.2 ((Finset.nonempty_Icc.2 (by omega)).product ⟨_, wJump_mem⟩)
  omega

/-- A numbering of the clocks of the box. -/
noncomputable def boxClock (m N : ℕ) :
    Fin ((boxSet m N).card - 1 + 1) → ℤ × Lex (Pattern m) :=
  fun k => ((boxSet m N).equivFin.symm (Fin.cast (boxSet_card m N).symm k)).1

theorem isBox (m N : ℕ) : IsBox (boxClock m N) N := by
  refine ⟨fun a b h => ?_, fun z => ?_⟩
  · have := (boxSet m N).equivFin.symm.injective (Subtype.ext h)
    exact Fin.ext (by simpa [Fin.ext_iff] using this)
  · have mem : z ∈ boxSet m N ↔ z.1.natAbs ≤ N ∧ z.2 ∈ moveTypes m := by
      simp only [boxSet, Finset.mem_product, Finset.mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
    rw [← mem]
    constructor
    · rintro ⟨k, rfl⟩
      exact ((boxSet m N).equivFin.symm _).2
    · intro h
      refine ⟨Fin.cast (boxSet_card m N) ((boxSet m N).equivFin ⟨z, h⟩), ?_⟩
      simp [boxClock]

variable {n : ℕ} (c : Fin (n + 1) → ℤ × Lex (Pattern m))

/-- Outside the damage the configurations agree, and the fluxes agree while the damage is away
from `0`. -/
theorem agree_of_damage (N : ℕ) (a : Fin (n + 1) → Seen m → ℝ)
    (l : List (Fin (n + 1))) (v : List unitInterval) (x : Config × ℤ) (hl : v.length = l.length) :
    let D := damage (sites c) (fun k => N < (c k).1.natAbs) l
    (∀ y ∉ D, (runW a (move c) (seenAt c) l v x).1 y =
        (runW a (innerMove c N) (seenAt c) l v x).1 y) ∧
      ((∀ y ∈ D, (m : ℤ) < |y|) →
        (runW a (move c) (seenAt c) l v x).2 = (runW a (innerMove c N) (seenAt c) l v x).2) := by
  have h := agree_general (sites c) (fun k => N < (c k).1.natAbs) (move c) (innerMove c N)
    Set.univ (m : ℤ) (fun _ _ _ _ => Set.mem_univ _) (fun k S y _ hy => move_config c k S hy)
    (fun k S y _ hy => ?_) (fun k hk S T hST => ?_) (fun k S far => move_flux c k S far)
    (fun k S far => ?_) a (seenAt c) (fun k _ => seenAt_congr c k) l v x hl
  · exact ⟨fun y hy => h.1 y (Set.mem_univ _) hy, h.2⟩
  · unfold innerMove
    split_ifs
    · exact move_config c k S hy
    · rfl
  · have e : innerMove c N k T = move c k T := if_pos (not_lt.1 hk)
    rw [e]
    have hs : ∀ y ∈ flipSet (c k).1 (c k).2, S.1 y = T.1 y := fun y hy =>
      hST y (flipSet_subset_sites c k hy)
    have keep : Keeps (c k).1 (c k).2 S.1 ↔ Keeps (c k).1 (c k).2 T.1 := by
      unfold Keeps
      rw [Finset.sum_congr rfl fun y hy => by rw [hs y hy]]
    have eg : gain S.1 (flipSet (c k).1 (c k).2) = gain T.1 (flipSet (c k).1 (c k).2) := by
      unfold gain
      exact Finset.sum_congr rfl fun y hy => by rw [hs y (Finset.mem_filter.1 hy).1]
    unfold move
    by_cases d : Keeps (c k).1 (c k).2 S.1
    · rw [if_pos d, if_pos (keep.1 d)]
      refine ⟨fun y hy => ?_, ?_⟩
      · change flipSites S.1 _ y = flipSites T.1 _ y
        unfold flipSites
        rw [hST y hy]
      · change S.2 + gain S.1 _ - S.2 = T.2 + gain T.1 _ - T.2
        rw [eg]
        omega
    · rw [if_neg d, if_neg fun e => d (keep.2 e)]
      exact ⟨hST, by omega⟩
  · unfold innerMove
    split_ifs
    · exact move_flux c k S far
    · rfl

/-- The growth rate of the damage. -/
noncomputable def damageRate (m : ℕ) : ℝ :=
  ((2 * m + 1 : ℕ) : ℝ) * Real.exp (2 * (m : ℝ)) * ((2 * m + 1) * (moveTypes m).card : ℕ) + 1

theorem damageRate_pos (m : ℕ) : 0 < damageRate m := by unfold damageRate; positivity

theorem card_sites_le (k : Fin (n + 1)) : (sites c k).card ≤ 2 * m + 1 := by
  rw [sites, Int.card_Icc]
  omega

theorem card_clocks_le (hinj : Function.Injective c) (hc : ∀ k, (c k).2 ∈ moveTypes m) (y : ℤ) :
    (Finset.univ.filter fun k => y ∈ sites c k).card ≤ (2 * m + 1) * (moveTypes m).card := by
  classical
  set E : Finset (ℤ × Lex (Pattern m)) := Finset.Icc (y - m) (y + m) ×ˢ moveTypes m with hE
  have h : (Finset.univ.filter fun k => y ∈ sites c k).card ≤ E.card := by
    refine Finset.card_le_card_of_injOn c (fun k hk => ?_) hinj.injOn
    have hk' := Finset.mem_Icc.1 (Finset.mem_filter.1 hk).2
    exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 (by omega), hc k⟩
  refine h.trans_eq ?_
  rw [hE, Finset.card_product, Int.card_Icc]
  congr 1
  omega

theorem sites_dist (k : Fin (n + 1)) :
    ∀ y ∈ sites c k, ∀ z ∈ sites c k, |(y : ℝ) - z| ≤ 2 * (m : ℝ) := by
  intro y hy z hz
  have hy' := Finset.mem_Icc.1 hy
  have hz' := Finset.mem_Icc.1 hz
  have h : |y - z| ≤ 2 * (m : ℤ) := abs_le.2 (by omega)
  exact_mod_cast h

/-- The box processes `N` and `N + 1` rarely differ on `[-L, L]`. -/
theorem measure_step_ne (hV : Admissible m V) {t : ℝ} (ht : 0 ≤ t) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : Config) (N : ℕ), clockLaw (Lex (Pattern m)) {ω | ¬ AgreeOn L (runFinite (generalRule m V) ω N t η)
      (runFinite (generalRule m V) ω (N + 1) t η)} ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ))) := by
  set r : ℝ := 2 * (m : ℝ) with hr
  set L' : ℝ := max L r with hL'
  set K := damageRate m with hK
  set A : ℝ := (2 * m + 1 : ℕ) * (2 * (moveTypes m).card : ℕ) * Real.exp r with hA
  have hK0 : 0 < K := damageRate_pos m
  have hd : 0 ≤ (generalRule m V).bound * t := mul_nonneg (bound_pos (V := V)).le ht
  have hE : 0 ≤ Real.exp (K * ((generalRule m V).bound * t)) - 1 :=
    sub_nonneg.2 (Real.one_le_exp (mul_nonneg hK0.le hd))
  refine ⟨Real.exp L' * (A / K * (Real.exp (K * ((generalRule m V).bound * t)) - 1)),
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (div_nonneg (by positivity) hK0.le) hE),
    fun η N => ?_⟩
  set c := boxClock m (N + 1) with hc
  have box := isBox m (N + 1)
  have hsupp : ∀ k, (c k).2 ∈ moveTypes m := fun k => ((box.mem (c k)).1 ⟨k, rfl⟩).2
  set src : Fin ((boxSet m (N + 1)).card - 1 + 1) → Prop := fun k => N < (c k).1.natAbs
    with hsrc
  set σ : ℝ := A * Real.exp (-(N : ℝ)) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hsources : ∑ k ∈ Finset.univ.filter (fun k => src k), siteWeight (sites c k) ≤ σ := by
    have hcard : (Finset.univ.filter fun k => src k).card ≤ 2 * (moveTypes m).card := by
      set E : Finset (ℤ × Lex (Pattern m)) := ({(N : ℤ) + 1, -((N : ℤ) + 1)} : Finset ℤ) ×ˢ
        moveTypes m with hE'
      have h : (Finset.univ.filter fun k => src k).card ≤ E.card := by
        refine Finset.card_le_card_of_injOn c (fun k hk => ?_) box.injective.injOn
        have h1 : N < (c k).1.natAbs := (Finset.mem_filter.1 hk).2
        have h2 := ((box.mem (c k)).1 ⟨k, rfl⟩).1
        refine Finset.mem_product.2 ⟨?_, hsupp k⟩
        rw [Finset.mem_insert, Finset.mem_singleton]
        omega
      refine h.trans ?_
      rw [hE', Finset.card_product]
      exact Nat.mul_le_mul_right _ Finset.card_le_two
    have hw : ∀ k ∈ Finset.univ.filter (fun k => src k),
        siteWeight (sites c k) ≤
        (2 * m + 1 : ℕ) * (Real.exp r * Real.exp (-(N : ℝ))) := by
      intro k hk
      have h1 : N < (c k).1.natAbs := (Finset.mem_filter.1 hk).2
      have hx : (N : ℝ) ≤ |((c k).1 : ℝ)| := by
        have : (N : ℤ) ≤ |(c k).1| := by rw [Int.abs_eq_natAbs]; omega
        exact_mod_cast this
      have hb : ∀ y ∈ sites c k, Real.exp (-|(y : ℝ)|) ≤ Real.exp r * Real.exp (-(N : ℝ)) := by
        intro y hy
        have h2 := sites_dist c k (c k).1 (Finset.mem_Icc.2 (by omega)) y hy
        have h3 := (abs_sub_abs_le_abs_sub (((c k).1 : ℤ) : ℝ) (y : ℝ)).trans h2
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_sites_le c k) (by positivity)
    refine (Finset.sum_le_card_nsmul _ _ _ hw).trans ?_
    rw [nsmul_eq_mul, hσ, hA]
    have h2 : ((Finset.univ.filter fun k => src k).card : ℝ) ≤ (2 * (moveTypes m).card : ℕ) := by
      exact_mod_cast hcard
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq ?_)
    ring
  have hstep : ∀ D, ∑ k, (siteWeight (spoil (sites c) src D k) - siteWeight D) ≤
      K * siteWeight D + σ := by
    intro D
    refine (step_bound (sites c) src r (2 * m + 1) ((2 * m + 1) * (moveTypes m).card)
      (card_sites_le c) (fun k _ => sites_dist c k) (card_clocks_le c box.injective hsupp) D).trans
      (add_le_add ?_ hsources)
    refine mul_le_mul_of_nonneg_right ?_ (siteWeight_nonneg _)
    rw [hK, damageRate, hr]
    exact le_add_of_nonneg_right zero_le_one
  set bad : Set (Waits ((boxSet m (N + 1)).card - 1)) :=
    {w | ∃ l, Hist ((generalRule m V).bound * t) l w ∧
      ∃ y ∈ damage (sites c) src l, |(y : ℝ)| ≤ L'} with hbad
  have hm := measure_damage_le (sites c) src hK0 hσ0 hstep hd L'
  have hmp := measurePreserving_pick c box.injective
  have good : ∀ᵐ ω ∂(clockLaw (Lex (Pattern m))), ω ∈ {ω | ¬ AgreeOn L (runFinite (generalRule m V) ω N t η)
      (runFinite (generalRule m V) ω (N + 1) t η)} → ω ∈ pick c ⁻¹' bad := by
    filter_upwards [hmp.quasiMeasurePreserving.ae ae_positive,
      hmp.quasiMeasurePreserving.ae (ae_exists_hist hd)] with ω hpos ⟨l, hl⟩ hne
    refine ⟨l, hl, ?_⟩
    by_contra hcon
    push_neg at hcon
    apply hne
    have e1 := runFinite_inner c hV (N := N) hsupp
      (fun z hz hs => (box.mem z).2 ⟨hz.trans (Nat.le_succ N), hs⟩) ω hpos hl η
    have e2 := runFinite_eq c hV box ω hpos hl η
    have h := agree_of_damage c N (accept V c) l (marks l (pick c ω)) (η, 0)
      (length_marks l (pick c ω))
    rw [e1, e2]
    refine ⟨fun y hy => (h.1 y fun hD => ?_).symm, (h.2 fun y hD => ?_).symm⟩
    · exact absurd (hy.trans (le_max_left _ _)) (not_le.2 (hcon y hD))
    · have h1 := (le_max_right L r).trans_lt (hcon y hD)
      have h2 : (m : ℝ) < |(y : ℝ)| := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        rw [hr] at h1
        linarith
      exact_mod_cast h2
  refine (measure_mono_ae good).trans ?_
  refine (hmp.measure_preimage_le bad).trans (hm.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  rw [hσ]
  ring

/-- **Harris.** Almost surely the box processes stop changing on every interval. -/
theorem ae_eventually_step (hV : Admissible m V) (η : Config) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂(clockLaw (Lex (Pattern m))), ∀ L : ℕ, ∀ᶠ N in atTop,
      AgreeOn L (runFinite (generalRule m V) ω N t η) (runFinite (generalRule m V) ω (N + 1) t η) := by
  rw [ae_all_iff]
  intro L
  obtain ⟨C, C0, h⟩ := measure_step_ne hV ht L
  have h := h η
  have hfin : ∑' N : ℕ, clockLaw (Lex (Pattern m)) {ω | ¬ AgreeOn L (runFinite (generalRule m V) ω N t η)
      (runFinite (generalRule m V) ω (N + 1) t η)} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => mul_nonneg C0 (Real.exp_pos _).le)
      (summable_exp_neg.mul_left C)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with N hN
  exact not_not.1 hN

/-- The state differs from the box process `N` only rarely. -/
theorem measure_state_ne (hV : Admissible m V) {t : ℝ} (ht : 0 ≤ t) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : Config) (N : ℕ), clockLaw (Lex (Pattern m)) {ω | ¬ AgreeOn L (runFinite (generalRule m V) ω N t η)
      (state (generalRule m V) ω t η)} ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ))) := by
  obtain ⟨C, C0, h⟩ := measure_step_ne hV ht L
  have hs := summable_exp_neg
  set S : ℝ := ∑' M : ℕ, Real.exp (-(M : ℝ)) with hS
  have S0 : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨C * S, mul_nonneg C0 S0, fun η N => ?_⟩
  have sub : ∀ᵐ ω ∂(clockLaw (Lex (Pattern m))), ω ∈ {ω | ¬ AgreeOn L (runFinite (generalRule m V) ω N t η)
        (state (generalRule m V) ω t η)} →
      ω ∈ ⋃ M : ℕ, {ω | ¬ AgreeOn L (runFinite (generalRule m V) ω (N + M) t η)
        (runFinite (generalRule m V) ω (N + M + 1) t η)} := by
    filter_upwards [ae_eventually_step hV η ht] with ω hω hne
    by_contra hc
    simp only [mem_iUnion, not_exists, mem_setOf_eq, not_not] at hc
    refine hne (limUnder_agree (r := fun N => runFinite (generalRule m V) ω N t η) hω L N
      fun K hK => ?_)
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hK
    exact hc M
  refine (measure_mono_ae sub).trans ((measure_iUnion_le _).trans ?_)
  refine (ENNReal.tsum_le_tsum fun M => h η (N + M)).trans ?_
  have e : ∀ M : ℕ, C * Real.exp (-((N + M : ℕ) : ℝ)) =
      C * Real.exp (-(N : ℝ)) * Real.exp (-(M : ℝ)) := by
    intro M
    rw [mul_assoc, ← Real.exp_add]
    push_cast
    ring_nf
  simp only [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun M => mul_nonneg (mul_nonneg C0 (Real.exp_pos _).le)
    (Real.exp_pos _).le) (hs.mul_left _), tsum_mul_left, ← hS]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end FiniteRangeExclusion.Bridge.Dep
