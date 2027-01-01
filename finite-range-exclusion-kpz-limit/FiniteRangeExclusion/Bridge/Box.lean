/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Challenge
public import FiniteRangeExclusion.Bridge.Positions
public import FiniteRangeExclusion.Bridge.Chain

/-!
# The clocks of a finite set, taken from the marks of the graphical construction

For a finite set `C` of clocks (place and jump) the waiting times and marks of these clocks have
the law `waitLaw` (`measurePreserving_pick`). The rings of the box process `runFinite` are the
rings of such a set, in the same order.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Bridge

/-! ## Taking finitely many clocks -/

theorem map_infinitePi_of_injective {ι κ α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : κ → ι} (hf : Function.Injective f) :
    (Measure.infinitePi fun _ : ι => μ).map (fun ω k => ω (f k)) =
      Measure.infinitePi fun _ : κ => μ := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hm : Measurable fun ω : ι → α => fun k => ω (f k) :=
    Measurable.of_eval fun k => measurable_pi_apply (f k)
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i hi => ht i hi)]
  set t' : ι → Set α := fun i => ⋂ k ∈ s, ⋂ (_ : f k = i), t k with ht'
  have hval : ∀ k ∈ s, t' (f k) = t k := by
    intro k hk
    ext x
    simp only [ht', mem_iInter]
    exact ⟨fun h => h k hk rfl, fun h k' _ e => hf e ▸ h⟩
  have e : (fun ω : ι → α => fun k => ω (f k)) ⁻¹' Set.pi s t = Set.pi (s.image f) t' := by
    ext ω
    simp only [mem_preimage, Set.mem_pi, Finset.coe_image, Set.forall_mem_image]
    exact forall₂_congr fun k hk => by rw [hval k hk]
  have hm' : ∀ i ∈ s.image f, MeasurableSet (t' i) := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
    rw [hval k hk]
    exact ht k hk
  rw [e, Measure.infinitePi_pi _ hm', Finset.prod_image fun _ _ _ _ h => hf h]
  exact Finset.prod_congr rfl fun k hk => by rw [hval k hk]

variable {n : ℕ} (c : Fin (n + 1) → ℤ × ℤ)

/-- The waiting times and marks of the clocks `c k` (place, jump). -/
def pick (ω : Marks ℤ) : Waits n := fun k m => ω ((c k).1, (c k).2, m)

theorem measurable_pick : Measurable (pick c) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _

theorem measurePreserving_pick (hc : Function.Injective c) :
    MeasurePreserving (pick c) (clockLaw ℤ) (waitLaw n) := by
  refine ⟨measurable_pick c, ?_⟩
  set f : Fin (n + 1) × ℕ → ℤ × ℤ × ℕ := fun q => ((c q.1).1, (c q.1).2, q.2) with hf
  have finj : Function.Injective f := by
    rintro ⟨k, m⟩ ⟨k', m'⟩ h
    simp only [hf, Prod.mk.injEq] at h
    rw [hc (Prod.ext h.1 h.2.1), h.2.2]
  have h1 : (clockLaw ℤ).map (fun ω q => ω (f q)) =
      Measure.infinitePi fun _ : Fin (n + 1) × ℕ => oneLaw :=
    map_infinitePi_of_injective oneLaw finj
  have hm1 : Measurable fun ω : Marks ℤ => fun q => ω (f q) :=
    Measurable.of_eval fun q => measurable_pi_apply (f q)
  have hm2 : Measurable fun w : Fin (n + 1) × ℕ → ℝ × unitInterval =>
      fun k m => w (k, m) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
  have e : pick c = (fun w : Fin (n + 1) × ℕ → ℝ × unitInterval => fun k m => w (k, m)) ∘
      fun ω q => ω (f q) := rfl
  rw [e, ← Measure.map_map hm2 hm1, h1]
  unfold waitLaw
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm2 (MeasurableSet.univ_pi hs)]
  -- independence of the blocks
  have key : ∀ k : Fin (n + 1), ∀ w : Fin (n + 1) × ℕ → ℝ × unitInterval,
      (fun m => w (k, m)) = w ∘ fun m => (k, m) := fun _ _ => rfl
  have hind : iIndepFun (fun (k : Fin (n + 1)) (w : Fin (n + 1) × ℕ → ℝ × unitInterval) =>
      fun m => w (k, m)) (Measure.infinitePi fun _ : Fin (n + 1) × ℕ => oneLaw) := by
    have h0 : iIndepFun (fun (q : Fin (n + 1) × ℕ) (w : Fin (n + 1) × ℕ → ℝ × unitInterval) =>
        w q) (Measure.infinitePi fun _ : Fin (n + 1) × ℕ => oneLaw) :=
      iIndepFun_infinitePi (P := fun _ : Fin (n + 1) × ℕ => oneLaw)
        (X := fun _ x => x) fun _ => measurable_id
    exact iIndepFun.curry (fun q => measurable_pi_apply q) h0
  have e2 : (fun w : Fin (n + 1) × ℕ → ℝ × unitInterval => fun k m => w (k, m)) ⁻¹'
      Set.univ.pi s = ⋂ k ∈ (Finset.univ : Finset (Fin (n + 1))),
        (fun w : Fin (n + 1) × ℕ → ℝ × unitInterval => fun m => w (k, m)) ⁻¹' s k := by
    ext w; simp [Set.mem_pi]
  rw [e2, hind.measure_inter_preimage_eq_mul Finset.univ fun k _ => hs k]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hmk : Measurable fun w : Fin (n + 1) × ℕ → ℝ × unitInterval => fun m => w (k, m) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hk : (Measure.infinitePi fun _ : Fin (n + 1) × ℕ => oneLaw).map
      (fun w m => w (k, m)) = clockSeq :=
    map_infinitePi_of_injective oneLaw fun m m' h => (Prod.mk.inj h).2
  rw [← Measure.map_apply hmk (hs k), hk]

/-! ## The rings of a box -/

/-- The acceptance probability of a ring of the jump `v`. -/
noncomputable def accept (p : ℤ →₀ ℝ≥0) (k : Fin (n + 1)) : ℝ :=
  (p (c k).2 : ℝ) / (exclusion p).bound

open Classical in
/-- The jump of clock `k`, if it is possible. -/
noncomputable def jumpMove (k : Fin (n + 1)) (S : Config × ℤ) : Config × ℤ :=
  if S.1 (c k).1 = true ∧ S.1 ((c k).1 + (c k).2) = false then
    (flipSites S.1 {(c k).1, (c k).1 + (c k).2}, S.2 + gain S.1 {(c k).1, (c k).1 + (c k).2})
  else S

/-- The ring of the clock `q.1` with the number `q.2`. -/
noncomputable def ringOf (p : ℤ →₀ ℝ≥0) (ω : Marks ℤ) (q : Fin (n + 1) × ℕ) : Ring ℤ :=
  toLex (ringTime (exclusion p) ω (c q.1).1 (c q.1).2 q.2,
    toLex ((c q.1).1, toLex ((c q.1).2, q.2)))

theorem ringTime_eq (p : ℤ →₀ ℝ≥0) (ω : Marks ℤ) (q : Fin (n + 1) × ℕ) :
    ringTime (exclusion p) ω (c q.1).1 (c q.1).2 q.2 =
      timeOf (pick c ω) q / (exclusion p).bound := rfl

theorem bound_pos {p : ℤ →₀ ℝ≥0} (hp : p.support.Nonempty) : 0 < (exclusion p).bound := by
  change (0 : ℝ) < ∑ v ∈ p.support, (p v : ℝ)
  exact Finset.sum_pos (fun v hv => NNReal.coe_pos.2 (pos_iff_ne_zero.2
    (Finsupp.mem_support_iff.1 hv))) hp

theorem accept_mem (p : ℤ →₀ ℝ≥0) (k : Fin (n + 1)) : 0 ≤ accept c p k ∧ accept c p k ≤ 1 := by
  have h0 : (0 : ℝ) ≤ (exclusion p).bound := Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _
  refine ⟨div_nonneg (NNReal.coe_nonneg _) h0, div_le_one_of_le₀ ?_ h0⟩
  by_cases h : (c k).2 ∈ p.support
  · exact Finset.single_le_sum (f := fun v => (p v : ℝ)) (fun v _ => NNReal.coe_nonneg _) h
  · rw [Finsupp.notMem_support_iff.1 h]
    exact h0

open Classical in
theorem ringStep_ringOf {p : ℤ →₀ ℝ≥0} (hp : p.support.Nonempty) (ω : Marks ℤ)
    (q : Fin (n + 1) × ℕ) (S : Config × ℤ) :
    ringStep (exclusion p) ω S (ringOf c p ω q) =
      step (accept c p) (jumpMove c) q.1 (pick c ω q.1 q.2).2 S := by
  have hB := bound_pos hp
  set x := (c q.1).1 with hx
  set v := (c q.1).2 with hv
  set U : ℝ := ((pick c ω q.1 q.2).2 : ℝ) with hU
  have U0 : 0 ≤ U := (pick c ω q.1 q.2).2.2.1
  have cond : (U * (exclusion p).bound <
        (exclusion p).rate v (fun y => S.1 (x + y))) ↔
      (U < accept c p q.1 ∧ S.1 x = true ∧ S.1 (x + v) = false) := by
    change (U * (exclusion p).bound <
      if S.1 (x + 0) = true ∧ S.1 (x + v) = false then (p v : ℝ) else 0) ↔ _
    rw [add_zero]
    by_cases h : S.1 x = true ∧ S.1 (x + v) = false
    · rw [if_pos h, and_iff_left h]
      exact (lt_div_iff₀ hB).symm
    · rw [if_neg h, iff_false_intro h, and_false, iff_false, not_lt]
      exact mul_nonneg U0 hB.le
  have himg : ((exclusion p).flip v).image (fun d => x + d) = {x, x + v} := by
    change ({0, v} : Finset ℤ).image (fun d => x + d) = _
    rw [Finset.image_insert, Finset.image_singleton, add_zero]
  change (if U * (exclusion p).bound < (exclusion p).rate v (fun y => S.1 (x + y)) then
      (flipSites S.1 (((exclusion p).flip v).image fun d => x + d),
        S.2 + gain S.1 (((exclusion p).flip v).image fun d => x + d)) else S) =
    if U < accept c p q.1 then jumpMove c q.1 S else S
  rw [himg]
  unfold jumpMove
  rw [← hx, ← hv]
  by_cases h1 : U < accept c p q.1
  · rw [if_pos h1]
    refine if_congr ?_ rfl rfl
    rw [cond, and_iff_right h1]
  · rw [if_neg h1, if_neg (fun h => h1 (cond.1 h).1)]

/-- The clocks `c` are those of the places `x` with `|x| ≤ N` and the jumps of `p`. -/
structure IsBox (p : ℤ →₀ ℝ≥0) (N : ℕ) : Prop where
  injective : Function.Injective c
  mem : ∀ z : ℤ × ℤ, (∃ k, c k = z) ↔ z.1.natAbs ≤ N ∧ z.2 ∈ p.support

/-- **The box process is the run along the rings.** -/
theorem runFinite_eq {p : ℤ →₀ ℝ≥0} (hp : p.support.Nonempty) {N : ℕ} (hc : IsBox c p N)
    (ω : Marks ℤ) (hpos : Positive (pick c ω)) {t : ℝ} {l : List (Fin (n + 1))}
    (h : Hist ((exclusion p).bound * t) l (pick c ω)) (η : Config) :
    runFinite (exclusion p) ω N t η =
      runW (accept c p) (jumpMove c) l (marks l (pick c ω)) (η, 0) := by
  classical
  have hB := bound_pos hp
  set L := (positions l).map (ringOf c p ω) with hL
  have hlt : L.Pairwise (· < ·) := by
    refine List.pairwise_map.2 ((pairwise_positions hpos h).imp fun {q q'} hq => ?_)
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
    rw [ringTime_eq, ringTime_eq]
    exact div_lt_div_of_pos_right hq hB
  have hset : ringSet (exclusion p) ω N t = (L.toFinset : Set (Ring ℤ)) := by
    ext e
    simp only [ringSet, mem_setOf_eq, List.coe_toFinset, hL, List.mem_map]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨k, hk⟩ := (hc.mem (e.place, e.type)).2 ⟨h3, h4⟩
      have hk1 : (c k).1 = e.place := by rw [hk]
      have hk2 : (c k).2 = e.type := by rw [hk]
      refine ⟨(k, e.number), ?_, ?_⟩
      · rw [mem_positions hpos h]
        rw [h1] at h2
        have := ringTime_eq c p ω (k, e.number)
        simp only [hk1, hk2] at this
        rw [this, div_le_iff₀ hB] at h2
        linarith
      · unfold ringOf
        simp only [hk1, hk2]
        rw [← h1]
        rfl
    · rintro ⟨q, hq, rfl⟩
      rw [mem_positions hpos h] at hq
      have hm := (hc.mem (c q.1)).1 ⟨q.1, rfl⟩
      refine ⟨rfl, ?_, hm.1, hm.2⟩
      change ringTime (exclusion p) ω (c q.1).1 (c q.1).2 q.2 ≤ t
      rw [ringTime_eq, div_le_iff₀ hB]
      linarith
  have hr : rings (exclusion p) ω N t = L.toFinset := by
    unfold rings
    have hf : (ringSet (exclusion p) ω N t).Finite := by
      rw [hset]; exact L.toFinset.finite_toSet
    rw [dif_pos hf]
    apply Finset.coe_injective
    rw [hf.coe_toFinset, hset]
  have hsort : (rings (exclusion p) ω N t).sort (· ≤ ·) = L := by
    rw [hr]
    exact (List.toFinset_sort (· ≤ ·) (hlt.imp fun h => ne_of_lt h)).2 (hlt.imp fun h => le_of_lt h)
  unfold runFinite
  rw [hsort, hL, List.foldl_map, ← foldl_positions]
  congr 1
  funext S q
  exact ringStep_ringOf c hp ω q S

end FiniteRangeExclusion.Bridge
