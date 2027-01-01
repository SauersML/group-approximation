/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Bridge.Box
public import FiniteRangeExclusion.Bridge.Damage

/-!
# Harris: the process on the line

The box processes `runFinite` with `N` and `N + 1` differ in the middle only if a difference
travels from the boundary, which is exponentially unlikely in `N`. So almost surely they stop
changing there, and `state` is this limit (`ae_eventually_state`); moreover `state` and the box
process `N` differ in the middle with probability at most `C e^{-N}` (`measure_state_ne`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace FiniteRangeExclusion.Bridge

variable {p : ℤ →₀ ℝ≥0}

/-- A bound for the length of the jumps. -/
def range (p : ℤ →₀ ℝ≥0) : ℕ := p.support.sup Int.natAbs

theorem natAbs_le_range {v : ℤ} (h : v ∈ p.support) : v.natAbs ≤ range p :=
  Finset.le_sup (f := Int.natAbs) h

/-! ## The clocks of a box -/

/-- The clocks of the box `|x| ≤ N`. -/
def boxSet (p : ℤ →₀ ℝ≥0) (N : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) N ×ˢ p.support

theorem boxSet_card (hp : p.support.Nonempty) (N : ℕ) :
    (boxSet p N).card = (boxSet p N).card - 1 + 1 := by
  have : 0 < (boxSet p N).card :=
    Finset.card_pos.2 ((Finset.nonempty_Icc.2 (by omega)).product hp)
  omega

/-- A numbering of the clocks of the box. -/
noncomputable def boxClock (hp : p.support.Nonempty) (N : ℕ) :
    Fin ((boxSet p N).card - 1 + 1) → ℤ × ℤ :=
  fun k => ((boxSet p N).equivFin.symm (Fin.cast (boxSet_card hp N).symm k)).1

theorem isBox (hp : p.support.Nonempty) (N : ℕ) : IsBox (boxClock hp N) p N := by
  refine ⟨fun a b h => ?_, fun z => ?_⟩
  · have := (boxSet p N).equivFin.symm.injective (Subtype.ext h)
    exact Fin.ext (by simpa [Fin.ext_iff] using this)
  · have mem : z ∈ boxSet p N ↔ z.1.natAbs ≤ N ∧ z.2 ∈ p.support := by
      simp only [boxSet, Finset.mem_product, Finset.mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
    rw [← mem]
    constructor
    · rintro ⟨k, rfl⟩
      exact ((boxSet p N).equivFin.symm _).2
    · intro h
      refine ⟨Fin.cast (boxSet_card hp N) ((boxSet p N).equivFin ⟨z, h⟩), ?_⟩
      simp [boxClock]

/-! ## The smaller box inside the larger one -/

variable {n : ℕ} (c : Fin (n + 1) → ℤ × ℤ)

/-- The jumps of the places `|x| ≤ N` only. -/
noncomputable def innerMove (N : ℕ) (k : Fin (n + 1)) (S : Config × ℤ) : Config × ℤ :=
  if (c k).1.natAbs ≤ N then jumpMove c k S else S

theorem rings_eq_of_hist (hp : p.support.Nonempty) {N : ℕ} (hc : IsBox c p N) (ω : Marks ℤ)
    (hpos : Positive (pick c ω)) {t : ℝ} {l : List (Fin (n + 1))}
    (h : Hist ((exclusion p).bound * t) l (pick c ω)) :
    (rings (exclusion p) ω N t).sort (· ≤ ·) = (positions l).map (ringOf c p ω) := by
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
  rw [hr]
  exact (List.toFinset_sort (· ≤ ·) (hlt.imp fun h => ne_of_lt h)).2 (hlt.imp fun h => le_of_lt h)

/-- The box process `N`, written with the clocks of a larger box. -/
theorem runFinite_inner (hp : p.support.Nonempty) {N M : ℕ} (hNM : N ≤ M) (hc : IsBox c p M)
    (ω : Marks ℤ) (hpos : Positive (pick c ω)) {t : ℝ} {l : List (Fin (n + 1))}
    (h : Hist ((exclusion p).bound * t) l (pick c ω)) (η : Config) :
    runFinite (exclusion p) ω N t η =
      runW (accept c p) (innerMove c N) l (marks l (pick c ω)) (η, 0) := by
  classical
  have hM := rings_eq_of_hist c hp hc ω hpos h
  set L := (positions l).map (ringOf c p ω) with hL
  have hfin : ∀ K, K ≤ M → rings (exclusion p) ω K t =
      L.toFinset.filter fun e => e.place.natAbs ≤ K := by
    intro K hK
    have hMfin : (ringSet (exclusion p) ω M t).Finite := by
      have : ringSet (exclusion p) ω M t = (L.toFinset : Set (Ring ℤ)) := by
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
            rw [this, div_le_iff₀ (bound_pos hp)] at h2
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
          rw [ringTime_eq, div_le_iff₀ (bound_pos hp)]
          linarith
      rw [this]; exact L.toFinset.finite_toSet
    have hMset : L.toFinset = hMfin.toFinset := by
      have : rings (exclusion p) ω M t = hMfin.toFinset := by unfold rings; rw [dif_pos hMfin]
      rw [← this, ← hM, Finset.sort_toFinset]
    have hsub : ringSet (exclusion p) ω K t =
        {e | e ∈ ringSet (exclusion p) ω M t ∧ e.place.natAbs ≤ K} := by
      ext e
      simp only [ringSet, mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨h1, h2, h3.trans hK, h4⟩, h3⟩
      · rintro ⟨⟨h1, h2, _, h4⟩, h3⟩
        exact ⟨h1, h2, h3, h4⟩
    have hKfin : (ringSet (exclusion p) ω K t).Finite :=
      hMfin.subset fun e he => (hsub ▸ he).1
    unfold rings
    rw [dif_pos hKfin]
    ext e
    rw [hKfin.mem_toFinset, Finset.mem_filter, hMset, hMfin.mem_toFinset, hsub]
    rfl
  have hsorted : L.Pairwise (· ≤ ·) ∧ L.Nodup := by
    have := Finset.pairwise_sort (rings (exclusion p) ω M t) (· ≤ ·)
    have nd := Finset.sort_nodup (rings (exclusion p) ω M t) (· ≤ ·)
    rw [hM] at this nd
    exact ⟨this, nd⟩
  have hsort : (rings (exclusion p) ω N t).sort (· ≤ ·) =
      L.filter fun e => e.place.natAbs ≤ N := by
    rw [hfin N hNM]
    have e : L.toFinset.filter (fun e => e.place.natAbs ≤ N) =
        (L.filter fun e => e.place.natAbs ≤ N).toFinset := by
      rw [List.toFinset_filter]
      simp
    rw [e]
    exact (List.toFinset_sort (· ≤ ·) (hsorted.2.filter _)).2 (hsorted.1.filter _)
  unfold runFinite
  rw [hsort, List.foldl_filter, hL, List.foldl_map, ← foldl_positions]
  congr 1
  funext S q
  have hplace : (ringOf c p ω q).place = (c q.1).1 := rfl
  simp only [hplace, decide_eq_true_eq]
  rw [ringStep_ringOf c hp]
  unfold step innerMove
  by_cases h1 : (c q.1).1.natAbs ≤ N <;> simp [h1]

/-! ## Two families of moves with the same rings -/

/-- The two sites of a clock. -/
def sites (k : Fin (n + 1)) : Finset ℤ := {(c k).1, (c k).1 + (c k).2}

theorem jumpMove_config (k : Fin (n + 1)) (S : Config × ℤ) {y : ℤ} (hy : y ∉ sites c k) :
    (jumpMove c k S).1 y = S.1 y := by
  unfold jumpMove
  split
  · exact if_neg hy
  · rfl

/-- A jump that stays away from `0` does not change the flux. -/
theorem jumpMove_flux (k : Fin (n + 1)) (S : Config × ℤ) {r : ℤ} (hr : |(c k).2| ≤ r)
    (hx : ∀ y ∈ sites c k, r < |y|) : (jumpMove c k S).2 = S.2 := by
  unfold jumpMove
  split
  case isFalse => rfl
  case isTrue h =>
    obtain ⟨h1, h2⟩ := h
    set x := (c k).1
    set v := (c k).2
    have a1 : r < |x| := hx x (Finset.mem_insert_self _ _)
    have a2 : r < |x + v| := hx (x + v) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hne : x ≠ x + v := by
      intro e
      rw [← e, h1] at h2
      exact Bool.noConfusion h2
    have hsame : (0 ≤ x ↔ 0 ≤ x + v) := by
      rw [lt_abs] at a1 a2
      rw [abs_le] at hr
      constructor <;> intro <;> omega
    have : gain S.1 {x, x + v} = 0 := by
      unfold gain
      rw [Finset.filter_insert, Finset.filter_singleton]
      by_cases h0 : 0 ≤ x
      · rw [if_pos h0, if_pos (hsame.1 h0),
          Finset.sum_insert (by simpa using hne), Finset.sum_singleton, h1, h2]
        simp
      · rw [if_neg h0, if_neg (fun h => h0 (hsame.2 h)), Finset.sum_empty]
    change S.2 + gain S.1 {x, x + v} = S.2
    rw [this, add_zero]

/-- Outside the damage the configurations agree, and the fluxes agree while the damage is away
from `0`. -/
theorem agree_of_damage (hc : ∀ k, (c k).2 ∈ p.support) (N : ℕ) (a : Fin (n + 1) → ℝ)
    (l : List (Fin (n + 1))) (v : List unitInterval) (x : Config × ℤ) (hl : v.length = l.length) :
    let D := damage (sites c) (fun k => N < (c k).1.natAbs) l
    (∀ y ∉ D, (runW a (jumpMove c) l v x).1 y = (runW a (innerMove c N) l v x).1 y) ∧
      ((∀ y ∈ D, (range p : ℤ) < |y|) →
        (runW a (jumpMove c) l v x).2 = (runW a (innerMove c N) l v x).2) := by
  -- a relation preserved by every ring
  suffices H : ∀ (l : List (Fin (n + 1))) (v : List unitInterval) (D : Finset ℤ)
      (S T : Config × ℤ), v.length = l.length → (∀ y ∉ D, S.1 y = T.1 y) →
      ((∀ y ∈ D, (range p : ℤ) < |y|) → S.2 = T.2) →
      let D' := l.foldl (spoil (sites c) fun k => N < (c k).1.natAbs) D
      (∀ y ∉ D', (runW a (jumpMove c) l v S).1 y = (runW a (innerMove c N) l v T).1 y) ∧
        ((∀ y ∈ D', (range p : ℤ) < |y|) →
          (runW a (jumpMove c) l v S).2 = (runW a (innerMove c N) l v T).2) from
    H l v ∅ x x hl (fun _ _ => rfl) (fun _ => rfl)
  intro l
  induction l with
  | nil =>
    intro v D S T _ h1 h2
    exact ⟨h1, h2⟩
  | cons k l ih =>
    intro v D S T hlen h1 h2
    cases v with
    | nil => simp at hlen
    | cons u v =>
      simp only [runW, List.foldl_cons]
      have hr : |(c k).2| ≤ (range p : ℤ) := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast natAbs_le_range (hc k)
      refine ih v _ _ _ (by simpa using hlen) ?_ ?_
      all_goals unfold spoil step innerMove
      all_goals by_cases hs : N < (c k).1.natAbs ∨ ¬ Disjoint (sites c k) D
      all_goals first | rw [if_pos hs] | rw [if_neg hs]
      · intro y hy
        rw [Finset.mem_union, not_or] at hy
        have e1 : ∀ W : Config × ℤ,
            (if (u : ℝ) < a k then jumpMove c k W else W).1 y = W.1 y := by
          intro W
          split
          · exact jumpMove_config c k W hy.2
          · rfl
        have e2 : (if (u : ℝ) < a k then (if (c k).1.natAbs ≤ N then jumpMove c k T else T)
            else T).1 y = T.1 y := by
          split
          · split
            · exact jumpMove_config c k T hy.2
            · rfl
          · rfl
        rw [e1, e2]
        exact h1 y hy.1
      · rw [not_or, not_not, not_lt] at hs
        have hx : (c k).1 ∉ D := Finset.disjoint_left.1 hs.2 (Finset.mem_insert_self _ _)
        have hxv : (c k).1 + (c k).2 ∉ D := Finset.disjoint_left.1 hs.2
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        intro y hy
        rw [if_pos hs.1]
        split
        · unfold jumpMove
          rw [h1 _ hx, h1 _ hxv]
          split
          · change (flipSites S.1 _) y = (flipSites T.1 _) y
            unfold flipSites
            rw [h1 y hy]
          · exact h1 y hy
        · exact h1 y hy
      · intro hD
        have hk : ∀ y ∈ sites c k, (range p : ℤ) < |y| := fun y hy =>
          hD y (Finset.mem_union_right _ hy)
        have e1 : ∀ W : Config × ℤ,
            (if (u : ℝ) < a k then jumpMove c k W else W).2 = W.2 := by
          intro W
          split
          · exact jumpMove_flux c k W hr hk
          · rfl
        have e2 : (if (u : ℝ) < a k then (if (c k).1.natAbs ≤ N then jumpMove c k T else T)
            else T).2 = T.2 := by
          split
          · split
            · exact jumpMove_flux c k T hr hk
            · rfl
          · rfl
        rw [e1, e2]
        exact h2 fun y hy => hD y (Finset.mem_union_left _ hy)
      · rw [not_or, not_not, not_lt] at hs
        intro hD
        have hx : (c k).1 ∉ D := Finset.disjoint_left.1 hs.2 (Finset.mem_insert_self _ _)
        have hxv : (c k).1 + (c k).2 ∉ D := Finset.disjoint_left.1 hs.2
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have e := h2 hD
        rw [if_pos hs.1]
        split
        · unfold jumpMove
          rw [h1 _ hx, h1 _ hxv]
          split
          · have hg : gain S.1 {(c k).1, (c k).1 + (c k).2} =
                gain T.1 {(c k).1, (c k).1 + (c k).2} := by
              unfold gain
              refine Finset.sum_congr rfl fun y hy => ?_
              have : y ∈ sites c k := (Finset.mem_filter.1 hy).1
              rw [h1 y (Finset.disjoint_left.1 hs.2 this)]
            change S.2 + _ = T.2 + _
            rw [hg, e]
          · exact e
        · exact e

theorem length_marks {m : ℕ} (l : List (Fin (m + 1))) (ω : Waits m) :
    (marks l ω).length = l.length := by
  induction l generalizing ω with
  | nil => rfl
  | cons k l ih => simp [marks, ih]

/-! ## The probability -/

/-- The box processes `N` and `M ≥ N` agree on `[-L, L]`, with the flux. -/
def AgreeOn (L : ℝ) (S T : Config × ℤ) : Prop :=
  (∀ y : ℤ, |(y : ℝ)| ≤ L → S.1 y = T.1 y) ∧ S.2 = T.2

/-- The growth rate of the damage. -/
noncomputable def damageRate (p : ℤ →₀ ℝ≥0) : ℝ :=
  2 * Real.exp (range p) * (2 * p.support.card : ℕ) + 1

theorem damageRate_pos (p : ℤ →₀ ℝ≥0) : 0 < damageRate p := by unfold damageRate; positivity

end FiniteRangeExclusion.Bridge
