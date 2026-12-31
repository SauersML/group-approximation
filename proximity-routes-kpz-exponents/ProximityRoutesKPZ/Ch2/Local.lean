/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.LinearBound

/-!
# Chapter 2, (1.1): the linear bound for all vertices near two places

One event of exponentially small probability bounds the routes between all vertices within
distance `1` of the two places, and the points nearest to them. This is the proof of Theorem 1
of Part 1 with the two places surrounded by their nine squares.
-/

@[expose] public section

set_option autoImplicit false

open Set Relation Metric MeasureTheory ProbabilityTheory Filter
open ProximityRoutesKPZ.Grid
open scoped ENNReal Nat Topology

namespace ProximityRoutesKPZ
namespace Linear

/-! ### Grown sets -/

/-- The nine squares next to a square. -/
def nbList (b : ℤ × ℤ) : List (ℤ × ℤ) :=
  [(b.1 - 1, b.2 - 1), (b.1 - 1, b.2), (b.1 - 1, b.2 + 1), (b.1, b.2 - 1), (b.1, b.2),
    (b.1, b.2 + 1), (b.1 + 1, b.2 - 1), (b.1 + 1, b.2), (b.1 + 1, b.2 + 1)]

lemma length_nbList (b : ℤ × ℤ) : (nbList b).length = 9 := rfl

lemma mem_nbList {b q : ℤ × ℤ} (h : Near 1 b q) : q ∈ nbList b := by
  obtain ⟨h1, h2⟩ := h
  rw [Nat.cast_one, abs_le] at h1 h2
  obtain ⟨q1, q2⟩ := q
  dsimp only at h1 h2
  have e1 : q1 = b.1 - 1 ∨ q1 = b.1 ∨ q1 = b.1 + 1 := by omega
  have e2 : q2 = b.2 - 1 ∨ q2 = b.2 ∨ q2 = b.2 + 1 := by omega
  rcases e1 with rfl | rfl | rfl <;> rcases e2 with rfl | rfl | rfl <;> simp [nbList]

lemma near_of_mem_nbList {b p q : ℤ × ℤ} (hp : p ∈ nbList b) (hq : q ∈ nbList b) : Near 5 p q := by
  have key : ∀ r ∈ nbList b, |r.1 - b.1| ≤ 1 ∧ |r.2 - b.2| ≤ 1 := by
    intro r hr
    simp only [nbList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      constructor <;> rw [abs_le] <;> constructor <;> dsimp only <;> omega
  obtain ⟨a1, a2⟩ := key p hp
  obtain ⟨b1, b2⟩ := key q hq
  rw [abs_le] at a1 a2 b1 b2
  constructor <;> rw [abs_le] <;> push_cast <;> omega

lemma chain_nbList (a c : ℤ × ℤ) (l : List (ℤ × ℤ)) (hl : l.IsChain (Near 5))
    (hh : l.head? = some a) (ht : l.getLast? = some c) :
    (a :: (nbList a ++ l ++ nbList c)).IsChain (Near 5) := by
  have self : ∀ b : ℤ × ℤ, b ∈ nbList b := fun b => mem_nbList (near_refl _ _)
  have hn : ∀ b : ℤ × ℤ, (nbList b).IsChain (Near 5) := fun b =>
    (List.pairwise_of_forall_mem_list fun _ hp _ hq => near_of_mem_nbList hp hq).isChain
  have h1 : (nbList a ++ l).IsChain (Near 5) := by
    refine List.isChain_append.2 ⟨hn a, hl, fun x hx y hy => ?_⟩
    rw [hh, Option.mem_some_iff] at hy
    subst hy
    exact near_of_mem_nbList (List.mem_of_getLast? hx) (self a)
  have hne : l ≠ [] := by
    rintro rfl
    simp at hh
  have h2 : (nbList a ++ l ++ nbList c).IsChain (Near 5) := by
    refine List.isChain_append.2 ⟨h1, hn c, fun x hx y hy => ?_⟩
    rw [List.getLast?_append_of_ne_nil _ hne, ht, Option.mem_some_iff] at hx
    subst hx
    exact near_of_mem_nbList (self c) (List.mem_of_head? hy)
  refine List.isChain_cons.2 ⟨fun y hy => ?_, h2⟩
  have : y = (a.1 - 1, a.2 - 1) := by
    simpa [nbList, eq_comm] using hy
  subst this
  exact near_of_mem_nbList (self a) (by simp [nbList])

theorem exists_linear_route_all : ∃ K B c : ℝ, 0 < K ∧ 0 < B ∧ 0 < c ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ω : Ω → Set ℂ),
      IsPoissonProcess P ω → ∀ E, IsNetworkRule E → ∀ (y z : ℂ) (t : ℝ), 1 ≤ t →
        P {a | ¬ ∀ y1 z1 : ℂ, (y1 = y ∨ y1 ∈ ω a ∧ dist y y1 ≤ 1) →
            (z1 = z ∨ z1 ∈ ω a ∧ dist z z1 ≤ 1) →
            ∃ l, Connects E (ω a) (nearest (ω a) y1) (nearest (ω a) z1) l ∧
              pathLength l ≤ K * (dist y z + t)}
          ≤ ENNReal.ofReal (B * Real.exp (-c * t)) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 11 ^ 3528 := ⟨_, rfl⟩
  have hA0 : (0 : ℝ) < A := by
    have : 0 < A := hA ▸ pow_pos (by norm_num) _
    exact_mod_cast this
  obtain ⟨m, hm, hbad⟩ := exists_badBound_lt (ε := 1 / (2 * A)) (by positivity)
  have hL := side_pos hm
  set M0 : ℕ := ⌈6 * 1681 * side m ^ 2⌉₊ + 30 with hM0
  set K1 : ℝ := lenConst m with hK1
  have hK10 : 0 < K1 := by
    rw [hK1]
    unfold lenConst
    positivity
  refine ⟨K1 * (1 + M0) * 882 * 24, 2, Real.log 2, by positivity, two_pos,
    Real.log_pos (by norm_num), ?_⟩
  intro Ω _ P _ ω h E hE y z t ht
  -- the squares between `y` and `z`
  set N : ℕ := ⌈dist y z / side m⌉₊ + 1 with hN
  have hN0 : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  set γ : ℕ → ℂ := fun i => AffineMap.lineMap y z ((i : ℝ) / N) with hγ
  set l0 := (List.range (N + 1)).map fun i => big m (γ i) with hl
  set l := big m y :: (nbList (big m y) ++ l0 ++ nbList (big m z)) with hll
  set S := l.toFinset with hS
  have hg0 : γ 0 = y := by simp [hγ]
  have hgN : γ N = z := by simp only [hγ, div_self hN0.ne', AffineMap.lineMap_apply_one]
  have hyS : big m y ∈ S := List.mem_toFinset.2 List.mem_cons_self
  have hnby : ∀ q, Near 1 (big m y) q → q ∈ S := fun q hq => by
    refine List.mem_toFinset.2 (List.mem_cons_of_mem _ ?_)
    exact List.mem_append_left _ (List.mem_append_left _ (mem_nbList hq))
  have hnbz : ∀ q, Near 1 (big m z) q → q ∈ S := fun q hq => by
    refine List.mem_toFinset.2 (List.mem_cons_of_mem _ ?_)
    exact List.mem_append_right _ (mem_nbList hq)
  have hzS : big m z ∈ S := hnbz _ (near_refl _ _)
  have hlc0 : l0.IsChain (Near 5) := by
    refine List.isChain_iff_getElem.2 fun i hi => ?_
    simp only [hl, List.getElem_map, List.getElem_range]
    refine near_idx hL ?_
    have hstep : dist (γ i) (γ (i + 1)) = 1 / N * dist y z := by
      rw [hγ]
      simp only [dist_lineMap_lineMap, Real.dist_eq]
      rw [← sub_div, abs_div, abs_of_pos hN0]
      push_cast
      rw [show (i : ℝ) - (i + 1) = -1 by ring, abs_neg, abs_one]
    rw [hstep, one_div_mul_eq_div, div_le_iff₀ hN0]
    have h1 := Nat.le_ceil (dist y z / side m)
    rw [div_le_iff₀ hL] at h1
    have h2 : (⌈dist y z / side m⌉₊ : ℝ) ≤ N := by
      rw [hN]
      push_cast
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hL.le
    have h4 : (0 : ℝ) ≤ side m * N := by positivity
    push_cast
    linarith
  have h0h : l0.head? = some (big m y) := by
    rw [hl, List.range_succ_eq_map, List.map_cons, List.head?_cons, hg0]
  have h0l : l0.getLast? = some (big m z) := by
    rw [hl, List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat, hgN]
  have hlc : l.IsChain (Near 5) := chain_nbList _ _ l0 hlc0 h0h h0l
  have hlh : l.head? = some (big m y) := rfl
  have hSg : Grown 5 (big m y) S := grown_of_chain l hlc hlh
  have hScard : (S.card : ℝ) ≤ dist y z + 22 := by
    have h1 : S.card ≤ N + 20 := (List.toFinset_card_le l).trans (by
      simp only [hll, List.length_cons, List.length_append, length_nbList, hl, List.length_map,
        List.length_range]
      omega)
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ dist y z / side m from div_nonneg dist_nonneg hL.le)
    have h3 : dist y z / side m ≤ dist y z := by
      refine div_le_self dist_nonneg ?_
      have h6 := six_le_side hm
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have h4 : (S.card : ℝ) ≤ N + 20 := by exact_mod_cast h1
    have h5 : (N : ℝ) = ⌈dist y z / side m⌉₊ + 1 := by rw [hN]; push_cast; ring
    linarith
  set T : ℕ := ⌈t⌉₊ with hT
  set s : ℕ := S.card + T with hs
  set n : ℕ := 882 * s with hn
  have hSn : S.card ≤ n := by omega
  -- the cluster is rarely large
  set E1 : Set Ω := {a | (n : ℕ∞) ≤ {q | Cluster 5 S {q | a ∈ bad ω m q} q}.encard} with hE1
  have hp : ∀ q, P (bad ω m q) ≤ ENNReal.ofReal (1 / (2 * A)) := fun q =>
    (measure_bad_le h hm q).trans (ENNReal.ofReal_le_ofReal hbad)
  have h11 : ∀ k : ℕ, ((2 : ℝ≥0∞) * (5 : ℕ) + 1) ^ (4 * (882 * k)) = (A : ℝ≥0∞) ^ k := by
    intro k
    have e : ((2 : ℝ≥0∞) * (5 : ℕ) + 1) = ((11 : ℕ) : ℝ≥0∞) := by norm_num
    rw [e, hA, Nat.cast_pow, ← pow_mul]
    congr 1
    ring
  have hP1 : P E1 ≤ ENNReal.ofReal ((1 / 2) ^ s) := by
    have hp1 : ENNReal.ofReal (1 / (2 * A)) ≤ 1 := by
      rw [ENNReal.ofReal_le_one, div_le_one (by positivity)]
      have : (1 : ℝ) ≤ A := by
        have : 1 ≤ A := hA ▸ Nat.one_le_pow _ _ (by norm_num)
        exact_mod_cast this
      linarith
    refine (measure_le_cluster (P := P) (k := 5) (r := 10) hSg (bad ω m) _ hp1
      (fun T hT => measure_bad_far h hm hp T hT) hSn).trans ?_
    have hexp : s ≤ (n - S.card) / (2 * 10 + 1) ^ 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      omega
    refine (mul_le_mul_right (pow_le_pow_of_le_one zero_le hp1 hexp) _).trans (le_of_eq ?_)
    rw [hn, h11, ← mul_pow, ← ENNReal.ofReal_natCast A, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_pow (by positivity)]
    congr 2
    field_simp
  -- few points near the cluster
  obtain ⟨F, hF, hmem, hFcard⟩ := exists_finset_grown 5 n (big m y)
  set U : Finset (ℤ × ℤ) → Set ℂ := fun W => {p | ∃ c ∈ W, Near 20 c (big m p)} with hU
  set j : ℕ := M0 * n with hj
  set E2 : Set Ω := ⋃ W ∈ F, {a | j ≤ (ω a ∩ U W).ncard} with hE2
  have hn0 : 0 < n := by
    have : 0 < T := Nat.ceil_pos.2 (by linarith)
    omega
  have hP2 : P E2 ≤ ENNReal.ofReal ((1 / 2) ^ n) := by
    have hterm : ∀ W ∈ F, P {a | j ≤ (ω a ∩ U W).ncard} ≤ ENNReal.ofReal ((1 / 2) ^ j) := by
      intro W hW
      set μ : ℝ := n * 1681 * side m ^ 2 with hμ
      have hvol : volume (U W) ≤ ENNReal.ofReal μ := by
        have hsub : U W ⊆ ⋃ β ∈ around W 20, {p | big m p = β} := by
          rintro p ⟨c, hc, hcp⟩
          exact mem_iUnion₂.2 ⟨big m p, mem_around.2 ⟨c, hc, hcp⟩, rfl⟩
        refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
        refine (Finset.sum_le_card_nsmul _ _ _ fun β _ => volume_block hm β).trans ?_
        have hc : (around W 20).card ≤ n * 1681 := by
          have h := card_around (C := W) 20
          rwa [hFcard W hW] at h
        have e : ENNReal.ofReal μ = ((n * 1681 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (side m) ^ 2 := by
          rw [← ENNReal.ofReal_pow hL.le, ← ENNReal.ofReal_natCast (n * 1681),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hμ]
          push_cast
          ring_nf
        rw [e, nsmul_eq_mul]
        exact mul_le_mul_left (by exact_mod_cast hc) _
      have hmany := measure_many_le h (measurableSet_blocks hm 20 W) (isBounded_blocks hm 20 W) j
      have hreal : μ ^ j / j ! ≤ (1 / 2) ^ j := by
        refine (pow_div_factorial_le (by positivity) j).trans
          (pow_le_pow_left₀ (by positivity) ?_ j)
        have hj0 : (0 : ℝ) < (j : ℕ) := by
          have : 0 < j := Nat.mul_pos (by omega) hn0
          exact_mod_cast this
        rw [div_le_iff₀ hj0]
        have h1 : 6 * 1681 * side m ^ 2 ≤ (M0 : ℝ) := by
          refine (Nat.le_ceil _).trans ?_
          rw [hM0]
          push_cast
          linarith
        have h2 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
        have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ μ by positivity)
        have h4 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
        have ej : ((j : ℕ) : ℝ) = M0 * n := by rw [hj]; push_cast; ring
        rw [ej]
        rw [hμ] at h3 ⊢
        linarith
      have hf : (0 : ℝ) < j ! := by positivity
      have hfac : (j ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      have h5 : (j ! : ℝ≥0∞) * P {a | j ≤ (ω a ∩ U W).ncard}
          ≤ (j ! : ℝ≥0∞) * ENNReal.ofReal ((1 / 2) ^ j) := by
        refine hmany.trans ((pow_le_pow_left₀ zero_le hvol j).trans ?_)
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast (j !),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ hf, mul_comm] at hreal
        exact hreal
      exact (ENNReal.mul_le_mul_iff_right hfac (ENNReal.natCast_ne_top _)).1 h5
    refine (measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
    have hcount : (F.card : ℝ) * (1 / 2) ^ j ≤ (1 / 2) ^ n := by
      have h1 : (F.card : ℝ) ≤ (2 ^ 14) ^ n := by
        have h2 : F.card ≤ (2 ^ 14) ^ n := by
          refine hF.trans ?_
          rw [pow_mul]
          exact Nat.pow_le_pow_left (by norm_num) n
        exact_mod_cast h2
      have h3 : ((1 : ℝ) / 2) ^ j ≤ ((1 / 2) ^ 15) ^ n := by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.mul_le_mul_right n (by omega))
      refine (mul_le_mul h1 h3 (by positivity) (by positivity)).trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) n
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hcount
  -- outside the two events the route is short
  have hgood : ∀ᵐ a ∂P, (¬ ∀ y1 z1 : ℂ, (y1 = y ∨ y1 ∈ ω a ∧ dist y y1 ≤ 1) →
      (z1 = z ∨ z1 ∈ ω a ∧ dist z z1 ≤ 1) →
      ∃ l, Connects E (ω a) (nearest (ω a) y1) (nearest (ω a) z1) l ∧
        pathLength l ≤ K1 * (1 + M0) * 882 * 24 * (dist y z + t)) → a ∈ E1 ∪ E2 := by
    filter_upwards [ae_generalDist h, h.ae_nonempty] with a hd hne hlt
    by_contra hcon
    rw [mem_union, not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hsmall : {q | Cluster 5 S {q | a ∈ bad ω m q} q}.encard < (n : ℕ∞) := not_le.1 h1
    have hfin : {q | Cluster 5 S {q | a ∈ bad ω m q} q}.Finite :=
      finite_of_encard_le_coe hsmall.le
    set C := hfin.toFinset with hC
    have hCmem : ∀ q, q ∈ C ↔ Cluster 5 S {q | a ∈ bad ω m q} q := fun q => hfin.mem_toFinset
    have hCn : C.card ≤ n := by
      have h' := hsmall.le
      rw [hfin.encard_eq_coe_toFinset_card] at h'
      exact_mod_cast h'
    have hCg : Grown 5 (big m y) C := grown_cluster hSg hCmem
    have hSC : S ⊆ C := fun q hq => (hCmem q).2 (Cluster.base hq)
    have hset : Setting m (ω a) C :=
      { pos := hm
        locFin := h.locallyFinite a
        dists := hd
        closed := fun c hc q hcq hq => (hCmem q).2 (((hCmem c).1 hc).step hq hcq)
        conn := ⟨_, hCg⟩ }
    obtain ⟨W, hCW, hWg, hWc⟩ := grown_extend hCg ⟨_, hSC hyS⟩ (by norm_num) hCn
    have hWF : W ∈ F := hmem W hWg hWc
    have hpts : (nearPts m (ω a) C).ncard < j := by
      have h3 : ¬ j ≤ (ω a ∩ U W).ncard := fun h' => h2 (mem_iUnion₂.2 ⟨W, hWF, h'⟩)
      refine lt_of_le_of_lt (ncard_le_ncard ?_ (h.finite_inter a (isBounded_blocks hm 20 W)))
        (not_le.1 h3)
      rintro w ⟨hw, c, hc, hcw⟩
      exact ⟨hw, c, hCW hc, hcw⟩
    refine hlt fun y1 z1 hy1 hz1 => ?_
    have hy1S : big m y1 ∈ S := by
      rcases hy1 with rfl | ⟨-, hd1⟩
      · exact hyS
      · refine hnby _ (near_idx hL (hd1.trans ?_))
        rw [Nat.cast_one, one_mul]
        have := six_le_side hm
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
    have hz1S : big m z1 ∈ S := by
      rcases hz1 with rfl | ⟨-, hd1⟩
      · exact hzS
      · refine hnbz _ (near_idx hL (hd1.trans ?_))
        rw [Nat.cast_one, one_mul]
        have := six_le_side hm
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
    obtain ⟨k, hkV, hkc, ⟨u, hu, hkh⟩, ⟨v, hv, hkg⟩, hlen⟩ :=
      hset.exists_route (hSC hy1S) (hSC hz1S) hne
    have hcon' : Connects E (ω a) (nearest (ω a) y1) (nearest (ω a) z1) k :=
      ⟨hkV, hkc.imp fun _ _ h => hE.of_rngAdj h, ⟨u, hu, hkh⟩, ⟨v, hv, hkg⟩⟩
    have hbound : pathLength k ≤ K1 * (1 + M0) * 882 * 24 * (dist y z + t) := by
      refine hlen.trans ?_
      have h3 : (C.card : ℝ) + ((nearPts m (ω a) C).ncard : ℝ) ≤ (1 + M0) * n := by
        have h4 : (C.card : ℝ) ≤ n := by exact_mod_cast hCn
        have h5 : ((nearPts m (ω a) C).ncard : ℝ) ≤ M0 * n := by
          have : (nearPts m (ω a) C).ncard ≤ M0 * n := hpts.le
          exact_mod_cast this
        linarith
      have h6 : (n : ℝ) ≤ 882 * 24 * (dist y z + t) := by
        have h7 : (T : ℝ) ≤ t + 1 := (Nat.ceil_lt_add_one (by linarith)).le
        have e : (n : ℝ) = 882 * ((S.card : ℝ) + T) := by rw [hn, hs]; push_cast; ring
        have h8 : (0 : ℝ) ≤ dist y z := dist_nonneg
        rw [e]
        linarith
      rw [← hK1]
      refine (mul_le_mul_of_nonneg_left h3 hK10.le).trans ?_
      have h9 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ K1 * (1 + M0) by positivity)
      calc K1 * ((1 + M0) * n) = K1 * (1 + M0) * n := by ring
        _ ≤ K1 * (1 + M0) * (882 * 24 * (dist y z + t)) := h9
        _ = K1 * (1 + M0) * 882 * 24 * (dist y z + t) := by ring
    exact ⟨k, hcon', hbound⟩
  refine (measure_mono_ae (hgood.mono fun a ha h => ha h)).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hP1 hP2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hTt : t ≤ T := Nat.le_ceil t
  have key : ∀ k : ℕ, T ≤ k → ((1 : ℝ) / 2) ^ k ≤ Real.exp (-Real.log 2 * t) := by
    intro k hk
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans ?_
    have e : ((1 : ℝ) / 2) ^ T = Real.exp (-Real.log 2 * T) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [e]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hTt (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    linarith
  have k1 := key s (by omega)
  have k2 := key n (by omega)
  linarith

end Linear
end ProximityRoutesKPZ
