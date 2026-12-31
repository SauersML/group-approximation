/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.CutWay
public import ProximityRoutesKPZ.LinearBound
public import ProximityRoutesKPZ.Planarity

/-!
# Connections in the cut map (Lemma 6.2 of chapter 1)

Any two points of the cut map are joined at a cost linear in their distance, except with a
probability which is small in a stretched exponential way.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter
open ProximityRoutesKPZ.Good ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Winding ProximityRoutesKPZ.Linear
open scoped ENNReal Real Topology

namespace ProximityRoutesKPZ
namespace Cut

variable {M : Map} {j : ℕ} {q : ℤ × ℤ}

/-- A point of a road of the cut map. -/
def OnMap (M : Map) (u : ℂ) : Prop := u ∈ strip M ∧ (OnEdge M u u ∨ u.re = 0 ∨ u.re = M.n)

lemma Cheap.refl (h : Valid M) (x : ℂ) : Cheap M x x 0 := by
  have w : Walk M x x [x] := ⟨List.isChain_singleton _, rfl, rfl⟩
  exact ⟨⟨_, w⟩, d_le_cost h w⟩

/-- A route of the network, clamped into the strip. -/
lemma cheap_route (h : Valid M) (l : List ℂ) (x y : ℂ) (chain : l.IsChain (OnEdge M))
    (hx : l.head? = some x) (hy : l.getLast? = some y) :
    Cheap M (clamp M x) (clamp M y) (M.K * pathLength l) := by
  by_cases two : 2 ≤ l.length
  · refine cheap_walk h l x y chain hx hy (clamp_mem h _) fun v hv => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
    by_cases hi1 : i + 1 < l.length
    · exact ⟨_, (List.isChain_iff_getElem.1 chain) i hi1⟩
    · have := (List.isChain_iff_getElem.1 chain) (i - 1) (by omega)
      have e : i - 1 + 1 = i := by omega
      simp only [e] at this
      exact ⟨_, (onEdge_comm _ _).1 this⟩
  · rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp at hx
    · simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hx hy
      subst hx hy
      simpa [pathLength] using Cheap.refl h (clamp M a)
    · simp at two

/-- A point of the cut map near the cell is joined to the fence. -/
lemma onMap_to_Phi (h : Regular M j q) {u : ℂ} (hu : OnMap M u) (hd : dist u (xc q) ≤ 1) :
    ∃ z ∈ Phi M (fenceOf M.V j (xc q)), Cheap M u z (sa j ^ 5 / 50) := by
  have a6 := sa_big j
  have hx : dist u (xc q) ≤ 145 / 100 * sa j := by linarith
  rcases hu.2 with he | hf
  · exact edge_to_Phi h hx hu.1 he
  obtain ⟨z, hz, -, c⟩ := face_to_Phi h hx hu.1 hf
  refine ⟨z, hz, c.mono ?_⟩
  have price := h.price
  have a2 : sa j ^ 2 ≤ sa j ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have := mul_le_mul_of_nonneg_right price (show 0 ≤ sa j by linarith)
  have e : sa j ^ 2 = sa j * sa j := by ring
  have : 0 ≤ sa j ^ 5 := pow_nonneg (by linarith) _
  linarith

/-- The vertex nearest to the centre of a regular cell is near it. -/
lemma nearest_near (h : Regular M j q) {x : ℂ} (hx : x ∈ nearest M.V (xc q)) :
    dist x (xc q) ≤ sa j / 10 := by
  obtain ⟨s, s10, hs, occ⟩ := h.reg.1.1
  have s0 : (0 : ℝ) < s := by
    have : 0 < s := by omega
    exact_mod_cast this
  obtain ⟨v, hv, d⟩ := occ.fill s0 (w := xc q) (by
    rw [dist_self]
    positivity)
  have h1 := hx.2 v hv
  have h2 : dist x (xc q) ≤ dist v (xc q) := by
    rwa [dist_comm x, dist_comm v]
  have a6 := sa_big j
  linarith

/-- From a point of the fence to the nearest vertex of the centre, clamped. -/
lemma Phi_to_centre (h : Regular M j q) {x z : ℂ} (hx : x ∈ nearest M.V (xc q))
    (hz : z ∈ Phi M (fenceOf M.V j (xc q))) : Cheap M z (clamp M x) (sa j ^ 5 / 10) := by
  have a6 := sa_big j
  have near := nearest_near h hx
  have inner : dist x (xc q) ≤ 145 / 100 * Fence.rad (sc j) := by
    have e : sa j = Fence.rad (sc j) := rfl
    rw [← e]
    linarith
  have F := h.fence
  obtain ⟨b, hb, c⟩ := vertex_to_fence h hx.1 (F.avoids x (Or.inl inner)) (by
    rw [F.inside x inner]
    have := Real.pi_pos
    positivity)
  have c' := Phi_joined h hz ⟨b, not_avoids_vertex h.two_le hb, rfl⟩
  refine (c'.trans h.valid c.symm).mono ?_
  have price := h.price
  have := mul_le_mul_of_nonneg_right price (show 0 ≤ 8 * sa j ^ 4 by
    have := pow_nonneg (show 0 ≤ sa j by linarith) 4
    linarith)
  have e : sa j ^ 5 = sa j * sa j ^ 4 := by ring
  have : 0 ≤ sa j ^ 5 := pow_nonneg (by linarith) _
  linarith

/-- **The deterministic part of Lemma 6.2.** -/
lemma joined_of_regular {q' : ℤ × ℤ} (h : Regular M j q) (h' : Regular M j q') {l : List ℂ}
    (hl : Connects M.E M.V (nearest M.V (xc q)) (nearest M.V (xc q')) l) {u u' : ℂ}
    (hu : OnMap M u) (hd : dist u (xc q) ≤ 1) (hu' : OnMap M u') (hd' : dist u' (xc q') ≤ 1) :
    Cheap M u u' (M.K * pathLength l + sa j ^ 5) := by
  obtain ⟨x, hx, head⟩ := hl.head
  obtain ⟨y, hy, last⟩ := hl.last
  have chain : l.IsChain (OnEdge M) := by
    refine List.isChain_iff_getElem.2 fun i hi => ?_
    exact ⟨_, _, hl.mem _ (List.getElem_mem _), hl.mem _ (List.getElem_mem _),
      (List.isChain_iff_getElem.1 hl.chain) i hi, left_mem_segment ℝ _ _,
      right_mem_segment ℝ _ _⟩
  have route := cheap_route h.valid l x y chain head last
  obtain ⟨z, hz, c⟩ := onMap_to_Phi h hu hd
  obtain ⟨z', hz', c'⟩ := onMap_to_Phi h' hu' hd'
  have all := ((((c.trans h.valid (Phi_to_centre h hx hz)).trans h.valid route).trans h.valid
    (Phi_to_centre h' hy hz').symm).trans h.valid c'.symm)
  refine all.mono ?_
  have : 0 ≤ sa j ^ 5 := by
    have := sa_big j
    exact pow_nonneg (by linarith) _
  linarith

universe u

/-- **Lemma 6.2: connections.** -/
theorem exists_connections (K : ℝ) (hK : 1 ≤ K) : ∃ K₂ C c h₀ : ℝ, 0 < K₂ ∧ 0 < C ∧ 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ω : Ω → Set ℂ),
      IsPoissonProcess P ω → ∀ E, IsNetworkRule E → ∀ (n μ : ℝ), 0 ≤ n → 1 ≤ μ →
        ∀ q q' : ℤ × ℤ, xc q ∈ strip ⟨E, ∅, n, μ, K⟩ → xc q' ∈ strip ⟨E, ∅, n, μ, K⟩ →
          ∀ h ≥ h₀, P {a | ¬ ∀ u u', OnMap ⟨E, ω a, n, μ, K⟩ u → dist u (xc q) ≤ 1 →
              OnMap ⟨E, ω a, n, μ, K⟩ u' → dist u' (xc q') ≤ 1 →
              Cheap ⟨E, ω a, n, μ, K⟩ u u' (K₂ * (dist (xc q) (xc q') + h))}
            ≤ ENNReal.ofReal (C * Real.exp (-c * h ^ (1 / 25 : ℝ))) := by
  obtain ⟨CR, hCR, j₀, hreg⟩ := exists_reg_bound.{u}
  obtain ⟨KT, B, cT, hKT, hB, hcT, hroute⟩ := exists_linear_route
  obtain ⟨j₁, hj₁⟩ := pow_unbounded_of_one_lt (1000 * K) (one_lt_two (α := ℝ))
  set A0 : ℝ := 400 * 4 ^ 10 with hA0
  have A00 : 0 < A0 := by positivity
  set D : ℝ := (32 * A0 ^ 5) ^ (1 / 25 : ℝ) with hD
  have D0 : 0 < D := Real.rpow_pos_of_pos (by positivity) _
  set J := max j₀ j₁ with hJ
  refine ⟨K * KT + 1, 2 * CR + B, min cT (4 / D), max 1 (A0 ^ 5 * 32 ^ J), by positivity,
    by positivity, lt_min hcT (by positivity), ?_⟩
  intro Ω _ P _ ω hω E hE n μ hn hμ q q' hq hq' h hh
  have h1 : 1 ≤ h := le_trans (le_max_left _ _) hh
  have A50 : 0 < A0 ^ 5 := by positivity
  have hJh : (32 : ℝ) ^ J ≤ h / A0 ^ 5 := by
    rw [le_div_iff₀ A50, mul_comm]
    exact le_trans (le_max_right _ _) hh
  obtain ⟨j, lo, hi⟩ := exists_nat_pow_near (x := h / A0 ^ 5) (y := (32 : ℝ))
    ((one_le_pow₀ (by norm_num)).trans hJh) (by norm_num)
  have Jj : J ≤ j := by
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 32)).1 (hJh.trans_lt hi)
    omega
  have saj : sa j = A0 * 2 ^ j := by rw [sa_eq]
  have p32 : ∀ i : ℕ, (32 : ℝ) ^ i = (2 ^ i) ^ 5 := by
    intro i
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have a5 : sa j ^ 5 ≤ h := by
    rw [le_div_iff₀ A50, p32] at lo
    rw [saj, mul_pow, mul_comm]
    exact lo
  have price : 1000 * K ≤ sa j := by
    have h2 : (2 : ℝ) ^ j₁ ≤ 2 ^ j :=
      pow_le_pow_right₀ one_le_two (le_trans (le_max_right _ _) Jj)
    have h3 : (1 : ℝ) * 2 ^ j ≤ A0 * 2 ^ j :=
      mul_le_mul_of_nonneg_right (by rw [hA0]; norm_num) (by positivity)
    rw [saj]
    linarith
  -- the three bad events
  have small : h ^ (1 / 25 : ℝ) ≤ D * 2 ^ ((j : ℝ) / 5) := by
    have le : h ≤ 32 * A0 ^ 5 * (2 : ℝ) ^ (5 * j) := by
      rw [div_lt_iff₀ A50, pow_succ] at hi
      have e : (2 : ℝ) ^ (5 * j) = 32 ^ j := by
        rw [pow_mul]
        norm_num
      rw [e]
      linarith
    refine (Real.rpow_le_rpow (by linarith) le (by norm_num)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), ← hD, ← Real.rpow_natCast_mul zero_le_two]
    congr 2
    push_cast
    ring
  have sc2 : sc j ^ 2 / 4 = 4 * 2 ^ ((j : ℝ) / 5) := by
    have : ((2 : ℝ) ^ ((j : ℝ) / 10)) ^ 2 = (2 : ℝ) ^ ((j : ℝ) / 5) := by
      rw [← Real.rpow_mul_natCast zero_le_two]
      congr 1
      push_cast
      ring
    unfold sc
    rw [mul_pow, this]
    ring
  set e : ℝ := Real.exp (-(min cT (4 / D)) * h ^ (1 / 25 : ℝ)) with he
  have H0 : 0 ≤ h ^ (1 / 25 : ℝ) := Real.rpow_nonneg (by linarith) _
  have regP : ∀ p : ℤ × ℤ, P {a | ¬ Reg (ω a) j p} ≤ ENNReal.ofReal (CR * e) := by
    intro p
    refine (hreg j (le_trans (le_max_left _ _) Jj) Ω P ω hω p).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCR.le))
    rw [neg_mul, neg_le_neg_iff, sc2]
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) H0).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ D0]
    linarith
  have routeP : P {a | ¬ ∃ l, Connects E (ω a) (nearest (ω a) (xc q)) (nearest (ω a) (xc q')) l ∧
        pathLength l ≤ KT * (dist (xc q) (xc q') + h)} ≤ ENNReal.ofReal (B * e) := by
    refine (hroute Ω P ω hω E hE _ _ h h1).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB.le))
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    refine mul_le_mul (min_le_left _ _) ?_ H0 hcT.le
    exact (Real.rpow_le_rpow_of_exponent_le h1 (show (1 / 25 : ℝ) ≤ 1 by norm_num)).trans
      (Real.rpow_one h).le
  have gp : P {a | ¬ GeneralPosition (ω a)} = 0 := ae_iff.1 hω.ae_generalPosition
  set bad := {a | ¬ ∀ u u', OnMap ⟨E, ω a, n, μ, K⟩ u → dist u (xc q) ≤ 1 →
      OnMap ⟨E, ω a, n, μ, K⟩ u' → dist u' (xc q') ≤ 1 →
      Cheap ⟨E, ω a, n, μ, K⟩ u u' ((K * KT + 1) * (dist (xc q) (xc q') + h))}
  have split : bad ⊆ {a | ¬ Reg (ω a) j q} ∪ {a | ¬ Reg (ω a) j q'} ∪
      {a | ¬ ∃ l, Connects E (ω a) (nearest (ω a) (xc q)) (nearest (ω a) (xc q')) l ∧
        pathLength l ≤ KT * (dist (xc q) (xc q') + h)} ∪ {a | ¬ GeneralPosition (ω a)} := by
    intro a ha
    by_contra hcon
    simp only [mem_union, mem_setOf_eq, not_or, not_not] at hcon
    obtain ⟨⟨⟨r1, r2⟩, l, hl, len⟩, g⟩ := hcon
    refine ha fun u u' hu du hu' du' => ?_
    have valid : Valid ⟨E, ω a, n, μ, K⟩ := ⟨hμ, hK, hn⟩
    have R : Regular ⟨E, ω a, n, μ, K⟩ j q :=
      ⟨valid, hE, g, hω.locallyFinite a, r1, hq, price⟩
    have R' : Regular ⟨E, ω a, n, μ, K⟩ j q' :=
      ⟨valid, hE, g, hω.locallyFinite a, r2, hq', price⟩
    refine (joined_of_regular R R' hl hu du hu' du').mono ?_
    change K * pathLength l + sa j ^ 5 ≤ (K * KT + 1) * (dist (xc q) (xc q') + h)
    have := mul_le_mul_of_nonneg_left len (le_trans zero_le_one hK)
    have := dist_nonneg (x := xc q) (y := xc q')
    linarith
  refine (measure_mono split).trans ((measure_union_le _ _).trans ?_)
  rw [gp, add_zero]
  refine (measure_union_le _ _).trans ((add_le_add_left (measure_union_le _ _) _).trans ?_)
  refine (add_le_add (add_le_add (regP q) (regP q')) routeP).trans (le_of_eq ?_)
  have e0 : 0 ≤ e := (Real.exp_pos _).le
  rw [← ENNReal.ofReal_add (mul_nonneg hCR.le e0) (mul_nonneg hCR.le e0),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hCR.le e0) (mul_nonneg hCR.le e0))
      (mul_nonneg hB.le e0)]
  congr 1
  ring

end Cut
end ProximityRoutesKPZ
