/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Local
public import ProximityRoutesKPZ.Ch2.ExpNorm
public import ProximityRoutesKPZ.Rate
public import ProximityRoutesKPZ.Cells
public import ProximityRoutesKPZ.Irregular
public import ProximityRoutesKPZ.IrregularProb

/-!
# Chapter 2, §1: local errors and statement (1.2)

`LocErr E V x ρ t`: from every vertex within distance `ρ` of `x` there is a route of length at most
`t` to the points nearest to `x`. There is a random variable `e` with an exponential tail for which
`LocErr E ω x ρ e` holds almost surely. With `ρ = 7 S`, where `S` is the first scale at which the
cell is occupied, this is the local error `e(q)` of the paper.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Cells
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ}

/-! ### Joining routes -/

lemma connects_symm (hE : IsNetworkRule E) {s t : Set ℂ} {l : List ℂ}
    (h : Connects E V s t l) : Connects E V t s l.reverse := by
  refine ⟨fun v hv => h.mem v (List.mem_reverse.1 hv), ?_, ?_, ?_⟩
  · rw [List.isChain_reverse]
    exact h.chain.imp fun _ _ h => Rate.adj_symm hE h
  · rw [List.head?_reverse]
    exact h.last
  · rw [List.getLast?_reverse]
    exact h.head

lemma connects_trans {s t : Set ℂ} {v : ℂ} {l m : List ℂ} (h : Connects E V s {v} l)
    (h' : Connects E V {v} t m) :
    ∃ k, Connects E V s t k ∧ pathLength k = pathLength l + pathLength m := by
  obtain ⟨y, hy, hlast⟩ := h.last
  rw [mem_singleton_iff] at hy
  subst hy
  obtain ⟨z, hz, hhead⟩ := h'.head
  rw [mem_singleton_iff] at hz
  subst hz
  cases m with
  | nil => simp at hhead
  | cons a m =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    refine ⟨l ++ m, ⟨?_, ?_, ?_, ?_⟩, Rate.pathLength_append l m a hlast⟩
    · intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · exact h.mem w hw
      · exact h'.mem w (List.mem_cons_of_mem _ hw)
    · have hc := List.isChain_cons.1 h'.chain
      refine List.isChain_append.2 ⟨h.chain, hc.2, fun x hx y hy => ?_⟩
      rw [hlast, Option.mem_some_iff] at hx
      subst hx
      exact hc.1 y hy
    · obtain ⟨x, hx, hx'⟩ := h.head
      refine ⟨x, hx, ?_⟩
      rw [List.head?_append, hx']
      rfl
    · obtain ⟨x, hx, hx'⟩ := h'.last
      refine ⟨x, hx, ?_⟩
      cases m with
      | nil =>
        rw [List.append_nil, hlast]
        simpa using hx'
      | cons b m =>
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rwa [List.getLast?_cons_cons] at hx'

lemma routeDist_le {s t : Set ℂ} {l : List ℂ} (h : Connects E V s t l) :
    routeDist E V s t ≤ pathLength l :=
  csInf_le ⟨0, by rintro _ ⟨m, -, rfl⟩; exact pathLength_nonneg m⟩ ⟨l, h, rfl⟩

lemma nearest_self {v : ℂ} (hv : v ∈ V) : nearest V v = {v} := by
  ext w
  constructor
  · rintro ⟨-, h⟩
    have := h v hv
    rw [dist_self] at this
    exact mem_singleton_iff.2 (dist_le_zero.1 this).symm
  · rintro rfl
    exact ⟨hv, fun u _ => by rw [dist_self]; exact dist_nonneg⟩

/-! ### Local errors -/

/-- From every vertex within distance `ρ` of `x` a route of length at most `t` leads to a point
nearest to `x`. -/
def LocErr (E : Set ℂ → ℂ → ℂ → Prop) (V : Set ℂ) (x : ℂ) (ρ t : ℝ) : Prop :=
  ∀ v ∈ V, dist v x ≤ ρ → ∃ l, Connects E V {v} (nearest V x) l ∧ pathLength l ≤ t

lemma LocErr.mono {x : ℂ} {ρ t t' : ℝ} (h : LocErr E V x ρ t) (ht : t ≤ t') :
    LocErr E V x ρ t' := fun v hv hd => by
  obtain ⟨l, hl, hlen⟩ := h v hv hd
  exact ⟨l, hl, hlen.trans ht⟩

/-- **Statement (1.2).** A route between two places is, up to the local errors at its ends, at
least as long as the shortest route between the points nearest to the places. -/
theorem T_le_of_locErr (hE : IsNetworkRule E) {x x' v v' : ℂ} {ρ ρ' e e' : ℝ}
    (h : LocErr E V x ρ e) (h' : LocErr E V x' ρ' e') (hv : v ∈ V) (hv' : v' ∈ V)
    (hd : dist v x ≤ ρ) (hd' : dist v' x' ≤ ρ') {l : List ℂ} (hl : Connects E V {v} {v'} l) :
    Rate.T E V x x' ≤ e + pathLength l + e' := by
  obtain ⟨l1, h1, len1⟩ := h v hv hd
  obtain ⟨l2, h2, len2⟩ := h' v' hv' hd'
  obtain ⟨k, hk, klen⟩ := connects_trans (connects_symm hE h1) hl
  obtain ⟨j, hj, jlen⟩ := connects_trans hk h2
  have := routeDist_le hj
  rw [Rate.pathLength_reverse] at klen
  unfold Rate.T
  linarith

/-! ### The random error -/

/-- A measurable bound for the first integer at which events hold, when they rarely fail. -/
lemma exists_first [IsProbabilityMeasure P] {Q : ℕ → Ω → Prop} {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (h : ∀ n : ℕ, P {a | ¬ Q n a} ≤ ENNReal.ofReal (B * exp (-c * n))) :
    ∃ N : Ω → ℕ, Measurable N ∧ (∀ᵐ a ∂P, Q (N a) a) ∧
      ∀ n : ℕ, P {a | n < N a} ≤ ENNReal.ofReal (B * exp (-c * n)) := by
  classical
  set bad : ℕ → Set Ω := fun n => toMeasurable P {a | ¬ Q n a} with hbad
  have hbm : ∀ n, MeasurableSet (bad n) := fun n => measurableSet_toMeasurable _ _
  have hbP : ∀ n, P (bad n) ≤ ENNReal.ofReal (B * exp (-c * n)) := fun n => by
    rw [hbad]
    exact (measure_toMeasurable _).trans_le (h n)
  have hex : ∀ᵐ a ∂P, ∃ n, a ∉ bad n := by
    rw [ae_iff]
    refine le_antisymm ?_ zero_le
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (B * exp (-c * n))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => B * exp (-c * n)) atTop (𝓝 (B * 0)) := by
        refine Tendsto.const_mul B (tendsto_exp_atBot.comp ?_)
        exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hc) tendsto_natCast_atTop_atTop
      rw [mul_zero] at h0
      simpa using ENNReal.tendsto_ofReal h0
    refine ge_of_tendsto' hlim fun n => (measure_mono fun a ha => ?_).trans (hbP n)
    simp only [mem_setOf_eq, not_exists, not_not] at ha
    exact ha n
  have hex' : ∀ a, ∃ n, a ∉ bad n ∨ ∀ m, a ∈ bad m := fun a => by
    by_cases h' : ∃ n, a ∉ bad n
    · obtain ⟨n, hn⟩ := h'
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr fun m => by_contra fun hm => h' ⟨m, hm⟩⟩
  refine ⟨fun a => Nat.find (hex' a), ?_, ?_, fun n => ?_⟩
  · refine measurable_find hex' fun n => ?_
    have e : {a | a ∉ bad n ∨ ∀ m, a ∈ bad m} = (bad n)ᶜ ∪ ⋂ m, bad m := by
      ext a
      simp
    rw [e]
    exact (hbm n).compl.union (MeasurableSet.iInter hbm)
  · filter_upwards [hex] with a ⟨n, hn⟩
    have h1 := Nat.find_spec (hex' a)
    rcases h1 with h1 | h1
    · exact by_contra fun hq => h1 (subset_toMeasurable P {b | ¬ Q (Nat.find (hex' a)) b} hq)
    · exact absurd (h1 n) hn
  · refine (measure_mono (show {a | n < Nat.find (hex' a)} ⊆ bad n from fun a ha => ?_)).trans
      (hbP n)
    have := Nat.find_min (hex' a) ha
    rw [not_or, not_not] at this
    exact this.1

/-- The linear bound for all vertices within distance `ρ` of a place. -/
lemma exists_locErr_bound : ∃ K B c : ℝ, 0 < K ∧ 0 < B ∧ 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ω : Ω → Set ℂ),
      IsPoissonProcess P ω → ∀ E, IsNetworkRule E → ∀ (x : ℂ) (ρ t : ℝ), 0 ≤ ρ → 1 ≤ t →
        P {a | ¬ LocErr E (ω a) x ρ (K * (ρ + 1 + t))}
          ≤ ENNReal.ofReal ((2 * ρ + 4) ^ 2 * B * exp (-c * t)) := by
  obtain ⟨K, B, c, hK, hB, hc, hb⟩ := Linear.exists_linear_route_all.{u}
  refine ⟨K, B, c, hK, hB, hc, fun Ω _ P _ ω hω E hE x ρ t hρ ht => ?_⟩
  set n : ℕ := ⌈ρ⌉₊ with hn
  set I : Finset (ℤ × ℤ) := Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n with hI
  set z : ℤ × ℤ → ℂ := fun i => x + ⟨i.1, i.2⟩ with hz
  set F : ℤ × ℤ → Set Ω := fun i => {a | ¬ ∀ y1 z1 : ℂ,
    (y1 = z i ∨ y1 ∈ ω a ∧ dist (z i) y1 ≤ 1) → (z1 = x ∨ z1 ∈ ω a ∧ dist x z1 ≤ 1) →
      ∃ l, Connects E (ω a) (nearest (ω a) y1) (nearest (ω a) z1) l ∧
        pathLength l ≤ K * (dist (z i) x + t)} with hF
  -- every vertex of the disc is near a lattice point of the square
  have near : ∀ v : ℂ, dist v x ≤ ρ → ∃ i ∈ I, dist (z i) v ≤ 1 ∧ dist (z i) x ≤ ρ + 1 := by
    intro v hv
    set i : ℤ × ℤ := (round (v - x).re, round (v - x).im) with hi
    have hvx : ‖v - x‖ ≤ ρ := by rwa [← dist_eq_norm]
    have hρn : ρ ≤ n := Nat.le_ceil ρ
    have key : ∀ r : ℝ, |r| ≤ ρ → -(n : ℤ) ≤ round r ∧ round r ≤ n := by
      intro r hr
      obtain ⟨h1, h2⟩ := abs_le.1 hr
      have h3 := abs_le.1 (abs_sub_round r)
      have h4 : (round r : ℝ) < (n : ℝ) + 1 := by linarith [h3.1]
      have h5 : -((n : ℝ) + 1) < (round r : ℝ) := by linarith [h3.2]
      have h6 : round r < (n : ℤ) + 1 := by exact_mod_cast h4
      have h7 : -((n : ℤ) + 1) < round r := by exact_mod_cast h5
      omega
    have hiI : i ∈ I := by
      rw [hI, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨key _ ((Complex.abs_re_le_norm _).trans hvx),
        key _ ((Complex.abs_im_le_norm _).trans hvx)⟩
    have hd : dist (z i) v ≤ 1 := by
      rw [dist_comm, dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have e1 : (v - z i).re = (v - x).re - round (v - x).re := by
        simp [hz, hi]
        ring
      have e2 : (v - z i).im = (v - x).im - round (v - x).im := by
        simp [hz, hi]
        ring
      rw [e1, e2]
      linarith [abs_sub_round (v - x).re, abs_sub_round (v - x).im]
    refine ⟨i, hiI, hd, ?_⟩
    have := dist_triangle (z i) v x
    linarith
  have sub : {a | ¬ LocErr E (ω a) x ρ (K * (ρ + 1 + t))} ≤ᵐ[P] (⋃ i ∈ I, F i : Set Ω) := by
    refine Eventually.mono (Filter.Eventually.of_forall fun a (ha : ¬ _) => ?_) fun _ h => h
    by_contra hcon
    refine ha fun v hv hvx => ?_
    obtain ⟨i, hiI, hiv, hix⟩ := near v hvx
    have hnot : a ∉ F i := fun h => hcon (mem_iUnion₂.2 ⟨i, hiI, h⟩)
    rw [hF, mem_setOf_eq, not_not] at hnot
    obtain ⟨l, hl, hlen⟩ := hnot v x (Or.inr ⟨hv, hiv⟩) (Or.inl rfl)
    rw [nearest_self hv] at hl
    exact ⟨l, hl, hlen.trans (mul_le_mul_of_nonneg_left (by linarith) hK.le)⟩
  refine (measure_mono_ae sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul I _ (ENNReal.ofReal (B * exp (-c * t))) fun i _ =>
    hb Ω P ω hω E hE (z i) x t ht).trans ?_
  have hcard : (I.card : ℝ) ≤ (2 * ρ + 4) ^ 2 := by
    have c1 : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
      rw [Int.card_Icc]
      omega
    rw [hI, Finset.card_product, c1]
    have h1 : (n : ℝ) < ρ + 1 := Nat.ceil_lt_add_one hρ
    have h2 : ((2 * n + 1 : ℕ) : ℝ) ≤ 2 * ρ + 4 := by push_cast; linarith
    rw [Nat.cast_mul, ← pow_two]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- **The local error at a disc** is a random variable whose size is linear in the radius, with an
exponential tail. -/
theorem exists_err : ∃ K B c : ℝ, 0 < K ∧ 0 < B ∧ 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ω : Ω → Set ℂ),
      IsPoissonProcess P ω → ∀ E, IsNetworkRule E → ∀ (x : ℂ) (ρ : ℝ), 0 ≤ ρ →
        ∃ e : Ω → ℝ, Measurable e ∧ (∀ a, 0 ≤ e a) ∧ (∀ᵐ a ∂P, LocErr E (ω a) x ρ (e a)) ∧
          ∀ t : ℝ, 1 ≤ t → P {a | K * (ρ + 1 + t) < e a} ≤ ENNReal.ofReal (B * exp (-c * t)) := by
  obtain ⟨K, B, c, hK, hB, hc, hb⟩ := exists_locErr_bound.{u}
  set D : ℝ := 2 / c * 4 + 3 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨K * D, B * exp c, c, mul_pos hK hD0, mul_pos hB (exp_pos _), hc,
    fun Ω _ P _ ω hω E hE x ρ hρ => ?_⟩
  set m : ℕ := ⌈2 / c * log (2 * ρ + 4)⌉₊ + 1 with hm
  have h4 : (0 : ℝ) < 2 * ρ + 4 := by linarith
  have hlog : 0 ≤ log (2 * ρ + 4) := log_nonneg (by linarith)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hpoly : (2 * ρ + 4) ^ 2 * exp (-c * m) ≤ 1 := by
    have h1 : 2 / c * log (2 * ρ + 4) ≤ m := by
      refine (Nat.le_ceil _).trans ?_
      rw [hm]
      push_cast
      linarith
    have h2 : 2 * log (2 * ρ + 4) ≤ c * m := by
      have := mul_le_mul_of_nonneg_left h1 hc.le
      have e : c * (2 / c * log (2 * ρ + 4)) = 2 * log (2 * ρ + 4) := by field_simp
      linarith
    have e : (2 * ρ + 4) ^ 2 = exp (2 * log (2 * ρ + 4)) := by
      rw [show 2 * log (2 * ρ + 4) = log (2 * ρ + 4) + log (2 * ρ + 4) from two_mul _, exp_add,
        exp_log h4, pow_two]
    rw [e, ← exp_add, exp_le_one_iff]
    linarith
  obtain ⟨N, hNm, hNQ, hNt⟩ := exists_first (P := P)
    (Q := fun n a => LocErr E (ω a) x ρ (K * (ρ + 1 + (n + m : ℕ)))) hB.le hc fun n => by
      have h1 : (1 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
      refine (hb Ω P ω hω E hE x ρ _ hρ h1).trans (ENNReal.ofReal_le_ofReal ?_)
      have e : exp (-c * ((n + m : ℕ) : ℝ)) = exp (-c * m) * exp (-c * n) := by
        rw [← exp_add]
        push_cast
        ring_nf
      rw [e]
      have := mul_le_mul_of_nonneg_right hpoly (mul_nonneg hB.le (exp_pos (-c * n)).le)
      linarith
  have hN0 : ∀ a, (0 : ℝ) ≤ ((N a + m : ℕ) : ℝ) := fun a => Nat.cast_nonneg _
  refine ⟨fun a => K * (ρ + 1 + (N a + m : ℕ)), ?_, fun a => ?_, hNQ, fun t ht => ?_⟩
  · have : Measurable fun a => ((N a + m : ℕ) : ℝ) :=
      (measurable_from_top (f := fun k : ℕ => ((k + m : ℕ) : ℝ))).comp hNm
    exact (this.const_add _).const_mul _
  · have := hN0 a
    positivity
  · have hmD : (m : ℝ) ≤ 2 / c * (2 * ρ + 4) + 2 := by
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ 2 / c * log (2 * ρ + 4) by positivity)
      have h2 : log (2 * ρ + 4) ≤ 2 * ρ + 4 := log_le_self h4.le
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 / c by positivity)
      rw [hm]
      push_cast
      linarith
    refine (measure_mono fun a ha => ?_).trans ((hNt ⌊t⌋₊).trans (ENNReal.ofReal_le_ofReal ?_))
    · change ⌊t⌋₊ < N a
      change K * D * (ρ + 1 + t) < K * (ρ + 1 + ((N a + m : ℕ) : ℝ)) at ha
      rw [mul_assoc] at ha
      have h1 := lt_of_mul_lt_mul_left ha hK.le
      rw [Nat.floor_lt (by linarith)]
      push_cast at h1
      have h2 : (2 / c * (2 * ρ + 4) + 2) ≤ (D - 1) * (ρ + 1) := by
        have h0 : (0 : ℝ) ≤ 2 / c := by positivity
        rw [hD]
        nlinarith [mul_nonneg h0 hρ]
      have h3 : (1 : ℝ) ≤ D := by
        rw [hD]
        have : (0 : ℝ) ≤ 2 / c := by positivity
        linarith
      nlinarith [mul_nonneg (sub_nonneg.2 h3) (show (0 : ℝ) ≤ t - 1 by linarith)]
    · have h1 := (Nat.lt_floor_add_one t).le
      have h2 := mul_le_mul_of_nonneg_left h1 hc.le
      rw [mul_assoc, ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hB.le
      linarith

/-! ### The local error of a cell -/

/-- From every end of a road which meets the disc of radius one at the centre of the cell, a route
of length at most `t` leads to a point nearest to the centre. -/
def RoadErr (E : Set ℂ → ℂ → ℂ → Prop) (V : Set ℂ) (q : ℤ × ℤ) (t : ℝ) : Prop :=
  ∀ x ∈ V, ∀ y z : ℂ, E V x y → z ∈ segment ℝ x y → dist z (xc q) ≤ 1 →
    ∃ l, Connects E V {x} (nearest V (xc q)) l ∧ pathLength l ≤ t

/-- **The local error `e(q)`** has an exponential tail, uniformly in the cell. -/
theorem exists_roadErr : ∃ K B c : ℝ, 0 < K ∧ 0 < B ∧ 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ω : Ω → Set ℂ),
      IsPoissonProcess P ω → ∀ E, IsNetworkRule E → ∀ q : ℤ × ℤ,
        ∃ e : Ω → ℝ, Measurable e ∧ (∀ a, 0 ≤ e a) ∧ (∀ᵐ a ∂P, RoadErr E (ω a) q (e a)) ∧
          ∀ n : ℕ, P {a | K * (n + 1) < e a} ≤ ENNReal.ofReal (B * exp (-c * n)) := by
  obtain ⟨K, B, c, hK, hB, hc, hb⟩ := exists_locErr_bound.{u}
  set c' : ℝ := min (c / 2) 1 with hc'
  have hc'0 : 0 < c' := lt_min (by positivity) one_pos
  set A : ℝ := max 1 (4 / c) with hA
  have hA0 : 0 < A := one_pos.trans_le (le_max_left _ _)
  set B' : ℝ := 41 ^ 2 + (144 * A) ^ 2 * B with hB'
  have hB'0 : 0 < B' := by positivity
  refine ⟨K * 81, B', c', by positivity, hB'0, hc'0, fun Ω _ P _ ω hω E hE q => ?_⟩
  set Q : ℕ → Ω → Prop := fun n a => Occ (ω a) q (n + 10 : ℕ) ∧
    LocErr E (ω a) (xc q) (7 * (n + 10 : ℕ)) (K * (7 * (n + 10 : ℕ) + 1 + (n + 10 : ℕ))) with hQ
  have hfail : ∀ n : ℕ, P {a | ¬ Q n a} ≤ ENNReal.ofReal (B' * exp (-c' * n)) := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hn10 : (1 : ℝ) ≤ ((n + 10 : ℕ) : ℝ) := by push_cast; linarith
    have h1 : P {a | ¬ Occ (ω a) q (n + 10 : ℕ)}
        ≤ ENNReal.ofReal (41 ^ 2 * exp (-c' * n)) := by
      refine (Irregular.measure_not_occ hω q (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
      have h2 : c' * n ≤ 1 * n := mul_le_mul_of_nonneg_right (min_le_right _ _) hn0
      have h3 : (n : ℝ) ≤ ((n + 10 : ℕ) : ℝ) ^ 2 := by
        refine le_trans ?_ (le_self_pow₀ hn10 two_ne_zero)
        push_cast
        linarith
      linarith
    have h2 : P {a | ¬ LocErr E (ω a) (xc q) (7 * (n + 10 : ℕ))
        (K * (7 * (n + 10 : ℕ) + 1 + (n + 10 : ℕ)))}
          ≤ ENNReal.ofReal ((144 * A) ^ 2 * B * exp (-c' * n)) := by
      refine (hb Ω P ω hω E hE (xc q) _ _ (by positivity) hn10).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have p1 : (n : ℝ) + 1 ≤ A * exp (c / 4 * n) := by
        have h3 := add_one_le_exp (c / 4 * n)
        have h4 := mul_le_mul_of_nonneg_left h3 hA0.le
        have h5 : (1 : ℝ) ≤ A := le_max_left _ _
        have h6 : 1 ≤ A * (c / 4) := by
          have := mul_le_mul_of_nonneg_right (le_max_right 1 (4 / c))
            (show 0 ≤ c / 4 by positivity)
          rwa [div_mul_div_cancel₀ hc.ne', div_self four_ne_zero] at this
        have h7 := mul_le_mul_of_nonneg_right h6 hn0
        rw [mul_add, mul_one, ← mul_assoc] at h4
        linarith
      have p2 : 2 * (7 * ((n + 10 : ℕ) : ℝ)) + 4 ≤ 144 * A * (2 * exp (c / 4 * n) / 2) := by
        rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), mul_assoc]
        push_cast
        linarith
      rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at p2
      have p3 := pow_le_pow_left₀ (by positivity) p2 2
      have p4 : exp (c / 4 * n) ^ 2 * exp (-c * ((n + 10 : ℕ) : ℝ)) ≤ exp (-c' * n) := by
        rw [pow_two, ← exp_add, ← exp_add]
        refine exp_le_exp.2 ?_
        have h8 : c' * n ≤ c / 2 * n := mul_le_mul_of_nonneg_right (min_le_left _ _) hn0
        push_cast
        linarith
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p3 hB.le)
        (exp_pos _).le).trans ?_
      have p5 := mul_le_mul_of_nonneg_left p4 (show 0 ≤ (144 * A) ^ 2 * B by positivity)
      refine le_trans (le_of_eq ?_) p5
      ring
    have sub : {a | ¬ Q n a} ⊆ {a | ¬ Occ (ω a) q (n + 10 : ℕ)} ∪
        {a | ¬ LocErr E (ω a) (xc q) (7 * (n + 10 : ℕ))
          (K * (7 * (n + 10 : ℕ) + 1 + (n + 10 : ℕ)))} := fun a ha => not_and_or.1 ha
    refine (measure_mono sub).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), hB']
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  obtain ⟨N, hNm, hNQ, hNt⟩ := exists_first (P := P) (Q := Q) hB'0.le hc'0 hfail
  refine ⟨fun a => K * (8 * N a + 81), ?_, fun a => by positivity, ?_, fun n => ?_⟩
  · have : Measurable fun a => (N a : ℝ) := (measurable_from_top (f := fun k : ℕ => (k : ℝ))).comp hNm
    exact ((this.const_mul 8).add_const 81).const_mul K
  · filter_upwards [hNQ] with a ha x hx y z hxy hz hzq
    have h10 : (10 : ℝ) ≤ ((N a + 10 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (N a)]
    have near := (ha.1.near h10 hE hxy hz hzq).1
    obtain ⟨l, hl, hlen⟩ := ha.2 x hx near
    refine ⟨l, hl, hlen.trans (le_of_eq ?_)⟩
    push_cast
    ring
  · refine (measure_mono (show {a | K * 81 * (n + 1) < K * (8 * N a + 81)} ⊆ {a | n < N a} from
      fun a ha => ?_)).trans (hNt n)
    change K * 81 * (n + 1) < K * (8 * N a + 81) at ha
    rw [mul_assoc] at ha
    have h1 := lt_of_mul_lt_mul_left ha hK.le
    have h2 : (n : ℝ) < N a := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast h2

end Ch2
end ProximityRoutesKPZ
