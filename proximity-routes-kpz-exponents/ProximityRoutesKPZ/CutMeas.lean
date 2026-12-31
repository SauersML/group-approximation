/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Contacts
public import ProximityRoutesKPZ.Measurability

/-!
# Costs in the cut map are random variables

The vertices of a walk may be any points of the plane. With the ends of the edges fixed, the
existence of vertices of a walk of bounded cost is a closed condition on these ends, so that costs
are measurable. The cut map of a Poisson process is connected almost surely.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter
open scoped Topology

namespace ProximityRoutesKPZ
namespace Cut

universe u

/-! ### A closed projection -/

/-- The projection of a closed set whose fibres are bounded locally uniformly is closed. -/
lemma isClosed_proj {X Z : Type*} [MetricSpace X] [MetricSpace Z] [ProperSpace Z]
    {T : Set (X × Z)} (hT : IsClosed T) (B : X → ℝ) (hB : Continuous B) (z₀ : Z)
    (bound : ∀ p ∈ T, dist p.2 z₀ ≤ B p.1) : IsClosed {x | ∃ z, (x, z) ∈ T} := by
  refine IsSeqClosed.isClosed fun x a hx ha => ?_
  choose z hz using hx
  have ev : ∀ᶠ n in atTop, B (x n) ≤ B a + 1 :=
    ((hB.tendsto a).comp ha).eventually (eventually_le_nhds (lt_add_one _))
  have freq : ∃ᶠ n in atTop, z n ∈ closedBall z₀ (B a + 1) :=
    (ev.mono fun n hn => mem_closedBall.2 ((bound _ (hz n)).trans hn)).frequently
  obtain ⟨b, -, φ, φm, lim⟩ := tendsto_subseq_of_frequently_bounded isBounded_closedBall freq
  exact ⟨b, hT.mem_of_tendsto ((ha.comp φm.tendsto_atTop).prodMk_nhds lim)
    (Eventually.of_forall fun n => hz (φ n))⟩

/-! ### Walks with given edges -/

/-- The price of a step along an edge, or along a face. -/
noncomputable def price (μ K : ℝ) (b : Bool) (u v : ℂ) : ℝ :=
  if b then dist u v / μ else K * dist u v

/-- The vertices `z` form a walk from `x` to an end related to `y`, of price at most `s`, whose
edge steps lie on the edges with the ends given by `σ` and `w`. -/
structure Cond (n μ K s : ℝ) (T R : Set (ℂ × ℂ)) {k m : ℕ} (σ : Fin k → Option (Fin m × Fin m))
    (x y : ℂ) (w : Fin m → ℂ) (z : Fin (k + 1) → ℂ) : Prop where
  first : z 0 = x
  last : (y, z (Fin.last k)) ∈ R
  strip : ∀ i, 0 ≤ (z i).re ∧ (z i).re ≤ n
  edge : ∀ i e, σ i = some e →
    z i.castSucc ∈ segment ℝ (w e.1) (w e.2) ∧ z i.succ ∈ segment ℝ (w e.1) (w e.2)
  face : ∀ i, σ i = none → (z i.castSucc).re = (z i.succ).re ∧
    ((z i.castSucc).re = 0 ∨ (z i.castSucc).re = n)
  cheap : ∑ i, price μ K (σ i).isSome (z i.castSucc) (z i.succ) ≤ s
  keep : ∀ i : Fin k, (z i.castSucc, z i.succ) ∈ T

lemma mem_segment_iff_dist (a b c : ℂ) :
    c ∈ segment ℝ a b ↔ dist a c + dist c b = dist a b := by
  rw [mem_segment_iff_wbtw, dist_add_dist_eq_iff]

lemma isClosed_cond (n μ K s : ℝ) {T R : Set (ℂ × ℂ)} (hT : IsClosed T) (hR : IsClosed R) {k m : ℕ}
    (σ : Fin k → Option (Fin m × Fin m)) :
    IsClosed {p : (ℂ × ℂ × (Fin m → ℂ)) × (Fin (k + 1) → ℂ) |
      Cond n μ K s T R σ p.1.1 p.1.2.1 p.1.2.2 p.2} := by
  have z : ∀ i : Fin (k + 1),
      Continuous fun p : (ℂ × ℂ × (Fin m → ℂ)) × (Fin (k + 1) → ℂ) => p.2 i :=
    fun i => (continuous_apply i).comp continuous_snd
  have w : ∀ i : Fin m,
      Continuous fun p : (ℂ × ℂ × (Fin m → ℂ)) × (Fin (k + 1) → ℂ) => p.1.2.2 i :=
    fun i => (continuous_apply i).comp
      (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have re : ∀ i : Fin (k + 1),
      Continuous fun p : (ℂ × ℂ × (Fin m → ℂ)) × (Fin (k + 1) → ℂ) => (p.2 i).re :=
    fun i => Complex.continuous_re.comp (z i)
  have e : {p : (ℂ × ℂ × (Fin m → ℂ)) × (Fin (k + 1) → ℂ) |
        Cond n μ K s T R σ p.1.1 p.1.2.1 p.1.2.2 p.2}
      = {p | p.2 0 = p.1.1} ∩ {p | (p.1.2.1, p.2 (Fin.last k)) ∈ R} ∩
        (⋂ i, {p | 0 ≤ (p.2 i).re ∧ (p.2 i).re ≤ n}) ∩
        (⋂ i, ⋂ e, ⋂ _ : σ i = some e,
          {p | p.2 i.castSucc ∈ segment ℝ (p.1.2.2 e.1) (p.1.2.2 e.2) ∧
            p.2 i.succ ∈ segment ℝ (p.1.2.2 e.1) (p.1.2.2 e.2)}) ∩
        (⋂ i, ⋂ _ : σ i = none, {p | (p.2 i.castSucc).re = (p.2 i.succ).re ∧
          ((p.2 i.castSucc).re = 0 ∨ (p.2 i.castSucc).re = n)}) ∩
        {p | ∑ i, price μ K (σ i).isSome (p.2 i.castSucc) (p.2 i.succ) ≤ s} ∩
        (⋂ i : Fin k, {p | (p.2 i.castSucc, p.2 i.succ) ∈ T}) := by
    ext p
    simp only [mem_inter_iff, mem_iInter, mem_setOf_eq]
    constructor
    · intro h
      exact ⟨⟨⟨⟨⟨⟨h.first, h.last⟩, h.strip⟩, h.edge⟩, h.face⟩, h.cheap⟩, h.keep⟩
    · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rw [e]
  refine (((((IsClosed.inter ?_ ?_).inter ?_).inter ?_).inter ?_).inter ?_).inter
    (isClosed_iInter fun i => hT.preimage ((z _).prodMk (z _)))
  · exact isClosed_eq (z 0) (continuous_fst.comp continuous_fst)
  · exact hR.preimage ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
      (z (Fin.last k)))
  · exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (re i)).inter (isClosed_le (re i) continuous_const)
  · refine isClosed_iInter fun i => isClosed_iInter fun e => isClosed_iInter fun _ => ?_
    have seg : ∀ c : Fin (k + 1), IsClosed
        {p : (ℂ × ℂ × (Fin m → ℂ)) × (Fin (k + 1) → ℂ) |
          p.2 c ∈ segment ℝ (p.1.2.2 e.1) (p.1.2.2 e.2)} := by
      intro c
      simp only [mem_segment_iff_dist]
      exact isClosed_eq (((w _).dist (z c)).add ((z c).dist (w _))) ((w _).dist (w _))
    exact (seg _).inter (seg _)
  · refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
    exact (isClosed_eq (re _) (re _)).inter
      ((isClosed_eq (re _) continuous_const).union (isClosed_eq (re _) continuous_const))
  · refine isClosed_le (continuous_finsetSum _ fun i _ => ?_) continuous_const
    unfold price
    split
    · exact ((z _).dist (z _)).div_const _
    · exact continuous_const.mul ((z _).dist (z _))

/-- The ends of the edges for which there is a walk form a closed set. -/
lemma isClosed_exists_cond {n μ K : ℝ} (hμ : 1 ≤ μ) (hK : 1 ≤ K) (s : ℝ) {T R : Set (ℂ × ℂ)}
    (hT : IsClosed T) (hR : IsClosed R) {k m : ℕ} (σ : Fin k → Option (Fin m × Fin m)) :
    IsClosed {p : ℂ × ℂ × (Fin m → ℂ) | ∃ z, Cond n μ K s T R σ p.1 p.2.1 p.2.2 z} := by
  have μ0 : 0 < μ := lt_of_lt_of_le one_pos hμ
  refine isClosed_proj (isClosed_cond n μ K s hT hR σ) (fun p => μ * s + ‖p.1‖)
    (continuous_const.add continuous_fst.norm) (fun _ => 0) fun p hp => ?_
  have h : Cond n μ K s T R σ p.1.1 p.1.2.1 p.1.2.2 p.2 := hp
  have step : ∀ i, dist (p.2 i.castSucc) (p.2 i.succ)
      ≤ μ * price μ K (σ i).isSome (p.2 i.castSucc) (p.2 i.succ) := by
    intro i
    unfold price
    split
    · rw [mul_div_cancel₀ _ μ0.ne']
    · have h1 : dist (p.2 i.castSucc) (p.2 i.succ)
          ≤ K * dist (p.2 i.castSucc) (p.2 i.succ) := le_mul_of_one_le_left dist_nonneg hK
      exact h1.trans (le_mul_of_one_le_left
        (mul_nonneg (le_trans zero_le_one hK) dist_nonneg) hμ)
  have total : ∑ i : Fin k, dist (p.2 i.castSucc) (p.2 i.succ) ≤ μ * s := by
    refine (Finset.sum_le_sum fun i _ => step i).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h.cheap μ0.le
  have s0 : 0 ≤ μ * s := (Finset.sum_nonneg fun _ _ => dist_nonneg).trans total
  have near : ∀ (k : ℕ) (z : Fin (k + 1) → ℂ) (c : Fin (k + 1)),
      dist (z c) (z 0) ≤ ∑ i : Fin k, dist (z i.castSucc) (z i.succ) := by
    intro k
    induction k with
    | zero =>
      intro z c
      rw [Fin.fin_one_eq_zero c, dist_self]
      simp
    | succ k ih =>
      intro z c
      rw [Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun c => ?_) c
      · rw [dist_self]
        exact add_nonneg dist_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)
      · have h1 := ih (fun i => z i.succ) c
        have h2 := dist_triangle (z c.succ) (z (Fin.succ 0)) (z 0)
        have e : dist (z (Fin.succ 0)) (z 0) = dist (z (Fin.castSucc 0)) (z (Fin.succ 0)) := by
          rw [dist_comm]
          rfl
        simp only [Fin.succ_castSucc] at h1
        linarith
  refine (dist_pi_le_iff (add_nonneg s0 (norm_nonneg _))).2 fun c => ?_
  have h1 := (near k p.2 c).trans total
  have h2 := dist_triangle (p.2 c) (p.2 0) 0
  rw [h.first, dist_zero_right p.1.1] at h2
  rw [h.first] at h1
  linarith

/-! ### Walks and vertex tuples -/

variable {M : Map}

lemma cost_ofFn : ∀ (k : ℕ) (z : Fin (k + 1) → ℂ),
    cost M (List.ofFn z) = ∑ i : Fin k, stepCost M (z i.castSucc) (z i.succ)
  | 0, z => by simp [cost]
  | k + 1, z => by
    have ih := cost_ofFn k fun i => z i.succ
    have e : List.ofFn z = z 0 :: z (Fin.succ 0) :: List.ofFn fun i : Fin k => z i.succ.succ := by
      rw [List.ofFn_succ, List.ofFn_succ]
    have e2 : (List.ofFn fun i : Fin (k + 1) => z i.succ)
        = z (Fin.succ 0) :: List.ofFn fun i : Fin k => z i.succ.succ := List.ofFn_succ
    rw [e, Fin.sum_univ_succ]
    simp only [cost]
    rw [← e2, ih]
    simp only [Fin.succ_castSucc]
    rfl

/-- There is a walk of cost at most `s` from `x` to an end related to `y`. -/
def Within (M : Map) (R : Set (ℂ × ℂ)) (x y : ℂ) (s : ℝ) : Prop :=
  ∃ b, (y, b) ∈ R ∧ ∃ l, Walk M x b l ∧ cost M l ≤ s

/-- There is a walk whose steps are in `T`, of cost at most `s`, to an end related to `y`. -/
def WithinT (M : Map) (T R : Set (ℂ × ℂ)) (x y : ℂ) (s : ℝ) : Prop :=
  ∃ b, (y, b) ∈ R ∧ ∃ l, Walk M x b l ∧ l.IsChain (fun a c => (a, c) ∈ T) ∧ cost M l ≤ s

lemma within_eq_univ {R : Set (ℂ × ℂ)} {x y : ℂ} {s : ℝ} :
    Within M R x y s ↔ WithinT M univ R x y s := by
  have all : ∀ l : List ℂ, l.IsChain (fun a c => (a, c) ∈ (univ : Set (ℂ × ℂ))) := fun l =>
    List.isChain_iff_getElem.2 fun _ _ => mem_univ _
  exact exists_congr fun b => and_congr_right fun _ => exists_congr fun l =>
    and_congr_right fun _ => (and_iff_right (all l)).symm

lemma withinT_iff (hv : Valid M) {T R : Set (ℂ × ℂ)} {x y : ℂ} (hx : x ∈ strip M) (s : ℝ) :
    WithinT M T R x y s ↔ ∃ k m : ℕ, ∃ σ : Fin k → Option (Fin m × Fin m), ∃ w : Fin m → ℂ,
      (∀ i, w i ∈ M.V) ∧ (∀ i e, σ i = some e → M.E M.V (w e.1) (w e.2)) ∧
        ∃ z, Cond M.n M.μ M.K s T R σ x y w z := by
  classical
  constructor
  · rintro ⟨b, hb, l, hl, ht, hc⟩
    obtain ⟨k, hk⟩ : ∃ k, l.length = k + 1 := by
      rcases l with _ | ⟨a, t⟩
      · exact absurd hl.head (by simp)
      · exact ⟨t.length, rfl⟩
    set z : Fin (k + 1) → ℂ := fun i => l[i.val]'(by omega) with hz
    have el : l = List.ofFn z := by
      refine List.ext_getElem (by rw [List.length_ofFn, hk]) fun i h1 h2 => ?_
      rw [List.getElem_ofFn]
    have z0 : z 0 = x := by
      have := hl.head
      rw [el, List.ofFn_succ] at this
      simpa using this
    have zl : z (Fin.last k) = b := by
      have := hl.last
      rw [el, List.ofFn_succ', List.concat_eq_append, List.getLast?_concat] at this
      simpa using this
    have steps : ∀ i : Fin k, Step M (z i.castSucc) (z i.succ) := by
      intro i
      have := (List.isChain_iff_getElem.1 hl.chain) i.val (by omega)
      exact this
    have keep : ∀ i : Fin k, (z i.castSucc, z i.succ) ∈ T := fun i =>
      (List.isChain_iff_getElem.1 ht) i.val (by omega)
    have zs : ∀ i, z i ∈ strip M := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [z0]
        exact hx
      · exact (steps i).2.1
    have cheap : ∀ {m : ℕ} (σ : Fin k → Option (Fin m × Fin m)),
        (∀ i, (σ i).isSome = true ↔ OnEdge M (z i.castSucc) (z i.succ)) →
          ∑ i, price M.μ M.K (σ i).isSome (z i.castSucc) (z i.succ) ≤ s := by
      intro m σ hσ
      refine le_trans (le_of_eq ?_) hc
      rw [el, cost_ofFn]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold price stepCost
      by_cases e : OnEdge M (z i.castSucc) (z i.succ)
      · rw [if_pos e, if_pos ((hσ i).2 e)]
      · rw [if_neg e, if_neg fun c => e ((hσ i).1 c)]
    have face : ∀ i : Fin k, ¬ OnEdge M (z i.castSucc) (z i.succ) →
        (z i.castSucc).re = (z i.succ).re ∧
          ((z i.castSucc).re = 0 ∨ (z i.castSucc).re = M.n) :=
      fun i e => (steps i).2.2.resolve_left e
    by_cases some_edge : ∃ i : Fin k, OnEdge M (z i.castSucc) (z i.succ)
    · have v0 : ∃ v, v ∈ M.V := by
        obtain ⟨_, a, _, ha, _⟩ := some_edge
        exact ⟨a, ha⟩
      obtain ⟨v0, hv0⟩ := v0
      have pick : ∀ i : Fin k, ∃ a c : ℂ, a ∈ M.V ∧ c ∈ M.V ∧
          (OnEdge M (z i.castSucc) (z i.succ) → M.E M.V a c ∧
            z i.castSucc ∈ segment ℝ a c ∧ z i.succ ∈ segment ℝ a c) := by
        intro i
        by_cases e : OnEdge M (z i.castSucc) (z i.succ)
        · obtain ⟨a, c, ha, hc', h1, h2, h3⟩ := e
          exact ⟨a, c, ha, hc', fun _ => ⟨h1, h2, h3⟩⟩
        · exact ⟨v0, v0, hv0, hv0, fun c => absurd c e⟩
      choose a c ha hc' hac using pick
      set w : Fin (k + k) → ℂ := Fin.append a c with hw
      set σ : Fin k → Option (Fin (k + k) × Fin (k + k)) := fun i =>
        if OnEdge M (z i.castSucc) (z i.succ) then some (Fin.castAdd k i, Fin.natAdd k i)
        else none with hσ
      have se : ∀ i e, σ i = some e →
          OnEdge M (z i.castSucc) (z i.succ) ∧ w e.1 = a i ∧ w e.2 = c i := by
        intro i e he
        simp only [hσ] at he
        split_ifs at he with h
        refine ⟨h, ?_⟩
        rw [← Option.some.inj he]
        exact ⟨Fin.append_left _ _ _, Fin.append_right _ _ _⟩
      refine ⟨k, k + k, σ, w, fun i => ?_, fun i e he => ?_, z, z0, zl ▸ hb, zs,
        fun i e he => ?_, fun i he => ?_, cheap σ fun i => ?_, keep⟩
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [hw, Fin.append_left]
          exact ha i
        · rw [hw, Fin.append_right]
          exact hc' i
      · obtain ⟨h, e1, e2⟩ := se i e he
        rw [e1, e2]
        exact (hac i h).1
      · obtain ⟨h, e1, e2⟩ := se i e he
        rw [e1, e2]
        exact (hac i h).2
      · refine face i fun h => ?_
        simp [hσ, h] at he
      · simp only [hσ]
        split_ifs with h <;> simp [h]
    · rw [not_exists] at some_edge
      refine ⟨k, 0, fun _ => none, Fin.elim0, fun i => i.elim0,
        fun i e he => by simp at he, z, z0, zl ▸ hb, zs, fun i e he => by simp at he,
        fun i _ => face i (some_edge i), cheap _ fun i => by simp [some_edge i], keep⟩
  · rintro ⟨k, m, σ, w, hw, hE, z, hz⟩
    have edge : ∀ i e, σ i = some e → OnEdge M (z i.castSucc) (z i.succ) := by
      intro i e he
      exact ⟨_, _, hw _, hw _, hE i e he, (hz.edge i e he).1, (hz.edge i e he).2⟩
    have steps : ∀ i : Fin k, Step M (z i.castSucc) (z i.succ) := by
      intro i
      refine ⟨hz.strip _, hz.strip _, ?_⟩
      rcases h : σ i with _ | e
      · exact Or.inr (hz.face i h)
      · exact Or.inl (edge i e h)
    refine ⟨z (Fin.last k), hz.last, List.ofFn z, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · refine List.isChain_iff_getElem.2 fun i hi => ?_
      rw [List.length_ofFn] at hi
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact steps ⟨i, by omega⟩
    · rw [List.ofFn_succ, hz.first]
      rfl
    · rw [List.ofFn_succ', List.concat_eq_append, List.getLast?_concat]
    · refine List.isChain_iff_getElem.2 fun i hi => ?_
      rw [List.length_ofFn] at hi
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact hz.keep ⟨i, by omega⟩
    · rw [cost_ofFn]
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) hz.cheap
      rcases h : σ i with _ | e
      · exact stepCost_le hv _ _
      · have c : stepCost M (z i.castSucc) (z i.succ)
            = dist (z i.castSucc) (z i.succ) / M.μ := if_pos (edge i e h)
        rw [c]
        rfl

/-! ### Measurability -/

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  {E : Set ℂ → ℂ → ℂ → Prop} {n μ K : ℝ}

lemma measurableSet_withinT (h : Meas.RandomPoints ω) (hE : IsNetworkRule E)
    (hv : Valid ⟨E, ∅, n, μ, K⟩) {T R : Set (ℂ × ℂ)} (hT : IsClosed T) (hR : IsClosed R) {α : Type u}
    [MeasurableSpace α] {f : α → Ω} (hf : Measurable f) {x y : α → ℂ} (hx : Measurable x)
    (hy : Measurable y) (xs : ∀ p, 0 ≤ (x p).re ∧ (x p).re ≤ n) (s : ℝ) :
    MeasurableSet {p | WithinT ⟨E, ω (f p), n, μ, K⟩ T R (x p) (y p) s} := by
  have e : {p | WithinT ⟨E, ω (f p), n, μ, K⟩ T R (x p) (y p) s}
      = ⋃ k : ℕ, ⋃ m : ℕ, ⋃ σ : Fin k → Option (Fin m × Fin m),
        {p | ∃ w : Fin m → ℂ, (∀ i, w i ∈ ω (f p) ∪ ∅) ∧
          (p, w) ∈ (⋂ i, ⋂ e, ⋂ _ : σ i = some e,
              {r : α × (Fin m → ℂ) | E (ω (f r.1) ∪ ∅) (r.2 e.1) (r.2 e.2)}) ∩
            (fun r : α × (Fin m → ℂ) => (x r.1, y r.1, r.2)) ⁻¹'
              {t | ∃ z, Cond n μ K s T R σ t.1 t.2.1 t.2.2 z}} := by
    ext p
    have valid : Valid ⟨E, ω (f p), n, μ, K⟩ := ⟨hv.one_le_μ, hv.one_le_K, hv.n_nonneg⟩
    rw [mem_setOf_eq, withinT_iff valid (show x p ∈ strip ⟨E, ω (f p), n, μ, K⟩ from xs p)]
    simp only [mem_iUnion, mem_setOf_eq, union_empty, mem_inter_iff, mem_iInter, mem_preimage]
  rw [e]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun σ => ?_
  refine h.meas_tuple finite_empty m hf (MeasurableSet.inter ?_ ?_)
  · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun e =>
      MeasurableSet.iInter fun _ => ?_
    exact Meas.meas_adj h finite_empty hE (hf.comp measurable_fst)
      ((measurable_pi_apply e.1).comp measurable_snd)
      ((measurable_pi_apply e.2).comp measurable_snd)
  · refine (isClosed_exists_cond hv.one_le_μ hv.one_le_K s hT hR σ).measurableSet.preimage ?_
    exact (hx.comp measurable_fst).prodMk ((hy.comp measurable_fst).prodMk measurable_snd)

lemma measurableSet_within (h : Meas.RandomPoints ω) (hE : IsNetworkRule E)
    (hv : Valid ⟨E, ∅, n, μ, K⟩) {R : Set (ℂ × ℂ)} (hR : IsClosed R) {α : Type u}
    [MeasurableSpace α] {f : α → Ω} (hf : Measurable f) {x y : α → ℂ} (hx : Measurable x)
    (hy : Measurable y) (xs : ∀ p, 0 ≤ (x p).re ∧ (x p).re ≤ n) (s : ℝ) :
    MeasurableSet {p | Within ⟨E, ω (f p), n, μ, K⟩ R (x p) (y p) s} := by
  simp only [within_eq_univ]
  exact measurableSet_withinT h hE hv isClosed_univ hR hf hx hy xs s

/-- The infimum of the rational levels which are reached. -/
lemma measurable_sInf_level {α : Type*} [MeasurableSpace α] {W : ℚ → Set α}
    (hW : ∀ s, MeasurableSet (W s)) (h0 : ∀ s p, p ∈ W s → (0 : ℝ) ≤ s) :
    Measurable fun p => sInf ((fun s : ℚ => (s : ℝ)) '' {s | p ∈ W s}) := by
  refine measurable_of_Iio fun t => ?_
  have e : (fun p => sInf ((fun s : ℚ => (s : ℝ)) '' {s | p ∈ W s})) ⁻¹' Iio t
      = (⋃ s : ℚ, ⋃ _ : (s : ℝ) < t, W s) ∪ ((⋂ s : ℚ, (W s)ᶜ) ∩ {_p | 0 < t}) := by
    ext p
    have bdd : BddBelow ((fun s : ℚ => (s : ℝ)) '' {s | p ∈ W s}) :=
      ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact h0 s p hs⟩
    simp only [mem_preimage, mem_Iio, mem_union, mem_iUnion, mem_inter_iff, mem_iInter,
      mem_compl_iff, mem_setOf_eq, exists_prop]
    by_cases ne : ∃ s, p ∈ W s
    · obtain ⟨s0, hs0⟩ := ne
      have ne' : ((fun s : ℚ => (s : ℝ)) '' {s | p ∈ W s}).Nonempty := ⟨_, s0, hs0, rfl⟩
      constructor
      · intro lt
        obtain ⟨_, ⟨s, hs, rfl⟩, st⟩ := (csInf_lt_iff bdd ne').1 lt
        exact Or.inl ⟨s, st, hs⟩
      · rintro (⟨s, st, hs⟩ | ⟨none, -⟩)
        · exact (csInf_lt_iff bdd ne').2 ⟨_, ⟨s, hs, rfl⟩, st⟩
        · exact absurd hs0 (none s0)
    · rw [not_exists] at ne
      have em : {s | p ∈ W s} = ∅ := eq_empty_of_forall_notMem ne
      rw [em, image_empty, Real.sInf_empty]
      exact ⟨fun lt => Or.inr ⟨ne, lt⟩, fun h => h.elim
        (fun ⟨s, _, hs⟩ => absurd hs (ne s)) And.right⟩
  rw [e]
  exact (MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => hW s).union
    ((MeasurableSet.iInter fun s => (hW s).compl).inter (MeasurableSet.const _))

/-- The level function of the walks from `x` to an end related to `y`. -/
noncomputable def level (M : Map) (R : Set (ℂ × ℂ)) (x y : ℂ) : ℝ :=
  sInf ((fun s : ℚ => (s : ℝ)) '' {s : ℚ | Within M R x y s})

lemma measurable_level (h : Meas.RandomPoints ω) (hE : IsNetworkRule E)
    (hv : Valid ⟨E, ∅, n, μ, K⟩) {R : Set (ℂ × ℂ)} (hR : IsClosed R) {α : Type u}
    [MeasurableSpace α] {f : α → Ω} (hf : Measurable f) {x y : α → ℂ} (hx : Measurable x)
    (hy : Measurable y) (xs : ∀ p, 0 ≤ (x p).re ∧ (x p).re ≤ n) :
    Measurable fun p => level ⟨E, ω (f p), n, μ, K⟩ R (x p) (y p) := by
  refine measurable_sInf_level
    (W := fun s : ℚ => {p | Within ⟨E, ω (f p), n, μ, K⟩ R (x p) (y p) s})
    (fun s => measurableSet_within h hE hv hR hf hx hy xs _) fun s p hp => ?_
  obtain ⟨b, -, l, -, c⟩ := hp
  have valid : Valid ⟨E, ω (f p), n, μ, K⟩ := ⟨hv.one_le_μ, hv.one_le_K, hv.n_nonneg⟩
  exact (cost_nonneg valid l).trans c

/-- The level is the infimum of the costs of the walks. -/
lemma level_eq (hv : Valid M) {R : Set (ℂ × ℂ)} {x y : ℂ} {c : ℝ}
    (lower : ∀ b, (y, b) ∈ R → ∀ l, Walk M x b l → c ≤ cost M l)
    (upper : ∀ ε > (0 : ℝ), ∃ b, (y, b) ∈ R ∧ ∃ l, Walk M x b l ∧ cost M l < c + ε) :
    level M R x y = c := by
  have bdd : BddBelow ((fun s : ℚ => (s : ℝ)) '' {s : ℚ | Within M R x y s}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, ⟨b, -, l, -, cs⟩, rfl⟩
    exact (cost_nonneg hv l).trans cs
  have mem : ∀ ε > (0 : ℝ), ∃ s : ℚ, Within M R x y s ∧ (s : ℝ) < c + ε := by
    intro ε hε
    obtain ⟨b, hb, l, hl, lt⟩ := upper ε hε
    obtain ⟨s, h1, h2⟩ := exists_rat_btwn lt
    exact ⟨s, ⟨b, hb, l, hl, h1.le⟩, h2⟩
  obtain ⟨s0, hs0, -⟩ := mem 1 one_pos
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_csInf ⟨_, s0, hs0, rfl⟩ ?_)
  · obtain ⟨s, hs, lt⟩ := mem ε hε
    exact (csInf_le bdd ⟨s, hs, rfl⟩).trans lt.le
  · rintro _ ⟨s, ⟨b, hb, l, hl, cs⟩, rfl⟩
    exact (lower b hb l hl).trans cs

/-- Ends which are equal. -/
def same : Set (ℂ × ℂ) := {p | p.2 = p.1}

/-- Ends on the right face. -/
def rightFace (n : ℝ) : Set (ℂ × ℂ) := {p | p.2.re = n}

lemma isClosed_same : IsClosed same := isClosed_eq continuous_snd continuous_fst

lemma isClosed_rightFace (n : ℝ) : IsClosed (rightFace n) :=
  isClosed_eq (Complex.continuous_re.comp continuous_snd) continuous_const

lemma level_same (hv : Valid M) {x y : ℂ} (hj : Joined M x y) : level M same x y = d M x y := by
  refine level_eq hv (fun b hb l hl => ?_) fun ε hε => ?_
  · have e : b = y := hb
    exact d_le_cost hv (e ▸ hl)
  · obtain ⟨l, hl, lt⟩ := exists_walk_lt hj hε
    exact ⟨y, rfl, l, hl, lt⟩

lemma level_right (hv : Valid M) {x : ℂ}
    (hj : ∀ y, y ∈ strip M → y.re = M.n → Joined M x y) :
    level M (rightFace M.n) x 0 = toRight M x := by
  have zero : (⟨M.n, 0⟩ : ℂ) ∈ strip M := ⟨hv.n_nonneg, le_rfl⟩
  refine level_eq hv (fun b hb l hl => ?_) fun ε hε => ?_
  · have bn : b.re = M.n := hb
    have bs : b ∈ strip M := ⟨bn ▸ hv.n_nonneg, bn.le⟩
    exact (toRight_le hv x bs bn).trans (d_le_cost hv hl)
  · have ne : (d M x '' {y | y ∈ strip M ∧ y.re = M.n}).Nonempty := ⟨_, _, ⟨zero, rfl⟩, rfl⟩
    obtain ⟨_, ⟨y, ⟨ys, ye⟩, rfl⟩, lt⟩ := exists_lt_of_csInf_lt ne
      (show sInf (d M x '' {y | y ∈ strip M ∧ y.re = M.n}) < toRight M x + ε / 2 from
        lt_add_of_pos_right _ (half_pos hε))
    obtain ⟨l, hl, lt'⟩ := exists_walk_lt (hj y ys ye) (half_pos hε)
    exact ⟨y, ye, l, hl, by linarith⟩

/-! ### Connectedness -/

/-- Any two points of the cut map are joined. -/
def Connected (M : Map) : Prop := ∀ u v, OnMap M u → OnMap M v → Joined M u v

/-- The cut map is connected if the network is and it has points beyond both faces. -/
lemma connected_of_network (hv : Valid M)
    (net : ∀ v ∈ M.V, ∀ w ∈ M.V, ∃ l : List ℂ, l.IsChain (M.E M.V) ∧ (∀ u ∈ l, u ∈ M.V) ∧
      l.head? = some v ∧ l.getLast? = some w)
    (left : ∃ v ∈ M.V, v.re ≤ 0) (right : ∃ v ∈ M.V, M.n ≤ v.re) : Connected M := by
  obtain ⟨a, ha, a0⟩ := left
  obtain ⟨b, hb, bn⟩ := right
  have route : ∀ v ∈ M.V, ∀ w ∈ M.V, Joined M (clamp M v) (clamp M w) := by
    intro v hv' w hw
    obtain ⟨l, chain, mem, hh, hl⟩ := net v hv' w hw
    refine (cheap_route hv l v w ?_ hh hl).1
    refine List.isChain_iff_getElem.2 fun i hi => ?_
    exact ⟨_, _, mem _ (List.getElem_mem _), mem _ (List.getElem_mem _),
      (List.isChain_iff_getElem.1 chain) i hi, left_mem_segment ℝ _ _,
      right_mem_segment ℝ _ _⟩
  have ca : (clamp M a).re = 0 := max_eq_left ((min_le_right _ _).trans a0)
  have cb : (clamp M b).re = M.n := by
    change max 0 (min M.n b.re) = M.n
    rw [min_eq_left bn, max_eq_right hv.n_nonneg]
  have hub : ∀ u, OnMap M u → Joined M u (clamp M a) := by
    intro u hu
    rcases hu.2 with e | f | f
    · obtain ⟨p, q, hp, hq, pq, us, -⟩ := e
      have e1 : OnEdge M u p := ⟨p, q, hp, hq, pq, us, left_mem_segment ℝ _ _⟩
      have c := (cheap_clamp hv e1).1
      rw [clamp_of_mem hu.1] at c
      exact c.trans (route p hp a ha)
    · exact ⟨_, walk_step ⟨hu.1, clamp_mem hv a,
        Or.inr ⟨f.trans ca.symm, Or.inl f⟩⟩⟩
    · have s : Joined M u (clamp M b) := ⟨_, walk_step ⟨hu.1, clamp_mem hv b,
        Or.inr ⟨f.trans cb.symm, Or.inr f⟩⟩⟩
      exact s.trans (route b hb a ha)
  exact fun u v hu hv' => (hub u hu).trans (hub v hv').symm

/-- Almost surely there are points of the process in every half plane to the left or right. -/
lemma ae_beyond [IsProbabilityMeasure P] (h : IsPoissonProcess P ω) (t : ℝ) :
    ∀ᵐ a ∂P, (∃ v ∈ ω a, v.re ≤ t) ∧ ∃ v ∈ ω a, t ≤ v.re := by
  have one : ∀ c : ℕ → ℂ, ∀ᵐ a ∂P, ∃ R : ℕ, (ω a ∩ ball (c R) R).Nonempty := by
    intro c
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun R : ℕ =>
      ENNReal.ofReal (Real.exp (-(R : ℝ)))) ?_ fun R => ?_) zero_le
    · rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · simp [prob_le_one]
    have R1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have vol : (R : ℝ) ≤ (volume (ball (c R) R)).toReal := by
      rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (Nat.cast_nonneg R), ENNReal.coe_toReal, NNReal.coe_real_pi]
      have h1 : (R : ℝ) * 1 ≤ R ^ 2 * Real.pi := by
        refine mul_le_mul ?_ (by linarith [Real.pi_gt_three]) zero_le_one (by positivity)
        exact le_self_pow₀ R1 two_ne_zero
      linarith
    refine le_trans (measure_mono fun a ha => ?_)
      ((h.void (measurableSet_ball (x := c R) (ε := (R : ℝ))) isBounded_ball).le.trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg vol))))
    have em : ω a ∩ ball (c R) R = ∅ :=
      not_nonempty_iff_eq_empty.1 fun ne => ha ⟨R, ne⟩
    change (ω a ∩ ball (c R) R).ncard = 0
    rw [em, ncard_empty]
  filter_upwards [one (fun R => ((t - R : ℝ) : ℂ)), one (fun R => ((t + R : ℝ) : ℂ))] with a h1 h2
  have re : ∀ (v : ℂ) (s R : ℝ), v ∈ ball (s : ℂ) R → |v.re - s| < R := by
    intro v s R hv
    have := (Complex.abs_re_le_norm (v - s)).trans_lt (by rwa [← dist_eq_norm, ← mem_ball])
    simpa using this
  obtain ⟨R, v, hv, b⟩ := h1
  obtain ⟨R', v', hv', b'⟩ := h2
  have := (abs_lt.1 (re _ _ _ b)).2
  have := (abs_lt.1 (re _ _ _ b')).1
  exact ⟨⟨v, hv, by linarith⟩, v', hv', by linarith⟩

/-- **Almost surely the cut map is connected.** -/
lemma ae_connected [IsProbabilityMeasure P] (h : IsPoissonProcess P ω) (hE : IsNetworkRule E)
    (hv : Valid ⟨E, ∅, n, μ, K⟩) : ∀ᵐ a ∂P, Connected ⟨E, ω a, n, μ, K⟩ := by
  filter_upwards [h.ae_exists_shortest hE, ae_beyond h 0, ae_beyond h n] with a ha h0 hn
  refine connected_of_network ⟨hv.one_le_μ, hv.one_le_K, hv.n_nonneg⟩ (fun v hv' w hw => ?_)
    h0.1 hn.2
  obtain ⟨l, hl, -⟩ := ha ∅ finite_empty {v} {w} (finite_singleton _) (by simpa using hv')
    (by simpa using hw) (singleton_nonempty _) (singleton_nonempty _)
  rw [union_empty] at hl
  obtain ⟨x, hx, head⟩ := hl.head
  obtain ⟨y, hy, last⟩ := hl.last
  rw [mem_singleton_iff] at hx hy
  subst hx hy
  exact ⟨l, hl.chain, hl.mem, head, last⟩

end Cut
end ProximityRoutesKPZ
