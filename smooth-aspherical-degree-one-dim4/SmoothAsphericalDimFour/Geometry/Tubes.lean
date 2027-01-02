/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.PlanePolytope
public import SmoothAsphericalDimFour.Geometry.Sections

/-!
# The directions of the tube of one simplex

For each simplex `S` there is a smooth family `σ x` of right inverses of the functions `w v`, `v ∈ S`,
which is killed by `dg_q` near the points of the planes of `S` on the mirror of `q`
(`exists_directions`).  The tube of `S` is `(e, z) ↦ e + σ e z`.
-/

@[expose] public section

open Set Filter Topology
open scoped BigOperators ContDiff

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

/-- Near a compact set, the functions that are almost `≤ 0` are `≤ 0` at one point of the set. -/
theorem exists_delta_near {E Q : Type*} [NormedAddCommGroup E] [ProperSpace E] [Finite Q]
    {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) (g : Q → E → ℝ) (hg : ∀ q, Continuous (g q)) :
    ∃ δ > 0, ∀ x, Metric.infDist x K ≤ δ → ∃ y ∈ K, ∀ q, g q x ≤ δ → g q y ≤ 0 := by
  have main : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ R : Set Q,
      ∀ x, Metric.infDist x K ≤ δ → (∀ q ∈ R, g q x ≤ δ) → ∃ y ∈ K, ∀ q ∈ R, g q y ≤ 0 := by
    refine eventually_all.2 fun R => ?_
    by_cases h : ∃ y ∈ K, ∀ q ∈ R, g q y ≤ 0
    · exact Eventually.of_forall fun _ _ _ _ => h
    set f : E → ℝ := fun x => Metric.infDist x K + ∑ q ∈ R.toFinite.toFinset, max (g q x) 0 with hf
    have hfc : Continuous f :=
      (Metric.continuous_infDist_pt K).add
        (continuous_finsetSum _ fun q _ => (hg q).max continuous_const)
    set N : Set E := Metric.cthickening 1 K with hN
    have hNc : IsCompact N := hK.cthickening
    have hKN : K ⊆ N := Metric.self_subset_cthickening K
    obtain ⟨z, hzN, hz⟩ := hNc.exists_isMinOn (hne.mono hKN) hfc.continuousOn
    have hpos : 0 < f z := by
      have hnn : ∀ q ∈ R.toFinite.toFinset, 0 ≤ max (g q z) 0 := fun _ _ => le_max_right _ _
      have h0 : 0 ≤ f z := add_nonneg Metric.infDist_nonneg (Finset.sum_nonneg hnn)
      refine h0.lt_of_ne fun e => h ?_
      have h1 := (add_eq_zero_iff_of_nonneg Metric.infDist_nonneg (Finset.sum_nonneg hnn)).1 e.symm
      refine ⟨z, (hK.isClosed.mem_iff_infDist_zero hne).2 h1.1, fun q hq => ?_⟩
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h1.2 q (R.toFinite.mem_toFinset.2 hq)
      exact (le_max_left _ _).trans this.le
    set n : ℝ := R.toFinite.toFinset.card + 1 with hn
    have hn0 : 0 < n := by positivity
    have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < min 1 (f z / (n + 1)) :=
      (eventually_lt_nhds (lt_min one_pos (by positivity))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hsmall, self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ) x hx hR
    exfalso
    have hxN : x ∈ N := by
      rw [hN, hK.cthickening_eq_biUnion_closedBall zero_le_one]
      obtain ⟨y, hy, hxy⟩ := hK.exists_infDist_eq_dist hne x
      refine mem_iUnion₂.2 ⟨y, hy, Metric.mem_closedBall.2 ?_⟩
      rw [← hxy]
      exact hx.trans (hδ.le.trans (min_le_left _ _))
    have h1 : f z ≤ f x := hz hxN
    have h2 : f x ≤ δ + R.toFinite.toFinset.card * δ := by
      refine add_le_add hx ?_
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun q hq => ?_
      exact max_le (hR q (R.toFinite.mem_toFinset.1 hq)) hδ0.le
    have h3 : δ * (n + 1) < f z := (lt_div_iff₀ (by positivity)).1 (hδ.trans_le (min_le_right _ _))
    have h4 : δ + R.toFinite.toFinset.card * δ = δ * n := by
      rw [hn]
      ring
    have h5 : δ * n ≤ δ * (n + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
    linarith
  obtain ⟨δ, h, hδ⟩ := (main.and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, fun x hx => ?_⟩
  obtain ⟨y, hy, h'⟩ := h {q | g q x ≤ δ} x hx fun q hq => hq
  exact ⟨y, hy, fun q hq => h' q hq⟩

/-- A finite set of pairwise comparable finite sets can be listed as a strictly increasing chain. -/
theorem exists_chain_enum {α β : Type*} (f : α → Finset β) (hf : Function.Injective f) (R : Finset α)
    (hR : ∀ a ∈ R, ∀ b ∈ R, f a ⊆ f b ∨ f b ⊆ f a) (hne : R.Nonempty) :
    ∃ (j : ℕ) (s : Fin (j + 1) → α), (∀ a b, a < b → f (s a) ⊂ f (s b)) ∧
      (∀ a, s a ∈ R) ∧ ∀ r ∈ R, ∃ a, s a = r := by
  classical
  set T : Finset ℕ := R.image fun r => (f r).card with hT
  have hTne : T.Nonempty := hne.image _
  obtain ⟨j, hj⟩ : ∃ j, T.card = j + 1 := ⟨T.card - 1, by
    have := hTne.card_pos
    omega⟩
  set e := T.orderEmbOfFin hj with he
  have pre : ∀ a, ∃ r ∈ R, (f r).card = e a := fun a =>
    Finset.mem_image.1 (T.orderEmbOfFin_mem hj a)
  choose s hsR hs using pre
  have same : ∀ a ∈ R, ∀ b ∈ R, (f a).card = (f b).card → a = b := by
    intro a ha b hb h
    rcases hR a ha b hb with h' | h'
    · exact hf (Finset.eq_of_subset_of_card_le h' h.ge)
    · exact hf (Finset.eq_of_subset_of_card_le h' h.le).symm
  refine ⟨j, s, fun a b hab => ?_, hsR, fun r hr => ?_⟩
  · have hc : (f (s a)).card < (f (s b)).card := by
      rw [hs, hs]
      exact e.strictMono hab
    rcases hR _ (hsR a) _ (hsR b) with h | h
    · exact Finset.ssubset_iff_subset_ne.2 ⟨h, fun h' => hc.ne (congrArg Finset.card h')⟩
    · exact absurd (Finset.card_le_card h) (not_le.2 hc)
  · have hm : (f r).card ∈ T := Finset.mem_image_of_mem _ hr
    have : (f r).card ∈ Set.range e := by
      rw [he, Finset.range_orderEmbOfFin]
      exact hm
    obtain ⟨a, ha⟩ := this
    exact ⟨a, same _ (hsR a) r hr (by rw [hs, ha])⟩

namespace PlaneData

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype X] [DecidableEq X] (D : PlaneData E X)
variable {ε R ν : ℝ}

/-- The linear parts of the functions of the vertices of `S`. -/
def wS (S : Finset X) : E →L[ℝ] (S → ℂ) :=
  ContinuousLinearMap.pi fun v => (D.w v.1).linear.toContinuousLinearMap

/-- The derivative of the function of a face. -/
def dm (q : Face (D.P1 ε R ν)) : E →L[ℝ] ℝ :=
  (meanOn (D.P1 ε R ν) q.1).linear.toContinuousLinearMap

/-- **The directions of the tube of a simplex.** -/
theorem exists_directions (hν : 0 < ν) (hc : IsCompact (poly (D.P1 ε R ν)))
    (hpt : ∀ S, D.Simp S → ∀ c, D.P1 ε R ν c (D.pt S) < 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ S, D.Simp S → ∃ δ > 0, ∃ σ : E → (S → ℂ) →L[ℝ] E,
      ContDiff ℝ ∞ σ ∧ (∀ x, (D.wS S).comp (σ x) = ContinuousLinearMap.id ℝ (S → ℂ)) ∧
        ∀ x, Metric.infDist x (poly (D.cons ε R ν S) ∩ {y | ∀ q : Face (D.P1 ε R ν), 0 ≤ D.gfun t q y}) ≤ δ →
          ∀ q : Face (D.P1 ε R ν), D.gfun t q x ≤ δ → (D.dm q).comp (σ x) = 0 := by
  classical
  have hF : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ S, D.Simp S → ∀ x ∈ poly (D.cons ε R ν S),
      (∀ q : Face (D.P1 ε R ν), 0 ≤ D.gfun t q x) →
      (∀ q : Face (D.P1 ε R ν), D.gfun t q x = 0 → ∀ v ∈ S, D.OnPlane v q.1) ∧
        ∀ q q' : Face (D.P1 ε R ν), D.gfun t q x = 0 → D.gfun t q' x = 0 →
          q.1 ⊆ q'.1 ∨ q'.1 ⊆ q.1 := by
    refine eventually_all.2 fun S => ?_
    by_cases hS : D.Simp S
    · filter_upwards [D.eventually_chain_on_planes hν hc S hS (hpt S hS)] with t ht _
      exact ht
    · exact Eventually.of_forall fun _ h => absurd h hS
  have hI : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ S, D.Simp S → ∀ q : Face (D.P1 ε R ν),
      0 < D.gfun t q (D.pt S) := by
    refine eventually_all.2 fun S => ?_
    by_cases hS : D.Simp S
    swap
    · exact Eventually.of_forall fun _ h => absurd h hS
    have := Fintype.ofFinite (Face (D.P1 ε R ν))
    have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ q : Face (D.P1 ε R ν), 0 < D.gfun t q (D.pt S) := by
      refine eventually_all.2 fun q => ?_
      have hne := activeOn_nonempty _ q.2
      have hlt : meanOn (D.P1 ε R ν) q.1 (D.pt S) < 1 := by
        have h1 := one_sub_meanOn (D.P1 ε R ν) hne (D.pt S)
        have h2 : 0 < ((activeOn (D.P1 ε R ν) q.1).card : ℝ)⁻¹ *
            ∑ j ∈ activeOn (D.P1 ε R ν) q.1, (1 - D.P1 ε R ν j (D.pt S)) :=
          mul_pos (inv_pos.2 (by exact_mod_cast hne.card_pos))
            (Finset.sum_pos (fun j _ => sub_pos.2 (hpt S hS j)) hne)
        linarith
      have hsm := (tendsto_pow_zero (n := D.dim q + 1) (by omega)).eventually_lt_const
        (sub_pos.2 hlt)
      filter_upwards [hsm] with t ht
      unfold gfun
      linarith
    filter_upwards [h] with t ht _
    exact ht
  filter_upwards [hF, hI] with t ht hint S hS
  set K : Set E := poly (D.cons ε R ν S) ∩ {y | ∀ q : Face (D.P1 ε R ν), 0 ≤ D.gfun t q y} with hK
  have hgc : ∀ q : Face (D.P1 ε R ν), Continuous (D.gfun t q) := fun q => by
    have := (meanOn (D.P1 ε R ν) q.1).continuous_of_finiteDimensional
    unfold gfun
    fun_prop
  have hKc : IsCompact K := by
    refine (D.isCompact_cons hc S).inter_right ?_
    have e : {y | ∀ q : Face (D.P1 ε R ν), 0 ≤ D.gfun t q y}
        = ⋂ q : Face (D.P1 ε R ν), {y | 0 ≤ D.gfun t q y} := by
      ext y
      simp
    rw [e]
    exact isClosed_iInter fun q => isClosed_le continuous_const (hgc q)
  have solve : ∀ (y : E), y ∈ K → ∃ σ : (S → ℂ) →L[ℝ] E,
      (D.wS S).comp σ = ContinuousLinearMap.id ℝ (S → ℂ) ∧
        ∀ q : Face (D.P1 ε R ν), D.gfun t q y ≤ 0 → (D.dm q).comp σ = 0 := by
    intro y hy
    obtain ⟨hon, hch⟩ := ht S hS y hy.1 hy.2
    have := Fintype.ofFinite (Face (D.P1 ε R ν))
    set A : Finset (Face (D.P1 ε R ν)) := Finset.univ.filter fun q => D.gfun t q y = 0 with hA
    have hmem : ∀ q, q ∈ A ↔ D.gfun t q y = 0 := fun q => by simp [hA]
    have act : ∀ q : Face (D.P1 ε R ν), D.gfun t q y ≤ 0 → q ∈ A := fun q h =>
      (hmem q).2 (le_antisymm h (hy.2 q))
    -- the chain of the faces of the mirrors at `y`
    have surj : ∀ (j : ℕ) (s : Fin (j + 1) → Face (D.P1 ε R ν)),
        (∀ a b, a < b → (s a).1 ⊂ (s b).1) → (∀ a, s a ∈ A) →
        ∀ (b : Fin (j + 1) → ℝ) (c : S → ℂ), ∃ x, (∀ a, D.dm (s a) x = b a) ∧ D.wS S x = c := by
      intro j s hs hsA b c
      set c' : X → ℂ := fun v => if h : v ∈ S then c ⟨v, h⟩ else 0 with hc'
      obtain ⟨x, h1, h2⟩ := D.surjective_chain_planes hc S hS (hpt S hS) s hs
        (fun a => hon _ ((hmem _).1 (hsA a))) b c'
      refine ⟨x, h1, funext fun v => ?_⟩
      have := h2 v.1 v.2
      simpa [hc', v.2, wS] using this
    rcases A.eq_empty_or_nonempty with h0 | hne
    · obtain ⟨σ, h1, -⟩ := exists_rightInverse_kill (D.wS S) (n := Empty)
        (fun k => k.elim) (fun _ c => by
          set c' : X → ℂ := fun v => if h : v ∈ S then c ⟨v, h⟩ else 0 with hc'
          obtain ⟨x, hx⟩ := D.surj S hS c'
          obtain ⟨x0, hx0⟩ := D.surj S hS 0
          refine ⟨x - x0, fun k => k.elim, funext fun v => ?_⟩
          have h3 := (D.w v.1).linearMap_vsub x x0
          rw [vsub_eq_sub, vsub_eq_sub] at h3
          change (D.w v.1).linear (x - x0) = c v
          rw [h3, hx v.1 v.2, hx0 v.1 v.2, Pi.zero_apply, sub_zero]
          simp [hc', v.2])
      refine ⟨σ, h1, fun q hq => ?_⟩
      have := act q hq
      rw [h0] at this
      exact absurd this (Finset.notMem_empty q)
    · obtain ⟨j, s, hs, hsA, hsur⟩ := exists_chain_enum (α := Face (D.P1 ε R ν))
        (fun q => q.1) (fun _ _ h => Subtype.ext h) A
        (fun a ha b hb => hch a b ((hmem a).1 ha) ((hmem b).1 hb)) hne
      obtain ⟨σ, h1, h2⟩ := exists_rightInverse_kill (D.wS S) (fun a => D.dm (s a))
        (surj j s hs hsA)
      refine ⟨σ, h1, fun q hq => ?_⟩
      obtain ⟨a, ha⟩ := hsur q (act q hq)
      rw [← ha]
      exact h2 a
  have hne : K.Nonempty :=
    ⟨D.pt S, D.mem_poly_cons.2 ⟨fun c => (hpt S hS c).le, D.w_pt S hS⟩,
      fun q => (hint S hS q).le⟩
  obtain ⟨δ, hδ, hnear⟩ := exists_delta_near hKc hne
    (fun q : Face (D.P1 ε R ν) => D.gfun t q) hgc
  set g' : Face (D.P1 ε R ν) → E → ℝ := fun q x => max (D.gfun t q x) (Metric.infDist x K) with hg'
  obtain ⟨σ, h1, h2, h3, -⟩ := exists_smooth_rightInverse (ι := Empty) (D.wS S) (fun q => D.dm q)
    g' (fun q => (hgc q).max (Metric.continuous_infDist_pt K)) δ (fun i => i.elim) (fun i => i.elim)
    (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun x => by
      by_cases hx : Metric.infDist x K ≤ δ
      · obtain ⟨y, hy, h⟩ := hnear x hx
        obtain ⟨σ, h1, h2⟩ := solve y hy
        exact ⟨σ, h1, fun q hq => h2 q (h q ((le_max_left _ _).trans hq))⟩
      · obtain ⟨y, hy⟩ := hne
        obtain ⟨σ, h1, -⟩ := solve y hy
        exact ⟨σ, h1, fun q hq => absurd ((le_max_right _ _).trans hq) hx⟩)
  exact ⟨δ, hδ, σ, h1, h2, fun x hx q hq => h3 x q (max_le hq hx)⟩

end PlaneData

end SmoothAsphericalDimFour.Geometry
