/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Sign.Derivative
public import FiniteRangeExclusion.Growth.Sign.Interpolate
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Pi

/-!
# Order gives every added reversible move a sign: proofs

The statements of `Statement.lean`, proved.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Sign

variable {X : Type*}

/-! ### The telescoping sum -/

theorem hasSum_telescope (f : ℤ → ℝ) (c : ℤ)
    (hf : Summable fun u => f u - if c ≤ u then (1 : ℝ) else 0) :
    HasSum (fun u => f (u + 1) - f u) 1 := by
  obtain ⟨b, hb⟩ : ∃ b : ℤ → ℝ, ∀ u, b u = if c ≤ u then (1 : ℝ) else 0 := ⟨_, fun _ => rfl⟩
  have b1 : ∀ u, c ≤ u → b u = 1 := fun u hu => (hb u).trans (if_pos hu)
  have b0 : ∀ u, ¬ c ≤ u → b u = 0 := fun u hu => (hb u).trans (if_neg hu)
  have h0 : Summable fun u => f u - b u := by
    simp only [hb]
    exact hf
  have h1 : HasSum (fun u => f (u + 1) - b (u + 1)) (∑' u, (f u - b u)) := by
    have h := ((Equiv.addRight (1 : ℤ)).hasSum_iff (f := fun u => f u - b u)).2 h0.hasSum
    simpa only [Function.comp_def, Equiv.coe_addRight] using h
  -- the sum for the step function has one term
  have h2 : HasSum (fun u => b (u + 1) - b u) (b (c - 1 + 1) - b (c - 1)) := by
    refine hasSum_single (c - 1) fun u hu => ?_
    by_cases h5 : c ≤ u
    · rw [b1 (u + 1) (by omega), b1 u h5, sub_self]
    · rw [b0 (u + 1) (by omega), b0 u h5, sub_self]
  rw [b1 (c - 1 + 1) (by omega), b0 (c - 1) (by omega), sub_zero] at h2
  have h6 := (h1.sub h0.hasSum).add h2
  rw [sub_self, zero_add] at h6
  refine h6.congr_fun fun u => ?_
  ring

/-! ### Convergence and Duhamel's formula -/

theorem summable_chain {ν a : X → ℝ} {R R' : Op X} (hR : Dual ν R R')
    (hRa : Summable fun h => ν h * R a h) {G : X → ℝ}
    (hG : Summable fun h => ν h * (G h - a h)) :
    ∀ l : List ((X → ℝ) × ℝ), (∀ p ∈ l, Factor ν a p.1) →
      Summable fun h => ν h * (chain R l G h - a h) := by
  intro l
  induction l with
  | nil =>
    intro _
    exact hG
  | cons p l ih =>
    intro hl
    obtain ⟨H, t⟩ := p
    have h1 := near_flow hR hRa t (ih fun p hp => hl p (List.mem_cons_of_mem _ hp))
    have hH : Factor ν a H := hl (H, t) List.mem_cons_self
    have e : ∀ h, ν h * (chain R ((H, t) :: l) G h - a h) =
        ν h * (H h * (flow R t (chain R l G) h - a h)) + ν h * ((H h - 1) * a h) := by
      intro h
      change ν h * (H h * flow R t (chain R l G) h - a h) = _
      ring
    simp only [e]
    exact (summable_bdd_mul hH.1 h1).add hH.2

/-- A linear map on `ι → ℝ` is determined by its values at the unit vectors. -/
theorem eq_sum_proj {ι : Type*} [Fintype ι] [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] ℝ) :
    L = ∑ i, L (unitVec i) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) := by
  ext x
  have h1 := LinearMap.pi_apply_eq_sum_univ (L : (ι → ℝ) →ₗ[ℝ] ℝ) x
  have h2 : (∑ i, L (unitVec i) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) x =
      ∑ i, L (unitVec i) * x i := by
    have h3 := map_sum (ContinuousLinearMap.apply ℝ ℝ x)
      (fun i => L (unitVec i) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) Finset.univ
    exact h3
  rw [h2]
  refine h1.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact mul_comm (x i) (L (unitVec i))

/-- **Duhamel's formula for `J`**, jointly in all rates. -/
theorem hasFDerivAt_J {ι : Type*} [Fintype ι] {ν a : X → ℝ} {R R' : Op X} {A A' : ι → Op X}
    (hR : Dual ν R R') (hA : ∀ i, Dual ν (A i) (A' i)) (hRa : Summable fun h => ν h * R a h)
    (hAa : ∀ i, Summable fun h => ν h * A i a h) {l : List ((X → ℝ) × ℝ)}
    (hl : ∀ p ∈ l, Factor ν a p.1) {G : X → ℝ} (hG : Summable fun h => ν h * (G h - a h))
    (r : ι → ℝ) :
    HasFDerivAt (fun r : ι → ℝ => J ν a (R + ∑ i, r i • A i) l G)
      (∑ i, response ν (R + ∑ i, r i • A i) (R' + ∑ i, r i • A' i) (A i) 1 l G •
        (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) r := by
  classical
  obtain ⟨w, hw1, hw2⟩ := exists_chain hR hA hRa hAa hG l hl
  obtain ⟨w', hw', hw''⟩ := hw2 r
  let L : Pairs X →L[ℝ] ℝ := (pair 1 bdd_one).comp (ContinuousLinearMap.snd ℝ ℝ (L1 X))
  have hJ : (fun r : ι → ℝ => J ν a (R + ∑ i, r i • A i) l G) = fun r => L (w r) := by
    funext r
    change ∑' h, ν h * (chain (R + ∑ i, r i • A i) l G h - a h) =
      ∑' h, (1 : X → ℝ) h * (w r).2 h
    refine tsum_congr fun h => ?_
    have h1 := (hw1 r).2 h
    rw [(hw1 r).1, one_mul] at h1
    rw [mul_sub, h1, add_sub_cancel_left]
    exact (one_mul _).symm
  have hL : ∀ i, (L.comp w') (unitVec i) =
      response ν (R + ∑ i, r i • A i) (R' + ∑ i, r i • A' i) (A i) 1 l G := fun i =>
    (hw'' i).2 1 bdd_one
  have hd : HasFDerivAt (fun r => L (w r)) (L.comp w') r := L.hasFDerivAt.comp r hw'
  rw [hJ]
  rw [eq_sum_proj (L.comp w')] at hd
  simp only [hL] at hd
  exact hd

/-! ### Moves in classes -/

section Moves

variable [DistribLattice X] {ι : Type*} [Fintype ι] {ν a : X → ℝ}

/-- For a move in classes the response is minus the integral of the covariances. -/
theorem response_move {R R' : Op X} (hR : Dual ν R R') (hRa : Summable fun h => ν h * R a h)
    {W : Classes X} (hW : W.Fits ν) (hWa : Summable fun h => ν h * W.move a h) {G : X → ℝ}
    (hG : Summable fun h => ν h * (G h - a h)) :
    ∀ l : List ((X → ℝ) × ℝ), (∀ p ∈ l, Factor ν a p.1) → ∀ B : X → ℝ, Bdd B →
      response ν R R' W.move B l G = -covariance ν W R R' B l G := by
  intro l
  induction l with
  | nil =>
    intro _ B _
    exact neg_zero.symm
  | cons p l ih =>
    intro hl B hB
    obtain ⟨H, t⟩ := p
    have hl' : ∀ p ∈ l, Factor ν a p.1 := fun p hp => hl p (List.mem_cons_of_mem _ hp)
    have hH : Factor ν a H := hl (H, t) List.mem_cons_self
    have hBH : Bdd (B * H) := hB.mul hH.1
    have h1 := ih hl' (flow R' t (B * H)) (bdd_flow hR hBH t)
    have h2 : ∀ s : ℝ, ∑' h, ν h * (flow R' (t - s) (B * H) h *
        W.move (flow R s (chain R l G)) h) =
        -∑' h, ν h * W.cov (flow R' (t - s) (B * H)) (flow R s (chain R l G)) h := by
      intro s
      have h3 := near_flow hR hRa s (summable_chain hR hRa hG l hl')
      have h4 := W.hasSum_mul_move hW (bdd_flow hR hBH (t - s))
        (summable_op (W.dual_move hW) hWa h3)
      rw [h4.tsum_eq, neg_neg]
    change (∫ s in (0 : ℝ)..t, ∑' h, ν h * (flow R' (t - s) (B * H) h *
        W.move (flow R s (chain R l G)) h)) + response ν R R' W.move (flow R' t (B * H)) l G =
      -((∫ s in (0 : ℝ)..t,
        ∑' h, ν h * W.cov (flow R' (t - s) (B * H)) (flow R s (chain R l G)) h) +
        covariance ν W R R' (flow R' t (B * H)) l G)
    simp only [h2]
    rw [h1, intervalIntegral.integral_neg, neg_add]

theorem summable_sum_move {R : Op X} (hRa : Summable fun h => ν h * R a h) {W : ι → Classes X}
    (hWa : ∀ i, Summable fun h => ν h * (W i).move a h) (r : ι → ℝ) :
    Summable fun h => ν h * (R + ∑ i, r i • (W i).move) a h := by
  have h1 : ∀ h, (∑ i, r i • (W i).move) a h = ∑ i, r i * (W i).move a h := by
    intro h
    have h2 : (∑ i, r i • (W i).move) a = ∑ i, (r i • (W i).move) a :=
      LinearMap.sum_apply _ _ _
    rw [h2]
    exact Finset.sum_apply h _ _
  have e : ∀ h, ν h * (R + ∑ i, r i • (W i).move) a h =
      ν h * R a h + ∑ i, r i * (ν h * (W i).move a h) := by
    intro h
    change ν h * (R a h + (∑ i, r i • (W i).move) a h) = _
    rw [h1, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp only [e]
  exact hRa.add (summable_sum fun i _ => (hWa i).mul_left (r i))

theorem hasFDerivAt_J_moves {R R' : Op X} (hR : Dual ν R R') (hRa : Summable fun h => ν h * R a h)
    {W : ι → Classes X} (hW : ∀ i, (W i).Fits ν)
    (hWa : ∀ i, Summable fun h => ν h * (W i).move a h) {l : List ((X → ℝ) × ℝ)}
    (hl : ∀ p ∈ l, Factor ν a p.1) {G : X → ℝ} (hG : Summable fun h => ν h * (G h - a h))
    (r : ι → ℝ) :
    HasFDerivAt (fun r : ι → ℝ => J ν a (R + ∑ i, r i • (W i).move) l G)
      (∑ i, (-covariance ν (W i) (R + ∑ i, r i • (W i).move) (R' + ∑ i, r i • (W i).move) 1 l G) •
        (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) r := by
  have h1 := hasFDerivAt_J hR (fun i => (W i).dual_move (hW i)) hRa hWa hl hG r
  have hdual : Dual ν (R + ∑ i, r i • (W i).move) (R' + ∑ i, r i • (W i).move) :=
    hR.add (Dual.sum' Finset.univ fun i => ((W i).dual_move (hW i)).smul (r i))
  have h2 : ∀ i, response ν (R + ∑ i, r i • (W i).move) (R' + ∑ i, r i • (W i).move) (W i).move
      1 l G = -covariance ν (W i) (R + ∑ i, r i • (W i).move) (R' + ∑ i, r i • (W i).move) 1 l G :=
    fun i => response_move hdual (summable_sum_move hRa hWa r) (hW i) (hWa i) hG l hl 1 bdd_one
  simp only [h2] at h1
  exact h1

/-! ### The sign -/

/-- Products of increasing nonnegative functions, moved by rules that keep order. -/
theorem chain_rising {R : Op X} (hR : KeepsOrder R) {G : X → ℝ}
    (hG : Bdd G ∧ Monotone G ∧ ∀ h, 0 ≤ G h) :
    ∀ l : List ((X → ℝ) × ℝ), (∀ p ∈ l, Bdd p.1 ∧ Monotone p.1 ∧ (∀ h, 0 ≤ p.1 h) ∧ 0 ≤ p.2) →
      Bdd (chain R l G) ∧ Monotone (chain R l G) ∧ ∀ h, 0 ≤ chain R l G h := by
  intro l
  induction l with
  | nil =>
    intro _
    exact hG
  | cons p l ih =>
    intro hl
    obtain ⟨H, t⟩ := p
    obtain ⟨h1, h2, h3⟩ := ih fun p hp => hl p (List.mem_cons_of_mem _ hp)
    obtain ⟨g1, g2, g3, ht⟩ := hl (H, t) List.mem_cons_self
    refine ⟨g1.mul (hR.bdd t ht _ h1), fun x y hxy => ?_, fun h => ?_⟩
    · exact mul_le_mul (g2 hxy) (hR.mono t ht _ h1 h2 hxy) (hR.nonneg t ht _ h1 h3 x) (g3 y)
    · exact mul_nonneg (g3 h) (hR.nonneg t ht _ h1 h3 h)

theorem covariance_nonneg {W : Classes X} (hν : ∀ h, 0 ≤ ν h) {R R' : Op X} (hR : KeepsOrder R)
    (hR' : KeepsOrder R') {G : X → ℝ} (hG : Bdd G ∧ Monotone G ∧ ∀ h, 0 ≤ G h) :
    ∀ l : List ((X → ℝ) × ℝ), (∀ p ∈ l, Bdd p.1 ∧ Monotone p.1 ∧ (∀ h, 0 ≤ p.1 h) ∧ 0 ≤ p.2) →
      ∀ B : X → ℝ, Bdd B → Monotone B → (∀ h, 0 ≤ B h) → 0 ≤ covariance ν W R R' B l G := by
  intro l
  induction l with
  | nil =>
    intro _ B _ _ _
    exact le_rfl
  | cons p l ih =>
    intro hl B hB1 hB2 hB3
    obtain ⟨H, t⟩ := p
    have hl' : ∀ p ∈ l, Bdd p.1 ∧ Monotone p.1 ∧ (∀ h, 0 ≤ p.1 h) ∧ 0 ≤ p.2 := fun p hp =>
      hl p (List.mem_cons_of_mem _ hp)
    obtain ⟨g1, g2, g3, ht⟩ := hl (H, t) List.mem_cons_self
    obtain ⟨c1, c2, -⟩ := chain_rising hR hG l hl'
    have b1 : Bdd (B * H) := hB1.mul g1
    have b2 : Monotone (B * H) := fun x y hxy => mul_le_mul (hB2 hxy) (g2 hxy) (g3 x) (hB3 y)
    have b3 : ∀ h, 0 ≤ (B * H) h := fun h => mul_nonneg (hB3 h) (g3 h)
    change 0 ≤ (∫ s in (0 : ℝ)..t,
        ∑' h, ν h * W.cov (flow R' (t - s) (B * H)) (flow R s (chain R l G)) h) +
        covariance ν W R R' (flow R' t (B * H)) l G
    refine add_nonneg (intervalIntegral.integral_nonneg ht fun s hs => ?_)
      (ih hl' _ (hR'.bdd t ht _ b1) (hR'.mono t ht _ b1 b2) (hR'.nonneg t ht _ b1 b3))
    exact tsum_nonneg fun h => mul_nonneg (hν h)
      (W.cov_nonneg (hR'.mono (t - s) (sub_nonneg.2 hs.2) _ b1 b2) (hR.mono s hs.1 _ c1 c2) h)

theorem antitoneOn_J {W : ι → Classes X} (hν : ∀ h, 0 ≤ ν h) (hW : ∀ i, (W i).Fits ν)
    {R R' : Op X} (hR : Dual ν R R') (hRa : Summable fun h => ν h * R a h)
    (hWa : ∀ i, Summable fun h => ν h * (W i).move a h) {D : Set (ι → ℝ)} (hD : Convex ℝ D)
    (hord : ∀ r ∈ D, KeepsOrder (R + ∑ i, r i • (W i).move) ∧
      KeepsOrder (R' + ∑ i, r i • (W i).move)) {l : List ((X → ℝ) × ℝ)}
    (hl : ∀ p ∈ l, Factor ν a p.1 ∧ Monotone p.1 ∧ (∀ h, 0 ≤ p.1 h) ∧ 0 ≤ p.2) {G : X → ℝ}
    (hG : Bdd G ∧ Monotone G ∧ ∀ h, 0 ≤ G h) (hGa : Summable fun h => ν h * (G h - a h)) :
    AntitoneOn (fun r : ι → ℝ => J ν a (R + ∑ i, r i • (W i).move) l G) D := by
  intro p hp q hq hpq
  -- the straight way from `p` to `q`
  let c : ℝ → ι → ℝ := fun s => p + s • (q - p)
  have hcD : ∀ s ∈ Set.Icc (0 : ℝ) 1, c s ∈ D := fun s hs => hD.add_smul_sub_mem hp hq hs
  have hc : ∀ s, HasDerivAt c (q - p) s := fun s => by
    have h1 := ((hasDerivAt_id s).smul_const (q - p)).const_add p
    rw [one_smul] at h1
    exact h1
  have hl1 : ∀ p ∈ l, Factor ν a p.1 := fun p hp => (hl p hp).1
  have hl2 : ∀ p ∈ l, Bdd p.1 ∧ Monotone p.1 ∧ (∀ h, 0 ≤ p.1 h) ∧ 0 ≤ p.2 := fun p hp =>
    ⟨(hl p hp).1.1, (hl p hp).2⟩
  let D' : ℝ → (ι → ℝ) →L[ℝ] ℝ := fun s =>
    ∑ i, (-covariance ν (W i) (R + ∑ i, c s i • (W i).move) (R' + ∑ i, c s i • (W i).move) 1 l G) •
      (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)
  let φ : ℝ → ℝ := fun s => J ν a (R + ∑ i, c s i • (W i).move) l G
  have hφ : ∀ s, HasDerivAt φ (D' s (q - p)) s := fun s =>
    (hasFDerivAt_J_moves hR hRa hW hWa hl1 hGa (c s)).comp_hasDerivAt s (hc s)
  have hval : ∀ s, D' s (q - p) = ∑ i, -covariance ν (W i) (R + ∑ i, c s i • (W i).move)
      (R' + ∑ i, c s i • (W i).move) 1 l G * (q i - p i) := by
    intro s
    exact map_sum (ContinuousLinearMap.apply ℝ ℝ (q - p)) (fun i =>
      (-covariance ν (W i) (R + ∑ i, c s i • (W i).move) (R' + ∑ i, c s i • (W i).move) 1 l G) •
        (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) Finset.univ
  have hneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, D' s (q - p) ≤ 0 := by
    intro s hs
    obtain ⟨o1, o2⟩ := hord _ (hcD s hs)
    rw [hval]
    refine Finset.sum_nonpos fun i _ => ?_
    have h1 : 0 ≤ covariance ν (W i) (R + ∑ i, c s i • (W i).move)
        (R' + ∑ i, c s i • (W i).move) 1 l G :=
      covariance_nonneg hν o1 o2 hG l hl2 1 bdd_one monotone_const fun _ => zero_le_one
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 h1) (sub_nonneg.2 (hpq i))
  have hanti : AntitoneOn φ (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s _ => (hφ s).continuousAt.continuousWithinAt)
      (fun s _ => (hφ s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hφ s).deriv]
    exact hneg s (interior_subset hs)
  have h01 := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    (zero_le_one' ℝ)
  have e0 : c 0 = p := by
    change p + (0 : ℝ) • (q - p) = p
    rw [zero_smul, add_zero]
  have e1 : c 1 = q := by
    change p + (1 : ℝ) • (q - p) = q
    rw [one_smul, add_sub_cancel]
  have f0 : φ 0 = J ν a (R + ∑ i, p i • (W i).move) l G := by
    change J ν a (R + ∑ i, c 0 i • (W i).move) l G = _
    rw [e0]
  have f1 : φ 1 = J ν a (R + ∑ i, q i • (W i).move) l G := by
    change J ν a (R + ∑ i, c 1 i • (W i).move) l G = _
    rw [e1]
  rw [f0, f1] at h01
  exact h01

end Moves

/-! ### The statements -/

theorem telescope : Statement.telescope := hasSum_telescope

theorem summable : Statement.summable := by
  intro X ν a R R' l G hR hRa hl hG
  exact summable_chain hR hRa hG l hl

theorem duhamel : Statement.duhamel := by
  intro X ι _ ν a R R' A A' l G r hR hA hRa hAa hl hG
  exact hasFDerivAt_J hR hA hRa hAa hl hG r

theorem fkg : Statement.fkg := by
  intro X _ W F G hF hG h
  exact W.cov_nonneg hF hG h

theorem windows : Statement.windows := by
  intro X ι _ _ W ν a R R' l G r hW hR hRa hWa hl hG
  exact hasFDerivAt_J_moves hR hRa hW hWa hl hG r

theorem sign : Statement.sign := by
  intro X _ W ν R R' l G hν hR hR' hl h1 h2 h3
  exact covariance_nonneg hν hR hR' ⟨h1, h2, h3⟩ l hl 1 bdd_one monotone_const fun _ => zero_le_one

theorem antitone : Statement.antitone := by
  intro X ι _ _ W ν a R R' l G D hν hW hR hRa hWa hD hord hl h1 h2 h3 hG
  exact antitoneOn_J hν hW hR hRa hWa hD hord hl ⟨h1, h2, h3⟩ hG

end FiniteRangeExclusion.Growth.Sign
