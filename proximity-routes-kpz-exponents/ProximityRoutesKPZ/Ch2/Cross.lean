/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.CrossTools

/-!
# Chapter 2, Corollary 5.2: the mean cost across the strip

The mean cost of crossing a strip of width `n` from a point of its left face is at least
`n - C n^δ`. Two strips with independent points are put side by side with a gap `n^δ`, which makes
the mean cost subadditive up to `C n^δ`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real ProbabilityTheory
open ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Cut
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Law

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω ω' : Ω → Set ℂ}

/-- **Mixing independent samples of two Poisson processes gives a Poisson process.** -/
theorem isPoisson_mix2 [IsProbabilityMeasure P] (h : IsPoissonProcess P ω)
    (h' : IsPoissonProcess P ω') {U : Set ℂ} (hU : MeasurableSet U) :
    IsPoissonProcess (P.prod P) fun p => mix U (ω p.1) (ω' p.2) := by
  have split : ∀ (a b : Ω) (A : Set ℂ), Bornology.IsBounded A →
      (mix U (ω a) (ω' b) ∩ A).ncard = (ω a ∩ (A ∩ U)).ncard + (ω' b ∩ (A \ U)).ncard := by
    intro a b A hA
    have e : mix U (ω a) (ω' b) ∩ A = ω a ∩ (A ∩ U) ∪ ω' b ∩ (A \ U) := by
      ext v
      simp only [mix, mem_inter_iff, mem_union, Set.mem_sdiff]
      tauto
    rw [e]
    refine ncard_union_eq (disjoint_left.2 fun v h1 h2 => h2.2.2 h1.2.2) ?_ ?_
    · exact h.finite_inter a (hA.subset inter_subset_left)
    · exact h'.finite_inter b (hA.subset sdiff_subset)
  have fin : ∀ (a b : Ω) (R : ℝ), (mix U (ω a) (ω' b) ∩ closedBall 0 R).Finite := by
    intro a b R
    refine ((h.locallyFinite a R).union (h'.locallyFinite b R)).subset ?_
    rintro v ⟨⟨h1, -⟩ | ⟨h1, -⟩, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have count : ∀ A : Set ℂ, MeasurableSet A → Bornology.IsBounded A →
      Measurable fun p : Ω × Ω => (mix U (ω p.1) (ω' p.2) ∩ A).ncard := by
    intro A hA hAb
    have e : (fun p : Ω × Ω => (mix U (ω p.1) (ω' p.2) ∩ A).ncard)
        = fun p => (ω p.1 ∩ (A ∩ U)).ncard + (ω' p.2 ∩ (A \ U)).ncard := by
      funext p
      exact split p.1 p.2 A hAb
    rw [e]
    exact ((h.measurable_count _ (hA.inter hU) (hAb.subset inter_subset_left)).comp
      measurable_fst).add ((h'.measurable_count _ (hA.diff hU)
        (hAb.subset sdiff_subset)).comp measurable_snd)
  refine ⟨fun p R => fin p.1 p.2 R, count, fun n A hA hAb hd k => ?_⟩
  rw [← h.law n A hA hAb hd k]
  set X : Ω → Fin n → ℕ := fun a i => (ω a ∩ (A i ∩ U)).ncard with hX
  set Y : Ω → Fin n → ℕ := fun a i => (ω a ∩ (A i \ U)).ncard with hY
  set Y' : Ω → Fin n → ℕ := fun a i => (ω' a ∩ (A i \ U)).ncard with hY'
  have Xm : Measurable X := Measurable.of_eval fun i =>
    h.measurable_count _ ((hA i).inter hU) ((hAb i).subset inter_subset_left)
  have Ym : Measurable Y := Measurable.of_eval fun i =>
    h.measurable_count _ ((hA i).diff hU) ((hAb i).subset sdiff_subset)
  have Y'm : Measurable Y' := Measurable.of_eval fun i =>
    h'.measurable_count _ ((hA i).diff hU) ((hAb i).subset sdiff_subset)
  have same : P.map Y' = P.map Y := by
    set G : Config → Fin n → ℕ := fun V i => (V.1 ∩ (A i \ U)).ncard with hG
    have Gm : Measurable G := Measurable.of_eval fun i =>
      randomPoints.count _ ((hA i).diff hU) ((hAb i).subset sdiff_subset)
    have e1 : Y' = G ∘ conf h' := rfl
    have e2 : Y = G ∘ conf h := rfl
    rw [e1, e2, ← Measure.map_map Gm (measurable_conf h'),
      ← Measure.map_map Gm (measurable_conf h), map_conf_eq h' h]
  have ind : IndepFun X Y P := h.indepFun_fin U (fun i => A i ∩ U) (fun i => A i \ U)
    (fun i => ⟨(hA i).inter hU, (hAb i).subset inter_subset_left, inter_subset_right⟩)
    (fun i => ⟨(hA i).diff hU, (hAb i).subset sdiff_subset, fun v hv => hv.2⟩)
  set S : Set ((Fin n → ℕ) × (Fin n → ℕ)) := {t | ∀ i, t.1 i + t.2 i = k i} with hS
  have Sm : MeasurableSet S := (to_countable S).measurableSet
  have e1 : {p : Ω × Ω | ∀ j, (mix U (ω p.1) (ω' p.2) ∩ A j).ncard = k j}
      = Prod.map X Y' ⁻¹' S := by
    ext p
    exact forall_congr' fun j => by rw [split p.1 p.2 (A j) (hAb j)]; rfl
  have e2 : {a | ∀ j, (ω a ∩ A j).ncard = k j} = (fun a => (X a, Y a)) ⁻¹' S := by
    ext a
    refine forall_congr' fun j => ?_
    have := ncard_mix h U a a (hAb j)
    rw [mix_self] at this
    change (ω a ∩ A j).ncard = k j ↔ (ω a ∩ (A j ∩ U)).ncard + (ω a ∩ (A j \ U)).ncard = k j
    rw [this]
  rw [e1, e2, ← Measure.map_apply (Xm.prodMap Y'm) Sm, ← Measure.map_apply (Xm.prodMk Ym) Sm,
    ← Measure.map_prod_map _ _ Xm Y'm, same,
    (indepFun_iff_map_prod_eq_prod_map_map Xm.aemeasurable Ym.aemeasurable).1 ind]

end Law

namespace Ch2

universe u

variable {E : Set ℂ → ℂ → ℂ → Prop} {V W : Set ℂ} {μ α : ℝ} {M : Map}

lemma toRight_nonneg (h : Valid M) (x : ℂ) : 0 ≤ toRight M x :=
  Real.sInf_nonneg (by rintro _ ⟨y, -, rfl⟩; exact d_nonneg h x y)

/-! ### Gluing two strips -/

set_option maxHeartbeats 1600000 in
/-- Two strips with a gap `g`: the cost across both is at most the sum of the two costs and a
multiple of the gap. -/
lemma glue (hE : IsNetworkRule E) {K K2 Λ : ℝ} (hμ : 1 ≤ μ) (hK : 1 ≤ K) (hK2 : 0 < K2)
    (hΛ : Λ = 10 * μ * (K2 + K + 1)) {n g m : ℕ} {V0 V1 : Set ℂ} {U : Set ℂ}
    (hU : ∀ z : ℂ, z ∈ U ↔ z.re < n + g / 2) (h0W : V0 ∩ U = W ∩ U)
    (h1W : (fun z => z + ((n + g : ℕ) : ℂ)) '' V1 ∩ Uᶜ = W ∩ Uᶜ) (hg : 1000 ≤ g)
    (hgn : g ≤ n) (hgK : μ * (K + 2) ≤ g) (hm : 4 * Λ * n + 10 ≤ m)
    (hocc0 : AllOcc V0 0 m (g / 100))
    (hocc1 : AllOcc ((fun z => z + ((n + g : ℕ) : ℂ)) '' V1) 0 m (g / 100))
    (con0 : Connected ⟨E, V0, n, μ, K⟩) (con1 : Connected ⟨E, V1, n, μ, K⟩)
    (conW : Conn ⟨E, W, (2 * n + g : ℕ), μ, K⟩ K2 m g) {j : ℤ}
    (hj : |(j : ℝ)| ≤ Λ * n + 2)
    (hX : d ⟨E, V0, n, μ, K⟩ (src 0) ⟨n, j⟩ ≤ toRight ⟨E, V0, n, μ, K⟩ (src 0) + K + 1)
    (hF : toRight ⟨E, V0, n, μ, K⟩ (src 0) ≤ K2 * (2 * n + 2))
    (hG : toRight ⟨E, V1, n, μ, K⟩ (src j) ≤ K2 * (2 * n + 2))
    (hD : Dirs ⟨E, V1, n, μ, K⟩ j g) :
    toRight ⟨E, W, (2 * n + g : ℕ), μ, K⟩ (src 0)
      ≤ toRight ⟨E, V0, n, μ, K⟩ (src 0) + toRight ⟨E, V1, n, μ, K⟩ (src j) + (K + 3)
        + K2 * (μ * (K + 2) + 2 + 3 * g) := by
  set M0 : Map := ⟨E, V0, n, μ, K⟩ with hM0
  set M1 : Map := ⟨E, V1, n, μ, K⟩ with hM1
  set MW : Map := ⟨E, W, (2 * n + g : ℕ), μ, K⟩ with hMW
  set L : ℂ := ((n + g : ℕ) : ℂ) with hL
  have Lre : L.re = (n : ℝ) + g := by simp [hL]
  have Lim : L.im = 0 := by simp [hL]
  have v0 : Valid M0 := ⟨hμ, hK, Nat.cast_nonneg _⟩
  have v1 : Valid M1 := ⟨hμ, hK, Nat.cast_nonneg _⟩
  have vW : Valid MW := ⟨hμ, hK, Nat.cast_nonneg _⟩
  have μ0 : 0 < μ := one_pos.trans_le hμ
  have g1000 : (1000 : ℝ) ≤ g := by exact_mod_cast hg
  have gnR : (g : ℝ) ≤ n := by exact_mod_cast hgn
  have n1000 : (1000 : ℝ) ≤ n := g1000.trans gnR
  have nn : 1 ≤ n := le_trans (by omega : 1 ≤ g) hgn
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have σ10 : (10 : ℝ) ≤ g / 100 := by linarith
  have Λ10 : 10 ≤ Λ := by
    have h1 : 1 ≤ μ * (K2 + K + 1) := one_le_mul_of_one_le_of_one_le hμ (by linarith)
    linarith [show Λ = 10 * (μ * (K2 + K + 1)) by rw [hΛ]; ring]
  have Λn : 10 * (n : ℝ) ≤ Λ * n := mul_le_mul_of_nonneg_right Λ10 (Nat.cast_nonneg _)
  have e4 : 4 * Λ * n = 4 * (Λ * n) := by ring
  set F : ℝ := toRight M0 (src 0) with hFd
  set G : ℝ := toRight M1 (src j) with hGd
  have F0 : 0 ≤ F := toRight_nonneg v0 _
  have G0 : 0 ≤ G := toRight_nonneg v1 _
  -- the lengths
  have big : μ * (K2 * (2 * n + 2) + K + 2) ≤ Λ * n := by
    have h1 : K2 * (2 * n + 2) ≤ K2 * (4 * n) := mul_le_mul_of_nonneg_left (by linarith) hK2.le
    have h2 : K + 2 ≤ (K + 2) * n := le_mul_of_one_le_right (by linarith) (by linarith)
    have h3 : K2 * (2 * n + 2) + K + 2 ≤ 10 * (K2 + K + 1) * n := by
      have h4 : 0 ≤ K2 * n := mul_nonneg hK2.le (Nat.cast_nonneg _)
      have h5 : 0 ≤ K * n := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      have e : 10 * (K2 + K + 1) * n = 10 * (K2 * n) + 10 * (K * n) + 10 * n := by ring
      have e' : K2 * (4 * n) = 4 * (K2 * n) := by ring
      have e'' : (K + 2) * n = K * n + 2 * n := by ring
      linarith
    refine (mul_le_mul_of_nonneg_left h3 μ0.le).trans_eq ?_
    rw [hΛ]
    ring
  -- the first strip
  have o0 : OnMap M0 (src 0) := ⟨⟨le_rfl, Nat.cast_nonneg _⟩, Or.inr (Or.inl rfl)⟩
  have e0 : OnMap M0 (⟨n, j⟩ : ℂ) := by
    have h0 : (0 : ℝ) ≤ (⟨n, j⟩ : ℂ).re := Nat.cast_nonneg _
    exact ⟨⟨h0, le_rfl⟩, Or.inr (Or.inr rfl)⟩
  obtain ⟨l0, w0, c0⟩ := exists_walk_lt (con0 _ _ o0 e0) one_pos
  obtain ⟨f, m0, r0, wm, wr, cadd, fre, sub0, ff, chain0⟩ :=
    first_right v0 n0 w0 rfl (by change (0 : ℝ) ≠ n; exact n0.symm)
  have fs : f ∈ strip M0 := ⟨by rw [fre]; exact Nat.cast_nonneg _, fre.le⟩
  have Fm : F ≤ cost M0 m0 := (toRight_le v0 (src 0) fs fre).trans (d_le_cost v0 wm)
  have cr : cost M0 r0 ≤ K + 2 := by linarith
  have cm : cost M0 m0 ≤ F + K + 2 := by
    have := cost_nonneg v0 r0
    linarith
  have fend : dist f ⟨n, j⟩ ≤ μ * (K + 2) := by
    have := dist_le_cost v0 _ _ _ wr.head wr.last
    rw [div_le_iff₀ μ0, mul_comm] at this
    exact this.trans (mul_le_mul_of_nonneg_left cr μ0.le)
  have near0 : ∀ p ∈ m0, dist p 0 ≤ Λ * n := by
    intro p hp
    have h1 := dist_start_le v0 wm hp
    have e : src 0 = 0 := by apply Complex.ext <;> simp [src]
    rw [e, dist_comm] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left (by linarith) μ0.le).trans big)
  -- the second strip
  have o1 : OnMap M1 (src j) := ⟨⟨le_rfl, Nat.cast_nonneg _⟩, Or.inr (Or.inl rfl)⟩
  obtain ⟨y1, l1, w1, y1re, c1⟩ := exists_near_opt v1 con1 o1 one_pos
  have sq1 : 1 ≤ √(g : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have D := (hD y1 l1 w1 y1re (by linarith)).1
  obtain ⟨z, pre, post, split, zre, hpost, wz, cz, zz, chain1⟩ :=
    last_left v1 n0 w1 rfl (by rw [y1re]; exact n0)
  have zsrc : dist z (src j) ≤ (g : ℝ) ^ (3 / 5 : ℝ) := D pre z post split zre hpost
  have zg : dist z (src j) ≤ g := by
    refine zsrc.trans ?_
    have := rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ g by linarith)
      (show (3 / 5 : ℝ) ≤ 1 by norm_num)
    rwa [rpow_one] at this
  have srcj : dist (src j) 0 ≤ Λ * n + 2 := by
    have e : src j = ((j : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp [src]
    rw [dist_zero_right, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact hj
  have near1 : ∀ p ∈ z :: post, dist p 0 ≤ 2 * (Λ * n) + 2 := by
    intro p hp
    have h1 := dist_start_le v1 w1 (show p ∈ l1 by rw [split]; exact List.mem_append_right _ hp)
    have h2 : dist (src j) p ≤ Λ * n :=
      h1.trans ((mul_le_mul_of_nonneg_left (by linarith) μ0.le).trans big)
    have h3 := dist_triangle p (src j) 0
    rw [dist_comm p (src j)] at h3
    linarith
  have nL : ‖L‖ = (n : ℝ) + g := by
    rw [hL, Complex.norm_natCast]
    push_cast
    ring
  have near1L : ∀ p ∈ z :: post, dist (p + L) 0 ≤ 3 * (Λ * n) := by
    intro p hp
    have h1 := near1 p hp
    rw [dist_zero_right] at h1 ⊢
    have := norm_add_le p L
    linarith
  -- the two agreements
  have reW : ∀ p : ℂ, 0 ≤ p.re → p.re ≤ n → p ∈ strip MW := by
    intro p h1 h2
    refine ⟨h1, ?_⟩
    change p.re ≤ ((2 * n + g : ℕ) : ℝ)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) g]
  have reW1 : ∀ p : ℂ, 0 ≤ p.re → p.re ≤ n → p + L ∈ strip MW := by
    intro p h1 h2
    have e : (p + L).re = p.re + (n + g) := by rw [Complex.add_re, Lre]
    refine ⟨by rw [e]; linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) g], ?_⟩
    change (p + L).re ≤ ((2 * n + g : ℕ) : ℝ)
    rw [e]
    push_cast
    linarith
  have t0 : ∀ p q : ℂ, On E V0 p q → p.re ≤ n → dist p 0 ≤ Λ * n → On E W p q := by
    intro p q h pr pd
    refine on_transfer hE σ10 hocc0 h0W h (by linarith) fun y hy => (hU y).2 ?_
    have h1 := (Complex.re_le_norm (y - p)).trans (dist_eq_norm y p ▸ hy)
    rw [Complex.sub_re] at h1
    linarith
  have t1 : ∀ p q : ℂ, On E V1 p q → 0 ≤ p.re → dist (p + L) 0 ≤ 3 * (Λ * n) →
      On E W (p + L) (q + L) := by
    intro p q h pr pd
    have h' : On E ((fun z => z + L) '' V1) (p + L) (q + L) :=
      onEdge_shift (M := M1) (v := L) hE h
    refine on_transfer hE σ10 hocc1 h1W h' (by linarith) fun y hy hyU => ?_
    have h1 := (hU y).1 hyU
    have h2 := (Complex.re_le_norm (p + L - y)).trans
      (dist_eq_norm (p + L) y ▸ (dist_comm (p + L) y ▸ hy))
    rw [Complex.sub_re, Complex.add_re, Lre] at h2
    linarith
  -- the walk of the wide map
  have cost_le : ∀ (M N : Map), Valid N → N.μ = M.μ → N.K = M.K → ∀ p q p' q' : ℂ,
      dist p' q' = dist p q → (OnEdge M p q → OnEdge N p' q') →
        stepCost N p' q' ≤ stepCost M p q := by
    intro M N vN eμ eK p q p' q' ed et
    classical
    by_cases h : OnEdge M p q
    · unfold stepCost
      rw [if_pos h, if_pos (et h), ed, eμ]
    · refine (stepCost_le vN p' q').trans (le_of_eq ?_)
      unfold stepCost
      rw [if_neg h, ed, eK]
  have T0 : m0.IsChain
      (fun p q => Step MW (id p) (id q) ∧ stepCost MW (id p) (id q) ≤ stepCost M0 p q) := by
    refine chain0.imp_of_mem_imp fun p q hp hq h => ?_
    obtain ⟨⟨sp, sq, -⟩, h⟩ := h
    have tr : OnEdge M0 p q → OnEdge MW p q := fun e => t0 p q e sp.2 (near0 p hp)
    refine ⟨⟨reW p sp.1 sp.2, reW q sq.1 sq.2, ?_⟩,
      cost_le M0 MW vW rfl rfl p q p q rfl tr⟩
    rcases h with h | ⟨a, b⟩
    · exact Or.inl (tr h)
    · exact Or.inr ⟨a.trans b.symm, Or.inl a⟩
  have T1 : (z :: post).IsChain
      (fun p q => Step MW (p + L) (q + L) ∧ stepCost MW (p + L) (q + L) ≤ stepCost M1 p q) := by
    refine chain1.imp_of_mem_imp fun p q hp hq h => ?_
    obtain ⟨⟨sp, sq, -⟩, h⟩ := h
    have tr : OnEdge M1 p q → OnEdge MW (p + L) (q + L) := fun e =>
      t1 p q e sp.1 (near1L p hp)
    refine ⟨⟨reW1 p sp.1 sp.2, reW1 q sq.1 sq.2, ?_⟩,
      cost_le M1 MW vW rfl rfl p q _ _ (dist_add_right _ _ _) tr⟩
    rcases h with h | ⟨a, b⟩
    · exact Or.inl (tr h)
    · refine Or.inr ⟨by rw [Complex.add_re, Complex.add_re, a, b], Or.inr ?_⟩
      change (p + L).re = ((2 * n + g : ℕ) : ℝ)
      rw [Complex.add_re, a, Lre]
      change (n : ℝ) + (n + g) = ((2 * n + g : ℕ) : ℝ)
      push_cast
      ring
  obtain ⟨W0, C0⟩ := transfer_list (M := M0) (N := MW) id m0 _ _ T0 wm.head wm.last
  obtain ⟨W1, C1⟩ := transfer_list (M := M1) (N := MW) (fun z => z + L) (z :: post) _ _ T1
    wz.head wz.last
  rw [List.map_id] at W0 C0
  -- the passage
  have fd : dist f 0 ≤ Λ * n := near0 f (List.mem_of_getLast? wm.last)
  have zd : dist (z + L) 0 ≤ 3 * (Λ * n) := near1L z List.mem_cons_self
  have fW : OnMap MW f := ⟨reW f fs.1 fs.2, Or.inl (t0 f f ff fre.le fd)⟩
  have zW : OnMap MW (z + L) := by
    have z0' : 0 ≤ z.re := zre.ge
    exact ⟨reW1 z z0' (zre.le.trans (Nat.cast_nonneg _)), Or.inl (t1 z z zz z0' zd)⟩
  have pass := conW.cheap (u := f) (u' := z + L) (show 1 ≤ 2 * n + g by omega) hK2.le fW zW
    (by linarith) (by linarith)
  have far : dist f (z + L) ≤ μ * (K + 2) + 2 * g := by
    have h1 := dist_triangle4 f (⟨n, j⟩ : ℂ) (src j + L) (z + L)
    have e1 : dist (⟨n, j⟩ : ℂ) (src j + L) = g := by
      have e : (⟨n, j⟩ : ℂ) - (src j + L) = ((-g : ℝ) : ℂ) := by
        apply Complex.ext
        · rw [Complex.sub_re, Complex.add_re, Lre]
          change (n : ℝ) - (0 + (n + g)) = -g
          ring
        · rw [Complex.sub_im, Complex.add_im, Lim]
          change (j : ℝ) - (j + 0) = 0
          ring
      rw [dist_eq_norm, e, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg _)]
    rw [dist_add_right, dist_comm (src j) z, e1] at h1
    linarith
  have total := (Cheap.trans vW ⟨⟨_, W0⟩, (d_le_cost vW W0).trans C0⟩ pass).trans vW
    ⟨⟨_, W1⟩, (d_le_cost vW W1).trans C1⟩
  have id0 : id (src 0) = src 0 := rfl
  have yre : (y1 + L).re = MW.n := by
    rw [Complex.add_re, y1re, Lre]
    change (n : ℝ) + (n + g) = ((2 * n + g : ℕ) : ℝ)
    push_cast
    ring
  have ys : y1 + L ∈ strip MW := by
    refine reW1 y1 ?_ y1re.le
    rw [y1re]
    exact Nat.cast_nonneg _
  have fin := (toRight_le vW (src 0) ys yre).trans total.2
  have p1 : K2 * (dist f (z + L) + 2 + g) ≤ K2 * (μ * (K + 2) + 2 + 3 * g) :=
    mul_le_mul_of_nonneg_left (by linarith) hK2.le
  linarith

end Ch2
end ProximityRoutesKPZ
