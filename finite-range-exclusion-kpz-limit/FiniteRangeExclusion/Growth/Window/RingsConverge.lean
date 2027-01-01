/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.NearZero

/-!
# The exclusion process converges as the ring grows

`ringsConverge_holds`: the correlations of finitely many functions of finitely many heights, each at its
own time, converge as the ring grows, if the first function vanishes for large heights at `0`.

The proof is an induction on the number of intervals of time (`cauchy`), as for boxes in
`FiniteRangeExclusion.Growth.Line.BoxesFollow`.  Take the difference between two large rings as a function
of the length of the last interval.  Each derivative puts one more generator before the last function.
The first powers of the generator agree on all large rings and have a common bound.  At length zero there
is one interval less, so there these derivatives are small by induction, and `small_of_small_at_zero` does
the rest.  Without any interval only the uniform closed path near `0` is left (`exists_mean`).
-/

@[expose] public section

set_option autoImplicit false

open Filter Finset Topology
open scoped Nat

namespace FiniteRangeExclusion.Growth.Window

open Line (Sees)

variable {N : ℕ} [NeZero N] {q : ℤ →₀ ℝ}

/-- The correlation on the ring: `F₀` before all intervals of time, then the chain. -/
noncomputable def mean (N : ℕ) [NeZero N] (q : ℤ →₀ ℝ) (F₀ : Front → ℝ) (l : List ((Front → ℝ) × ℝ))
    (G : Front → ℝ) : ℝ :=
  (shapes N)⁻¹ * ∑' h : RingHeight N,
    F₀ (unroll h) * chain (onFronts (exclusionRings N q)) l G (unroll h)

omit [NeZero N] in
theorem onFronts_nonneg (hq : ∀ v, 0 ≤ q v) : (onFronts (exclusionRings N q)).Nonneg :=
  exclusionRings_nonneg hq

/-- Only finitely many closed paths count. -/
theorem mean_eq_sum {D : ℕ} {F₀ : Front → ℝ} (hD : ∀ f : Front, (D : ℤ) < |f 0| → F₀ f = 0)
    (l : List ((Front → ℝ) × ℝ)) (G : Front → ℝ) :
    mean N q F₀ l G = (shapes N)⁻¹ * ∑ h ∈ (finite_heights (N := N) D).toFinset,
      F₀ (unroll h) * chain (onFronts (exclusionRings N q)) l G (unroll h) := by
  have h1 : ∀ h ∉ (finite_heights (N := N) D).toFinset,
      F₀ (unroll h) * chain (onFronts (exclusionRings N q)) l G (unroll h) = 0 := fun h hh ↦ by
    rw [hD _ (not_mem_heights hh), zero_mul]
  unfold mean
  rw [tsum_eq_sum h1]

/-- The derivative in the length of the last interval. -/
theorem hasDerivWithinAt_mean (hq : ∀ v, 0 ≤ q v) {D : ℕ} {F₀ : Front → ℝ}
    (hD : ∀ f : Front, (D : ℤ) < |f 0| → F₀ f = 0) {B C : ℝ} (hB : 0 ≤ B)
    {l : List ((Front → ℝ) × ℝ)} (hl : ∀ g ∈ l, (∀ f, |g.1 f| ≤ B) ∧ 0 ≤ g.2) {F G : Front → ℝ}
    (hF : ∀ f, |F f| ≤ B) (hG : ∀ f, |G f| ≤ C) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun s ↦ mean N q F₀ (l ++ [(F, s)]) G)
      (mean N q F₀ (l ++ [(F, s)]) ((onFronts (exclusionRings N q)).gen G)) (Set.Ici 0) s := by
  have h1 : (fun s ↦ mean N q F₀ (l ++ [(F, s)]) G) = fun s ↦ (shapes N)⁻¹ *
      ∑ h ∈ (finite_heights (N := N) D).toFinset,
        F₀ (unroll h) * chain (onFronts (exclusionRings N q)) (l ++ [(F, s)]) G (unroll h) :=
    funext fun s ↦ mean_eq_sum hD _ _
  rw [h1, mean_eq_sum hD]
  exact (HasDerivWithinAt.fun_sum fun h _ ↦ (Line.hasDerivWithinAt_chain (onFronts_nonneg hq) hl hB hF
    hG (unroll h) hs).const_mul (F₀ (unroll h))).const_mul _

/-- A bound that does not depend on the ring. -/
theorem abs_mean_le (hq : ∀ v, 0 ≤ q v) (he : Even N) {D : ℕ} {F₀ : Front → ℝ}
    (hD : ∀ f : Front, (D : ℤ) < |f 0| → F₀ f = 0) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hF₀ : ∀ f, |F₀ f| ≤ B)
    {l : List ((Front → ℝ) × ℝ)} (hl : ∀ g ∈ l, (∀ f, |g.1 f| ≤ B) ∧ 0 ≤ g.2) {G : Front → ℝ}
    (hG : ∀ f, |G f| ≤ C) :
    |mean N q F₀ l G| ≤ (2 * D + 1) * (B * (B ^ l.length * C)) := by
  obtain ⟨M, hM⟩ := he
  have hM' : N = 2 * M := by omega
  have h0 : 0 < shapes N := by
    rw [shapes_eq hM']
    exact Nat.cast_pos.2 (Nat.choose_pos (by omega))
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B * (B ^ l.length * C) := ⟨_, rfl⟩
  have h1 : ∀ f, |F₀ f * chain (onFronts (exclusionRings N q)) l G f| ≤ Y := by
    intro f
    rw [abs_mul, hY]
    exact mul_le_mul (hF₀ f) (Line.abs_chain_le (onFronts_nonneg hq) l hl hG f) (abs_nonneg _) hB
  have h2 : 0 ≤ Y := by
    rw [hY]
    positivity
  rw [← hY, mean_eq_sum hD, abs_mul, abs_of_pos (inv_pos.2 h0), inv_mul_le_iff₀ h0]
  calc |∑ h ∈ (finite_heights (N := N) D).toFinset,
        F₀ (unroll h) * chain (onFronts (exclusionRings N q)) l G (unroll h)|
      ≤ ∑ h ∈ (finite_heights (N := N) D).toFinset, Y :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ ↦ h1 _)
    _ = (#(finite_heights (N := N) D).toFinset : ℝ) * Y := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * D + 1) * shapes N * Y := mul_le_mul_of_nonneg_right (card_heights_le ⟨M, hM⟩ D) h2
    _ = shapes N * ((2 * D + 1) * Y) := by ring

/-- The chain at a periodic front needs the last function at periodic fronts only. -/
theorem chain_congr (R : Rings (RingHeight N) (ZMod N × q.support)) {G G' : Front → ℝ}
    (e : ∀ h : RingHeight N, G (unroll h) = G' (unroll h)) (l : List ((Front → ℝ) × ℝ)) :
    ∀ h : RingHeight N, chain (onFronts R) l G (unroll h) = chain (onFronts R) l G' (unroll h) := by
  induction l with
  | nil => exact e
  | cons g l ih =>
    obtain ⟨F, t⟩ := g
    intro h
    change F (unroll h) * (onFronts R).semi t (chain (onFronts R) l G) (unroll h) =
      F (unroll h) * (onFronts R).semi t (chain (onFronts R) l G') (unroll h)
    rw [onFronts_semi, onFronts_semi, funext ih]

/-- **The correlations on two large rings are close**, uniformly in the functions and the times. -/
theorem cauchy (hq : ∀ v, 0 ≤ q v) {r : ℕ} (hr : ∀ v, q v ≠ 0 → v.natAbs ≤ r) (t₀ : ℝ) (n : ℕ) :
    ∀ (L D : ℕ) (B ε : ℝ), 0 ≤ B → 0 < ε → ∃ N₀ : ℕ, ∀ (N N' : ℕ) [NeZero N] [NeZero N'],
      N₀ ≤ N → N₀ ≤ N' → Even N → Even N' → ∀ (F₀ G : Front → ℝ) (l : List ((Front → ℝ) × ℝ)),
        l.length = n →
        (∀ E ∈ F₀ :: G :: l.map Prod.fst, (∀ f, |E f| ≤ B) ∧ Sees (Icc (-(L : ℤ)) L) E) →
        (∀ f : Front, (D : ℤ) < |f 0| → F₀ f = 0) → (∀ g ∈ l, 0 ≤ g.2 ∧ g.2 ≤ t₀) →
        |mean N q F₀ l G - mean N' q F₀ l G| ≤ ε := by
  induction n with
  | zero =>
    intro L D B ε hB hε
    obtain ⟨Λ, N₀, h1⟩ := exists_mean L D (mul_nonneg hB hB) (half_pos hε)
    refine ⟨N₀, fun N N' _ _ hN hN' he he' F₀ G l hl hF hD _ ↦ ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 hl
    obtain ⟨a1, a2⟩ := hF F₀ List.mem_cons_self
    obtain ⟨b1, b2⟩ := hF G (List.mem_cons_of_mem _ List.mem_cons_self)
    have c1 : Sees (Icc (-(L : ℤ)) L) fun f ↦ F₀ f * G f :=
      (a2.mul b2).mono (union_subset subset_rfl subset_rfl)
    have c2 : ∀ f, |F₀ f * G f| ≤ B * B := fun f ↦ by
      rw [abs_mul]
      exact mul_le_mul (a1 f) (b1 f) (abs_nonneg _) hB
    have c3 : ∀ f : Front, (D : ℤ) < |f 0| → F₀ f * G f = 0 := fun f hf ↦ by rw [hD f hf, zero_mul]
    have d1 := abs_le.1 (h1 N hN he _ c1 c2 c3)
    have d2 := abs_le.1 (h1 N' hN' he' _ c1 c2 c3)
    change |(shapes N)⁻¹ * ∑' h : RingHeight N, F₀ (unroll h) * G (unroll h) -
      (shapes N')⁻¹ * ∑' h : RingHeight N', F₀ (unroll h) * G (unroll h)| ≤ ε
    exact abs_le.2 ⟨by linarith [d1.1, d2.2], by linarith [d1.2, d2.1]⟩
  | succ n ih =>
    intro L D B ε hB hε
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = growth q r L := ⟨_, rfl⟩
    have hA0 : 0 ≤ A := hA ▸ growth_nonneg hq r L
    obtain ⟨j₀, η, hη, small⟩ := Line.small_of_small_at_zero
      (C := 2 * ((2 * D + 1) * (B * (B ^ (n + 1) * B)))) (a := A) (by positivity) hA0 t₀ hε
    obtain ⟨K, hK⟩ : ∃ K : ℕ, K = L + j₀ * (2 * r + 2) + r := ⟨_, rfl⟩
    -- at length zero of the last interval every derivative is small, by induction
    have h1 : ∀ j : ℕ, ∃ N₀ : ℕ, ∀ (N N' : ℕ) [NeZero N] [NeZero N'], N₀ ≤ N → N₀ ≤ N' →
        Even N → Even N' → ∀ (F₀ F G : Front → ℝ) (l : List ((Front → ℝ) × ℝ)), l.length = n →
        (∀ E ∈ F₀ :: F :: G :: l.map Prod.fst, (∀ f, |E f| ≤ B) ∧ Sees (Icc (-(L : ℤ)) L) E) →
        (∀ f : Front, (D : ℤ) < |f 0| → F₀ f = 0) → (∀ g ∈ l, 0 ≤ g.2 ∧ g.2 ≤ t₀) →
        |mean N q F₀ l (fun f ↦ F f * ((lineRings q K).gen ^ j) G f) -
          mean N' q F₀ l (fun f ↦ F f * ((lineRings q K).gen ^ j) G f)| ≤ η := by
      intro j
      obtain ⟨N₀, h2⟩ := ih (L + j * (2 * r + 2)) D (max B (B * (B * (A ^ j * (j ! : ℝ))))) η
        (hB.trans (le_max_left _ _)) hη
      refine ⟨N₀, fun N N' _ _ hN hN' he he' F₀ F G l hl hF hD ht ↦ ?_⟩
      have wide : Icc (-(L : ℤ)) L ⊆
          Icc (-((L + j * (2 * r + 2) : ℕ) : ℤ)) ((L + j * (2 * r + 2) : ℕ) : ℤ) := by
        have h3 : (L : ℤ) ≤ ((L + j * (2 * r + 2) : ℕ) : ℤ) := Int.ofNat_le.2 (Nat.le_add_right _ _)
        exact Icc_subset_Icc (neg_le_neg h3) h3
      have old : ∀ E ∈ F₀ :: F :: G :: l.map Prod.fst,
          (∀ f, |E f| ≤ max B (B * (B * (A ^ j * (j ! : ℝ))))) ∧
            Sees (Icc (-((L + j * (2 * r + 2) : ℕ) : ℤ)) ((L + j * (2 * r + 2) : ℕ) : ℤ)) E :=
        fun E hE ↦ ⟨fun f ↦ ((hF E hE).1 f).trans (le_max_left _ _), (hF E hE).2.mono wide⟩
      obtain ⟨a1, a2⟩ := hF F (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨b1, b2⟩ := hF G (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have b3 : ∀ f, |((lineRings q K).gen ^ j) G f| ≤ B * (A ^ j * (j ! : ℝ)) := fun f ↦ by
        rw [hA]
        exact (lineRings_short hq hr K).gen_pow_le b2 b1 j f
      refine h2 N N' hN hN' he he' F₀ _ l hl (fun E hE ↦ ?_) hD ht
      rcases List.mem_cons.1 hE with rfl | hE
      · exact old _ List.mem_cons_self
      rcases List.mem_cons.1 hE with rfl | hE
      · refine ⟨fun f ↦ ?_, ((a2.mono wide).mul (sees_gen_pow hr K b2 j)).mono
          (union_subset subset_rfl subset_rfl)⟩
        change |F f * ((lineRings q K).gen ^ j) G f| ≤ _
        rw [abs_mul]
        exact (mul_le_mul (a1 f) (b3 f) (abs_nonneg _) hB).trans (le_max_right _ _)
      · exact old E (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hE)))
    choose N₁ hN₁ using h1
    refine ⟨max (2 * K + r + 2) ((range j₀).sup N₁),
      fun N N' _ _ hN hN' he he' F₀ G l hl hF hD ht ↦ ?_⟩
    have k1 : 2 * K + r + 1 < N := (le_max_left _ _).trans hN
    have k2 : 2 * K + r + 1 < N' := (le_max_left _ _).trans hN'
    -- the last interval
    have hne : l ≠ [] := fun e ↦ by simp [e] at hl
    obtain ⟨l', ⟨F, t⟩, rfl⟩ : ∃ l' g, l = l' ++ [g] :=
      ⟨l.dropLast, l.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hl' : l'.length = n := by simpa using hl
    have hF' : ∀ E ∈ F₀ :: F :: G :: l'.map Prod.fst,
        (∀ f, |E f| ≤ B) ∧ Sees (Icc (-(L : ℤ)) L) E := by
      intro E hE
      refine hF E ?_
      rw [List.map_append]
      simp only [List.mem_cons, List.mem_append, List.map_cons, List.map_nil, List.not_mem_nil,
        or_false] at hE ⊢
      tauto
    have htl : 0 ≤ t ∧ t ≤ t₀ := ht (F, t) (by simp)
    have ht' : ∀ g ∈ l', 0 ≤ g.2 ∧ g.2 ≤ t₀ := fun g hg ↦ ht g (List.mem_append_left _ hg)
    have hF₀ := (hF' F₀ List.mem_cons_self).1
    have hF1 := (hF' F (List.mem_cons_of_mem _ List.mem_cons_self)).1
    obtain ⟨hG1, hG2⟩ := hF' G (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hlb : ∀ g ∈ l', (∀ f, |g.1 f| ≤ B) ∧ 0 ≤ g.2 := fun g hg ↦
      ⟨(hF' g.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨g, hg, rfl⟩))))).1, (ht' g hg).1⟩
    -- the first powers of the generators
    have hK' : ∀ j ≤ j₀, L + j * (2 * r + 2) + r ≤ K := fun j hj ↦ by
      have h2 := Nat.mul_le_mul_right (2 * r + 2) hj
      omega
    have hb : ∀ j ≤ j₀, ∀ f, |((onFronts (exclusionRings N q)).gen ^ j) G f| ≤
        B * (A ^ j * (j ! : ℝ)) := fun j hj f ↦ by
      rw [hA]
      exact abs_gen_pow_le hq hr k1 hG2 hG1 j (hK' j hj) f
    have hb' : ∀ j ≤ j₀, ∀ f, |((onFronts (exclusionRings N' q)).gen ^ j) G f| ≤
        B * (A ^ j * (j ! : ℝ)) := fun j hj f ↦ by
      rw [hA]
      exact abs_gen_pow_le hq hr k2 hG2 hG1 j (hK' j hj) f
    -- the difference of the two rings and its derivatives
    obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ → ℝ, ∀ j s, u j s =
        mean N q F₀ (l' ++ [(F, s)]) (((onFronts (exclusionRings N q)).gen ^ j) G) -
          mean N' q F₀ (l' ++ [(F, s)]) (((onFronts (exclusionRings N' q)).gen ^ j) G) :=
      ⟨_, fun _ _ ↦ rfl⟩
    have hderiv : ∀ j < j₀, ∀ s, 0 ≤ s → HasDerivWithinAt (u j) (u (j + 1) s) (Set.Ici 0) s := by
      intro j hj s hs
      rw [funext (hu j), hu, pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      exact (hasDerivWithinAt_mean hq hD hB hlb hF1 (hb j hj.le) hs).sub
        (hasDerivWithinAt_mean hq hD hB hlb hF1 (hb' j hj.le) hs)
    have hbound : ∀ j ≤ j₀, ∀ s, 0 ≤ s →
        |u j s| ≤ 2 * ((2 * D + 1) * (B * (B ^ (n + 1) * B))) * (A ^ j * (j ! : ℝ)) := by
      intro j hj s hs
      have h2 : ∀ g ∈ l' ++ [(F, s)], (∀ f, |g.1 f| ≤ B) ∧ 0 ≤ g.2 := by
        intro g hg
        rcases List.mem_append.1 hg with hg | hg
        · exact hlb g hg
        · rw [List.mem_singleton.1 hg]
          exact ⟨hF1, hs⟩
      have h4 : (l' ++ [(F, s)]).length = n + 1 := by simp [hl']
      have h3 := abs_mean_le hq he hD hB (by positivity) hF₀ h2 (hb j hj)
      have h3' := abs_mean_le hq he' hD hB (by positivity) hF₀ h2 (hb' j hj)
      rw [h4] at h3 h3'
      rw [hu]
      calc _ ≤ _ := Rings.abs_sub_le_add _ _
        _ ≤ _ := add_le_add h3 h3'
        _ = _ := by ring
    have hzero : ∀ j < j₀, |u j 0| ≤ η := by
      intro j hj
      have h2 := hK' j hj.le
      have h3 : ∀ (N : ℕ) [NeZero N], 2 * K + r + 1 < N →
          (∀ f, |((onFronts (exclusionRings N q)).gen ^ j) G f| ≤ B * (A ^ j * (j ! : ℝ))) →
          mean N q F₀ (l' ++ [(F, 0)]) (((onFronts (exclusionRings N q)).gen ^ j) G) =
            mean N q F₀ l' (fun f ↦ F f * ((lineRings q K).gen ^ j) G f) := by
        intro N _ hN hb
        unfold mean
        rw [Line.chain_append_zero (Rings.tame_of_bounded hb)]
        refine congrArg (fun z ↦ (shapes N)⁻¹ * z) (tsum_congr fun h ↦ ?_)
        refine congrArg (fun z ↦ F₀ (unroll h) * z) (chain_congr (exclusionRings N q) (fun g ↦ ?_) l' h)
        exact congrArg (fun z ↦ F (unroll g) * z) (gen_pow_agree hr hN hG2 j h2 g)
      have h4 : N₁ j ≤ (range j₀).sup N₁ := le_sup (mem_range.2 hj)
      rw [hu, h3 N k1 (hb j hj.le), h3 N' k2 (hb' j hj.le)]
      exact hN₁ j N N' (h4.trans ((le_max_right _ _).trans hN)) (h4.trans ((le_max_right _ _).trans hN'))
        he he' F₀ F G l' hl' hF' hD ht'
    have h2 := small u hderiv hbound hzero t htl.1 htl.2
    rw [hu, pow_zero, pow_zero, Module.End.one_apply] at h2
    exact h2

/-- **The exclusion process converges as the ring grows.** -/
theorem ringsConverge_holds : Statement.ringsConverge := by
  intro q hq S D B F G t l hF hD ht hl
  obtain ⟨r, hr⟩ := Loops.exists_range q
  have hrange : ∀ x ∈ S, -((S.sup Int.natAbs : ℕ) : ℤ) ≤ x ∧ x ≤ ((S.sup Int.natAbs : ℕ) : ℤ) := by
    intro x hx
    have h : x.natAbs ≤ S.sup Int.natAbs := le_sup hx
    omega
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = S.sup Int.natAbs := ⟨_, rfl⟩
  rw [← hL] at hrange
  have hS : S ⊆ Icc (-(L : ℤ)) L := fun x hx ↦ mem_Icc.2 (hrange x hx)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, D ≤ d := ⟨⌈D⌉₊, Nat.le_ceil D⟩
  -- the function that is `1` for bounded heights at `0`
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : Front → ℝ, ∀ f, F₀ f = if |f 0| ≤ (d : ℤ) then 1 else 0 :=
    ⟨_, fun _ ↦ rfl⟩
  have hD₀ : ∀ f : Front, (d : ℤ) < |f 0| → F₀ f = 0 := fun f hf ↦ by
    rw [hF₀, if_neg (not_le.2 hf)]
  have hFd : ∀ f : Front, (d : ℤ) < |f 0| → F f = 0 := fun f hf ↦ by
    refine hD f (hd.trans_lt ?_)
    have h1 : ((d : ℤ) : ℝ) < ((|f 0| : ℤ) : ℝ) := Int.cast_lt.2 hf
    rwa [Int.cast_natCast, Int.cast_abs] at h1
  have hall : ∀ E ∈ F₀ :: G :: ((F, t) :: l).map Prod.fst,
      (∀ f, |E f| ≤ max B 1) ∧ Sees (Icc (-(L : ℤ)) L) E := by
    intro E hE
    rcases List.mem_cons.1 hE with rfl | hE
    · constructor
      · intro f
        rw [hF₀]
        refine le_trans ?_ (le_max_right B 1)
        split_ifs
        · rw [abs_one]
        · rw [abs_zero]
          exact zero_le_one
      · intro f g e
        have h0 : f 0 = g 0 := e 0 (mem_Icc.2 ⟨by omega, by omega⟩)
        rw [hF₀, hF₀, h0]
    · have h1 := hF E (by
        simp only [List.map_cons, List.mem_cons] at hE ⊢
        tauto)
      exact ⟨fun f ↦ (h1.1 f).trans (le_max_left _ _), h1.2.mono hS⟩
  have htimes : ∀ g ∈ (F, t) :: l, 0 ≤ g.2 := by
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ht
    · exact hl g hg
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, ∀ g ∈ (F, t) :: l, g.2 ≤ t₀ := by
    refine ⟨(((F, t) :: l).map Prod.snd).sum, fun g hg ↦ ?_⟩
    refine List.single_le_sum (fun x hx ↦ ?_) _ (List.mem_map.2 ⟨g, hg, rfl⟩)
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hx
    exact htimes g' hg'
  -- any two large rings are close to each other
  have hC : ∀ ε > 0, ∃ N₀ : ℕ, ∀ (N N' : ℕ) [NeZero N] [NeZero N'], N₀ ≤ N → N₀ ≤ N' →
      Even N → Even N' →
        |mean N q F₀ ((F, t) :: l) G - mean N' q F₀ ((F, t) :: l) G| ≤ ε := by
    intro ε hε
    obtain ⟨N₀, h1⟩ := cauchy hq hr t₀ (l.length + 1) L d (max B 1) ε
      (zero_le_one.trans (le_max_right _ _)) hε
    exact ⟨N₀, fun N N' _ _ hN hN' he he' ↦ h1 N N' hN hN' he he' F₀ G _ rfl hall hD₀
      fun g hg ↦ ⟨htimes g hg, ht₀ g hg⟩⟩
  -- so the rings of even length converge
  haveI inst : ∀ n : ℕ, NeZero (2 * (n + 1)) := fun n ↦ ⟨by omega⟩
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (u := fun n : ℕ ↦ mean (2 * (n + 1)) q F₀ ((F, t) :: l) G) <| by
      refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
      obtain ⟨N₀, h1⟩ := hC (ε / 2) (half_pos hε)
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      rw [Real.dist_eq]
      exact (h1 (2 * (m + 1)) (2 * (n + 1)) (by omega) (by omega) (even_two_mul _)
        (even_two_mul _)).trans_lt (half_lt_self hε)
  refine ⟨y, fun ε hε ↦ ?_⟩
  obtain ⟨N₀, h1⟩ := hC (ε / 2) (half_pos hε)
  obtain ⟨n₀, h2⟩ := Metric.tendsto_atTop.1 hy (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N _ hN he ↦ ?_⟩
  have h3 := h1 N (2 * (max N₀ n₀ + 1)) hN (by omega) he (even_two_mul _)
  have h4 : |mean (2 * (max N₀ n₀ + 1)) q F₀ ((F, t) :: l) G - y| < ε / 2 := by
    rw [← Real.dist_eq]
    exact h2 (max N₀ n₀) (le_max_right _ _)
  have h5 : (shapes N)⁻¹ * ∑' h : RingHeight N,
      Sign.chain (exclusionRings N q).gen (pull N ((F, t) :: l)) (fun h ↦ G (unroll h)) h =
        mean N q F₀ ((F, t) :: l) G := by
    refine congrArg (fun z ↦ (shapes N)⁻¹ * z) (tsum_congr fun h ↦ ?_)
    have hG := (hall G (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have h6 : ∀ g ∈ (F, t) :: l, (∀ f, |g.1 f| ≤ max B 1) ∧ 0 ≤ g.2 := fun g hg ↦
      ⟨(hall g.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨g, hg, rfl⟩)))).1,
        htimes g hg⟩
    rw [chain_pull (exclusionRings_nonneg hq) hG _ h6 h]
    by_cases h7 : |unroll h 0| ≤ (d : ℤ)
    · rw [hF₀, if_pos h7, one_mul]
    · have h8 : chain (onFronts (exclusionRings N q)) ((F, t) :: l) G (unroll h) =
          F (unroll h) * (onFronts (exclusionRings N q)).semi t
            (chain (onFronts (exclusionRings N q)) l G) (unroll h) := rfl
      rw [h8, hFd _ (not_le.1 h7), zero_mul, mul_zero]
  rw [h5]
  have h3' := abs_le.1 h3
  have h4' := abs_lt.1 h4
  exact abs_le.2 ⟨by linarith [h3'.1, h4'.1], by linarith [h3'.2, h4'.2]⟩

end FiniteRangeExclusion.Growth.Window
