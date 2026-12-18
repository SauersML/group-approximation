import GroupApproximation.Growth.Exact.Trim
import GroupApproximation.Growth.Law.Fronts

/-!
# Exclusion processes with different parameters agree on the large scale

`exclusionsAgree`: for corner starts and increasing test functions at several times, the quantity
`J` of two exclusion processes with fixed parameters `c` and `c'` differs by less than any multiple
of the scale `ρ`.  No limit law enters, and none is assumed to exist.

The steps:

* The test functions are cut off at the height `k` (`Trim`); this changes `J` by at most `ε * ρ`,
  if `k` is large enough.
* Afterwards every test function is covered by the ramps of the single heights (`steps`), so only
  pairs of ramps count (`lag_le`).  The condition on all pairs follows from a bound for each pair
  (`pairsLe_stages`).
* The loss of a pair of ramps is small against `ρ` (`rampsSmall`).
* This compares every parameter `c` with `c = 0` (`GrowingAgree`), and so any two with each other.

The comparison with `c = 0` is uniform in `c`, as long as `ρ` is larger than a constant times
`1 + c`.  So `c` may grow with `ρ`, if it grows more slowly than `ρ`.
-/

set_option autoImplicit false

open Finset
open scoped NNReal

namespace GroupApproximation.Growth.Exact

open Corner Rings Variance
open Law (onFront onFronts atEnd place Small)

variable {N m : ℕ} {a b c ρ k s t δ C : ℝ} {S : Type} [Fintype S] {site : S → ℤ}
  {Φ Ψ : (S → ℝ) → ℝ} {l : List (((S → ℝ) → ℝ) × ℝ)}

/-! ### The ramps of the single heights -/

/-- The ramps of all heights that are read, at the time `s * ρ ^ 3`. -/
noncomputable def steps (site : S → ℤ) (ρ k s : ℝ) : List (Front → ℝ) :=
  (univ : Finset S).toList.map fun x ↦ tierAt (k * ρ) (s * ρ ^ 3 / 2) (site x)

theorem mem_steps {A : Front → ℝ} (h : A ∈ steps site ρ k s) :
    ∃ x, A = tierAt (k * ρ) (s * ρ ^ 3 / 2) (site x) := by
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
  exact ⟨x, rfl⟩

theorem length_steps : (steps site ρ k s).length = Fintype.card S := by
  unfold steps
  rw [List.length_map, length_toList, card_univ]

/-- A ramp in the units of `ρ`. -/
theorem tier_scale (hρ : 0 < ρ) (hk : 0 < k) (M u : ℝ) :
    tier k 0 ((u - M) / ρ) = tier (k * ρ) M u := by
  have hκ : 0 < k * ρ := mul_pos hk hρ
  have h1 := two_mul_tier hk 0 ((u - M) / ρ)
  have h2 := two_mul_tier hκ M u
  have h3 : min (max u (M - k * ρ)) (M + k * ρ) - (M - k * ρ) =
      ρ * (min (max ((u - M) / ρ) (0 - k)) (0 + k) - (0 - k)) := by
    have hρ' : ρ ≠ 0 := hρ.ne'
    have e1 : ρ * ((u - M) / ρ) = u - M := by field_simp
    rw [mul_sub, mul_min_of_nonneg _ _ hρ.le, mul_max_of_nonneg _ _ hρ.le, e1]
    have e3 : M - k * ρ = ρ * (0 - k) + M := by ring
    have e4 : M + k * ρ = ρ * (0 + k) + M := by ring
    have e2 : max u (ρ * (0 - k) + M) = max (u - M) (ρ * (0 - k)) + M := by
      rw [← max_add_add_right, sub_add_cancel]
    rw [e3, e4, e2, min_add_add_right]
    ring
  rw [h3, ← h1] at h2
  have h4 : 2 * (k * ρ) ≠ 0 := by positivity
  refine mul_left_cancel₀ h4 ?_
  rw [h2]
  ring

theorem pile_steps (hρ : 0 < ρ) (hk : 0 < k) (h : Front) : pile (steps site ρ k s) h =
    ∑ x, tier k 0 (((h (site x) : ℝ) - s * ρ ^ 3 / 2) / ρ) := by
  unfold pile steps
  rw [List.map_map, sum_map_toList]
  exact sum_congr rfl fun x _ ↦ (tier_scale hρ hk _ _).symm

/-- A test function that is cut off is covered by the ramps. -/
theorem dressed_trim [Nonempty S] (hT : TestRises) (hρ : 0 < ρ) (hk : 0 < k) {L : ℝ≥0}
    (hL : LipschitzWith L Φ) (hC : L * (2 * k) ≤ C) (hΦ : Law.IsTest fun z ↦ Φ (trim k z))
    (s : ℝ) : Dressed C (onFront site ρ s fun z ↦ Φ (trim k z)) (steps site ρ k s) := by
  refine ⟨Law.rising_onFront hT hΦ site hρ s, fun A hA ↦ ?_, fun e ↦ ?_, fun g h hgh ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := mem_steps hA
    exact goes_tierAt (mul_pos hk hρ) _ _
  · have h1 := length_steps (site := site) (ρ := ρ) (k := k) (s := s)
    rw [e, List.length_nil] at h1
    exact Fintype.card_ne_zero h1.symm
  · have h1 : (fun x ↦ ((g (site x) : ℝ) - s * ρ ^ 3 / 2) / ρ) ≤
        fun x ↦ ((h (site x) : ℝ) - s * ρ ^ 3 / 2) / ρ := fun x ↦ by
      have h2 : g (site x) ≤ h (site x) := (show g.1 ≤ h.1 from hgh) (site x)
      have h3 : (g (site x) : ℝ) ≤ h (site x) := by exact_mod_cast h2
      exact div_le_div_of_nonneg_right (by linarith) hρ.le
    have h2 := cover_trim hk hL hC h1
    dsimp only
    rw [pile_steps hρ hk, pile_steps hρ hk]
    unfold Law.onFront
    linarith

/-! ### All stages -/

/-- The functions of the list, cut off, with the ramps that cover them. -/
noncomputable def stages (site : S → ℤ) (ρ k : ℝ) :
    ℝ → List (((S → ℝ) → ℝ) × ℝ) → List Stage
  | _, [] => []
  | s, (Φ, τ) :: l => (onFront site ρ s fun z ↦ Φ (trim k z), steps site ρ k s, τ * ρ ^ 3) ::
      stages site ρ k (s + τ) l

theorem plain_stages (l : List (((S → ℝ) → ℝ) × ℝ)) (s : ℝ) :
    plain (stages site ρ k s l) = onFronts site ρ s (trimList k l) := by
  induction l generalizing s with
  | nil => rfl
  | cons p l ih =>
    change (onFront site ρ s (fun z ↦ p.1 (trim k z)), p.2 * ρ ^ 3) ::
        plain (stages site ρ k (s + p.2) l) =
      (onFront site ρ s (fun z ↦ p.1 (trim k z)), p.2 * ρ ^ 3) ::
        onFronts site ρ (s + p.2) (trimList k l)
    rw [ih]

theorem length_stages (l : List (((S → ℝ) → ℝ) × ℝ)) (s : ℝ) :
    (stages site ρ k s l).length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons p l ih => exact congrArg (· + 1) (ih (s + p.2))

theorem count_stages (e : ℝ) (l : List (((S → ℝ) → ℝ) × ℝ)) (s : ℝ) :
    count (steps site ρ k e) (stages site ρ k s l) = (l.length + 1) * Fintype.card S := by
  induction l generalizing s with
  | nil =>
    change (steps site ρ k e).length = (0 + 1) * Fintype.card S
    rw [length_steps, zero_add, one_mul]
  | cons p l ih =>
    change (steps site ρ k s).length + count (steps site ρ k e) (stages site ρ k (s + p.2) l) =
      (l.length + 1 + 1) * Fintype.card S
    rw [length_steps, ih]
    ring

/-- Every later ramp is centred at half of its time. -/
theorem mem_later (h0 : ∀ p ∈ l, 0 ≤ p.2) : ∀ s, ∀ q ∈ later
    (steps site ρ k (s + (l.map Prod.snd).sum)) (stages site ρ k s l), ∃ (x : S) (v : ℝ), 0 ≤ v ∧
      v ≤ (l.map Prod.snd).sum ∧
        q = (tierAt (k * ρ) ((s + v) * ρ ^ 3 / 2) (site x), v * ρ ^ 3) := by
  induction l with
  | nil =>
    intro s q hq
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hq
    obtain ⟨x, rfl⟩ := mem_steps hA
    exact ⟨x, 0, le_rfl, le_rfl, by simp only [List.map_nil, List.sum_nil, zero_mul]⟩
  | cons p l ih =>
    intro s q hq
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h0
    have l0 : 0 ≤ (l.map Prod.snd).sum := List.sum_nonneg fun v hv ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
      exact h2 q hq
    have e : s + ((p :: l).map Prod.snd).sum = s + p.2 + (l.map Prod.snd).sum := by
      rw [List.map_cons, List.sum_cons, add_assoc]
    have e' : ((p :: l).map Prod.snd).sum = p.2 + (l.map Prod.snd).sum := by
      rw [List.map_cons, List.sum_cons]
    rw [e] at hq
    rw [e']
    have hq' : q ∈ (steps site ρ k s).map (fun A ↦ (A, (0 : ℝ))) ++
        (later (steps site ρ k (s + p.2 + (l.map Prod.snd).sum))
          (stages site ρ k (s + p.2) l)).map fun r ↦ (r.1, p.2 * ρ ^ 3 + r.2) := hq
    rcases List.mem_append.1 hq' with h3 | h3
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 h3
      obtain ⟨x, rfl⟩ := mem_steps hA
      exact ⟨x, 0, le_rfl, by linarith, by rw [zero_mul, add_zero]⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h3
      obtain ⟨x, v, v0, v1, rfl⟩ := ih h2 (s + p.2) r hr
      refine ⟨x, p.2 + v, by linarith, by linarith, ?_⟩
      rw [add_mul p.2 v, ← add_assoc s]

/-- **A bound for every pair of ramps is enough.** -/
theorem pairsLe_stages {U : ℝ} (hδ : ∀ (x z : S) (v w : ℝ), 0 ≤ v → 0 ≤ w → v + w ≤ U →
      Real.exp (cornerRate a b * (v * ρ ^ 3)) * loss N m a b c (w * ρ ^ 3)
        (tierAt (k * ρ) (v * ρ ^ 3 / 2) (site x))
        (tierAt (k * ρ) ((v + w) * ρ ^ 3 / 2) (site z)) ≤ δ)
    (h0 : ∀ p ∈ l, 0 ≤ p.2) : ∀ (s τ : ℝ) (𝓟 : List ((Front → ℝ) × ℝ)), 0 ≤ s → 0 ≤ τ →
      s + τ + (l.map Prod.snd).sum ≤ U →
      (∀ p ∈ 𝓟, ∃ (x : S) (v : ℝ), 0 ≤ v ∧ v ≤ s ∧
        p = (tierAt (k * ρ) (v * ρ ^ 3 / 2) (site x), (s - v) * ρ ^ 3)) →
      PairsLe N m a b c δ (steps site ρ k (s + τ + (l.map Prod.snd).sum)) (s * ρ ^ 3) 𝓟
        (τ * ρ ^ 3) (stages site ρ k (s + τ) l) := by
  -- the pairs of the present interval
  have now : ∀ (l : List (((S → ℝ) → ℝ) × ℝ)), (∀ p ∈ l, 0 ≤ p.2) → ∀ (s τ : ℝ)
      (𝓟 : List ((Front → ℝ) × ℝ)), 0 ≤ τ → s + τ + (l.map Prod.snd).sum ≤ U →
      (∀ p ∈ 𝓟, ∃ (x : S) (v : ℝ), 0 ≤ v ∧ v ≤ s ∧
        p = (tierAt (k * ρ) (v * ρ ^ 3 / 2) (site x), (s - v) * ρ ^ 3)) →
      ∀ p ∈ 𝓟, ∀ q ∈ later (steps site ρ k (s + τ + (l.map Prod.snd).sum))
        (stages site ρ k (s + τ) l), Real.exp (cornerRate a b * (s * ρ ^ 3 - p.2)) *
          loss N m a b c (p.2 + (τ * ρ ^ 3 + q.2)) p.1 q.1 ≤ δ := by
    intro l h0 s τ 𝓟 hτ hU h𝓟 p hp q hq
    obtain ⟨x, v, v0, v1, rfl⟩ := h𝓟 p hp
    obtain ⟨z, w, w0, w1, rfl⟩ := mem_later h0 (s + τ) q hq
    have h1 := hδ x z v (s - v + τ + w) v0 (by linarith) (by linarith)
    have e1 : s * ρ ^ 3 - (s - v) * ρ ^ 3 = v * ρ ^ 3 := by ring
    have e2 : (s - v) * ρ ^ 3 + (τ * ρ ^ 3 + w * ρ ^ 3) = (s - v + τ + w) * ρ ^ 3 := by ring
    have e3 : v + (s - v + τ + w) = s + τ + w := by ring
    rw [e3] at h1
    dsimp only
    rw [e1, e2]
    exact h1
  induction l with
  | nil =>
    intro s τ 𝓟 _ hτ hU h𝓟
    exact now [] h0 s τ 𝓟 hτ hU h𝓟
  | cons p l ih =>
    intro s τ 𝓟 hs hτ hU h𝓟
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h0
    have e : s + τ + ((p :: l).map Prod.snd).sum = s + τ + p.2 + (l.map Prod.snd).sum := by
      rw [List.map_cons, List.sum_cons, add_assoc (s + τ)]
    have first := now (p :: l) h0 s τ 𝓟 hτ hU h𝓟
    rw [e] at first hU ⊢
    have second : PairsLe N m a b c δ (steps site ρ k (s + τ + p.2 + (l.map Prod.snd).sum))
        (s * ρ ^ 3 + τ * ρ ^ 3) (𝓟.map (fun q ↦ (q.1, τ * ρ ^ 3 + q.2)) ++
          (steps site ρ k (s + τ)).map fun A ↦ (A, 0)) (p.2 * ρ ^ 3)
        (stages site ρ k (s + τ + p.2) l) := by
      rw [← add_mul]
      refine ih h2 (s + τ) p.2 _ (by linarith) h1 hU fun q hq ↦ ?_
      rcases List.mem_append.1 hq with h3 | h3
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 h3
        obtain ⟨x, v, v0, v1, rfl⟩ := h𝓟 q' hq'
        refine ⟨x, v, v0, by linarith, ?_⟩
        have e1 : τ * ρ ^ 3 + (s - v) * ρ ^ 3 = (s + τ - v) * ρ ^ 3 := by ring
        dsimp only
        rw [e1]
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 h3
        obtain ⟨x, rfl⟩ := mem_steps hA
        exact ⟨x, s + τ, by linarith, le_rfl, by rw [sub_self, zero_mul]⟩
    exact And.intro first second

/-! ### The comparison for functions that are cut off -/

theorem good_stages [Nonempty S] (hT : TestRises) (hρ : 0 < ρ) (hk : 0 < k) {L : ℝ≥0}
    (hC : L * (2 * k) ≤ C)
    (hl : ∀ p ∈ l, LipschitzWith L p.1 ∧ Law.IsTest (fun z ↦ p.1 (trim k z)) ∧ 0 < p.2) (s : ℝ) :
    ∀ q ∈ stages site ρ k s l, 0 ≤ q.2.2 ∧ Dressed C q.1 q.2.1 := by
  induction l generalizing s with
  | nil => exact fun q hq ↦ absurd hq List.not_mem_nil
  | cons p l ih =>
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := List.forall_mem_cons.1 hl
    change ∀ q ∈ (onFront site ρ s (fun z ↦ p.1 (trim k z)), steps site ρ k s, p.2 * ρ ^ 3) ::
      stages site ρ k (s + p.2) l, 0 ≤ q.2.2 ∧ Dressed C q.1 q.2.1
    exact List.forall_mem_cons.2 ⟨⟨mul_nonneg h3.le (pow_nonneg hρ.le 3),
      dressed_trim hT hρ hk h1 hC h2 s⟩, ih h4 (s + p.2)⟩

omit [Fintype S] in
theorem atEnd_trim (site : S → ℤ) (ρ k : ℝ) (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ)
    (s : ℝ) : atEnd site ρ s (trimList k l) Ψ = onFront site ρ (s + (l.map Prod.snd).sum) Ψ := by
  induction l generalizing s with
  | nil =>
    change onFront site ρ s Ψ = onFront site ρ (s + 0) Ψ
    rw [add_zero]
  | cons p l ih =>
    have h1 := ih (s + p.2)
    change atEnd site ρ (s + p.2) (trimList k l) Ψ =
      onFront site ρ (s + (p.2 + (l.map Prod.snd).sum)) Ψ
    rw [h1, add_assoc]

/-- **If all pairs of ramps have a small loss, `J` hardly depends on the parameter.** -/
theorem boxJ_trim_sub_le [Nonempty S] (hO : Falls) (hT : TestRises) (hC : Converges)
    (hA : AdjointRule) (hr : InRange N a b c) (hρ : 0 < ρ) (hk : 0 < k) {L : ℝ≥0} (C0 : 0 < C)
    (hLC : L * (2 * k) ≤ C) (δ0 : 0 ≤ δ)
    (hl : ∀ p ∈ l, LipschitzWith L p.1 ∧ Law.IsTest (fun z ↦ p.1 (trim k z)) ∧ 0 < p.2)
    (hΨL : LipschitzWith L Ψ) (hΨ : Law.IsTest fun z ↦ Ψ (trim k z))
    (hδ : ∀ (x z : S) (v w : ℝ), 0 ≤ v → 0 ≤ w → v + w ≤ (l.map Prod.snd).sum →
      Real.exp (cornerRate a b * (v * ρ ^ 3)) * loss N m a b c (w * ρ ^ 3)
        (tierAt (k * ρ) (v * ρ ^ 3 / 2) (site x))
        (tierAt (k * ρ) ((v + w) * ρ ^ 3 / 2) (site z)) ≤ δ) :
    |boxJ N a b (grow N m a b 0 0) (onFronts site ρ 0 (trimList k l))
        (atEnd site ρ 0 (trimList k l) fun z ↦ Ψ (trim k z)) -
      boxJ N a b (grow N m a b c 0) (onFronts site ρ 0 (trimList k l))
        (atEnd site ρ 0 (trimList k l) fun z ↦ Ψ (trim k z))| ≤
      l.length * ((C + 1) ^ 2 * (((l.length + 1) * Fintype.card S : ℕ) : ℝ) ^ 2 * δ) := by
  cases l with
  | nil =>
    change |boxJ N a b (grow N m a b 0 0) [] (onFront site ρ 0 fun z ↦ Ψ (trim k z)) -
      boxJ N a b (grow N m a b 0 0) [] (onFront site ρ 0 fun z ↦ Ψ (trim k z))| ≤ _
    rw [sub_self, abs_zero]
    positivity
  | cons p l =>
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := List.forall_mem_cons.1 hl
    have h0 : ∀ p ∈ l, 0 ≤ p.2 := fun p hp ↦ (h4 p hp).2.2.le
    have t0 : 0 ≤ p.2 * ρ ^ 3 := mul_nonneg h3.le (pow_nonneg hρ.le 3)
    have eU : ((p :: l).map Prod.snd).sum = 0 + p.2 + (l.map Prod.snd).sum := by
      rw [List.map_cons, List.sum_cons, zero_add]
    obtain ⟨F, hF⟩ : ∃ F, F = onFront site ρ 0 fun z ↦ p.1 (trim k z) := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G, G = onFront site ρ (0 + p.2 + (l.map Prod.snd).sum)
      fun z ↦ Ψ (trim k z) := ⟨_, rfl⟩
    have dF : Dressed C F (steps site ρ k 0) := by
      rw [hF]
      exact dressed_trim hT hρ hk h1 hLC h2 0
    have dG : Dressed C G (steps site ρ k (0 + p.2 + (l.map Prod.snd).sum)) := by
      rw [hG]
      exact dressed_trim hT hρ hk hΨL hLC hΨ _
    have good := good_stages (site := site) hT hρ hk hLC h4 (0 + p.2)
    have e1 := lag_eq (m := m) hC hr t0 dF.goes dG.goes (good_plain good)
    have e2 : atEnd site ρ 0 (trimList k (p :: l)) (fun z ↦ Ψ (trim k z)) = G := by
      rw [atEnd_trim, eU, hG, zero_add (0 + p.2 + (l.map Prod.snd).sum)]
    have e3 : onFronts site ρ 0 (trimList k (p :: l)) =
        (F, p.2 * ρ ^ 3) :: plain (stages site ρ k (0 + p.2) l) := by
      rw [plain_stages, hF]
      rfl
    rw [e2, e3, ← e1, abs_of_nonneg (lag_nonneg hO hC hA hr dG.goes dF.goes t0 (good_plain good))]
    have h5 : ∀ q ∈ (steps site ρ k 0).map fun A ↦ (A, (0 : ℝ)), Goes q.1 ∧ 0 ≤ q.2 := by
      intro q hq
      obtain ⟨A, hA', rfl⟩ := List.mem_map.1 hq
      exact ⟨dF.all A hA', le_rfl⟩
    have h6 := pairsLe_stages (N := N) (m := m) (a := a) (b := b) (c := c) (site := site) hδ h0 0
      p.2 ((steps site ρ k 0).map fun A ↦ (A, (0 : ℝ))) le_rfl h3.le eU.symm.le fun q hq ↦ by
        obtain ⟨A, hA', rfl⟩ := List.mem_map.1 hq
        obtain ⟨x, rfl⟩ := mem_steps hA'
        exact ⟨x, 0, le_rfl, le_rfl, by rw [sub_self, zero_mul]⟩
    have h7 := lag_le (m := m) hO hC hA hr C0 δ0 dG
      (K := (((l.length + 1 + 1) * Fintype.card S : ℕ) : ℝ)) t0 dF.goes
      (fun e ↦ dF.ne (List.map_eq_nil_iff.1 e)) h5
      (by rw [map_zero_moved dF.all]; exact dF.covers) good h6 (by
        rw [List.length_map, length_steps, count_stages]
        exact le_of_eq (by congr 1; ring))
    rw [zero_mul, mul_zero, Real.exp_zero, one_mul, length_stages] at h7
    refine h7.trans (le_of_eq ?_)
    rw [List.length_cons]
    push_cast
    ring

/-! ### The choice of the constants -/

/-- The function is `1` if all heights are at least `K`, and `0` if all are at most `-K`. -/
def Level (K : ℝ) (Φ : (S → ℝ) → ℝ) : Prop :=
  (∀ z : S → ℝ, (∀ s, K ≤ z s) → Φ z = 1) ∧ ∀ z : S → ℝ, (∀ s, z s ≤ -K) → Φ z = 0

omit [Fintype S] in
theorem Level.up {K K' : ℝ} (h : Level K Φ) (hK : K ≤ K') : Level K' Φ :=
  ⟨fun z hz ↦ h.1 z fun s ↦ hK.trans (hz s), fun z hz ↦ h.2 z fun s ↦
    (hz s).trans (neg_le_neg hK)⟩

/-- One level for all functions. -/
theorem exists_level (hl : ∀ p ∈ l, Law.IsTest p.1) (hΨ : Law.IsTest Ψ) :
    ∃ K, Level K Ψ ∧ ∀ p ∈ l, Level K p.1 := by
  induction l with
  | nil =>
    obtain ⟨K, hK⟩ := hΨ.ends
    exact ⟨K, hK, fun p hp ↦ absurd hp List.not_mem_nil⟩
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hl
    obtain ⟨K, h3, h4⟩ := ih h2
    obtain ⟨K', h5⟩ := h1.ends
    have h6 : Level K' p.1 := h5
    exact ⟨max K K', h3.up (le_max_left _ _), List.forall_mem_cons.2
      ⟨h6.up (le_max_right _ _), fun q hq ↦ (h4 q hq).up (le_max_left _ _)⟩⟩

theorem exists_height {d H ε : ℝ} (hd : 0 < d) (hH : 0 ≤ H) (hε : 0 < ε) (K : ℝ) :
    ∃ k, 0 < k ∧ K ≤ k ∧ Real.exp (4 * d * K - 2 * d * k) * H ≤ ε := by
  have H1 : 0 < H + 1 := by linarith
  have hq : 0 < ε / (H + 1) := div_pos hε H1
  refine ⟨max (max K 1) ((4 * d * K - Real.log (ε / (H + 1))) / (2 * d)),
    zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_left _ _)),
    (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  have h1 := (div_le_iff₀ (by positivity : 0 < 2 * d)).1
    (le_max_right (max K 1) ((4 * d * K - Real.log (ε / (H + 1))) / (2 * d)))
  have h2 : Real.exp (4 * d * K -
      2 * d * max (max K 1) ((4 * d * K - Real.log (ε / (H + 1))) / (2 * d))) ≤ ε / (H + 1) := by
    refine (Real.exp_le_exp.2 ?_).trans (Real.exp_log hq).le
    linarith
  refine (mul_le_mul_of_nonneg_right h2 hH).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ H1]
  exact mul_le_mul_of_nonneg_left (by linarith) hε.le

theorem inRange_scale (hN : 0 < N) (hρ : 0 < ρ) (h : |a| + |b| + 2 * |a - b| ≤ ρ) (hc : 0 ≤ c) :
    InRange N (a / ρ) (b / ρ) c := by
  have a0 := abs_nonneg a
  have b0 := abs_nonneg b
  have d0 := abs_nonneg (a - b)
  refine ⟨hN, ?_, ?_, ?_, hc⟩
  · rw [abs_div, abs_of_pos hρ]
    exact div_le_one_of_le₀ (by linarith) hρ.le
  · rw [abs_div, abs_of_pos hρ]
    exact div_le_one_of_le₀ (by linarith) hρ.le
  · rw [← sub_div, abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
    linarith

/-! ### The result -/

/-- **The parameter `c` against the parameter `0`, uniformly in `c`.**  From a corner with slopes
`a / ρ` and `b / ρ`, `a ≠ b`, and tested with increasing functions at finitely many times, the two
exclusion processes differ by at most `ε * ρ`, for all `c ≥ 0` and all `ρ` that are larger than a
constant times `1 + c`, in large boxes.  The constant depends on `ε`, the slopes and the tests. -/
def GrowingAgree : Prop :=
  ∀ (m : ℕ) (a b : ℝ) ⦃S : Type⦄ [Fintype S] [Nonempty S] (y : S → ℝ)
    (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ), a ≠ b →
    (∀ p ∈ l, Law.IsTest p.1 ∧ 0 < p.2) → Law.IsTest Ψ →
    ∀ ε > 0, ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ c, 0 ≤ c → ∀ ρ, ρ₀ * (1 + c) ≤ ρ → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      |boxJ N (a / ρ) (b / ρ) (grow N m (a / ρ) (b / ρ) 0 0) (onFronts (place y ρ) ρ 0 l)
          (atEnd (place y ρ) ρ 0 l Ψ) -
        boxJ N (a / ρ) (b / ρ) (grow N m (a / ρ) (b / ρ) c 0) (onFronts (place y ρ) ρ 0 l)
          (atEnd (place y ρ) ρ 0 l Ψ)| ≤ ε * ρ

/-- See `GrowingAgree`. -/
theorem growingAgree (hO : Falls) (hT : TestRises) (hC : Converges) (hA : AdjointRule) :
    GrowingAgree := by
  intro m a b S _ _ y l Ψ hab hl hΨ ε hε
  have d0 : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  obtain ⟨L, hL, hLl⟩ := Law.exists_lipschitz (fun p hp ↦ ⟨(hl p hp).1.soft, (hl p hp).2⟩) hΨ.soft
  obtain ⟨K, hK, hKl⟩ := exists_level (fun p hp ↦ (hl p hp).1) hΨ
  obtain ⟨U, hU⟩ : ∃ U, U = (l.map Prod.snd).sum := ⟨_, rfl⟩
  have U0 : 0 ≤ U := by
    rw [hU]
    exact List.sum_nonneg fun v hv ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
      exact (hl q hq).2.le
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ x, |y x| + 1 := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = l.length + 1 := ⟨_, rfl⟩
  have n0 : 0 < n := by rw [hn]; positivity
  -- the height at which the functions are cut off
  obtain ⟨k, k0, hKk, hk⟩ := exists_height (ε := ε / (4 * n)) d0
    (trimConst_nonneg (Fintype.card S) a b Q U) (by positivity) K
  -- the ramps
  obtain ⟨C, hCe⟩ : ∃ C, C = L * (2 * k) + 1 := ⟨_, rfl⟩
  have C0 : 0 < C := by rw [hCe]; positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = l.length *
    ((C + 1) ^ 2 * (((l.length + 1) * Fintype.card S : ℕ) : ℝ) ^ 2) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have ε2 : 0 < ε / (2 * (X + 1)) := by positivity
  obtain ⟨ρ₁, h1, h2⟩ := rampsSmall hC hab k0 Q0 U0
    (B := (|a| ^ 3 + |b| ^ 3) / 2 * U) ε2
  have a0 := abs_nonneg a
  have b0 := abs_nonneg b
  refine ⟨ρ₁ + 1 + (|a| + |b| + 2 * |a - b|), by linarith, fun c hc ρ hρ' ↦ ?_⟩
  have hρ : ρ₁ + 1 + (|a| + |b| + 2 * |a - b|) ≤ ρ :=
    (le_mul_of_one_le_right (by linarith) (by linarith)).trans hρ'
  have ρ1 : 1 ≤ ρ := by linarith
  have ρ0 : 0 < ρ := by linarith
  obtain ⟨N₀, h3⟩ := h2 c hc ρ
    ((mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hρ')
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = ⌈Q * ρ ^ 2⌉₊ := ⟨_, rfl⟩
  have Y1 : Q * ρ ^ 2 ≤ Y := by
    rw [hY]
    exact Nat.le_ceil _
  refine ⟨N₀ + Y + 1, fun N hN ↦ ?_⟩
  obtain ⟨site, hsite⟩ : ∃ site, site = place y ρ := ⟨_, rfl⟩
  have hs : ∀ x, |(site x : ℝ)| ≤ Q * ρ ^ 2 := fun x ↦ by
    rw [hsite, hQ]
    exact Law.abs_place_le y ρ1 x
  have hb : ∀ x, site x ∈ boxSites N := fun x ↦ by
    have h4 : |site x| ≤ (Y : ℤ) := by exact_mod_cast (hs x).trans Y1
    rw [abs_le] at h4
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have hr : InRange N (a / ρ) (b / ρ) c := inRange_scale (by omega) ρ0 (by linarith) hc
  have cuts : ∀ Φ : (S → ℝ) → ℝ, Law.IsTest Φ → Level K Φ →
      Cuts N (a / ρ) (b / ρ) ρ site k U (ε / (4 * n) * ρ) Φ := by
    intro Φ hΦ hKΦ
    refine ⟨hΦ, isTest_trim k0 hKk hΦ hKΦ.1 hKΦ.2, fun s s0 s1 ↦ ?_⟩
    refine (trim_mass_le hr.size ρ0 hab (by linarith) hb hs s0 s1 hKk hΦ hKΦ.1 hKΦ.2).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk ρ0.le
  have pairs : ∀ (x z : S) (v w : ℝ), 0 ≤ v → 0 ≤ w → v + w ≤ (l.map Prod.snd).sum →
      Real.exp (cornerRate (a / ρ) (b / ρ) * (v * ρ ^ 3)) *
        loss N m (a / ρ) (b / ρ) c (w * ρ ^ 3) (tierAt (k * ρ) (v * ρ ^ 3 / 2) (site x))
          (tierAt (k * ρ) ((v + w) * ρ ^ 3 / 2) (site z)) ≤ ε / (2 * (X + 1)) * ρ := by
    intro x z v w v0 w0 hvw
    rw [← hU] at hvw
    have ρ3 : 0 ≤ ρ ^ 3 := pow_nonneg ρ0.le 3
    refine h3 N (by omega) m (site x) (site z) _ _ _ _ (hs x) (hs z) (mul_nonneg w0 ρ3)
      (mul_le_mul_of_nonneg_right (by linarith) ρ3) (rate_le ρ0 v0 (by linarith) a b) ?_
    rw [← mul_add, ← add_mul]
    exact rate_le ρ0 (add_nonneg v0 w0) hvw a b
  have hl' : ∀ p ∈ l, Cuts N (a / ρ) (b / ρ) ρ site k U (ε / (4 * n) * ρ) p.1 ∧ 0 < p.2 :=
    fun p hp ↦ ⟨cuts p.1 (hl p hp).1 (hKl p hp), (hl p hp).2⟩
  have hΨ' := cuts Ψ hΨ hK
  have g1 := boxJ_trim_le (m := m) hT hC hr.zero ρ0 hl' hΨ' hU.symm.le
  have g2 := boxJ_trim_le (m := m) hT hC hr ρ0 hl' hΨ' hU.symm.le
  have g3 := boxJ_trim_sub_le (m := m) (l := l) hO hT hC hA hr ρ0 k0 C0 (by linarith)
    (mul_nonneg ε2.le ρ0.le) (fun p hp ↦ ⟨hLl p hp, (hl' p hp).1.after, (hl p hp).2⟩) hL hΨ'.after
    pairs
  have e1 : ((l.length : ℝ) + 1) * (ε / (4 * n) * ρ) = ε / 4 * ρ := by
    rw [← hn]
    field_simp
  have e2 : (l.length : ℝ) * ((C + 1) ^ 2 * (((l.length + 1) * Fintype.card S : ℕ) : ℝ) ^ 2 *
      (ε / (2 * (X + 1)) * ρ)) ≤ ε / 2 * ρ := by
    have h4 : (l.length : ℝ) * ((C + 1) ^ 2 * (((l.length + 1) * Fintype.card S : ℕ) : ℝ) ^ 2 *
        (ε / (2 * (X + 1)) * ρ)) = X / (X + 1) * (ε / 2 * ρ) := by
      have h5 : ε / (2 * (X + 1)) = ε / 2 / (X + 1) := by rw [div_div]
      rw [h5]
      nth_rewrite 2 [hX]
      ring
    rw [h4]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [div_le_one (by linarith)]
    linarith
  rw [e1] at g1 g2
  have g4 := g3.trans e2
  rw [← hsite]
  rw [abs_le] at g1 g2 g4 ⊢
  exact ⟨by linarith [g1.1, g2.2, g4.1], by linarith [g1.2, g2.1, g4.2]⟩

/-- **Two exclusion processes whose parameters may both grow** with `ρ`, more slowly than `ρ`. -/
theorem growing_two [Nonempty S] (hG : GrowingAgree) (m : ℕ) (hab : a ≠ b) (y : S → ℝ)
    (hl : ∀ p ∈ l, Law.IsTest p.1 ∧ 0 < p.2) (hΨ : Law.IsTest Ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ c c' : ℝ, 0 ≤ c → 0 ≤ c' → ∀ ρ : ℝ, ρ₀ * (1 + c) ≤ ρ →
      ρ₀ * (1 + c') ≤ ρ → ∃ N₀ : ℕ, ∀ N ≥ N₀,
        |boxJ N (a / ρ) (b / ρ) (grow N m (a / ρ) (b / ρ) c 0) (onFronts (place y ρ) ρ 0 l)
            (atEnd (place y ρ) ρ 0 l Ψ) -
          boxJ N (a / ρ) (b / ρ) (grow N m (a / ρ) (b / ρ) c' 0) (onFronts (place y ρ) ρ 0 l)
            (atEnd (place y ρ) ρ 0 l Ψ)| ≤ ε * ρ := by
  obtain ⟨ρ₀, hρ₀, h⟩ := hG m a b y l Ψ hab hl hΨ (ε / 2) (half_pos hε)
  refine ⟨ρ₀, hρ₀, fun c c' hc hc' ρ hρ hρ' ↦ ?_⟩
  obtain ⟨N₁, h1⟩ := h c hc ρ hρ
  obtain ⟨N₂, h2⟩ := h c' hc' ρ hρ'
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have h3 := abs_le.1 (h1 N ((le_max_left _ _).trans hN))
  have h4 := abs_le.1 (h2 N ((le_max_right _ _).trans hN))
  exact abs_le.2 ⟨by linarith [h3.2, h4.1], by linarith [h3.1, h4.2]⟩

/-- **Exclusion processes with different parameters agree on the large scale.** -/
theorem exclusionsAgree (hG : GrowingAgree) : Law.ExclusionsAgree := by
  intro m a b c c' S _ _ y l Ψ hab hc hc' hl hΨ ε hε
  obtain ⟨ρ₀, -, h⟩ := growing_two hG m hab y hl hΨ hε
  exact ⟨max (ρ₀ * (1 + c)) (ρ₀ * (1 + c')), fun ρ hρ ↦
    h c c' hc hc' ρ ((le_max_left _ _).trans hρ) ((le_max_right _ _).trans hρ)⟩

end GroupApproximation.Growth.Exact
