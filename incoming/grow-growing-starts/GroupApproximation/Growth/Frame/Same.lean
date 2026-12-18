import GroupApproximation.Growth.Law.Main
import GroupApproximation.Growth.Law.Spread
import GroupApproximation.Growth.Starts.Reading

/-!
# From test functions to the limit law

**Relative to the convergence of one exclusion process**, with the parameter `c₀`:
`HasLimit 0 {(c₀, 0)} limit`.  It is a theorem of the literature and is not proved here.

`StartsNear c k c₀` says that the rule with the parameters `c` and `k` and this exclusion process
have the same limits of the means of products of increasing test functions, one for each time.  The
rescaled heights at finitely many places and times are a random point of `J × S → ℝ`, with `J` the
set of the times and `S` the set of the places (`point`).  For the exclusion process its law
converges (`exists_limit_law`).  Products of increasing test functions determine the limit of the
law (`lawOfFixedStart`), so the law for `c` and `k` has the same limit (`hasLimit_of_near`).  In
this argument `c` and `k` may change with the time (`LimitAlong`, `limitAlong`).
`hasLimit_of` is the case `c₀ = c` for all `c` at once, relative to `ExclusionLimit`. -/

set_option autoImplicit false

open Filter MeasureTheory Topology
open scoped NNReal

namespace GroupApproximation.Growth

open Law Starts

namespace Same

variable {J S Ω : Type}

/-! ### The heights as a random point -/

/-- The heights at the times `t a` and the places `y x`, in the units of `onFront`. -/
noncomputable def point (T : ℝ) (X : ℝ≥0 → Ω → Front) (y : S → ℝ) (t : J → ℝ) (ω : Ω)
    (i : J × S) : ℝ :=
  -rescaled T (fun s ↦ X s ω) (y i.2 / 2, t i.1 / 2)

theorem measurable_height [MeasurableSpace Ω] {Y : Ω → Front} (hY : Measurable Y) (x : ℤ) :
    Measurable fun ω ↦ ((Y ω x : ℤ) : ℝ) := by
  have h1 : Measurable fun ω ↦ (Y ω).1 := measurable_subtype_coe.comp hY
  have h2 : Measurable fun ω ↦ (Y ω).1 x := (measurable_pi_apply x).comp h1
  have h3 : Measurable fun z : ℤ ↦ (z : ℝ) := Measurable.of_discrete
  exact h3.comp h2

theorem measurable_point [MeasurableSpace Ω] {X : ℝ≥0 → Ω → Front} (hX : ∀ s, Measurable (X s))
    (T : ℝ) (y : S → ℝ) (t : J → ℝ) : Measurable (point T X y t) := by
  refine measurable_pi_lambda _ fun i ↦ ?_
  have h1 := (((measurable_height (hX (t i.1 / 2 * T).toNNReal)
    ⌊2 * (y i.2 / 2) * (T / 2) ^ (2 / 3 : ℝ)⌋).sub_const (t i.1 / 2 * T / 2)).const_mul
      ((T / 2) ^ (-(1 / 3) : ℝ))).neg.neg
  exact h1

/-- The law of this point. -/
theorem exists_law [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ} {c k : ℝ} {h₀ : Front}
    {X : ℝ≥0 → Ω → Front} (hX : GrowsFrom P m c k h₀ X) (T : ℝ) (y : S → ℝ) (t : J → ℝ) :
    ∃ L : ProbabilityMeasure (J × S → ℝ),
      (L : Measure (J × S → ℝ)) = P.map (point T X y t) := by
  haveI := hX.prob
  exact ⟨⟨P.map (point T X y t),
    Measure.isProbabilityMeasure_map (measurable_point hX.measurable T y t).aemeasurable⟩, rfl⟩

theorem integral_law [Fintype J] [Fintype S] [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ} {c k : ℝ}
    {h₀ : Front} {X : ℝ≥0 → Ω → Front} (hX : GrowsFrom P m c k h₀ X) {T : ℝ} {y : S → ℝ}
    {t : J → ℝ} {L : ProbabilityMeasure (J × S → ℝ)}
    (hL : (L : Measure (J × S → ℝ)) = P.map (point T X y t)) {φ : (J × S → ℝ) → ℝ}
    (hφ : Continuous φ) :
    ∫ z, φ z ∂(L : Measure (J × S → ℝ)) = ∫ ω, φ (point T X y t ω) ∂P := by
  rw [hL, integral_map (measurable_point hX.measurable T y t).aemeasurable
    hφ.aestronglyMeasurable]

/-! ### The limit law of the exclusion process -/

/-- For the exclusion process with the parameter `c₀` the law of the point converges, and the limit
depends on the limit of the starts only. -/
theorem exists_limit_law [Fintype J] [Fintype S] {c₀ : ℝ}
    {limit : C(ℝ, ℝ) → (n : ℕ) → (Fin n → ℝ × ℝ) → ProbabilityMeasure (Fin n → ℝ)}
    (H : HasLimit 0 {(c₀, 0)} limit) (y : S → ℝ) {t : J → ℝ}
    (ht : ∀ a, 0 < t a) (f : C(ℝ, ℝ)) : ∃ Q : ProbabilityMeasure (J × S → ℝ),
      ∀ (m : ℕ) (T : ℕ → ℝ) (h : ℕ → Front), StartsConverge T h f →
        ∀ (Ω : ℕ → Type) (_ : ∀ j, MeasurableSpace (Ω j)) (P : ∀ j, Measure (Ω j))
          (X : ∀ j, ℝ≥0 → Ω j → Front), (∀ j, GrowsFrom (P j) m c₀ 0 (h j) (X j)) →
          ∀ L : ℕ → ProbabilityMeasure (J × S → ℝ),
            (∀ j, (L j : Measure (J × S → ℝ)) = (P j).map (point (T j) (X j) y t)) →
              Tendsto L atTop (𝓝 Q) := by
  obtain ⟨n, e⟩ : ∃ n : ℕ, Nonempty (J × S ≃ Fin n) := ⟨_, ⟨Fintype.equivFin (J × S)⟩⟩
  obtain ⟨e⟩ := e
  obtain ⟨pts, hpts⟩ : ∃ pts : Fin n → ℝ × ℝ,
      pts = fun i ↦ (y (e.symm i).2 / 2, t (e.symm i).1 / 2) := ⟨_, rfl⟩
  have hpts0 : ∀ i, 0 < (pts i).2 := fun i ↦ by
    rw [hpts]
    exact half_pos (ht _)
  have hpts1 : ∀ i : J × S, pts (e i) = (y i.2 / 2, t i.1 / 2) := fun i ↦ by
    rw [hpts]
    change (y (e.symm (e i)).2 / 2, t (e.symm (e i)).1 / 2) = _
    rw [Equiv.symm_apply_apply]
  have hΦ : Continuous fun (z : Fin n → ℝ) (i : J × S) ↦ -z (e i) :=
    continuous_pi fun i ↦ (continuous_apply (e i)).neg
  refine ⟨(limit f n pts).map hΦ.measurable.aemeasurable,
    fun m T h hconv Ω _ P X hX L hL ↦ ?_⟩
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun φ ↦ ?_
  have h1 := H (c₀, 0) (Set.mem_singleton _) f T h hconv n pts hpts0 Ω _ P X
    (fun j ↦ growsFrom_windows (hX j) 0)
    (φ.compContinuous ⟨fun (z : Fin n → ℝ) (i : J × S) ↦ -z (e i), hΦ⟩)
  have h2 : ∫ z, φ z ∂((limit f n pts).map hΦ.measurable.aemeasurable : Measure (J × S → ℝ)) =
      ∫ z, φ (fun i ↦ -z (e i)) ∂(limit f n pts : Measure (Fin n → ℝ)) := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map hΦ.measurable.aemeasurable
      φ.continuous.aestronglyMeasurable]
  rw [h2]
  refine h1.congr fun j ↦ ?_
  rw [integral_law (hX j) (hL j) φ.continuous]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  change φ (fun i ↦ -rescaled (T j) (fun s ↦ X j s ω) (pts (e i))) = φ (point (T j) (X j) y t ω)
  exact congrArg φ (funext fun i ↦ by rw [hpts1]; rfl)

/-! ### Several times in increasing order -/

/-- A product of test functions, one for each of the times `t 0 < t 1 < ...`, is a chain along the
process. -/
theorem exists_list [Fintype S] (r : ℕ) : ∀ (t : Fin (r + 1) → ℝ) (F : Fin (r + 1) → (S → ℝ) → ℝ),
    StrictMono t → (∀ a, Law.IsTest (F a)) →
      ∃ (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ),
        (∀ p ∈ l, Law.IsTest p.1 ∧ 0 < p.2) ∧ Law.IsTest Ψ ∧
        ∀ (Ω : Type) (X : ℝ≥0 → Ω → Front) (y : S → ℝ) (ρ : ℝ) (ω : Ω),
          lineChain X (t 0 * ρ ^ 3) (onFronts (place y ρ) ρ (t 0) l)
              (atEnd (place y ρ) ρ (t 0) l Ψ) ω =
            ∏ a, onFront (place y ρ) ρ (t a) (F a) (X (t a * ρ ^ 3).toNNReal ω) := by
  induction r with
  | zero =>
    intro t F _ hF
    refine ⟨[], F 0, fun p hp ↦ absurd hp List.not_mem_nil, hF 0, fun Ω X y ρ ω ↦ ?_⟩
    rw [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    rfl
  | succ r ih =>
    intro t F ht hF
    obtain ⟨l, Ψ, hl, hΨ, e⟩ := ih (fun a ↦ t a.succ) (fun a ↦ F a.succ)
      (fun a b hab ↦ ht (Fin.succ_lt_succ_iff.2 hab)) fun a ↦ hF a.succ
    obtain ⟨u, hu⟩ : ∃ u, u = t (Fin.succ 0) := ⟨_, rfl⟩
    have hpos : 0 < u - t 0 := by
      rw [hu]
      exact sub_pos.2 (ht (Fin.succ_pos 0))
    refine ⟨(F 0, u - t 0) :: l, Ψ, fun p hp ↦ ?_, hΨ, fun Ω X y ρ ω ↦ ?_⟩
    · rcases List.mem_cons.1 hp with h1 | h1
      · rw [h1]
        exact ⟨hF 0, hpos⟩
      · exact hl p h1
    · have h1 : lineChain X (t (Fin.succ 0) * ρ ^ 3) (onFronts (place y ρ) ρ (t (Fin.succ 0)) l)
          (atEnd (place y ρ) ρ (t (Fin.succ 0)) l Ψ) ω = ∏ a : Fin (r + 1),
            onFront (place y ρ) ρ (t a.succ) (F a.succ) (X (t a.succ * ρ ^ 3).toNNReal ω) :=
        e Ω X y ρ ω
      rw [← hu] at h1
      have e1 : t 0 + (u - t 0) = u := by ring
      have e2 : t 0 * ρ ^ 3 + (u - t 0) * ρ ^ 3 = u * ρ ^ 3 := by ring
      change onFront (place y ρ) ρ (t 0) (F 0) (X (t 0 * ρ ^ 3).toNNReal ω) *
          lineChain X (t 0 * ρ ^ 3 + (u - t 0) * ρ ^ 3)
            (onFronts (place y ρ) ρ (t 0 + (u - t 0)) l)
            (atEnd (place y ρ) ρ (t 0 + (u - t 0)) l Ψ) ω = _
      rw [e1, e2, h1]
      exact (Fin.prod_univ_succ fun a : Fin (r + 1 + 1) ↦
        onFront (place y ρ) ρ (t a) (F a) (X (t a * ρ ^ 3).toNNReal ω)).symm

/-- Finitely many positive numbers, in increasing order. -/
theorem exists_order {n : ℕ} (hn : 0 < n) {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) :
    ∃ (r : ℕ) (t : Fin (r + 1) → ℝ) (idx : Fin n → Fin (r + 1)), StrictMono t ∧
      (∀ a, 0 < t a) ∧ ∀ i, t (idx i) = s i := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset ℝ, A = Finset.univ.image s := ⟨_, rfl⟩
  have h1 : ∀ i, s i ∈ A := fun i ↦ by
    rw [hA]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have h2 : ∀ x ∈ A, 0 < x := fun x hx ↦ by
    rw [hA] at hx
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hx
    rw [← hi]
    exact hs i
  have h3 : 0 < A.card := Finset.card_pos.2 ⟨_, h1 ⟨0, hn⟩⟩
  obtain ⟨r, hr⟩ : ∃ r, A.card = r + 1 := ⟨A.card - 1, by omega⟩
  have h4 : ∀ i, ∃ a, A.orderEmbOfFin hr a = s i := fun i ↦ by
    have h5 : s i ∈ Set.range (A.orderEmbOfFin hr) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (h1 i)
    exact h5
  choose idx hidx using h4
  exact ⟨r, fun a ↦ A.orderEmbOfFin hr a, idx, (A.orderEmbOfFin hr).strictMono,
    fun a ↦ h2 _ (Finset.orderEmbOfFin_mem A hr a), hidx⟩

/-! ### Means of products -/

section Means

variable [Fintype J] [Fintype S]

theorem continuous_product {F : J → (S → ℝ) → ℝ} (hF : ∀ a, Law.IsTest (F a)) :
    Continuous (several F) :=
  continuous_several fun a ↦ by
    obtain ⟨L, hL⟩ := (hF a).lipschitz
    exact hL.continuous

theorem integrable_product {F : J → (S → ℝ) → ℝ} (hF : ∀ a, Law.IsTest (F a))
    (L : ProbabilityMeasure (J × S → ℝ)) :
    Integrable (fun z ↦ several F z - 0) (L : Measure (J × S → ℝ)) := by
  have e : (fun z ↦ several F z - 0) = several F := funext fun z ↦ sub_zero _
  rw [e]
  refine Integrable.of_bound (continuous_product hF).aestronglyMeasurable 1
    (Eventually.of_forall fun z ↦ ?_)
  have h1 : 0 ≤ several F z := Finset.prod_nonneg fun a _ ↦ (hF a).nonneg _
  have h2 : several F z ≤ 1 :=
    Finset.prod_le_one (fun a _ ↦ (hF a).nonneg _) fun a _ ↦ (hF a).le_one _
  rw [Real.norm_eq_abs, abs_of_nonneg h1]
  exact h2

/-- The mean of a product of test functions along the process is its mean under the law of the
point. -/
theorem pathMean_eq {r : ℕ} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ} {c k : ℝ} {h₀ : Front}
    {X : ℝ≥0 → Ω → Front} (hX : GrowsFrom P m c k h₀ X) {T : ℝ} (hT : 0 < T) {y : S → ℝ}
    {t : Fin (r + 1) → ℝ} {L : ProbabilityMeasure (Fin (r + 1) × S → ℝ)}
    (hL : (L : Measure (Fin (r + 1) × S → ℝ)) = P.map (point T X y t))
    {F : Fin (r + 1) → (S → ℝ) → ℝ} (hF : ∀ a, Law.IsTest (F a))
    {l : List (((S → ℝ) → ℝ) × ℝ)} {Ψ : (S → ℝ) → ℝ}
    (e : ∀ ω, lineChain X (t 0 * scale T ^ 3) (onFronts (place y (scale T)) (scale T) (t 0) l)
        (atEnd (place y (scale T)) (scale T) (t 0) l Ψ) ω =
      ∏ a, onFront (place y (scale T)) (scale T) (t a) (F a)
        (X (t a * scale T ^ 3).toNNReal ω)) :
    pathMean P X y (scale T) (t 0) l Ψ =
      ∫ z, (several F z - 0) ∂(L : Measure (Fin (r + 1) × S → ℝ)) := by
  have h1 : ∀ ω, lineChain X (t 0 * scale T ^ 3)
      (onFronts (place y (scale T)) (scale T) (t 0) l)
      (atEnd (place y (scale T)) (scale T) (t 0) l Ψ) ω = several F (point T X y t ω) := by
    intro ω
    rw [e]
    exact Finset.prod_congr rfl fun a _ ↦ onFront_eq y (t a) (F a) hT X ω
  have h2 : pathMean P X y (scale T) (t 0) l Ψ = ∫ ω, several F (point T X y t ω) ∂P :=
    integral_congr_ae (Eventually.of_forall h1)
  rw [h2, ← integral_law hX hL (continuous_product hF)]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ (sub_zero _).symm)

end Means

end Same

open Same

/-! ### The same limit for another rule -/

/-- `limit` is the limit law along the times `T j` for the rules with the rates `1 + c j`, `c j` and
`k j`, which may change with the time.  For fixed rates and all sequences of times this is
`HasLimit`. -/
def LimitAlong (m : ℕ) (T c k : ℕ → ℝ)
    (limit : C(ℝ, ℝ) → (n : ℕ) → (Fin n → ℝ × ℝ) → ProbabilityMeasure (Fin n → ℝ)) : Prop :=
  ∀ (f : C(ℝ, ℝ)) (h : ℕ → Front), StartsConverge T h f →
    ∀ (n : ℕ) (pts : Fin n → ℝ × ℝ), (∀ i, 0 < (pts i).2) →
      ∀ (Ω : ℕ → Type) (_ : ∀ j, MeasurableSpace (Ω j)) (P : ∀ j, Measure (Ω j))
        (X : ∀ j, ℝ≥0 → Ω j → Front), (∀ j, GrowsFrom (P j) m (c j) (k j) (h j) (X j)) →
        ∀ g : BoundedContinuousFunction (Fin n → ℝ) ℝ,
          Tendsto (fun j ↦ ∫ ω, g (fun i ↦ rescaled (T j) (fun t ↦ X j t ω) (pts i)) ∂(P j)) atTop
            (𝓝 (∫ z, g z ∂(limit f n pts : Measure (Fin n → ℝ))))

/-- **Relative to the limit of one exclusion process**, with the parameter `c₀`.  If the rules with
the parameters `c j` and `k j` have the same limits of the means of test functions, from every start
of linear growth, then they have the same limit law. -/
theorem limitAlong {T c k : ℕ → ℝ} {c₀ : ℝ}
    {limit : C(ℝ, ℝ) → (n : ℕ) → (Fin n → ℝ × ℝ) → ProbabilityMeasure (Fin n → ℝ)}
    (H : HasLimit 0 {(c₀, 0)} limit) (hc₀ : 0 ≤ c₀) (hS : StartsAlong T c k c₀) (hE : LineExists)
    (m : ℕ) : LimitAlong m T c k limit := by
  intro f h hconv n pts hpts Ω mΩ P X hX g
  haveI hP : ∀ j, IsProbabilityMeasure (P j) := fun j ↦ (hX j).prob
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- no place at all
    subst hn
    have e : ∀ z : Fin 0 → ℝ, g z = g 0 := fun z ↦ congrArg g (Subsingleton.elim z 0)
    have e1 : ∀ j, ∫ ω, g (fun i ↦ rescaled (T j) (fun t ↦ X j t ω) (pts i)) ∂(P j) = g 0 := by
      intro j
      have h1 : (fun ω ↦ g fun i ↦ rescaled (T j) (fun t ↦ X j t ω) (pts i)) = fun _ ↦ g 0 :=
        funext fun ω ↦ e _
      rw [h1, integral_const, probReal_univ, one_smul]
    have e2 : ∫ z, g z ∂(limit f 0 pts : Measure (Fin 0 → ℝ)) = g 0 := by
      have h1 : (fun z ↦ g z) = fun _ ↦ g 0 := funext e
      rw [h1, integral_const, probReal_univ, one_smul]
    rw [e2]
    exact tendsto_const_nhds.congr fun j ↦ (e1 j).symm
  -- the times in increasing order, and the places
  obtain ⟨r, t, idx, ht, ht0, hidx⟩ := exists_order hn (s := fun i ↦ 2 * (pts i).2)
    fun i ↦ mul_pos two_pos (hpts i)
  obtain ⟨y, hy⟩ : ∃ y : Fin n → ℝ, y = fun i ↦ 2 * (pts i).1 := ⟨_, rfl⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpt : ∀ i, (y i / 2, t (idx i) / 2) = pts i := by
    intro i
    have h1 : y i = 2 * (pts i).1 := by rw [hy]
    have h2 : t (idx i) = 2 * (pts i).2 := hidx i
    refine Prod.ext ?_ ?_
    · change y i / 2 = (pts i).1
      rw [h1]
      ring
    · change t (idx i) / 2 = (pts i).2
      rw [h2]
      ring
  -- the exclusion process from the same starts
  choose Ω' mΩ' P' X' hX' using fun j ↦ hE m c₀ 0 (h j) hc₀ le_rfl
  choose L hL using fun j ↦ exists_law (hX j) (T j) y t
  choose L' hL' using fun j ↦ exists_law (hX' j) (T j) y t
  obtain ⟨Q, hQ⟩ := exists_limit_law H y ht0 f
  have hLQ' : Tendsto L' atTop (𝓝 Q) := hQ m T h hconv Ω' mΩ' P' X' hX' L' hL'
  -- the two laws agree on products of increasing test functions
  have hA : Agree atTop (tests (Fin n)) (fun _ _ ↦ 0)
      (fun j ↦ (L j : Measure (Fin (r + 1) × Fin n → ℝ)))
      fun j ↦ (L' j : Measure (Fin (r + 1) × Fin n → ℝ)) := by
    intro F hF
    have hF' : ∀ a, Law.IsTest (F a) := hF
    refine ⟨Eventually.of_forall fun j ↦
      ⟨integrable_product hF' (L j), integrable_product hF' (L' j)⟩, ?_⟩
    obtain ⟨l, Ψ, hl, hΨ, e⟩ := exists_list r t F ht hF'
    refine (hS m f h hconv y (t 0) l Ψ (ht0 0) hl hΨ Ω Ω' mΩ mΩ' P P' X X' hX
      hX').congr' ?_
    filter_upwards [hconv.times.eventually_gt_atTop 0] with j hj
    exact congrArg₂ (· - ·)
      (pathMean_eq (hX j) hj (hL j) hF' fun ω ↦ e (Ω j) (X j) y (scale (T j)) ω)
      (pathMean_eq (hX' j) hj (hL' j) hF' fun ω ↦ e (Ω' j) (X' j) y (scale (T j)) ω)
  have hLQ : Tendsto L atTop (𝓝 Q) := lawOfFixedStart (Or.inl subset_rfl) hA hLQ'
  -- back to the given places and times
  have hΦ : Continuous fun (z : Fin (r + 1) × Fin n → ℝ) (i : Fin n) ↦ -z (idx i, i) :=
    continuous_pi fun i ↦ (continuous_apply (idx i, i)).neg
  obtain ⟨G, hG⟩ : ∃ G : BoundedContinuousFunction (Fin (r + 1) × Fin n → ℝ) ℝ,
      ∀ z, G z = g fun i ↦ -z (idx i, i) :=
    ⟨g.compContinuous ⟨fun (z : Fin (r + 1) × Fin n → ℝ) (i : Fin n) ↦ -z (idx i, i), hΦ⟩,
      fun _ ↦ rfl⟩
  have hGp : ∀ (Ω : Type) (X : ℝ≥0 → Ω → Front) (T : ℝ) (ω : Ω),
      G (point T X y t ω) = g fun i ↦ rescaled T (fun s ↦ X s ω) (pts i) := by
    intro Ω X T ω
    rw [hG]
    refine congrArg g (funext fun i ↦ ?_)
    change - -rescaled T (fun s ↦ X s ω) (y i / 2, t (idx i) / 2) = _
    rw [neg_neg, hpt]
  have a1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hLQ G
  have a2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hLQ' G
  have a3 := H (c₀, 0) (Set.mem_singleton _) f T h hconv n pts hpts Ω' mΩ' P' X'
    (fun j ↦ growsFrom_windows (hX' j) 0) g
  have e1 : ∀ j, ∫ z, G z ∂(L j : Measure (Fin (r + 1) × Fin n → ℝ)) =
      ∫ ω, g (fun i ↦ rescaled (T j) (fun s ↦ X j s ω) (pts i)) ∂(P j) := by
    intro j
    rw [integral_law (hX j) (hL j) G.continuous]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ hGp (Ω j) (X j) (T j) ω)
  have e2 : ∀ j, ∫ z, G z ∂(L' j : Measure (Fin (r + 1) × Fin n → ℝ)) =
      ∫ ω, g (fun i ↦ rescaled (T j) (fun s ↦ X' j s ω) (pts i)) ∂(P' j) := by
    intro j
    rw [integral_law (hX' j) (hL' j) G.continuous]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ hGp (Ω' j) (X' j) (T j) ω)
  have e3 := tendsto_nhds_unique (a2.congr e2) a3
  rw [← e3]
  exact a1.congr e1

/-- **Relative to the limit of one exclusion process**, with the parameter `c₀`.  If the rule with
the parameters `c` and `k` has the same limits of the means of test functions, from every start of
linear growth, then it has the same limit law. -/
theorem hasLimit_of_near {c k c₀ : ℝ}
    {limit : C(ℝ, ℝ) → (n : ℕ) → (Fin n → ℝ × ℝ) → ProbabilityMeasure (Fin n → ℝ)}
    (H : HasLimit 0 {(c₀, 0)} limit) (hc₀ : 0 ≤ c₀) (hS : StartsNear c k c₀) (hE : LineExists)
    (m : ℕ) : HasLimit m {(c, k)} limit := by
  intro q hq f T h hconv
  obtain rfl : q = (c, k) := hq
  exact limitAlong (T := T) (c := fun _ ↦ c) (k := fun _ ↦ k) H hc₀ (fun m f h ↦ hS m f T h) hE m
    f h hconv

/-- **Relative to `ExclusionLimit`.**  If window moves do not change the limits of the means of test
functions, from every start of linear growth, then they do not change the limit law. -/
theorem hasLimit_of (H : ExclusionLimit) (hS : StartsAgree) (hE : LineExists) (m : ℕ) :
    HasLimit m {q | 0 ≤ q.1 ∧ 0 ≤ q.2} H.limit := by
  rintro ⟨c, k⟩ ⟨hc, hk⟩
  change 0 ≤ c at hc
  change 0 ≤ k at hk
  have h1 : HasLimit 0 {(c, 0)} H.limit := by
    intro q hq
    obtain rfl : q = (c, 0) := hq
    exact H.hasLimit (c, 0) ⟨hc, rfl⟩
  have h2 : StartsNear c k c := fun m' ↦ hS m' c k hc hk
  exact hasLimit_of_near h1 hc h2 hE m (c, k) (Set.mem_singleton _)

end GroupApproximation.Growth
