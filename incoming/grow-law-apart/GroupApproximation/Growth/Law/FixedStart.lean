import GroupApproximation.Growth.Law.Converge
import GroupApproximation.Growth.Law.Fronts

/-!
# Two exclusion processes from the same fixed start

If a sequence of starts converges after rescaling, then the exclusion processes with the asymmetries
`c` and `c'` have the same limit from these starts, by the hypothesis `ExclusionLimit`.  So the
means of a product of continuous functions of finitely many rescaled heights at later times have a
difference that tends to `0`, first on the line (`line_starts`) and then in large boxes
(`box_starts`).

This file is relative to `ExclusionLimit`, a theorem of the literature that is not proved here.
-/

set_option autoImplicit false

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace GroupApproximation.Growth.Law

section Path

variable {S : Type} [Fintype S]

/-- Along one path the product of the test functions is one continuous function of finitely many
rescaled heights at positive times. -/
lemma exists_function_of_path (y : S → ℝ) {Ψ : (S → ℝ) → ℝ} (hΨ : IsSoft Ψ)
    (l : List (((S → ℝ) → ℝ) × ℝ)) (hl : ∀ p ∈ l, IsSoft p.1 ∧ 0 < p.2) (s : ℝ) (hs : 0 < s) :
    ∃ (I : Type) (_ : Fintype I) (pts : I → ℝ × ℝ) (g : (I → ℝ) → ℝ), Continuous g ∧
      (∀ z, |g z| ≤ 1) ∧ (∀ i, 0 < (pts i).2) ∧
        ∀ (ρ : ℝ), 0 < ρ → ∀ (Ω : Type) (X : ℝ≥0 → Ω → Front) (ω : Ω),
          lineChain X (s * ρ ^ 3) (onFronts (place y ρ) ρ s l) (atEnd (place y ρ) ρ s l Ψ) ω =
            g fun i ↦ rescaled (2 * ρ ^ 3) (fun t ↦ X t ω) (pts i) := by
  have one : ∀ {Φ : (S → ℝ) → ℝ}, IsSoft Φ → Continuous (fun z : S → ℝ ↦ Φ fun x ↦ -z x) ∧
      ∀ z : S → ℝ, |Φ fun x ↦ -z x| ≤ 1 := by
    intro Φ hΦ
    obtain ⟨L, hL⟩ := hΦ.lipschitz
    refine ⟨hL.continuous.comp (continuous_pi fun x ↦ (continuous_apply x).neg), fun z ↦ ?_⟩
    rw [abs_of_nonneg (hΦ.nonneg _)]
    exact hΦ.le_one _
  have value : ∀ (Φ : (S → ℝ) → ℝ) (s ρ : ℝ), 0 < ρ → ∀ X : ℝ≥0 → Front,
      onFront (place y ρ) ρ s Φ (X (s * ρ ^ 3).toNNReal) =
        Φ fun x ↦ -rescaled (2 * ρ ^ 3) X (y x / 2, s / 2) := by
    intro Φ s ρ hρ X
    refine congrArg Φ (funext fun x ↦ ?_)
    rw [rescaled_eq hρ, neg_neg]
    rfl
  induction l generalizing s with
  | nil =>
    refine ⟨S, inferInstance, fun x ↦ (y x / 2, s / 2), fun z ↦ Ψ fun x ↦ -z x, (one hΨ).1,
      (one hΨ).2, fun x ↦ half_pos hs, fun ρ hρ Ω X ω ↦ ?_⟩
    exact value Ψ s ρ hρ fun t ↦ X t ω
  | cons q l ih =>
    obtain ⟨Φ, τ⟩ := q
    obtain ⟨⟨h1, h2⟩, h3⟩ := List.forall_mem_cons.1 hl
    obtain ⟨I, hI, pts, g, hg, hg1, hpts, e⟩ := ih h3 (s + τ) (add_pos hs h2)
    refine ⟨S ⊕ I, inferInstance, Sum.elim (fun x ↦ (y x / 2, s / 2)) pts,
      fun z ↦ (Φ fun x ↦ -z (Sum.inl x)) * g fun i ↦ z (Sum.inr i), ?_, fun z ↦ ?_, ?_,
      fun ρ hρ Ω X ω ↦ ?_⟩
    · exact ((one h1).1.comp (continuous_pi fun x ↦ continuous_apply (Sum.inl x))).mul
        (hg.comp (continuous_pi fun i ↦ continuous_apply (Sum.inr i)))
    · rw [abs_mul]
      exact mul_le_one₀ ((one h1).2 fun x ↦ z (Sum.inl x)) (abs_nonneg _) (hg1 _)
    · rintro (x | i)
      · exact half_pos hs
      · exact hpts i
    · have e1 : s * ρ ^ 3 + τ * ρ ^ 3 = (s + τ) * ρ ^ 3 := by ring
      rw [onFronts, atEnd, lineChain, e1]
      dsimp only
      rw [e ρ hρ Ω X ω, value Φ s ρ hρ fun t ↦ X t ω]
      rfl

end Path

/-! ### On the line -/

/-- Without window moves the size `m` of the windows does not matter. -/
lemma no_windows {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ} {c : ℝ}
    {h₀ : Front} {X : ℝ≥0 → Ω → Front} (h : GrowsFrom P m c 0 h₀ X) : GrowsFrom P 0 c 0 h₀ X := by
  refine ⟨h.prob, h.measurable, h.start, h.right, fun G hG s t hst l hl ↦ ?_⟩
  have e : ∀ g, lineGen 0 (1 + c) c 0 G g = lineGen m (1 + c) c 0 G g := fun g ↦
    tsum_congr fun y ↦ by rw [zero_mul, zero_mul]
  simp only [e]
  exact h.martingale G hG s t hst l hl

section Limit

variable {S : Type} [Fintype S]

/-- **On the line.**  From convergent starts the means for two asymmetries have the same limit. -/
lemma line_starts (H : ExclusionLimit) {m : ℕ} {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') (y : S → ℝ)
    {Ψ : (S → ℝ) → ℝ} (hΨ : IsSoft Ψ) {l : List (((S → ℝ) → ℝ) × ℝ)}
    (hl : ∀ p ∈ l, IsSoft p.1 ∧ 0 < p.2) {s : ℝ} (hs : 0 < s) {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n)
    {h : ℕ → Front} {f : C(ℝ, ℝ)} (hf : StartsConverge (fun n ↦ 2 * ρ n ^ 3) h f)
    {Ω Ω' : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
    {P : ∀ n, Measure (Ω n)} {P' : ∀ n, Measure (Ω' n)} {X : ∀ n, ℝ≥0 → Ω n → Front}
    {X' : ∀ n, ℝ≥0 → Ω' n → Front} (hX : ∀ n, GrowsFrom (P n) m c 0 (h n) (X n))
    (hX' : ∀ n, GrowsFrom (P' n) m c' 0 (h n) (X' n)) :
    Tendsto (fun n ↦
      ∫ ω, lineChain (X n) (s * ρ n ^ 3) (onFronts (place y (ρ n)) (ρ n) s l)
          (atEnd (place y (ρ n)) (ρ n) s l Ψ) ω ∂P n -
        ∫ ω, lineChain (X' n) (s * ρ n ^ 3) (onFronts (place y (ρ n)) (ρ n) s l)
          (atEnd (place y (ρ n)) (ρ n) s l Ψ) ω ∂P' n) atTop (𝓝 0) := by
  obtain ⟨I, hI, pts, g, hg, hg1, hpts, e⟩ := exists_function_of_path y hΨ l hl s hs
  obtain ⟨σ⟩ : Nonempty (I ≃ Fin (Fintype.card I)) := ⟨Fintype.equivFin I⟩
  let G : BoundedContinuousFunction (Fin (Fintype.card I) → ℝ) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ g fun i ↦ z (σ i))
      (hg.comp (continuous_pi fun i ↦ continuous_apply (σ i))) 1 fun z ↦ hg1 _
  have value : ∀ (n : ℕ) (Ω : Type) (X : ℝ≥0 → Ω → Front) (ω : Ω),
      lineChain X (s * ρ n ^ 3) (onFronts (place y (ρ n)) (ρ n) s l)
          (atEnd (place y (ρ n)) (ρ n) s l Ψ) ω =
        G fun i ↦ rescaled (2 * ρ n ^ 3) (fun t ↦ X t ω) (pts (σ.symm i)) := by
    intro n Ω X ω
    rw [e (ρ n) (hρ n) Ω X ω]
    refine congrArg g (funext fun i ↦ ?_)
    change rescaled (2 * ρ n ^ 3) (fun t ↦ X t ω) (pts i) =
      rescaled (2 * ρ n ^ 3) (fun t ↦ X t ω) (pts (σ.symm (σ i)))
    rw [σ.symm_apply_apply]
  have h1 := H.hasLimit (c, 0) ⟨hc, rfl⟩ f (fun n ↦ 2 * ρ n ^ 3) h hf (Fintype.card I)
    (fun i ↦ pts (σ.symm i)) (fun i ↦ hpts _) Ω (fun n ↦ inferInstance) P X
    (fun n ↦ no_windows (hX n)) G
  have h2 := H.hasLimit (c', 0) ⟨hc', rfl⟩ f (fun n ↦ 2 * ρ n ^ 3) h hf (Fintype.card I)
    (fun i ↦ pts (σ.symm i)) (fun i ↦ hpts _) Ω' (fun n ↦ inferInstance) P' X'
    (fun n ↦ no_windows (hX' n)) G
  have h3 := h1.sub h2
  rw [sub_self] at h3
  refine h3.congr fun n ↦ ?_
  simp only [value]

/-! ### In large boxes -/

lemma onFront_unit {Ψ : (S → ℝ) → ℝ} (hΨ : IsSoft Ψ) (site : S → ℤ) (ρ s : ℝ) (h : Front) :
    |onFront site ρ s Ψ h| ≤ 1 := by
  rw [abs_of_nonneg (hΨ.nonneg _)]
  exact hΨ.le_one _

lemma onFront_sites (Ψ : (S → ℝ) → ℝ) (site : S → ℤ) (ρ s : ℝ) {h g : Front}
    (e : ∀ x ∈ Finset.univ.image site, h x = g x) :
    onFront site ρ s Ψ h = onFront site ρ s Ψ g := by
  refine congrArg Ψ (funext fun x ↦ ?_)
  rw [e (site x) (Finset.mem_image_of_mem site (Finset.mem_univ x))]

/-- What the comparison of boxes and line asks of the functions, along a list. -/
lemma local_along (site : S → ℤ) (ρ : ℝ) {Ψ : (S → ℝ) → ℝ} (hΨ : IsSoft Ψ)
    {l : List (((S → ℝ) → ℝ) × ℝ)} (hl : ∀ p ∈ l, IsSoft p.1 ∧ 0 < p.2) (s : ℝ) :
    ∀ F ∈ atEnd site ρ s l Ψ :: (onFronts site ρ s l).map Prod.fst, (∀ h, |F h| ≤ 1) ∧
      ∀ h g : Front, (∀ x ∈ Finset.univ.image site, h x = g x) → F h = F g := by
  induction l generalizing s with
  | nil =>
    intro F hF
    obtain rfl : F = onFront site ρ s Ψ := by simpa [onFronts, atEnd] using hF
    exact ⟨onFront_unit hΨ site ρ s, fun h g e ↦ onFront_sites Ψ site ρ s e⟩
  | cons q l ih =>
    obtain ⟨Φ, τ⟩ := q
    obtain ⟨⟨h1, -⟩, h3⟩ := List.forall_mem_cons.1 hl
    intro F hF
    rw [onFronts, atEnd, List.map_cons, List.mem_cons, List.mem_cons] at hF
    rcases hF with hF | hF | hF
    · exact ih h3 (s + τ) F (List.mem_cons.2 (Or.inl hF))
    · rw [hF]
      exact ⟨onFront_unit h1 site ρ s, fun h g e ↦ onFront_sites Φ site ρ s e⟩
    · exact ih h3 (s + τ) F (List.mem_cons.2 (Or.inr hF))

lemma times_along (site : S → ℤ) {ρ : ℝ} (hρ : 0 < ρ) {l : List (((S → ℝ) → ℝ) × ℝ)}
    (hl : ∀ p ∈ l, IsSoft p.1 ∧ 0 < p.2) (s : ℝ) :
    ∀ g ∈ onFronts site ρ s l, 0 ≤ g.2 ∧ g.2 ≤ (l.map Prod.snd).sum * ρ ^ 3 := by
  have hρ3 : 0 < ρ ^ 3 := pow_pos hρ 3
  have pos : ∀ l : List (((S → ℝ) → ℝ) × ℝ), (∀ p ∈ l, IsSoft p.1 ∧ 0 < p.2) →
      0 ≤ (l.map Prod.snd).sum := fun l hl ↦ List.sum_nonneg fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (hl p hp).2.le
  induction l generalizing s with
  | nil => simp [onFronts]
  | cons q l ih =>
    obtain ⟨Φ, τ⟩ := q
    obtain ⟨⟨-, h2⟩, h3⟩ := List.forall_mem_cons.1 hl
    have hτ : 0 < τ := h2
    have h4 := pos l h3
    rw [onFronts, List.map_cons, List.sum_cons]
    refine List.forall_mem_cons.2 ⟨⟨(mul_pos hτ hρ3).le, ?_⟩, fun g hg ↦ ?_⟩
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h4) hρ3.le
    · obtain ⟨h5, h6⟩ := ih h3 (s + τ) g hg
      exact ⟨h5, h6.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hτ.le) hρ3.le)⟩

omit [Fintype S] in
lemma onFronts_length (site : S → ℤ) (ρ : ℝ) (l : List (((S → ℝ) → ℝ) × ℝ)) (s : ℝ) :
    (onFronts site ρ s l).length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨Φ, τ⟩ := q
    exact congrArg (· + 1) (ih (s + τ))

/-- The mean of the product of the test functions after the time `s * ρ ^ 3`, in a box. -/
noncomputable def later (N m : ℕ) (a b c k : ℝ) (y : S → ℝ) (ρ s : ℝ)
    (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ) : Front → ℝ :=
  (grow N m a b c k).semi (s * ρ ^ 3)
    (chain (grow N m a b c k) (onFronts (place y ρ) ρ s l) (atEnd (place y ρ) ρ s l Ψ))

omit [Fintype S] in
lemma after_zero (N m : ℕ) (a b c k : ℝ) (y : S → ℝ) (ρ τ : ℝ) (l : List (((S → ℝ) → ℝ) × ℝ))
    (Ψ : (S → ℝ) → ℝ) : after N m a b c k y ρ 0 τ l Ψ = later N m a b c k y ρ τ l Ψ := by
  unfold after later
  rw [zero_add]

/-- **In large boxes.**  Boxes of the size `N ≥ N₀ ρ ε` follow the line up to `ε`, from every start
and for all slopes. -/
lemma exists_box (hB : BoxesFollow.{0}) (hE : LineExists) {m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (y : S → ℝ) {Ψ : (S → ℝ) → ℝ} (hΨ : IsSoft Ψ) {l : List (((S → ℝ) → ℝ) × ℝ)}
    (hl : ∀ p ∈ l, IsSoft p.1 ∧ 0 < p.2) {s : ℝ} (hs : 0 < s) {ρ : ℝ} (hρ : 0 < ρ) {ε : ℝ}
    (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ h : Front, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℝ≥0 → Ω → Front), GrowsFrom P m c 0 h X ∧ ∀ N ≥ N₀, ∀ a b : ℝ,
        |later N m a b c 0 y ρ s l Ψ h - ∫ ω, lineChain X (s * ρ ^ 3)
          (onFronts (place y ρ) ρ s l) (atEnd (place y ρ) ρ s l Ψ) ω ∂P| ≤ ε := by
  have hρ3 : 0 < ρ ^ 3 := pow_pos hρ 3
  obtain ⟨N₀, h1⟩ := hB m c 0 ε ((s + (l.map Prod.snd).sum) * ρ ^ 3) (l.length + 1)
    (Finset.univ.image (place y ρ)) hc le_rfl hε
  refine ⟨N₀, fun h ↦ ?_⟩
  obtain ⟨Ω, hΩ, P, X, hX⟩ := hE m c 0 h hc le_rfl
  refine ⟨Ω, hΩ, P, X, hX, fun N hN a b ↦ ?_⟩
  have pos : 0 ≤ (l.map Prod.snd).sum := List.sum_nonneg fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (hl p hp).2.le
  have h2 := h1 N hN a b h (((fun _ ↦ 1), s * ρ ^ 3) :: onFronts (place y ρ) ρ s l)
    (atEnd (place y ρ) ρ s l Ψ) Ω hΩ P X hX
    (congrArg (· + 1) (onFronts_length (place y ρ) ρ l s)) ?_ ?_
  · have e1 : chain (grow N m a b c 0) (((fun _ ↦ 1), s * ρ ^ 3) :: onFronts (place y ρ) ρ s l)
        (atEnd (place y ρ) ρ s l Ψ) h = later N m a b c 0 y ρ s l Ψ h := one_mul _
    have e2 : ∀ ω, lineChain X 0 (((fun _ ↦ 1), s * ρ ^ 3) :: onFronts (place y ρ) ρ s l)
        (atEnd (place y ρ) ρ s l Ψ) ω = lineChain X (s * ρ ^ 3) (onFronts (place y ρ) ρ s l)
          (atEnd (place y ρ) ρ s l Ψ) ω := fun ω ↦ by
      rw [lineChain, zero_add]
      exact one_mul _
    rw [e1] at h2
    simp only [e2] at h2
    exact h2
  · intro F hF
    rw [List.map_cons, List.mem_cons, List.mem_cons] at hF
    rcases hF with hF | hF | hF
    · exact local_along (place y ρ) ρ hΨ hl s F (List.mem_cons.2 (Or.inl hF))
    · rw [hF]
      exact ⟨fun _ ↦ (abs_one).le, fun _ _ _ ↦ rfl⟩
    · exact local_along (place y ρ) ρ hΨ hl s F (List.mem_cons.2 (Or.inr hF))
  · refine List.forall_mem_cons.2 ⟨⟨(mul_pos hs hρ3).le, ?_⟩, fun g hg ↦ ?_⟩
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right pos) hρ3.le
    · obtain ⟨h5, h6⟩ := times_along (place y ρ) hρ hl s g hg
      exact ⟨h5, h6.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hs.le) hρ3.le)⟩

/-- **Fixed starts, in boxes.**  There is a size `N₀ ρ n` such that for all scales `ρ n → ∞`, all
convergent starts and all boxes of at least this size the means for two asymmetries have the same
limit. -/
lemma box_starts (H : ExclusionLimit) (hB : BoxesFollow.{0}) (hE : LineExists) {m : ℕ} {c c' : ℝ}
    (hc : 0 ≤ c) (hc' : 0 ≤ c') (y : S → ℝ) {Ψ : (S → ℝ) → ℝ} (hΨ : IsSoft Ψ)
    {l : List (((S → ℝ) → ℝ) × ℝ)} (hl : ∀ p ∈ l, IsSoft p.1 ∧ 0 < p.2) {s : ℝ} (hs : 0 < s) :
    ∃ N₀ : ℝ → ℕ → ℕ, ∀ (ρ : ℕ → ℝ) (N j : ℕ → ℕ) (a b : ℕ → ℝ) (h : ℕ → Front) (f : C(ℝ, ℝ)),
      (∀ n, 0 < ρ n) → Tendsto j atTop atTop → (∀ n, N₀ (ρ n) (j n) ≤ N n) →
        StartsConverge (fun n ↦ 2 * ρ n ^ 3) h f →
        Tendsto (fun n ↦ later (N n) m (a n) (b n) c 0 y (ρ n) s l Ψ (h n) -
          later (N n) m (a n) (b n) c' 0 y (ρ n) s l Ψ (h n)) atTop (𝓝 0) := by
  classical
  have h1 : ∀ (γ : ℝ), 0 ≤ γ → ∀ (ρ : ℝ) (j : ℕ), ∃ N₀ : ℕ, 0 < ρ → ∀ h : Front,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → Front),
        GrowsFrom P m γ 0 h X ∧ ∀ N ≥ N₀, ∀ a b : ℝ, |later N m a b γ 0 y ρ s l Ψ h -
          ∫ ω, lineChain X (s * ρ ^ 3) (onFronts (place y ρ) ρ s l)
            (atEnd (place y ρ) ρ s l Ψ) ω ∂P| ≤ 1 / ((j : ℝ) + 1) := by
    intro γ hγ ρ j
    by_cases hρ : 0 < ρ
    · obtain ⟨N₀, h2⟩ := exists_box hB hE (m := m) hγ y hΨ hl hs hρ
        (ε := 1 / ((j : ℝ) + 1)) (by positivity)
      exact ⟨N₀, fun _ ↦ h2⟩
    · exact ⟨0, fun h2 ↦ absurd h2 hρ⟩
  choose N₁ h1c using h1 c hc
  choose N₂ h2c using h1 c' hc'
  refine ⟨fun ρ j ↦ max (N₁ ρ j) (N₂ ρ j), fun ρ N j a b h f hρ hj hN hf ↦ ?_⟩
  choose Ω hΩ P X hX hXN using fun n ↦ h1c (ρ n) (j n) (hρ n) (h n)
  choose Ω' hΩ' P' X' hX' hXN' using fun n ↦ h2c (ρ n) (j n) (hρ n) (h n)
  have h3 := line_starts H hc hc' y hΨ hl hs hρ hf hX hX'
  have h4 : Tendsto (fun n ↦ 1 / ((j n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hj
  have h5 := (h3.abs.add h4).add h4
  rw [abs_zero, add_zero, add_zero] at h5
  refine squeeze_zero_norm (fun n ↦ ?_) h5
  have h6 := hXN n (N n) ((le_max_left _ _).trans (hN n)) (a n) (b n)
  have h7 := hXN' n (N n) ((le_max_right _ _).trans (hN n)) (a n) (b n)
  rw [Real.norm_eq_abs]
  set u := later (N n) m (a n) (b n) c 0 y (ρ n) s l Ψ (h n)
  set u' := later (N n) m (a n) (b n) c' 0 y (ρ n) s l Ψ (h n)
  set v := ∫ ω, lineChain (X n) (s * ρ n ^ 3) (onFronts (place y (ρ n)) (ρ n) s l)
    (atEnd (place y (ρ n)) (ρ n) s l Ψ) ω ∂P n
  set v' := ∫ ω, lineChain (X' n) (s * ρ n ^ 3) (onFronts (place y (ρ n)) (ρ n) s l)
    (atEnd (place y (ρ n)) (ρ n) s l Ψ) ω ∂P' n
  have h8 := abs_le.1 h6
  have h9 := abs_le.1 h7
  have h10 := le_abs_self (v - v')
  have h11 := neg_abs_le (v - v')
  exact abs_le.2 ⟨by linarith [h8.1, h9.2], by linarith [h8.2, h9.1]⟩

end Limit

end GroupApproximation.Growth.Law
