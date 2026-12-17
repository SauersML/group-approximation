import GroupApproximation.Growth.Frame.Several
import GroupApproximation.Growth.Law.CornerStatement

/-!
# Functions of finitely many rescaled heights, read on a front

* `test_onFront`, `cut_onFront`: a test function of finitely many real numbers gives a test
  function of the front, and `cutAt` gives a function that goes to `0` on the side where the weight
  of a corner grows.
* `after_shift`: raising the start by `2 * u` is the same as reading all functions earlier by
  `4 * u`.
* `chain_offset`: reading all functions a little later changes the mean by little.
* `mass_cut`: the mass of `cutAt`, on the scale `ρ`.
-/

set_option autoImplicit false

open Set
open scoped ENNReal NNReal

namespace GroupApproximation.Growth.Law

/-! ### Functions that go to `0` on one side -/

/-- The function of the test function `Ψ` that goes to `0` on the side where the weight of a corner
with the slopes `a` and `b` grows: `Ψ` itself for `b < a`, and `1 - Ψ` otherwise. -/
noncomputable def cutAt {S : Type} (a b : ℝ) (Ψ : (S → ℝ) → ℝ) (z : S → ℝ) : ℝ :=
  if b < a then Ψ z else 1 - Ψ z

/-- The same for all functions of a list. -/
noncomputable def cutList {S : Type} (a b : ℝ) (l : List (((S → ℝ) → ℝ) × ℝ)) :
    List (((S → ℝ) → ℝ) × ℝ) :=
  l.map fun p ↦ (cutAt a b p.1, p.2)

lemma cutAt_of_lt {S : Type} {a b : ℝ} (h : b < a) (Ψ : (S → ℝ) → ℝ) : cutAt a b Ψ = Ψ :=
  funext fun _ ↦ if_pos h

lemma cutAt_of_not_lt {S : Type} {a b : ℝ} (h : ¬ b < a) (Ψ : (S → ℝ) → ℝ) :
    cutAt a b Ψ = fun z ↦ 1 - Ψ z :=
  funext fun _ ↦ if_neg h

variable {S : Type} [Fintype S]

/-- A Lipschitz function with values in `[0, 1]`. -/
structure IsSoft (Ψ : (S → ℝ) → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ Ψ z
  le_one : ∀ z, Ψ z ≤ 1
  lipschitz : ∃ L : ℝ≥0, LipschitzWith L Ψ

lemma IsTest.soft {Ψ : (S → ℝ) → ℝ} (h : IsTest Ψ) : IsSoft Ψ :=
  ⟨h.nonneg, h.le_one, h.lipschitz⟩

lemma isSoft_cutAt (a b : ℝ) {Ψ : (S → ℝ) → ℝ} (h : IsTest Ψ) : IsSoft (cutAt a b Ψ) := by
  by_cases hba : b < a
  · rw [cutAt_of_lt hba]
    exact h.soft
  · rw [cutAt_of_not_lt hba]
    obtain ⟨L, hL⟩ := h.lipschitz
    refine ⟨fun z ↦ sub_nonneg.2 (h.le_one z), fun z ↦ sub_le_self 1 (h.nonneg z), L, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
    rw [dist_sub_left]
    exact hL.dist_le_mul z w

lemma soft_cutList (a b : ℝ) {l : List (((S → ℝ) → ℝ) × ℝ)}
    (hl : ∀ p ∈ l, IsTest p.1 ∧ 0 < p.2) : ∀ p ∈ cutList a b l, IsSoft p.1 ∧ 0 < p.2 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact ⟨isSoft_cutAt a b (hl q hq).1, (hl q hq).2⟩

/-- One Lipschitz constant for all functions. -/
lemma exists_lipschitz {l : List (((S → ℝ) → ℝ) × ℝ)} (hl : ∀ p ∈ l, IsSoft p.1 ∧ 0 < p.2)
    {Ψ : (S → ℝ) → ℝ} (hΨ : IsSoft Ψ) :
    ∃ L : ℝ≥0, LipschitzWith L Ψ ∧ ∀ p ∈ l, LipschitzWith L p.1 := by
  induction l with
  | nil =>
    obtain ⟨L, hL⟩ := hΨ.lipschitz
    exact ⟨L, hL, fun p hp ↦ absurd hp List.not_mem_nil⟩
  | cons q l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hl
    obtain ⟨L, hL, h3⟩ := ih h2
    obtain ⟨L', hL'⟩ := h1.1.lipschitz
    exact ⟨max L L', hL.weaken (le_max_left _ _), List.forall_mem_cons.2
      ⟨hL'.weaken (le_max_right _ _), fun p hp ↦ (h3 p hp).weaken (le_max_left _ _)⟩⟩

/-! ### On a front -/

lemma inUnit_onFront {Ψ : (S → ℝ) → ℝ} (hΨ : IsSoft Ψ) (site : S → ℤ) (ρ s : ℝ) :
    Corner.InUnit (onFront site ρ s Ψ) := fun _ ↦
  ⟨hΨ.nonneg _, hΨ.le_one _⟩

lemma chain_unit {I : Type*} [Fintype I] {R : Rings Front I} (hR : R.Nonneg) (site : S → ℤ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {Ψ : (S → ℝ) → ℝ} (hΨ : IsSoft Ψ) {l : List (((S → ℝ) → ℝ) × ℝ)}
    (hl : ∀ p ∈ l, IsSoft p.1 ∧ 0 < p.2) (s : ℝ) :
    Corner.InUnit (chain R (onFronts site ρ s l) (atEnd site ρ s l Ψ)) := by
  induction l generalizing s with
  | nil => exact inUnit_onFront hΨ site ρ s
  | cons q l ih =>
    obtain ⟨Φ, τ⟩ := q
    obtain ⟨⟨h1, h2⟩, h3⟩ := List.forall_mem_cons.1 hl
    have hτ : 0 < τ := h2
    exact (inUnit_onFront h1 site ρ s).mul
      ((ih h3 (s + τ)).semi hR (mul_nonneg hτ.le (pow_nonneg hρ 3)))

/-- A test function of real numbers is one of the heights of a front. -/
lemma test_onFront {Ψ : (S → ℝ) → ℝ} (hΨ : IsTest Ψ) :
    ∃ Q₀ : ℝ, ∀ Q ≥ Q₀, ∀ (site : S → ℤ) (ρ s : ℝ), 0 < ρ →
      Growth.IsTest (Finset.univ.image site) (s * ρ ^ 3 / 2) (Q * ρ) (onFront site ρ s Ψ) := by
  obtain ⟨K, h1, h0⟩ := hΨ.ends
  refine ⟨K, fun Q hQ site ρ s hρ ↦ ?_⟩
  have hm : ∀ x, site x ∈ Finset.univ.image site :=
    fun x ↦ Finset.mem_image_of_mem site (Finset.mem_univ x)
  have hKQ : K * ρ ≤ Q * ρ := mul_le_mul_of_nonneg_right hQ hρ.le
  refine ⟨fun h g hhg ↦ hΨ.mono fun x ↦ ?_, fun h ↦ hΨ.nonneg _, fun h ↦ hΨ.le_one _,
    fun h g e ↦ congrArg Ψ (funext fun x ↦ ?_), fun h e ↦ h1 _ fun x ↦ ?_,
    fun h e ↦ h0 _ fun x ↦ ?_⟩
  · change ((h (site x) : ℝ) - s * ρ ^ 3 / 2) / ρ ≤ ((g (site x) : ℝ) - s * ρ ^ 3 / 2) / ρ
    have h2 : h (site x) ≤ g (site x) := (show h.1 ≤ g.1 from hhg) (site x)
    have h3 : (h (site x) : ℝ) ≤ g (site x) := by exact_mod_cast h2
    exact div_le_div_of_nonneg_right (by linarith) hρ.le
  · change ((h (site x) : ℝ) - s * ρ ^ 3 / 2) / ρ = ((g (site x) : ℝ) - s * ρ ^ 3 / 2) / ρ
    rw [e (site x) (hm x)]
  · change K ≤ ((h (site x) : ℝ) - s * ρ ^ 3 / 2) / ρ
    rw [le_div_iff₀ hρ]
    linarith [e (site x) (hm x)]
  · change ((h (site x) : ℝ) - s * ρ ^ 3 / 2) / ρ ≤ -K
    rw [div_le_iff₀ hρ]
    linarith [e (site x) (hm x)]

lemma cut_onFront [Nonempty S] (hT : TestRises) {a b : ℝ} (hab : a ≠ b) {Ψ : (S → ℝ) → ℝ}
    (hΨ : IsTest Ψ) (site : S → ℤ) {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) :
    ∃ D, Cut D (a / ρ) (b / ρ) (onFront site ρ s (cutAt a b Ψ)) := by
  obtain ⟨Q₀, h⟩ := test_onFront hΨ
  obtain ⟨D, hD⟩ := hT (Finset.univ.image site) (s * ρ ^ 3 / 2) (Q₀ * ρ)
    (Finset.univ_nonempty.image site)
  have h1 := hD _ (h Q₀ le_rfl site ρ s hρ)
  refine ⟨D, ?_⟩
  by_cases hba : b < a
  · rw [cutAt_of_lt hba]
    exact Or.inl ⟨div_lt_div_of_pos_right hba hρ, h1⟩
  · rw [cutAt_of_not_lt hba]
    refine Or.inr ⟨div_lt_div_of_pos_right (lt_of_le_of_ne (not_lt.1 hba) hab) hρ, ?_⟩
    have e : (fun g ↦ 1 - onFront site ρ s (fun z ↦ 1 - Ψ z) g) = onFront site ρ s Ψ :=
      funext fun g ↦ sub_sub_cancel 1 _
    exact (congrArg (Rising D) e).mpr h1

omit [Fintype S] in
lemma onFronts_length (site : S → ℤ) (ρ : ℝ) (l : List (((S → ℝ) → ℝ) × ℝ)) (s : ℝ) :
    (onFronts site ρ s l).length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨Φ, τ⟩ := q
    exact congrArg (· + 1) (ih (s + τ))

/-! ### Raising the start -/

/-- All heights raised by `2 * u`, as a bijection. -/
def shiftEquiv (u : ℤ) : Front ≃ Front where
  toFun := Front.shift u
  invFun := Front.shift (-u)
  left_inv h := Front.ext_iff'.2 fun z ↦ by
    rw [Front.shift_apply, Front.shift_apply]
    ring
  right_inv h := Front.ext_iff'.2 fun z ↦ by
    rw [Front.shift_apply, Front.shift_apply]
    ring

lemma boxWeight_shift (N : ℕ) (a b : ℝ) (u : ℤ) (h : Front) :
    boxWeight N a b (h.shift u) = Real.exp (-(2 * (a - b) * u)) * boxWeight N a b h := by
  have e : Tidy N (h.shift u) ↔ Tidy N h := by
    refine forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
    rw [Front.shift_apply, Front.shift_apply]
    constructor <;> intro h1 <;> linarith
  unfold boxWeight
  by_cases ht : Tidy N h
  · have e1 : b * ((h N + 2 * u : ℤ) : ℝ) - a * ((h (-N) + 2 * u : ℤ) : ℝ) =
        -(2 * (a - b) * u) + (b * h N - a * h (-N)) := by
      push_cast
      ring
    rw [if_pos (e.2 ht), if_pos ht, Front.shift_apply, Front.shift_apply, e1, Real.exp_add,
      mul_div_assoc]
  · rw [if_neg fun h1 ↦ ht (e.1 h1), if_neg ht, mul_zero]

omit [Fintype S] in
lemma onFront_shift (site : S → ℤ) {ρ e : ℝ} {u : ℤ} (he : e * ρ ^ 3 = 4 * u) (s : ℝ)
    (Φ : (S → ℝ) → ℝ) (g : Front) :
    onFront site ρ (s + e) Φ (g.shift u) = onFront site ρ s Φ g := by
  refine congrArg Φ (funext fun x ↦ ?_)
  have e1 : ((g.shift u (site x) : ℤ) : ℝ) - (s + e) * ρ ^ 3 / 2 =
      (g (site x) : ℝ) - s * ρ ^ 3 / 2 := by
    rw [Front.shift_apply]
    push_cast
    linarith
  rw [e1]

/-- The mean of the product of the test functions after the time `τ * ρ ^ 3`, from a start at the
time `s * ρ ^ 3`, under the exclusion process or the rule with window moves. -/
noncomputable def after (N m : ℕ) (a b c k : ℝ) (y : S → ℝ) (ρ s τ : ℝ)
    (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ) : Front → ℝ :=
  (grow N m a b c k).semi (τ * ρ ^ 3) (chain (grow N m a b c k)
    (onFronts (place y ρ) ρ (s + τ) l) (atEnd (place y ρ) ρ (s + τ) l Ψ))

section Box

variable {N m : ℕ} {a b c k : ℝ}

lemma nonneg_grow (hc : 0 ≤ c) (hk : 0 ≤ k) : (grow N m a b c k).Nonneg :=
  boxRule_nonneg (add_nonneg zero_le_one hc) hc hk

omit [Fintype S] in
lemma chain_shift (site : S → ℤ) {ρ e : ℝ} {u : ℤ} (he : e * ρ ^ 3 = 4 * u)
    (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ) (s : ℝ) (g : Front) :
    chain (grow N m a b c k) (onFronts site ρ (s + e) l) (atEnd site ρ (s + e) l Ψ) (g.shift u) =
      chain (grow N m a b c k) (onFronts site ρ s l) (atEnd site ρ s l Ψ) g := by
  induction l generalizing s g with
  | nil => exact onFront_shift site he s Ψ g
  | cons q l ih =>
    obtain ⟨Φ, τ⟩ := q
    have e2 : (fun g : Front ↦ chain (grow N m a b c k) (onFronts site ρ (s + τ + e) l)
        (atEnd site ρ (s + τ + e) l Ψ) (g.shift u)) =
          chain (grow N m a b c k) (onFronts site ρ (s + τ) l) (atEnd site ρ (s + τ) l Ψ) :=
      funext fun g ↦ ih (s + τ) g
    change onFront site ρ (s + e) Φ (g.shift u) * (grow N m a b c k).semi (τ * ρ ^ 3)
        (chain (grow N m a b c k) (onFronts site ρ (s + e + τ) l)
          (atEnd site ρ (s + e + τ) l Ψ)) (g.shift u) =
      onFront site ρ s Φ g * (grow N m a b c k).semi (τ * ρ ^ 3)
        (chain (grow N m a b c k) (onFronts site ρ (s + τ) l) (atEnd site ρ (s + τ) l Ψ)) g
    rw [onFront_shift site he s Φ g, add_right_comm s e τ, semi_boxRule_shift, e2]

omit [Fintype S] in
/-- **Raising the start** is reading all functions earlier. -/
lemma after_shift (y : S → ℝ) {ρ e : ℝ} {u : ℤ} (he : e * ρ ^ 3 = 4 * u)
    (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ) (s τ : ℝ) (g : Front) :
    after N m a b c k y ρ (s + e) τ l Ψ (g.shift u) = after N m a b c k y ρ s τ l Ψ g := by
  have e2 : (fun g : Front ↦ chain (grow N m a b c k) (onFronts (place y ρ) ρ (s + τ + e) l)
      (atEnd (place y ρ) ρ (s + τ + e) l Ψ) (g.shift u)) = chain (grow N m a b c k)
        (onFronts (place y ρ) ρ (s + τ) l) (atEnd (place y ρ) ρ (s + τ) l Ψ) :=
    funext fun g ↦ chain_shift (place y ρ) he l Ψ (s + τ) g
  unfold after
  rw [add_right_comm s e τ, semi_boxRule_shift, e2]

lemma after_unit (hc : 0 ≤ c) (hk : 0 ≤ k) (y : S → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {Ψ : (S → ℝ) → ℝ} (hΨ : IsSoft Ψ) {l : List (((S → ℝ) → ℝ) × ℝ)}
    (hl : ∀ p ∈ l, IsSoft p.1 ∧ 0 < p.2) (s : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Corner.InUnit (after N m a b c k y ρ s τ l Ψ) :=
  (chain_unit (nonneg_grow hc hk) (place y ρ) hρ hΨ hl (s + τ)).semi (nonneg_grow hc hk)
    (mul_nonneg hτ (pow_nonneg hρ 3))

end Box

/-! ### Reading a little later -/

lemma abs_semi_sub_le {I : Type*} [Fintype I] {R : Rings Front I} (hR : R.Nonneg) {t : ℝ}
    (ht : 0 ≤ t) {f g : Front → ℝ} (hf : Corner.InUnit f) (hg : Corner.InUnit g) {η : ℝ}
    (h : ∀ x, |f x - g x| ≤ η) (x : Front) : |R.semi t f x - R.semi t g x| ≤ η := by
  rw [semi_sub_semi hf.tame hg.tame]
  exact Rings.abs_semi_le hR ht h x

lemma onFront_offset {L : ℝ≥0} {Φ : (S → ℝ) → ℝ} (hL : LipschitzWith L Φ) (site : S → ℤ) {ρ : ℝ}
    (hρ : 0 < ρ) (s : ℝ) {e : ℝ} (he : 0 ≤ e) (h : Front) :
    |onFront site ρ (s + e) Φ h - onFront site ρ s Φ h| ≤ L * (e * ρ ^ 2 / 2) := by
  have h0 : 0 ≤ e * ρ ^ 2 / 2 := by positivity
  have h1 := hL.dist_le_mul (fun x ↦ ((h (site x) : ℝ) - (s + e) * ρ ^ 3 / 2) / ρ)
    fun x ↦ ((h (site x) : ℝ) - s * ρ ^ 3 / 2) / ρ
  rw [Real.dist_eq] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ((dist_pi_le_iff h0).2 fun x ↦ ?_) L.coe_nonneg)
  have e1 : ((h (site x) : ℝ) - (s + e) * ρ ^ 3 / 2) / ρ -
      ((h (site x) : ℝ) - s * ρ ^ 3 / 2) / ρ = -(e * ρ ^ 2 / 2) := by
    rw [← sub_div, div_eq_iff hρ.ne']
    ring
  rw [Real.dist_eq, e1, abs_neg, abs_of_nonneg h0]

lemma chain_offset {I : Type*} [Fintype I] {R : Rings Front I} (hR : R.Nonneg) (site : S → ℤ)
    {ρ : ℝ} (hρ : 0 < ρ) {L : ℝ≥0} {Ψ : (S → ℝ) → ℝ} (hΨ : IsSoft Ψ) (hL : LipschitzWith L Ψ)
    {l : List (((S → ℝ) → ℝ) × ℝ)} (hl : ∀ p ∈ l, IsSoft p.1 ∧ 0 < p.2)
    (hLl : ∀ p ∈ l, LipschitzWith L p.1) {e : ℝ} (he : 0 ≤ e) (s : ℝ) (h : Front) :
    |chain R (onFronts site ρ (s + e) l) (atEnd site ρ (s + e) l Ψ) h -
        chain R (onFronts site ρ s l) (atEnd site ρ s l Ψ) h| ≤
      ((l.length : ℝ) + 1) * (L * (e * ρ ^ 2 / 2)) := by
  induction l generalizing s h with
  | nil =>
    refine (onFront_offset hL site hρ s he h).trans (le_of_eq ?_)
    rw [List.length_nil, Nat.cast_zero, zero_add, one_mul]
  | cons q l ih =>
    obtain ⟨Φ, τ⟩ := q
    obtain ⟨⟨h1, h2⟩, h3⟩ := List.forall_mem_cons.1 hl
    obtain ⟨h4, h5⟩ := List.forall_mem_cons.1 hLl
    have hτ : 0 < τ := h2
    have ht : 0 ≤ τ * ρ ^ 3 := by positivity
    have u1 := chain_unit hR site hρ.le hΨ h3 (s + τ + e)
    have u2 := chain_unit hR site hρ.le hΨ h3 (s + τ)
    have h6 := abs_semi_sub_le hR ht u1 u2 (ih h3 h5 (s + τ)) h
    have h7 := onFront_offset h4 site hρ s he h
    have v1 := u1.semi hR ht h
    have v2 := inUnit_onFront h1 site ρ s h
    change |onFront site ρ (s + e) Φ h * R.semi (τ * ρ ^ 3) (chain R
          (onFronts site ρ (s + e + τ) l) (atEnd site ρ (s + e + τ) l Ψ)) h -
        onFront site ρ s Φ h * R.semi (τ * ρ ^ 3) (chain R
          (onFronts site ρ (s + τ) l) (atEnd site ρ (s + τ) l Ψ)) h| ≤ _
    rw [add_right_comm s e τ, List.length_cons, Nat.cast_add_one]
    obtain ⟨A, hA⟩ : ∃ A, A = onFront site ρ (s + e) Φ h := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = onFront site ρ s Φ h := ⟨_, rfl⟩
    obtain ⟨X, hX⟩ : ∃ X, X = R.semi (τ * ρ ^ 3) (chain R (onFronts site ρ (s + τ + e) l)
      (atEnd site ρ (s + τ + e) l Ψ)) h := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = R.semi (τ * ρ ^ 3) (chain R (onFronts site ρ (s + τ) l)
      (atEnd site ρ (s + τ) l Ψ)) h := ⟨_, rfl⟩
    rw [← hX, ← hY] at h6
    rw [← hA, ← hB] at h7
    rw [← hX] at v1
    rw [← hB] at v2
    rw [← hA, ← hB, ← hX, ← hY]
    have e1 : A * X - B * Y = (A - B) * X + B * (X - Y) := by ring
    have h8 : |(A - B) * X| ≤ |A - B| := by
      rw [abs_mul, abs_of_nonneg v1.1]
      exact mul_le_of_le_one_right (abs_nonneg _) v1.2
    have h9 : |B * (X - Y)| ≤ |X - Y| := by
      rw [abs_mul, abs_of_nonneg v2.1]
      exact mul_le_of_le_one_left (abs_nonneg _) v2.2
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    linarith

lemma after_offset {N m : ℕ} {a b c k : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k) (y : S → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) {L : ℝ≥0} {Ψ : (S → ℝ) → ℝ} (hΨ : IsSoft Ψ) (hL : LipschitzWith L Ψ)
    {l : List (((S → ℝ) → ℝ) × ℝ)} (hl : ∀ p ∈ l, IsSoft p.1 ∧ 0 < p.2)
    (hLl : ∀ p ∈ l, LipschitzWith L p.1) {e : ℝ} (he : 0 ≤ e) {τ : ℝ} (hτ : 0 ≤ τ) (h : Front) :
    |after N m a b c k y ρ e τ l Ψ h - after N m a b c k y ρ 0 τ l Ψ h| ≤
      ((l.length : ℝ) + 1) * (L * (e * ρ ^ 2 / 2)) := by
  have hR : (grow N m a b c k).Nonneg := nonneg_grow hc hk
  unfold after
  rw [zero_add, add_comm e τ]
  exact abs_semi_sub_le hR (by positivity) (chain_unit hR (place y ρ) hρ.le hΨ hl (τ + e))
    (chain_unit hR (place y ρ) hρ.le hΨ hl τ)
    (chain_offset hR (place y ρ) hρ hΨ hL hl hLl he τ) h

/-! ### The mass -/

lemma place_bound (y : S → ℝ) {ρ : ℝ} (hρ : 1 ≤ ρ) (x : S) :
    |(place y ρ x : ℝ)| ≤ (∑ x, |y x| + 1) * ρ ^ 2 := by
  have h1 : |y x| ≤ ∑ x, |y x| :=
    Finset.single_le_sum (f := fun x ↦ |y x|) (fun x _ ↦ abs_nonneg (y x)) (Finset.mem_univ x)
  have h2 : |y x * ρ ^ 2| ≤ (∑ x, |y x|) * ρ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ρ)]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg ρ)
  have h3 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ
  have h4 : (place y ρ x : ℝ) ≤ y x * ρ ^ 2 := Int.floor_le _
  have h5 : y x * ρ ^ 2 < place y ρ x + 1 := Int.lt_floor_add_one _
  obtain ⟨h6, h7⟩ := abs_le.1 h2
  rw [add_mul, one_mul]
  exact abs_le.2 ⟨by linarith, by linarith⟩

omit [Fintype S] in
lemma side_onFront (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (site : S → ℤ) (s : ℝ) (Φ : (S → ℝ) → ℝ) :
    side (a / ρ) (b / ρ) (onFront site ρ s Φ) = onFront site ρ s (cutAt a b Φ) := by
  funext h
  by_cases hba : b < a
  · rw [cutAt_of_lt hba, side, if_pos (div_lt_div_of_pos_right hba hρ)]
  · rw [cutAt_of_not_lt hba, side,
      if_neg (not_lt.2 (div_le_div_of_nonneg_right (not_lt.1 hba) hρ.le))]
    rfl

/-- **The mass of a cut function**, with the growth of the weights up to its own time. -/
lemma mass_cut {a b : ℝ} (hab : a ≠ b) (y : S → ℝ) {Φ : (S → ℝ) → ℝ}
    (hΦ : IsTest Φ) {s : ℝ} (hs : 0 ≤ s) : ∃ C Q : ℝ, 0 ≤ C ∧ 1 ≤ Q ∧ ∀ (ρ : ℝ) (N : ℕ), 1 ≤ ρ →
      Q * ρ ^ 2 ≤ N →
        (Summable fun h ↦ boxWeight N (a / ρ) (b / ρ) h *
          onFront (place y ρ) ρ s (cutAt a b Φ) h) ∧
        Real.exp (cornerRate (a / ρ) (b / ρ) * (s * ρ ^ 3)) * ∑' h, boxWeight N (a / ρ) (b / ρ) h *
          onFront (place y ρ) ρ s (cutAt a b Φ) h ≤ C * ρ := by
  obtain ⟨Q₀, h⟩ := test_onFront hΦ
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = max (max Q₀ (∑ x, |y x| + 1)) (max 1 (Fintype.card S)) := ⟨_, rfl⟩
  have q1 : Q₀ ≤ Q := by
    rw [hQ]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have q2 : ∑ x, |y x| + 1 ≤ Q := by
    rw [hQ]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have q3 : 1 ≤ Q := by
    rw [hQ]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have q4 : (Fintype.card S : ℝ) ≤ Q := by
    rw [hQ]
    exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C, hC, hm⟩ := Corner.test_mass a b Q s hab q3 hs
  refine ⟨C, Q, hC, q3, fun ρ N hρ hN ↦ ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have c1 : ((Finset.univ.image (place y ρ)).card : ℝ) ≤ Q := by
    have h2 : (Finset.univ.image (place y ρ)).card ≤ Fintype.card S := Finset.card_image_le
    exact le_trans (by exact_mod_cast h2) q4
  have c2 : ∀ x ∈ Finset.univ.image (place y ρ), |(x : ℝ)| ≤ Q * ρ ^ 2 := by
    intro z hz
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
    exact (place_bound y hρ x).trans (mul_le_mul_of_nonneg_right q2 (sq_nonneg ρ))
  have h1 := hm ρ (s * ρ ^ 3) N (Finset.univ.image (place y ρ)) (onFront (place y ρ) ρ s Φ) hρ
    (by positivity) le_rfl hN c1 c2 (h Q q1 (place y ρ) ρ s hρ0)
  rw [side_onFront a b hρ0] at h1
  have w0 : ∀ h, 0 ≤ boxWeight N (a / ρ) (b / ρ) h * onFront (place y ρ) ρ s (cutAt a b Φ) h :=
    fun h ↦ mul_nonneg (Corner.boxWeight_nonneg _ _ _ h) ((isSoft_cutAt a b hΦ).nonneg _)
  have fin : boxMass N (a / ρ) (b / ρ) (onFront (place y ρ) ρ s (cutAt a b Φ)) ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'] at h1
    exact absurd h1 (not_le.2 ENNReal.ofReal_lt_top)
  have s1 := Corner.summable_of_mass w0 fin
  refine ⟨s1, ?_⟩
  rw [boxMass, ← ENNReal.ofReal_tsum_of_nonneg w0 s1, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hρ0.le)] at h1
  exact h1

end GroupApproximation.Growth.Law
