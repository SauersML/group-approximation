/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Law.Fronts

/-!
# Every product of increasing functions, written with functions that are cut off

The means along a list of increasing test functions `Φ` are combinations of the means along lists
of the functions `cutAt a b Φ`.  For `b < a` there is nothing to do.  Otherwise one writes
`Φ = 1 - (1 - Φ)` and multiplies out; where the factor `1` is taken, two intervals of time are
joined to one, by the semigroup property.  The coefficients do not depend on the growth rule nor on
the scale.

* `expand`: the means along a list.
* `expand_after`: the same for the means after a first interval of time.
-/

@[expose] public section


set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Law

/-- A term of the expansion: a coefficient, a first interval of time without a function, a list of
functions and times, and the function at the end. -/
structure Term (S : Type) where
  coeff : ℝ
  wait : ℝ
  list : List (((S → ℝ) → ℝ) × ℝ)
  last : (S → ℝ) → ℝ

namespace Term

variable {S : Type}

/-- The mean that belongs to a term, without the coefficient, with the functions cut off. -/
noncomputable def value {I : Type} [Fintype I] (q : Term S) (a b : ℝ) (R : Rings Front I)
    (site : S → ℤ) (ρ s : ℝ) : Front → ℝ :=
  R.semi (q.wait * ρ ^ 3) (chain R (onFronts site ρ (s + q.wait) (cutList a b q.list))
    (atEnd site ρ (s + q.wait) (cutList a b q.list) (cutAt a b q.last)))

/-- A longer first interval. -/
def delay (τ : ℝ) (q : Term S) : Term S :=
  ⟨q.coeff, τ + q.wait, q.list, q.last⟩

/-- One more function at the beginning, with a minus sign. -/
def prepend (Φ : (S → ℝ) → ℝ) (τ : ℝ) (q : Term S) : Term S :=
  ⟨-q.coeff, 0, (Φ, τ + q.wait) :: q.list, q.last⟩

variable [Fintype S]

/-- All functions of the term are increasing test functions. -/
structure Good (q : Term S) : Prop where
  wait : 0 ≤ q.wait
  list : ∀ p ∈ q.list, IsTest p.1 ∧ 0 < p.2
  last : IsTest q.last

variable {I : Type} [Fintype I] {R : Rings Front I} {a b ρ : ℝ}

lemma Good.inUnit {q : Term S} (hq : q.Good) (hR : R.Nonneg) (hρ : 0 ≤ ρ) (a b : ℝ)
    (site : S → ℤ) (s : ℝ) : Corner.InUnit (q.value a b R site ρ s) :=
  (chain_unit hR site hρ (isSoft_cutAt a b hq.last) (soft_cutList a b hq.list) (s + q.wait)).semi
    hR (mul_nonneg hq.wait (pow_nonneg hρ 3))

lemma value_zero (hR : R.Nonneg) (hρ : 0 ≤ ρ) {Ψ : (S → ℝ) → ℝ} (hΨ : IsTest Ψ)
    {l : List (((S → ℝ) → ℝ) × ℝ)} (hl : ∀ p ∈ l, IsTest p.1 ∧ 0 < p.2) (c : ℝ) (site : S → ℤ)
    (s : ℝ) : value ⟨c, 0, l, Ψ⟩ a b R site ρ s = chain R (onFronts site ρ s (cutList a b l))
      (atEnd site ρ s (cutList a b l) (cutAt a b Ψ)) := by
  change R.semi (0 * ρ ^ 3) (chain R (onFronts site ρ (s + 0) (cutList a b l))
    (atEnd site ρ (s + 0) (cutList a b l) (cutAt a b Ψ))) = _
  rw [zero_mul, add_zero]
  exact Rings.semi_zero
    (chain_unit hR site hρ (isSoft_cutAt a b hΨ) (soft_cutList a b hl) s).tame

lemma value_delay {q : Term S} (hq : q.Good) (hR : R.Nonneg) (hρ : 0 ≤ ρ) (site : S → ℤ)
    (s τ : ℝ) : R.semi (τ * ρ ^ 3) (q.value a b R site ρ (s + τ)) =
      (q.delay τ).value a b R site ρ s := by
  have u := chain_unit hR site hρ (isSoft_cutAt a b hq.last) (soft_cutList a b hq.list)
    (s + τ + q.wait)
  change R.semi (τ * ρ ^ 3) (R.semi (q.wait * ρ ^ 3) (chain R
      (onFronts site ρ (s + τ + q.wait) (cutList a b q.list))
      (atEnd site ρ (s + τ + q.wait) (cutList a b q.list) (cutAt a b q.last)))) =
    R.semi ((τ + q.wait) * ρ ^ 3) (chain R
      (onFronts site ρ (s + (τ + q.wait)) (cutList a b q.list))
      (atEnd site ρ (s + (τ + q.wait)) (cutList a b q.list) (cutAt a b q.last)))
  rw [← add_assoc s τ q.wait, add_mul τ q.wait (ρ ^ 3)]
  exact (Rings.semi_add u.tame _ _).symm

omit [Fintype S] in
lemma onFront_cut (hba : ¬ b < a) (site : S → ℤ) (s : ℝ) (Φ : (S → ℝ) → ℝ) (h : Front) :
    onFront site ρ s (cutAt a b Φ) h = 1 - onFront site ρ s Φ h :=
  if_neg hba

lemma value_prepend (hba : ¬ b < a) {q : Term S} (hq : q.Good) (hR : R.Nonneg) (hρ : 0 ≤ ρ)
    {Φ : (S → ℝ) → ℝ} (hΦ : IsTest Φ) {τ : ℝ} (hτ : 0 < τ) (site : S → ℤ) (s : ℝ) (h : Front) :
    (q.prepend Φ τ).value a b R site ρ s h =
      (1 - onFront site ρ s Φ h) * (q.delay τ).value a b R site ρ s h := by
  have h1 : ∀ p ∈ (Φ, τ + q.wait) :: q.list, IsTest p.1 ∧ 0 < p.2 :=
    List.forall_mem_cons.2 ⟨⟨hΦ, add_pos_of_pos_of_nonneg hτ hq.wait⟩, hq.list⟩
  refine (congrFun (value_zero (a := a) (b := b) hR hρ hq.last h1 (-q.coeff) site s) h).trans ?_
  change onFront site ρ s (cutAt a b Φ) h * (q.delay τ).value a b R site ρ s h = _
  rw [onFront_cut hba]

end Term

/-! ### Finite sums of terms -/

/-- The mean of a finite sum. -/
lemma semi_sum {S I : Type} [Fintype I] {R : Rings Front I} {J : List (Term S)}
    {v : Term S → Front → ℝ} (hv : ∀ q ∈ J, Corner.InUnit (v q)) (t c₀ : ℝ) :
    (∃ M, ∀ y, |c₀ + (J.map fun q ↦ q.coeff * v q y).sum| ≤ M) ∧
      ∀ h, R.semi t (fun y ↦ c₀ + (J.map fun q ↦ q.coeff * v q y).sum) h =
        c₀ + (J.map fun q ↦ q.coeff * R.semi t (v q) h).sum := by
  induction J with
  | nil =>
    refine ⟨⟨|c₀|, fun y ↦ le_of_eq ?_⟩, fun h ↦ ?_⟩
    · rw [List.map_nil, List.sum_nil, add_zero]
    · simp only [List.map_nil, List.sum_nil, add_zero]
      exact Rings.semi_const R t c₀ h
  | cons q J ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hv
    obtain ⟨⟨M, hM⟩, h3⟩ := ih h2
    have e : ∀ y, c₀ + ((q :: J).map fun q ↦ q.coeff * v q y).sum =
        c₀ + (J.map fun q ↦ q.coeff * v q y).sum - (0 + -q.coeff * v q y) := fun y ↦ by
      rw [List.map_cons, List.sum_cons]
      ring
    have hb : ∀ y, |v q y| ≤ 1 := fun y ↦ abs_le.2 ⟨by linarith [(h1 y).1], (h1 y).2⟩
    have t0 : R.Tame (v q) := Rings.tame_of_bounded hb
    have t1 : R.Tame fun y ↦ c₀ + (J.map fun q ↦ q.coeff * v q y).sum :=
      Rings.tame_of_bounded hM
    have t2 := t0.affine 0 (-q.coeff)
    refine ⟨⟨M + |q.coeff|, fun y ↦ ?_⟩, fun h ↦ ?_⟩
    · have i : |0 + -q.coeff * v q y| ≤ |q.coeff| := by
        rw [zero_add, abs_mul, abs_neg]
        exact mul_le_of_le_one_right (abs_nonneg _) (hb y)
      rw [e y]
      exact (Rings.abs_sub_le_add _ _).trans (add_le_add (hM y) i)
    · have i := semi_sub_semi t1 t2 t h
      rw [h3 h, Rings.semi_affine t0 0 (-q.coeff) t h] at i
      refine (congrArg (fun f ↦ R.semi t f h) (funext e)).trans (i.symm.trans ?_)
      rw [List.map_cons, List.sum_cons]
      ring

/-! ### The expansion -/

section Expand

variable {S : Type} [Fintype S]

omit [Fintype S] in
lemma cutList_of_lt {a b : ℝ} (h : b < a) (l : List (((S → ℝ) → ℝ) × ℝ)) : cutList a b l = l := by
  have e : (fun p : ((S → ℝ) → ℝ) × ℝ ↦ (cutAt a b p.1, p.2)) = id :=
    funext fun p ↦ Prod.ext (cutAt_of_lt h p.1) rfl
  rw [cutList, e, List.map_id]

/-- **The expansion** of the means along a list. -/
theorem expand (a b : ℝ) {Ψ : (S → ℝ) → ℝ} (hΨ : IsTest Ψ) {l : List (((S → ℝ) → ℝ) × ℝ)}
    (hl : ∀ p ∈ l, IsTest p.1 ∧ 0 < p.2) :
    ∃ (c₀ : ℝ) (J : List (Term S)), (∀ q ∈ J, q.Good) ∧
      ∀ ⦃I : Type⦄ [Fintype I] (R : Rings Front I), R.Nonneg → ∀ (site : S → ℤ) (ρ : ℝ), 0 ≤ ρ →
        ∀ (s : ℝ) (h : Front), chain R (onFronts site ρ s l) (atEnd site ρ s l Ψ) h =
          c₀ + (J.map fun q ↦ q.coeff * q.value a b R site ρ s h).sum := by
  by_cases hba : b < a
  · refine ⟨0, [⟨1, 0, l, Ψ⟩], fun q hq ↦ ?_, fun I _ R hR site ρ hρ s h ↦ ?_⟩
    · rw [List.mem_singleton.1 hq]
      exact ⟨le_rfl, hl, hΨ⟩
    · have e := congrFun (Term.value_zero (a := a) (b := b) hR hρ hΨ hl 1 site s) h
      rw [cutList_of_lt hba, cutAt_of_lt hba] at e
      rw [← e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring
  induction l with
  | nil =>
    refine ⟨1, [⟨-1, 0, [], Ψ⟩], fun q hq ↦ ?_, fun I _ R hR site ρ hρ s h ↦ ?_⟩
    · rw [List.mem_singleton.1 hq]
      exact ⟨le_rfl, hl, hΨ⟩
    · have e : Term.value ⟨-1, 0, [], Ψ⟩ a b R site ρ s h = 1 - onFront site ρ s Ψ h :=
        (congrFun (Term.value_zero (a := a) (b := b) hR hρ hΨ hl (-1) site s) h).trans
          (Term.onFront_cut hba site s Ψ h)
      rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e]
      change onFront site ρ s Ψ h = 1 + (-1 * (1 - onFront site ρ s Ψ h) + 0)
      ring
  | cons p l ih =>
    obtain ⟨Φ, τ⟩ := p
    obtain ⟨⟨h1, h2⟩, h3⟩ := List.forall_mem_cons.1 hl
    have hτ : 0 < τ := h2
    have hΦ : IsTest Φ := h1
    obtain ⟨c₀, J, hJ, e⟩ := ih h3
    refine ⟨c₀, J.map (Term.delay τ) ++ (⟨-c₀, 0, [], Φ⟩ :: J.map (Term.prepend Φ τ)),
      fun q hq ↦ ?_, fun I _ R hR site ρ hρ s h ↦ ?_⟩
    · rw [List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
        exact ⟨add_nonneg hτ.le (hJ r hr).wait, (hJ r hr).list, (hJ r hr).last⟩
      · exact ⟨le_rfl, fun p hp ↦ absurd hp List.not_mem_nil, hΦ⟩
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
        exact ⟨le_rfl, List.forall_mem_cons.2
          ⟨⟨hΦ, add_pos_of_pos_of_nonneg hτ (hJ r hr).wait⟩, (hJ r hr).list⟩, (hJ r hr).last⟩
    · obtain ⟨P, hP⟩ : ∃ P, P = onFront site ρ s Φ h := ⟨_, rfl⟩
      have e1 : chain R (onFronts site ρ (s + τ) l) (atEnd site ρ (s + τ) l Ψ) =
          fun y ↦ c₀ + (J.map fun q ↦ q.coeff * q.value a b R site ρ (s + τ) y).sum :=
        funext fun y ↦ e R hR site ρ hρ (s + τ) y
      have e2 : R.semi (τ * ρ ^ 3)
          (fun y ↦ c₀ + (J.map fun q ↦ q.coeff * q.value a b R site ρ (s + τ) y).sum) h =
          c₀ + (J.map fun q ↦
            q.coeff * R.semi (τ * ρ ^ 3) (q.value a b R site ρ (s + τ)) h).sum :=
        (semi_sum (R := R) (v := fun q ↦ q.value a b R site ρ (s + τ))
          (fun q hq ↦ (hJ q hq).inUnit hR hρ a b site (s + τ)) (τ * ρ ^ 3) c₀).2 h
      have e3 : (J.map fun q ↦ q.coeff * R.semi (τ * ρ ^ 3) (q.value a b R site ρ (s + τ)) h) =
          J.map fun q ↦ q.coeff * (q.delay τ).value a b R site ρ s h :=
        List.map_congr_left fun q hq ↦ by rw [Term.value_delay (hJ q hq) hR hρ site s τ]
      have e4 : ((J.map (Term.prepend Φ τ)).map fun q ↦ q.coeff * q.value a b R site ρ s h).sum =
          -(1 - P) * (J.map fun q ↦ q.coeff * (q.delay τ).value a b R site ρ s h).sum := by
        rw [← List.sum_map_mul_left, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun q hq ↦ ?_)
        change -q.coeff * (q.prepend Φ τ).value a b R site ρ s h =
          -(1 - P) * (q.coeff * (q.delay τ).value a b R site ρ s h)
        rw [Term.value_prepend hba (hJ q hq) hR hρ hΦ hτ site s h, hP]
        ring
      have e5 : ((J.map (Term.delay τ)).map fun q ↦ q.coeff * q.value a b R site ρ s h).sum =
          (J.map fun q ↦ q.coeff * (q.delay τ).value a b R site ρ s h).sum := by
        rw [List.map_map]
        rfl
      have e6 : Term.value ⟨-c₀, 0, [], Φ⟩ a b R site ρ s h = 1 - P := by
        rw [hP]
        exact (congrFun (Term.value_zero (a := a) (b := b) hR hρ hΦ
          (fun p hp ↦ absurd hp List.not_mem_nil) (-c₀) site s) h).trans
            (Term.onFront_cut hba site s Φ h)
      rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, e5, e4, e6]
      change onFront site ρ s Φ h * R.semi (τ * ρ ^ 3)
        (chain R (onFronts site ρ (s + τ) l) (atEnd site ρ (s + τ) l Ψ)) h =
          c₀ + (_ + (-c₀ * (1 - P) + _))
      rw [e1, e2, e3, ← hP]
      ring

/-- **The expansion after a first interval of time**, for the growth rules in boxes. -/
theorem expand_after (a b : ℝ) {Ψ : (S → ℝ) → ℝ} (hΨ : IsTest Ψ)
    {l : List (((S → ℝ) → ℝ) × ℝ)} (hl : ∀ p ∈ l, IsTest p.1 ∧ 0 < p.2) :
    ∃ (c₀ : ℝ) (J : List (Term S)), (∀ q ∈ J, q.Good) ∧
      ∀ (N m : ℕ) (a' b' c k : ℝ) (y : S → ℝ) (ρ τ : ℝ), 0 ≤ c → 0 ≤ k → 0 ≤ ρ → ∀ h : Front,
        after N m a' b' c k y ρ 0 τ l Ψ h = c₀ + (J.map fun q ↦ q.coeff * after N m a' b' c k y ρ 0
          (τ + q.wait) (cutList a b q.list) (cutAt a b q.last) h).sum := by
  obtain ⟨c₀, J, hJ, e⟩ := expand a b hΨ hl
  refine ⟨c₀, J, hJ, fun N m a' b' c k y ρ τ hc hk hρ h ↦ ?_⟩
  have hR : (grow N m a' b' c k).Nonneg := nonneg_grow hc hk
  have e1 : chain (grow N m a' b' c k) (onFronts (place y ρ) ρ (0 + τ) l)
      (atEnd (place y ρ) ρ (0 + τ) l Ψ) = fun x ↦ c₀ + (J.map fun q ↦
        q.coeff * q.value a b (grow N m a' b' c k) (place y ρ) ρ (0 + τ) x).sum :=
    funext fun x ↦ e _ hR (place y ρ) ρ hρ (0 + τ) x
  have e2 := (semi_sum (R := grow N m a' b' c k)
    (v := fun q ↦ q.value a b (grow N m a' b' c k) (place y ρ) ρ (0 + τ))
    (fun q hq ↦ (hJ q hq).inUnit hR hρ a b (place y ρ) (0 + τ)) (τ * ρ ^ 3) c₀).2 h
  rw [after, e1]
  refine e2.trans (congrArg (fun L : List ℝ ↦ c₀ + L.sum) (List.map_congr_left fun q hq ↦ ?_))
  exact congrArg (fun F : Front → ℝ ↦ q.coeff * F h)
    (Term.value_delay (hJ q hq) hR hρ (place y ρ) 0 τ)

end Expand

end FiniteRangeExclusion.Growth.Law
