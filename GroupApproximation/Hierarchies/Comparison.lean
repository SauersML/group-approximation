import GroupApproximation.Hierarchies.Pullback

/-!
# Types of a point and of its shift

Let `θ` and `η` be inverse to each other up to null sets, and carry the hierarchy `pull a` to the
standard one at a certain speed, described by `a` and `u`.  For a sequence `w` let
`shift θ η w y = η (θ y + w)`.  This is the translation by `w`, seen through `θ`.

* `core a u θ η t₀` is the set of the points where the speed is right at all times `t ≥ t₀`.
* `same a u θ η t₀ w i` is the set of the points `y` such that `y` and its shift lie in the core and
  have the same type of level `i`.
* `measureReal_below_le`: the points of this set whose pointer is smaller than the pointer of the
  shift have measure at most `2 ^ (-i)`.  For such a point the type can be changed freely while the
  class of the shift, and so the type of the shift, stays the same.
* `measureReal_same_le`: so equal types of level `i` lead to equal types of level `i + 1`, up to a
  set of measure `2 * 2 ^ (-i)`.
-/

open Filter MeasureTheory Set

namespace NoRateForHierarchies

/-- The points where the speed is right at the time `t`. -/
def good (a u : ℕ → ℕ) (θ η : Cantor → Cantor) (t : ℕ) : Set Cantor :=
  {y | (∀ i, ptr a i y = t → ∀ c : Fin i → ZMod 2,
      standard (u t) (θ y) (θ (y + bump (start a i) c))) ∧
    ∀ c : Fin (u t) → ZMod 2, pull a (a (t + 1)) y (η (θ y + bump 0 c))}

/-- The points where the speed is right at all times `t ≥ t₀`. -/
def core (a u : ℕ → ℕ) (θ η : Cantor → Cantor) (t₀ : ℕ) : Set Cantor :=
  {y | ∀ t, t₀ ≤ t → y ∈ good a u θ η t}

/-- The translation by `w`, seen through `θ`. -/
def shift (θ η : Cantor → Cantor) (w y : Cantor) : Cantor := η (θ y + w)

/-- `y` and its shift lie in the core, and `θ` and `η` are inverse to each other at the two
points. -/
def both (a u : ℕ → ℕ) (θ η : Cantor → Cantor) (t₀ : ℕ) (w : Cantor) : Set Cantor :=
  {y | (y ∈ core a u θ η t₀ ∧ shift θ η w y ∈ core a u θ η t₀) ∧
    θ (shift θ η w y) = θ y + w ∧ η (θ y) = y}

/-- Moreover `y` and its shift have the same type of level `i`. -/
def same (a u : ℕ → ℕ) (θ η : Cantor → Cantor) (t₀ : ℕ) (w : Cantor) (i : ℕ) : Set Cantor :=
  {y | y ∈ both a u θ η t₀ w ∧ ty a i y = ty a i (shift θ η w y)}

/-- Moreover the pointer of `y` is smaller than the pointer of the shift. -/
def below (a u : ℕ → ℕ) (θ η : Cantor → Cantor) (t₀ : ℕ) (w : Cantor) (i : ℕ) : Set Cantor :=
  {y | y ∈ same a u θ η t₀ w i ∧ ptr a i y < ptr a i (shift θ η w y)}

variable {a u : ℕ → ℕ} {θ η : Cantor → Cantor} {t₀ : ℕ} {w : Cantor} {i : ℕ}

/-! ## Measurability -/

section Measurability

variable (hθ : Measurable θ) (hη : Measurable η)
include hθ hη

theorem measurableSet_good (t : ℕ) : MeasurableSet (good a u θ η t) := by
  have h1 : MeasurableSet {y : Cantor | ∀ i, ptr a i y = t → ∀ c : Fin i → ZMod 2,
      standard (u t) (θ y) (θ (y + bump (start a i) c))} := by
    rw [setOf_forall]
    refine .iInter fun i ↦ .imp (measurable_ptr a i (measurableSet_singleton t)) ?_
    rw [setOf_forall]
    exact .iInter fun c ↦ measurableSet_agree hθ
      (hθ.comp (measurePreserving_add (bump (start a i) c)).measurable) (u t)
  have h2 : MeasurableSet {y : Cantor | ∀ c : Fin (u t) → ZMod 2,
      pull a (a (t + 1)) y (η (θ y + bump 0 c))} := by
    rw [setOf_forall]
    exact .iInter fun c ↦ (measurable_id.prodMk
      (hη.comp ((measurePreserving_add (bump 0 c)).measurable.comp hθ)))
      (measurableSet_pull (a := a) (a (t + 1)))
  exact h1.inter h2

theorem measurableSet_core (t₀ : ℕ) : MeasurableSet (core a u θ η t₀) := by
  unfold core
  rw [setOf_forall]
  refine .iInter fun t ↦ ?_
  rw [setOf_forall]
  exact .iInter fun _ ↦ measurableSet_good hθ hη t

theorem measurable_shift (w : Cantor) : Measurable (shift θ η w) :=
  hη.comp ((measurePreserving_add w).measurable.comp hθ)

theorem measurableSet_both : MeasurableSet (both a u θ η t₀ w) :=
  ((measurableSet_core hθ hη t₀).inter
    (measurable_shift hθ hη w (measurableSet_core hθ hη t₀))).inter
    ((measurableSet_eq_seq (hθ.comp (measurable_shift hθ hη w))
      ((measurePreserving_add w).measurable.comp hθ)).inter
      (measurableSet_eq_seq (hη.comp hθ) measurable_id))

theorem measurableSet_same : MeasurableSet (same a u θ η t₀ w i) :=
  (measurableSet_both hθ hη).inter (measurableSet_eq_fun (measurable_ty a i)
    ((measurable_ty a i).comp (measurable_shift hθ hη w)))

theorem measurableSet_below : MeasurableSet (below a u θ η t₀ w i) :=
  (measurableSet_same hθ hη).inter (measurableSet_lt (measurable_ptr a i)
    ((measurable_ptr a i).comp (measurable_shift hθ hη w)))

end Measurability

/-! ## The shift is an involution -/

theorem shift_shift {y : Cantor} (hy : y ∈ both a u θ η t₀ w) :
    shift θ η w (shift θ η w y) = y := by
  obtain ⟨_, h1, h2⟩ := hy
  change η (θ (shift θ η w y) + w) = y
  rw [h1, add_assoc, add_self_eq, add_zero, h2]

theorem shift_mem_both {y : Cantor} (hy : y ∈ both a u θ η t₀ w) :
    shift θ η w y ∈ both a u θ η t₀ w := by
  have h0 := shift_shift hy
  obtain ⟨⟨h1, h2⟩, h3, _⟩ := hy
  refine ⟨⟨h2, ?_⟩, ?_, ?_⟩
  · rw [h0]
    exact h1
  · rw [h0, h3, add_assoc, add_self_eq, add_zero]
  · rw [h3]
    rfl

theorem shift_mem_below {y : Cantor} (hy : y ∈ same a u θ η t₀ w i)
    (h : ptr a i (shift θ η w y) < ptr a i y) : shift θ η w y ∈ below a u θ η t₀ w i := by
  have h0 := shift_shift hy.1
  refine ⟨⟨shift_mem_both hy.1, ?_⟩, ?_⟩
  · rw [h0]
    exact hy.2.symm
  · rw [h0]
    exact h

/-! ## One step -/

section Step

variable (ha : ∀ t, a t + t < a (t + 1))
include ha

/-- If the pointer of `y` is smaller than the pointer of the shift, and the same holds after a
change of the type of `y`, then there was no change. -/
theorem ty_eq_of_mem_below (hi : t₀ ≤ i) {y : Cantor} (c : Fin i → ZMod 2)
    (hy : y ∈ below a u θ η t₀ w i) (hy' : y + bump (start a i) c ∈ below a u θ η t₀ w i) :
    ty a i y = ty a i (y + bump (start a i) c) := by
  obtain ⟨⟨⟨⟨h1, h2⟩, h3, _⟩, h4⟩, h5⟩ := hy
  have h6 : ty a i (y + bump (start a i) c) =
      ty a i (shift θ η w (y + bump (start a i) c)) := hy'.1.2
  have h7 : i + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
  have h8 := le_ptr a i y
  have h9 : t₀ ≤ ptr a i y := by omega
  obtain ⟨e, he⟩ := exists_bump (standard_iff.1 ((h1 _ h9).1 i rfl c))
  have h10 := (h2 _ h9).2 e
  have h11 : η (θ (shift θ η w y) + bump 0 e) = shift θ η w (y + bump (start a i) c) := by
    unfold shift at h3 ⊢
    rw [h3, he, add_right_comm]
  rw [h11] at h10
  rw [h4, h6]
  exact ty_eq_of_psi_agree ha (pull_iff.1 h10).1 (pull_iff.1 h10).2 (Nat.succ_le_of_lt h5)

theorem measureReal_below_le (hθ : Measurable θ) (hη : Measurable η) (hi : t₀ ≤ i) :
    coin.real (below a u θ η t₀ w i) ≤ (1 / 2) ^ i := by
  refine measureReal_le_of_translates (start a i) (measurableSet_below hθ hη)
    fun x c c' h h' ↦ ?_
  have h1 : x + bump (start a i) c' = x + bump (start a i) c + bump (start a i) (c' - c) := by
    rw [add_assoc, bump_add_bump, add_sub_cancel]
  rw [h1] at h'
  have h2 := ty_eq_of_mem_below ha hi (c' - c) h h'
  rw [← h1] at h2
  exact eq_of_ty_add_bump h2

theorem measureReal_same_le (hθ : MeasurePreserving θ coin coin)
    (hη : MeasurePreserving η coin coin) (hi : t₀ ≤ i) :
    coin.real (same a u θ η t₀ w i) ≤
      coin.real (same a u θ η t₀ w (i + 1)) + 2 * (1 / 2) ^ i := by
  have h1 : same a u θ η t₀ w i ⊆ (same a u θ η t₀ w (i + 1) ∪ below a u θ η t₀ w i) ∪
      shift θ η w ⁻¹' below a u θ η t₀ w i := by
    intro y hy
    rcases lt_trichotomy (ptr a i y) (ptr a i (shift θ η w y)) with h | h | h
    · exact Or.inl (Or.inr ⟨hy, h⟩)
    · exact Or.inl (Or.inl ⟨hy.1, Nat.add_left_cancel h⟩)
    · exact Or.inr (shift_mem_below hy h)
  have hs : MeasurePreserving (shift θ η w) coin coin :=
    hη.comp ((measurePreserving_add w).comp hθ)
  have h2 := measureReal_below_le (u := u) (w := w) ha hθ.measurable hη.measurable hi
  have h3 := measureReal_preimage hs
    (measurableSet_below (a := a) (u := u) (t₀ := t₀) (w := w) (i := i)
      hθ.measurable hη.measurable)
  have h4 := measureReal_mono (μ := coin) h1
  have h5 := measureReal_union_le (μ := coin)
    (same a u θ η t₀ w (i + 1) ∪ below a u θ η t₀ w i) (shift θ η w ⁻¹' below a u θ η t₀ w i)
  have h6 := measureReal_union_le (μ := coin) (same a u θ η t₀ w (i + 1)) (below a u θ η t₀ w i)
  linarith

/-- All steps together. -/
theorem measureReal_same_le_add (hθ : MeasurePreserving θ coin coin)
    (hη : MeasurePreserving η coin coin) (hi : t₀ ≤ i) {j : ℕ} (hij : i ≤ j) :
    coin.real (same a u θ η t₀ w i) + 4 * (1 / 2) ^ j ≤
      coin.real (same a u θ η t₀ w j) + 4 * (1 / 2) ^ i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have h1 := measureReal_same_le (u := u) (w := w) ha hθ hη (hi.trans hij)
    have h2 : ((1 : ℝ) / 2) ^ (j + 1) = (1 / 2) ^ j / 2 := by ring
    rw [h2]
    linarith

end Step

end NoRateForHierarchies
