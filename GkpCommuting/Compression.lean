/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GkpCommuting.Components
public import GkpCommuting.Improve
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Compression

Let `h` and `k` be two families as in `GkpCommuting/Components.lean`, and let `t 0, …, t (s-1)`
generate the same group as `k`. Suppose that `t j` conjugates every `h i` into the group `Γ` generated
by the family `h`. The main theorem, `Invariant.compress`, says that a labelling which is invariant
under `Γ` is then also invariant under the possibly larger groups `(t j)⁻¹ Γ (t j)`.

The labelling `x ↦ Q (t j x)` is invariant under `Γ`, so it is a function of the component `Q x`:
`t j` maps almost all of a component into one component. So the size of the component of `x` almost
never drops under `t j`. Its logarithm is therefore constant on almost all of each component for the
family `k` (`Components.exists_almost_constant`), and hence it almost never rises either. Two different
components cannot be mapped into one component of about the same size.
-/

@[expose] public section

set_option autoImplicit false

namespace GkpCommuting

open Filter Topology
open scoped Finset commutatorElement

/-! ### Finite counting -/

section Finite

/-- A number with at most half of the values of `y` below it and at most half above it. -/
theorem exists_median {A : Type} (V : Finset A) (y : A → ℝ) :
    ∃ c : ℝ, (∀ T ⊆ V, (∀ a ∈ T, y a < c) → 2 * #T ≤ #V) ∧
      ∀ T ⊆ V, (∀ a ∈ T, c < y a) → 2 * #T ≤ #V := by
  classical
  rcases V.eq_empty_or_nonempty with rfl | hV
  · have h0 : ∀ T ⊆ (∅ : Finset A), 2 * #T ≤ #(∅ : Finset A) := by
      intro T hT
      have h := Finset.card_le_card hT
      rw [Finset.card_empty] at h ⊢
      omega
    exact ⟨0, fun T hT _ => h0 T hT, fun T hT _ => h0 T hT⟩
  · obtain ⟨W, hW⟩ : ∃ W : Finset A, ∀ v, v ∈ W ↔ v ∈ V ∧
        #V ≤ 2 * #(V.filter fun a => y a ≤ y v) :=
      ⟨V.filter fun v => #V ≤ 2 * #(V.filter fun a => y a ≤ y v), fun v => Finset.mem_filter⟩
    have hne : W.Nonempty := by
      obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image V y hV
      refine ⟨v, (hW v).mpr ⟨hv, ?_⟩⟩
      have h1 : #V ≤ #(V.filter fun a => y a ≤ y v) :=
        Finset.card_le_card fun a ha => Finset.mem_filter.mpr ⟨ha, hmax a ha⟩
      omega
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image W y hne
    refine ⟨y v, fun T hT h => ?_, fun T hT h => ?_⟩
    · rcases T.eq_empty_or_nonempty with rfl | hTne
      · rw [Finset.card_empty]
        omega
      · obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image T y hTne
        by_contra hcon
        have h1 : #T ≤ #(V.filter fun a => y a ≤ y u) :=
          Finset.card_le_card fun a ha => Finset.mem_filter.mpr ⟨hT ha, hmax a ha⟩
        have h2 : u ∈ W := (hW u).mpr ⟨hT hu, by omega⟩
        exact absurd (h u hu) (not_lt.mpr (hmin u h2))
    · have h1 := ((hW v).mp hv).2
      have h2 : Disjoint T (V.filter fun a => y a ≤ y v) :=
        Finset.disjoint_left.mpr fun a ha hb =>
          absurd (h a ha) (not_lt.mpr (Finset.mem_filter.mp hb).2)
      have h3 := Finset.card_le_card (Finset.union_subset hT (Finset.filter_subset
        (fun a => y a ≤ y v) V))
      rw [Finset.card_union_of_disjoint h2] at h3
      omega

/-- The points whose class contains a share of more than `κ` of points of `U` number at most
`#U / κ`. -/
theorem card_markov {A : Type} [Fintype A] [DecidableEq A] (Q : A → A) (U : Finset A) (κ : ℝ) :
    κ * (#(Finset.univ.filter fun a => κ * (#(Finset.univ.filter fun b => Q b = Q a) : ℝ) <
      (#(U.filter fun b => Q b = Q a) : ℝ)) : ℝ) ≤ #U := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset A, T = Finset.univ.filter fun a =>
    κ * (#(Finset.univ.filter fun b => Q b = Q a) : ℝ) < (#(U.filter fun b => Q b = Q a) : ℝ) :=
    ⟨_, rfl⟩
  rw [← hT, card_eq_sum_fibers Q T, card_eq_sum_fibers Q U, Nat.cast_sum, Nat.cast_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rcases le_total κ 0 with hκ | hκ
  · exact (mul_nonpos_of_nonpos_of_nonneg hκ (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  rcases (T.filter fun a => Q a = l).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · rw [h, Finset.card_empty, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
    rw [hT] at h1
    have h3 := (Finset.mem_filter.mp h1).2
    rw [h2] at h3
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card fun b hb => ?_))
      hκ).trans h3.le
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2⟩

end Finite

section Compression

variable {A : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)] {G : Type} [Group G]
  {φ : ∀ n, G → Equiv.Perm (A n)}

omit [∀ n, DecidableEq (A n)] in
theorem Invariant.map {Λ Λ' : Type} {L : (Σ n, A n) → Λ} {g : G} (h : Invariant φ L g)
    (f : Λ → Λ') : Invariant φ (fun x => f (L x)) g := by
  show ∀ᶠ x in almost A, f (L (act φ g x)) = f (L x)
  filter_upwards [h] with x hx
  rw [hx]

/-! ### The size of a class -/

/-- The number of points with the same label as `x`. -/
def size (Q : ∀ n, A n → A n) (x : Σ n, A n) : ℕ :=
  #(Finset.univ.filter fun b => Q x.1 b = Q x.1 x.2)

theorem size_pos (Q : ∀ n, A n → A n) (x : Σ n, A n) : 0 < size Q x :=
  Finset.card_pos.mpr ⟨x.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

theorem size_congr (Q : ∀ n, A n → A n) {x y : Σ n, A n} (h : move Q x = move Q y) :
    size Q x = size Q y := by
  obtain ⟨n, a⟩ := x
  obtain ⟨k, b⟩ := y
  have h1 : n = k := congrArg Sigma.fst h
  subst h1
  have h2 : Q n a = Q n b := mk_injective n h
  show #(Finset.univ.filter fun c => Q n c = Q n a) = #(Finset.univ.filter fun c => Q n c = Q n b)
  rw [h2]

/-- A property that holds at almost all points holds on almost all of almost every class. -/
theorem almost_class [∀ n, Nonempty (A n)] (Q : ∀ n, A n → A n) {P : (Σ n, A n) → Prop}
    (hP : ∀ᶠ x in almost A, P x) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ x in almost A, ∀ T : Finset (A x.1), (∀ b ∈ T, Q x.1 b = Q x.1 x.2 ∧ ¬ P ⟨x.1, b⟩) →
      (#T : ℝ) ≤ κ * size Q x := by
  classical
  refine almost_of_card (c := 1) hκ hP fun n => ?_
  obtain ⟨U, hU⟩ : ∃ U : Finset (A n), ∀ b, b ∈ U ↔ ¬ P ⟨n, b⟩ :=
    ⟨Finset.univ.filter fun b => ¬ P ⟨n, b⟩, fun b =>
      ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩⟩⟩
  refine ⟨_, fun a ha => ?_, (card_markov (Q n) U κ).trans ?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
    by_contra hcon
    refine ha fun T hT => le_trans (Nat.cast_le.mpr (Finset.card_le_card fun b hb => ?_))
      (not_lt.mp hcon)
    exact Finset.mem_filter.mpr ⟨(hU b).mpr (hT b hb).2, (hT b hb).1⟩
  · rw [one_mul]
    exact card_le_badShare U fun b hb => (hU b).mp hb

/-- If `t` maps a class to a class at almost all points, then it maps most of the class of the
point `a` into the class of `t a`. -/
theorem exists_good (Q : ∀ n, A n → A n) {t : G} {r : (Σ n, A n) → Σ n, A n} {κ : ℝ} {n : ℕ}
    {a : A n} (h₁ : move Q (act φ t ⟨n, a⟩) = r (move Q ⟨n, a⟩))
    (h₂ : ∀ T : Finset (A n), (∀ b ∈ T, Q n b = Q n a ∧
      ¬ move Q (act φ t ⟨n, b⟩) = r (move Q ⟨n, b⟩)) → (#T : ℝ) ≤ κ * size Q ⟨n, a⟩) :
    ∃ W : Finset (A n), (1 - κ) * size Q ⟨n, a⟩ ≤ #W ∧
      ∀ b ∈ W, Q n b = Q n a ∧ Q n (φ n t b) = Q n (φ n t a) := by
  classical
  obtain ⟨V, hV⟩ : ∃ V : Finset (A n), V = Finset.univ.filter fun b => Q n b = Q n a := ⟨_, rfl⟩
  have hsize : size Q ⟨n, a⟩ = #V := by
    rw [hV]
    rfl
  refine ⟨V.filter fun b => move Q (act φ t ⟨n, b⟩) = r (move Q ⟨n, b⟩), ?_, fun b hb => ?_⟩
  · have h3 := Finset.card_filter_add_card_filter_not (s := V)
      fun b => move Q (act φ t ⟨n, b⟩) = r (move Q ⟨n, b⟩)
    have h4 := h₂ (V.filter fun b => ¬ move Q (act φ t ⟨n, b⟩) = r (move Q ⟨n, b⟩)) fun b hb => by
      obtain ⟨h5, h6⟩ := Finset.mem_filter.mp hb
      rw [hV] at h5
      exact ⟨(Finset.mem_filter.mp h5).2, h6⟩
    rw [hsize] at h4 ⊢
    have h5 : (#V : ℝ) = #(V.filter fun b => move Q (act φ t ⟨n, b⟩) = r (move Q ⟨n, b⟩)) +
        #(V.filter fun b => ¬ move Q (act φ t ⟨n, b⟩) = r (move Q ⟨n, b⟩)) := by
      rw [← Nat.cast_add]
      exact congrArg Nat.cast h3.symm
    linarith
  · obtain ⟨h5, h6⟩ := Finset.mem_filter.mp hb
    rw [hV] at h5
    have h7 : Q n b = Q n a := (Finset.mem_filter.mp h5).2
    have h8 : move Q (⟨n, b⟩ : Σ n, A n) = move Q ⟨n, a⟩ := congrArg (Sigma.mk n) h7
    rw [h8, ← h₁] at h6
    exact ⟨h7, mk_injective n h6⟩

theorem card_le_size (Q : ∀ n, A n → A n) {t : G} {n : ℕ} {a : A n} (W : Finset (A n))
    (h : ∀ b ∈ W, Q n (φ n t b) = Q n (φ n t a)) : #W ≤ size Q (act φ t ⟨n, a⟩) := by
  show #W ≤ #(Finset.univ.filter fun b => Q n b = Q n (φ n t a))
  exact Finset.card_le_card_of_injOn (φ n t)
    (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h b hb⟩) (φ n t).injective.injOn

/-- If `t` maps classes to classes at almost all points, then the size of the class almost never
drops under `t`. -/
theorem size_le_size_act [∀ n, Nonempty (A n)] (Q : ∀ n, A n → A n) {t : G}
    {r : (Σ n, A n) → Σ n, A n}
    (hr : ∀ᶠ x in almost A, move Q (act φ t x) = r (move Q x)) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ x in almost A, (1 - κ) * size Q x ≤ size Q (act φ t x) := by
  filter_upwards [hr, almost_class Q hr hκ] with x h1 h2
  obtain ⟨n, a⟩ := x
  obtain ⟨W, hW, hW'⟩ := exists_good Q h1 h2
  exact hW.trans (Nat.cast_le.mpr (card_le_size Q W fun b hb => (hW' b hb).2))

/-! ### Functions that almost never drop -/

/-- **A threshold.** If `y` almost never drops under the elements `t j`, then between `α` and `β`
there are thresholds `θ n` such that the set `y > θ` is invariant under all `t j`. -/
theorem exists_level [∀ n, Nonempty (A n)] {s : ℕ} (t : Fin s → G) {y : (Σ n, A n) → ℝ}
    (hy : ∀ j, ∀ κ : ℝ, 0 < κ → ∀ᶠ x in almost A, y x ≤ y (act φ (t j) x) + κ) {α β : ℝ}
    (hαβ : α < β) :
    ∃ θ : ℕ → ℝ, (∀ n, α < θ n ∧ θ n < β) ∧ ∀ j, Invariant φ (fun x => θ x.1 < y x) (t j) := by
  classical
  obtain ⟨l, hl⟩ : ∃ l : Fin s → (Σ n, A n) → ℝ,
      ∀ j x, l j x = min (max (y x - y (act φ (t j) x)) 0) (β - α) := ⟨_, fun _ _ => rfl⟩
  have hpos : 0 < β - α := sub_pos.mpr hαβ
  have hl0 : ∀ j x, 0 ≤ l j x := fun j x => by
    rw [hl]
    exact le_min (le_max_right _ _) hpos.le
  have hl1 : ∀ j x, l j x ≤ β - α := fun j x => by
    rw [hl]
    exact min_le_right _ _
  have hlt : ∀ j, Tendsto (fun n => (∑ a : A n, l j ⟨n, a⟩) / Fintype.card (A n)) atTop (𝓝 0) :=
    fun j => tendsto_average (hl0 j) (hl1 j) fun κ hκ => by
      filter_upwards [hy j κ hκ] with x hx
      rw [hl]
      exact (min_le_left _ _).trans (max_le (by linarith) hκ.le)
  have h1 : ∀ n, ∃ θ : ℝ, α < θ ∧ θ < β ∧
      (β - α) * ∑ q : A n × Fin s,
        (if y (act φ (t q.2) ⟨n, q.1⟩) ≤ θ ∧ θ < y ⟨n, q.1⟩ then (1 : ℝ) else 0) ≤
      ∑ q : A n × Fin s, l q.2 ⟨n, q.1⟩ := fun n => by
    refine exists_threshold hαβ (fun q : A n × Fin s => y (act φ (t q.2) ⟨n, q.1⟩))
      (fun q => y ⟨n, q.1⟩) (fun q => l q.2 ⟨n, q.1⟩) (fun q => hl0 _ _) fun q => ?_
    rcases le_total (y ⟨n, q.1⟩ - y (act φ (t q.2) ⟨n, q.1⟩)) (β - α) with h | h
    · refine Or.inl ?_
      rw [hl]
      exact le_min (le_max_left _ _) h
    · refine Or.inr (Or.inl ?_)
      rw [hl]
      exact le_min (h.trans (le_max_left _ _)) le_rfl
  choose θ h2 h3 h4 using h1
  refine ⟨θ, fun n => ⟨h2 n, h3 n⟩, fun j => ?_⟩
  have h5 : ∀ᶠ x in almost A, θ x.1 < y x → θ x.1 < y (act φ (t j) x) := by
    have h6 := (tendsto_finsetSum (Finset.univ : Finset (Fin s)) fun j _ => hlt j).const_mul
      (β - α)⁻¹
    rw [Finset.sum_const_zero, mul_zero] at h6
    refine almost_of_le h6 fun n => ?_
    refine (badShare_le (Finset.univ.filter fun a => y (act φ (t j) ⟨n, a⟩) ≤ θ n ∧
      θ n < y ⟨n, a⟩) fun a ha => ?_).trans ?_
    · rw [Classical.not_imp] at ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, not_lt.mp ha.2, ha.1⟩
    · show _ ≤ (β - α)⁻¹ * ∑ j, (∑ a : A n, l j ⟨n, a⟩) / Fintype.card (A n)
      rw [← Finset.sum_div, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [inv_mul_eq_div, le_div_iff₀' hpos]
      have h8 : (β - α) * ∑ j, ∑ a : A n,
          (if y (act φ (t j) ⟨n, a⟩) ≤ θ n ∧ θ n < y ⟨n, a⟩ then (1 : ℝ) else 0) ≤
          ∑ j, ∑ a : A n, l j ⟨n, a⟩ := by
        have h9 := h4 n
        rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right] at h9
        exact h9
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hpos.le) h8
      rw [← Finset.sum_boole]
      exact Finset.single_le_sum (f := fun j => ∑ a : A n,
          (if y (act φ (t j) ⟨n, a⟩) ≤ θ n ∧ θ n < y ⟨n, a⟩ then (1 : ℝ) else 0))
        (fun j _ => Finset.sum_nonneg fun a _ => ite_nonneg zero_le_one le_rfl)
        (Finset.mem_univ j)
  have h7 := almost_iff_of_imp (P := fun x => θ x.1 < y x) (fun n => φ n (t j)) h5
  show ∀ᶠ x in almost A, (θ x.1 < y (act φ (t j) x)) = (θ x.1 < y x)
  filter_upwards [h7] with x hx
  exact propext hx

/-- **A function that almost never drops is almost constant on the components.** Here the elements
`t j` generate the same group as the family `k`, and `y` is any real function that almost never drops
under the `t j`. -/
theorem Components.exists_almost_constant [∀ n, Nonempty (A n)] (hφ : AlmostAction φ) {m s : ℕ}
    {k : Fin m → G} (K : Components φ k) (t : Fin s → G)
    (htk : ∀ j, t j ∈ Subgroup.closure (Set.range k))
    (hkt : ∀ i, k i ∈ Subgroup.closure (Set.range t)) {y : (Σ n, A n) → ℝ}
    (hy : ∀ j, ∀ κ : ℝ, 0 < κ → ∀ᶠ x in almost A, y x ≤ y (act φ (t j) x) + κ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ c : (Σ n, A n) → ℝ, ∀ᶠ x in almost A, |y x - c (move K.Q x)| ≤ δ := by
  classical
  have hmed := fun q : Σ n, A n => exists_median
    (Finset.univ.filter fun a => K.Q q.1 a = q.2) fun a => y ⟨q.1, a⟩
  choose c hc₁ hc₂ using hmed
  refine ⟨c, ?_⟩
  have hK : ∀ j, Invariant φ (move K.Q) (t j) := fun j =>
    invariant_of_mem_closure hφ (by
      rintro _ ⟨i, rfl⟩
      exact K.invariant i) (htk j)
  obtain ⟨z, hz⟩ : ∃ z : (Σ n, A n) → ℝ, ∀ x, z x = y x - c (move K.Q x) := ⟨_, fun _ => rfl⟩
  have hzt : ∀ j, ∀ κ : ℝ, 0 < κ → ∀ᶠ x in almost A, z x ≤ z (act φ (t j) x) + κ := by
    intro j κ hκ
    filter_upwards [hy j κ hκ, hK j] with x h1 h2
    rw [hz, hz, h2]
    linarith
  have hgroup : ∀ {L : (Σ n, A n) → Prop}, (∀ j, Invariant φ L (t j)) → ∀ i, Invariant φ L (k i) :=
    fun hL i => invariant_of_mem_closure hφ (by
      rintro _ ⟨j, rfl⟩
      exact hL j) (hkt i)
  have hhalf : ∀ {u v : ℕ}, 2 * u ≤ v → (u : ℝ) ≤ 3 / 4 * v := by
    intro u v huv
    have h1 : (2 : ℝ) * u ≤ v := by exact_mod_cast huv
    have h2 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
    linarith
  -- the points where `y` is larger than the median by a definite amount
  obtain ⟨θ, hθ, hinv⟩ := exists_level t hzt hδ
  have hup : ∀ᶠ x in almost A, ¬ θ x.1 < z x := by
    refine K.negligible (hgroup hinv) fun n l T hT => hhalf (hc₂ ⟨n, l⟩ T
      (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a, (hT a ha).2⟩) fun a ha => ?_)
    have h1 : θ n < z ⟨n, a⟩ := (hT a ha).1
    have h2 : move K.Q ⟨n, a⟩ = ⟨n, l⟩ := congrArg (Sigma.mk n) (hT a ha).2
    rw [hz, h2] at h1
    linarith [(hθ n).1]
  -- the points where `y` is smaller than the median by a definite amount
  obtain ⟨θ', hθ', hinv'⟩ := exists_level t hzt (neg_lt_zero.mpr hδ)
  have hlow : ∀ᶠ x in almost A, ¬ ¬ θ' x.1 < z x := by
    refine K.negligible (hgroup fun j => (hinv' j).map Not) fun n l T hT => hhalf (hc₁ ⟨n, l⟩ T
      (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a, (hT a ha).2⟩) fun a ha => ?_)
    have h1 : z ⟨n, a⟩ ≤ θ' n := not_lt.mp (hT a ha).1
    have h2 : move K.Q ⟨n, a⟩ = ⟨n, l⟩ := congrArg (Sigma.mk n) (hT a ha).2
    rw [hz, h2] at h1
    linarith [(hθ' n).2]
  filter_upwards [hup, hlow] with x h1 h2
  have h3 := not_lt.mp h1
  have h4 := not_not.mp h2
  rw [hz] at h3 h4
  rw [abs_le]
  exact ⟨by linarith [(hθ' x.1).1], by linarith [(hθ x.1).2]⟩

/-! ### The compression theorem -/

variable {m l s : ℕ} {h : Fin m → G} {k : Fin l → G}

/-- The size of the class almost never rises by more than a quarter under the elements `t j`. -/
theorem size_act_le [∀ n, Nonempty (A n)] (hφ : AlmostAction φ) (K : Components φ k)
    (t : Fin s → G) (htk : ∀ j, t j ∈ Subgroup.closure (Set.range k))
    (hkt : ∀ i, k i ∈ Subgroup.closure (Set.range t)) (Q : ∀ n, A n → A n)
    (hQ : ∀ j, ∃ r : (Σ n, A n) → Σ n, A n,
      ∀ᶠ x in almost A, move Q (act φ (t j) x) = r (move Q x)) (j : Fin s) :
    ∀ᶠ x in almost A, (size Q (act φ (t j) x) : ℝ) ≤ 5 / 4 * size Q x := by
  have hpos : ∀ x : Σ n, A n, (0 : ℝ) < size Q x := fun x => Nat.cast_pos.mpr (size_pos Q x)
  have hlog : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have hy : ∀ j, ∀ κ : ℝ, 0 < κ → ∀ᶠ x in almost A,
      Real.log (size Q x) ≤ Real.log (size Q (act φ (t j) x)) + κ := by
    intro j κ hκ
    obtain ⟨r, hr⟩ := hQ j
    have h1 : 0 < 1 - Real.exp (-κ) :=
      sub_pos.mpr (Real.exp_lt_one (neg_lt_zero.mpr hκ))
    filter_upwards [size_le_size_act Q hr h1] with x hx
    rw [sub_sub_cancel] at hx
    have h2 := Real.log_le_log (mul_pos (Real.exp_pos _) (hpos x)) hx
    rw [Real.log_mul (Real.exp_pos _).ne' (hpos x).ne', Real.log_exp] at h2
    linarith
  obtain ⟨c, hc⟩ := K.exists_almost_constant hφ t htk hkt hy (half_pos hlog)
  have hK : Invariant φ (move K.Q) (t j) := invariant_of_mem_closure hφ (by
    rintro _ ⟨i, rfl⟩
    exact K.invariant i) (htk j)
  filter_upwards [hc, (tendsto_act φ (t j)).eventually hc, hK] with x h1 h2 h3
  rw [h3] at h2
  rw [abs_le] at h1 h2
  have h4 : Real.log (size Q (act φ (t j) x)) ≤ Real.log (5 / 4 * size Q x) := by
    rw [Real.log_mul (by norm_num) (hpos x).ne']
    linarith [h1.1, h2.2]
  exact (Real.log_le_log_iff (hpos _) (mul_pos (by norm_num) (hpos x))).mp h4

/-- **Compression.** Let `h` and `k` be families with components, let the elements `t j` generate the
same group as `k`, and let every `t j` conjugate every `h i` into the group generated by `h`. Then a
labelling that is invariant under the `h i` is invariant under every `g` that some `t j` conjugates
into the group generated by `h`. -/
theorem Invariant.compress [∀ n, Nonempty (A n)] (hφ : AlmostAction φ) (K : Components φ h)
    (K' : Components φ k) (t : Fin s → G) (htk : ∀ j, t j ∈ Subgroup.closure (Set.range k))
    (hkt : ∀ i, k i ∈ Subgroup.closure (Set.range t))
    (hth : ∀ j i, t j * h i * (t j)⁻¹ ∈ Subgroup.closure (Set.range h)) {Λ : Type} [Nonempty Λ]
    {L : (Σ n, A n) → Λ} (hL : ∀ i, Invariant φ L (h i)) (j : Fin s) {g : G}
    (hg : t j * g * (t j)⁻¹ ∈ Subgroup.closure (Set.range h)) : Invariant φ L g := by
  classical
  have hne : Nonempty (Σ n, A n) := ⟨⟨0, Classical.arbitrary _⟩⟩
  have hQ : ∀ g ∈ Subgroup.closure (Set.range h), Invariant φ (move K.Q) g := fun g hg =>
    invariant_of_mem_closure hφ (by
      rintro _ ⟨i, rfl⟩
      exact K.invariant i) hg
  have hdom : ∀ j, ∃ r : (Σ n, A n) → Σ n, A n,
      ∀ᶠ x in almost A, move K.Q (act φ (t j) x) = r (move K.Q x) := fun j =>
    K.dominate (fun x => move K.Q (act φ (t j) x)) fun i => (hQ _ (hth j i)).comp hφ
  obtain ⟨r, hr⟩ := hdom j
  have hgood := hr.and ((almost_class K.Q hr (by norm_num : (0 : ℝ) < 1 / 8)).and
    (size_act_le hφ K' t htk hkt K.Q hdom j))
  have hQg : Invariant φ (move K.Q) g := by
    show ∀ᶠ x in almost A, move K.Q (act φ g x) = move K.Q x
    filter_upwards [hgood, (tendsto_act φ g).eventually hgood, (hQ _ hg).comp hφ] with x h1 h2 h3
    obtain ⟨n, a⟩ := x
    obtain ⟨b, hb⟩ : ∃ b, b = φ n g a := ⟨_, rfl⟩
    have e : act φ g ⟨n, a⟩ = ⟨n, b⟩ := by
      rw [hb]
      rfl
    rw [e] at h2 h3 ⊢
    obtain ⟨W₁, hW₁, hW₁'⟩ := exists_good K.Q h1.1 h1.2.1
    obtain ⟨W₂, hW₂, hW₂'⟩ := exists_good K.Q h2.1 h2.2.1
    have h4 : K.Q n (φ n (t j) b) = K.Q n (φ n (t j) a) := mk_injective n h3
    have h5 : size K.Q (act φ (t j) ⟨n, b⟩) = size K.Q (act φ (t j) ⟨n, a⟩) := size_congr K.Q h3
    by_contra hcon
    have h6 : Disjoint W₁ W₂ := Finset.disjoint_left.mpr fun d hd₁ hd₂ =>
      hcon (congrArg (Sigma.mk n) ((hW₂' d hd₂).1.symm.trans (hW₁' d hd₁).1))
    have h7 : #(W₁ ∪ W₂) ≤ size K.Q (act φ (t j) ⟨n, a⟩) := card_le_size K.Q _ fun d hd => by
      rcases Finset.mem_union.mp hd with hd | hd
      · exact (hW₁' d hd).2
      · exact (hW₂' d hd).2.trans h4
    rw [Finset.card_union_of_disjoint h6] at h7
    have h8 : (#W₁ : ℝ) + #W₂ ≤ size K.Q (act φ (t j) ⟨n, a⟩) := by exact_mod_cast h7
    have h9 : (0 : ℝ) < size K.Q (⟨n, a⟩ : Σ n, A n) := Nat.cast_pos.mpr (size_pos _ _)
    have h10 : (0 : ℝ) < size K.Q (⟨n, b⟩ : Σ n, A n) := Nat.cast_pos.mpr (size_pos _ _)
    have h11 := h1.2.2
    have h12 := h2.2.2
    rw [h5] at h12
    linarith
  obtain ⟨r', hr'⟩ := K.dominate L hL
  show ∀ᶠ x in almost A, L (act φ g x) = L x
  filter_upwards [hr', (tendsto_act φ g).eventually hr', hQg] with x h1 h2 h3
  rw [h2, h3, ← h1]

end Compression

end GkpCommuting
