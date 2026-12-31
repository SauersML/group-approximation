/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Bypass
public import ProximityRoutesKPZ.Tiles

/-!
# Closed cells, and walks cut into steps within one cell
-/

@[expose] public section

set_option autoImplicit false

open Set Metric
open ProximityRoutesKPZ.Good ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Law

namespace ProximityRoutesKPZ
namespace Cut

/-- The closed unit cell. -/
def csq (q : ℤ × ℤ) : Set ℂ :=
  {z | (q.1 : ℝ) ≤ z.re ∧ z.re ≤ q.1 + 1 ∧ (q.2 : ℝ) ≤ z.im ∧ z.im ≤ q.2 + 1}

lemma isClosed_csq (q : ℤ × ℤ) : IsClosed (csq q) :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const)))

lemma dist_le_of_csq {q : ℤ × ℤ} {z : ℂ} (hz : z ∈ csq q) : dist z (xc q) ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have a : (z.re - (q.1 + 1 / 2)) ^ 2 ≤ 1 / 4 := by nlinarith
  have b : (z.im - (q.2 + 1 / 2)) ^ 2 ≤ 1 / 4 := by nlinarith
  have h : dist z (xc q) ^ 2 ≤ 1 := by
    rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im]
    change (z.re - (q.1 + 1 / 2)) * (z.re - (q.1 + 1 / 2))
      + (z.im - (q.2 + 1 / 2)) * (z.im - (q.2 + 1 / 2)) ≤ 1
    nlinarith
  nlinarith [dist_nonneg (x := z) (y := xc q)]

lemma tile_subset_csq (q : ℤ × ℤ) : tile q ⊆ csq q := by
  rintro z rfl
  exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le, Int.floor_le _, (Int.lt_floor_add_one _).le⟩

/-- Two points in one closed cell of the strip of width `N`. -/
def Fine (N : ℕ) (a b : ℂ) : Prop :=
  ∃ q : ℤ × ℤ, 0 ≤ q.1 ∧ q.1 < N ∧ a ∈ csq q ∧ b ∈ csq q

/-- The number of integers strictly between two numbers. -/
noncomputable def betw (x y : ℝ) : ℕ := (Finset.Ioo ⌊min x y⌋ ⌈max x y⌉).card

lemma mem_betw {x y : ℝ} {k : ℤ} :
    k ∈ Finset.Ioo ⌊min x y⌋ ⌈max x y⌉ ↔ min x y < k ∧ (k : ℝ) < max x y := by
  rw [Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil]

lemma betw_le {x y x' y' : ℝ} (h1 : min x y ≤ min x' y') (h2 : max x' y' ≤ max x y) :
    betw x' y' ≤ betw x y := by
  refine Finset.card_le_card fun k hk => ?_
  rw [mem_betw] at hk ⊢
  exact ⟨h1.trans_lt hk.1, hk.2.trans_le h2⟩

lemma betw_lt {x y x' y' : ℝ} (h1 : min x y ≤ min x' y') (h2 : max x' y' ≤ max x y) {k : ℤ}
    (hk : min x y < k ∧ (k : ℝ) < max x y) (nk : ¬ (min x' y' < k ∧ (k : ℝ) < max x' y')) :
    betw x' y' < betw x y := by
  refine Finset.card_lt_card ⟨fun m hm => ?_, fun sub => ?_⟩
  · rw [mem_betw] at hm ⊢
    exact ⟨h1.trans_lt hm.1, hm.2.trans_le h2⟩
  · exact nk (mem_betw.1 (sub (mem_betw.2 hk)))

lemma between_of_cases {x y z : ℝ} (h : (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x)) :
    min x y ≤ min x z ∧ max x z ≤ max x y ∧ min x y ≤ min z y ∧ max z y ≤ max x y := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have xy := h1.trans h2
    rw [min_eq_left xy, max_eq_right xy, min_eq_left h1, max_eq_right h1, min_eq_left h2,
      max_eq_right h2]
    exact ⟨le_rfl, h2, h1, le_rfl⟩
  · have yx := h1.trans h2
    rw [min_eq_right yx, max_eq_left yx, min_eq_right h2, max_eq_left h2, min_eq_right h1,
      max_eq_left h1]
    exact ⟨h1, le_rfl, le_rfl, h2⟩

lemma segment_re_im {a b r : ℂ} (hr : r ∈ segment ℝ a b) :
    ((a.re ≤ r.re ∧ r.re ≤ b.re) ∨ (b.re ≤ r.re ∧ r.re ≤ a.re)) ∧
      ((a.im ≤ r.im ∧ r.im ≤ b.im) ∨ (b.im ≤ r.im ∧ r.im ≤ a.im)) := by
  have key : ∀ f : ℂ →ₗ[ℝ] ℝ, (f a ≤ f r ∧ f r ≤ f b) ∨ (f b ≤ f r ∧ f r ≤ f a) := by
    intro f
    have m : f r ∈ segment ℝ (f a) (f b) := by
      have := mem_image_of_mem f.toAffineMap hr
      rw [image_segment] at this
      exact this
    rw [segment_eq_uIcc, mem_uIcc] at m
    exact m
  exact ⟨key Complex.reLm, key Complex.imLm⟩

/-- A segment which crosses an integer in one of the two directions. -/
lemma exists_cross' {a b : ℂ} (f : ℂ →ₗ[ℝ] ℝ) (hf : Continuous f) {t : ℝ}
    (h : min (f a) (f b) ≤ t ∧ t ≤ max (f a) (f b)) : ∃ r ∈ segment ℝ a b, f r = t := by
  have m : t ∈ segment ℝ (f a) (f b) := by
    rw [segment_eq_uIcc]
    exact h
  have e := image_segment ℝ f.toAffineMap a b
  have m' : t ∈ f.toAffineMap '' segment ℝ a b := by
    rw [e]
    exact m
  exact m'

variable {M : Map} {N : ℕ}

/-- **A step can be cut into steps each of which lies in one cell.** -/
lemma refine_step (h : Valid M) (hN : 0 < N) (hn : M.n = N) (a b : ℂ) (s : Step M a b) :
    ∃ l, Walk M a b l ∧ cost M l ≤ stepCost M a b ∧ l.IsChain (Fine N) := by
  induction hm : betw a.re b.re + betw a.im b.im using Nat.strong_induction_on generalizing a b with
  | _ m ih =>
  have split : ∀ r ∈ segment ℝ a b, betw a.re r.re + betw a.im r.im < m →
      betw r.re b.re + betw r.im b.im < m →
      ∃ l, Walk M a b l ∧ cost M l ≤ stepCost M a b ∧ l.IsChain (Fine N) := by
    intro r hr h1 h2
    obtain ⟨s1, s2, c⟩ := Step.cut h s hr
    obtain ⟨l1, w1, c1, f1⟩ := ih _ h1 a r s1 rfl
    obtain ⟨l2, w2, c2, f2⟩ := ih _ h2 r b s2 rfl
    obtain ⟨w, ce⟩ := w1.trans w2
    refine ⟨_, w, by rw [ce]; linarith, ?_⟩
    obtain ⟨t, rfl⟩ : ∃ t, l2 = r :: t := by
      rcases l2 with _ | ⟨x, t⟩
      · exact absurd w2.head (by simp)
      · have := w2.head
        simp only [List.head?_cons, Option.some.injEq] at this
        exact ⟨t, by rw [this]⟩
    have c2' := List.isChain_cons.1 f2
    refine List.isChain_append.2 ⟨f1, c2'.2, fun x hx y hy => ?_⟩
    rw [w1.last] at hx
    cases hx
    exact c2'.1 y hy
  by_cases hre : ∃ k : ℤ, min a.re b.re < k ∧ (k : ℝ) < max a.re b.re
  · obtain ⟨k, hk⟩ := hre
    obtain ⟨r, hr, e⟩ := exists_cross' (a := a) (b := b) Complex.reLm Complex.continuous_re
      (t := k) ⟨hk.1.le, hk.2.le⟩
    change r.re = k at e
    obtain ⟨re, im⟩ := segment_re_im hr
    obtain ⟨r1, r2, r3, r4⟩ := between_of_cases re
    obtain ⟨i1, i2, i3, i4⟩ := between_of_cases im
    have nk : ∀ x : ℝ, ¬ (min x (k : ℝ) < k ∧ (k : ℝ) < max x k) := by
      intro x ⟨u, v⟩
      rcases le_total x k with c | c
      · rw [max_eq_right c] at v
        exact lt_irrefl _ v
      · rw [min_eq_right c] at u
        exact lt_irrefl _ u
    refine split r hr ?_ ?_
    · have h1 : betw a.re r.re < betw a.re b.re := betw_lt r1 r2 hk (e ▸ nk a.re)
      have h2 := betw_le i1 i2
      omega
    · have h1 : betw r.re b.re < betw a.re b.re :=
        betw_lt r3 r4 hk (by rw [e, min_comm, max_comm]; exact nk b.re)
      have h2 := betw_le i3 i4
      omega
  by_cases him : ∃ k : ℤ, min a.im b.im < k ∧ (k : ℝ) < max a.im b.im
  · obtain ⟨k, hk⟩ := him
    obtain ⟨r, hr, e⟩ := exists_cross' (a := a) (b := b) Complex.imLm Complex.continuous_im
      (t := k) ⟨hk.1.le, hk.2.le⟩
    change r.im = k at e
    obtain ⟨re, im⟩ := segment_re_im hr
    obtain ⟨r1, r2, r3, r4⟩ := between_of_cases re
    obtain ⟨i1, i2, i3, i4⟩ := between_of_cases im
    have nk : ∀ x : ℝ, ¬ (min x (k : ℝ) < k ∧ (k : ℝ) < max x k) := by
      intro x ⟨u, v⟩
      rcases le_total x k with c | c
      · rw [max_eq_right c] at v
        exact lt_irrefl _ v
      · rw [min_eq_right c] at u
        exact lt_irrefl _ u
    refine split r hr ?_ ?_
    · have h1 : betw a.im r.im < betw a.im b.im := betw_lt i1 i2 hk (e ▸ nk a.im)
      have h2 := betw_le r1 r2
      omega
    · have h1 : betw r.im b.im < betw a.im b.im :=
        betw_lt i3 i4 hk (by rw [e, min_comm, max_comm]; exact nk b.im)
      have h2 := betw_le r3 r4
      omega
  -- no integer in between: both points are in one cell
  refine ⟨[a, b], walk_step s, by simp [cost], List.isChain_pair.2 ?_⟩
  have one : ∀ x y : ℝ, (¬ ∃ k : ℤ, min x y < k ∧ (k : ℝ) < max x y) → ∀ i : ℤ,
      (i : ℝ) ≤ min x y → min x y < i + 1 → max x y ≤ i + 1 := by
    intro x y no i h1 h2
    by_contra c
    exact no ⟨i + 1, by push_cast; exact h2, by push_cast; exact not_le.1 c⟩
  have im := one a.im b.im him _ (Int.floor_le _) (Int.lt_floor_add_one _)
  have re0 : 0 ≤ min a.re b.re := le_min s.1.1 s.2.1.1
  have reN : max a.re b.re ≤ N := hn ▸ max_le s.1.2 s.2.1.2
  have col : ∃ i : ℤ, 0 ≤ i ∧ i < N ∧ (i : ℝ) ≤ min a.re b.re ∧ max a.re b.re ≤ i + 1 := by
    rcases lt_or_ge ⌊min a.re b.re⌋ (N : ℤ) with c | c
    · exact ⟨_, Int.floor_nonneg.2 re0, c, Int.floor_le _,
        one a.re b.re hre _ (Int.floor_le _) (Int.lt_floor_add_one _)⟩
    · have hN' : (N : ℝ) ≤ min a.re b.re := by
        have h1 := Int.floor_le (min a.re b.re)
        have h2 : ((N : ℤ) : ℝ) ≤ (⌊min a.re b.re⌋ : ℝ) := by exact_mod_cast c
        push_cast at h2
        linarith
      have e : (((N : ℤ) - 1 : ℤ) : ℝ) = (N : ℝ) - 1 := by push_cast; ring
      refine ⟨(N : ℤ) - 1, by omega, by omega, ?_, ?_⟩
      · rw [e]
        linarith
      · rw [e]
        linarith
  obtain ⟨i, i0, iN, l, u⟩ := col
  have j1 := Int.floor_le (min a.im b.im)
  exact ⟨(i, ⌊min a.im b.im⌋), i0, iN,
    ⟨l.trans (min_le_left _ _), (le_max_left _ _).trans u, j1.trans (min_le_left _ _),
      (le_max_left _ _).trans im⟩,
    ⟨l.trans (min_le_right _ _), (le_max_right _ _).trans u, j1.trans (min_le_right _ _),
      (le_max_right _ _).trans im⟩⟩

/-- **Every walk can be made to have its steps within cells.** -/
lemma refine_walk (h : Valid M) (hN : 0 < N) (hn : M.n = N) : ∀ (l : List ℂ) (x y : ℂ),
    Walk M x y l → ∃ l', Walk M x y l' ∧ cost M l' ≤ cost M l ∧ l'.IsChain (Fine N)
  | [], x, _, w => absurd w.head (by simp)
  | [a], x, y, w => ⟨[a], w, le_rfl, List.isChain_singleton _⟩
  | a :: b :: r, x, y, w => by
    have hx := w.head
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    have c := List.isChain_cons_cons.1 w.chain
    have wr : Walk M b y (b :: r) := ⟨c.2, rfl, by simpa using w.last⟩
    obtain ⟨l1, w1, c1, f1⟩ := refine_step h hN hn a b c.1
    obtain ⟨l2, w2, c2, f2⟩ := refine_walk h hN hn (b :: r) b y wr
    obtain ⟨w', ce⟩ := w1.trans w2
    refine ⟨_, w', by rw [ce]; simp only [cost]; exact add_le_add c1 c2, ?_⟩
    obtain ⟨t, rfl⟩ : ∃ t, l2 = b :: t := by
      rcases l2 with _ | ⟨x, t⟩
      · exact absurd w2.head (by simp)
      · have := w2.head
        simp only [List.head?_cons, Option.some.injEq] at this
        exact ⟨t, by rw [this]⟩
    have c2' := List.isChain_cons.1 f2
    refine List.isChain_append.2 ⟨f1, c2'.2, fun x hx y hy => ?_⟩
    rw [w1.last] at hx
    cases hx
    exact c2'.1 y hy

end Cut
end ProximityRoutesKPZ
