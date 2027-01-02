/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Starts.Corner

/-!
# Walks with a small drift are calm

On the scale `ρ` for heights and `ρ ^ 2` for steps, a walk whose slope is at most `Q / ρ` grows at
most linearly and has a modulus of continuity on every bounded interval, up to a small probability
that does not depend on `ρ` or on the number of steps (`exists_calm`).  This is the tightness of
the rescaled walks.  The proof uses only the two maximal inequalities `StaysBelow` and
`MovesLittle`: an interval is cut into windows, and the number of windows is a power of their
inverse length, while a large increment in one window has a probability that is exponentially small
in the inverse length.
-/

@[expose] public section


set_option autoImplicit false

open Filter Finset Topology

namespace FiniteRangeExclusion.Growth.Walk

/-! ### A window of a walk -/

/-- The indicators of two equivalent conditions are equal. -/
lemma ite_one_congr {P P' : Prop} {d : Decidable P} {d' : Decidable P'} (h : P ↔ P') :
    (if P then (1 : ℝ) else 0) = if P' then 1 else 0 := by
  by_cases p : P
  · rw [if_pos p, if_pos (h.1 p)]
  · rw [if_neg p, if_neg fun p' ↦ p (h.2 p')]

/-- The steps `a + 1, ..., a + n` of a walk are a walk. -/
theorem mean_window (q : ℝ) (N a n : ℕ) (G : List Bool → ℝ) :
    mean q N (fun l ↦ G ((l.drop a).take n)) = mean q (min n (N - a)) G := by
  rcases le_total N a with h | h
  · have e : ∀ l : List Bool, l.length = N → G ((l.drop a).take n) = G [] := by
      intro l hl
      rw [List.drop_eq_nil_of_le (hl.le.trans h), List.take_nil]
    have e0 : mean q 0 G = G [] := rfl
    rw [mean_congr e, mean_const, Nat.sub_eq_zero_of_le h, Nat.min_zero, e0]
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : ∀ l : List Bool, l.length = a →
        (mean q s fun l' ↦ G (((l ++ l').drop a).take n)) = mean q (min n s) G := by
      intro l hl
      have e1 : (mean q s fun l' ↦ G (((l ++ l').drop a).take n)) =
          mean q s fun l' ↦ G (l'.take n) :=
        mean_congr fun l' _ ↦ by rw [List.drop_left' hl]
      rw [e1]
      rcases le_total n s with h1 | h1
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h1
        have e2 : ∀ l₁ : List Bool, l₁.length = n →
            (mean q r fun l' ↦ G ((l₁ ++ l').take n)) = G l₁ := by
          intro l₁ hl₁
          have e3 : (mean q r fun l' ↦ G ((l₁ ++ l').take n)) = mean q r fun _ ↦ G l₁ :=
            mean_congr fun l' _ ↦ by rw [List.take_left' hl₁]
          rw [e3, mean_const]
        rw [min_eq_left h1]
        exact (mean_append q n r fun l' ↦ G (l'.take n)).trans (mean_congr e2)
      · rw [min_eq_right h1]
        exact mean_congr fun l' hl' ↦ by rw [List.take_of_length_le (hl'.le.trans h1)]
    rw [Nat.add_sub_cancel_left]
    refine (mean_append q a s fun l ↦ G ((l.drop a).take n)).trans ((mean_congr e).trans ?_)
    exact mean_const q a _

/-- A finite union. -/
theorem chance_exists_le {ι : Type*} (q : ℝ) (n : ℕ) (s : Finset ι) (A : ι → Set (List Bool)) :
    chance q n {l | ∃ i ∈ s, l ∈ A i} ≤ ∑ i ∈ s, chance q n (A i) := by
  classical
  have h : ∀ B : Set (List Bool), (∀ l ∈ B, ∃ i ∈ s, l ∈ A i) → ∀ l : List Bool,
      (if l ∈ B then (1 : ℝ) else 0) ≤ ∑ i ∈ s, if l ∈ A i then (1 : ℝ) else 0 := by
    intro B hB l
    have h0 : ∀ i ∈ s, (0 : ℝ) ≤ if l ∈ A i then (1 : ℝ) else 0 := fun i _ ↦ by
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    by_cases h1 : l ∈ B
    · obtain ⟨i, hi, h2⟩ := hB l h1
      have h3 := single_le_sum h0 hi
      rw [if_pos h2] at h3
      rw [if_pos h1]
      exact h3
    · rw [if_neg h1]
      exact sum_nonneg h0
  unfold chance
  rw [← mean_sum]
  exact mean_mono fun l _ ↦ h _ (fun l hl ↦ hl) l

/-- `MovesLittle` for a window of the walk. -/
theorem chance_window {Q q ρ γ : ℝ} (hρ : 0 < ρ) (hq : |q| ≤ Q) (hγ : 0 ≤ γ) (D : ℝ)
    (N a n : ℕ) :
    chance (q / ρ) N {l | ∃ x ≤ n, D * ρ ≤ |(rise ((l.drop a).take x) : ℝ)|} ≤
      2 * Real.exp (n * ((Q * γ + γ ^ 2 / 2) / ρ ^ 2) - γ * D) := by
  classical
  have hQ : 0 ≤ Q := (abs_nonneg q).trans hq
  have h0 : 0 ≤ (Q * γ + γ ^ 2 / 2) / ρ ^ 2 := by positivity
  obtain ⟨M, hM⟩ : ∃ M, M = min n (N - a) := ⟨_, rfl⟩
  have hMn : M ≤ n := by
    rw [hM]
    exact min_le_left _ _
  obtain ⟨B, hB⟩ : ∃ B : Set (List Bool), B = {l | ∃ x ≤ n, D * ρ ≤ |(rise (l.take x) : ℝ)|} :=
    ⟨_, rfl⟩
  have e1 : ∀ l : List Bool,
      (l ∈ {l : List Bool | ∃ x ≤ n, D * ρ ≤ |(rise ((l.drop a).take x) : ℝ)|}) ↔
        (l.drop a).take n ∈ B := by
    intro l
    rw [hB]
    refine exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
    rw [List.take_take, min_eq_left hx]
  have e2 : chance (q / ρ) N {l | ∃ x ≤ n, D * ρ ≤ |(rise ((l.drop a).take x) : ℝ)|} =
      chance (q / ρ) M B := by
    rw [hM]
    unfold chance
    refine Eq.trans ?_ (mean_window (q / ρ) N a n fun l ↦ if l ∈ B then 1 else 0)
    exact mean_congr fun l _ ↦ ite_one_congr (e1 l)
  have h1 : chance (q / ρ) M B ≤
      chance (q / ρ) M {l | ∃ x ≤ M, D * ρ ≤ |(rise (l.take x) : ℝ)|} := by
    rw [hB]
    refine chance_mono fun l hl h ↦ ?_
    obtain ⟨x, -, hx⟩ := h
    rcases le_total x M with h2 | h2
    · exact ⟨x, h2, hx⟩
    · refine ⟨M, le_rfl, ?_⟩
      rw [List.take_of_length_le (hl.le.trans h2)] at hx
      rwa [List.take_of_length_le hl.le]
  have h2 : (M : ℝ) ≤ n := by exact_mod_cast hMn
  have h3 := mul_le_mul_of_nonneg_right h2 h0
  rw [e2]
  refine (h1.trans (movesLittle Q q ρ D γ M hρ hq hγ)).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) two_pos.le

/-! ### Growth -/

theorem chance_grows {Q q ρ : ℝ} (hρ : 0 < ρ) (hq : |q| ≤ Q) (L : ℝ) (N : ℕ) :
    chance (q / ρ) N {l | ∃ x : ℕ, (Q + 1) * (x : ℕ) / ρ + L * ρ ≤ |(rise (l.take x) : ℝ)|} ≤
      2 * Real.exp (-L) := by
  classical
  have hQ : 0 ≤ Q := (abs_nonneg q).trans hq
  have h1 := staysBelow Q q ρ L N hρ hq
  have h2 := staysBelow Q (-q) ρ L N hρ (by rwa [abs_neg])
  have e1 : ∀ l : List Bool,
      (l.map not ∈ {l : List Bool | ∃ x ≤ N,
        (Q + 1) * (x : ℕ) / ρ + L * ρ ≤ (rise (l.take x) : ℝ)}) ↔
      l ∈ {l : List Bool | ∃ x ≤ N,
        (Q + 1) * (x : ℕ) / ρ + L * ρ ≤ -(rise (l.take x) : ℝ)} := by
    intro l
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    rw [← List.map_take, Starts.rise_flip, Int.cast_neg]
  have h3 : chance (-q / ρ) N {l | ∃ x ≤ N,
        (Q + 1) * (x : ℕ) / ρ + L * ρ ≤ (rise (l.take x) : ℝ)} =
      chance (q / ρ) N {l | ∃ x ≤ N,
        (Q + 1) * (x : ℕ) / ρ + L * ρ ≤ -(rise (l.take x) : ℝ)} := by
    unfold chance
    rw [neg_div]
    exact (Starts.mean_flip (q / ρ) N _).trans
      (mean_congr fun l _ ↦ ite_one_congr (e1 l))
  rw [h3] at h2
  have h4 : chance (q / ρ) N
      {l | ∃ x : ℕ, (Q + 1) * (x : ℕ) / ρ + L * ρ ≤ |(rise (l.take x) : ℝ)|} ≤
      chance (q / ρ) N
        {l | ∃ x ≤ N, (Q + 1) * (x : ℕ) / ρ + L * ρ ≤ |(rise (l.take x) : ℝ)|} := by
    refine chance_mono fun l hl h ↦ ?_
    obtain ⟨x, hx⟩ := h
    rcases le_total x N with h5 | h5
    · exact ⟨x, h5, hx⟩
    · refine ⟨N, le_rfl, ?_⟩
      rw [List.take_of_length_le (hl.le.trans h5)] at hx
      rw [List.take_of_length_le hl.le]
      have h6 : (N : ℝ) ≤ x := by exact_mod_cast h5
      have h7 : (Q + 1) * (N : ℝ) / ρ ≤ (Q + 1) * (x : ℝ) / ρ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (by linarith)) hρ.le
      linarith
  rw [two_mul]
  refine h4.trans ((chance_le_add fun l h ↦ ?_).trans (add_le_add h1 h2))
  obtain ⟨x, hxN, hx⟩ := h
  rcases le_abs.1 hx with h5 | h5
  · exact Or.inl ⟨x, hxN, h5⟩
  · exact Or.inr ⟨x, hxN, h5⟩

/-! ### The modulus of continuity -/

theorem quarter (ρ c : ℝ) : ρ / (4 * c) = 2 * (1 / (8 * c) * ρ) := by
  ring

theorem modulus_exponent (c d : ℝ) :
    1 / (8 * c) * (1 / (8 * c) / (8 * d)) / 2 = 1 / (1024 * c ^ 2 * d) := by
  ring

/-- The walk moves by `ρ / (4 * (k + 1))` within about `2 * d * ρ ^ 2` steps, before the step
`2 * k * ρ ^ 2`. -/
def Rough (ρ d : ℝ) (k : ℕ) (l : List Bool) : Prop :=
  ∃ i j : ℕ, i ≤ j ∧ (j : ℝ) ≤ 2 * k * ρ ^ 2 ∧ (j : ℝ) ≤ i + 2 * d * ρ ^ 2 + 1 ∧
    ρ / (4 * (k + 1)) ≤ |(rise (l.take j) : ℝ) - rise (l.take i)|

/-- A rough walk moves far in one of the windows. -/
theorem Rough.window {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 < d) {k n J : ℕ} {l : List Bool}
    (h : Rough ρ d k l) (hn : 2 * d * ρ ^ 2 + 1 ≤ n) (hJ : k / d ≤ J) :
    ∃ m ∈ range (J + 1), l ∈ {l : List Bool | ∃ x ≤ 2 * n,
      1 / (8 * ((k : ℝ) + 1)) * ρ ≤ |(rise ((l.drop (m * n)).take x) : ℝ)|} := by
  obtain ⟨i, j, hij, hj, hji, hlow⟩ := h
  have hdρ : 0 < d * ρ ^ 2 := by positivity
  have hn0 : 0 < n := by
    have h1 : (0 : ℝ) < n := by linarith
    exact_mod_cast h1
  have h1 : i / n * n ≤ i := Nat.div_mul_le_self i n
  have h2 : i < i / n * n + n := Nat.lt_div_mul_add hn0
  have hjn : j ≤ i + n := by
    have h3 : (j : ℝ) ≤ ((i + n : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h3
  have hm : i / n < J + 1 := by
    by_contra hcon
    have h3 : J + 1 ≤ i / n := not_lt.1 hcon
    have h4 : (J + 1) * n ≤ j := (Nat.mul_le_mul_right n h3).trans (h1.trans hij)
    have h5 : ((J : ℝ) + 1) * n ≤ j := by exact_mod_cast h4
    have h6 : (k : ℝ) ≤ J * d := (div_le_iff₀ hd).1 hJ
    have h7 : (J : ℝ) * (2 * d * ρ ^ 2 + 1) ≤ J * n :=
      mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg J)
    have h8 : (k : ℝ) * (2 * ρ ^ 2) ≤ J * d * (2 * ρ ^ 2) :=
      mul_le_mul_of_nonneg_right h6 (by positivity)
    have h9 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    linarith
  refine ⟨i / n, mem_range.2 hm, ?_⟩
  by_contra hcon
  have h3 : ∀ x ≤ 2 * n, |(rise ((l.drop (i / n * n)).take x) : ℝ)| <
      1 / (8 * ((k : ℝ) + 1)) * ρ := fun x hx ↦ not_le.1 fun h4 ↦ hcon ⟨x, hx, h4⟩
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (h1.trans hij)
  have h4 := abs_lt.1 (h3 x (by omega))
  have h5 := abs_lt.1 (h3 y (by omega))
  have e1 : (rise (l.take i) : ℝ) = rise (l.take (i / n * n)) +
      rise ((l.drop (i / n * n)).take x) := by
    have e := rise_take_add l (i / n * n) x
    rw [← hx] at e
    exact_mod_cast e
  have e2 : (rise (l.take j) : ℝ) = rise (l.take (i / n * n)) +
      rise ((l.drop (i / n * n)).take y) := by
    have e := rise_take_add l (i / n * n) y
    rw [← hy] at e
    exact_mod_cast e
  rw [e1, e2, quarter] at hlow
  exact absurd hlow (not_le.2 (abs_lt.2 ⟨by linarith [h4.2, h5.1], by linarith [h4.1, h5.2]⟩))

/-- The bound for one modulus of continuity. -/
noncomputable def roughBound (Q : ℝ) (k : ℕ) (d : ℝ) : ℝ :=
  (k / d + 2) *
    (2 * Real.exp (Q / (8 * ((k : ℝ) + 1)) - 1 / (1024 * ((k : ℝ) + 1) ^ 2 * d)))

theorem chance_rough {Q q ρ d : ℝ} (hρ : 0 < ρ) (hq : |q| ≤ Q) (hd : 0 < d) (k : ℕ)
    (h1 : 1 ≤ d * ρ ^ 2) (N : ℕ) :
    chance (q / ρ) N {l | Rough ρ d k l} ≤ roughBound Q k d := by
  have hQ : 0 ≤ Q := (abs_nonneg q).trans hq
  have hρ2 : 0 < ρ ^ 2 := by positivity
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈2 * d * ρ ^ 2⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈(k : ℝ) / d⌉₊ := ⟨_, rfl⟩
  have hn1 : 2 * d * ρ ^ 2 + 1 ≤ n := by
    rw [hn]
    push_cast
    linarith [Nat.le_ceil (2 * d * ρ ^ 2)]
  have hn2 : (n : ℝ) ≤ 4 * d * ρ ^ 2 := by
    rw [hn]
    push_cast
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ 2 * d * ρ ^ 2 by positivity)
    linarith
  have hJ1 : (k : ℝ) / d ≤ J := by
    rw [hJ]
    exact Nat.le_ceil _
  have hJ2 : (J : ℝ) + 1 ≤ k / d + 2 := by
    rw [hJ]
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ (k : ℝ) / d by positivity)
    linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 / (8 * ((k : ℝ) + 1)) := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD]
    positivity
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = D / (8 * d) := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := by
    rw [hγ]
    positivity
  have h2 : ∀ m ∈ range (J + 1), chance (q / ρ) N {l : List Bool | ∃ x ≤ 2 * n,
      D * ρ ≤ |(rise ((l.drop (m * n)).take x) : ℝ)|} ≤
        2 * Real.exp (Q / (8 * ((k : ℝ) + 1)) - 1 / (1024 * ((k : ℝ) + 1) ^ 2 * d)) := by
    intro m _
    refine (chance_window hρ hq hγ0 D N (m * n) (2 * n)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le
    have h3 : 0 ≤ (Q * γ + γ ^ 2 / 2) / ρ ^ 2 := by positivity
    have h4 : ((2 * n : ℕ) : ℝ) * ((Q * γ + γ ^ 2 / 2) / ρ ^ 2) ≤
        8 * d * ρ ^ 2 * ((Q * γ + γ ^ 2 / 2) / ρ ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ h3
      push_cast
      linarith
    have h5 : 8 * d * ρ ^ 2 * ((Q * γ + γ ^ 2 / 2) / ρ ^ 2) - γ * D =
        Q / (8 * ((k : ℝ) + 1)) - 1 / (1024 * ((k : ℝ) + 1) ^ 2 * d) := by
      have e1 : 8 * d * ρ ^ 2 * ((Q * γ + γ ^ 2 / 2) / ρ ^ 2) =
          8 * d * (Q * γ + γ ^ 2 / 2) := by
        rw [mul_assoc (8 * d), mul_div_cancel₀ _ hρ2.ne']
      have e2 : 8 * d * γ = D := by
        rw [hγ]
        exact mul_div_cancel₀ _ (by positivity)
      have e3 : 8 * d * (Q * γ + γ ^ 2 / 2) - γ * D = Q * D - D * γ / 2 := by
        have e4 : 8 * d * (Q * γ + γ ^ 2 / 2) = Q * (8 * d * γ) + 8 * d * γ * γ / 2 := by ring
        rw [e4, e2]
        ring
      have e5 : Q * D = Q / (8 * ((k : ℝ) + 1)) := by
        rw [hD]
        ring
      have e6 : D * γ / 2 = 1 / (1024 * ((k : ℝ) + 1) ^ 2 * d) := by
        rw [hγ, hD]
        exact modulus_exponent _ d
      rw [e1, e3, e5, e6]
    linarith
  have h3 : chance (q / ρ) N {l | Rough ρ d k l} ≤ chance (q / ρ) N
      {l | ∃ m ∈ range (J + 1), l ∈ {l : List Bool | ∃ x ≤ 2 * n,
        D * ρ ≤ |(rise ((l.drop (m * n)).take x) : ℝ)|}} :=
    chance_mono fun l _ h ↦ by
      rw [hD]
      exact Rough.window hρ hd h hn1 hJ1
  refine h3.trans ((chance_exists_le _ _ _ _).trans ((sum_le_sum h2).trans ?_))
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add_one, roughBound]
  exact mul_le_mul_of_nonneg_right hJ2 (mul_pos two_pos (Real.exp_pos _)).le

/-- A modulus of continuity can be chosen for a given small probability. -/
theorem exists_modulus (Q : ℝ) (k : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 / (256 * ((k : ℝ) + 1) ^ 2) ∧ roughBound Q k d ≤ e := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1024 * ((k : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  have hC0 : 0 < C := by
    rw [hC]
    positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.exp (Q / (8 * ((k : ℝ) + 1))) := ⟨_, rfl⟩
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (2 * (k * C) * B)).add
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul (4 * B))
  rw [mul_zero, mul_zero, add_zero] at h1
  obtain ⟨s, hs, hs1⟩ := ((h1.eventually_lt_const he).and (eventually_ge_atTop 1)).exists
  have hs0 : 0 < s := one_pos.trans_le hs1
  have hCs : 0 < C * s := mul_pos hC0 hs0
  refine ⟨1 / (C * s), by positivity, ?_, ?_⟩
  · refine one_div_le_one_div_of_le (by positivity) ?_
    have h2 : C * 1 ≤ C * s := mul_le_mul_of_nonneg_left hs1 hC0.le
    have h3 : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
    rw [hC] at h2 ⊢
    linarith
  · have e1 : (k : ℝ) / (1 / (C * s)) = k * C * s := by
      rw [div_div_eq_mul_div, div_one, mul_assoc]
    have e2 : 1 / (C * (1 / (C * s))) = s := by
      have h2 : 0 < C * (1 / (C * s)) := by positivity
      have h3 : s * (C * (1 / (C * s))) = C * s * (1 / (C * s)) := by ring
      rw [div_eq_iff h2.ne', h3, mul_one_div_cancel hCs.ne']
    have e3 : Real.exp (Q / (8 * ((k : ℝ) + 1)) - s) = B * Real.exp (-s) := by
      rw [sub_eq_add_neg, Real.exp_add, hB]
    rw [roughBound, ← hC, e1, e2, e3]
    refine le_of_eq_of_le ?_ hs.le
    ring

/-! ### Calm walks -/

/-- A walk that grows at most linearly and has the moduli of continuity `δ k`, on the scale `ρ`. -/
def Calm (Q L : ℝ) (δ : ℕ → ℝ) (ρ : ℝ) (l : List Bool) : Prop :=
  (∀ x : ℕ, |(rise (l.take x) : ℝ)| < (Q + 1) * (x : ℕ) / ρ + L * ρ) ∧
    ∀ k : ℕ, 1 ≤ δ k * ρ ^ 2 → ¬ Rough ρ (δ k) k l

/-- **Walks are calm** up to a small probability, uniformly in the scale and in the number of
steps. -/
theorem exists_calm (Q : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ (L : ℝ) (δ : ℕ → ℝ), 0 ≤ L ∧
    (∀ k, 0 < δ k ∧ δ k ≤ 1 / (256 * ((k : ℝ) + 1) ^ 2)) ∧ ∀ q ρ : ℝ, |q| ≤ Q → 0 < ρ →
      ∀ N : ℕ, chance (q / ρ) N {l | ¬ Calm Q L δ ρ l} ≤ ε := by
  have h1 : ∀ k : ℕ, 0 < ε / 4 * (1 / 2) ^ k := fun k ↦ by positivity
  choose δ hδ0 hδ1 hδ using fun k ↦ exists_modulus Q k (h1 k)
  refine ⟨4 / ε, δ, by positivity, fun k ↦ ⟨hδ0 k, hδ1 k⟩, fun q ρ hq hρ N ↦ ?_⟩
  have h2 : 2 * Real.exp (-(4 / ε)) ≤ ε / 2 := by
    have h3 : 4 / ε ≤ Real.exp (4 / ε) := by linarith [Real.add_one_le_exp (4 / ε)]
    have h4 := inv_anti₀ (show 0 < 4 / ε by positivity) h3
    rw [inv_div] at h4
    rw [Real.exp_neg]
    linarith
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, s = (range ⌈ρ ^ 2⌉₊).filter fun k ↦ 1 ≤ δ k * ρ ^ 2 :=
    ⟨_, rfl⟩
  have h3 : ∀ k : ℕ, 1 ≤ δ k * ρ ^ 2 → k ∈ s := by
    intro k hk
    rw [hs]
    refine mem_filter.2 ⟨mem_range.2 (Nat.lt_ceil.2 ?_), hk⟩
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk2 : ((k : ℝ) + 1) * 1 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hk1 (zero_le_one.trans hk1)
    have h4 : δ k * ρ ^ 2 ≤ 1 / (256 * ((k : ℝ) + 1) ^ 2) * ρ ^ 2 :=
      mul_le_mul_of_nonneg_right (hδ1 k) (by positivity)
    have h5 := hk.trans h4
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul] at h5
    linarith
  have h4 : chance (q / ρ) N {l | ∃ k ∈ s, l ∈ {l | Rough ρ (δ k) k l}} ≤ ε / 2 := by
    have h5 : ∀ k ∈ s, chance (q / ρ) N {l | Rough ρ (δ k) k l} ≤ ε / 4 * (1 / 2) ^ k := by
      intro k hk
      rw [hs] at hk
      exact (chance_rough hρ hq (hδ0 k) k (mem_filter.1 hk).2 N).trans (hδ k)
    refine (chance_exists_le _ _ _ _).trans ((sum_le_sum h5).trans ?_)
    have h6 : ∑ k ∈ s, ε / 4 * (1 / 2 : ℝ) ^ k ≤
        ∑ k ∈ range ⌈ρ ^ 2⌉₊, ε / 4 * (1 / 2 : ℝ) ^ k := by
      rw [hs]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ ↦ (h1 k).le
    refine h6.trans ?_
    rw [← mul_sum]
    have h7 := mul_le_mul_of_nonneg_left (sum_geometric_two_le ⌈ρ ^ 2⌉₊)
      (show 0 ≤ ε / 4 by positivity)
    linarith
  have h5 := (chance_grows hρ hq (4 / ε) N).trans h2
  refine (chance_le_add fun l h ↦ ?_).trans ((add_le_add h5 h4).trans (by linarith))
  by_contra h6
  obtain ⟨h7, h8⟩ := not_or.1 h6
  exact h ⟨fun x ↦ not_le.1 fun h9 ↦ h7 ⟨x, h9⟩, fun k hk h9 ↦ h8 ⟨k, h3 k hk, h9⟩⟩

end FiniteRangeExclusion.Growth.Walk
