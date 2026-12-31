/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic
public import FreeActionsGeometricDimension.FixedPrice.Statement

/-!
# The rows of random permutations expand

The first half of Proposition 5.2 of *A group without fixed price* (OpenAI, 5 October 2026), by counting:
for large `n` most families of permutations of `n` points have the property `Expands α`.

If a set `T` of `s` rows has at most `96 s` columns, then `99` permutations send `T` into a set `T ∪ D`, where `D`
has `95 s` points.  For given `T` and `D` the share of these families is at most `(96 s / n) ^ (99 s)`
(`card_families_le`).  The sum over `T` and `D` is at most `(K (s / n) ^ 3) ^ s`, where `K` is `modelConst`
(`term_le`).  Because of `s ^ 3 ≤ 4 * 2 ^ s` this is at most `8 K / n ^ 3` (`small_term`), so the sum over all `s` is
at most `8 K / n ^ 2`.
-/

@[expose] public section

set_option autoImplicit false

namespace FreeActionsGeometricDimension.FixedPrice

open Equiv Filter

/-! ### Permutations that send a set into another one -/

section Into

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The permutations that send `T` into `C`. -/
def into (T C : Finset V) : Finset (Perm V) :=
  Finset.univ.filter fun π => ∀ v ∈ T, π v ∈ C

theorem mem_into {T C : Finset V} {π : Perm V} : π ∈ into T C ↔ ∀ v ∈ T, π v ∈ C := by
  rw [into, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ π)

omit [Fintype V] [DecidableEq V] in
theorem mem_map_perm {T : Finset V} {π : Perm V} {y : V} :
    y ∈ T.map π.toEmbedding ↔ ∃ v ∈ T, π v = y :=
  Finset.mem_map

/-- One more point: exchange its image with a point that is not an image of `T`. -/
theorem card_into_insert {T : Finset V} (C : Finset V) {x : V} (hx : x ∉ T) :
    (into (insert x T) C).card * (Fintype.card V - T.card) ≤
      (into T C).card * (C.card - T.card) := by
  have hag : ∀ (π : Perm V) (y : V), y ∉ T.map π.toEmbedding →
      ∀ v ∈ T, (swap (π x) y * π) v = π v := by
    intro π y hy v hv
    rw [Perm.mul_apply]
    refine swap_apply_of_ne_of_ne (fun h => ?_) fun h => ?_
    · rw [π.injective h] at hv
      exact hx hv
    · exact hy (mem_map_perm.2 ⟨v, hv, h⟩)
  have h1 : (into (insert x T) C).card * (Fintype.card V - T.card) ≤
      ((into (insert x T) C).sigma fun π => (T.map π.toEmbedding)ᶜ).card := by
    rw [Finset.card_sigma, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun π _ => ?_
    rw [Finset.card_compl, Finset.card_map]
  have h2 : ((into (insert x T) C).sigma fun π => (T.map π.toEmbedding)ᶜ).card ≤
      ((into T C).sigma fun π => C \ T.map π.toEmbedding).card := by
    refine Finset.card_le_card_of_injOn
      (fun z => (⟨swap (z.1 x) z.2 * z.1, z.1 x⟩ : (_ : Perm V) × V)) ?_ ?_
    · rintro ⟨π, y⟩ hz
      have hz' : (⟨π, y⟩ : (_ : Perm V) × V) ∈
          (into (insert x T) C).sigma fun π => (T.map π.toEmbedding)ᶜ := hz
      obtain ⟨hπ, hy⟩ := Finset.mem_sigma.1 hz'
      dsimp only at hπ hy
      have hπ' := mem_into.1 hπ
      have hy' := Finset.mem_compl.1 hy
      have h3 : (⟨swap (π x) y * π, π x⟩ : (_ : Perm V) × V) ∈
          (into T C).sigma fun π => C \ T.map π.toEmbedding := by
        refine Finset.mem_sigma.2 ⟨mem_into.2 fun v hv => ?_, Finset.mem_sdiff.2
          ⟨hπ' x (Finset.mem_insert_self _ _), fun h => ?_⟩⟩
        · try dsimp only
          rw [hag π y hy' v hv]
          exact hπ' v (Finset.mem_insert_of_mem hv)
        · try dsimp only at h
          obtain ⟨v, hv, h4⟩ := mem_map_perm.1 h
          rw [hag π y hy' v hv] at h4
          rw [π.injective h4] at hv
          exact hx hv
      exact h3
    · rintro ⟨π₁, y₁⟩ _ ⟨π₂, y₂⟩ _ h
      have e1 : swap (π₁ x) y₁ * π₁ = swap (π₂ x) y₂ * π₂ :=
        congrArg (fun z : (_ : Perm V) × V => z.1) h
      have e2 : π₁ x = π₂ x := congrArg (fun z : (_ : Perm V) × V => z.2) h
      have e3 : y₁ = y₂ := by
        have h3 := congrArg (fun π : Perm V => π x) e1
        rwa [Perm.mul_apply, Perm.mul_apply, swap_apply_left, swap_apply_left] at h3
      rw [e2, e3] at e1
      rw [mul_left_cancel e1, e3]
  have h3 : ((into T C).sigma fun π => C \ T.map π.toEmbedding).card ≤
      (into T C).card * (C.card - T.card) := by
    rw [Finset.card_sigma, ← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun π hπ => ?_
    have h4 : T.map π.toEmbedding ⊆ C := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := mem_map_perm.1 hy
      exact mem_into.1 hπ v hv
    have h5 := Finset.card_sdiff_add_card_eq_card h4
    rw [Finset.card_map] at h5
    omega
  exact h1.trans (h2.trans h3)

theorem ratio_le {a b c n s : ℕ} (hs : s < n) (hc : c ≤ n) (h : a * (n - s) ≤ b * (c - s)) :
    a * n ≤ b * c := by
  have h1 : (c - s) * n ≤ c * (n - s) := by
    rcases Nat.le_total c s with h2 | h2
    · rw [Nat.sub_eq_zero_of_le h2, zero_mul]
      exact Nat.zero_le _
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h2
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hs.le
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
      have h3 : e ≤ r := by omega
      nlinarith [Nat.mul_le_mul_left s h3]
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.sub_pos_of_lt hs)
  calc a * n * (n - s) = a * (n - s) * n := by ring
    _ ≤ b * (c - s) * n := Nat.mul_le_mul_right _ h
    _ = b * ((c - s) * n) := by ring
    _ ≤ b * (c * (n - s)) := Nat.mul_le_mul_left _ h1
    _ = b * c * (n - s) := by ring

/-- The share of the permutations that send `T` into `C` is at most `(|C| / |V|) ^ |T|`. -/
theorem card_into_le (T C : Finset V) : (into T C).card * Fintype.card V ^ T.card ≤
    C.card ^ T.card * Fintype.card (Perm V) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, pow_zero, pow_zero, mul_one, one_mul]
    exact Finset.card_le_univ _
  | insert x T hx ih =>
    have h1 := ratio_le (Finset.card_lt_univ_of_notMem hx) (Finset.card_le_univ C)
      (card_into_insert C hx)
    rw [Finset.card_insert_of_notMem hx]
    calc (into (insert x T) C).card * Fintype.card V ^ (T.card + 1)
        = (into (insert x T) C).card * Fintype.card V * Fintype.card V ^ T.card := by ring
      _ ≤ (into T C).card * C.card * Fintype.card V ^ T.card := Nat.mul_le_mul_right _ h1
      _ = C.card * ((into T C).card * Fintype.card V ^ T.card) := by ring
      _ ≤ C.card * (C.card ^ T.card * Fintype.card (Perm V)) := Nat.mul_le_mul_left _ ih
      _ = C.card ^ (T.card + 1) * Fintype.card (Perm V) := by ring

variable {β : Type} [Fintype β] [DecidableEq β]

/-- The families for which the permutations of the letters `u i` send `T` into `C`. -/
def famInto (u : Fin 99 ↪ β) (T C : Finset V) : Finset (β → Perm V) :=
  Finset.univ.filter fun σ => ∀ i, ∀ v ∈ T, σ (u i) v ∈ C

theorem mem_famInto {u : Fin 99 ↪ β} {T C : Finset V} {σ : β → Perm V} :
    σ ∈ famInto u T C ↔ ∀ i, ∀ v ∈ T, σ (u i) v ∈ C := by
  rw [famInto, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ σ)

theorem card_families_le (u : Fin 99 ↪ β) (T C : Finset V) (hV : 0 < Fintype.card V) :
    ((famInto u T C).card : ℝ) ≤
      (((C.card : ℝ) / Fintype.card V) ^ T.card) ^ 99 * Fintype.card (β → Perm V) := by
  obtain ⟨A, hA⟩ : ∃ A : β → Finset (Perm V), ∀ b,
      A b = if b ∈ Finset.univ.map u then into T C else Finset.univ := ⟨_, fun _ => rfl⟩
  have hV' : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 hV
  have h1 : famInto u T C ⊆ Fintype.piFinset A := by
    intro σ hσ
    rw [Fintype.mem_piFinset]
    intro b
    rw [hA]
    by_cases hb : b ∈ Finset.univ.map u
    · rw [ite_eq_left hb]
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hb
      exact mem_into.2 (mem_famInto.1 hσ i)
    · rw [ite_eq_right hb]
      exact Finset.mem_univ _
  have h2 : ∀ b, ((A b).card : ℝ) ≤
      (if b ∈ Finset.univ.map u then ((C.card : ℝ) / Fintype.card V) ^ T.card else 1) *
        Fintype.card (Perm V) := by
    intro b
    rw [hA]
    by_cases hb : b ∈ Finset.univ.map u
    · rw [ite_eq_left hb, ite_eq_left hb, div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hV' _)]
      exact_mod_cast card_into_le T C
    · rw [ite_eq_right hb, ite_eq_right hb, one_mul, Finset.card_univ]
  have h3 : ((famInto u T C).card : ℝ) ≤ ∏ b, ((A b).card : ℝ) := by
    rw [← Nat.cast_prod, ← Fintype.card_piFinset]
    exact_mod_cast Finset.card_le_card h1
  refine h3.trans ((Finset.prod_le_prod₀ (fun b _ => Nat.cast_nonneg _) fun b _ => h2 b).trans ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
    Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_pi, Nat.cast_prod]

end Into

/-! ### The numbers -/

section Numbers

theorem choose_le_exp {n r : ℕ} (hr : 0 < r) :
    (n.choose r : ℝ) ≤ (Real.exp 1 * ((n : ℝ) / r)) ^ r := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h1 : (n.choose r : ℝ) ≤ (n : ℝ) ^ r / (r.factorial : ℝ) := Nat.choose_le_pow_div r n
  have h2 : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp r :=
    Real.pow_div_factorial_le_exp _ hr'.le r
  have h3 : Real.exp r = Real.exp 1 ^ r := by
    rw [← Real.exp_natCast_mul, mul_one]
  have h4 : (n : ℝ) ^ r / (r.factorial : ℝ) =
      ((n : ℝ) / r) ^ r * ((r : ℝ) ^ r / (r.factorial : ℝ)) := by
    rw [div_pow, div_mul_div_comm, mul_comm ((r : ℝ) ^ r) (r.factorial : ℝ),
      mul_div_mul_right _ _ (pow_pos hr' r).ne']
  rw [mul_pow, ← h3, mul_comm]
  refine h1.trans ?_
  rw [h4]
  exact mul_le_mul_of_nonneg_left h2 (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hr'.le) _)

theorem pow_identity (e a b x y : ℝ) (h : x * y = 1) :
    e * y * (e * (a * y)) ^ 95 * (b * x) ^ 99 = e ^ 96 * b ^ 99 * a ^ 95 * x ^ 3 := by
  have h1 : e * y * (e * (a * y)) ^ 95 * (b * x) ^ 99 =
      e ^ 96 * b ^ 99 * a ^ 95 * x ^ 3 * (x * y) ^ 96 := by ring
  rw [h1, h, one_pow, mul_one]

theorem modelConst_pos : 0 < modelConst :=
  div_pos (mul_pos (Real.exp_pos _) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)

theorem modelConst_eq : modelConst = Real.exp 1 ^ 96 * 96 ^ 99 * (95⁻¹) ^ 95 := by
  have h : Real.exp 96 = Real.exp 1 ^ 96 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [modelConst, h, inv_pow, div_eq_mul_inv]

theorem term_le {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    (n.choose s : ℝ) * (n.choose (95 * s) : ℝ) * (((96 * s : ℝ) / n) ^ s) ^ 99 ≤
      (modelConst * ((s : ℝ) / n) ^ 3) ^ s := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have h1 := choose_le_exp (n := n) hs
  have h2 := choose_le_exp (n := n) (r := 95 * s) (by omega)
  have h3 : (n : ℝ) / ((95 * s : ℕ) : ℝ) = 95⁻¹ * ((n : ℝ) / s) := by
    push_cast
    rw [div_mul_eq_div_div_swap, div_eq_inv_mul]
  have h4 : ((s : ℝ) / n) * ((n : ℝ) / s) = 1 := by
    rw [div_mul_div_comm, mul_comm (s : ℝ) n, div_self (mul_pos hn' hs').ne']
  rw [h3, pow_mul] at h2
  have h5 : (((96 * s : ℝ) / n) ^ s) ^ 99 = ((96 * ((s : ℝ) / n)) ^ 99) ^ s := by
    rw [mul_div_assoc, ← pow_mul, ← pow_mul, mul_comm s 99]
  rw [h5]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity))
    (by positivity)).trans (le_of_eq ?_)
  rw [← mul_pow, ← mul_pow, pow_identity _ _ _ _ _ h4, ← modelConst_eq]

theorem cube_le (s : ℕ) : s ^ 3 ≤ 4 * 2 ^ s := by
  rcases Nat.lt_or_ge s 4 with h | h
  · interval_cases s <;> norm_num
  · induction s, h using Nat.le_induction with
    | base => norm_num
    | succ s h ih =>
      have h1 : (s + 1) ^ 3 ≤ 2 * s ^ 3 := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
        nlinarith [Nat.zero_le (r ^ 3), Nat.zero_le (r ^ 2), Nat.zero_le r]
      calc (s + 1) ^ 3 ≤ 2 * s ^ 3 := h1
        _ ≤ 2 * (4 * 2 ^ s) := Nat.mul_le_mul_left _ ih
        _ = 4 * 2 ^ (s + 1) := by ring

theorem small_term {n s : ℕ} {α : ℝ} (hn : 0 < n) (hs : 0 < s)
    (h2 : modelConst * α ^ 3 < 1 / 2) (hsα : (s : ℝ) ≤ α * n) :
    (modelConst * ((s : ℝ) / n) ^ 3) ^ s ≤ 8 * modelConst / (n : ℝ) ^ 3 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hK := modelConst_pos
  have hx0 : (0 : ℝ) ≤ (s : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hn'.le
  have hx : (s : ℝ) / n ≤ α := (div_le_iff₀ hn').2 hsα
  obtain ⟨t, ht⟩ : ∃ t, t = modelConst * ((s : ℝ) / n) ^ 3 := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact mul_nonneg hK.le (pow_nonneg hx0 3)
  have ht1 : t ≤ 1 / 2 := by
    rw [ht]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx 3) hK.le).trans h2.le
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  have h3 : (((m + 1 : ℕ) : ℝ)) ^ 3 ≤ 8 * 2 ^ m := by
    have h4 : (m + 1) ^ 3 ≤ 8 * 2 ^ m := by
      refine (cube_le (m + 1)).trans (le_of_eq ?_)
      ring
    exact_mod_cast h4
  have h5 : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by
    rw [← mul_pow, one_div, inv_mul_cancel₀ two_ne_zero, one_pow]
  rw [← ht]
  calc t ^ (m + 1) = t ^ m * t := pow_succ t m
    _ ≤ (1 / 2) ^ m * t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0 ht1 m) ht0
    _ = modelConst / (n : ℝ) ^ 3 * ((1 / 2) ^ m * ((m + 1 : ℕ) : ℝ) ^ 3) := by
        rw [ht]
        ring
    _ ≤ modelConst / (n : ℝ) ^ 3 * ((1 / 2) ^ m * (8 * 2 ^ m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity))
          (div_nonneg hK.le (pow_nonneg hn'.le 3))
    _ = 8 * modelConst / (n : ℝ) ^ 3 * ((1 / 2) ^ m * 2 ^ m) := by ring
    _ = 8 * modelConst / (n : ℝ) ^ 3 := by rw [h5, mul_one]

end Numbers

/-! ### Expansion -/

section Expansion

variable {β : Type} [Fintype β] [DecidableEq β]

/-- If the rows do not expand, there are small sets `T` and `D` such that `T` is sent into `T ∪ D`. -/
theorem exists_of_not_expands {n : ℕ} {α : ℝ} (h1 : α < 1 / 200) {u : Fin 99 ↪ β}
    {σ : β → Perm (Fin n)} (h : ¬ Expands α (modelRows fun i => σ (u i))) :
    ∃ T D : Finset (Fin n), 0 < T.card ∧ (T.card : ℝ) ≤ α * n ∧ D.card = 95 * T.card ∧
      σ ∈ famInto u T (T ∪ D) := by
  classical
  rw [Expands] at h
  push Not at h
  obtain ⟨S, hS, hne, hc, hN⟩ := h
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin n), (T : Set (Fin n)) = S := ⟨hS.toFinset, hS.coe_toFinset⟩
  obtain ⟨N, hN'⟩ : ∃ N : Finset (Fin n), (N : Set (Fin n)) =
      columns (modelRows fun i => σ (u i)) S :=
    ⟨(Set.toFinite (columns (modelRows fun i => σ (u i)) S)).toFinset, Set.Finite.coe_toFinset _⟩
  rw [← hN', ← hT, Set.ncard_coe_finset, Set.ncard_coe_finset] at hN
  rw [← hT, Set.ncard_coe_finset, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
  rw [← hT, Finset.coe_nonempty] at hne
  have hmem : ∀ v ∈ T, ∀ i, modelRows (fun i => σ (u i)) v i ∈ N := by
    intro v hv i
    rw [← Finset.mem_coe, hN']
    refine ⟨v, ?_, i, rfl⟩
    rw [← hT]
    exact Finset.mem_coe.2 hv
  have hTN : T ⊆ N := fun v hv => hmem v hv 0
  have h2 := Finset.card_sdiff_add_card_eq_card hTN
  have h3 : 95 * T.card ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h5 : α * n ≤ 1 / 200 * n := mul_le_mul_of_nonneg_right h1.le h4
    have h6 : (95 : ℝ) * T.card ≤ n := by linarith
    exact_mod_cast h6
  obtain ⟨D, hD, hDc⟩ := Finset.exists_superset_card_eq (s := N \ T) (n := 95 * T.card)
    (by omega) h3
  refine ⟨T, D, Finset.card_pos.2 hne, hc, hDc, mem_famInto.2 fun i v hv => ?_⟩
  have h4 : σ (u i) v ∈ N := hmem v hv i.succ
  by_cases h5 : σ (u i) v ∈ T
  · exact Finset.mem_union_left _ h5
  · exact Finset.mem_union_right _ (hD (Finset.mem_sdiff.2 ⟨h4, h5⟩))

open Classical in
/-- For large `n` the rows expand for most families of permutations of `n` points. -/
theorem eventually_expands (u : Fin 99 ↪ β) {α : ℝ} (h1 : α < 1 / 200)
    (h2 : modelConst * α ^ 3 < 1 / 2) (M : ℕ) : ∀ᶠ n : ℕ in atTop,
      M * (Finset.univ.filter fun σ : β → Perm (Fin n) =>
        ¬ Expands α (modelRows fun i => σ (u i))).card ≤ Fintype.card (β → Perm (Fin n)) := by
  filter_upwards [eventually_ge_atTop ⌈(M : ℝ) * (8 * modelConst)⌉₊, eventually_ge_atTop 1] with n hn hn1
  have hn0 : 0 < n := hn1
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hMn : M * (8 * modelConst) ≤ n := Nat.ceil_le.1 hn
  have hK := modelConst_pos
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card (β → Perm (Fin n)) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact Nat.cast_nonneg _
  obtain ⟨B, hB⟩ : ∃ B, B = Finset.univ.filter fun σ : β → Perm (Fin n) =>
      ¬ Expands α (modelRows fun i => σ (u i)) := ⟨_, rfl⟩
  rw [← hB]
  obtain ⟨I, hI⟩ : ∃ I, I = (Finset.Icc 1 n).filter fun s : ℕ => (s : ℝ) ≤ α * n := ⟨_, rfl⟩
  have hIc : (I.card : ℝ) ≤ n := by
    have h3 : I.card ≤ n := by
      rw [hI]
      refine (Finset.card_filter_le _ _).trans ?_
      exact (Nat.card_Icc 1 n).le.trans (by omega)
    exact_mod_cast h3
  obtain ⟨J, hJ⟩ : ∃ J : ℕ → Finset (Finset (Fin n) × Finset (Fin n)), ∀ s,
      J s = Finset.powersetCard s Finset.univ ×ˢ Finset.powersetCard (95 * s) Finset.univ :=
    ⟨_, fun _ => rfl⟩
  have hsub : B ⊆ I.biUnion fun s => (J s).biUnion fun q => famInto u q.1 (q.1 ∪ q.2) := by
    intro σ hσ
    rw [hB] at hσ
    obtain ⟨T, D, h3, h4, h5, h6⟩ := exists_of_not_expands h1 (Finset.mem_filter.1 hσ).2
    refine Finset.mem_biUnion.2 ⟨T.card, ?_, Finset.mem_biUnion.2 ⟨(T, D), ?_, h6⟩⟩
    · rw [hI, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨h3, ?_⟩, h4⟩
      have h7 := Finset.card_le_univ T
      rwa [Fintype.card_fin] at h7
    · rw [hJ, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, rfl⟩, Finset.subset_univ _, h5⟩
  have hs : ∀ s ∈ I, ∑ q ∈ J s, ((famInto u q.1 (q.1 ∪ q.2)).card : ℝ) ≤
      8 * modelConst / (n : ℝ) ^ 3 * N := by
    intro s hs
    rw [hI, Finset.mem_filter, Finset.mem_Icc] at hs
    obtain ⟨⟨hs1, -⟩, hs2⟩ := hs
    have h3 : ∀ q ∈ J s, ((famInto u q.1 (q.1 ∪ q.2)).card : ℝ) ≤
        (((96 * s : ℝ) / n) ^ s) ^ 99 * N := by
      intro q hq
      rw [hJ, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hq
      obtain ⟨⟨-, h4⟩, -, h5⟩ := hq
      have h6 := card_families_le u q.1 (q.1 ∪ q.2) (by rw [Fintype.card_fin]; exact hn0)
      rw [h4, Fintype.card_fin, ← hN] at h6
      refine h6.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ hn'.le) _) _) hN0)
      have h7 := Finset.card_union_le q.1 q.2
      have h8 : (q.1 ∪ q.2).card ≤ 96 * s := by omega
      exact_mod_cast h8
    have h4 := Finset.sum_le_card_nsmul (J s) _ _ h3
    refine h4.trans ?_
    rw [nsmul_eq_mul, hJ, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((term_le hn0 hs1).trans (small_term hn0 hs1 h2 hs2)) hN0
  have hBc : (B.card : ℝ) ≤ n * (8 * modelConst / (n : ℝ) ^ 3 * N) := by
    have h3 : (B.card : ℝ) ≤ ∑ s ∈ I, ∑ q ∈ J s, ((famInto u q.1 (q.1 ∪ q.2)).card : ℝ) := by
      have h4 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun s _ => Finset.card_biUnion_le))
      exact_mod_cast h4
    refine h3.trans ((Finset.sum_le_card_nsmul I _ _ hs).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hIc
      (mul_nonneg (div_nonneg (by linarith) (pow_nonneg hn'.le 3)) hN0)
  have hfin : (M : ℝ) * B.card ≤ N := by
    have h3 : (M : ℝ) * (n * (8 * modelConst / (n : ℝ) ^ 3)) ≤ 1 := by
      have h4 : (M : ℝ) * (n * (8 * modelConst / (n : ℝ) ^ 3)) =
          M * (8 * modelConst) * n / (n : ℝ) ^ 3 := by ring
      rw [h4, div_le_one (pow_pos hn' 3)]
      calc M * (8 * modelConst) * n ≤ n * n := mul_le_mul_of_nonneg_right hMn hn'.le
        _ = (n : ℝ) ^ 2 := (sq _).symm
        _ ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hn1' (by norm_num)
    calc (M : ℝ) * B.card ≤ M * (n * (8 * modelConst / (n : ℝ) ^ 3 * N)) :=
          mul_le_mul_of_nonneg_left hBc (Nat.cast_nonneg _)
      _ = M * (n * (8 * modelConst / (n : ℝ) ^ 3)) * N := by ring
      _ ≤ 1 * N := mul_le_mul_of_nonneg_right h3 hN0
      _ = N := one_mul N
  rw [hN] at hfin
  exact_mod_cast hfin

end Expansion

end FreeActionsGeometricDimension.FixedPrice
