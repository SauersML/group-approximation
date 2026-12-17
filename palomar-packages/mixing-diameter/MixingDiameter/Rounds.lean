/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MixingDiameter.Lamps

/-!
# The diameter of the graph

On one round along the ring the walker passes every lamp, and also the place opposite to every
lamp. So during one round they can change any set of lamps with one switch. Each permutation of
three points is a product of the form `sa ^ i * sb ^ j * sa ^ k`. Hence three rounds are enough to
bring all lamps to given states, and then the walker goes to the given place. This gives the upper
bound `7 * (4 * q)` for the diameter. It is at least `2 * q`, because the walker needs so many steps
to the opposite place.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MixingDiameter

/-- Each permutation of three points is a product of three switches, some of them omitted. -/
theorem exists_word : ∀ w : P3, ∃ i j k : Bool,
    w = (bif i then sa else 1) * (bif j then sb else 1) * (bif k then sa else 1) := by
  decide +kernel

variable {q : ℕ}

theorem edist_right (hq : 0 < q) (g : ZMod (4 * q) → P3) (z : ZMod (4 * q)) :
    (graph q).edist ⟨g, z⟩ ⟨g, z + 1⟩ ≤ ((1 : ℕ) : ℕ∞) := by
  have h := (isSymm_gens hq).edist_mul_le ⟨g, z⟩ ((mem_gens (right q)).mpr (Or.inl rfl))
  rwa [mk_mul_right] at h

theorem edist_turn (hq : 0 < q) {o : ZMod (4 * q)} {c : P3} (hoc : turn o c ∈ gens q)
    (g : ZMod (4 * q) → P3) (z : ZMod (4 * q)) :
    (graph q).edist ⟨g, z⟩ ⟨Function.update g (z + o) (g (z + o) * c), z⟩ ≤ ((1 : ℕ) : ℕ∞) := by
  have h := (isSymm_gens hq).edist_mul_le ⟨g, z⟩ hoc
  rwa [mk_mul_turn] at h

/-- The walker goes `n` steps to the right. -/
theorem edist_shift (hq : 0 < q) (g : ZMod (4 * q) → P3) (z : ZMod (4 * q)) (n : ℕ) :
    (graph q).edist ⟨g, z⟩ ⟨g, z + (n : ZMod (4 * q))⟩ ≤ (n : ℕ∞) := by
  induction n with
  | zero =>
    refine le_trans (le_of_eq ?_) zero_le
    simp only [Nat.cast_zero, add_zero, SimpleGraph.edist_self]
  | succ n ih =>
    have h := edist_trans ih (edist_right hq g (z + (n : ZMod (4 * q))))
    rwa [add_assoc z, ← Nat.cast_add_one] at h

/-- During the first `n` steps of a round, the walker changes the lamps that they reach with the
switch `c` from `g` to `g'`. -/
theorem edist_round_aux (hq : 0 < q) {o : ZMod (4 * q)} {c : P3} (hoc : turn o c ∈ gens q)
    {g g' : ZMod (4 * q) → P3} (hg : ∀ x, g' x = g x ∨ g' x = g x * c) (z : ZMod (4 * q))
    (n : ℕ) (hn : n ≤ 4 * q) :
    (graph q).edist ⟨g, z⟩ ⟨fun x => if (x - z - o).val < n then g' x else g x,
      z + (n : ZMod (4 * q))⟩ ≤ ((2 * n : ℕ) : ℕ∞) := by
  have : NeZero q := ⟨hq.ne'⟩
  induction n with
  | zero =>
    refine le_trans (le_of_eq ?_) zero_le
    have h : (fun x => if (x - z - o).val < 0 then g' x else g x) = g := funext fun x =>
      ite_eq_right (Nat.not_lt_zero _)
    rw [h]
    simp only [Nat.cast_zero, add_zero, SimpleGraph.edist_self]
  | succ n ih =>
    have h0 := ih (by omega)
    obtain ⟨p, hp⟩ : ∃ p : ZMod (4 * q), p = z + (n : ZMod (4 * q)) + o := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F : ZMod (4 * q) → P3,
      F = fun x => if (x - z - o).val < n then g' x else g x := ⟨_, rfl⟩
    rw [← hF] at h0
    have hv : (p - z - o).val = n := by
      have e : p - z - o = (n : ZMod (4 * q)) := by
        rw [hp]
        ring
      rw [e, ZMod.val_natCast_of_lt (by omega)]
    have hFp : F p = g p := by
      rw [hF]
      exact ite_eq_right (by rw [hv]; exact lt_irrefl n)
    have h1 : (fun x => if (x - z - o).val < n + 1 then g' x else g x) =
        Function.update F p (g' p) := by
      funext x
      by_cases hx : x = p
      · rw [hx, Function.update_self]
        exact ite_eq_left (by rw [hv]; exact Nat.lt_add_one n)
      · have h2 : (x - z - o).val ≠ n := fun h => by
          have e : x - z - o = p - z - o := ZMod.val_injective _ (h.trans hv.symm)
          exact hx (sub_left_inj.mp (sub_left_inj.mp e))
        rw [Function.update_of_ne hx, hF]
        by_cases h3 : (x - z - o).val < n
        · have h4 : (x - z - o).val < n + 1 := by omega
          exact (ite_eq_left h4).trans (ite_eq_left h3).symm
        · have h4 : ¬(x - z - o).val < n + 1 := by omega
          exact (ite_eq_right h4).trans (ite_eq_right h3).symm
    have h5 : (graph q).edist ⟨F, z + (n : ZMod (4 * q))⟩
        ⟨Function.update F p (g' p), z + (n : ZMod (4 * q))⟩ ≤ ((1 : ℕ) : ℕ∞) := by
      rcases hg p with h | h
      · rw [h, ← hFp, Function.update_eq_self, SimpleGraph.edist_self]
        exact zero_le
      · rw [h, ← hFp, hp]
        exact edist_turn hq hoc F _
    have h6 := edist_trans (edist_trans h0 h5) (edist_right hq _ _)
    rw [add_assoc z, ← Nat.cast_add_one, ← h1] at h6
    exact h6.trans (Nat.cast_le.mpr (by omega))

/-- **One round**: any set of lamps is changed with one switch. -/
theorem edist_round (hq : 0 < q) {o : ZMod (4 * q)} {c : P3} (hoc : turn o c ∈ gens q)
    {g g' : ZMod (4 * q) → P3} (hg : ∀ x, g' x = g x ∨ g' x = g x * c) (z : ZMod (4 * q)) :
    (graph q).edist ⟨g, z⟩ ⟨g', z⟩ ≤ ((2 * (4 * q) : ℕ) : ℕ∞) := by
  have : NeZero q := ⟨hq.ne'⟩
  have h := edist_round_aux hq hoc hg z (4 * q) le_rfl
  have e : (fun x => if (x - z - o).val < 4 * q then g' x else g x) = g' := funext fun x =>
    ite_eq_left (ZMod.val_lt (x - z - o))
  rwa [e, ZMod.natCast_self, add_zero] at h

/-- **The distance of two elements** is at most `7 * (4 * q)`. -/
theorem edist_le (hq : 0 < q) (c c' : Conf q) :
    (graph q).edist c c' ≤ ((7 * (4 * q) : ℕ) : ℕ∞) := by
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨g, z⟩ := c
  obtain ⟨g', z'⟩ := c'
  choose i j k h using fun x => exists_word ((g x)⁻¹ * g' x)
  obtain ⟨g₁, h₁⟩ : ∃ g₁ : ZMod (4 * q) → P3, ∀ x, g₁ x = g x * (bif i x then sa else 1) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨g₂, h₂⟩ : ∃ g₂ : ZMod (4 * q) → P3, ∀ x, g₂ x = g₁ x * (bif j x then sb else 1) :=
    ⟨_, fun _ => rfl⟩
  have h₃ : ∀ x, g' x = g₂ x * (bif k x then sa else 1) := fun x => by
    rw [inv_mul_eq_iff_eq_mul.mp (h x), h₂, h₁]
    simp only [mul_assoc]
  have hb : ∀ (b : Bool) (a s : P3), a * (bif b then s else 1) = a ∨
      a * (bif b then s else 1) = a * s := fun b a s => by
    cases b
    · exact Or.inl (mul_one a)
    · exact Or.inr rfl
  have ha : turn (0 : ZMod (4 * q)) sa ∈ gens q :=
    (mem_gens _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have ho : turn (opp q) sb ∈ gens q := (mem_gens _).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have r₁ := edist_round hq ha (g := g) (g' := g₁) (fun x => by rw [h₁ x]; exact hb _ _ _) z
  have r₂ := edist_round hq ho (g := g₁) (g' := g₂) (fun x => by rw [h₂ x]; exact hb _ _ _) z
  have r₃ := edist_round hq ha (g := g₂) (g' := g') (fun x => by rw [h₃ x]; exact hb _ _ _) z
  have r₄ := edist_shift hq g' z (z' - z).val
  rw [ZMod.natCast_zmod_val, add_sub_cancel] at r₄
  have hv := ZMod.val_lt (z' - z)
  exact (edist_trans (edist_trans (edist_trans r₁ r₂) r₃) r₄).trans
    (Nat.cast_le.mpr (by omega))

/-- **The graph is connected, and its diameter is at most `7 * (4 * q)`.** -/
theorem connected_and_diam_graph_le (hq : 0 < q) :
    (graph q).Connected ∧ (graph q).diam ≤ 7 * (4 * q) :=
  connected_and_diam_le (edist_le hq)

/-! ### The diameter from below -/

/-- The place of the walker changes by at most one in each step. -/
theorem place_of_adj (hq : 0 < q) {a b : Conf q} (h : (graph q).Adj a b) :
    ∃ e : ℤ, |e| ≤ 1 ∧ b.place = a.place + (e : ZMod (4 * q)) := by
  have h2 : b.place = a.place + (a⁻¹ * b).place := by
    change b.place = a.place + (-a.place + b.place)
    rw [add_neg_cancel_left]
  rcases (mem_gens _).mp (((isSymm_gens hq).adj_iff a b).mp h) with h1 | h1 | h1 | h1
  · rw [h1] at h2
    exact ⟨1, by norm_num, by rw [Int.cast_one]; exact h2⟩
  · rw [h1] at h2
    exact ⟨-1, by norm_num, by rw [Int.cast_neg, Int.cast_one]; exact h2⟩
  · rw [h1] at h2
    exact ⟨0, by norm_num, by rw [Int.cast_zero]; exact h2⟩
  · rw [h1] at h2
    exact ⟨0, by norm_num, by rw [Int.cast_zero]; exact h2⟩

/-- A path of length `n` moves the walker by at most `n`. -/
theorem place_of_walk (hq : 0 < q) {a b : Conf q} (p : (graph q).Walk a b) :
    ∃ z : ℤ, |z| ≤ (p.length : ℤ) ∧ b.place = a.place + (z : ZMod (4 * q)) := by
  induction p with
  | nil =>
    refine ⟨0, ?_, ?_⟩
    · rw [abs_zero]
      exact Int.natCast_nonneg _
    · rw [Int.cast_zero, add_zero]
  | cons h p ih =>
    obtain ⟨z, hz, h1⟩ := ih
    obtain ⟨e, he, h2⟩ := place_of_adj hq h
    refine ⟨e + z, ?_, ?_⟩
    · rw [SimpleGraph.Walk.length_cons, Nat.cast_add_one]
      exact (abs_add_le e z).trans (by linarith)
    · rw [h1, h2, Int.cast_add, add_assoc]

/-- **The diameter is at least `2 * q`.** -/
theorem two_mul_le_diam (hq : 0 < q) : 2 * q ≤ (graph q).diam := by
  have : NeZero q := ⟨hq.ne'⟩
  have hG := (connected_and_diam_graph_le hq).1
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist (1 : Conf q) ⟨fun _ => 1, opp q⟩
  have h1 : p.length ≤ (graph q).diam := hp.trans_le
    (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hG))
  refine le_trans ?_ h1
  by_contra h2
  obtain ⟨z, hz, h3⟩ := place_of_walk hq p
  have h4 : ((z - (2 * q : ℕ) : ℤ) : ZMod (4 * q)) = 0 := by
    have h5 : opp q = 0 + (z : ZMod (4 * q)) := h3
    rw [zero_add] at h5
    rw [Int.cast_sub, Int.cast_natCast, ← h5]
    exact sub_self (opp q)
  have h6 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h4
  have h7 := abs_le.mp hz
  have h8 : z - (2 * q : ℕ) = 0 :=
    Int.eq_zero_of_abs_lt_dvd h6 (abs_lt.mpr ⟨by omega, by omega⟩)
  omega

end MixingDiameter
