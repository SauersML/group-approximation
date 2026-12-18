/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.Steiner.Cut

/-!
# What a composite of two arrows of `νK` looks like from above

`Few s m` says that `m` contains at most one atom of dimension above `s`, and that one only once;
an arrow with `Above s x m` and `Few s m` has decomposition index below `s` in the sense of
R. Steiner (arXiv:math/0403237, Definition 5.3), up to the choice of the numbering. Proved here: a
composite that is an atom in high dimensions is so because of one of its factors (`atom_split`);
the atoms of a composite are those of the two factors (`exists_split`); and Steiner's
Proposition 5.2(iii) (`above_swap`).
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

namespace DirCx

variable {K : DirCx}

/-- An arrow that lies in the atom of `a` above dimension `j` and does not contain `a` has nothing
above dimension `j`. -/
theorem eq_zero_of_le_atomX {y : K.Cell} {a : K.B} {j : ℕ}
    (hle : ∀ e c, j < K.dim c → y.x e c ≤ K.atomX a e c) (h0 : j < K.dim a → y.x false a = 0) :
    ∀ e c, j < K.dim c → y.x e c = 0 := by
  have key : ∀ n c, j < K.dim c → K.dim a ≤ K.dim c + n → ∀ e, y.x e c = 0 := by
    intro n
    induction n with
    | zero =>
      intro c hj hc e
      by_cases hca : c = a
      · subst hca
        have h1 := y.halves_eq c fun b hb => by
          have h2 := hle true b (by omega)
          rw [atomX_gt true (by omega)] at h2
          omega
        have h2 := h0 hj
        cases e
        · exact h2
        · rw [h1, h2]
      · have h1 := hle e c hj
        rw [atomX_eq_zero e (by omega) hca] at h1
        omega
    | succ n ih =>
      intro c hj hc e
      rcases Nat.lt_or_ge (K.dim c) (K.dim a) with hd | hd
      · have h1 := y.halves_eq c fun b hb => ih b (by omega) (by omega) true
        have h2 := atomX_disj hd
        have h3 := hle true c hj
        have h4 := hle false c hj
        cases e <;> omega
      · exact ih c hj (by omega) e
  exact fun e c hc => key (K.dim a) c hc (Nat.le_add_left _ _) e

/-- If a sum of two arrows is an atom above dimension `j`, one of the two is zero there. -/
theorem atom_split {y z : K.Cell} {a : K.B} {j : ℕ}
    (h : ∀ e c, j < K.dim c → y.x e c + z.x e c = K.atomX a e c) :
    (∀ e c, j < K.dim c → y.x e c = 0) ∨ (∀ e c, j < K.dim c → z.x e c = 0) := by
  by_cases hy : j < K.dim a → y.x false a = 0
  · refine Or.inl (eq_zero_of_le_atomX (a := a) (fun e c hc => ?_) hy)
    have := h e c hc
    omega
  · obtain ⟨hj, hne⟩ := Classical.not_imp.1 hy
    refine Or.inr (eq_zero_of_le_atomX (a := a) (fun e c hc => ?_) fun _ => ?_)
    · have := h e c hc
      omega
    · have := h false a hj
      rw [atomX_self] at this
      omega

/-- At most one atom of dimension above `s`, and that one only once. -/
def Few (s : ℕ) (m : K.B → ℕ) : Prop :=
  (∀ b, m b ≠ 0 → K.dim b ≤ s) ∨
    ∃ a, s < K.dim a ∧ m a = 1 ∧ ∀ b, b ≠ a → m b ≠ 0 → K.dim b ≤ s

theorem few_zero (s : ℕ) : Few s (0 : K.B → ℕ) := Or.inl fun _ h => absurd rfl h

theorem few_single (s : ℕ) (b : K.B) : Few s (Pi.single b 1 : K.B → ℕ) := by
  rcases Nat.lt_or_ge s (K.dim b) with h | h
  · refine Or.inr ⟨b, h, Pi.single_eq_same b 1, fun c hc h0 => ?_⟩
    exact absurd (Pi.single_eq_of_ne hc 1) h0
  · refine Or.inl fun c h0 => ?_
    by_cases hc : c = b
    · rw [hc]
      exact h
    · exact absurd (Pi.single_eq_of_ne hc 1) h0

theorem few_single_add {s : ℕ} {a : K.B} {w : K.B → ℕ} (ha : s < K.dim a)
    (hw : ∀ b, w b ≠ 0 → K.dim b = s) : Few s (Pi.single a 1 + w) := by
  refine Or.inr ⟨a, ha, ?_, fun b hb h0 => ?_⟩
  · have h1 : w a = 0 := by
      by_contra h1
      have := hw a h1
      omega
    rw [Pi.add_apply, Pi.single_eq_same, h1]
  · rw [Pi.add_apply, Pi.single_eq_of_ne hb, zero_add] at h0
    exact (hw b h0).le

theorem Few.left {s : ℕ} {m m' : K.B → ℕ} (h : Few s (m + m')) : Few s m := by
  have hle : ∀ b, m b ≠ 0 → (m + m') b ≠ 0 := by
    intro b hb h0
    rw [Pi.add_apply] at h0
    omega
  rcases h with h | ⟨a, ha, h1, h2⟩
  · exact Or.inl fun b hb => h b (hle b hb)
  · by_cases h0 : m a = 0
    · refine Or.inl fun b hb => h2 b (fun hba => hb ?_) (hle b hb)
      rw [hba]
      exact h0
    · refine Or.inr ⟨a, ha, ?_, fun b hba hb => h2 b hba (hle b hb)⟩
      rw [Pi.add_apply] at h1
      omega

theorem Few.right {s : ℕ} {m m' : K.B → ℕ} (h : Few s (m + m')) : Few s m' := by
  rw [add_comm] at h
  exact h.left

/-- What the arrow is above dimension `s`: nothing or one atom. -/
theorem Few.above {s : ℕ} {x : K.Cell} {m : K.B → ℕ} (hf : Few s m) (hx : Above s x m) :
    (∀ e c, s < K.dim c → x.x e c = 0) ∨
      ∃ a, s < K.dim a ∧ ∀ e c, s < K.dim c → x.x e c = K.atomX a e c := by
  rcases hf with hf | ⟨a, ha, h1, h2⟩
  · refine Or.inl fun e c hc => ?_
    rw [hx.eq e c hc.le]
    exact comb_eq_zero fun b hb => atomX_gt e ((hf b hb).trans_lt hc)
  · refine Or.inr ⟨a, ha, fun e c hc => ?_⟩
    obtain ⟨w, rfl⟩ := exists_single_add (m := m) (b := a) (by omega)
    have hw : w a = 0 := by
      rw [Pi.add_apply, Pi.single_eq_same] at h1
      omega
    have h3 : K.comb w e c = 0 := by
      refine comb_eq_zero fun b hb => ?_
      have hba : b ≠ a := fun h4 => hb (h4 ▸ hw)
      refine atomX_gt e ((h2 b hba ?_).trans_lt hc)
      rw [Pi.add_apply, Pi.single_eq_of_ne hba, zero_add]
      exact hb
    rw [hx.eq e c hc.le, comb_add, comb_single, h3, add_zero]

/-- If both factors of `y #_j z` have something above dimension `j`, then `j ≤ s`. -/
theorem le_of_not_trivial {s j : ℕ} {y z : K.Cell} {h} {m : K.B → ℕ} (hf : Few s m)
    (hx : Above s (Cell.comp j y z h) m) (hy : ¬∀ e c, j < K.dim c → y.x e c = 0)
    (hz : ¬∀ e c, j < K.dim c → z.x e c = 0) : j < s := by
  by_contra hj
  rcases hf.above hx with h0 | ⟨a, -, h0⟩
  · refine hy fun e c hc => ?_
    have := h0 e c (by omega)
    rw [Cell.comp_gt h e hc] at this
    omega
  · have h1 : ∀ e c, j < K.dim c → y.x e c + z.x e c = K.atomX a e c := by
      intro e c hc
      rw [← Cell.comp_gt h e hc, h0 e c (by omega)]
    rcases atom_split h1 with h1 | h1
    · exact hy h1
    · exact hz h1

/-- The atoms of a composite are those of the first and those of the second factor. -/
theorem exists_split {s j : ℕ} {y z : K.Cell} {h} {m : K.B → ℕ} (hj : j < s) (hf : Few s m)
    (hx : Above s (Cell.comp j y z h) m) : ∃ p q, m = p + q ∧ Above s y p ∧ Above s z q := by
  have key : ∃ p q, Above s y p ∧ Above s z q := by
    rcases hf.above hx with h0 | ⟨a, ha, h0⟩
    · have h1 : ∀ e c, s < K.dim c → y.x e c = 0 ∧ z.x e c = 0 := by
        intro e c hc
        have := h0 e c hc
        rw [Cell.comp_gt h e (by omega)] at this
        omega
      obtain ⟨p, -, hp⟩ := above_of_zero fun e c hc => (h1 e c hc).1
      obtain ⟨q, -, hq⟩ := above_of_zero fun e c hc => (h1 e c hc).2
      exact ⟨p, q, hp, hq⟩
    · have h1 : ∀ e c, s < K.dim c → y.x e c + z.x e c = K.atomX a e c := by
        intro e c hc
        rw [← Cell.comp_gt h e (by omega), h0 e c hc]
      rcases atom_split h1 with h2 | h2
      · obtain ⟨p, -, hp⟩ := above_of_zero h2
        obtain ⟨q, -, hq⟩ := above_of_atom (x := z) ha fun e c hc => by
          rw [← h1 e c hc, h2 e c hc, zero_add]
        exact ⟨p, _, hp, hq⟩
      · obtain ⟨q, -, hq⟩ := above_of_zero h2
        obtain ⟨p, -, hp⟩ := above_of_atom (x := y) ha fun e c hc => by
          rw [← h1 e c hc, h2 e c hc, add_zero]
        exact ⟨_, q, hp, hq⟩
  obtain ⟨p, q, hp, hq⟩ := key
  exact ⟨p, q, hx.unique (hp.comp hq hj h), hp, hq⟩

/-- **Steiner's Proposition 5.2(iii)**: if `a` gives nothing to `b` in dimension `s`, the composite
of an arrow over `a` and an arrow over `b` contains both atoms completely in dimension `s`. -/
theorem above_swap {s : ℕ} {y z : K.Cell} {h} {a b : K.B}
    (hy : Above (s + 1) y (Pi.single a 1)) (hz : Above (s + 1) z (Pi.single b 1))
    (hno : ∀ c, K.dim c = s → K.atomX a true c = 0 ∨ K.atomX b false c = 0) :
    ∃ w : K.B → ℕ, (∀ c, w c ≠ 0 → K.dim c = s) ∧
      Above s (Cell.comp s y z h) (Pi.single b 1 + (Pi.single a 1 + w)) := by
  have ha : s + 1 ≤ K.dim a := hy.dim_le a (by rw [Pi.single_eq_same]; exact one_ne_zero)
  have hb : s + 1 ≤ K.dim b := hz.dim_le b (by rw [Pi.single_eq_same]; exact one_ne_zero)
  have hw : ∀ c, (if K.dim c = s then y.x false c - K.atomX a false c - K.atomX b false c
      else 0) ≠ 0 → K.dim c = s := by
    intro c hc
    by_contra hne
    exact hc (ite_eq_right hne)
  refine ⟨fun c => if K.dim c = s then y.x false c - K.atomX a false c - K.atomX b false c
    else 0, hw, ?_, ?_⟩
  · intro c hc
    by_cases hcb : c = b
    · rw [hcb]
      omega
    · by_cases hca : c = a
      · rw [hca]
        omega
      · refine (hw c fun h0 => hc ?_).ge
        rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne hcb, Pi.single_eq_of_ne hca, zero_add,
          zero_add]
        exact h0
  · intro e c hc
    rw [comb_add, comb_add, comb_single, comb_single, comb_flat hw e hc]
    rcases Nat.eq_or_lt_of_le hc with h' | h'
    · have h1 := hy.sub_eq (a := c) (by omega)
      have h2 := hz.sub_eq (a := c) (by omega)
      rw [comb_single, comb_single] at h1 h2
      have h3 := atomX_disj (b := a) (a := c) (by omega)
      have h4 := atomX_disj (b := b) (a := c) (by omega)
      have h5 := hno c h'.symm
      have h6 := (Cell.glue_iff.1 h c).2 h'.symm
      rw [ite_eq_left h'.symm]
      cases e
      · rw [Cell.comp_false h h'.symm]
        omega
      · rw [Cell.comp_true h h'.symm]
        omega
    · rw [ite_eq_right (by omega), Cell.comp_gt h e h', hy.eq e c h', hz.eq e c h', comb_single,
        comb_single, add_zero, add_comm]

end DirCx

end HenryConjecture641.Lib
