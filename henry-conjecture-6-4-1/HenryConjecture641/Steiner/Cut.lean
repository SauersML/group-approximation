/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.Steiner.Atoms

/-!
# Cutting an arrow of `νK` in two

`Above s x m` says: in all dimensions from `s` on, the arrow `x` is the sum of the atoms in the
multiset `m`. This is Steiner's congruence modulo `(µK)_{s-1}` (arXiv:math/0403237, 5.1). The main
results are his Proposition 5.1 in the form with two factors (`exists_cut`), Proposition 5.2
(`above_of_zero`, `above_of_atom`) and Proposition 5.8 (`comp_unique`).
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

namespace DirCx

variable {K : DirCx}

/-! ### Sums of atoms -/

variable (K) in
/-- The sum of the atoms in `m`. -/
def comb (m : K.B → ℕ) (e : Bool) (a : K.B) : ℕ := ∑ b, m b * K.atomX b e a

theorem comb_add (m m' : K.B → ℕ) (e : Bool) (a : K.B) :
    K.comb (m + m') e a = K.comb m e a + K.comb m' e a := by
  simp only [comb, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem comb_eq_zero {m : K.B → ℕ} {e : Bool} {a : K.B} (h : ∀ b, m b ≠ 0 → K.atomX b e a = 0) :
    K.comb m e a = 0 := by
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : m b = 0
  · rw [hb, zero_mul]
  · rw [h b hb, mul_zero]

theorem comb_zero (e : Bool) (a : K.B) : K.comb 0 e a = 0 :=
  comb_eq_zero fun _ hb => absurd rfl hb

theorem comb_single (b : K.B) (e : Bool) (a : K.B) :
    K.comb (Pi.single b 1) e a = K.atomX b e a := by
  simp [comb, Pi.single_apply]

theorem bdz_comb (m : K.B → ℕ) (e : Bool) (a : K.B) :
    K.bdz (fun c => (K.comb m e c : ℤ)) a = (K.comb m true a : ℤ) - K.comb m false a := by
  have h1 : (fun c => (K.comb m e c : ℤ)) = fun c => ∑ b, (m b : ℤ) * (K.atomX b e c : ℤ) := by
    funext c
    simp only [comb, Nat.cast_sum, Nat.cast_mul]
  rw [h1, K.bdz_sum (fun b => (m b : ℤ)) (fun b c => (K.atomX b e c : ℤ)) a]
  simp only [bdz_atomX, comb, Nat.cast_sum, Nat.cast_mul, mul_sub, Finset.sum_sub_distrib]

theorem atomX_aug (hK : K.Good) (b : K.B) (e : Bool) :
    ∑ a with K.dim a = 0, K.atomX b e a = 1 := (atom hK b).aug e

theorem comb_aug (hK : K.Good) (m : K.B → ℕ) (e : Bool) :
    ∑ a with K.dim a = 0, K.comb m e a = ∑ b, m b := by
  simp only [comb]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, atomX_aug hK, mul_one]

theorem atomX_eq_zero {b a : K.B} (e : Bool) (h : K.dim b ≤ K.dim a) (hne : a ≠ b) :
    K.atomX b e a = 0 := by
  rcases Nat.eq_or_lt_of_le h with h' | h'
  · rw [atomX_top e h'.symm, ite_eq_right hne]
  · exact atomX_gt e h'

/-- Atoms of dimension `s` have nothing above `s`. -/
theorem comb_flat {s : ℕ} {w : K.B → ℕ} (hw : ∀ b, w b ≠ 0 → K.dim b = s) (e : Bool) {a : K.B}
    (ha : s ≤ K.dim a) : K.comb w e a = w a := by
  rw [comb, Finset.sum_eq_single a]
  · rw [atomX_self, mul_one]
  · intro b _ hba
    by_cases hb : w b = 0
    · rw [hb, zero_mul]
    · rw [atomX_eq_zero e (by rw [hw b hb]; exact ha) hba.symm, mul_zero]
  · exact fun h => absurd (Finset.mem_univ a) h

/-- A multiset that contains `b` is `b` and a rest. -/
theorem exists_single_add {m : K.B → ℕ} {b : K.B} (hb : m b ≠ 0) :
    ∃ m' : K.B → ℕ, m = Pi.single b 1 + m' := by
  refine ⟨fun c => m c - (Pi.single b 1 : K.B → ℕ) c, funext fun c => ?_⟩
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs with h
  · subst h
    omega
  · omega

theorem size_add (m m' : K.B → ℕ) : ∑ b, (m + m') b = ∑ b, m b + ∑ b, m' b := by
  simp only [Pi.add_apply, Finset.sum_add_distrib]

theorem size_single (b : K.B) : ∑ c, (Pi.single b 1 : K.B → ℕ) c = 1 := by
  simp [Pi.single_apply]

theorem size_pos {m : K.B → ℕ} (h : m ≠ 0) : 0 < ∑ b, m b := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 h
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hb)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))

theorem eq_zero_of_size {m : K.B → ℕ} (h : ∑ b, m b = 0) : m = 0 := by
  by_contra hne
  exact absurd h (size_pos hne).ne'

theorem eq_single_of_size {m : K.B → ℕ} (h : ∑ b, m b = 1) : ∃ b, m = Pi.single b 1 := by
  have hne : m ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hne
  obtain ⟨m', rfl⟩ := exists_single_add hb
  rw [size_add, size_single] at h
  refine ⟨b, ?_⟩
  rw [eq_zero_of_size (m := m') (by omega), add_zero]

/-! ### The congruence -/

/-- From dimension `s` on, `x` is the sum of the atoms in `m`, all of dimension at least `s`. -/
structure Above (s : ℕ) (x : K.Cell) (m : K.B → ℕ) : Prop where
  dim_le : ∀ b, m b ≠ 0 → s ≤ K.dim b
  eq : ∀ e a, s ≤ K.dim a → x.x e a = K.comb m e a

theorem above_zero {s : ℕ} {x : K.Cell} (h : ∀ e a, s ≤ K.dim a → x.x e a = 0) : Above s x 0 where
  dim_le _ hb := absurd rfl hb
  eq e a ha := by rw [h e a ha, comb_zero]

theorem Above.eq_zero {s : ℕ} {x : K.Cell} (h : Above s x 0) (e : Bool) {a : K.B}
    (ha : s ≤ K.dim a) : x.x e a = 0 := by
  rw [h.eq e a ha, comb_zero]

theorem above_cut {s k : ℕ} (e : Bool) (x : K.Cell) (hk : k < s) : Above s (x.cut e k) 0 :=
  above_zero fun e' _ ha => Cell.cut_gt x e' (by omega)

theorem above_atom (hK : K.Good) {s : ℕ} {b : K.B} (h : s ≤ K.dim b) :
    Above s (atom hK b) (Pi.single b 1) where
  dim_le c hc := by
    have : c = b := by
      by_contra hne
      exact hc (Pi.single_eq_of_ne hne 1)
    rw [this]
    exact h
  eq e a _ := (comb_single b e a).symm

theorem Above.comp {s k : ℕ} {x y : K.Cell} {m m' : K.B → ℕ} (hx : Above s x m)
    (hy : Above s y m') (hk : k < s) (h) : Above s (x.comp k y h) (m + m') where
  dim_le b hb := by
    by_cases h0 : m b = 0
    · refine hy.dim_le b fun h1 => hb ?_
      rw [Pi.add_apply, h0, h1]
    · exact hx.dim_le b h0
  eq e a ha := by
    rw [Cell.comp_gt h e (by omega), comb_add, hx.eq e a ha, hy.eq e a ha]

/-- The coefficients one dimension lower are known up to a common summand. -/
theorem Above.sub_eq {s : ℕ} {x : K.Cell} {m : K.B → ℕ} (hx : Above s x m) {a : K.B}
    (ha : s ≤ K.dim a + 1) :
    (x.x true a : ℤ) - x.x false a = (K.comb m true a : ℤ) - K.comb m false a := by
  rw [← x.bdz_eq true, ← bdz_comb m true]
  exact K.bdz_congr fun b hb => congrArg Nat.cast (hx.eq true b (by omega))

/-- Atoms of lower dimension do not count. -/
theorem Above.mono {s t : ℕ} {x : K.Cell} {m w : K.B → ℕ} (h : Above s x (m + w)) (hst : s ≤ t)
    (hm : ∀ b, m b ≠ 0 → t ≤ K.dim b) (hw : ∀ b, w b ≠ 0 → K.dim b < t) : Above t x m where
  dim_le := hm
  eq e a ha := by
    rw [h.eq e a (hst.trans ha), comb_add,
      comb_eq_zero (m := w) fun b hb => atomX_gt e ((hw b hb).trans_le ha), add_zero]

/-- The atoms above `s` are determined by the arrow. -/
theorem Above.unique {s : ℕ} {x : K.Cell} {m m' : K.B → ℕ} (h : Above s x m)
    (h' : Above s x m') : m = m' := by
  have key : ∀ n b, K.top ≤ K.dim b + n → m b = m' b := by
    intro n
    induction n with
    | zero =>
      intro b hb
      exact absurd (dim_lt_top b) (not_lt.2 hb)
    | succ n ih =>
      intro b hb
      by_cases hs : s ≤ K.dim b
      · have e1 : K.comb m true b = K.comb m' true b :=
          (h.eq true b hs).symm.trans (h'.eq true b hs)
        have e2 : ∑ c ∈ Finset.univ.erase b, m c * K.atomX c true b =
            ∑ c ∈ Finset.univ.erase b, m' c * K.atomX c true b := by
          refine Finset.sum_congr rfl fun c hc => ?_
          rcases Nat.lt_or_ge (K.dim b) (K.dim c) with hd | hd
          · rw [ih c (by omega)]
          · rw [atomX_eq_zero true hd (Finset.ne_of_mem_erase hc).symm, mul_zero, mul_zero]
        rw [comb, comb,
          ← Finset.add_sum_erase _ (fun c => m c * K.atomX c true b) (Finset.mem_univ b),
          ← Finset.add_sum_erase _ (fun c => m' c * K.atomX c true b) (Finset.mem_univ b), e2,
          atomX_self] at e1
        omega
      · have h1 : m b = 0 := by
          by_contra h0
          exact hs (h.dim_le b h0)
        have h2 : m' b = 0 := by
          by_contra h0
          exact hs (h'.dim_le b h0)
        rw [h1, h2]
  exact funext fun b => key K.top b (Nat.le_add_left _ _)

/-- Steiner's Proposition 5.2(i): one step further down, for an arrow with nothing above `s`. -/
theorem above_of_zero {s : ℕ} {x : K.Cell} (h : ∀ e a, s < K.dim a → x.x e a = 0) :
    ∃ w : K.B → ℕ, (∀ b, w b ≠ 0 → K.dim b = s) ∧ Above s x w := by
  have hw : ∀ b, (if K.dim b = s then x.x false b else 0) ≠ 0 → K.dim b = s := by
    intro b hb
    by_contra hne
    exact hb (ite_eq_right hne)
  refine ⟨fun b => if K.dim b = s then x.x false b else 0, hw, fun b hb => (hw b hb).ge, ?_⟩
  intro e a ha
  rw [comb_flat hw e ha]
  rcases Nat.eq_or_lt_of_le ha with h' | h'
  · have := x.halves_eq a fun b hb => h true b (by omega)
    rw [ite_eq_left h'.symm]
    cases e
    · rfl
    · exact this
  · rw [ite_eq_right (by omega), h e a h']

/-- Steiner's Proposition 5.2(ii): one step further down, for an arrow with one atom above `s`. -/
theorem above_of_atom {s : ℕ} {x : K.Cell} {a : K.B} (ha : s < K.dim a)
    (h : ∀ e c, s < K.dim c → x.x e c = K.atomX a e c) :
    ∃ w : K.B → ℕ, (∀ b, w b ≠ 0 → K.dim b = s) ∧ Above s x (Pi.single a 1 + w) := by
  have hw : ∀ b, (if K.dim b = s then x.x false b - K.atomX a false b else 0) ≠ 0 →
      K.dim b = s := by
    intro b hb
    by_contra hne
    exact hb (ite_eq_right hne)
  refine ⟨fun b => if K.dim b = s then x.x false b - K.atomX a false b else 0, hw, ?_, ?_⟩
  · intro b hb
    by_cases hba : b = a
    · rw [hba]
      exact ha.le
    · refine (hw b fun h0 => hb ?_).ge
      rw [Pi.add_apply, Pi.single_eq_of_ne hba, zero_add]
      exact h0
  · intro e c hc
    rw [comb_add, comb_single, comb_flat hw e hc]
    rcases Nat.eq_or_lt_of_le hc with h' | h'
    · have h1 : (x.x true c : ℤ) - x.x false c = (K.atomX a true c : ℤ) - K.atomX a false c := by
        rw [← x.bdz_eq true, ← bdz_atomX a true]
        exact K.bdz_congr fun b hb => congrArg Nat.cast (h true b (by omega))
      have h2 := atomX_disj (b := a) (a := c) (by omega)
      rw [ite_eq_left h'.symm]
      cases e <;> omega
    · rw [ite_eq_right (by omega), h e c h', add_zero]

/-! ### The cut -/

/-- Two rows, one for each half. -/
def pair (u v : K.B → ℕ) : Bool → K.B → ℕ
  | false => u
  | true => v

variable (K) in
/-- `x` below dimension `r`, the rows `p` in dimension `r`, `u` above. -/
def patchX (r : ℕ) (x p u : Bool → K.B → ℕ) (e : Bool) (a : K.B) : ℕ :=
  if K.dim a < r then x e a else if K.dim a = r then p e a else u e a

theorem patchX_lt {r : ℕ} (x p u : Bool → K.B → ℕ) (e : Bool) {a : K.B} (h : K.dim a < r) :
    K.patchX r x p u e a = x e a := ite_eq_left h

theorem patchX_eq {r : ℕ} (x p u : Bool → K.B → ℕ) (e : Bool) {a : K.B} (h : K.dim a = r) :
    K.patchX r x p u e a = p e a := by
  rw [patchX, ite_eq_right (by omega), ite_eq_left h]

theorem patchX_gt {r : ℕ} (x p u : Bool → K.B → ℕ) (e : Bool) {a : K.B} (h : r < K.dim a) :
    K.patchX r x p u e a = u e a := by
  rw [patchX, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- An arrow put together from `x` below `r`, new rows in dimension `r` and atoms above. -/
def patch (r : ℕ) (x : K.Cell) (p : Bool → K.B → ℕ) (m : K.B → ℕ)
    (h1 : ∀ e a, K.dim a + 1 = r →
      K.bdz (fun c => (p e c : ℤ)) a = (x.x true a : ℤ) - x.x false a)
    (h2 : ∀ a, K.dim a = r →
      (p true a : ℤ) - p false a = (K.comb m true a : ℤ) - K.comb m false a)
    (h3 : r = 0 → ∀ e, ∑ b with K.dim b = 0, p e b = 1) : K.Cell where
  x := K.patchX r x.x p (K.comb m)
  aug e := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · refine (Finset.sum_congr rfl fun b hb => ?_).trans (h3 hr e)
      exact patchX_eq _ _ _ e (by rw [dim_eq_zero_of_mem hb, hr])
    · refine (Finset.sum_congr rfl fun b hb => ?_).trans (x.aug e)
      exact patchX_lt _ _ _ e (by rw [dim_eq_zero_of_mem hb]; exact hr)
  bdry e a := by
    change K.bdz (fun b => (K.patchX r x.x p (K.comb m) e b : ℤ)) a = _
    rcases lt_trichotomy (K.dim a + 1) r with hd | hd | hd
    · rw [patchX_lt _ _ _ true (by omega), patchX_lt _ _ _ false (by omega), ← x.bdz_eq e a]
      exact K.bdz_congr fun b hb => congrArg Nat.cast (patchX_lt _ _ _ e (by omega))
    · rw [patchX_lt _ _ _ true (by omega), patchX_lt _ _ _ false (by omega), ← h1 e a hd]
      exact K.bdz_congr fun b hb => congrArg Nat.cast (patchX_eq _ _ _ e (by omega))
    · have h4 : K.bdz (fun b => (K.patchX r x.x p (K.comb m) e b : ℤ)) a =
          (K.comb m true a : ℤ) - K.comb m false a := by
        rw [← bdz_comb m e a]
        exact K.bdz_congr fun b hb => congrArg Nat.cast (patchX_gt _ _ _ e (by omega))
      rw [h4]
      rcases Nat.lt_or_ge r (K.dim a) with hr | hr
      · rw [patchX_gt _ _ _ true hr, patchX_gt _ _ _ false hr]
      · rw [patchX_eq _ _ _ true (by omega), patchX_eq _ _ _ false (by omega), h2 a (by omega)]

/-- **Steiner's Proposition 5.1**, with two factors: if no atom in `m₂` gives anything to an atom in
`m₁` in dimension `r`, the arrow is a composite `x₁ #_r x₂` with `m₁` in the first and `m₂` in the
second factor. -/
theorem exists_cut (hK : K.Good) {r : ℕ} {x : K.Cell} {m₁ m₂ : K.B → ℕ}
    (hx : Above (r + 1) x (m₁ + m₂))
    (hno : ∀ a b c, m₁ a ≠ 0 → m₂ b ≠ 0 → K.dim c = r →
      K.atomX b true c = 0 ∨ K.atomX a false c = 0) :
    ∃ x₁ x₂ h, Cell.comp r x₁ x₂ h = x ∧ Above (r + 1) x₁ m₁ ∧ Above (r + 1) x₂ m₂ := by
  -- the row in the middle, twice
  have hsub : ∀ c, K.dim c = r → (x.x true c : ℤ) - x.x false c =
      (K.comb m₁ true c + K.comb m₂ true c : ℤ) - (K.comb m₁ false c + K.comb m₂ false c) := by
    intro c hc
    have := hx.sub_eq (a := c) (by omega)
    rw [comb_add, comb_add] at this
    omega
  have hpos : ∀ c, K.dim c = r →
      0 ≤ (x.x false c : ℤ) + ((K.comb m₁ true c : ℤ) - K.comb m₁ false c) := by
    intro c hc
    have h1 := hsub c hc
    by_cases h2 : ∀ b, m₂ b ≠ 0 → K.atomX b true c = 0
    · have h3 := comb_eq_zero (m := m₂) (e := true) (a := c) h2
      omega
    · obtain ⟨b, hb⟩ := not_forall.1 h2
      obtain ⟨hb, hb'⟩ := Classical.not_imp.1 hb
      have h3 := comb_eq_zero (m := m₁) (e := false) (a := c) fun a ha =>
        (hno a b c ha hb hc).resolve_left hb'
      omega
  obtain ⟨t, ht⟩ : ∃ t : K.B → ℕ, ∀ c, K.dim c = r →
      (t c : ℤ) = (x.x false c : ℤ) + ((K.comb m₁ true c : ℤ) - K.comb m₁ false c) :=
    ⟨fun c => ((x.x false c : ℤ) + ((K.comb m₁ true c : ℤ) - K.comb m₁ false c)).toNat,
      fun c hc => Int.toNat_of_nonneg (hpos c hc)⟩
  have ht1 : ∀ a, K.dim a + 1 = r →
      K.bdz (fun c => (t c : ℤ)) a = (x.x true a : ℤ) - x.x false a := by
    intro a ha
    rw [K.bdz_congr (v := fun c => (x.x false c : ℤ) +
      ((K.comb m₁ true c : ℤ) - (K.comb m₁ false c : ℤ))) fun c hc => ht c (by omega),
      K.bdz_add, K.bdz_sub, x.bdz_eq, bdz_comb, bdz_comb, sub_self, add_zero]
  have ht3 : r = 0 → ∑ b with K.dim b = 0, t b = 1 := by
    intro hr
    have e1 : ∑ b with K.dim b = 0, (x.x false b : ℤ) = 1 := by exact_mod_cast x.aug false
    have e2 : ∑ b with K.dim b = 0, (K.comb m₁ true b : ℤ) = ∑ b, (m₁ b : ℤ) := by
      exact_mod_cast comb_aug hK m₁ true
    have e3 : ∑ b with K.dim b = 0, (K.comb m₁ false b : ℤ) = ∑ b, (m₁ b : ℤ) := by
      exact_mod_cast comb_aug hK m₁ false
    have e4 : ∑ b with K.dim b = 0, (t b : ℤ) = 1 := by
      rw [Finset.sum_congr rfl fun c hc => ht c (by rw [dim_eq_zero_of_mem hc, hr]),
        Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, e2, e3, sub_self, add_zero]
    exact_mod_cast e4
  let x₁ : K.Cell := patch r x (pair (x.x false) t) m₁
    (fun e a ha => by
      cases e
      · exact x.bdz_eq false a
      · exact ht1 a ha)
    (fun a ha => by
      have h1 := ht a ha
      change (t a : ℤ) - x.x false a = _
      omega)
    (fun hr e => by
      cases e
      · exact x.aug false
      · exact ht3 hr)
  let x₂ : K.Cell := patch r x (pair t (x.x true)) m₂
    (fun e a ha => by
      cases e
      · exact ht1 a ha
      · exact x.bdz_eq true a)
    (fun a ha => by
      have h1 := ht a ha
      have h2 := hsub a ha
      change (x.x true a : ℤ) - t a = _
      omega)
    (fun hr e => by
      cases e
      · exact ht3 hr
      · exact x.aug true)
  have l1 : ∀ e a, K.dim a < r → x₁.x e a = x.x e a := fun e _ ha => patchX_lt _ _ _ e ha
  have l2 : ∀ e a, K.dim a < r → x₂.x e a = x.x e a := fun e _ ha => patchX_lt _ _ _ e ha
  have q1 : ∀ e a, K.dim a = r → x₁.x e a = pair (x.x false) t e a :=
    fun e _ ha => patchX_eq _ _ _ e ha
  have q2 : ∀ e a, K.dim a = r → x₂.x e a = pair t (x.x true) e a :=
    fun e _ ha => patchX_eq _ _ _ e ha
  have g1 : ∀ e a, r < K.dim a → x₁.x e a = K.comb m₁ e a := fun e _ ha => patchX_gt _ _ _ e ha
  have g2 : ∀ e a, r < K.dim a → x₂.x e a = K.comb m₂ e a := fun e _ ha => patchX_gt _ _ _ e ha
  have hglue : Cell.cut true r x₁ = Cell.cut false r x₂ := by
    refine Cell.glue_iff.2 fun a => ⟨fun ha => ⟨?_, ?_⟩, fun ha => ?_⟩
    · rw [l1 true a ha, l2 true a ha]
    · rw [l1 false a ha, l2 false a ha]
    · exact (q1 true a ha).trans (q2 false a ha).symm
  refine ⟨x₁, x₂, hglue, ?_, ⟨?_, fun e a ha => g1 e a ha⟩, ⟨?_, fun e a ha => g2 e a ha⟩⟩
  · ext e a
    rcases lt_trichotomy (K.dim a) r with ha | ha | ha
    · rw [Cell.comp_lt hglue e ha, l1 e a ha]
    · cases e
      · exact (Cell.comp_false hglue ha).trans (q1 false a ha)
      · exact (Cell.comp_true hglue ha).trans (q2 true a ha)
    · rw [Cell.comp_gt hglue e ha, g1 e a ha, g2 e a ha, ← comb_add, hx.eq e a ha]
  · intro b hb
    refine hx.dim_le b fun h0 => hb ?_
    rw [Pi.add_apply] at h0
    omega
  · intro b hb
    refine hx.dim_le b fun h0 => hb ?_
    rw [Pi.add_apply] at h0
    omega

/-- **Steiner's Proposition 5.8**: the factors are determined by the composite and by what they are
above dimension `r`. -/
theorem comp_unique {r : ℕ} {x y x' y' z : K.Cell} {h h'} (e₁ : Cell.comp r x y h = z)
    (e₂ : Cell.comp r x' y' h' = z) (hx : ∀ e a, r < K.dim a → x.x e a = x'.x e a)
    (hy : ∀ e a, r < K.dim a → y.x e a = y'.x e a) : x = x' ∧ y = y' := by
  have e₃ : Cell.comp r x y h = Cell.comp r x' y' h' := e₁.trans e₂.symm
  have ec : ∀ e a, (Cell.comp r x y h).x e a = (Cell.comp r x' y' h').x e a :=
    fun e a => by rw [e₃]
  have g := Cell.glue_iff.1 h
  have g' := Cell.glue_iff.1 h'
  have bx : ∀ a, K.dim a = r →
      (x.x true a : ℤ) - x.x false a = (x'.x true a : ℤ) - x'.x false a := by
    intro a ha
    rw [← x.bdz_eq true, ← x'.bdz_eq true]
    exact K.bdz_congr fun b hb => congrArg Nat.cast (hx true b (by omega))
  constructor
  · ext e a
    rcases lt_trichotomy (K.dim a) r with ha | ha | ha
    · rw [← Cell.comp_lt h e ha, ec, Cell.comp_lt h' e ha]
    · have h1 := ec false a
      rw [Cell.comp_false h ha, Cell.comp_false h' ha] at h1
      have h2 := bx a ha
      cases e <;> omega
    · exact hx e a ha
  · ext e a
    rcases lt_trichotomy (K.dim a) r with ha | ha | ha
    · have h1 := ec e a
      rw [Cell.comp_lt h e ha, Cell.comp_lt h' e ha] at h1
      have h2 := (g a).1 ha
      have h3 := (g' a).1 ha
      cases e
      · rw [← h2.2, ← h3.2, h1]
      · rw [← h2.1, ← h3.1, h1]
    · have h1 := ec false a
      rw [Cell.comp_false h ha, Cell.comp_false h' ha] at h1
      have h2 := bx a ha
      have h3 := ec true a
      rw [Cell.comp_true h ha, Cell.comp_true h' ha] at h3
      have h4 := (g a).2 ha
      have h5 := (g' a).2 ha
      cases e <;> omega
    · exact hy e a ha

end DirCx

end HenryConjecture641.Lib
