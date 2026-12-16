/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Brin2vKazhdan.Generators

/-!
# A spreading family in `2V`

The cell with address `[false, true, false, false]` on tape one and `[false, false, false]` on tape two is so small that
each generator `halfGen s` either fixes it pointwise or moves it by one prefix replacement to a disjoint rectangle
(`halfGen_cell`). It is also disjoint from both rectangles of `extraSwitch`. Inside this cell there are `2 ^ r` smaller
rectangles, with the addresses `i` of length `r`; the element `q i` of the spreading family exchanges the `i`-th one with
the half `[true]`. The programs `insertWord i`, which insert the word `i` behind a first letter, have length linear in
the length of `i`, and conjugate one fixed exchange into `q i`.

The result is `exists_spreadingFamily`.
-/

@[expose] public section

set_option autoImplicit false

namespace Brin2vKazhdan

/-! ### More about words -/

theorem WordLE.inv {ι G : Type*} [Group G] {gen : ι → G} (hinv : ∀ i, gen i * gen i = 1) {n : ℕ}
    {g : G} (h : WordLE gen n g) : WordLE gen n g⁻¹ := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w.reverse, by rwa [List.length_reverse],
    eq_inv_of_mul_eq_one_left (prod_reverse_mul_prod hinv w)⟩

theorem WordLE.conj {ι G : Type*} [Group G] {gen : ι → G} (hinv : ∀ i, gen i * gen i = 1) {n k : ℕ}
    {c g : G} (hc : WordLE gen n c) (hg : WordLE gen k g) :
    WordLE gen (n + k + n) (c * g * c⁻¹) := (hc.mul hg).mul (hc.inv hinv)

theorem WordLE.enlarge {G σ : Type*} [Group G] {k : σ → G} {n : ℕ} {h : G} (hh : WordLE k n h)
    (g : G) : WordLE (withExtra g k) n h := by
  obtain ⟨w, hw, rfl⟩ := hh
  refine ⟨w.map some, by rwa [List.length_map], ?_⟩
  rw [List.map_map]
  exact congrArg List.prod (List.map_congr_left fun s _ ↦ rfl)

/-! ### Inserting a word -/

/-- Insert the letter `b` behind the first letter `false`. -/
noncomputable def insertLetter : Bool → brinTwoV
  | false => magnifier
  | true => exch [false, false] [] [false, true] [] * magnifier

theorem insertLetter_spec (b : Bool) :
    ReplacesPrefixes (insertLetter b).1 [false] [] [false, b] [] := by
  cases b with
  | false => exact magnifier_zero
  | true => exact magnifier_zero.comp (exch_left (disjoint_of_decide [] [] (by decide)))

/-- Insert the word `i` behind the first letter `false`. -/
noncomputable def insertWord (i : List Bool) : brinTwoV := (i.map insertLetter).prod

theorem insertWord_cons (b : Bool) (i : List Bool) :
    insertWord (b :: i) = insertLetter b * insertWord i := by
  rw [insertWord, List.map_cons, List.prod_cons, insertWord]

theorem insertWord_spec (i : List Bool) :
    ReplacesPrefixes (insertWord i).1 [false] [] (false :: i) [] := by
  induction i with
  | nil => exact mapsRect_one [false] []
  | cons b i ih =>
    rw [insertWord_cons]
    exact ih.comp ((insertLetter_spec b).append i [])

/-- The program that inserts `i` inside a rectangle of the half `[false]` has length linear in that of `i`. -/
theorem exists_wordLE_insert (a b : List Bool) :
    ∃ n, ∀ i, WordLE halfGen (n * i.length) (inside (false :: a) b (insertWord i)) := by
  have h1 : ∀ c, ∃ n, WordLE halfGen n (inside (false :: a) b (insertLetter c)) := by
    intro c
    have e : inside (false :: a) b (insertLetter c) = half false (inside a b (insertLetter c)) :=
      inside_append [false] [] a b (insertLetter c)
    rw [e]
    exact exists_wordLE_halfGen _
  obtain ⟨n, hn⟩ := exists_wordLE_forall h1
  refine ⟨n, fun i ↦ ?_⟩
  induction i with
  | nil =>
    have e : inside (false :: a) b (insertWord []) = 1 := map_one (inside (false :: a) b)
    rw [e]
    exact wordLE_one halfGen _
  | cons c i ih =>
    rw [insertWord_cons, map_mul]
    exact ((hn c).mul ih).mono (le_of_eq (by rw [List.length_cons]; ring))

/-! ### The cell -/

theorem disjoint_append_left {p q a b : List Bool} (h : Disjoint (rect p q) (rect a b))
    (c d : List Bool) : Disjoint (rect (p ++ c) (q ++ d)) (rect a b) :=
  Set.disjoint_left.2 fun _ hx hx' ↦ Set.disjoint_left.1 h (rect_append_subset p q c d hx) hx'

theorem disjoint_append {p q a b : List Bool} (h : Disjoint (rect p q) (rect a b))
    (c d c' d' : List Bool) : Disjoint (rect (p ++ c) (q ++ d)) (rect (a ++ c') (b ++ d')) :=
  (disjoint_append_left (disjoint_append_left h c d).symm c' d').symm

/-- An exchange with prefixes no longer than those of a rectangle fixes that rectangle pointwise or moves it by one
prefix replacement to a disjoint one. -/
theorem exch_small {p q a b c d : List Bool} (hp : p.length ≤ c.length) (hq : q.length ≤ d.length)
    (ha : a.length ≤ c.length) (hb : b.length ≤ d.length) :
    ReplacesPrefixes (exch p q a b).1 c d c d ∨
      ∃ a' b', ReplacesPrefixes (exch p q a b).1 c d a' b' ∧ Disjoint (rect c d) (rect a' b') := by
  by_cases hd : Disjoint (rect p q) (rect a b)
  · by_cases h1 : p <+: c ∧ q <+: d
    · obtain ⟨⟨c', rfl⟩, ⟨d', rfl⟩⟩ := h1
      exact Or.inr ⟨a ++ c', b ++ d', (exch_left hd).append c' d',
        disjoint_append hd c' d' c' d'⟩
    · by_cases h2 : a <+: c ∧ b <+: d
      · obtain ⟨⟨c', rfl⟩, ⟨d', rfl⟩⟩ := h2
        exact Or.inr ⟨p ++ c', q ++ d', (exch_right hd).append c' d',
          disjoint_append hd.symm c' d' c' d'⟩
      · exact Or.inl (mapsRect_exch_of_disjoint
          (Set.disjoint_left.2 fun x hx hx' ↦ h1 (prefix_of_mem_rect hx' hx hp hq))
          (Set.disjoint_left.2 fun x hx hx' ↦ h2 (prefix_of_mem_rect hx' hx ha hb)))
  · left
    rw [exch_of_not_disjoint hd]
    exact mapsRect_one c d

/-- The address of the cell on tape one. -/
abbrev cellOne : List Bool := [false, true, false, false]

/-- The address of the cell on tape two. -/
abbrev cellTwo : List Bool := [false, false, false]

/-- Each generator of the half `[false]` fixes the cell pointwise or moves it by one prefix replacement to a disjoint
rectangle in that half. -/
theorem halfGen_cell (s : Switch) :
    ReplacesPrefixes (halfGen s).1 cellOne cellTwo cellOne cellTwo ∨
      ∃ a b, ReplacesPrefixes (halfGen s).1 cellOne cellTwo (false :: a) b ∧
        Disjoint (rect cellOne cellTwo) (rect (false :: a) b) := by
  obtain ⟨g, p, q, a, b, hp, hq, ha, hb, -, rfl⟩ := s
  rcases exch_small (c := [true, false, false]) (d := [false, false, false]) hp hq ha hb with
    h | ⟨a', b', h, hd⟩
  · exact Or.inl (h.inside [false] [])
  · refine Or.inr ⟨a', b', h.inside [false] [], ?_⟩
    rcases disjoint_rect_iff.1 hd with h' | h'
    · exact disj_fst (apart_cons h') _ _
    · exact disj_snd h' _ _

/-- The generators of the half `[false]` fix the other half pointwise. -/
theorem halfGen_other (s : Switch) : ReplacesPrefixes (halfGen s).1 [true] [] [true] [] :=
  mapsRect_inside_of_disjoint (disjoint_first (by decide) [] [] []) (switchGen s)

/-- The subrectangles with different addresses of one length are disjoint. -/
theorem disjoint_address (p q b : List Bool) {i j : List Bool} (hlen : i.length = j.length)
    (hne : i ≠ j) : Disjoint (rect (p ++ false :: i) q) (rect (p ++ false :: j) b) := by
  refine disjoint_rect_of_ne q b ?_ fun h ↦ hne ?_
  · rw [List.length_append, List.length_append, List.length_cons, List.length_cons, hlen]
  · exact (List.cons.inj (List.append_cancel_left h)).2

/-- An element which preserves the two rectangles of an exchange, with their labels, commutes with it. -/
theorem commute_exch {g : brinTwoV} {p q a b : List Bool} (h1 : ReplacesPrefixes g.1 p q p q)
    (h2 : ReplacesPrefixes g.1 a b a b) : Commute g (exch p q a b) := by
  have h := exch_conj h1 h2
  exact mul_inv_eq_iff_eq_mul.1 h

/-! ### The family -/

/-- The exchange of the half `[true]` with the subrectangle of the cell at the address `i`. -/
noncomputable def spread (i : List Bool) : brinTwoV := exch [true] [] (cellOne ++ false :: i) (cellTwo ++ [])

theorem disjoint_other_cell (i : List Bool) :
    Disjoint (rect [true] []) (rect (cellOne ++ false :: i) (cellTwo ++ [])) :=
  disj_fst (apart_of_head (by decide : true ≠ false) [] _) _ _

theorem disjoint_quarter_cell (i : List Bool) :
    Disjoint (rect [false, false] []) (rect (cellOne ++ i) (cellTwo ++ [])) :=
  disj_fst (apart_cons (apart_of_head (by decide : false ≠ true) [] _)) _ _

/-- The programs which insert `i` into the cell. -/
theorem insert_cell (i : List Bool) :
    ReplacesPrefixes (inside cellOne cellTwo (insertWord i)).1 (cellOne ++ [false]) (cellTwo ++ [])
      (cellOne ++ false :: i) (cellTwo ++ []) := (insertWord_spec i).inside cellOne cellTwo

theorem insert_cell_fixes {c d : List Bool} (h : Disjoint (rect c d) (rect cellOne cellTwo))
    (i : List Bool) : ReplacesPrefixes (inside cellOne cellTwo (insertWord i)).1 c d c d :=
  mapsRect_inside_of_disjoint h _

theorem conj_spread_nil (i : List Bool) : inside cellOne cellTwo (insertWord i) *
    exch [true] [] (cellOne ++ [false]) (cellTwo ++ []) *
      (inside cellOne cellTwo (insertWord i))⁻¹ = spread i :=
  exch_conj (insert_cell_fixes (disj_fst (apart_of_head (by decide : true ≠ false) [] _) _ _) i)
    (insert_cell i)

/-- The conjugate of the extra switch by `spread i` exchanges the quarter `[false, false]` with the subrectangle. -/
theorem spread_conj_extraSwitch (i : List Bool) : (spread i)⁻¹ * extraSwitch * spread i =
    inside cellOne cellTwo (insertWord i) *
      exch (cellOne ++ [false]) (cellTwo ++ []) [false, false] [] *
        (inside cellOne cellTwo (insertWord i))⁻¹ := by
  have h1 : (spread i)⁻¹ = spread i := exch_inv _ _ _ _
  have h2 : spread i * extraSwitch * (spread i)⁻¹ =
      exch (cellOne ++ false :: i) (cellTwo ++ []) [false, false] [] :=
    exch_conj (exch_left (disjoint_other_cell i))
      (mapsRect_exch_of_disjoint (disj_fst (apart_of_head (by decide : false ≠ true) _ _) _ _)
        (disjoint_quarter_cell (false :: i)))
  have h3 : inside cellOne cellTwo (insertWord i) *
      exch (cellOne ++ [false]) (cellTwo ++ []) [false, false] [] *
        (inside cellOne cellTwo (insertWord i))⁻¹ =
      exch (cellOne ++ false :: i) (cellTwo ++ []) [false, false] [] :=
    exch_conj (insert_cell i) (insert_cell_fixes
      (disj_fst (apart_cons (apart_of_head (by decide : false ≠ true) [] _)) _ _) i)
  rw [h3, ← h2, h1]

/-- What a generator `h` of the half `[false]` does to the family, with addresses written as words. -/
def Follows (h : brinTwoV) (C : ℕ) : Prop :=
  (∀ i, Commute h (spread i)) ∨ ∃ τ : List Bool → brinTwoV,
    (∀ i, τ i * τ i = 1) ∧ (∀ i, WordLE halfGen (C * (i.length + 1)) (τ i)) ∧
    (∀ i, Commute (τ i * h) (spread i)) ∧
    ∀ i j, i.length = j.length → i ≠ j → Commute (τ i) (spread j) ∧ Commute (τ i) (τ j)

theorem Follows.mono {h : brinTwoV} {C C' : ℕ} (H : Follows h C) (hC : C ≤ C') : Follows h C' := by
  rcases H with H | ⟨τ, h1, h2, h3, h4⟩
  · exact Or.inl H
  · exact Or.inr ⟨τ, h1, fun i ↦ (h2 i).mono (Nat.mul_le_mul_right _ hC), h3, h4⟩

theorem length_bound (n k l : ℕ) : n * l + k + n * l ≤ (2 * n + k) * (l + 1) := by
  have h : (2 * n + k) * (l + 1) = n * l + k + n * l + (2 * n + k * l) := by ring
  rw [h]
  exact Nat.le_add_right _ _

theorem exists_follows (s : Switch) : ∃ C, Follows (halfGen s) C := by
  have ho := halfGen_other s
  rcases halfGen_cell s with h | ⟨a, b, h, hd⟩
  · exact ⟨0, Or.inl fun i ↦ commute_exch ho (h.append (false :: i) [])⟩
  -- the rectangles of the involution `τ i`
  obtain ⟨n₁, h₁⟩ := exists_wordLE_insert [true, false, false] cellTwo
  obtain ⟨n₂, h₂⟩ := exists_wordLE_insert a b
  obtain ⟨n₃, h₃⟩ := exists_wordLE_halfGen
    (exch ([true, false, false] ++ [false]) (cellTwo ++ []) (a ++ [false]) (b ++ []))
  have e₃ : half false
      (exch ([true, false, false] ++ [false]) (cellTwo ++ []) (a ++ [false]) (b ++ [])) =
        exch (cellOne ++ [false]) (cellTwo ++ []) ((false :: a) ++ [false]) (b ++ []) :=
    inside_exch [false] [] _ _ _ _
  rw [e₃] at h₃
  have hτo : ∀ i, ReplacesPrefixes
      (exch (cellOne ++ false :: i) (cellTwo ++ []) ((false :: a) ++ false :: i) (b ++ [])).1
        [true] [] [true] [] := fun i ↦
    mapsRect_exch_of_disjoint (disjoint_other_cell i)
      (disj_fst (apart_of_head (by decide : true ≠ false) [] _) _ _)
  refine ⟨2 * (n₁ + n₂) + n₃, Or.inr ⟨fun i ↦
    exch (cellOne ++ false :: i) (cellTwo ++ []) ((false :: a) ++ false :: i) (b ++ []),
    fun i ↦ exch_mul_self _ _ _ _, fun i ↦ ?_, fun i ↦ ?_, fun i j hlen hne ↦ ⟨?_, ?_⟩⟩⟩
  · -- its length
    have hc : WordLE halfGen ((n₁ + n₂) * i.length)
        (inside cellOne cellTwo (insertWord i) * inside (false :: a) b (insertWord i)) :=
      ((h₁ i).mul (h₂ i)).mono (le_of_eq (by ring))
    have m1 : ReplacesPrefixes
        (inside cellOne cellTwo (insertWord i) * inside (false :: a) b (insertWord i)).1
          (cellOne ++ [false]) (cellTwo ++ []) (cellOne ++ false :: i) (cellTwo ++ []) :=
      ReplacesPrefixes.comp (mapsRect_inside_of_disjoint
        (disjoint_append_left hd [false] []) _) (insert_cell i)
    have m2 : ReplacesPrefixes
        (inside cellOne cellTwo (insertWord i) * inside (false :: a) b (insertWord i)).1
          ((false :: a) ++ [false]) (b ++ []) ((false :: a) ++ false :: i) (b ++ []) :=
      ReplacesPrefixes.comp ((insertWord_spec i).inside (false :: a) b)
        (insert_cell_fixes (disjoint_append_left hd.symm (false :: i) []) i)
    have h := hc.conj halfGen_mul_self h₃
    rw [exch_conj m1 m2] at h
    exact h.mono (length_bound _ _ _)
  · -- it undoes `halfGen s` near the address `i`
    exact commute_exch (ReplacesPrefixes.comp ho (hτo i))
      (ReplacesPrefixes.comp (h.append (false :: i) [])
        (exch_right (disjoint_append hd (false :: i) [] (false :: i) [])))
  · -- it does not touch the other addresses
    exact commute_exch (hτo i) (mapsRect_exch_of_disjoint
      (disjoint_address _ _ _ hlen.symm hne.symm) (disjoint_append hd _ _ _ _))
  · exact commute_exch
      (mapsRect_exch_of_disjoint (disjoint_address _ _ _ hlen.symm hne.symm)
        (disjoint_append hd _ _ _ _))
      (mapsRect_exch_of_disjoint (disjoint_append hd.symm _ _ _ _)
        (disjoint_address _ _ _ hlen.symm hne.symm))

/-- **The spreading family of `2V`.** -/
theorem exists_spreadingFamily : ∃ C, SpreadingFamily extraSwitch halfGen C := by
  obtain ⟨n, hn⟩ := exists_wordLE_insert [true, false, false] cellTwo
  obtain ⟨n₁, h₁⟩ := exists_wordLE_withExtra (exch [true] [] (cellOne ++ [false]) (cellTwo ++ []))
  obtain ⟨n₂, h₂⟩ := exists_wordLE_halfGen
    (exch ([true, false, false] ++ [false]) (cellTwo ++ []) [false] [])
  have e₂ : half false (exch ([true, false, false] ++ [false]) (cellTwo ++ []) [false] []) =
      exch (cellOne ++ [false]) (cellTwo ++ []) [false, false] [] := inside_exch [false] [] _ _ _ _
  rw [e₂] at h₂
  choose c hc using exists_follows
  obtain ⟨B, hB⟩ := (Set.finite_range c).bddAbove
  refine ⟨(2 * n + n₁) + (2 * n + n₂) + B, fun r ↦ ⟨fun i ↦ spread (List.ofFn i),
    fun i ↦ ?_, fun i ↦ ?_, fun s ↦ ?_⟩⟩
  · have h := ((hn (List.ofFn i)).enlarge extraSwitch).conj withExtra_mul_self h₁
    rw [List.length_ofFn] at h
    have h' := h.mono (length_bound n n₁ r)
    have h'' := h'.mono (Nat.mul_le_mul_right (r + 1)
      (show 2 * n + n₁ ≤ (2 * n + n₁) + (2 * n + n₂) + B by omega))
    have e := conj_spread_nil (List.ofFn i)
    show WordLE (withExtra extraSwitch halfGen) _ (spread (List.ofFn i))
    rw [← e]
    exact h''
  · have h := (hn (List.ofFn i)).conj halfGen_mul_self h₂
    rw [List.length_ofFn] at h
    have h' := h.mono (length_bound n n₂ r)
    have h'' := h'.mono (Nat.mul_le_mul_right (r + 1)
      (show 2 * n + n₂ ≤ (2 * n + n₁) + (2 * n + n₂) + B by omega))
    have e := spread_conj_extraSwitch (List.ofFn i)
    show WordLE halfGen _ ((spread (List.ofFn i))⁻¹ * extraSwitch * spread (List.ofFn i))
    rw [e]
    exact h''
  · have hle : c s ≤ (2 * n + n₁) + (2 * n + n₂) + B :=
      (hB (Set.mem_range_self s)).trans (Nat.le_add_left _ _)
    rcases (hc s).mono hle with H | ⟨τ, t1, t2, t3, t4⟩
    · exact Or.inl fun i ↦ H (List.ofFn i)
    · refine Or.inr ⟨fun i ↦ τ (List.ofFn i), fun i ↦ t1 _, fun i ↦ ?_, fun i ↦ t3 _,
        fun i j hij ↦ t4 _ _ ?_ fun h ↦ hij (List.ofFn_injective h)⟩
      · have h := t2 (List.ofFn i)
        rw [List.length_ofFn] at h
        exact h
      · rw [List.length_ofFn, List.length_ofFn]

end Brin2vKazhdan
