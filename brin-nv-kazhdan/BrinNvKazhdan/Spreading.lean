/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BrinNvKazhdan.Generators

/-!
# A spreading family in `nV`

The brick `cell` has two letters behind the half `first [false]` on every tape. So each generator `halfGen s` fixes it
pointwise or moves it by one prefix replacement to a disjoint brick (`halfGen_cell`). It is also disjoint from both
bricks of `extraSwitch`. Inside this cell there are `2 ^ r` smaller bricks, with the addresses `i` of length `r` on
tape `0`; the element `spread i` exchanges the `i`-th one with the half `first [true]`. The programs `insertWord i`,
which insert the word `i` behind a first letter, have length linear in the length of `i`, and conjugate one fixed
exchange into `spread i`.

The result is `exists_spreadingFamily`.
-/

@[expose] public section

set_option autoImplicit false

namespace BrinNvKazhdan

noncomputable section

variable {n : ℕ}

/-! ### More about words -/

theorem WordLE.inv {ι G : Type*} [Group G] {gen : ι → G} (hinv : ∀ i, gen i * gen i = 1) {k : ℕ}
    {g : G} (h : WordLE gen k g) : WordLE gen k g⁻¹ := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w.reverse, by rwa [List.length_reverse],
    eq_inv_of_mul_eq_one_left (prod_reverse_mul_prod hinv w)⟩

theorem WordLE.conj {ι G : Type*} [Group G] {gen : ι → G} (hinv : ∀ i, gen i * gen i = 1) {k l : ℕ}
    {c g : G} (hc : WordLE gen k c) (hg : WordLE gen l g) :
    WordLE gen (k + l + k) (c * g * c⁻¹) := (hc.mul hg).mul (hc.inv hinv)

theorem WordLE.enlarge {G σ : Type*} [Group G] {k : σ → G} {l : ℕ} {h : G} (hh : WordLE k l h)
    (g : G) : WordLE (withExtra g k) l h := by
  obtain ⟨w, hw, rfl⟩ := hh
  refine ⟨w.map some, by rwa [List.length_map], ?_⟩
  rw [List.map_map]
  exact congrArg List.prod (List.map_congr_left fun s _ ↦ rfl)

/-- The program that inserts `i` inside a brick of the half `first [false]` has length linear in that of `i`. -/
theorem exists_wordLE_insert (c : Address (n + 2)) :
    ∃ k, ∀ i, WordLE halfGen (k * i.length) (inside (first [false] ++ c) (insertWord i)) := by
  have h1 : ∀ b : Bool, ∃ k, WordLE halfGen k (inside (first [false] ++ c) (insertLetter b)) := by
    intro b
    rw [← inside_inside]
    exact exists_wordLE_halfGen _
  obtain ⟨k, hk⟩ := exists_wordLE_forall h1
  refine ⟨k, fun i ↦ ?_⟩
  induction i with
  | nil =>
    rw [insertWord, List.map_nil, List.prod_nil, map_one]
    exact wordLE_one halfGen _
  | cons b i ih =>
    rw [insertWord_cons, map_mul]
    exact ((hk b).mul ih).mono (le_of_eq (by rw [List.length_cons]; ring))

/-! ### The cell -/

/-- The words of the cell behind the half `first [false]`: two letters on every tape. -/
def cellTail : Address (n + 2) := fun i ↦ if i = 0 then [true, false] else [false, false]

theorem cellTail_zero : (cellTail : Address (n + 2)) 0 = [true, false] := ite_eq_left rfl

theorem cellTail_of_ne {i : Fin (n + 2)} (h : i ≠ 0) : cellTail i = [false, false] := ite_eq_right h

theorem length_cellTail (i : Fin (n + 2)) : (cellTail i).length = 2 := by
  by_cases h : i = 0
  · exact congrArg List.length ((congrArg cellTail h).trans cellTail_zero)
  · exact congrArg List.length (cellTail_of_ne h)

/-- The address of the cell. -/
abbrev cell : Address (n + 2) := first [false] ++ cellTail

/-- Each generator of the half `first [false]` fixes the cell pointwise or moves it by one prefix replacement to a
disjoint brick in that half. -/
theorem halfGen_cell (s : Switch n) :
    ReplacesPrefixes (halfGen s).1 cell cell ∨ ∃ a : Address (n + 2),
      ReplacesPrefixes (halfGen s).1 cell (first [false] ++ a) ∧
        Disjoint (brick cell) (brick (first [false] ++ a)) := by
  rcases exch_small (p := s.1.1) (a := s.1.2) (c := cellTail)
    (fun i ↦ (s.2.1 i).trans (length_cellTail i).ge)
    (fun i ↦ (s.2.2 i).trans (length_cellTail i).ge) with h | ⟨a, h, hd⟩
  · exact Or.inl (h.inside (first [false]))
  · exact Or.inr ⟨a, h.inside (first [false]), (disjoint_append_iff (first [false])).2 hd⟩

/-- The generators of the half `first [false]` fix the other half pointwise. -/
theorem halfGen_other (s : Switch n) :
    ReplacesPrefixes (halfGen s).1 (first [true]) (first [true]) :=
  inside_fixes disjoint_false_true.symm (switchGen s)

/-- The places with different addresses of one length in a brick are disjoint. -/
theorem disjoint_place (c : Address (n + 2)) {i j : List Bool} (hlen : i.length = j.length)
    (hne : i ≠ j) : Disjoint (brick (c ++ first (false :: i))) (brick (c ++ first (false :: j))) := by
  refine (disjoint_append_iff c).2 (disjoint_first (apart_of_length_eq ?_ fun h ↦ ?_))
  · rw [List.length_cons, List.length_cons, hlen]
  · exact hne (List.cons.inj h).2

theorem disjoint_other_cell (i : List Bool) :
    Disjoint (brick (first [true] : Address (n + 2))) (brick (cell ++ first (false :: i))) :=
  disjoint_append_right (disjoint_true_false cellTail) _

theorem disjoint_quarter_cell :
    Disjoint (brick (first [false] ++ first [false] : Address (n + 2))) (brick cell) := by
  refine (disjoint_append_iff (first [false])).2 (disjoint_of_apart 0 ?_)
  rw [first_zero, cellTail_zero]
  decide

/-! ### The family -/

/-- The exchange of the half `first [true]` with the place of the cell at the address `i`. -/
def spread (i : List Bool) : brinV (n + 2) := exch (first [true]) (cell ++ first (false :: i))

theorem conj_spread_nil (i : List Bool) : inside cell (insertWord i) *
    exch (first [true]) (cell ++ first [false]) * (inside cell (insertWord i))⁻¹ =
      (spread i : brinV (n + 2)) :=
  exch_conj (inside_fixes (disjoint_true_false cellTail) _) ((insertWord_spec i).inside cell)

/-- The conjugate of the extra exchange by `spread i` exchanges a quarter with the place of the cell. -/
theorem spread_conj_extraSwitch (i : List Bool) :
    (spread i : brinV (n + 2))⁻¹ * extraSwitch * spread i = inside cell (insertWord i) *
      exch (cell ++ first [false]) (first [false] ++ first [false]) *
        (inside cell (insertWord i))⁻¹ := by
  have h1 : (spread i : brinV (n + 2))⁻¹ = spread i := exch_inv _ _
  have h2 : spread i * extraSwitch * (spread i)⁻¹ =
      exch (cell ++ first (false :: i)) (first [false] ++ first [false] : Address (n + 2)) :=
    exch_conj (exch_left (disjoint_other_cell i))
      (exch_fixes (disjoint_true_false _).symm (disjoint_append_right disjoint_quarter_cell _))
  have h3 : inside cell (insertWord i) *
      exch (cell ++ first [false]) (first [false] ++ first [false]) *
        (inside cell (insertWord i))⁻¹ =
      exch (cell ++ first (false :: i)) (first [false] ++ first [false] : Address (n + 2)) :=
    exch_conj ((insertWord_spec i).inside cell) (inside_fixes disjoint_quarter_cell _)
  rw [h3, ← h2, h1]

/-- What a generator `h` of the half `first [false]` does to the family, with addresses written as words. -/
def Follows (h : brinV (n + 2)) (C : ℕ) : Prop :=
  (∀ i, Commute h (spread i)) ∨ ∃ τ : List Bool → brinV (n + 2),
    (∀ i, τ i * τ i = 1) ∧ (∀ i, WordLE halfGen (C * (i.length + 1)) (τ i)) ∧
    (∀ i, Commute (τ i * h) (spread i)) ∧
    ∀ i j, i.length = j.length → i ≠ j → Commute (τ i) (spread j) ∧ Commute (τ i) (τ j)

theorem Follows.mono {h : brinV (n + 2)} {C C' : ℕ} (H : Follows h C) (hC : C ≤ C') :
    Follows h C' := by
  rcases H with H | ⟨τ, h1, h2, h3, h4⟩
  · exact Or.inl H
  · exact Or.inr ⟨τ, h1, fun i ↦ (h2 i).mono (Nat.mul_le_mul_right _ hC), h3, h4⟩

theorem length_bound (k m l : ℕ) : k * l + m + k * l ≤ (2 * k + m) * (l + 1) := by
  have h : (2 * k + m) * (l + 1) = k * l + m + k * l + (2 * k + m * l) := by ring
  rw [h]
  exact Nat.le_add_right _ _

theorem exists_follows (s : Switch n) : ∃ C, Follows (halfGen s) C := by
  have ho := halfGen_other s
  rcases halfGen_cell s with h | ⟨a, h, hd⟩
  · exact ⟨0, Or.inl fun i ↦ commute_exch ho (h.append (first (false :: i)))⟩
  -- the generator moves the cell to the brick `first [false] ++ a`
  obtain ⟨k₁, h₁⟩ := exists_wordLE_insert (n := n) cellTail
  obtain ⟨k₂, h₂⟩ := exists_wordLE_insert a
  obtain ⟨k₃, h₃⟩ := exists_wordLE_halfGen (exch (cellTail ++ first [false]) (a ++ first [false]))
  rw [inside_exch, ← address_append_assoc, ← address_append_assoc] at h₃
  have hτo : ∀ i, ReplacesPrefixes
      (exch (cell ++ first (false :: i)) (first [false] ++ a ++ first (false :: i))).1
        (first [true]) (first [true]) := fun i ↦
    exch_fixes (disjoint_other_cell i) (disjoint_append_right (disjoint_true_false a) _)
  refine ⟨2 * (k₁ + k₂) + k₃, Or.inr
    ⟨fun i ↦ exch (cell ++ first (false :: i)) (first [false] ++ a ++ first (false :: i)),
      fun i ↦ exch_mul_self _ _, fun i ↦ ?_, fun i ↦ ?_, fun i j hlen hne ↦ ⟨?_, ?_⟩⟩⟩
  · -- its length
    have hc : WordLE halfGen ((k₁ + k₂) * i.length)
        (inside cell (insertWord i) * inside (first [false] ++ a) (insertWord i)) :=
      ((h₁ i).mul (h₂ i)).mono (le_of_eq (by ring))
    have m1 : ReplacesPrefixes
        (inside cell (insertWord i) * inside (first [false] ++ a) (insertWord i)).1
          (cell ++ first [false]) (cell ++ first (false :: i)) :=
      (inside_fixes (disjoint_append_left hd _) _).mul ((insertWord_spec i).inside cell)
    have m2 : ReplacesPrefixes
        (inside cell (insertWord i) * inside (first [false] ++ a) (insertWord i)).1
          (first [false] ++ a ++ first [false]) (first [false] ++ a ++ first (false :: i)) :=
      ((insertWord_spec i).inside (first [false] ++ a)).mul
        (inside_fixes (disjoint_append_left hd.symm _) _)
    have h' := hc.conj halfGen_mul_self h₃
    rw [exch_conj m1 m2] at h'
    exact h'.mono (length_bound _ _ _)
  · -- it undoes `halfGen s` near the address `i`
    exact commute_exch (ho.mul (hτo i)) ((h.append _).mul (exch_right (disjoint_append hd _ _)))
  · -- it does not touch the other addresses
    exact commute_exch (hτo i)
      (exch_fixes (disjoint_place _ hlen.symm hne.symm) (disjoint_append hd _ _))
  · exact commute_exch
      (exch_fixes (disjoint_place _ hlen.symm hne.symm) (disjoint_append hd _ _))
      (exch_fixes (disjoint_append hd.symm _ _) (disjoint_place _ hlen.symm hne.symm))

/-- **The spreading family of `nV`.** -/
theorem exists_spreadingFamily : ∃ C, SpreadingFamily extraSwitch (halfGen (n := n)) C := by
  obtain ⟨k, hk⟩ := exists_wordLE_insert (n := n) cellTail
  obtain ⟨k₁, h₁⟩ := exists_wordLE_withExtra (n := n) (exch (first [true]) (cell ++ first [false]))
  obtain ⟨k₂, h₂⟩ := exists_wordLE_halfGen (n := n) (exch (cellTail ++ first [false]) (first [false]))
  rw [inside_exch, ← address_append_assoc] at h₂
  choose c hc using exists_follows (n := n)
  obtain ⟨B, hB⟩ := (Set.finite_range c).bddAbove
  refine ⟨(2 * k + k₁) + (2 * k + k₂) + B, fun r ↦ ⟨fun i ↦ spread (List.ofFn i),
    fun i ↦ ?_, fun i ↦ ?_, fun s ↦ ?_⟩⟩
  · have h := ((hk (List.ofFn i)).enlarge extraSwitch).conj withExtra_mul_self h₁
    rw [conj_spread_nil, List.length_ofFn] at h
    exact (h.mono (length_bound k k₁ r)).mono (Nat.mul_le_mul_right (r + 1)
      (show 2 * k + k₁ ≤ (2 * k + k₁) + (2 * k + k₂) + B by omega))
  · have h := (hk (List.ofFn i)).conj halfGen_mul_self h₂
    rw [← spread_conj_extraSwitch, List.length_ofFn] at h
    exact (h.mono (length_bound k k₂ r)).mono (Nat.mul_le_mul_right (r + 1)
      (show 2 * k + k₂ ≤ (2 * k + k₁) + (2 * k + k₂) + B by omega))
  · have hle : c s ≤ (2 * k + k₁) + (2 * k + k₂) + B :=
      (hB (Set.mem_range_self s)).trans (Nat.le_add_left _ _)
    rcases (hc s).mono hle with H | ⟨τ, t1, t2, t3, t4⟩
    · exact Or.inl fun i ↦ H (List.ofFn i)
    · refine Or.inr ⟨fun i ↦ τ (List.ofFn i), fun i ↦ t1 _, fun i ↦ ?_, fun i ↦ t3 _,
        fun i j hij ↦ t4 _ _ ?_ fun h ↦ hij (List.ofFn_injective h)⟩
      · have h := t2 (List.ofFn i)
        rw [List.length_ofFn] at h
        exact h
      · rw [List.length_ofFn, List.length_ofFn]

end

end BrinNvKazhdan
