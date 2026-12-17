import Mathlib

/-!
# The map `ψ`: pointers written in the next block

Let `a` be a sequence of numbers with `a t + t < a (t + 1)`.  The *block* `i` is the set of
coordinates from `start a i = a (2 ^ (i + 1))` to `start a (i + 1)`.  For a sequence `y` of letters

* `ty a i y`, the *type* of level `i`, is the word of length `i` at the start of the block `i`,
  written as a number below `2 ^ i`,
* `ptr a i y`, the *pointer* of level `i`, is `2 ^ (i + 1) + ty a (i + 1) y`.  It is one of the
  numbers `t` with `2 ^ (i + 1) ≤ t < 2 ^ (i + 2)`, and it is written in the next block.

The map `psi a` exchanges in each block `i` the word of length `i` at the start with the word of
length `i` at the place `a t`, where `t` is the pointer.

* `agree_of_psi_agree`: `psi a` is injective on classes, block by block from above.
* `ty_eq_of_psi_agree`: if the pointer is at least `s`, then the type can be read from the
  coordinates of `psi a y` from `a s` on.
* `psi_add_bump`: if the pointer is `t`, then a change of the type does not change `psi a y` from
  the coordinate `a t + t` on.
-/

namespace NoRateForHierarchies

/-! ## Words as numbers -/

/-- The word of length `i` at the place `s` of the sequence `x`, as a number in base `2`. -/
def code (x : ℕ → ZMod 2) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => code x s i + if x (s + i) = 0 then 0 else 2 ^ i

theorem code_lt (x : ℕ → ZMod 2) (s i : ℕ) : code x s i < 2 ^ i := by
  induction i with
  | zero => simp [code]
  | succ i ih =>
    have h : (2 : ℕ) ^ (i + 1) = 2 ^ i + 2 ^ i := by ring
    rw [code, h]
    split_ifs
    · omega
    · omega

theorem code_congr {x y : ℕ → ZMod 2} {s s' i : ℕ} (h : ∀ q < i, x (s + q) = y (s' + q)) :
    code x s i = code y s' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [code, code, ih fun q hq ↦ h q (hq.trans i.lt_succ_self), h i i.lt_succ_self]

theorem eq_of_ne_zero : ∀ u v : ZMod 2, u ≠ 0 → v ≠ 0 → u = v := by decide

theorem eq_of_code_eq {x y : ℕ → ZMod 2} {s s' i : ℕ} (h : code x s i = code y s' i) :
    ∀ q < i, x (s + q) = y (s' + q) := by
  induction i with
  | zero => exact fun q hq ↦ absurd hq (Nat.not_lt_zero q)
  | succ i ih =>
    have h1 := code_lt x s i
    have h2 := code_lt y s' i
    rw [code, code] at h
    have h3 : code x s i = code y s' i ∧ x (s + i) = y (s' + i) := by
      by_cases hx : x (s + i) = 0
      · by_cases hy : y (s' + i) = 0
        · rw [if_pos hx, if_pos hy] at h
          exact ⟨by omega, hx.trans hy.symm⟩
        · rw [if_pos hx, if_neg hy] at h
          omega
      · by_cases hy : y (s' + i) = 0
        · rw [if_neg hx, if_pos hy] at h
          omega
        · rw [if_neg hx, if_neg hy] at h
          exact ⟨by omega, eq_of_ne_zero _ _ hx hy⟩
    intro q hq
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq' | rfl
    · exact ih h3.1 q hq'
    · exact h3.2

/-! ## Blocks -/

/-- The first coordinate of the block `i`. -/
def start (a : ℕ → ℕ) (i : ℕ) : ℕ := a (2 ^ (i + 1))

/-- The type of level `i`. -/
def ty (a : ℕ → ℕ) (i : ℕ) (y : ℕ → ZMod 2) : ℕ := code y (start a i) i

/-- The pointer of level `i`. -/
def ptr (a : ℕ → ℕ) (i : ℕ) (y : ℕ → ZMod 2) : ℕ := 2 ^ (i + 1) + ty a (i + 1) y

theorem le_ptr (a : ℕ → ℕ) (i : ℕ) (y : ℕ → ZMod 2) : 2 ^ (i + 1) ≤ ptr a i y :=
  Nat.le_add_right _ _

theorem ptr_lt (a : ℕ → ℕ) (i : ℕ) (y : ℕ → ZMod 2) : ptr a i y < 2 ^ (i + 1 + 1) := by
  have h1 : ty a (i + 1) y < 2 ^ (i + 1) := code_lt y _ _
  have h2 : (2 : ℕ) ^ (i + 1 + 1) = 2 ^ (i + 1) + 2 ^ (i + 1) := by ring
  rw [h2]
  exact Nat.add_lt_add_left h1 _

variable {a : ℕ → ℕ}

section Numbers

variable (ha : ∀ t, a t + t < a (t + 1))
include ha

theorem strictMono_scale : StrictMono a :=
  strictMono_nat_of_lt_succ fun t ↦ (Nat.le_add_right _ _).trans_lt (ha t)

theorem monotone_start : Monotone (start a) := fun _ _ h ↦
  (strictMono_scale ha).monotone (Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_succ h))

theorem le_start (i : ℕ) : i ≤ start a i :=
  ((Nat.le_succ i).trans (Nat.lt_two_pow_self (n := i + 1)).le).trans
    (strictMono_scale ha).le_apply

/-- The word at the place `a t` lies in the block, and it is the word at the start of the block or
disjoint from it. -/
theorem window {j t : ℕ} (h1 : 2 ^ (j + 1) ≤ t) (h2 : t < 2 ^ (j + 1 + 1)) :
    start a j ≤ a t ∧ a t + t < start a (j + 1) ∧ (a t = start a j ∨ start a j + j ≤ a t) := by
  have hm := (strictMono_scale ha).monotone
  refine ⟨hm h1, (ha t).trans_le (hm h2), ?_⟩
  rcases eq_or_lt_of_le h1 with h | h
  · exact Or.inl (congrArg a h.symm)
  · have h3 : a (2 ^ (j + 1)) + 2 ^ (j + 1) < a (2 ^ (j + 1) + 1) := ha _
    have h4 : a (2 ^ (j + 1) + 1) ≤ a t := hm h
    have h5 : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
    refine Or.inr ?_
    unfold start
    omega

theorem start_add_le (j : ℕ) : start a j + j ≤ start a (j + 1) := by
  have h1 : (2 : ℕ) ^ (j + 1) < 2 ^ (j + 1 + 1) :=
    Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
  have h2 := (window ha (j := j) le_rfl h1).2.1
  have h3 : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
  change a (2 ^ (j + 1)) + j ≤ _
  omega

end Numbers

/-- The number of the block that contains the coordinate `m`, and `0` below the first block. -/
def blk (a : ℕ → ℕ) (m : ℕ) : ℕ := Nat.findGreatest (fun i ↦ start a i ≤ m) m

section Numbers

variable (ha : ∀ t, a t + t < a (t + 1))
include ha

theorem blk_eq {j m : ℕ} (h1 : start a j ≤ m) (h2 : m < start a (j + 1)) : blk a m = j := by
  refine Nat.findGreatest_eq_iff.2 ⟨(le_start ha j).trans h1, fun _ ↦ h1, fun n hn _ h ↦ ?_⟩
  exact absurd (h2.trans_le (monotone_start ha hn)) (not_lt.2 h)

theorem blk_eq_zero {m : ℕ} (h : m < start a 0) : blk a m = 0 := by
  refine Nat.findGreatest_eq_iff.2 ⟨Nat.zero_le m, fun h0 ↦ absurd rfl h0, fun n _ _ hn ↦ ?_⟩
  exact absurd (h.trans_le (monotone_start ha (Nat.zero_le n))) (not_lt.2 hn)

theorem exists_block {i m : ℕ} (h : start a i ≤ m) :
    ∃ j, i ≤ j ∧ start a j ≤ m ∧ m < start a (j + 1) := by
  have h1 : ∃ k, m < start a k := ⟨m + 1, (Nat.lt_succ_self m).trans_le (le_start ha _)⟩
  have h2 := Nat.find_spec h1
  have h3 : i < Nat.find h1 := by
    by_contra hcon
    exact absurd (h2.trans_le (monotone_start ha (not_lt.1 hcon))) (not_lt.2 h)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h3)
  refine ⟨j, by omega, not_lt.1 (Nat.find_min h1 (by omega)), ?_⟩
  rw [hj] at h2
  exact h2

end Numbers

/-! ## The exchange of two words -/

/-- Exchange of the places `A, ..., A + i - 1` with `B, ..., B + i - 1`. -/
def swap (A B i m : ℕ) : ℕ :=
  if A ≤ m ∧ m < A + i then B + (m - A) else if B ≤ m ∧ m < B + i then A + (m - B) else m

theorem swap_swap {A B i : ℕ} (h : B = A ∨ A + i ≤ B) (m : ℕ) :
    swap A B i (swap A B i m) = m := by
  unfold swap
  split_ifs <;> omega

theorem le_swap {A B i m : ℕ} (h : A ≤ B) (hm : A ≤ m) : A ≤ swap A B i m := by
  unfold swap
  split_ifs <;> omega

theorem swap_lt {A B i m M : ℕ} (hA : A + i ≤ M) (hB : B + i ≤ M) (hm : m < M) :
    swap A B i m < M := by
  unfold swap
  split_ifs <;> omega

theorem swap_zero (A B m : ℕ) : swap A B 0 m = m := by
  unfold swap
  split_ifs <;> omega

theorem swap_eq_self {A B i m : ℕ} (hA : A + i ≤ m) (hB : B + i ≤ m) : swap A B i m = m := by
  unfold swap
  split_ifs <;> omega

theorem swap_add {A B i q : ℕ} (h : B = A ∨ A + i ≤ B) (hq : q < i) :
    swap A B i (B + q) = A + q := by
  unfold swap
  split_ifs <;> omega

/-! ## The map -/

/-- The map `ψ`. -/
def psi (a : ℕ → ℕ) (y : ℕ → ZMod 2) (m : ℕ) : ZMod 2 :=
  y (swap (start a (blk a m)) (a (ptr a (blk a m) y)) (blk a m) m)

section Map

variable (ha : ∀ t, a t + t < a (t + 1))
include ha

theorem psi_apply {j m : ℕ} (h1 : start a j ≤ m) (h2 : m < start a (j + 1)) (y : ℕ → ZMod 2) :
    psi a y m = y (swap (start a j) (a (ptr a j y)) j m) := by
  unfold psi
  rw [blk_eq ha h1 h2]

theorem psi_apply_of_lt {m : ℕ} (h : m < start a 0) (y : ℕ → ZMod 2) : psi a y m = y m := by
  unfold psi
  rw [blk_eq_zero ha h, swap_zero]

/-- The word at the place that the pointer names is the type. -/
theorem psi_apply_ptr {i q : ℕ} (hq : q < i) (y : ℕ → ZMod 2) :
    psi a y (a (ptr a i y) + q) = y (start a i + q) := by
  obtain ⟨h1, h2, h3⟩ := window ha (le_ptr a i y) (ptr_lt a i y)
  have h4 : i + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
  have h5 := le_ptr a i y
  have h6 : start a i ≤ a (ptr a i y) + q := h1.trans (Nat.le_add_right _ _)
  have h7 : a (ptr a i y) + q < start a (i + 1) := by omega
  rw [psi_apply ha h6 h7, swap_add h3 hq]

theorem ptr_congr {i : ℕ} {y y' : ℕ → ZMod 2} (h : ∀ m, start a (i + 1) ≤ m → y m = y' m) {j : ℕ}
    (hij : i ≤ j) : ptr a j y = ptr a j y' := by
  have h1 : code y (start a (j + 1)) (j + 1) = code y' (start a (j + 1)) (j + 1) :=
    code_congr fun q _ ↦
      h _ ((monotone_start ha (Nat.succ_le_succ hij)).trans (Nat.le_add_right _ _))
  unfold ptr ty
  rw [h1]

/-- If `y` and `y'` agree from the start of a block on, so do their images. -/
theorem psi_agree {i : ℕ} {y y' : ℕ → ZMod 2} (h : ∀ m, start a i ≤ m → y m = y' m) (m : ℕ)
    (hm : start a i ≤ m) : psi a y m = psi a y' m := by
  obtain ⟨j, hij, h1, h2⟩ := exists_block ha hm
  have h3 : ptr a j y = ptr a j y' :=
    ptr_congr ha (fun k hk ↦ h k ((monotone_start ha (Nat.le_succ i)).trans hk)) hij
  rw [psi_apply ha h1 h2, psi_apply ha h1 h2, ← h3]
  refine h _ ((monotone_start ha hij).trans (le_swap ?_ h1))
  exact (window ha (le_ptr a j y) (ptr_lt a j y)).1

/-- One step from above: from the next block to this one. -/
theorem agree_step {i : ℕ} {y y' : ℕ → ZMod 2} (h : ∀ m, start a (i + 1) ≤ m → y m = y' m)
    (hψ : ∀ m, start a i ≤ m → psi a y m = psi a y' m) (m : ℕ) (hm : start a i ≤ m) :
    y m = y' m := by
  rcases le_or_gt (start a (i + 1)) m with h1 | h1
  · exact h m h1
  have h2 : ptr a i y = ptr a i y' := ptr_congr ha h le_rfl
  obtain ⟨h3, h4, h5⟩ := window ha (le_ptr a i y) (ptr_lt a i y)
  have h6 : i + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
  have h7 := le_ptr a i y
  have h8 : start a i ≤ swap (start a i) (a (ptr a i y)) i m := le_swap h3 hm
  have h9 : swap (start a i) (a (ptr a i y)) i m < start a (i + 1) :=
    swap_lt (start_add_le ha i) (by omega) h1
  have h10 := hψ _ h8
  rw [psi_apply ha h8 h9, psi_apply ha h8 h9, ← h2, swap_swap h5] at h10
  exact h10

/-- **`ψ` is injective on classes.**  If `y` and `y'` agree from some coordinate on, and their
images agree from the start of the block `i` on, then `y` and `y'` agree from there on. -/
theorem agree_of_psi_agree {i : ℕ} {y y' : ℕ → ZMod 2} (h : ∃ k, ∀ m, k ≤ m → y m = y' m)
    (hψ : ∀ m, start a i ≤ m → psi a y m = psi a y' m) (m : ℕ) (hm : start a i ≤ m) :
    y m = y' m := by
  obtain ⟨k, hk⟩ := h
  have key : ∀ r j, i ≤ j → (∀ m, start a (j + r) ≤ m → y m = y' m) →
      ∀ m, start a j ≤ m → y m = y' m := by
    intro r
    induction r with
    | zero => exact fun j _ h ↦ h
    | succ r ih =>
      intro j hj h
      refine agree_step ha (ih (j + 1) (hj.trans (Nat.le_succ j)) ?_)
        fun m hm ↦ hψ m ((monotone_start ha hj).trans hm)
      have h1 : j + 1 + r = j + (r + 1) := by omega
      rw [h1]
      exact h
  refine key k i le_rfl (fun m hm ↦ hk m ?_) m hm
  exact ((Nat.le_add_left k i).trans (le_start ha (i + k))).trans hm

/-- If `y` and `y'` agree from some coordinate on, and their images are equal, they are equal. -/
theorem eq_of_psi_eq {y y' : ℕ → ZMod 2} (h : ∃ k, ∀ m, k ≤ m → y m = y' m)
    (hψ : ∀ m, psi a y m = psi a y' m) : y = y' := by
  funext m
  rcases le_or_gt (start a 0) m with h1 | h1
  · exact agree_of_psi_agree ha h (fun m _ ↦ hψ m) m h1
  · have h2 := hψ m
    rwa [psi_apply_of_lt ha h1, psi_apply_of_lt ha h1] at h2

/-! ## The two facts on types -/

/-- **A pointer of size at least `s`: the type is constant on the classes of level `a s`.** -/
theorem ty_eq_of_psi_agree {i s : ℕ} {y y' : ℕ → ZMod 2} (h : ∃ k, ∀ m, k ≤ m → y m = y' m)
    (hψ : ∀ m, a s ≤ m → psi a y m = psi a y' m) (hs : s ≤ ptr a i y) : ty a i y = ty a i y' := by
  have hmono := (strictMono_scale ha).monotone
  have h1 : a s ≤ start a (i + 1) := hmono (hs.trans (ptr_lt a i y).le)
  have h2 : ptr a i y = ptr a i y' :=
    ptr_congr ha (agree_of_psi_agree ha (i := i + 1) h fun m hm ↦ hψ m (h1.trans hm)) le_rfl
  refine code_congr fun q hq ↦ ?_
  have h3 := psi_apply_ptr ha hq y'
  rw [← h2] at h3
  rw [← psi_apply_ptr ha hq y, ← h3]
  exact hψ _ ((hmono hs).trans (Nat.le_add_right _ _))

end Map

/-- The sequence with the word `c` at the place `s` and `0` elsewhere. -/
def bump (s : ℕ) {i : ℕ} (c : Fin i → ZMod 2) (m : ℕ) : ZMod 2 :=
  if h : s ≤ m ∧ m < s + i then c ⟨m - s, by omega⟩ else 0

theorem bump_of_lt {s i m : ℕ} (c : Fin i → ZMod 2) (h : m < s) : bump s c m = 0 :=
  dif_neg fun h' ↦ absurd h'.1 (not_le.2 h)

theorem bump_of_le {s i m : ℕ} (c : Fin i → ZMod 2) (h : s + i ≤ m) : bump s c m = 0 :=
  dif_neg fun h' ↦ absurd h'.2 (not_lt.2 h)

theorem bump_add {s i : ℕ} (c : Fin i → ZMod 2) (q : Fin i) : bump s c (s + q) = c q := by
  have h : s ≤ s + (q : ℕ) ∧ s + (q : ℕ) < s + i := ⟨by omega, by omega⟩
  unfold bump
  rw [dif_pos h]
  refine congrArg c (Fin.ext ?_)
  change s + (q : ℕ) - s = q
  omega

/-- Two sequences that agree from the coordinate `n` on differ by a word at the place `0`. -/
theorem exists_bump {n : ℕ} {x y : ℕ → ZMod 2} (h : ∀ m, n ≤ m → x m = y m) :
    ∃ c : Fin n → ZMod 2, y = x + bump 0 c := by
  refine ⟨fun q ↦ y q - x q, ?_⟩
  funext m
  rw [Pi.add_apply]
  rcases lt_or_ge m n with hm | hm
  · have h1 := bump_add (s := 0) (fun q : Fin n ↦ y q - x q) ⟨m, hm⟩
    rw [Nat.zero_add] at h1
    change bump 0 _ m = y m - x m at h1
    rw [h1, add_sub_cancel]
  · have h1 := bump_of_le (s := 0) (m := m) (fun q : Fin n ↦ y q - x q) (by omega)
    rw [h1, add_zero, h m hm]

/-- Different words at the start of the block give different types. -/
theorem eq_of_ty_add_bump {i : ℕ} {y : ℕ → ZMod 2} {c c' : Fin i → ZMod 2}
    (h : ty a i (y + bump (start a i) c) = ty a i (y + bump (start a i) c')) : c = c' := by
  funext q
  have h1 := eq_of_code_eq h q q.2
  rw [Pi.add_apply, Pi.add_apply, bump_add, bump_add] at h1
  exact add_left_cancel h1

theorem add_bump_apply {i : ℕ} (c : Fin i → ZMod 2) (y : ℕ → ZMod 2) {m : ℕ}
    (hm : start a i + i ≤ m) : (y + bump (start a i) c) m = y m := by
  rw [Pi.add_apply, bump_of_le c hm, add_zero]

section Map

variable (ha : ∀ t, a t + t < a (t + 1))
include ha

theorem ptr_add_bump {i j : ℕ} (hij : i ≤ j) (c : Fin i → ZMod 2) (y : ℕ → ZMod 2) :
    ptr a j (y + bump (start a i) c) = ptr a j y :=
  ptr_congr ha (fun _ hm ↦ add_bump_apply c y ((start_add_le ha i).trans hm)) hij

/-- **A pointer `t`: the type can be changed freely inside a class of level `a t + t`.** -/
theorem psi_add_bump {i : ℕ} (c : Fin i → ZMod 2) (y : ℕ → ZMod 2) (m : ℕ)
    (hm : a (ptr a i y) + ptr a i y ≤ m) :
    psi a (y + bump (start a i) c) m = psi a y m := by
  obtain ⟨h1, _, h3⟩ := window ha (le_ptr a i y) (ptr_lt a i y)
  have h4 : i + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
  have h5 := le_ptr a i y
  have h6 : start a i + i ≤ m := by omega
  have h9 : a (ptr a i y) + i ≤ m := by omega
  obtain ⟨j, hij, h7, h8⟩ := exists_block ha ((Nat.le_add_right _ _).trans h6)
  rw [psi_apply ha h7 h8, psi_apply ha h7 h8, ptr_add_bump ha hij]
  refine add_bump_apply c y ?_
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rw [swap_eq_self h6 h9]
    exact h6
  · refine ((start_add_le ha i).trans (monotone_start ha hlt)).trans (le_swap ?_ h7)
    exact (window ha (le_ptr a j y) (ptr_lt a j y)).1

end Map

end NoRateForHierarchies
