import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Fib.Zeckendorf
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-!
# The Fibonacci word

The Fibonacci word `a b a a b a b a …` is the limit of the words `σ^k(a)` for the substitution
`σ(a) = ab`, `σ(b) = a`. Here `a` is `true`, `b` is `false`, and the word is a function on `ℕ`,
defined by its recursion at the Fibonacci numbers: `σ^{k+1}(a) = σ^k(a) σ^{k-1}(a)`.

* `word_fib_add`: the recursion, `word (F_{k+3} + i) = word i` for `i < F_{k+2}`;
* `pos n`: the place where the block `σ(word n)` starts in `σ(word)`;
* `word_pos`, `word_pos_succ`, `word_eq_true_iff`: the word is a fixed point of `σ`;
* `exists_bound`: all factors of a given length occur in a bounded part.
-/

namespace KerrLi

namespace Fibonacci

/-- The Fibonacci word, with `true` for the letter `a`. -/
def word : ℕ → Bool
  | 0 => true
  | 1 => false
  | n + 2 => word (n + 2 - Nat.fib (Nat.greatestFib (n + 2)))
decreasing_by
  exact Nat.sub_lt (Nat.succ_pos _)
    (Nat.fib_pos.2 (Nat.greatestFib_pos.2 (Nat.succ_pos _)))

theorem word_zero : word 0 = true := by
  rw [word]

theorem word_one : word 1 = false := by
  rw [word]

theorem word_add_two (n : ℕ) :
    word (n + 2) = word (n + 2 - Nat.fib (Nat.greatestFib (n + 2))) := by
  rw [word]

theorem fib_add_four (k : ℕ) : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) :=
  Nat.fib_add_two

theorem fib_add_three (k : ℕ) : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) :=
  Nat.fib_add_two

theorem fib_three : Nat.fib 3 = 2 := by decide

theorem two_le_fib (k : ℕ) : 2 ≤ Nat.fib (k + 3) := by
  have h : Nat.fib 3 ≤ Nat.fib (k + 3) := Nat.fib_mono (Nat.le_add_left 3 k)
  rwa [fib_three] at h

/-- The recursion of the Fibonacci word. -/
theorem word_fib_add (k : ℕ) {i : ℕ} (hi : i < Nat.fib (k + 2)) :
    word (Nat.fib (k + 3) + i) = word i := by
  have hg : Nat.greatestFib (Nat.fib (k + 3) + i) = k + 3 := by
    refine le_antisymm (Nat.lt_succ_iff.1 (Nat.greatestFib_lt.2 ?_))
      (Nat.le_greatestFib.2 (Nat.le_add_right _ _))
    change _ < Nat.fib (k + 4)
    rw [fib_add_four]
    omega
  have h2 := two_le_fib k
  obtain ⟨m, hm⟩ : ∃ m, Nat.fib (k + 3) + i = m + 2 := ⟨Nat.fib (k + 3) + i - 2, by omega⟩
  rw [hm, word_add_two, ← hm, hg, Nat.add_sub_cancel_left]

/-- Every `n ≥ 2` lies in one of the parts to which the recursion applies. -/
theorem exists_fib_add {n : ℕ} (hn : 2 ≤ n) :
    ∃ k i, i < Nat.fib (k + 2) ∧ n = Nat.fib (k + 3) + i := by
  have h3 : 3 ≤ Nat.greatestFib n := Nat.le_greatestFib.2 (by rwa [fib_three])
  obtain ⟨k, hk⟩ : ∃ k, Nat.greatestFib n = k + 3 := ⟨Nat.greatestFib n - 3, by omega⟩
  have h1 : Nat.fib (k + 3) ≤ n := by
    rw [← hk]
    exact Nat.fib_greatestFib_le n
  have h2 : n < Nat.fib (k + 4) := by
    have h := Nat.lt_fib_greatestFib_add_one n
    rwa [hk] at h
  rw [fib_add_four] at h2
  exact ⟨k, n - Nat.fib (k + 3), by omega, by omega⟩

/-! ## The blocks of the substitution -/

/-- The length of `σ(a)` and `σ(b)`. -/
def len (b : Bool) : ℕ := cond b 2 1

theorem len_true : len true = 2 := rfl

theorem len_false : len false = 1 := rfl

theorem one_le_len (b : Bool) : 1 ≤ len b := by
  cases b <;> decide

/-- The place where the block of the `n`-th letter starts. -/
def pos (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, len (word i)

theorem pos_zero : pos 0 = 0 := Finset.sum_range_zero _

theorem pos_succ (n : ℕ) : pos (n + 1) = pos n + len (word n) := Finset.sum_range_succ _ _

theorem pos_strictMono : StrictMono pos := strictMono_nat_of_lt_succ fun n ↦ by
  rw [pos_succ]
  exact Nat.lt_add_of_pos_right (one_le_len _)

theorem pos_fib_add (k : ℕ) {i : ℕ} (hi : i ≤ Nat.fib (k + 2)) :
    pos (Nat.fib (k + 3) + i) = pos (Nat.fib (k + 3)) + pos i := by
  rw [pos, Finset.sum_range_add]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j hj ↦ ?_)
  rw [word_fib_add k ((Finset.mem_range.1 hj).trans_le hi)]

theorem pos_fib : ∀ k : ℕ, pos (Nat.fib (k + 2)) = Nat.fib (k + 3)
  | 0 => by
    change pos 1 = 2
    rw [pos_succ, pos_zero, word_zero, len_true]
  | 1 => by
    change pos 2 = 3
    rw [pos_succ, pos_succ, pos_zero, word_zero, word_one, len_true, len_false]
  | k + 2 => by
    change pos (Nat.fib (k + 4)) = Nat.fib (k + 1 + 4)
    have h1 : pos (Nat.fib (k + 3)) = Nat.fib (k + 4) := pos_fib (k + 1)
    have h2 : pos (Nat.fib (k + 2)) = Nat.fib (k + 3) := pos_fib k
    rw [fib_add_four k, Nat.add_comm (Nat.fib (k + 2)) (Nat.fib (k + 3)), pos_fib_add k le_rfl, h1,
      h2, fib_add_four (k + 1)]
    exact Nat.add_comm _ _

/-- Each block starts with the letter `a`, and it goes on with `b` exactly if it is `σ(a)`. -/
theorem word_pos_and (n : ℕ) : word (pos n) = true ∧ word (pos n + 1) = !word n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have h2 : word 2 = true := by
        have h : word 2 = word 0 := word_fib_add 0 (i := 0) (by decide)
        exact h.trans word_zero
      have h3 : word 3 = true := by
        have h : word 3 = word 0 := word_fib_add 1 (i := 0) (by decide)
        exact h.trans word_zero
      have hp : pos 1 = 2 := pos_fib 0
      obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · rw [pos_zero, word_zero]
        exact ⟨rfl, word_one⟩
      · rw [hp, word_one]
        exact ⟨h2, h3⟩
    · obtain ⟨k, i, hi, rfl⟩ := exists_fib_add hn
      have h2 := two_le_fib k
      obtain ⟨ih1, ih2⟩ := ih i (by omega)
      have hp : pos (Nat.fib (k + 3) + i) = Nat.fib (k + 4) + pos i := by
        rw [pos_fib_add k hi.le]
        exact congrArg (· + pos i) (pos_fib (k + 1))
      have hle : pos i + len (word i) ≤ Nat.fib (k + 3) := by
        rw [← pos_succ, ← pos_fib k]
        exact pos_strictMono.monotone (Nat.succ_le_of_lt hi)
      have hlen := one_le_len (word i)
      have hrec : ∀ j < Nat.fib (k + 3), word (Nat.fib (k + 4) + j) = word j := fun j hj ↦
        word_fib_add (k + 1) hj
      rw [hp, word_fib_add k hi]
      refine ⟨(hrec (pos i) (by omega)).trans ih1, ?_⟩
      rw [Nat.add_assoc (Nat.fib (k + 4)) (pos i) 1]
      rcases Nat.lt_or_ge (pos i + 1) (Nat.fib (k + 3)) with hlt | hge
      · exact (hrec (pos i + 1) hlt).trans ih2
      · have hfalse : word i = false := by
          cases hw : word i with
          | false => rfl
          | true =>
            rw [hw, len_true] at hle
            omega
        rw [hfalse, len_false] at hle
        have he : pos i + 1 = Nat.fib (k + 3) := le_antisymm hle hge
        have h5 : Nat.fib (k + 4) + Nat.fib (k + 3) = Nat.fib (k + 5) + 0 := by
          change _ = Nat.fib (k + 1 + 4)
          rw [fib_add_four (k + 1)]
          exact Nat.add_comm _ _
        have h6 : word (Nat.fib (k + 5) + 0) = word 0 :=
          word_fib_add (k + 2) (Nat.fib_pos.2 (Nat.succ_pos _))
        have h7 : word (Nat.fib (k + 4) + (pos i + 1)) = true := by
          rw [he, h5, h6, word_zero]
        simp [h7, hfalse]

theorem word_pos (n : ℕ) : word (pos n) = true := (word_pos_and n).1

theorem word_pos_succ (n : ℕ) : word (pos n + 1) = !word n := (word_pos_and n).2

theorem exists_pos_le (m : ℕ) : ∃ n, pos n ≤ m ∧ m < pos (n + 1) := by
  induction m with
  | zero =>
    refine ⟨0, pos_zero.le, ?_⟩
    have h := one_le_len (word 0)
    rw [pos_succ]
    omega
  | succ m ih =>
    obtain ⟨n, h1, h2⟩ := ih
    rcases Nat.lt_or_ge (m + 1) (pos (n + 1)) with h | h
    · exact ⟨n, h1.trans (Nat.le_succ m), h⟩
    · refine ⟨n + 1, h, ?_⟩
      have h3 : pos (n + 1) < pos (n + 1 + 1) := pos_strictMono (Nat.lt_succ_self _)
      omega

/-- The place `m` is the start of a block, or the second place of a block `ab`. -/
theorem eq_pos_or (m : ℕ) :
    (∃ n, m = pos n) ∨ ∃ n, m = pos n + 1 ∧ word n = true ∧ m + 1 = pos (n + 1) := by
  obtain ⟨n, h1, h2⟩ := exists_pos_le m
  rcases h1.eq_or_lt with h | h
  · exact Or.inl ⟨n, h.symm⟩
  · refine Or.inr ⟨n, ?_⟩
    have h3 := pos_succ n
    cases hw : word n with
    | false =>
      rw [hw, len_false] at h3
      omega
    | true =>
      rw [hw, len_true] at h3
      exact ⟨by omega, rfl, by omega⟩

/-- **The Fibonacci word is fixed by the substitution**: the letters `a` are the starts of the
blocks. -/
theorem word_eq_true_iff (m : ℕ) : word m = true ↔ ∃ n, pos n = m := by
  constructor
  · intro h
    rcases eq_pos_or m with ⟨n, hn⟩ | ⟨n, hn, hw, -⟩
    · exact ⟨n, hn.symm⟩
    · rw [hn, word_pos_succ, hw] at h
      exact absurd h (by decide)
  · rintro ⟨n, rfl⟩
    exact word_pos n

/-- The word `bb` does not occur. -/
theorem word_succ_of_false {m : ℕ} (h : word m = false) : word (m + 1) = true := by
  rcases eq_pos_or m with ⟨n, hn⟩ | ⟨n, -, -, hn⟩
  · rw [hn, word_pos] at h
    exact absurd h (by decide)
  · rw [hn]
    exact word_pos _

/-- All factors of length `L` occur in a bounded part of the word. -/
theorem exists_bound (L : ℕ) :
    ∃ M : ℕ, ∀ b : ℕ, ∃ b' ≤ M, ∀ i < L, word (b + i) = word (b' + i) := by
  classical
  let W : ℕ → Fin L → Bool := fun b i ↦ word (b + i)
  let g : (Fin L → Bool) → ℕ := fun v ↦ if h : ∃ b, W b = v then h.choose else 0
  refine ⟨Finset.univ.sup g, fun b ↦ ⟨g (W b), Finset.le_sup (Finset.mem_univ _), ?_⟩⟩
  have h : ∃ b', W b' = W b := ⟨b, rfl⟩
  have hg : g (W b) = h.choose := dif_pos h
  intro i hi
  rw [hg]
  exact (congrFun h.choose_spec ⟨i, hi⟩).symm

/-! ## The two-sided extension -/

theorem le_fib (m : ℕ) : 2 * m + 1 ≤ Nat.fib (2 * m + 2) := by
  have h := Nat.le_fib_add_one (2 * m + 2)
  omega

/-- The words `σ^{2m}(a)` have a common end. -/
theorem word_end_add {j m : ℕ} (hj : j < Nat.fib (2 * m + 2)) (t : ℕ) :
    j < Nat.fib (2 * (m + t) + 2) ∧
      word (Nat.fib (2 * (m + t) + 2) - (j + 1)) = word (Nat.fib (2 * m + 2) - (j + 1)) := by
  induction t with
  | zero => exact ⟨hj, rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : Nat.fib (2 * (m + (t + 1)) + 2) =
        Nat.fib (2 * (m + t) + 2) + Nat.fib (2 * (m + t) + 3) := by
      rw [show 2 * (m + (t + 1)) + 2 = 2 * (m + t) + 4 by ring]
      exact fib_add_four (2 * (m + t))
    refine ⟨by omega, ?_⟩
    rw [← h2, h3]
    have h4 : Nat.fib (2 * (m + t) + 2) + Nat.fib (2 * (m + t) + 3) - (j + 1) =
        Nat.fib (2 * (m + t) + 3) + (Nat.fib (2 * (m + t) + 2) - (j + 1)) := by omega
    rw [h4]
    exact word_fib_add (2 * (m + t)) (by omega)

/-- A two-sided sequence with the Fibonacci word to the right of `0` and the common end of the
words `σ^{2m}(a)` to the left. -/
def twoSided : ℤ → Bool
  | Int.ofNat j => word j
  | Int.negSucc j => word (Nat.fib (2 * j + 2) - (j + 1))

theorem word_end {j m : ℕ} (hj : j < Nat.fib (2 * m + 2)) :
    word (Nat.fib (2 * m + 2) - (j + 1)) = word (Nat.fib (2 * j + 2) - (j + 1)) := by
  rcases le_total j m with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (word_end_add (m := j) (by have := le_fib j; omega) t).2
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (word_end_add hj t).2.symm

/-- Around `0` the two-sided sequence reads `σ^{2m}(a) σ^{2m}(a)`. -/
theorem twoSided_eq (m : ℕ) {i : ℤ} (h1 : -(Nat.fib (2 * m + 2) : ℤ) ≤ i)
    (h2 : i < Nat.fib (2 * m + 2)) {w : ℕ} (hw : w < Nat.fib (2 * m + 2))
    (h : (w : ℤ) = i ∨ (w : ℤ) = i + Nat.fib (2 * m + 2)) : twoSided i = word w := by
  cases i with
  | ofNat j =>
    change -(Nat.fib (2 * m + 2) : ℤ) ≤ (j : ℤ) at h1
    change (j : ℤ) < Nat.fib (2 * m + 2) at h2
    change (w : ℤ) = (j : ℤ) ∨ (w : ℤ) = (j : ℤ) + Nat.fib (2 * m + 2) at h
    have hwj : w = j := by omega
    subst hwj
    rfl
  | negSucc j =>
    rw [Int.negSucc_eq] at h1 h2 h
    have hwj : w = Nat.fib (2 * m + 2) - (j + 1) := by omega
    subst hwj
    exact (word_end (by omega)).symm

/-- The part of the word that reads `σ^{2m}(a) σ^{2m}(a)`. -/
theorem twoSided_eq_word (m : ℕ) {i : ℤ} (h1 : -(Nat.fib (2 * m + 2) : ℤ) ≤ i)
    (h2 : i < Nat.fib (2 * m + 2)) {w : ℕ}
    (h : (w : ℤ) = Nat.fib (2 * m + 3) + Nat.fib (2 * m + 2) + i) : twoSided i = word w := by
  rcases lt_or_ge i 0 with h0 | h0
  · have h3 : w = Nat.fib (2 * m + 3) + (i + Nat.fib (2 * m + 2)).toNat := by omega
    rw [h3, word_fib_add (2 * m) (by omega)]
    exact twoSided_eq m h1 h2 (by omega) (Or.inr (by omega))
  · have h4 : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) :=
      fib_add_four (2 * m)
    have h5 : Nat.fib (2 * m + 2) ≤ Nat.fib (2 * m + 3) := Nat.fib_mono (Nat.le_succ _)
    have h3 : w = Nat.fib (2 * m + 4) + i.toNat := by omega
    rw [h3]
    have h6 : word (Nat.fib (2 * m + 4) + i.toNat) = word i.toNat :=
      word_fib_add (2 * m + 1) (by change i.toNat < Nat.fib (2 * m + 3); omega)
    rw [h6]
    exact twoSided_eq m h1 h2 (by omega) (Or.inl (by omega))

end Fibonacci

end KerrLi
