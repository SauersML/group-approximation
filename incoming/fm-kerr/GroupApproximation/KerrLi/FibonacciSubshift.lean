import GroupApproximation.KerrLi.FibonacciWord
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Separation.Profinite

/-!
# The Fibonacci subshift and its substitution

`X` is the set of two-sided sequences in the letters `a = true` and `b = false` all of whose finite
windows occur in the Fibonacci word. The substitution `σ(a) = ab`, `σ(b) = a` acts on two-sided
sequences, where the block of the letter at `0` starts at `0`. It is described by its cut points:
`cut x n` is the place where the block of `x n` starts, and `σ(x)` has the letter `a` exactly at
the cut points (`fibSubst`).

* `sig : X → X` is injective, and its image is the set of all `y` with `y 0 = a`
  (`exists_sig`);
* `sig_shift`: `σ(T x) = T^m σ(x)`, where `m` is the length of the block of `x 0`;
* `exists_periodic_model`: periodic sequences with the same windows of a given radius as `X`.
-/

namespace KerrLi

namespace Fibonacci

/-! ## The subshift -/

/-- Sequences all of whose finite windows occur in the Fibonacci word. -/
def carrier : Set (ℤ → Bool) :=
  {y | ∀ (a : ℤ) (L : ℕ), ∃ b : ℕ, ∀ i : ℕ, i < L → y (a + i) = word (b + i)}

theorem mem_carrier {y : ℤ → Bool} :
    y ∈ carrier ↔
      ∀ (a : ℤ) (L : ℕ), ∃ b : ℕ, ∀ i : ℕ, i < L → y (a + i) = word (b + i) :=
  Iff.rfl

theorem isClosed_carrier : IsClosed carrier := by
  have hw : ∀ (a : ℤ) (L : ℕ), IsClosed
      {y : ℤ → Bool | ∃ b : ℕ, ∀ i : ℕ, i < L → y (a + i) = word (b + i)} := by
    intro a L
    have hc : Continuous fun (y : ℤ → Bool) (i : Fin L) ↦ y (a + (i : ℕ)) :=
      continuous_pi fun i ↦ continuous_apply (a + ((i : ℕ) : ℤ))
    have h := (isClosed_discrete
      {v : Fin L → Bool | ∃ b : ℕ, ∀ i : Fin L, v i = word (b + (i : ℕ))}).preimage hc
    convert h using 1
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨b, fun i ↦ hb i i.2⟩
    · rintro ⟨b, hb⟩
      exact ⟨b, fun i hi ↦ hb ⟨i, hi⟩⟩
  have e : carrier = ⋂ (a : ℤ) (L : ℕ),
      {y : ℤ → Bool | ∃ b : ℕ, ∀ i : ℕ, i < L → y (a + i) = word (b + i)} := by
    ext y
    simp only [carrier, Set.mem_setOf_eq, Set.mem_iInter]
  rw [e]
  exact isClosed_iInter fun a ↦ isClosed_iInter fun L ↦ hw a L

theorem shift_mem (n : ℤ) {y : ℤ → Bool} (hy : y ∈ carrier) :
    (fun k ↦ y (n + k)) ∈ carrier := by
  refine mem_carrier.2 fun a L ↦ ?_
  obtain ⟨b, hb⟩ := mem_carrier.1 hy (n + a) L
  refine ⟨b, fun i hi ↦ ?_⟩
  rw [← add_assoc]
  exact hb i hi

/-! ## The cut points of the substitution -/

/-- The place where the block of `x n` starts, if the block of `x 0` starts at `0`. -/
def cut (x : ℤ → Bool) : ℤ → ℤ
  | Int.ofNat n => ∑ i ∈ Finset.range n, (len (x (Int.ofNat i)) : ℤ)
  | Int.negSucc n => -∑ i ∈ Finset.range (n + 1), (len (x (Int.negSucc i)) : ℤ)

theorem cut_zero (x : ℤ → Bool) : cut x 0 = 0 := by
  change ∑ i ∈ Finset.range 0, (len (x (Int.ofNat i)) : ℤ) = 0
  exact Finset.sum_range_zero _

theorem cut_succ (x : ℤ → Bool) : ∀ n : ℤ, cut x (n + 1) = cut x n + len (x n)
  | Int.ofNat n => by
    change ∑ i ∈ Finset.range (n + 1), (len (x (Int.ofNat i)) : ℤ) =
      (∑ i ∈ Finset.range n, (len (x (Int.ofNat i)) : ℤ)) + (len (x (Int.ofNat n)) : ℤ)
    exact Finset.sum_range_succ _ n
  | Int.negSucc 0 => by
    change (∑ i ∈ Finset.range 0, (len (x (Int.ofNat i)) : ℤ)) =
      -(∑ i ∈ Finset.range 1, (len (x (Int.negSucc i)) : ℤ)) + (len (x (Int.negSucc 0)) : ℤ)
    rw [Finset.sum_range_zero, Finset.sum_range_one, neg_add_cancel]
  | Int.negSucc (n + 1) => by
    change -(∑ i ∈ Finset.range (n + 1), (len (x (Int.negSucc i)) : ℤ)) =
      -(∑ i ∈ Finset.range (n + 1 + 1), (len (x (Int.negSucc i)) : ℤ)) +
        (len (x (Int.negSucc (n + 1))) : ℤ)
    rw [Finset.sum_range_succ _ (n + 1)]
    ring

theorem cut_strictMono (x : ℤ → Bool) : StrictMono (cut x) :=
  strictMono_int_of_lt_succ fun n ↦ by
    have h := one_le_len (x n)
    rw [cut_succ]
    omega

theorem cut_add_le (x : ℤ → Bool) (n : ℤ) (m : ℕ) : cut x n + m ≤ cut x (n + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := cut_succ x (n + m)
    have h2 := one_le_len (x (n + m))
    have e : n + ((m + 1 : ℕ) : ℤ) = n + m + 1 := by
      push_cast
      ring
    rw [e, h1]
    push_cast
    omega

theorem le_cut (x : ℤ → Bool) {n : ℤ} (hn : 0 ≤ n) : n ≤ cut x n := by
  have h := cut_add_le x 0 n.toNat
  rw [zero_add, Int.toNat_of_nonneg hn, cut_zero, zero_add] at h
  exact h

theorem cut_le (x : ℤ → Bool) {n : ℤ} (hn : n ≤ 0) : cut x n ≤ n := by
  have h := cut_add_le x n (-n).toNat
  rw [Int.toNat_of_nonneg (by omega), add_neg_cancel, cut_zero] at h
  omega

/-- The cut points are determined by their recursion. -/
theorem cut_unique {x : ℤ → Bool} {u : ℤ → ℤ} (h0 : u 0 = 0)
    (hs : ∀ n, u (n + 1) = u n + len (x n)) (n : ℤ) : cut x n = u n := by
  induction n using Int.induction_on with
  | zero => rw [cut_zero, h0]
  | succ i ih => rw [cut_succ, hs, ih]
  | pred i ih =>
    have h1 := cut_succ x (-(i : ℤ) - 1)
    have h2 := hs (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h1 h2
    omega

theorem exists_cut_le (x : ℤ → Bool) (i : ℤ) : ∃ n, cut x n ≤ i ∧ i < cut x (n + 1) := by
  classical
  have h : ∃ m : ℕ, i < cut x (-(i.natAbs : ℤ) + m) :=
    ⟨2 * i.natAbs + 1, by
      have h1 := le_cut x (n := -(i.natAbs : ℤ) + ((2 * i.natAbs + 1 : ℕ) : ℤ)) (by omega)
      omega⟩
  have hm := Nat.find_spec h
  have h0 := cut_le x (n := -(i.natAbs : ℤ)) (by omega)
  obtain ⟨k, hk⟩ : ∃ k, Nat.find h = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h1 ↦ by
    rw [h1, Nat.cast_zero, add_zero] at hm
    omega
  have hlt := Nat.find_min h (m := k) (by omega)
  rw [hk] at hm
  have e : -(i.natAbs : ℤ) + ((k + 1 : ℕ) : ℤ) = -(i.natAbs : ℤ) + k + 1 := by omega
  rw [e] at hm
  exact ⟨-(i.natAbs : ℤ) + k, not_lt.1 hlt, hm⟩

/-- Over a window that is read from the Fibonacci word, the cut points are those of the word. -/
theorem cut_window {x : ℤ → Bool} {n : ℤ} {m b : ℕ}
    (hb : ∀ i : ℕ, i < m → x (n + i) = word (b + i)) :
    ∀ i : ℕ, i ≤ m → cut x (n + i) = cut x n + ((pos (b + i) : ℤ) - pos b) := by
  intro i
  induction i with
  | zero =>
    intro _
    simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := cut_succ x (n + i)
    have h3 := pos_succ (b + i)
    rw [hb i (by omega)] at h2
    have e : n + ((i + 1 : ℕ) : ℤ) = n + i + 1 := by
      push_cast
      ring
    have e2 : b + (i + 1) = b + i + 1 := rfl
    rw [e, e2]
    omega

/-! ## The substitution on two-sided sequences -/

open Classical in
/-- The substitution `σ(a) = ab`, `σ(b) = a`: the letters `a` are at the cut points. -/
noncomputable def fibSubst (x : ℤ → Bool) : ℤ → Bool := fun i ↦ decide (∃ n, cut x n = i)

theorem fibSubst_eq_true {x : ℤ → Bool} {i : ℤ} : fibSubst x i = true ↔ ∃ n, cut x n = i := by
  classical
  exact decide_eq_true_iff

theorem fibSubst_cut (x : ℤ → Bool) (n : ℤ) : fibSubst x (cut x n) = true :=
  fibSubst_eq_true.2 ⟨n, rfl⟩

/-- The letter after a cut point tells which block starts there. -/
theorem fibSubst_cut_succ (x : ℤ → Bool) (n : ℤ) : fibSubst x (cut x n + 1) = !x n := by
  have h1 := cut_succ x n
  cases hx : x n with
  | false =>
    rw [hx] at h1
    have h2 : cut x n + 1 = cut x (n + 1) := h1.symm
    exact (congrArg (fibSubst x) h2).trans (fibSubst_cut x (n + 1))
  | true =>
    rw [hx] at h1
    have h2 : cut x (n + 1) = cut x n + 2 := h1
    refine Bool.eq_false_iff.2 fun h ↦ ?_
    obtain ⟨m, hm⟩ := fibSubst_eq_true.1 h
    have h3 : n < m := (cut_strictMono x).lt_iff_lt.1 (by omega)
    have h4 : m < n + 1 := (cut_strictMono x).lt_iff_lt.1 (by omega)
    omega

/-- The letter before a cut point tells which block ends there. -/
theorem fibSubst_cut_pred (x : ℤ → Bool) (n : ℤ) : fibSubst x (cut x (n + 1) - 1) = !x n := by
  have h1 := cut_succ x n
  cases hx : x n with
  | false =>
    rw [hx] at h1
    have h2 : cut x (n + 1) = cut x n + 1 := h1
    have h3 : cut x (n + 1) - 1 = cut x n := by omega
    exact (congrArg (fibSubst x) h3).trans (fibSubst_cut x n)
  | true =>
    rw [hx] at h1
    have h2 : cut x (n + 1) = cut x n + 2 := h1
    have h3 : cut x (n + 1) - 1 = cut x n + 1 := by omega
    exact ((congrArg (fibSubst x) h3).trans (fibSubst_cut_succ x n)).trans (congrArg not hx)

theorem fibSubst_injective : Function.Injective fibSubst := by
  intro x y h
  have hs : ∀ n, cut x n = cut y n → x n = y n := fun n hn ↦ by
    have h1 := fibSubst_cut_succ x n
    rw [h, hn, fibSubst_cut_succ y n] at h1
    simpa using h1.symm
  have hp : ∀ n, cut x (n + 1) = cut y (n + 1) → x n = y n := fun n hn ↦ by
    have h1 := fibSubst_cut_pred x n
    rw [h, hn, fibSubst_cut_pred y n] at h1
    simpa using h1.symm
  have hc : ∀ n, cut x n = cut y n := by
    intro n
    induction n using Int.induction_on with
    | zero => rw [cut_zero, cut_zero]
    | succ i ih => rw [cut_succ, cut_succ, ih, hs _ ih]
    | pred i ih =>
      have h1 := hp (-(i : ℤ) - 1) (by rw [sub_add_cancel]; exact ih)
      have h2 := cut_succ x (-(i : ℤ) - 1)
      have h3 := cut_succ y (-(i : ℤ) - 1)
      rw [sub_add_cancel] at h2 h3
      rw [h1] at h2
      omega
  exact funext fun n ↦ hs n (hc n)

/-- `σ(T x) = T^m σ(x)`, where `m` is the length of the block of `x 0`. -/
theorem fibSubst_shift (x : ℤ → Bool) (i : ℤ) :
    fibSubst (fun k ↦ x (1 + k)) i = fibSubst x (len (x 0) + i) := by
  have hc : ∀ n, cut (fun k ↦ x (1 + k)) n = cut x (1 + n) - cut x 1 :=
    cut_unique (u := fun n ↦ cut x (1 + n) - cut x 1) (by simp) fun n ↦ by
      rw [← add_assoc, cut_succ]
      ring
  have h1 : cut x 1 = len (x 0) := by
    have h := cut_succ x 0
    rwa [zero_add, cut_zero, zero_add] at h
  rw [Bool.eq_iff_iff, fibSubst_eq_true, fibSubst_eq_true]
  constructor
  · rintro ⟨n, hn⟩
    rw [hc] at hn
    exact ⟨1 + n, by omega⟩
  · rintro ⟨n, hn⟩
    refine ⟨n - 1, ?_⟩
    rw [hc, show (1 : ℤ) + (n - 1) = n by ring]
    omega

theorem fibSubst_mem {x : ℤ → Bool} (hx : x ∈ carrier) : fibSubst x ∈ carrier := by
  refine mem_carrier.2 fun a L ↦ ?_
  obtain ⟨n, m, hn, hna, hm0, hm⟩ :
      ∃ (n : ℤ) (m : ℕ), n ≤ 0 ∧ n ≤ a ∧ 0 ≤ n + m ∧ a + L ≤ n + m :=
    ⟨-(a.natAbs : ℤ), 2 * a.natAbs + L, by omega, by omega, by omega, by omega⟩
  obtain ⟨b, hb⟩ := mem_carrier.1 hx n m
  have hc := cut_window hb
  have h1 := cut_le x hn
  have h2 := le_cut x hm0
  refine ⟨pos b + (a - cut x n).toNat, fun i hi ↦ ?_⟩
  rw [Bool.eq_iff_iff, fibSubst_eq_true, word_eq_true_iff]
  constructor
  · rintro ⟨j, hj⟩
    have h3 : n ≤ j := (cut_strictMono x).le_iff_le.1 (by omega)
    have h4 : j < n + m := (cut_strictMono x).lt_iff_lt.1 (by omega)
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = n + t := ⟨(j - n).toNat, by omega⟩
    have h5 := hc t (by omega)
    exact ⟨b + t, by omega⟩
  · rintro ⟨j, hj⟩
    have h6 := hc m le_rfl
    have h3 : b ≤ j := pos_strictMono.le_iff_le.1 (by omega)
    have h4 : j < b + m := pos_strictMono.lt_iff_lt.1 (by omega)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h3
    have h5 := hc t (by omega)
    exact ⟨n + t, by omega⟩

/-! ## Desubstitution -/

/-- A relation that can be continued in both directions has two-sided chains. -/
theorem exists_int_chain {α : Type*} {R : α → α → Prop} (a₀ : α) (fwd : ∀ a, ∃ b, R a b)
    (bwd : ∀ b, ∃ a, R a b) : ∃ u : ℤ → α, u 0 = a₀ ∧ ∀ n, R (u n) (u (n + 1)) := by
  choose s hs using fwd
  choose t ht using bwd
  let u : ℤ → α := fun n ↦
    Int.rec (motive := fun _ ↦ α) (fun k ↦ s^[k] a₀) (fun k ↦ t^[k + 1] a₀) n
  refine ⟨u, rfl, fun n ↦ ?_⟩
  rcases n with k | k
  · change R (s^[k] a₀) (s^[k + 1] a₀)
    rw [Function.iterate_succ_apply']
    exact hs _
  · rcases k with _ | k
    · exact ht a₀
    · change R (t^[k + 1 + 1] a₀) (t^[k + 1] a₀)
      rw [Function.iterate_succ_apply' t (k + 1)]
      exact ht _

/-- **Desubstitution.** A sequence of the subshift with the letter `a` at `0` is cut in exactly one
way into blocks `ab` and `a`, and the sequence of the blocks is again in the subshift. -/
theorem exists_fibSubst {y : ℤ → Bool} (hy : y ∈ carrier) (h0 : y 0 = true) :
    ∃ x ∈ carrier, fibSubst x = y := by
  have hbb : ∀ i, y i = false → y (i + 1) = true := by
    intro i hi
    obtain ⟨b, hb⟩ := mem_carrier.1 hy i 2
    have h1 := hb 0 (by omega)
    have h2 := hb 1 (by omega)
    simp only [Nat.cast_zero, add_zero] at h1
    simp only [Nat.cast_one] at h2
    rw [h2]
    exact word_succ_of_false (h1.symm.trans hi)
  have fwd : ∀ i : {i : ℤ // y i = true}, ∃ j : {i : ℤ // y i = true},
      (j : ℤ) = i + len (!y (i + 1)) := by
    rintro ⟨i, hi⟩
    cases h : y (i + 1) with
    | true =>
      refine ⟨⟨i + 1, h⟩, ?_⟩
      simp [len]
    | false =>
      have h2 : y (i + 2) = true := by
        have h3 := hbb (i + 1) h
        rwa [show i + 1 + 1 = i + 2 by ring] at h3
      refine ⟨⟨i + 2, h2⟩, ?_⟩
      simp [len]
  have bwd : ∀ j : {i : ℤ // y i = true}, ∃ i : {i : ℤ // y i = true},
      (j : ℤ) = i + len (!y (i + 1)) := by
    rintro ⟨j, hj⟩
    cases h : y (j - 1) with
    | true =>
      refine ⟨⟨j - 1, h⟩, ?_⟩
      change j = j - 1 + (len (!y (j - 1 + 1)) : ℤ)
      rw [show j - 1 + 1 = j by ring, hj]
      change j = j - 1 + 1
      ring
    | false =>
      have h2 : y (j - 2) = true := by
        by_contra hcon
        have h3 := hbb (j - 2) (Bool.eq_false_iff.2 hcon)
        rw [show j - 2 + 1 = j - 1 by ring, h] at h3
        exact absurd h3 (by decide)
      refine ⟨⟨j - 2, h2⟩, ?_⟩
      change j = j - 2 + (len (!y (j - 2 + 1)) : ℤ)
      rw [show j - 2 + 1 = j - 1 by ring, h]
      change j = j - 2 + 2
      ring
  obtain ⟨u, hu0, hu⟩ := exists_int_chain (⟨0, h0⟩ : {i : ℤ // y i = true}) fwd bwd
  obtain ⟨x, hx⟩ : ∃ x : ℤ → Bool, ∀ n, x n = !y ((u n : ℤ) + 1) := ⟨_, fun _ ↦ rfl⟩
  have hcut : ∀ n, cut x n = (u n : ℤ) :=
    cut_unique (u := fun n ↦ (u n : ℤ)) (congrArg Subtype.val hu0) fun n ↦ by
      rw [hx n]
      exact hu n
  have hy1 : ∀ n, y (cut x n) = true := fun n ↦ by
    rw [hcut n]
    exact (u n).2
  have hx1 : ∀ n, x n = !y (cut x n + 1) := fun n ↦ by
    rw [hcut n]
    exact hx n
  refine ⟨x, mem_carrier.2 fun n m ↦ ?_, funext fun i ↦ ?_⟩
  · obtain ⟨b, hb⟩ := mem_carrier.1 hy (cut x n) ((cut x (n + m) - cut x n).toNat + 1)
    obtain ⟨c, rfl⟩ : ∃ c, pos c = b := by
      have h1 := hb 0 (by omega)
      simp only [Nat.cast_zero, add_zero] at h1
      exact (word_eq_true_iff b).1 (h1.symm.trans (hy1 n))
    have hl : ∀ i : ℕ, i < m → cut x (n + i) = cut x n + ((pos (c + i) : ℤ) - pos c) →
        x (n + i) = word (c + i) := by
      intro i hi hci
      have h1 : cut x (n + i) < cut x (n + m) := cut_strictMono x (by omega)
      have h2 : pos c ≤ pos (c + i) := pos_strictMono.monotone (Nat.le_add_right c i)
      have h3 := hb (pos (c + i) - pos c + 1) (by omega)
      rw [show cut x n + ((pos (c + i) - pos c + 1 : ℕ) : ℤ) = cut x (n + i) + 1 by omega,
        show pos c + (pos (c + i) - pos c + 1) = pos (c + i) + 1 by omega,
        word_pos_succ] at h3
      rw [hx1, h3, Bool.not_not]
    have hc : ∀ i : ℕ, i ≤ m → cut x (n + i) = cut x n + ((pos (c + i) : ℤ) - pos c) := by
      intro i
      induction i with
      | zero =>
        intro _
        simp
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := cut_succ x (n + i)
        have h3 := pos_succ (c + i)
        rw [hl i (by omega) h1] at h2
        have e : n + ((i + 1 : ℕ) : ℤ) = n + i + 1 := by
          push_cast
          ring
        have e2 : c + (i + 1) = c + i + 1 := rfl
        rw [e, e2]
        omega
    exact ⟨c, fun i hi ↦ hl i hi (hc i hi.le)⟩
  · rw [Bool.eq_iff_iff, fibSubst_eq_true]
    constructor
    · rintro ⟨n, rfl⟩
      exact hy1 n
    · intro hi
      obtain ⟨n, h1, h2⟩ := exists_cut_le x i
      refine ⟨n, ?_⟩
      by_contra hne
      have h3 := cut_succ x n
      have h4 : i = cut x n + 1 ∧ x n = true := by
        cases hxn : x n with
        | false =>
          rw [hxn] at h3
          have h5 : cut x (n + 1) = cut x n + 1 := h3
          exfalso
          omega
        | true =>
          rw [hxn] at h3
          have h5 : cut x (n + 1) = cut x n + 2 := h3
          exact ⟨by omega, rfl⟩
      have h5 := hx1 n
      rw [h4.2, ← h4.1, hi] at h5
      exact absurd h5 (by decide)

/-! ## The space -/

/-- The Fibonacci subshift. -/
abbrev X : Type := ↥carrier

instance : CompactSpace X :=
  isCompact_iff_compactSpace.mp isClosed_carrier.isCompact

/-- The shift by `n` on points of `X`. -/
def shiftMap (n : ℤ) (y : X) : X := ⟨fun k ↦ y.1 (n + k), shift_mem n y.2⟩

theorem continuous_shiftMap (n : ℤ) : Continuous (shiftMap n) :=
  (show Continuous fun y : X ↦ fun k ↦ y.1 (n + k) from
    continuous_pi fun k ↦ (continuous_apply (n + k)).comp continuous_subtype_val).subtype_mk
      fun y ↦ shift_mem n y.2

theorem shiftMap_add (m n : ℤ) (y : X) : shiftMap (m + n) y = shiftMap m (shiftMap n y) :=
  Subtype.ext <| funext fun k ↦ by
    change y.1 (m + n + k) = y.1 (n + (m + k))
    rw [show m + n + k = n + (m + k) by ring]

theorem shiftMap_zero (y : X) : shiftMap 0 y = y :=
  Subtype.ext <| funext fun k ↦ by
    change y.1 (0 + k) = y.1 k
    rw [zero_add]

/-- The shift homeomorphism: `(shiftBy n y) k = y (n + k)`. -/
def shiftBy (n : ℤ) : X ≃ₜ X where
  toFun := shiftMap n
  invFun := shiftMap (-n)
  left_inv y := by rw [← shiftMap_add, neg_add_cancel, shiftMap_zero]
  right_inv y := by rw [← shiftMap_add, add_neg_cancel, shiftMap_zero]
  continuous_toFun := continuous_shiftMap n
  continuous_invFun := continuous_shiftMap (-n)

theorem shiftBy_apply (n : ℤ) (y : X) (k : ℤ) : (shiftBy n y).1 k = y.1 (n + k) := rfl

theorem shiftBy_add (m n : ℤ) (y : X) : shiftBy (m + n) y = shiftBy m (shiftBy n y) :=
  shiftMap_add m n y

theorem shiftBy_zero (y : X) : shiftBy 0 y = y := shiftMap_zero y

/-- The substitution on the subshift. -/
noncomputable def sig (x : X) : X := ⟨fibSubst x.1, fibSubst_mem x.2⟩

theorem sig_injective : Function.Injective sig := fun _ _ h ↦
  Subtype.ext (fibSubst_injective (congrArg Subtype.val h))

theorem sig_shift (x : X) : sig (shiftBy 1 x) = shiftBy (len (x.1 0)) (sig x) :=
  Subtype.ext (funext fun i ↦ fibSubst_shift x.1 i)

theorem sig_zero (x : X) : (sig x).1 0 = true :=
  fibSubst_eq_true.2 ⟨0, cut_zero _⟩

theorem exists_sig {y : X} (h : y.1 0 = true) : ∃ x : X, sig x = y := by
  obtain ⟨x, hx, hxy⟩ := exists_fibSubst y.2 h
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-! ## Points and periodic models -/

theorem twoSided_mem : twoSided ∈ carrier := by
  refine mem_carrier.2 fun a L ↦ ?_
  obtain ⟨m, hm⟩ : ∃ m : ℕ, a.natAbs + L < Nat.fib (2 * m + 2) :=
    ⟨a.natAbs + L, by
      have h := le_fib (a.natAbs + L)
      omega⟩
  exact ⟨((Nat.fib (2 * m + 3) : ℤ) + Nat.fib (2 * m + 2) + a).toNat, fun i hi ↦
    twoSided_eq_word m (by omega) (by omega) (by omega)⟩

/-- A point of the subshift. -/
def basePoint : X := ⟨twoSided, twoSided_mem⟩

theorem exists_eq_false : ∃ y : X, y.1 0 = false := ⟨shiftBy 1 basePoint, word_one⟩

/-- **Periodic models.** There are periodic sequences of arbitrarily large period whose windows of
radius `ρ` are those of the subshift. They are the sequences `(σ^{2m}(a))^∞`. -/
theorem exists_periodic_model (ρ : ℕ) :
    ∃ N : ℕ, 2 * ρ < N ∧ ∃ p : ZMod N → Bool,
      (∀ n : ZMod N, ∃ x : X, ∀ k : ℤ, |k| ≤ ρ → x.1 k = p (n + k)) ∧
        ∀ y : X, ∃ n : ZMod N, ∀ k : ℤ, |k| ≤ ρ → y.1 k = p (n + k) := by
  obtain ⟨M, hM⟩ := exists_bound (2 * ρ + 1)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, M + 2 * ρ + 1 < Nat.fib (2 * m + 2) :=
    ⟨M + 2 * ρ + 1, by
      have h := le_fib (M + 2 * ρ + 1)
      omega⟩
  obtain ⟨N, hN⟩ : ∃ N, N = Nat.fib (2 * m + 2) := ⟨_, rfl⟩
  rw [← hN] at hm
  have hne : NeZero N := ⟨by omega⟩
  have hp : ∀ (n : ZMod N) (k : ℤ) (w : ℕ) (e : ℤ), w < N → (w : ℤ) = n.val + k + e * N →
      word (n + (k : ZMod N)).val = word w := by
    intro n k w e hw h
    have h1 : n + (k : ZMod N) = (w : ZMod N) := by
      have h2 := congrArg (Int.cast : ℤ → ZMod N) h
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at h2
      rw [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, add_zero] at h2
      exact h2.symm
    rw [h1, ZMod.val_natCast_of_lt hw]
  refine ⟨N, by omega, fun n ↦ word n.val, fun n ↦ ?_, fun y ↦ ?_⟩
  · have hv := ZMod.val_lt n
    obtain ⟨t, ht1, ht2, ht3⟩ :
        ∃ t : ℤ, -(N : ℤ) + ρ ≤ t ∧ t + ρ < N ∧ (t = n.val ∨ t = n.val - N) := by
      rcases Nat.lt_or_ge (n.val + ρ) N with h | h
      · exact ⟨n.val, by omega, by omega, Or.inl rfl⟩
      · exact ⟨n.val - N, by omega, by omega, Or.inr rfl⟩
    refine ⟨shiftBy t basePoint, fun k hk ↦ ?_⟩
    obtain ⟨hk1, hk2⟩ := abs_le.1 hk
    change twoSided (t + k) = word (n + (k : ZMod N)).val
    obtain ⟨w, hw1, hw2⟩ : ∃ w : ℕ, w < N ∧ ((w : ℤ) = t + k ∨ (w : ℤ) = t + k + N) := by
      rcases lt_or_ge (t + k) 0 with h | h
      · exact ⟨(t + k + N).toNat, by omega, Or.inr (by omega)⟩
      · exact ⟨(t + k).toNat, by omega, Or.inl (by omega)⟩
    have h1 : twoSided (t + k) = word w :=
      twoSided_eq m (by rw [← hN]; omega) (by rw [← hN]; omega) (by rwa [← hN])
        (by rwa [← hN])
    have h2 : word (n + (k : ZMod N)).val = word w := by
      rcases ht3 with h3 | h3 <;> rcases hw2 with h4 | h4
      · exact hp n k w 0 hw1 (by omega)
      · exact hp n k w 1 hw1 (by omega)
      · exact hp n k w (-1) hw1 (by omega)
      · exact hp n k w 0 hw1 (by omega)
    rw [h1, h2]
  · obtain ⟨b, hb⟩ := mem_carrier.1 y.2 (-(ρ : ℤ)) (2 * ρ + 1)
    obtain ⟨b', hb', hbb⟩ := hM b
    refine ⟨((b' + ρ : ℕ) : ZMod N), fun k hk ↦ ?_⟩
    obtain ⟨hk1, hk2⟩ := abs_le.1 hk
    have hv : ((b' + ρ : ℕ) : ZMod N).val = b' + ρ := ZMod.val_natCast_of_lt (by omega)
    have h1 := hb (k + ρ).toNat (by omega)
    rw [show -(ρ : ℤ) + ((k + ρ).toNat : ℤ) = k by omega, hbb _ (by omega)] at h1
    rw [h1]
    exact (hp _ k _ 0 (by omega) (by rw [hv]; omega)).symm

end Fibonacci

end KerrLi
