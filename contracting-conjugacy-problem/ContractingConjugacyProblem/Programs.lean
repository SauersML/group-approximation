/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Computability.Primrec.List
public import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.Abel

/-!
# Small programs for primitive recursive functions

A program works on registers, which contain natural numbers. It can add `1` to a register, do one program after another,
and repeat a program as long as a register is not empty, taking `1` away each time. For every primitive recursive function
there is a program that adds its value to a register and leaves everything else as it was (`computes_of_primrec'`). The
proof is an induction over Mathlib's definition `Nat.Primrec'` of the primitive recursive functions of several variables.
-/

@[expose] public section

set_option autoImplicit false

open Finsupp (single)

namespace ContractingConjugacyProblem

/-! ### Programs -/

/-- Programs that work on registers. -/
inductive Prog : Type
  /-- Do nothing. -/
  | nop
  /-- Add `1` to the register `r`. -/
  | inc (r : ℕ)
  /-- First `a`, then `b`. -/
  | seq (a b : Prog)
  /-- As long as the register `r` is not empty: take `1` away from it and do `c`. -/
  | loop (r : ℕ) (c : Prog)
  deriving Countable

/-- The contents of the registers. Only finitely many registers are not empty. -/
abbrev Regs : Type := ℕ →₀ ℕ

/-- If the program `c` starts with the contents `v`, it stops, and then the contents are `w`. -/
inductive Runs : Prog → Regs → Regs → Prop
  | nop (v : Regs) : Runs .nop v v
  | inc (r : ℕ) (v : Regs) : Runs (.inc r) v (v + single r 1)
  | seq {a b : Prog} {v w z : Regs} : Runs a v w → Runs b w z → Runs (.seq a b) v z
  | done {r : ℕ} {c : Prog} {v : Regs} : v r = 0 → Runs (.loop r c) v v
  | again {r : ℕ} {c : Prog} {v w z : Regs} : Runs c v w → Runs (.loop r c) w z → Runs (.loop r c) (v + single r 1) z

/-! ### Rules for the contents -/

theorem add_at (v w : Regs) (r : ℕ) : (v + w) r = v r + w r := rfl

theorem at_zero {v w : Regs} {r : ℕ} (hv : v r = 0) (hw : w r = 0) : (v + w) r = 0 := by
  rw [add_at, hv, hw, Nat.add_zero]

theorem other {r a : ℕ} (x : ℕ) (h : r ≠ a) : (single a x : Regs) r = 0 := Finsupp.single_eq_of_ne h

/-! ### Loops -/

/-- If one round of the loop takes the contents `s y` to `s (y + 1)`, then `x` rounds take `s y` to `s (y + x)`. -/
theorem Runs.loop_from {r : ℕ} {c : Prog} (s : ℕ → Regs) (hs : ∀ y, s y r = 0)
    (h : ∀ y x, Runs c (s y + single r x) (s (y + 1) + single r x)) :
    ∀ x y, Runs (.loop r c) (s y + single r x) (s (y + x))
  | 0, y => by
    rw [Finsupp.single_zero, add_zero, Nat.add_zero]
    exact .done (hs y)
  | x + 1, y => by
    have h1 : s y + single r (x + 1) = s y + single r x + single r 1 := by rw [Finsupp.single_add r x 1, add_assoc]
    have h2 : y + (x + 1) = y + 1 + x := by omega
    rw [h1, h2]
    exact .again (h y x) (Runs.loop_from s hs h x (y + 1))

theorem Runs.loop_all {r : ℕ} {c : Prog} (s : ℕ → Regs) (hs : ∀ y, s y r = 0)
    (h : ∀ y x, Runs c (s y + single r x) (s (y + 1) + single r x)) (x : ℕ) :
    Runs (.loop r c) (s 0 + single r x) (s x) := by
  have h1 := Runs.loop_from s hs h x 0
  rwa [Nat.zero_add] at h1

/-- Empty the register `a`. -/
def drain (a : ℕ) : Prog := .loop a .nop

theorem runs_drain {a : ℕ} {v : Regs} (x : ℕ) (hv : v a = 0) : Runs (drain a) (v + single a x) v :=
  Runs.loop_all (fun _ => v) (fun _ => hv) (fun _ _ => .nop _) x

/-- Pour the contents of the register `a` into the register `b`. -/
def pour (a b : ℕ) : Prog := .loop a (.inc b)

theorem runs_pour {a b : ℕ} {v : Regs} (hab : a ≠ b) (x : ℕ) (hv : v a = 0) :
    Runs (pour a b) (v + single a x) (v + single b x) := by
  have h : Runs (pour a b) (v + single b 0 + single a x) (v + single b x) :=
    Runs.loop_all (fun y => v + single b y) (fun y => at_zero hv (other y hab)) (fun y x => by
      have h1 : v + single b (y + 1) + single a x = v + single b y + single a x + single b 1 := by
        rw [Finsupp.single_add b y 1]
        abel
      show Runs (.inc b) (v + single b y + single a x) (v + single b (y + 1) + single a x)
      rw [h1]
      exact .inc b _) x
  rwa [Finsupp.single_zero, add_zero] at h

/-- Add the contents of the register `a` to the register `o`. The register `t` is a help and must be empty. -/
def copy (a o t : ℕ) : Prog := .seq (.loop a (.seq (.inc o) (.inc t))) (pour t a)

theorem runs_copy {a o t : ℕ} {v : Regs} (hao : a ≠ o) (hat : a ≠ t) (hot : o ≠ t) (hv : v t = 0) :
    Runs (copy a o t) v (v + single o (v a)) := by
  obtain ⟨w, x, hw, h0⟩ : ∃ (w : Regs) (x : ℕ), w a = 0 ∧ v = w + single a x :=
    ⟨v.erase a, v a, Finsupp.erase_same, (Finsupp.erase_add_single a v).symm⟩
  have hx : v a = x := by rw [h0, add_at, hw, Finsupp.single_eq_same, Nat.zero_add]
  have hwt : w t = 0 := by
    rw [h0, add_at] at hv
    exact (Nat.add_eq_zero_iff.1 hv).1
  have h1 : Runs (.loop a (.seq (.inc o) (.inc t))) (w + single o 0 + single t 0 + single a x)
      (w + single o x + single t x) :=
    Runs.loop_all (fun y => w + single o y + single t y)
      (fun y => at_zero (at_zero hw (other y hao)) (other y hat)) (fun y x => by
        have h2 : w + single o (y + 1) + single t (y + 1) + single a x =
            w + single o y + single t y + single a x + single o 1 + single t 1 := by
          rw [Finsupp.single_add o y 1, Finsupp.single_add t y 1]
          abel
        show Runs (.seq (.inc o) (.inc t)) (w + single o y + single t y + single a x)
          (w + single o (y + 1) + single t (y + 1) + single a x)
        rw [h2]
        exact .seq (.inc o _) (.inc t _)) x
  rw [Finsupp.single_zero, Finsupp.single_zero, add_zero, add_zero] at h1
  have h3 : Runs (pour t a) (w + single o x + single t x) (w + single o x + single a x) :=
    runs_pour hat.symm x (at_zero hwt (other x hot.symm))
  rw [hx, h0, add_right_comm w (single a x) (single o x)]
  exact .seq h1 h3

/-! ### Functions that programs compute -/

/-- The function `f` can be computed: for every choice of registers `i 0, i 1, ...` for the arguments and `o` for the
value there is a program that adds the value to the register `o` and leaves all other registers as they were, if the
registers from `N` on are empty at the start. The registers `i 0, i 1, ...` and `o` are below `N`. -/
def Computes {n : ℕ} (f : List.Vector ℕ n → ℕ) : Prop :=
  ∀ (i : Fin n → ℕ) (o N : ℕ), (∀ j, i j < N) → (∀ j, i j ≠ o) → o < N →
    ∃ c : Prog, ∀ v : Regs, (∀ r, N ≤ r → v r = 0) → Runs c v (v + single o (f (List.Vector.ofFn fun j => v (i j))))

theorem ofFn_succ {n : ℕ} (f : Fin (n + 1) → ℕ) :
    List.Vector.ofFn f = f 0 ::ᵥ List.Vector.ofFn fun j => f j.succ := rfl

theorem computes_zero : Computes fun _ : List.Vector ℕ 0 => 0 := fun _ o _ _ _ _ =>
  ⟨.nop, fun v _ => by
    show Runs .nop v (v + single o 0)
    rw [Finsupp.single_zero, add_zero]
    exact .nop v⟩

theorem computes_get {n : ℕ} (k : Fin n) : Computes fun v : List.Vector ℕ n => v.get k := fun i o N hi hio ho =>
  ⟨copy (i k) o N, fun v hv => by
    show Runs (copy (i k) o N) v (v + single o ((List.Vector.ofFn fun j => v (i j)).get k))
    rw [List.Vector.get_ofFn]
    exact runs_copy (hio k) (hi k).ne ho.ne (hv N (Nat.le_refl N))⟩

theorem computes_succ : Computes fun v : List.Vector ℕ 1 => v.head.succ := fun i o N hi hio ho =>
  ⟨.seq (copy (i 0) o N) (.inc o), fun v hv => by
    have h1 : v + single o (v (i 0) + 1) = v + single o (v (i 0)) + single o 1 := by
      rw [Finsupp.single_add o _ 1, add_assoc]
    have h2 : (List.Vector.ofFn fun j => v (i j)).head = v (i 0) := rfl
    show Runs (.seq (copy (i 0) o N) (.inc o)) v (v + single o ((List.Vector.ofFn fun j => v (i j)).head + 1))
    rw [h2, h1]
    exact .seq (runs_copy (hio 0) (hi 0).ne ho.ne (hv N (Nat.le_refl N))) (.inc o _)⟩

/-! ### Composition -/

/-- The first `k` of the functions `g 0, g 1, ...` can be computed one after another into the registers `N, N + 1, ...`. -/
theorem exists_fill {m n : ℕ} {g : Fin n → List.Vector ℕ m → ℕ} (hg : ∀ j, Computes (g j)) {i : Fin m → ℕ} {N : ℕ}
    (hi : ∀ j, i j < N) : ∀ k : ℕ, k ≤ n → ∃ c : Prog, ∀ v : Regs, (∀ r, N ≤ r → v r = 0) → ∃ w : Regs,
      Runs c v (v + w) ∧ (∀ j : Fin n, j.1 < k → w (N + j.1) = g j (List.Vector.ofFn fun l => v (i l))) ∧
      (∀ r, r < N → w r = 0) ∧ ∀ r, N + k ≤ r → w r = 0
  | 0, _ => ⟨.nop, fun v _ => ⟨0, by
      rw [add_zero]
      exact .nop v, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | k + 1, hk => by
    obtain ⟨c, hc⟩ := exists_fill hg hi k (Nat.le_of_succ_le hk)
    obtain ⟨d, hd⟩ := hg ⟨k, hk⟩ i (N + k) (N + k + 1) (fun j => by have := hi j; omega)
      (fun j => by have := hi j; omega) (Nat.lt_succ_self _)
    refine ⟨.seq c d, fun v hv => ?_⟩
    obtain ⟨w, h1, h2, h3, h4⟩ := hc v hv
    have h5 := hd (v + w) fun r hr => at_zero (hv r (by omega)) (h4 r (by omega))
    have h6 : (fun l => (v + w) (i l)) = fun l => v (i l) := funext fun l => by rw [add_at, h3 _ (hi l), Nat.add_zero]
    rw [h6, add_assoc] at h5
    refine ⟨_, .seq h1 h5, fun j hj => ?_, fun r hr => at_zero (h3 r hr) (other _ (by omega)),
      fun r hr => at_zero (h4 r (by omega)) (other _ (by omega))⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · rw [add_at, h2 j h, other _ (show N + j.1 ≠ N + k by omega), Nat.add_zero]
    · obtain rfl : j = ⟨k, hk⟩ := Fin.ext h
      show (w + single (N + k) _) (N + k) = _
      rw [add_at, h4 _ (Nat.le_refl _), Finsupp.single_eq_same, Nat.zero_add]

/-- The registers `N, ..., N + k - 1` can be emptied. -/
theorem exists_drain (N : ℕ) : ∀ k : ℕ, ∃ c : Prog, ∀ v w : Regs, (∀ r, N ≤ r → v r = 0) → (∀ r, r < N → w r = 0) →
    (∀ r, N + k ≤ r → w r = 0) → Runs c (v + w) v
  | 0 => ⟨.nop, fun v w _ h1 h2 => by
      have h : w = 0 := Finsupp.ext fun r => show w r = 0 from (Nat.lt_or_ge r N).elim (h1 r) (h2 r)
      rw [h, add_zero]
      exact .nop v⟩
  | k + 1 => by
    obtain ⟨c, hc⟩ := exists_drain N k
    refine ⟨.seq (drain (N + k)) c, fun v w hv h1 h2 => ?_⟩
    have h3 : v + w = v + w.erase (N + k) + single (N + k) (w (N + k)) := by
      rw [add_assoc, Finsupp.erase_add_single]
    have h4 : ∀ r, w r = 0 → w.erase (N + k) r = 0 := fun r hr => by
      by_cases h : r = N + k
      · rw [h]
        exact Finsupp.erase_same
      · rw [Finsupp.erase_ne h]
        exact hr
    rw [h3]
    refine .seq (runs_drain _ (at_zero (hv _ (Nat.le_add_right N k)) Finsupp.erase_same))
      (hc v _ hv (fun r hr => h4 r (h1 r hr)) fun r hr => ?_)
    rcases Nat.lt_or_eq_of_le hr with h | h
    · exact h4 r (h2 r h)
    · rw [← h]
      exact Finsupp.erase_same

theorem computes_comp {m n : ℕ} {f : List.Vector ℕ n → ℕ} {g : Fin n → List.Vector ℕ m → ℕ} (hf : Computes f)
    (hg : ∀ j, Computes (g j)) : Computes fun a => f (List.Vector.ofFn fun j => g j a) := by
  intro i o N hi hio ho
  obtain ⟨c, hc⟩ := exists_fill hg hi n (Nat.le_refl n)
  obtain ⟨d, hd⟩ := hf (fun j => N + j.1) o (N + n) (fun j => Nat.add_lt_add_left j.2 N)
    (fun j => show N + j.1 ≠ o by omega) (by omega)
  obtain ⟨e, he⟩ := exists_drain N n
  refine ⟨.seq c (.seq d e), fun v hv => ?_⟩
  obtain ⟨w, h1, h2, h3, h4⟩ := hc v hv
  have h5 := hd (v + w) fun r hr => at_zero (hv r (by omega)) (h4 r hr)
  have h6 : (fun j : Fin n => (v + w) (N + j.1)) = fun j => g j (List.Vector.ofFn fun l => v (i l)) :=
    funext fun j => by rw [add_at, hv _ (Nat.le_add_right N _), h2 j j.2, Nat.zero_add]
  have h7 : Runs d (v + w) (v + w + single o (f (List.Vector.ofFn fun j => g j (List.Vector.ofFn fun l => v (i l))))) := by
    rw [← h6]
    exact h5
  rw [add_right_comm] at h7
  exact .seq h1 (.seq h7 (he _ w (fun r hr => at_zero (hv r hr) (other _ (by omega))) h3 h4))

/-! ### Recursion -/

theorem forall_two {n : ℕ} {p : Fin (n + 2) → Prop} (h0 : p 0) (h1 : p 1) (h : ∀ j : Fin n, p j.succ.succ) (j) : p j := by
  refine Fin.cases h0 (fun j => ?_) j
  exact Fin.cases h1 h j

/-- The registers `N`, `N + 1`, `N + 2`, `N + 3` contain the value so far, the number of the round, the number of rounds
that are left, and the next value. -/
theorem computes_prec {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n + 2) → ℕ} (hf : Computes f)
    (hg : Computes g) : Computes fun v : List.Vector ℕ (n + 1) =>
      v.head.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail) := by
  intro i o N hi hio ho
  have h0N := hi 0
  have hiN : ∀ j : Fin n, i j.succ < N := fun j => hi _
  obtain ⟨c, hc⟩ := hf (fun j => i j.succ) N (N + 4) (fun j => show i j.succ < N + 4 by have := hiN j; omega)
    (fun j => show i j.succ ≠ N by have := hiN j; omega) (by omega)
  obtain ⟨d, hd⟩ := hg (Fin.cons (N + 1) (Fin.cons N fun j => i j.succ)) (N + 3) (N + 4)
    (forall_two (p := fun j => (Fin.cons (N + 1) (Fin.cons N fun j => i j.succ) : Fin (n + 2) → ℕ) j < N + 4)
      (show N + 1 < N + 4 by omega) (show N < N + 4 by omega) fun j =>
      show i j.succ < N + 4 by have := hiN j; omega)
    (forall_two (p := fun j => (Fin.cons (N + 1) (Fin.cons N fun j => i j.succ) : Fin (n + 2) → ℕ) j ≠ N + 3)
      (show N + 1 ≠ N + 3 by omega) (show N ≠ N + 3 by omega) fun j =>
      show i j.succ ≠ N + 3 by have := hiN j; omega) (by omega)
  refine ⟨.seq (copy (i 0) (N + 2) (N + 4)) (.seq c (.seq
    (.loop (N + 2) (.seq d (.seq (drain N) (.seq (pour (N + 3) N) (.inc (N + 1))))))
    (.seq (pour N o) (drain (N + 1))))), fun v hv => ?_⟩
  have v0 : v N = 0 := hv _ (by omega)
  have v1 : v (N + 1) = 0 := hv _ (by omega)
  have v2 : v (N + 2) = 0 := hv _ (by omega)
  have v3 : v (N + 3) = 0 := hv _ (by omega)
  obtain ⟨T, hT⟩ : ∃ T, T = List.Vector.ofFn fun j : Fin n => v (i j.succ) := ⟨_, rfl⟩
  obtain ⟨F, F0, F1, hF⟩ : ∃ F : ℕ → ℕ, F 0 = f T ∧ (∀ y, F (y + 1) = g (y ::ᵥ F y ::ᵥ T)) ∧
      Nat.rec (motive := fun _ => ℕ) (f (List.Vector.ofFn fun j => v (i j)).tail)
        (fun y IH => g (y ::ᵥ IH ::ᵥ (List.Vector.ofFn fun j => v (i j)).tail))
        (List.Vector.ofFn fun j => v (i j)).head = F (v (i 0)) := by
    refine ⟨fun y => Nat.rec (motive := fun _ => ℕ) (f T) (fun y IH => g (y ::ᵥ IH ::ᵥ T)) y, rfl, fun _ => rfl, ?_⟩
    rw [ofFn_succ fun j => v (i j), List.Vector.head_cons, List.Vector.tail_cons, hT]
  -- one round of the loop
  have hround : ∀ y x, Runs (.seq d (.seq (drain N) (.seq (pour (N + 3) N) (.inc (N + 1)))))
      (v + single N (F y) + single (N + 1) y + single (N + 2) x)
      (v + single N (F (y + 1)) + single (N + 1) (y + 1) + single (N + 2) x) := by
    intro y x
    have a1 := hd (v + single N (F y) + single (N + 1) y + single (N + 2) x) fun r hr =>
      at_zero (at_zero (at_zero (hv r (by omega)) (other _ (by omega))) (other _ (by omega))) (other _ (by omega))
    have e0 : (v + single N (F y) + single (N + 1) y + single (N + 2) x) N = F y := by
      simp only [add_at, v0, Finsupp.single_eq_same, other y (show N ≠ N + 1 by omega),
        other x (show N ≠ N + 2 by omega), Nat.add_zero, Nat.zero_add]
    have e1 : (v + single N (F y) + single (N + 1) y + single (N + 2) x) (N + 1) = y := by
      simp only [add_at, v1, Finsupp.single_eq_same, other (F y) (show N + 1 ≠ N by omega),
        other x (show N + 1 ≠ N + 2 by omega), Nat.add_zero, Nat.zero_add]
    have e2 : ∀ j : Fin n, (v + single N (F y) + single (N + 1) y + single (N + 2) x) (i j.succ) = v (i j.succ) := by
      intro j
      have := hiN j
      simp only [add_at, other (F y) (show i j.succ ≠ N by omega), other y (show i j.succ ≠ N + 1 by omega),
        other x (show i j.succ ≠ N + 2 by omega), Nat.add_zero]
    have a2 : (List.Vector.ofFn fun j : Fin (n + 2) => (v + single N (F y) + single (N + 1) y + single (N + 2) x)
        ((Fin.cons (N + 1) (Fin.cons N fun j => i j.succ) : Fin (n + 2) → ℕ) j)) = y ::ᵥ F y ::ᵥ T := by
      have a3 : (List.Vector.ofFn fun j : Fin (n + 2) => (v + single N (F y) + single (N + 1) y + single (N + 2) x)
          ((Fin.cons (N + 1) (Fin.cons N fun j => i j.succ) : Fin (n + 2) → ℕ) j)) =
          (v + single N (F y) + single (N + 1) y + single (N + 2) x) (N + 1) ::ᵥ
          (v + single N (F y) + single (N + 1) y + single (N + 2) x) N ::ᵥ
          List.Vector.ofFn fun j : Fin n => (v + single N (F y) + single (N + 1) y + single (N + 2) x) (i j.succ) := rfl
      rw [a3, e0, e1, funext e2, hT]
    have a4 : Runs d (v + single N (F y) + single (N + 1) y + single (N + 2) x)
        (v + single N (F y) + single (N + 1) y + single (N + 2) x + single (N + 3) (F (y + 1))) := by
      rw [F1, ← a2]
      exact a1
    have a5 : Runs (drain N) (v + single (N + 1) y + single (N + 2) x + single (N + 3) (F (y + 1)) + single N (F y))
        (v + single (N + 1) y + single (N + 2) x + single (N + 3) (F (y + 1))) :=
      runs_drain _ (at_zero (at_zero (at_zero v0 (other _ (by omega))) (other _ (by omega))) (other _ (by omega)))
    have a6 : Runs (pour (N + 3) N) (v + single (N + 1) y + single (N + 2) x + single (N + 3) (F (y + 1)))
        (v + single (N + 1) y + single (N + 2) x + single N (F (y + 1))) :=
      runs_pour (by omega) _ (at_zero (at_zero v3 (other _ (by omega))) (other _ (by omega)))
    have a7 := Runs.inc (N + 1) (v + single (N + 1) y + single (N + 2) x + single N (F (y + 1)))
    have b1 : v + single N (F y) + single (N + 1) y + single (N + 2) x + single (N + 3) (F (y + 1)) =
        v + single (N + 1) y + single (N + 2) x + single (N + 3) (F (y + 1)) + single N (F y) := by abel
    have b2 : v + single (N + 1) y + single (N + 2) x + single N (F (y + 1)) + single (N + 1) 1 =
        v + single N (F (y + 1)) + single (N + 1) (y + 1) + single (N + 2) x := by
      rw [Finsupp.single_add (N + 1) y 1]
      abel
    rw [b1] at a4
    rw [b2] at a7
    exact .seq a4 (.seq a5 (.seq a6 a7))
  -- the whole program
  have p1 : Runs (copy (i 0) (N + 2) (N + 4)) v (v + single (N + 2) (v (i 0))) :=
    runs_copy (by omega) (by omega) (by omega) (hv _ (by omega))
  have p2 := hc (v + single (N + 2) (v (i 0))) fun r hr => at_zero (hv r (by omega)) (other _ (by omega))
  have q : (fun j : Fin n => (v + single (N + 2) (v (i 0))) (i j.succ)) = fun j => v (i j.succ) := funext fun j => by
    have := hiN j
    rw [add_at, other _ (show i j.succ ≠ N + 2 by omega), Nat.add_zero]
  have p3 : Runs c (v + single (N + 2) (v (i 0)))
      (v + single N (F 0) + single (N + 1) 0 + single (N + 2) (v (i 0))) := by
    have r : v + single N (F 0) + single (N + 1) 0 + single (N + 2) (v (i 0)) =
        v + single (N + 2) (v (i 0)) + single N (F 0) := by
      rw [Finsupp.single_zero]
      abel
    rw [r, F0, hT, ← q]
    exact p2
  have p4 := Runs.loop_all (r := N + 2) (fun y => v + single N (F y) + single (N + 1) y)
    (fun y => at_zero (at_zero v2 (other _ (by omega))) (other _ (by omega))) hround (v (i 0))
  have p5 : Runs (pour N o) (v + single (N + 1) (v (i 0)) + single N (F (v (i 0))))
      (v + single (N + 1) (v (i 0)) + single o (F (v (i 0)))) :=
    runs_pour (by omega) _ (at_zero v0 (other _ (by omega)))
  have p6 : Runs (drain (N + 1)) (v + single o (F (v (i 0))) + single (N + 1) (v (i 0))) (v + single o (F (v (i 0)))) :=
    runs_drain _ (at_zero v1 (other _ (by omega)))
  rw [add_right_comm] at p5
  rw [add_right_comm] at p6
  show Runs _ v (v + single o (Nat.rec (motive := fun _ => ℕ) (f (List.Vector.ofFn fun j => v (i j)).tail)
    (fun y IH => g (y ::ᵥ IH ::ᵥ (List.Vector.ofFn fun j => v (i j)).tail)) (List.Vector.ofFn fun j => v (i j)).head))
  rw [hF]
  exact .seq p1 (.seq p3 (.seq p4 (.seq p5 p6)))

/-- **Every primitive recursive function can be computed by a program.** -/
theorem computes_of_primrec' {n : ℕ} {f : List.Vector ℕ n → ℕ} (h : Nat.Primrec' f) : Computes f := by
  induction h with
  | zero => exact computes_zero
  | succ => exact computes_succ
  | get i => exact computes_get i
  | comp g _ _ hf hg => exact computes_comp hf hg
  | prec _ _ hf hg => exact computes_prec hf hg

end ContractingConjugacyProblem
