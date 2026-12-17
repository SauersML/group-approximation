/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ContractingConjugacyProblem.Conway
public import ContractingConjugacyProblem.Programs
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Computability.Halting
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Computability.Reduce
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Abel

/-!
# No algorithm decides whether `next u` halts

The state of a running program is a list of programs that are still to be done, and the contents of the registers. We give
different primes to the lists and to the registers, and write the state as the number `code π s v`: the prime of the list
`s`, times the product of the primes of the registers, each to the power of its contents. One step of the program multiplies
this number by a fraction. Which fraction it is depends only on the residue of the number modulo a fixed `P`, since only
finitely many lists come up. So there is a function `next u` that does the steps of the program (`comes_of_runs`).

We apply this to a program that looks for a number `y` such that a given computation stops within `y` steps. The halting
problem is undecidable, by Mathlib's `ComputablePred.halting_problem`. So no algorithm decides from `n` whether `next u`
halts at `n` (`exists_undecidable_rate`). This is Conway's theorem of 1972 for one fixed function.
-/

@[expose] public section

set_option autoImplicit false

open Finsupp (single)

namespace ContractingConjugacyProblem

/-! ### Lists of programs that are still to be done -/

/-- The list `s'` can come after the list `s`. The first rule also says that the rest of a list can come. -/
inductive Follows : List Prog → List Prog → Prop
  | tail (c : Prog) (k : List Prog) : Follows (c :: k) k
  | seq (a b : Prog) (k : List Prog) : Follows (.seq a b :: k) (a :: b :: k)
  | loop (r : ℕ) (c : Prog) (k : List Prog) : Follows (.loop r c :: k) (c :: .loop r c :: k)

/-- The lists that come up while `c` is done and `k` waits. -/
def lists : Prog → List Prog → Set (List Prog)
  | .nop, k => {Prog.nop :: k}
  | .inc r, k => {Prog.inc r :: k}
  | .seq a b, k => insert (Prog.seq a b :: k) (lists a (b :: k) ∪ lists b k)
  | .loop r c, k => insert (Prog.loop r c :: k) (lists c (Prog.loop r c :: k))

theorem finite_lists : ∀ (c : Prog) (k : List Prog), (lists c k).Finite
  | .nop, _ => Set.finite_singleton _
  | .inc _, _ => Set.finite_singleton _
  | .seq a b, k => ((finite_lists a (b :: k)).union (finite_lists b k)).insert _
  | .loop r c, k => (finite_lists c (.loop r c :: k)).insert _

theorem mem_lists : ∀ (c : Prog) (k : List Prog), c :: k ∈ lists c k
  | .nop, _ => Set.mem_singleton _
  | .inc _, _ => Set.mem_singleton _
  | .seq _ _, _ => Set.mem_insert _ _
  | .loop _ _, _ => Set.mem_insert _ _

theorem lists_closed : ∀ (c : Prog) (k s : List Prog), s ∈ lists c k → ∀ s', Follows s s' → s' ∈ lists c k ∨ s' = k
  | .nop, k, s, hs, s', h => by
    obtain rfl : s = .nop :: k := Set.mem_singleton_iff.1 hs
    cases h
    exact Or.inr rfl
  | .inc r, k, s, hs, s', h => by
    obtain rfl : s = .inc r :: k := Set.mem_singleton_iff.1 hs
    cases h
    exact Or.inr rfl
  | .seq a b, k, s, hs, s', h => by
    have hs : s ∈ insert (Prog.seq a b :: k) (lists a (b :: k) ∪ lists b k) := hs
    show s' ∈ insert (Prog.seq a b :: k) (lists a (b :: k) ∪ lists b k) ∨ s' = k
    rcases Set.mem_insert_iff.1 hs with rfl | hs
    · cases h with
      | tail => exact Or.inr rfl
      | seq => exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_union_left _ (mem_lists a (b :: k))))
    · rcases (Set.mem_union _ _ _).1 hs with hs | hs
      · rcases lists_closed a (b :: k) s hs s' h with h1 | rfl
        · exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_union_left _ h1))
        · exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_union_right _ (mem_lists b k)))
      · rcases lists_closed b k s hs s' h with h1 | h1
        · exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_union_right _ h1))
        · exact Or.inr h1
  | .loop r c, k, s, hs, s', h => by
    have hs : s ∈ insert (Prog.loop r c :: k) (lists c (Prog.loop r c :: k)) := hs
    show s' ∈ insert (Prog.loop r c :: k) (lists c (Prog.loop r c :: k)) ∨ s' = k
    rcases Set.mem_insert_iff.1 hs with rfl | hs
    · cases h with
      | tail => exact Or.inr rfl
      | loop => exact Or.inl (Set.mem_insert_of_mem _ (mem_lists c (.loop r c :: k)))
    · rcases lists_closed c (.loop r c :: k) s hs s' h with h1 | rfl
      · exact Or.inl (Set.mem_insert_of_mem _ h1)
      · exact Or.inl (Set.mem_insert _ _)

/-- For every program there is a finite set of lists that contains all lists that come up, and the empty list. -/
theorem exists_lists (c : Prog) : ∃ S : Finset (List Prog), [c] ∈ S ∧ [] ∈ S ∧ ∀ s ∈ S, ∀ s', Follows s s' → s' ∈ S := by
  have hfin : (insert ([] : List Prog) (lists c [])).Finite := (finite_lists c []).insert _
  refine ⟨hfin.toFinset, hfin.mem_toFinset.2 (Set.mem_insert_of_mem _ (mem_lists c [])),
    hfin.mem_toFinset.2 (Set.mem_insert _ _), fun s hs s' h => hfin.mem_toFinset.2 ?_⟩
  rcases Set.mem_insert_iff.1 (hfin.mem_toFinset.1 hs) with rfl | hs
  · cases h
  · rcases lists_closed c [] s hs s' h with h1 | rfl
    · exact Set.mem_insert_of_mem _ h1
    · exact Set.mem_insert _ _

/-! ### States as numbers -/

/-- Different primes for all lists and all registers. -/
theorem exists_primes : ∃ π : List Prog ⊕ ℕ → ℕ, Function.Injective π ∧ ∀ i, (π i).Prime := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (List Prog ⊕ ℕ)
  exact ⟨fun i => Nat.nth Nat.Prime (f i), (Nat.nth_injective Nat.infinite_setOfPred_prime).comp hf,
    fun i => Nat.prime_nth_prime _⟩

section Code

variable (π : List Prog ⊕ ℕ → ℕ)

/-- The contents of the registers as a number. -/
noncomputable def weight (v : Regs) : ℕ := v.prod fun r x => π (.inr r) ^ x

/-- The state with the list `s` and the contents `v` as a number. -/
noncomputable def code (s : List Prog) (v : Regs) : ℕ := π (.inl s) * weight π v

/-- The register that decides about the next step. Only for a loop there is one; otherwise the value does not matter. -/
def register : List Prog → ℕ
  | .loop r _ :: _ => r
  | _ => 0

/-- The number `P`. -/
def modulus (S : Finset (List Prog)) : ℕ := 2 * ∏ s ∈ S, π (.inl s) * π (.inr (register s))

/-- The fraction for the next step in a state with the list `s` and the number `n`, as a pair of numerator and
denominator. For the empty list the numerator is `0`: here the function halts. -/
def fraction : List Prog → ℕ → ℕ × ℕ
  | [], _ => (0, 1)
  | .nop :: k, _ => (π (.inl k), π (.inl (.nop :: k)))
  | .inc r :: k, _ => (π (.inl k) * π (.inr r), π (.inl (.inc r :: k)))
  | .seq a b :: k, _ => (π (.inl (a :: b :: k)), π (.inl (.seq a b :: k)))
  | .loop r c :: k, n => if π (.inr r) ∣ n
      then (π (.inl (c :: .loop r c :: k)), π (.inl (.loop r c :: k)) * π (.inr r))
      else (π (.inl k), π (.inl (.loop r c :: k)))

/-- The function `u`. For the number of a state exactly one summand is not `0`. -/
noncomputable def rate (S : Finset (List Prog)) (r : ZMod (modulus π S)) : ℕ :=
  ∑ s ∈ S, if π (.inl s) ∣ r.val then (fraction π s r.val).1 * (modulus π S / (fraction π s r.val).2) else 0

theorem weight_add_single (v : Regs) (r x : ℕ) : weight π (v + single r x) = weight π v * π (.inr r) ^ x := by
  have h1 : weight π (v + single r x) = weight π v * weight π (single r x) :=
    Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
  have h2 : weight π (single r x) = π (.inr r) ^ x := Finsupp.prod_single_index (pow_zero _)
  rw [h1, h2]

theorem dvd_mod_iff_dvd {k m n : ℕ} (h : k ∣ n) : k ∣ m % n ↔ k ∣ m := by
  have h1 : m % n % k = m % k := Nat.mod_mod_of_dvd m h
  constructor
  · intro h2
    exact Nat.dvd_of_mod_eq_zero (h1.symm.trans (Nat.mod_eq_zero_of_dvd h2))
  · intro h2
    exact Nat.dvd_of_mod_eq_zero (h1.trans (Nat.mod_eq_zero_of_dvd h2))

theorem dvd_modulus {S : Finset (List Prog)} {s : List Prog} (hs : s ∈ S) :
    π (.inl s) * π (.inr (register s)) ∣ modulus π S :=
  (Finset.dvd_prod_of_mem (fun s => π (.inl s) * π (.inr (register s))) hs).mul_left 2

theorem label_dvd_modulus {S : Finset (List Prog)} {s : List Prog} (hs : s ∈ S) : π (.inl s) ∣ modulus π S :=
  (Nat.dvd_mul_right _ _).trans (dvd_modulus π hs)

theorem fraction_loop_pos {r : ℕ} {c : Prog} {k : List Prog} {n : ℕ} (h : π (.inr r) ∣ n) :
    fraction π (.loop r c :: k) n =
      (π (.inl (c :: .loop r c :: k)), π (.inl (.loop r c :: k)) * π (.inr r)) := ite_eq_left h

theorem fraction_loop_neg {r : ℕ} {c : Prog} {k : List Prog} {n : ℕ} (h : ¬π (.inr r) ∣ n) :
    fraction π (.loop r c :: k) n = (π (.inl k), π (.inl (.loop r c :: k))) := ite_eq_right h

/-- The fraction depends only on the residue. -/
theorem fraction_mod {S : Finset (List Prog)} : ∀ s ∈ S, ∀ n : ℕ, fraction π s (n % modulus π S) = fraction π s n
  | [], _, _ => rfl
  | .nop :: _, _, _ => rfl
  | .inc _ :: _, _, _ => rfl
  | .seq _ _ :: _, _, _ => rfl
  | .loop r c :: k, hs, n => by
    have h : π (.inr r) ∣ n % modulus π S ↔ π (.inr r) ∣ n :=
      dvd_mod_iff_dvd ((Nat.dvd_mul_left _ _).trans (dvd_modulus π hs))
    by_cases h1 : π (.inr r) ∣ n
    · rw [fraction_loop_pos π h1, fraction_loop_pos π (h.2 h1)]
    · rw [fraction_loop_neg π h1, fraction_loop_neg π fun h2 => h1 (h.1 h2)]

theorem fraction_dvd_modulus {S : Finset (List Prog)} : ∀ s ∈ S, ∀ n : ℕ, (fraction π s n).2 ∣ modulus π S
  | [], _, _ => one_dvd _
  | .nop :: _, hs, _ => label_dvd_modulus π hs
  | .inc _ :: _, hs, _ => label_dvd_modulus π hs
  | .seq _ _ :: _, hs, _ => label_dvd_modulus π hs
  | .loop r c :: k, hs, n => by
    by_cases h1 : π (.inr r) ∣ n
    · rw [fraction_loop_pos π h1]
      exact dvd_modulus π hs
    · rw [fraction_loop_neg π h1]
      exact label_dvd_modulus π hs

variable {π} (hinj : Function.Injective π) (hp : ∀ i, (π i).Prime)

include hp in
theorem modulus_pos (S : Finset (List Prog)) : 0 < modulus π S :=
  Nat.mul_pos Nat.two_pos (Finset.prod_pos fun _ _ => Nat.mul_pos (hp _).pos (hp _).pos)

include hp in
theorem one_lt_modulus (S : Finset (List Prog)) : 1 < modulus π S := by
  have h : 0 < ∏ s ∈ S, π (.inl s) * π (.inr (register s)) :=
    Finset.prod_pos fun _ _ => Nat.mul_pos (hp _).pos (hp _).pos
  show 1 < 2 * ∏ s ∈ S, π (.inl s) * π (.inr (register s))
  omega

include hinj hp

theorem coprime_weight {i : List Prog ⊕ ℕ} {v : Regs} (h : ∀ r, v r ≠ 0 → i ≠ .inr r) :
    Nat.Coprime (π i) (weight π v) := by
  show Nat.Coprime (π i) (∏ r ∈ v.support, π (.inr r) ^ v r)
  exact Nat.coprime_prod_right_iff.2 fun r hr => Nat.Coprime.pow_right _
    ((Nat.coprime_primes (hp _) (hp _)).2 fun e => h r (Finsupp.mem_support_iff.1 hr) (hinj e))

/-- The number of a state is divisible by the prime of its own list, and by no prime of another list. -/
theorem label_dvd_code {s s' : List Prog} (v : Regs) : π (.inl s') ∣ code π s v ↔ s' = s := by
  constructor
  · intro h
    by_contra hne
    have h1 : Nat.Coprime (π (.inl s')) (π (.inl s)) :=
      (Nat.coprime_primes (hp _) (hp _)).2 fun e => hne (Sum.inl_injective (hinj e))
    have h2 : Nat.Coprime (π (.inl s')) (weight π v) := coprime_weight hinj hp fun r _ => Sum.inl_ne_inr
    exact ((hp _).coprime_iff_not_dvd.1 (Nat.Coprime.mul_right h1 h2)) h
  · rintro rfl
    exact Nat.dvd_mul_right _ _

/-- The prime of an empty register does not divide the number of a state. -/
theorem not_register_dvd_code {s : List Prog} {v : Regs} {r : ℕ} (hr : v r = 0) : ¬π (.inr r) ∣ code π s v := by
  have h1 : Nat.Coprime (π (.inr r)) (π (.inl s)) := (Nat.coprime_primes (hp _) (hp _)).2 fun e =>
    Sum.inr_ne_inl (hinj e)
  have h2 : Nat.Coprime (π (.inr r)) (weight π v) := coprime_weight hinj hp fun r' hr' e => by
    obtain rfl : r = r' := Sum.inr_injective e
    exact hr' hr
  exact (hp _).coprime_iff_not_dvd.1 (Nat.Coprime.mul_right h1 h2)

theorem fraction_dvd : ∀ (s : List Prog) (n : ℕ), π (.inl s) ∣ n → (fraction π s n).2 ∣ n
  | [], _, _ => one_dvd _
  | .nop :: _, _, h => h
  | .inc _ :: _, _, h => h
  | .seq _ _ :: _, _, h => h
  | .loop r c :: k, n, h => by
    by_cases h1 : π (.inr r) ∣ n
    · rw [fraction_loop_pos π h1]
      have h2 : Nat.Coprime (π (.inl (.loop r c :: k))) (π (.inr r)) :=
        (Nat.coprime_primes (hp _) (hp _)).2 fun e => Sum.inl_ne_inr (hinj e)
      exact h2.mul_dvd_of_dvd_of_dvd h h1
    · rw [fraction_loop_neg π h1]
      exact h

/-- The condition of the two gates. -/
theorem rate_mul_self (S : Finset (List Prog)) (r : ZMod (modulus π S)) :
    ((rate π S r : ℕ) : ZMod (modulus π S)) * r = 0 := by
  haveI : NeZero (modulus π S) := ⟨(modulus_pos hp S).ne'⟩
  have h : modulus π S ∣ rate π S r * r.val := by
    rw [rate, Finset.sum_mul]
    refine Finset.dvd_sum fun s hs => ?_
    by_cases h1 : π (.inl s) ∣ r.val
    · rw [ite_eq_left h1]
      obtain ⟨m, hm⟩ := fraction_dvd hinj hp s r.val h1
      refine ⟨(fraction π s r.val).1 * m, ?_⟩
      have h2 : modulus π S / (fraction π s r.val).2 * (fraction π s r.val).2 = modulus π S :=
        Nat.div_mul_cancel (fraction_dvd_modulus π s hs r.val)
      calc (fraction π s r.val).1 * (modulus π S / (fraction π s r.val).2) * r.val
          = (fraction π s r.val).1 * (modulus π S / (fraction π s r.val).2) * ((fraction π s r.val).2 * m) :=
            congrArg (fun y => (fraction π s r.val).1 * (modulus π S / (fraction π s r.val).2) * y) hm
        _ = modulus π S / (fraction π s r.val).2 * (fraction π s r.val).2 * ((fraction π s r.val).1 * m) := by ac_rfl
        _ = modulus π S * ((fraction π s r.val).1 * m) := by rw [h2]
    · rw [ite_eq_right h1, Nat.zero_mul]
      exact dvd_zero _
  have h2 := (ZMod.natCast_eq_zero_iff (rate π S r * r.val) (modulus π S)).2 h
  rwa [Nat.cast_mul, ZMod.natCast_zmod_val] at h2

theorem rate_code {S : Finset (List Prog)} {s : List Prog} (hs : s ∈ S) (v : Regs) :
    rate π S (code π s v : ZMod (modulus π S)) =
      (fraction π s (code π s v)).1 * (modulus π S / (fraction π s (code π s v)).2) := by
  rw [rate, ZMod.val_natCast, Finset.sum_eq_single s]
  · rw [ite_eq_left ((dvd_mod_iff_dvd (label_dvd_modulus π hs)).2 ((label_dvd_code hinj hp v).2 rfl)),
      fraction_mod π s hs]
  · intro s' hs' hne
    exact ite_eq_right fun h => hne ((label_dvd_code hinj hp v).1 ((dvd_mod_iff_dvd (label_dvd_modulus π hs')).1 h))
  · exact fun h => absurd hs h

/-- One step: the function multiplies the number of the state by the fraction `a / d`. -/
theorem goes_code {S : Finset (List Prog)} {s : List Prog} (hs : s ∈ S) {v : Regs} {a d m : ℕ}
    (hf : fraction π s (code π s v) = (a, d)) (ha : a ≠ 0) (hm : code π s v = d * m) :
    Goes (rate π S) (code π s v) (a * m) := by
  have hP := modulus_pos hp S
  have hd : d ∣ modulus π S := by
    have h := fraction_dvd_modulus π s hs (code π s v)
    rwa [hf] at h
  have h1 : rate π S (code π s v : ZMod (modulus π S)) = a * (modulus π S / d) := by
    have h := rate_code hinj hp hs v
    rw [hf] at h
    exact h
  have h2 : modulus π S / d * d = modulus π S := Nat.div_mul_cancel hd
  refine And.intro ?_ ?_
  · rw [h1]
    refine Nat.mul_ne_zero ha fun h => hP.ne' ?_
    rw [← h2, h, Nat.zero_mul]
  · show rate π S (code π s v : ZMod (modulus π S)) * code π s v / modulus π S = a * m
    have h3 : a * (modulus π S / d) * (d * m) = modulus π S * (a * m) := by
      calc a * (modulus π S / d) * (d * m) = modulus π S / d * d * (a * m) := by ac_rfl
        _ = modulus π S * (a * m) := by rw [h2]
    rw [h1, hm, h3]
    exact Nat.mul_div_cancel_left _ hP

/-! ### The steps of a program -/

theorem goes_nop {S : Finset (List Prog)} {k : List Prog} (h : Prog.nop :: k ∈ S) (v : Regs) :
    Goes (rate π S) (code π (.nop :: k) v) (code π k v) :=
  goes_code hinj hp h (a := π (.inl k)) (d := π (.inl (.nop :: k))) (m := weight π v) rfl (hp _).ne_zero rfl

theorem goes_seq {S : Finset (List Prog)} {a b : Prog} {k : List Prog} (h : Prog.seq a b :: k ∈ S) (v : Regs) :
    Goes (rate π S) (code π (.seq a b :: k) v) (code π (a :: b :: k) v) :=
  goes_code hinj hp h (a := π (.inl (a :: b :: k))) (d := π (.inl (.seq a b :: k))) (m := weight π v) rfl
    (hp _).ne_zero rfl

theorem goes_inc {S : Finset (List Prog)} {r : ℕ} {k : List Prog} (h : Prog.inc r :: k ∈ S) (v : Regs) :
    Goes (rate π S) (code π (.inc r :: k) v) (code π k (v + single r 1)) := by
  have h1 : Goes (rate π S) (code π (.inc r :: k) v) (π (.inl k) * π (.inr r) * weight π v) :=
    goes_code hinj hp h (d := π (.inl (.inc r :: k))) rfl (Nat.mul_ne_zero (hp _).ne_zero (hp _).ne_zero) rfl
  have h2 : code π k (v + single r 1) = π (.inl k) * π (.inr r) * weight π v := by
    show π (.inl k) * weight π (v + single r 1) = _
    rw [weight_add_single, pow_one]
    ac_rfl
  rwa [h2]

theorem goes_loop_done {S : Finset (List Prog)} {r : ℕ} {c : Prog} {k : List Prog} (h : Prog.loop r c :: k ∈ S)
    {v : Regs} (hv : v r = 0) : Goes (rate π S) (code π (.loop r c :: k) v) (code π k v) :=
  goes_code hinj hp h (a := π (.inl k)) (d := π (.inl (.loop r c :: k))) (m := weight π v)
    (fraction_loop_neg π (not_register_dvd_code hinj hp hv)) (hp _).ne_zero rfl

theorem goes_loop_again {S : Finset (List Prog)} {r : ℕ} {c : Prog} {k : List Prog} (h : Prog.loop r c :: k ∈ S)
    (v : Regs) : Goes (rate π S) (code π (.loop r c :: k) (v + single r 1)) (code π (c :: .loop r c :: k) v) := by
  have h1 : code π (.loop r c :: k) (v + single r 1) = π (.inl (.loop r c :: k)) * π (.inr r) * weight π v := by
    show π (.inl (.loop r c :: k)) * weight π (v + single r 1) = _
    rw [weight_add_single, pow_one]
    ac_rfl
  have h2 : π (.inr r) ∣ code π (.loop r c :: k) (v + single r 1) := by
    rw [h1]
    exact (Nat.dvd_mul_left _ _).mul_right _
  exact goes_code hinj hp h (a := π (.inl (c :: .loop r c :: k))) (m := weight π v) (fraction_loop_pos π h2)
    (hp _).ne_zero h1

/-- **The function `next u` does the steps of every program whose lists are in `S`.** -/
theorem comes_of_runs {S : Finset (List Prog)} (hS : ∀ s ∈ S, ∀ s', Follows s s' → s' ∈ S) {c : Prog} {v w : Regs}
    (h : Runs c v w) : ∀ k : List Prog, c :: k ∈ S →
      Relation.TransGen (Goes (rate π S)) (code π (c :: k) v) (code π k w) := by
  induction h with
  | nop v => exact fun k hk => .single (goes_nop hinj hp hk v)
  | inc r v => exact fun k hk => .single (goes_inc hinj hp hk v)
  | @seq a b v w z _ _ ih1 ih2 =>
    intro k hk
    have h1 := hS _ hk _ (.seq a b k)
    exact (Relation.TransGen.head (goes_seq hinj hp hk v) (ih1 _ h1)).trans (ih2 k (hS _ h1 _ (.tail a (b :: k))))
  | done h => exact fun k hk => .single (goes_loop_done hinj hp hk h)
  | @again r c v w z _ _ ih1 ih2 =>
    intro k hk
    exact (Relation.TransGen.head (goes_loop_again hinj hp hk v) (ih1 _ (hS _ hk _ (.loop r c k)))).trans (ih2 k hk)

end Code

/-! ### The search -/

/-- The value is `0` if the computation with the number `m` stops on the input `0` within the bound `y`, and `1` if not. -/
def busy (y m : ℕ) : ℕ :=
  bif (Nat.Partrec.Code.evaln y (Denumerable.ofNat Nat.Partrec.Code m) 0).isSome then 0 else 1

theorem primrec_busy : Primrec fun v : List.Vector ℕ 2 => busy v.head v.tail.head :=
  Primrec.cond (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
    ((Primrec.vector_head.pair ((Primrec.ofNat Nat.Partrec.Code).comp
      (Primrec.vector_head.comp Primrec.vector_tail))).pair (Primrec.const 0))))
    (Primrec.const 0) (Primrec.const 1)

theorem busy_cases (y m : ℕ) : busy y m = 0 ∨ busy y m = 1 := by
  unfold busy
  cases (Nat.Partrec.Code.evaln y (Denumerable.ofNat Nat.Partrec.Code m) 0).isSome with
  | true => exact Or.inl rfl
  | false => exact Or.inr rfl

theorem busy_eq_zero (y m : ℕ) :
    busy y m = 0 ↔ ∃ z, z ∈ Nat.Partrec.Code.evaln y (Denumerable.ofNat Nat.Partrec.Code m) 0 := by
  unfold busy
  cases h : Nat.Partrec.Code.evaln y (Denumerable.ofNat Nat.Partrec.Code m) 0 with
  | none => exact ⟨fun h1 => absurd h1 Nat.one_ne_zero, fun ⟨z, hz⟩ => absurd hz (Option.not_mem_none z)⟩
  | some z => exact ⟨fun _ => ⟨z, rfl⟩, fun _ => rfl⟩

theorem exists_busy_iff (m : ℕ) : (∃ y, busy y m = 0) ↔
    (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code m) 0).Dom := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz⟩ := (busy_eq_zero y m).1 hy
    exact ⟨z, Nat.Partrec.Code.evaln_complete.2 ⟨y, hz⟩⟩
  · rintro ⟨z, hz⟩
    obtain ⟨y, hy⟩ := Nat.Partrec.Code.evaln_complete.1 hz
    exact ⟨y, (busy_eq_zero y m).2 ⟨z, hy⟩⟩

/-- The contents in round `y` of the search: the register `1` contains `y`, the register `2` contains `m`. -/
noncomputable def regs (m y : ℕ) : Regs := single 1 y + single 2 m

theorem regs_zero (m y : ℕ) : regs m y 0 = 0 := at_zero (other y (by omega)) (other m (by omega))

/-- One round of the search. -/
theorem exists_round : ∃ c : Prog, ∀ m y : ℕ, Runs c (regs m y) (regs m (y + 1) + single 0 (busy y m)) := by
  obtain ⟨c, hc⟩ := computes_of_primrec' (Nat.Primrec'.of_prim primrec_busy) (fun j : Fin 2 => j.1 + 1) 0 3
    (fun j => show j.1 + 1 < 3 by have := j.2; omega) (fun j => Nat.succ_ne_zero _) (Nat.succ_pos 2)
  refine ⟨.seq c (.inc 1), fun m y => ?_⟩
  have h1 : regs m y 1 = y := by
    show (single 1 y + single 2 m : Regs) 1 = y
    rw [add_at, Finsupp.single_eq_same, other m (show 1 ≠ 2 by omega), Nat.add_zero]
  have h2 : regs m y 2 = m := by
    show (single 1 y + single 2 m : Regs) 2 = m
    rw [add_at, Finsupp.single_eq_same, other y (show 2 ≠ 1 by omega), Nat.zero_add]
  have h3 := hc (regs m y) fun r hr => at_zero (other y (show r ≠ 1 by omega)) (other m (show r ≠ 2 by omega))
  have h4 : (List.Vector.ofFn fun j : Fin 2 => regs m y (j.1 + 1)) = y ::ᵥ m ::ᵥ List.Vector.nil := by
    have h5 : (List.Vector.ofFn fun j : Fin 2 => regs m y (j.1 + 1)) =
        regs m y 1 ::ᵥ regs m y 2 ::ᵥ List.Vector.nil := rfl
    rw [h5, h1, h2]
  have h6 : Runs c (regs m y) (regs m y + single 0 (busy y m)) := by
    have h7 : Runs c (regs m y) (regs m y + single 0
        (busy (List.Vector.ofFn fun j : Fin 2 => regs m y (j.1 + 1)).head
          (List.Vector.ofFn fun j : Fin 2 => regs m y (j.1 + 1)).tail.head)) := h3
    rw [h4] at h7
    exact h7
  have h8 : regs m (y + 1) + single 0 (busy y m) = regs m y + single 0 (busy y m) + single 1 1 := by
    unfold regs
    rw [Finsupp.single_add 1 y 1]
    abel
  rw [h8]
  exact .seq h6 (.inc 1 _)

theorem primrec_const_pow (a : ℕ) : Primrec fun n : ℕ => a ^ n :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp Primrec.snd (Primrec.const a) :
    Primrec fun q : ℕ × ℕ => q.2 * a).to₂).of_eq fun n => by
      induction n with
      | zero => rfl
      | succ n ih => exact (congrArg (fun y => y * a) ih).trans (pow_succ a n).symm

/-- **Conway's theorem, for one fixed function.** There are a number `P > 1` and a function `u` on the residues modulo `P`
such that no algorithm decides from `n` whether `next u` halts at `n`. The function `u` also satisfies the condition that
the two gates need: `u r * r = 0` for every residue `r`. So `next u n` is always `u r * n` divided by `P` without rest. -/
theorem exists_undecidable_rate : ∃ (P : ℕ) (_ : 1 < P) (u : ZMod P → ℕ),
    (∀ r : ZMod P, ((u r : ℕ) : ZMod P) * r = 0) ∧ ¬ComputablePred (HaltsAt u) := by
  obtain ⟨c, hc⟩ := exists_round
  obtain ⟨π, hinj, hp⟩ := exists_primes
  obtain ⟨S, hmain, hnil, hS⟩ := exists_lists (.loop 0 c)
  refine ⟨modulus π S, one_lt_modulus hp S, rate π S, rate_mul_self hinj hp S, fun hcomp => ?_⟩
  -- one round takes the number of round `y` to the number of round `y + 1`
  have hround : ∀ m y : ℕ, Relation.TransGen (Goes (rate π S)) (code π [.loop 0 c] (regs m y + single 0 1))
      (code π [.loop 0 c] (regs m (y + 1) + single 0 (busy y m))) := fun m y =>
    .head (goes_loop_again hinj hp hmain (regs m y)) (comes_of_runs hinj hp hS (hc m y) _ (hS _ hmain _ (.loop 0 c [])))
  -- if the search is successful, the function halts
  have hstop : ∀ m y : ℕ, busy y m = 0 → HaltsAt (rate π S) (code π [.loop 0 c] (regs m y + single 0 1)) := by
    intro m y h
    have h1 := hround m y
    rw [h, Finsupp.single_zero, add_zero] at h1
    refine haltsAt_of_goes (h1.tail (goes_loop_done hinj hp hmain (regs_zero m (y + 1)))) ⟨0, ?_⟩
    show rate π S (code π [] (regs m (y + 1)) : ZMod (modulus π S)) = 0
    rw [rate_code hinj hp hnil]
    exact Nat.zero_mul _
  have hback : ∀ m y : ℕ, HaltsAt (rate π S) (code π [.loop 0 c] (regs m y + single 0 1)) →
      HaltsAt (rate π S) (code π [.loop 0 c] (regs m 0 + single 0 1)) := by
    intro m y
    induction y with
    | zero => exact id
    | succ y ih =>
      intro h
      rcases busy_cases y m with h1 | h1
      · exact ih (hstop m y h1)
      · have h2 := hround m y
        rw [h1] at h2
        exact ih (haltsAt_of_goes h2 h)
  have hiff : ∀ m : ℕ, HaltsAt (rate π S) (code π [.loop 0 c] (regs m 0 + single 0 1)) ↔ ∃ y, busy y m = 0 := by
    intro m
    refine ⟨fun h => ?_, fun ⟨y, hy⟩ => hback m y (hstop m y hy)⟩
    by_contra hno
    refine not_haltsAt (Set.range fun y => code π [.loop 0 c] (regs m y + single 0 1)) ?_ (Set.mem_range_self 0) h
    rintro _ ⟨y, rfl⟩
    have h1 := hround m y
    rw [(busy_cases y m).resolve_left fun h2 => hno ⟨y, h2⟩] at h1
    exact ⟨_, ⟨y + 1, rfl⟩, h1⟩
  -- the numbers at the start can be computed
  have hcode : ∀ m : ℕ, code π [.loop 0 c] (regs m 0 + single 0 1) = π (.inl [.loop 0 c]) * (π (.inr 2) ^ m * π (.inr 0)) := by
    intro m
    have h0 : regs m 0 = 0 + single 2 m := by
      unfold regs
      rw [Finsupp.single_zero]
    have h1 : weight π 0 = 1 := Finsupp.prod_zero_index
    show π (.inl [.loop 0 c]) * weight π (regs m 0 + single 0 1) = _
    rw [weight_add_single, h0, weight_add_single, h1, Nat.one_mul, pow_one]
  have hstart : Primrec fun m : ℕ => π (.inl [.loop 0 c]) * (π (.inr 2) ^ m * π (.inr 0)) :=
    Primrec.nat_mul.comp (Primrec.const _) (Primrec.nat_mul.comp (primrec_const_pow _) (Primrec.const _))
  refine ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible (q := HaltsAt (rate π S))
    ⟨fun d => π (.inl [.loop 0 c]) * (π (.inr 2) ^ Encodable.encode d * π (.inr 0)),
      (hstart.comp Primrec.encode).to_comp, fun d => ?_⟩ hcomp)
  have h := (hiff (Encodable.encode d)).trans (exists_busy_iff (Encodable.encode d))
  have he : Denumerable.ofNat Nat.Partrec.Code (Encodable.encode d) = d := Denumerable.ofNat_encode d
  rw [hcode, he] at h
  exact h.symm

end ContractingConjugacyProblem
