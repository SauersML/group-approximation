/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RandomStirring.Defs
public import RandomStirring.NegDep
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Topology.Algebra.Order.Field

/-!
# First returns of a product of independent random swaps

The lines of the points of `S` in the space `V × Fin M` of places and factors, the coins each line
meets, and the product inequality for the first return map.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open Equiv (Perm)
open Fin.NatCast Fin.CommRing

namespace RandomStirring.Yard

open RandomStirring

variable {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ} [NeZero M]
variable (g : Fin M → Perm V) (a b : Fin M → V)

/-- One factor, acting on places. -/
def sw (ω : Fin M → Bool) (j : Fin M) : Perm V := if ω j then Equiv.swap (a j) (b j) else 1

/-- One step of a line: factor `j` acts, then comes factor `j + 1`. -/
def step (ω : Fin M → Bool) : Perm (V × Fin M) where
  toFun x := (g x.2 (sw a b ω x.2 x.1), x.2 + 1)
  invFun y := ((sw a b ω (y.2 - 1)).symm ((g (y.2 - 1)).symm y.1), y.2 - 1)
  left_inv x := by simp
  right_inv y := by simp

lemma step_apply (ω : Fin M → Bool) (x : V × Fin M) :
    step g a b ω x = (g x.2 (sw a b ω x.2 x.1), x.2 + 1) := rfl

lemma snd_step_pow (ω : Fin M → Bool) (v : V) (n : ℕ) :
    ((step g a b ω ^ n) (v, 0)).2 = (n : Fin M) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, step_apply, ih, Nat.cast_succ]

lemma step_pow_prefix (ω : Fin M → Bool) (v : V) (n : ℕ) (hn : n ≤ M) :
    ((step g a b ω ^ n) (v, 0)).1
      = (((List.finRange M).take n).foldl
          (fun σ j => (g j * if ω j then Equiv.swap (a j) (b j) else 1) * σ) 1) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : n < M := hn
    have h2 := snd_step_pow g a b ω v n
    have hc : (n : Fin M) = ⟨n, hn'⟩ := Fin.ext (Nat.mod_eq_of_lt hn')
    rw [pow_succ', Perm.mul_apply, step_apply, List.take_succ_eq_append_getElem
      (by simpa using hn'), List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Perm.mul_apply, List.getElem_finRange,
      Fin.cast_mk]
    rw [← ih hn'.le, h2, hc]
    rfl

lemma step_pow_M (ω : Fin M → Bool) (v : V) :
    (step g a b ω ^ M) (v, 0) = (yardPerm g a b ω v, 0) := by
  refine Prod.ext ?_ ?_
  · rw [step_pow_prefix g a b ω v M le_rfl, List.take_of_length_le (by simp)]
    rfl
  · rw [snd_step_pow]; simp

lemma step_pow_mul (ω : Fin M → Bool) (v : V) (n : ℕ) :
    (step g a b ω ^ (n * M)) (v, 0) = ((yardPerm g a b ω ^ n) v, 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm, pow_add, Perm.mul_apply, ih, step_pow_M, pow_succ',
      Perm.mul_apply]

/-! ### First returns of a permutation to a set -/

section Returns

variable {X : Type*} [Fintype X] [DecidableEq X] (F : Perm X) (S0 : Finset X)

/-- `y` is the first point of `S0` after `x`, reached after `n` steps. -/
def Ret (x : X) (n : ℕ) (y : X) : Prop :=
  0 < n ∧ (F ^ n) x = y ∧ y ∈ S0 ∧ ∀ i, 0 < i → i < n → (F ^ i) x ∉ S0

lemma exists_return {x : X} (hx : x ∈ S0) : ∃ n, 0 < n ∧ (F ^ n) x ∈ S0 :=
  ⟨orderOf F, orderOf_pos F, by rwa [pow_orderOf_eq_one]⟩

/-- The length of the line of `x`. -/
noncomputable def len (x : X) : ℕ :=
  open Classical in
  if h : ∃ n, 0 < n ∧ (F ^ n) x ∈ S0 then Nat.find h else 0

lemma ret_len {x : X} (hx : x ∈ S0) : Ret F S0 x (len F S0 x) ((F ^ len F S0 x) x) := by
  classical
  have h := exists_return F S0 hx
  rw [len, dif_pos h]
  obtain ⟨h1, h2⟩ := Nat.find_spec h
  exact ⟨h1, rfl, h2, fun i hi hlt hm => Nat.find_min h hlt ⟨hi, hm⟩⟩

lemma ret_unique {x y y' : X} {n n' : ℕ} (h : Ret F S0 x n y) (h' : Ret F S0 x n' y') :
    n = n' ∧ y = y' := by
  have : n = n' := by
    rcases lt_trichotomy n n' with hlt | he | hlt
    · exact absurd (h.2.1 ▸ h.2.2.1) (h'.2.2.2 n h.1 hlt)
    · exact he
    · exact absurd (h'.2.1 ▸ h'.2.2.1) (h.2.2.2 n' h'.1 hlt)
  subst this
  exact ⟨rfl, h.2.1.symm.trans h'.2.1⟩

lemma line_disjoint {s t : X} (hs : s ∈ S0) (ht : t ∈ S0) {m n : ℕ} (hm : m < len F S0 s)
    (hn : n < len F S0 t) (h : (F ^ m) s = (F ^ n) t) : s = t ∧ m = n := by
  have aux : ∀ {s t : X}, s ∈ S0 → t ∈ S0 → ∀ {m n : ℕ}, m ≤ n → n < len F S0 t →
      (F ^ m) s = (F ^ n) t → s = t ∧ m = n := by
    intro s t hs ht m n hmn hn h
    have e : s = (F ^ (n - m)) t := by
      apply (F ^ m).injective
      rw [h, ← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hmn]
    rcases Nat.eq_zero_or_pos (n - m) with h0 | h0
    · rw [h0, pow_zero, Perm.one_apply] at e
      exact ⟨e, by omega⟩
    · exact absurd (e ▸ hs) ((ret_len F S0 ht).2.2.2 _ h0 (by omega))
  rcases le_total m n with hmn | hmn
  · exact aux hs ht hmn hn h
  · obtain ⟨h1, h2⟩ := aux ht hs hmn hm h.symm
    exact ⟨h1.symm, h2.symm⟩

lemma pow_congr_along {F F' : Perm X} {x : X} (n : ℕ)
    (h : ∀ i < n, F' ((F ^ i) x) = F ((F ^ i) x)) : (F' ^ n) x = (F ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih fun i hi => h i (hi.trans (Nat.lt_succ_self n)),
      h n (Nat.lt_succ_self n), pow_succ', Perm.mul_apply]

/-- Exchanging the targets of two points on the lines of `s` and `t` exchanges their ends. -/
lemma ret_swapped {s t : X} (hs : s ∈ S0) (ht : t ∈ S0) (hst : s ≠ t) {n m : ℕ}
    (hn : n < len F S0 s) (hm : m < len F S0 t) :
    ∃ k, Ret (F * Equiv.swap ((F ^ n) s) ((F ^ m) t)) S0 s k ((F ^ len F S0 t) t) := by
  set p := (F ^ n) s with hp
  set q := (F ^ m) t with hq
  set F' := F * Equiv.swap p q with hF'
  have off : ∀ x, x ≠ p → x ≠ q → F' x = F x := fun x h1 h2 => by
    rw [hF', Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have first : ∀ i ≤ n, (F' ^ i) s = (F ^ i) s := by
    intro i hi
    refine pow_congr_along i fun j hj => off _ (fun e => ?_) (fun e => ?_)
    · have := (line_disjoint F S0 hs hs (by omega) hn (e.trans hp)).2
      omega
    · exact hst (line_disjoint F S0 hs ht (by omega) hm (e.trans hq)).1
  have jump : (F' ^ (n + 1)) s = (F ^ (m + 1)) t := by
    rw [pow_succ', Perm.mul_apply, first n le_rfl, ← hp, hF', Perm.mul_apply,
      Equiv.swap_apply_left, hq, pow_succ', Perm.mul_apply]
  have rest : ∀ i, m + 1 + i ≤ len F S0 t → (F' ^ (n + 1 + i)) s = (F ^ (m + 1 + i)) t := by
    intro i hi
    have h1 : (F' ^ i) ((F ^ (m + 1)) t) = (F ^ i) ((F ^ (m + 1)) t) := by
      refine pow_congr_along i fun j hj => ?_
      rw [← Perm.mul_apply (F ^ j), ← pow_add]
      refine off _ (fun e => ?_) (fun e => ?_)
      · exact hst (line_disjoint F S0 ht hs (by omega) hn (e.trans hp)).1.symm
      · have := (line_disjoint F S0 ht ht (by omega) hm (e.trans hq)).2
        omega
    rw [Nat.add_comm (n + 1), pow_add, Perm.mul_apply, jump, h1, ← Perm.mul_apply, ← pow_add,
      Nat.add_comm i]
  have rt := ret_len F S0 ht
  refine ⟨n + 1 + (len F S0 t - (m + 1)), by omega, ?_, rt.2.2.1, fun i hi hlt => ?_⟩
  · rw [rest _ (by omega)]
    congr 3
    omega
  · rcases Nat.lt_or_ge n i with h | h
    · obtain ⟨j, rfl⟩ : ∃ j, i = n + 1 + j := ⟨i - (n + 1), by omega⟩
      rw [rest j (by omega)]
      exact rt.2.2.2 _ (by omega) (by omega)
    · rw [first i h]
      exact (ret_len F S0 hs).2.2.2 i hi (by omega)

/-- A line that passes neither `p` nor `q` is unchanged. -/
lemma ret_unswapped {u p q : X} (hu : u ∈ S0)
    (h : ∀ i < len F S0 u, (F ^ i) u ≠ p ∧ (F ^ i) u ≠ q) :
    ∃ k, Ret (F * Equiv.swap p q) S0 u k ((F ^ len F S0 u) u) := by
  have eq : ∀ i ≤ len F S0 u, ((F * Equiv.swap p q) ^ i) u = (F ^ i) u := by
    intro i hi
    refine pow_congr_along i fun j hj => ?_
    obtain ⟨h1, h2⟩ := h j (by omega)
    rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have ru := ret_len F S0 hu
  exact ⟨len F S0 u, ru.1, eq _ le_rfl, ru.2.2.1, fun i hi hlt => by
    rw [eq i hlt.le]; exact ru.2.2.2 i hi hlt⟩

end Returns

/-! ### Reading lists -/

section Reads

variable {K : Type*} [DecidableEq K]

/-- Add a new coin at the end of the list. -/
def addCoin (acc : List K) : Option K → List K
  | none => acc
  | some k => if k ∈ acc then acc else acc ++ [k]

/-- The coins in the order of their first appearance. -/
def firsts (l : List (Option K)) : List K := l.foldl addCoin []

lemma firsts_concat (l : List (Option K)) (o : Option K) :
    firsts (l ++ [o]) = addCoin (firsts l) o := by
  simp [firsts, List.foldl_append]

lemma prefix_addCoin (acc : List K) (o : Option K) : acc <+: addCoin acc o := by
  cases o with
  | none => exact List.prefix_rfl
  | some k =>
    change acc <+: if k ∈ acc then acc else acc ++ [k]
    split
    · exact List.prefix_rfl
    · exact List.prefix_append _ _

lemma length_addCoin (acc : List K) (o : Option K) :
    (addCoin acc o).length ≤ acc.length + 1 := by
  cases o with
  | none => exact Nat.le_succ _
  | some k =>
    change (if k ∈ acc then acc else acc ++ [k]).length ≤ acc.length + 1
    split
    · exact Nat.le_succ _
    · simp

lemma mem_addCoin {acc : List K} {o : Option K} {k : K} :
    k ∈ addCoin acc o ↔ k ∈ acc ∨ o = some k := by
  cases o with
  | none => simp [addCoin]
  | some j =>
    change k ∈ (if j ∈ acc then acc else acc ++ [j]) ↔ k ∈ acc ∨ some j = some k
    split
    · rename_i h
      refine ⟨Or.inl, fun hk => hk.elim id fun e => ?_⟩
      rw [← Option.some.inj e]; exact h
    · simp [eq_comm]

lemma nodup_addCoin {acc : List K} (h : acc.Nodup) (o : Option K) : (addCoin acc o).Nodup := by
  cases o with
  | none => exact h
  | some k =>
    change (if k ∈ acc then acc else acc ++ [k]).Nodup
    split
    · exact h
    · rename_i hk
      rw [List.nodup_append]
      exact ⟨h, List.nodup_singleton k, fun x hx y hy e => by
        rw [List.mem_singleton] at hy; exact hk (hy ▸ e ▸ hx)⟩

/-- The coins read in the first `n` steps, when step `i` meets `f i`. -/
def readN (f : ℕ → Option K) (n : ℕ) : List K := firsts ((List.range n).map f)

@[simp] lemma readN_zero (f : ℕ → Option K) : readN f 0 = [] := by simp [readN, firsts]

lemma readN_succ (f : ℕ → Option K) (n : ℕ) :
    readN f (n + 1) = addCoin (readN f n) (f n) := by
  rw [readN, List.range_succ, List.map_append, List.map_singleton, firsts_concat]
  rfl

lemma readN_prefix (f : ℕ → Option K) {n m : ℕ} (h : n ≤ m) : readN f n <+: readN f m := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (readN_succ f _ ▸ prefix_addCoin _ _)

lemma mem_readN {f : ℕ → Option K} {n : ℕ} {k : K} :
    k ∈ readN f n ↔ ∃ i < n, f i = some k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [readN_succ, mem_addCoin, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact Or.inl ⟨i, hi, h⟩
      · exact Or.inr h

lemma nodup_readN (f : ℕ → Option K) (n : ℕ) : (readN f n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih => rw [readN_succ]; exact nodup_addCoin ih _

end Reads

/-! ### The lines -/

/-- The coin met at a state: the state is at an entrance of a swap. -/
def meet (x : V × Fin M) : Option (Fin M) :=
  if a x.2 ≠ b x.2 ∧ (x.1 = a x.2 ∨ x.1 = b x.2) then some x.2 else none

/-- The states on the line of `s`. -/
def path (ω : Fin M → Bool) (s : V) (n : ℕ) : V × Fin M := (step g a b ω ^ n) (s, 0)

variable (S : Finset V)

/-- The starting states. -/
def S0 : Finset (V × Fin M) := S ×ˢ {0}

lemma mem_S0 {x : V × Fin M} : x ∈ S0 (M := M) S ↔ x.1 ∈ S ∧ x.2 = 0 := by
  rw [S0, mem_product, mem_singleton]

lemma start_mem {s : V} (hs : s ∈ S) : (s, (0 : Fin M)) ∈ S0 (M := M) S := by
  simp [mem_S0, hs]

/-- The number of steps of the line of `s`. -/
noncomputable def llen (ω : Fin M → Bool) (s : V) : ℕ := len (step g a b ω) (S0 S) (s, 0)

/-- The coins read by the line of `s`. -/
noncomputable def reads (ω : Fin M → Bool) (s : V) : List (Fin M) :=
  readN (fun n => meet a b (path g a b ω s n)) (llen g a b S ω s)

lemma firstReturn_eq {s : V} (hs : s ∈ S) (ω : Fin M → Bool) :
    firstReturn (yardPerm g a b ω) S s = (path g a b ω s (llen g a b S ω s)).1 := by
  classical
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have r := ret_len (step g a b ω) (S0 S) (start_mem S hs)
  change Ret _ _ _ (llen g a b S ω s) (path g a b ω s (llen g a b S ω s)) at r
  have h0 : ((llen g a b S ω s : ℕ) : Fin M) = 0 := by
    have h := ((mem_S0 S).1 r.2.2.1).2
    rwa [path, snd_step_pow] at h
  obtain ⟨c, hc⟩ := Fin.natCast_eq_zero.1 h0
  rw [Nat.mul_comm] at hc
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun h => by
    have := r.1
    rw [hc, h, zero_mul] at this
    exact lt_irrefl _ this
  have hpath : ∀ n, path g a b ω s (n * M) = ((yardPerm g a b ω ^ n) s, 0) := fun n =>
    step_pow_mul g a b ω s n
  have hex : ∃ n, 0 < n ∧ (yardPerm g a b ω ^ n) s ∈ S := by
    refine ⟨c, hc0, ?_⟩
    have h := ((mem_S0 S).1 r.2.2.1).1
    rwa [hc, hpath] at h
  have hfind : Nat.find hex = c := by
    refine (Nat.find_eq_iff hex).2 ⟨⟨hc0, ?_⟩, fun n hn h => ?_⟩
    · have h := ((mem_S0 S).1 r.2.2.1).1
      rwa [hc, hpath] at h
    · refine r.2.2.2 (n * M) (Nat.mul_pos h.1 hM) (by rw [hc]; exact Nat.mul_lt_mul_of_pos_right hn hM) ?_
      change path g a b ω s (n * M) ∈ _
      rw [hpath]
      exact start_mem S h.2
  unfold firstReturn
  rw [dif_pos hex, hfind, hc, hpath]

/-- Until the line meets a coin that differs, two pictures give the same line. -/
lemma path_agree {s : V} (hs : s ∈ S) (ω ω' : Fin M → Bool) (j : ℕ)
    (h : ∀ k ∈ (reads g a b S ω s).take j, ω' k = ω k) (n : ℕ) (hn : n ≤ llen g a b S ω s)
    (hj : (readN (fun n => meet a b (path g a b ω s n)) n).length ≤ j) :
    ∀ m ≤ n, path g a b ω' s m = path g a b ω s m := by
  induction n with
  | zero =>
    intro m hm
    rw [Nat.le_zero.1 hm]; rfl
  | succ n ih =>
    have hpre := readN_prefix (fun n => meet a b (path g a b ω s n)) (Nat.le_succ n)
    have ih' := ih (by omega) (hpre.length_le.trans hj)
    intro m hm
    rcases Nat.lt_or_ge m (n + 1) with h1 | h1
    · exact ih' m (by omega)
    have e : m = n + 1 := by omega
    subst e
    have hstep : ∀ ω₁ : Fin M → Bool, path g a b ω₁ s (n + 1)
        = step g a b ω₁ (path g a b ω₁ s n) := fun ω₁ => by
      rw [path, pow_succ', Perm.mul_apply]; rfl
    rw [hstep, hstep, ih' n le_rfl]
    set x := path g a b ω s n with hx
    rw [step_apply, step_apply]
    congr 2
    by_cases hm' : a x.2 ≠ b x.2 ∧ (x.1 = a x.2 ∨ x.1 = b x.2)
    · have hmem : x.2 ∈ (reads g a b S ω s).take j := by
        have h1 : x.2 ∈ readN (fun n => meet a b (path g a b ω s n)) (n + 1) :=
          mem_readN.2 ⟨n, Nat.lt_succ_self n, by
            show meet a b x = some x.2
            exact if_pos hm'⟩
        have p := (List.prefix_iff_eq_take.1 (readN_prefix
          (fun n => meet a b (path g a b ω s n)) hn))
        have hsub : readN (fun n => meet a b (path g a b ω s n)) (n + 1)
            <+: (reads g a b S ω s).take j := by
          have q := readN_prefix (fun n => meet a b (path g a b ω s n)) hn
          exact List.prefix_take_iff.2 ⟨q, hj⟩
        exact hsub.subset h1
      unfold sw
      rw [h _ hmem]
    · have fixes : ∀ ω₁ : Fin M → Bool, sw a b ω₁ x.2 x.1 = x.1 := by
        intro ω₁
        unfold sw
        split
        · by_cases hab : a x.2 = b x.2
          · rw [hab, Equiv.swap_self]; rfl
          · exact Equiv.swap_apply_of_ne_of_ne (fun e => hm' ⟨hab, Or.inl e⟩)
              (fun e => hm' ⟨hab, Or.inr e⟩)
        · rfl
      rw [fixes, fixes]

lemma reads_stop {s : V} (hs : s ∈ S) (ω ω' : Fin M → Bool) (j : ℕ)
    (h : ∀ k ∈ (reads g a b S ω s).take j, ω' k = ω k) :
    (reads g a b S ω' s).take (j + 1) = (reads g a b S ω s).take (j + 1) ∧
      ((reads g a b S ω s).length ≤ j →
        llen g a b S ω' s = llen g a b S ω s ∧
          path g a b ω' s (llen g a b S ω s) = path g a b ω s (llen g a b S ω s)) := by
  classical
  set f := fun n => meet a b (path g a b ω s n) with hf
  set f' := fun n => meet a b (path g a b ω' s n) with hf'
  set L := llen g a b S ω s with hL
  set n := Nat.findGreatest (fun n => (readN f n).length ≤ j) L with hn
  have hnL : n ≤ L := Nat.findGreatest_le L
  have hnj : (readN f n).length ≤ j := by
    have := Nat.findGreatest_spec (P := fun n => (readN f n).length ≤ j) (m := 0) (n := L)
      (Nat.zero_le _) (by simp)
    exact this
  have agree := path_agree g a b S hs ω ω' j h n hnL hnj
  have r := ret_len (step g a b ω) (S0 S) (start_mem S hs)
  have r' := ret_len (step g a b ω') (S0 S) (start_mem S hs)
  change Ret _ _ _ L (path g a b ω s L) at r
  change Ret _ _ _ (llen g a b S ω' s) (path g a b ω' s (llen g a b S ω' s)) at r'
  -- the second line is at least as long as `n`
  have hlong : n < llen g a b S ω' s ∨ (n = L ∧ llen g a b S ω' s = L) := by
    rcases Nat.lt_or_ge n (llen g a b S ω' s) with h1 | h1
    · exact Or.inl h1
    have hmem : path g a b ω s (llen g a b S ω' s) ∈ S0 (M := M) S := by
      rw [← agree _ h1]; exact r'.2.2.1
    have hge : L ≤ llen g a b S ω' s := by
      by_contra hlt
      exact r.2.2.2 _ r'.1 (by omega) hmem
    exact Or.inr ⟨by omega, by omega⟩
  have meets : ∀ i ≤ n, f' i = f i := fun i hi => by
    simp only [hf, hf']
    rw [agree i hi]
  have readeq : ∀ m ≤ n + 1, readN f' m = readN f m := by
    intro m hm
    unfold readN
    congr 1
    refine List.map_congr_left fun i hi => meets i ?_
    rw [List.mem_range] at hi
    omega
  have hfull : reads g a b S ω s = readN f L := rfl
  have hfull' : reads g a b S ω' s = readN f' (llen g a b S ω' s) := rfl
  rcases Nat.lt_or_ge n L with hlt | hge
  · have hbig : j < (readN f (n + 1)).length := by
      have := Nat.findGreatest_is_greatest (P := fun n => (readN f n).length ≤ j) (n := L)
        (k := n + 1) (by omega) hlt
      omega
    have h1 : n + 1 ≤ llen g a b S ω' s := by
      rcases hlong with h | h
      · exact h
      · omega
    have p : readN f (n + 1) <+: readN f L := readN_prefix f hlt
    have p' : readN f (n + 1) <+: readN f' (llen g a b S ω' s) :=
      readeq (n + 1) le_rfl ▸ readN_prefix f' h1
    refine ⟨?_, fun hlen => ?_⟩
    · rw [hfull, hfull']
      have t : ∀ l : List (Fin M), readN f (n + 1) <+: l →
          l.take (j + 1) = (readN f (n + 1)).take (j + 1) := by
        rintro l ⟨q, rfl⟩
        rw [List.take_append_of_le_length (by omega)]
      rw [t _ p, t _ p']
    · have := p.length_le
      rw [hfull] at hlen
      omega
  · have e : n = L := by omega
    have e' : llen g a b S ω' s = L := by
      have hmem : path g a b ω' s L ∈ S0 (M := M) S := by
        rw [agree L (by omega)]; exact r.2.2.1
      rcases hlong with h | h
      · exfalso
        exact r'.2.2.2 L r.1 (by omega) hmem
      · exact h.2
    have er : reads g a b S ω' s = reads g a b S ω s := by
      rw [hfull, hfull', e', readeq L (by omega)]
    exact ⟨by rw [er], fun _ => ⟨e', agree L (by omega)⟩⟩

lemma prod_swapped {s t : V} {T : Finset V} (hs : s ∈ T) (ht : t ∈ T) (v v' : V → ℝ)
    (h1 : v' s = v t) (h2 : v' t = v s) (h3 : ∀ u ∈ T, u ≠ s → u ≠ t → v' u = v u) :
    ∏ u ∈ T, v' u = ∏ u ∈ T, v u := by
  have e : ∏ u ∈ T, v' u = ∏ u ∈ T, v (Equiv.swap s t u) := by
    refine prod_congr rfl fun u hu => ?_
    by_cases hus : u = s
    · rw [hus, Equiv.swap_apply_left, h1]
    by_cases hut : u = t
    · rw [hut, Equiv.swap_apply_right, h2]
    rw [Equiv.swap_apply_of_ne_of_ne hus hut, h3 u hu hus hut]
  rw [e]
  refine prod_equiv (Equiv.swap s t) (fun u => ?_) (fun _ _ => rfl)
  by_cases hus : u = s
  · subst hus; simp [hs, ht]
  by_cases hut : u = t
  · subst hut; simp [hs, ht]
  rw [Equiv.swap_apply_of_ne_of_ne hus hut]

/-- Flipping a coin that two lines of `T` meet exchanges their ends. -/
lemma prod_flip (T : Finset V) (hTS : T ⊆ S) (h : V → ℝ) (ω : Fin M → Bool) (k : Fin M)
    {s t : V} (hs : s ∈ T) (ht : t ∈ T) (hst : s ≠ t) (hks : k ∈ reads g a b S ω s)
    (hkt : k ∈ reads g a b S ω t) :
    ∏ u ∈ T, h (firstReturn (yardPerm g a b (NegDep.flip k ω)) S u)
      = ∏ u ∈ T, h (firstReturn (yardPerm g a b ω) S u) := by
  set F := step g a b ω with hF
  have hsS := hTS hs
  have htS := hTS ht
  obtain ⟨n, hn, hmn⟩ := mem_readN.1 hks
  obtain ⟨m, hm, hmm⟩ := mem_readN.1 hkt
  change meet a b (path g a b ω s n) = some k at hmn
  change meet a b (path g a b ω t m) = some k at hmm
  have ent : ∀ x : V × Fin M, meet a b x = some k →
      x.2 = k ∧ a k ≠ b k ∧ (x.1 = a k ∨ x.1 = b k) := by
    intro x hx
    unfold meet at hx
    split at hx
    · rename_i hc
      have e := Option.some.inj hx
      subst e
      exact ⟨rfl, hc⟩
    · exact absurd hx (by simp)
  obtain ⟨p2, hab, pv⟩ := ent _ hmn
  obtain ⟨q2, -, qv⟩ := ent _ hmm
  set p := path g a b ω s n with hp
  set q := path g a b ω t m with hq
  have hdis : ∀ {u u' : V} (_ : u ∈ S) (_ : u' ∈ S) {i i' : ℕ}, i < llen g a b S ω u →
      i' < llen g a b S ω u' → path g a b ω u i = path g a b ω u' i' → u = u' := by
    intro u u' hu hu' i i' hi hi' e
    have := (line_disjoint F (S0 S) (start_mem S hu) (start_mem S hu') hi hi' e).1
    exact congrArg Prod.fst this
  have hpq : p ≠ q := fun e => hst (hdis hsS htS hn hm e)
  have hpq1 : p.1 ≠ q.1 := fun e => hpq (Prod.ext e (p2.trans q2.symm))
  have hsw : Equiv.swap (a k) (b k) = Equiv.swap p.1 q.1 := by
    rcases pv with h1 | h1 <;> rcases qv with h2 | h2
    · exact absurd (h1.trans h2.symm) hpq1
    · rw [h1, h2]
    · rw [h1, h2, Equiv.swap_comm]
    · exact absurd (h1.trans h2.symm) hpq1
  have hflip : step g a b (NegDep.flip k ω) = F * Equiv.swap p q := by
    refine Equiv.ext fun x => ?_
    rw [Perm.mul_apply, hF, step_apply, step_apply]
    by_cases hx : x.2 = k
    · have key : (Equiv.swap p q x).2 = x.2 ∧
          (Equiv.swap p q x).1 = Equiv.swap (a k) (b k) x.1 := by
        rw [hsw]
        by_cases h1 : x = p
        · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
          exact ⟨q2.trans p2.symm, rfl⟩
        by_cases h2 : x = q
        · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_right]
          exact ⟨p2.trans q2.symm, rfl⟩
        have n1 : x.1 ≠ p.1 := fun e => h1 (Prod.ext e (hx.trans p2.symm))
        have n2 : x.1 ≠ q.1 := fun e => h2 (Prod.ext e (hx.trans q2.symm))
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne n1 n2]
        exact ⟨rfl, rfl⟩
      rw [key.1, key.2]
      congr 2
      unfold sw
      rw [hx, NegDep.flip_apply_self]
      cases ω k
      · simp
      · simp
    · have h1 : x ≠ p := fun e => hx (by rw [e, p2])
      have h2 : x ≠ q := fun e => hx (by rw [e, q2])
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      congr 2
      unfold sw
      rw [NegDep.flip_apply_ne hx]
  -- the new ends
  have newret : ∀ u ∈ S, ∀ (z : V × Fin M) (k' : ℕ),
      Ret (F * Equiv.swap p q) (S0 S) (u, 0) k' z →
      firstReturn (yardPerm g a b (NegDep.flip k ω)) S u = z.1 := by
    intro u hu z k' hr
    rw [firstReturn_eq g a b S hu]
    have r := ret_len (step g a b (NegDep.flip k ω)) (S0 S) (start_mem S hu)
    rw [hflip] at r
    have := (ret_unique _ _ r hr).2
    unfold path llen
    rw [hflip]
    exact congrArg Prod.fst this
  have oldret : ∀ u ∈ S, firstReturn (yardPerm g a b ω) S u
      = ((F ^ len F (S0 S) (u, 0)) (u, 0)).1 := fun u hu => firstReturn_eq g a b S hu ω
  have hst0 : ((s, 0) : V × Fin M) ≠ (t, 0) := fun e => hst (congrArg Prod.fst e)
  refine prod_swapped hs ht (fun u => h (firstReturn (yardPerm g a b ω) S u))
    (fun u => h (firstReturn (yardPerm g a b (NegDep.flip k ω)) S u)) ?_ ?_ ?_
  · obtain ⟨k', hr⟩ := ret_swapped F (S0 S) (start_mem S hsS) (start_mem S htS) hst0 hn hm
    change Ret (F * Equiv.swap p q) _ _ _ _ at hr
    rw [newret s hsS _ _ hr, oldret t htS]
  · obtain ⟨k', hr⟩ := ret_swapped F (S0 S) (start_mem S htS) (start_mem S hsS) hst0.symm hm hn
    change Ret (F * Equiv.swap q p) _ _ _ _ at hr
    rw [Equiv.swap_comm] at hr
    rw [newret t htS _ _ hr, oldret s hsS]
  · intro u hu hus hut
    have huS := hTS hu
    obtain ⟨k', hr⟩ := ret_unswapped F (S0 S) (u := (u, 0)) (p := p) (q := q) (start_mem S huS)
      (fun i hi => ⟨fun e => hus (hdis huS hsS hi hn e), fun e => hut (hdis huS htS hi hm e)⟩)
    rw [newret u huS _ _ hr, oldret u huS]

/-- The product inequality when every coin is uncertain. -/
lemma negdep_pos (w : Fin M → ℝ) (hw : ∀ j, w j ∈ Set.Ioo (0 : ℝ) 1) (T : Finset V)
    (hTS : T ⊆ S) (h : V → ℝ) (hh : ∀ v, 0 ≤ h v) :
    ∑ ω, coinProb w ω * ∏ t ∈ T, h (firstReturn (yardPerm g a b ω) S t) ≤
      ∏ t ∈ T, ∑ ω, coinProb w ω * h (firstReturn (yardPerm g a b ω) S t) := by
  classical
  set e := T.equivFin with he
  set val := fun (u : V) (ω : Fin M → Bool) => h (firstReturn (yardPerm g a b ω) S u) with hval
  have hmem : ∀ i : Fin T.card, (e.symm i : V) ∈ S := fun i => hTS (e.symm i).2
  have reindex : ∀ f : V → ℝ, ∏ i, f (e.symm i) = ∏ t ∈ T, f t := by
    intro f
    rw [e.symm.prod_comp (fun x : T => f x)]
    exact prod_coe_sort T f
  have det : ∀ (u : V), u ∈ S → ∀ ω ω', (∀ k ∈ reads g a b S ω u, ω' k = ω k) →
      val u ω' = val u ω := by
    intro u hu ω ω' hk
    have st := (reads_stop g a b S hu ω ω' (reads g a b S ω u).length
      (by rwa [List.take_length])).2 le_rfl
    simp only [hval]
    rw [firstReturn_eq g a b S hu, firstReturn_eq g a b S hu, st.1, st.2]
  let R : NegDep.Readers (Fin M) T.card :=
    { rd := fun i ω => reads g a b S ω (e.symm i)
      v := fun i ω => val (e.symm i) ω
      nodup := fun i ω => nodup_readN _ _
      stop := fun i ω ω' j hk => (reads_stop g a b S (hmem i) ω ω' j hk).1
      v_nonneg := fun i ω => hh _
      det := fun i ω ω' hk => det _ (hmem i) ω ω' hk
      exch := fun ω k s t hst hks hkt => by
        rw [reindex (fun u => val u (NegDep.flip k ω)), reindex (fun u => val u ω)]
        exact prod_flip g a b S T hTS h ω k (e.symm s).2 (e.symm t).2
          (fun c => hst (e.symm.injective (Subtype.ext c))) hks hkt }
  have main := R.sum_prob_total_le (w := fun j c => if c then w j else 1 - w j)
    (fun k c => by
      cases c
      · exact sub_pos.2 (hw k).2
      · exact (hw k).1)
    (fun k => by simp)
  have e1 : R.Z (fun j c => if c then w j else 1 - w j)
      = ∑ ω, coinProb w ω * ∏ t ∈ T, val t ω := by
    refine sum_congr rfl fun ω _ => ?_
    rw [← reindex (fun u => val u ω)]
    rfl
  rw [e1] at main
  refine main.trans (le_of_eq ?_)
  exact reindex (fun u => ∑ ω, coinProb w ω * val u ω)

end RandomStirring.Yard

namespace RandomStirring

open RandomStirring.Yard Filter Topology

/-- The product inequality for first returns, for all probabilities of the coins. -/
theorem yard_negdep {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}
    (g : Fin M → Perm V) (a b : Fin M → V) (w : Fin M → ℝ) (hw : ∀ j, w j ∈ Set.Icc (0 : ℝ) 1)
    (S T : Finset V) (hTS : T ⊆ S) (h : V → ℝ) (hh : ∀ v, 0 ≤ h v) :
    ∑ ω, coinProb w ω * ∏ t ∈ T, h (firstReturn (yardPerm g a b ω) S t) ≤
      ∏ t ∈ T, ∑ ω, coinProb w ω * h (firstReturn (yardPerm g a b ω) S t) := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    simp [coinProb]
  have : NeZero M := ⟨hM.ne'⟩
  set w' := fun (x : ℝ) (j : Fin M) => (1 - 2 * x) * w j + x with hw'
  have hc : ∀ ω, Continuous fun x => coinProb (w' x) ω := by
    intro ω
    refine continuous_finsetProd _ fun j _ => ?_
    by_cases hj : ω j <;> simp only [hj, hw', if_true, if_false, Bool.false_eq_true] <;> fun_prop
  have h0 : ∀ ω, coinProb (w' 0) ω = coinProb w ω := by
    intro ω
    simp [hw', coinProb]
  have tl : ∀ φ : (Fin M → Bool) → ℝ, Tendsto (fun x => ∑ ω, coinProb (w' x) ω * φ ω)
      (𝓝[>] 0) (𝓝 (∑ ω, coinProb w ω * φ ω)) := by
    intro φ
    have c : Continuous fun x => ∑ ω, coinProb (w' x) ω * φ ω :=
      continuous_finsetSum _ fun ω _ => (hc ω).mul continuous_const
    have := c.tendsto 0
    simp only [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto (tl _) (tendsto_finsetProd _ fun t _ => tl _) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
  refine negdep_pos g a b S (w' x) (fun j => ?_) T hTS h hh
  obtain ⟨x0, x1⟩ := hx
  obtain ⟨w0, w1⟩ := hw j
  have h2 : 0 ≤ 1 - 2 * x := by linarith
  have p := mul_nonneg h2 w0
  have q := mul_le_mul_of_nonneg_left w1 h2
  simp only [hw', Set.mem_Ioo]
  constructor <;> linarith

end RandomStirring
