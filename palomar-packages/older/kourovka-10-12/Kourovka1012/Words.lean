/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kourovka1012.Tree
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.Logic.Equiv.Sum

/-!
# Words and how they get shorter

The generators `b`, `c`, `f` commute, so a product of them is given by a *syllable*
`y = (s, t, e)`, the numbers of letters `b`, `c`, `f` in it (`Y`), and it acts by the rule
`drv y`. A *word* at place `k` is an alternating product of permutations of the entry in place `k`
and of syllables. It has a length `len` (the number of syllables), a weight `wt` (the number of
letters in all syllables), and for each letter `d` of place `k` a section `W.sect d`, a word at
place `k + 1` that describes what `W` does after an entry `d` (`eval_sect`).

For a word `W` at place `k` we prove, with sums over all letters `d` of place `k`:

* `sum_len`: the sections together have at most as many syllables as `W`;
* `sum_wt`: they have the same total weight;
* `sum_cnt`: if a step keeps the number of syllables, it keeps each syllable: syllables of any
  kind `K` are lost only in proportion to the loss of length;
* `sum_kill`: if `q (k + 1) ≠ 1`, all syllables that act trivially in place `k + 1` are lost, up to
  a constant.
-/

@[expose] public section

namespace Kourovka1012

open Function Equiv

/-- Add `v` to a residue; fix the signs. -/
def shift (j : ℕ) (v : ZMod (p j)) : Perm (A j) :=
  Equiv.sumCongr (Equiv.addRight v) (Equiv.refl Bool)

theorem shift_dig {j : ℕ} (v u : ZMod (p j)) : shift j v (dig u) = dig (u + v) := rfl

theorem shift_sgn {j : ℕ} (v : ZMod (p j)) (b : Bool) : shift j v (sgn b) = sgn b := rfl

theorem perm_ext {j : ℕ} {ρ σ : Perm (A j)} (h1 : ∀ u, ρ (dig u) = σ (dig u))
    (h2 : ∀ b, ρ (sgn b) = σ (sgn b)) : ρ = σ :=
  Equiv.ext fun x => Sum.casesOn (motive := fun x => ρ x = σ x) x h1 h2

theorem shift_zero (j : ℕ) : shift j 0 = 1 :=
  perm_ext (fun u => congrArg dig (add_zero u)) fun _ => rfl

theorem shift_add (j : ℕ) (u v : ZMod (p j)) : shift j (u + v) = shift j u * shift j v :=
  perm_ext (fun w => congrArg dig (show w + (u + v) = w + v + u by ring)) fun _ => rfl

/-- Exchange the two signs; fix the residues. -/
def flip (j : ℕ) : Perm (A j) := Equiv.sumCongr (Equiv.refl (ZMod (p j))) Equiv.boolNot

theorem flip_dig {j : ℕ} (u : ZMod (p j)) : flip j (dig u) = dig u := rfl

theorem flip_sgn {j : ℕ} (b : Bool) : flip j (sgn b) = sgn (!b) := rfl

theorem flip_sq (j : ℕ) : flip j ^ 2 = 1 := by
  rw [pow_two]
  exact perm_ext (fun _ => rfl) fun b => congrArg sgn (Bool.not_not b)

/-- Syllables: `(s, t, e)` stands for `b ^ s * c ^ t * f ^ e`. -/
abbrev Y : Type := ℕ × ℕ × ℕ

/-- The number of letters in a syllable. -/
def sz (y : Y) : ℕ := y.1 + y.2.1 + y.2.2

theorem sz_add (y z : Y) : sz (y + z) = sz y + sz z := by
  simp only [sz, Prod.fst_add, Prod.snd_add]
  omega

/-- The rule by which a syllable acts. -/
def drv (y : Y) : Drv := fun m d =>
  if d = dig 1 then shift (m + 1) ((y.1 + (y.1 + y.2.1) * q (m + 1) : ℕ) : ZMod (p (m + 1)))
  else if d = dig 2 ∧ q (m + 1) = 1 then flip (m + 1) ^ y.2.2 else 1

theorem drv_add (y z : Y) : drv (y + z) = drv y * drv z := by
  funext m d
  change drv (y + z) m d = drv y m d * drv z m d
  unfold drv
  split_ifs
  · rw [← shift_add]
    congr 1
    simp only [Prod.fst_add, Prod.snd_add]
    push_cast
    ring
  · rw [Prod.snd_add, Prod.snd_add, pow_add]
  · rw [one_mul]

/-- The syllable `y` acts trivially after an entry `1` if the next prime is `P` and the next slope
is `r`. -/
def Kill (P r : ℕ) (y : Y) : Prop := P ∣ y.1 + (y.1 + y.2.1) * r

theorem drv_eq_one {y : Y} {m : ℕ} {d : A m} (hq : q (m + 1) ≠ 1)
    (h : d = dig 1 → Kill (p (m + 1)) (q (m + 1)) y) : drv y m d = 1 := by
  unfold drv
  split_ifs with h1 h2
  · rw [(ZMod.natCast_eq_zero_iff _ _).2 (h h1), shift_zero]
  · exact absurd h2.2 hq
  · rfl

/-- Words at place `k`. -/
inductive Word (k : ℕ) : Type
  | nil (ρ : Perm (A k)) : Word k
  | snoc (W : Word k) (y : Y) (ρ : Perm (A k)) : Word k

namespace Word

variable {k : ℕ}

instance : Inhabited (Word k) := ⟨nil 1⟩

/-- The permutation given by a word. -/
noncomputable def eval : Word k → Perm X
  | nil ρ => site k ρ
  | snoc W y ρ => W.eval * act k (drv y) * site k ρ

/-- The number of syllables. -/
def len : Word k → ℕ
  | nil _ => 0
  | snoc W _ _ => W.len + 1

/-- The number of letters in all syllables. -/
def wt : Word k → ℕ
  | nil _ => 0
  | snoc W y _ => W.wt + sz y

open scoped Classical in
/-- The number of syllables of the kind `K`. -/
noncomputable def cnt (K : Y → Prop) : Word k → ℕ
  | nil _ => 0
  | snoc W y _ => W.cnt K + if K y then 1 else 0

open scoped Classical in
/-- The number of syllables, not counting the last one if nothing comes after it. -/
noncomputable def core : Word k → ℕ
  | nil _ => 0
  | snoc W _ ρ => W.len + if ρ = 1 then 0 else 1

/-- Multiply by a permutation of the entry in place `k` on the right. -/
def mulR : Word k → Perm (A k) → Word k
  | nil ρ, π => nil (ρ * π)
  | snoc W y ρ, π => snoc W y (ρ * π)

open scoped Classical in
/-- Multiply by a syllable on the right, and join it to the last syllable if possible. -/
noncomputable def push : Word k → Y → Word k
  | nil ρ, y => snoc (nil ρ) y 1
  | snoc W z ρ, y => if ρ = 1 then snoc W (z + y) 1 else snoc (snoc W z ρ) y 1

theorem eval_mulR (V : Word k) (π : Perm (A k)) : (V.mulR π).eval = V.eval * site k π := by
  cases V with
  | nil ρ => exact map_mul (site k) ρ π
  | snoc W y ρ => simp only [mulR, eval, map_mul, mul_assoc]

theorem eval_push (V : Word k) (y : Y) : (V.push y).eval = V.eval * act k (drv y) := by
  cases V with
  | nil ρ => simp only [push, eval, map_one, mul_one]
  | snoc W z ρ =>
    by_cases h : ρ = 1
    · subst h
      rw [show (snoc W z 1).push y = snoc W (z + y) 1 from ite_eq_left rfl]
      simp only [eval, drv_add, map_mul, map_one, mul_one, mul_assoc]
    · simp only [push, ite_eq_right h, eval, map_one, mul_one]

theorem mulR_one (V : Word k) : V.mulR 1 = V := by
  cases V <;> simp only [mulR, mul_one]

theorem len_mulR (V : Word k) (π : Perm (A k)) : (V.mulR π).len = V.len := by cases V <;> rfl

theorem wt_mulR (V : Word k) (π : Perm (A k)) : (V.mulR π).wt = V.wt := by cases V <;> rfl

theorem cnt_mulR (K : Y → Prop) (V : Word k) (π : Perm (A k)) :
    (V.mulR π).cnt K = V.cnt K := by cases V <;> rfl

theorem core_mulR_le (V : Word k) (π : Perm (A k)) : (V.mulR π).core ≤ V.core + 1 := by
  cases V with
  | nil ρ => exact Nat.zero_le _
  | snoc W y ρ =>
    simp only [mulR, core]
    split_ifs <;> omega

theorem len_push_le (V : Word k) (y : Y) : (V.push y).len ≤ V.len + 1 := by
  cases V with
  | nil ρ => exact le_rfl
  | snoc W z ρ =>
    simp only [push]
    split_ifs <;> simp only [len] <;> omega

theorem wt_push (V : Word k) (y : Y) : (V.push y).wt = V.wt + sz y := by
  cases V with
  | nil ρ => rfl
  | snoc W z ρ =>
    simp only [push]
    split_ifs
    · simp only [wt, sz_add]
      omega
    · rfl

theorem core_push (V : Word k) (y : Y) : (V.push y).core = V.core := by
  cases V with
  | nil ρ => simp [push, core, len]
  | snoc W z ρ =>
    by_cases h : ρ = 1
    · simp [push, core, h]
    · simp [push, core, len, h]

open scoped Classical in
theorem cnt_push (K : Y → Prop) (V : Word k) (y : Y) :
    V.cnt K + (if K y then 1 else 0) + 2 * (V.push y).len
      ≤ (V.push y).cnt K + 2 * V.len + 2 := by
  cases V with
  | nil ρ =>
    simp only [push, cnt, len]
    split_ifs <;> omega
  | snoc W z ρ =>
    by_cases h : ρ = 1
    · simp only [push, ite_eq_left h, cnt, len]
      split_ifs <;> omega
    · simp only [push, ite_eq_right h, cnt, len]
      split_ifs <;> omega

theorem len_le_core (V : Word k) : V.len ≤ V.core + 1 := by
  cases V with
  | nil ρ => exact Nat.zero_le _
  | snoc W y ρ =>
    simp only [len, core]
    omega

/-- One step of the passage to a section: the syllable `y` is applied when the entry in place `k`
is `e`. -/
noncomputable def stp (V : Word (k + 1)) (y : Y) (e : A k) : Word (k + 1) :=
  if e = 0 then V.push y else V.mulR (drv y k e)

/-- What the word does after the entry `d` in place `k`. -/
noncomputable def sect : Word k → A k → Word (k + 1)
  | nil _, _ => nil 1
  | snoc W y ρ, d => stp (W.sect (ρ d)) y (ρ d)

/-- What the word does to the entry in place `k`. -/
def out : Word k → Perm (A k)
  | nil ρ => ρ
  | snoc W _ ρ => W.out * ρ

theorem eval_stp (V : Word (k + 1)) (y : Y) (e : A k) (x : X) :
    (stp V y e).eval x =
      V.eval (if e = 0 then act (k + 1) (drv y) x else site (k + 1) (drv y k e) x) := by
  unfold stp
  split_ifs
  · rw [eval_push]
    rfl
  · rw [eval_mulR]
    rfl

theorem eval_update (V : Word (k + 1)) (z : X) (e : A k) :
    V.eval (update z k e) = update (V.eval z) k e := by
  induction V generalizing z with
  | nil π => exact site_succ_update π z e
  | snoc V y π ih =>
    change V.eval (act (k + 1) (drv y) (site (k + 1) π (update z k e))) =
      update (V.eval (act (k + 1) (drv y) (site (k + 1) π z))) k e
    rw [site_succ_update, act_succ_update, ih]

/-- A word changes the entry `d = x k` to `W.out d`, and the later entries as its section does. -/
theorem eval_sect (W : Word k) (x : X) :
    W.eval x = update ((W.sect (x k)).eval x) k (W.out (x k)) := by
  induction W generalizing x with
  | nil ρ =>
    change site k ρ x = update (site (k + 1) 1 x) k (ρ (x k))
    rw [map_one]
    rfl
  | snoc W y ρ ih =>
    change W.eval (act k (drv y) (site k ρ x)) =
      update ((stp (W.sect (ρ (x k))) y (ρ (x k))).eval x) k (W.out (ρ (x k)))
    rw [site_apply, act_update]
    generalize ρ (x k) = e
    rw [ih, update_self, eval_update, update_idem, eval_stp]

theorem len_stp_le (V : Word (k + 1)) (y : Y) (e : A k) :
    (stp V y e).len ≤ V.len + if e = 0 then 1 else 0 := by
  unfold stp
  split_ifs
  · exact len_push_le V y
  · exact (len_mulR V _).le

theorem wt_stp (V : Word (k + 1)) (y : Y) (e : A k) :
    (stp V y e).wt = V.wt + if e = 0 then sz y else 0 := by
  unfold stp
  split_ifs
  · exact wt_push V y
  · exact wt_mulR V _

open scoped Classical in
theorem cnt_stp (K : Y → Prop) (V : Word (k + 1)) (y : Y) (e : A k) :
    V.cnt K + (if e = 0 then (if K y then 1 else 0) else 0) + 2 * (stp V y e).len
      ≤ (stp V y e).cnt K + 2 * V.len + if e = 0 then 2 else 0 := by
  unfold stp
  by_cases h : e = 0
  · simp only [ite_eq_left h]
    exact cnt_push K V y
  · simp only [ite_eq_right h, cnt_mulR, len_mulR]
    exact le_rfl

open scoped Classical in
theorem core_stp (hq : q (k + 1) ≠ 1) (V : Word (k + 1)) (y : Y) (e : A k) :
    (stp V y e).core
      ≤ V.core + if e = dig 1 then (if Kill (p (k + 1)) (q (k + 1)) y then 0 else 1) else 0 := by
  unfold stp
  by_cases h : e = 0
  · rw [ite_eq_left h, core_push]
    exact Nat.le_add_right _ _
  · rw [ite_eq_right h]
    by_cases h1 : e = dig 1 ∧ ¬ Kill (p (k + 1)) (q (k + 1)) y
    · rw [ite_eq_left h1.1, ite_eq_right h1.2]
      exact core_mulR_le V _
    · rw [drv_eq_one hq fun h2 => by_contra fun h3 => h1 ⟨h2, h3⟩, mulR_one]
      exact Nat.le_add_right _ _

theorem sum_sect_snoc (F : Word (k + 1) → ℕ) (W : Word k) (y : Y) (ρ : Perm (A k)) :
    ∑ d, F ((snoc W y ρ).sect d) = ∑ e, F (stp (W.sect e) y e) :=
  Equiv.sum_comp ρ fun e => F (stp (W.sect e) y e)

theorem sum_len (W : Word k) : ∑ d, (W.sect d).len ≤ W.len := by
  induction W with
  | nil ρ => simp [sect, len]
  | snoc W y ρ ih =>
    rw [sum_sect_snoc len]
    calc ∑ e, (stp (W.sect e) y e).len
        ≤ ∑ e, ((W.sect e).len + if e = 0 then 1 else 0) :=
          Finset.sum_le_sum fun e _ => len_stp_le _ _ _
      _ = ∑ e, (W.sect e).len + 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : A k),
            ite_eq_left (Finset.mem_univ _)]
      _ ≤ W.len + 1 := Nat.add_le_add_right ih 1

theorem sum_wt (W : Word k) : ∑ d, (W.sect d).wt = W.wt := by
  induction W with
  | nil ρ => simp [sect, wt]
  | snoc W y ρ ih =>
    rw [sum_sect_snoc wt, Finset.sum_congr rfl fun e _ => wt_stp (W.sect e) y e,
      Finset.sum_add_distrib, ih, Finset.sum_ite_eq' Finset.univ (0 : A k),
      ite_eq_left (Finset.mem_univ _)]
    rfl

theorem sum_cnt (K : Y → Prop) (W : Word k) :
    W.cnt K + 2 * ∑ d, (W.sect d).len ≤ ∑ d, (W.sect d).cnt K + 2 * W.len := by
  classical
  induction W with
  | nil ρ => simp [sect, len, cnt]
  | snoc W y ρ ih =>
    rw [sum_sect_snoc len, sum_sect_snoc (cnt K)]
    have h := Finset.sum_le_sum fun (e : A k) (_ : e ∈ Finset.univ) =>
      cnt_stp K (W.sect e) y e
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    rw [Finset.sum_ite_eq' Finset.univ (0 : A k), Finset.sum_ite_eq' Finset.univ (0 : A k),
      ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)] at h
    simp only [cnt, len]
    split_ifs at h ⊢ <;> omega

theorem sum_core (hq : q (k + 1) ≠ 1) (W : Word k) :
    ∑ d, (W.sect d).core + W.cnt (Kill (p (k + 1)) (q (k + 1))) ≤ W.len := by
  classical
  induction W with
  | nil ρ => simp [sect, len, cnt, core]
  | snoc W y ρ ih =>
    rw [sum_sect_snoc core]
    have h := Finset.sum_le_sum fun (e : A k) (_ : e ∈ Finset.univ) =>
      core_stp hq (W.sect e) y e
    simp only [Finset.sum_add_distrib] at h
    rw [Finset.sum_ite_eq' Finset.univ (dig 1 : A k), ite_eq_left (Finset.mem_univ _)] at h
    simp only [cnt, len]
    split_ifs at h ⊢ <;> omega

theorem sum_kill (hq : q (k + 1) ≠ 1) (W : Word k) :
    ∑ d, (W.sect d).len + W.cnt (Kill (p (k + 1)) (q (k + 1))) ≤ W.len + Fintype.card (A k) := by
  have h1 := sum_core hq W
  have h2 : ∑ d, (W.sect d).len ≤ ∑ d, ((W.sect d).core + 1) :=
    Finset.sum_le_sum fun d _ => len_le_core _
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h2
  omega

end Word

end Kourovka1012

end
