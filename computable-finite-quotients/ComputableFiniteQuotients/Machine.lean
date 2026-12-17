/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ComputableFiniteQuotients.Program
public import ComputableFiniteQuotients.Steps
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Computability.PartrecBasis
public import Mathlib.Computability.TuringMachine.StackTuringMachine
public import Mathlib.Computability.TuringMachine.ToPartrec

/-!
# A halting problem inside a finitely presented group

Mathlib compiles every partial recursive function to a machine with four stacks.  This file writes
the configurations of a stack machine as points of a group `Base P H` and its commands as good
letters.

The places are the pairs of a command and an internal state, and three more places:

* at `load` the counter is a power `2 ^ j`, and the machine halts if it starts with `j` more
  copies of a fixed letter `a₀` on the stack `k₀`;
* at `more` the same holds with `j + 1` copies;
* at `done` the counter is `0`, and the stacks are arbitrary.

At a command, the counter is `0` and the machine halts from there.  Good letters lead from each of
these points to the point `done` with empty stacks (`reach`).  By `exists_overgroup_of_letters` the
group `Secret T` lies in a finitely presented group if `T` is the set of the powers `2 ^ j` for
which the machine halts (`exists_overgroup_of_machine`).

With the machine of a partial recursive function this holds for every recursively enumerable set of
powers of two (`exists_overgroup_of_rePred`), in particular for
`Program.haltSet` (`exists_overgroup_haltSet`).  Higman's embedding theorem is not used.

To let stable letters do the commands of a machine is the classical way of Novikov, Boone and
Britton to groups with unsolvable word problem.  To write the configurations as integers, so that
commands become affine maps, is the idea of the modular machines of Aanderaa and Cohen, who also
used them for a proof of Higman's theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace ComputableFiniteQuotients
namespace FiniteShadows
namespace StackMachine

open Function Turing

/-! ## Commands of a stack machine -/

section Commands

variable {A K Λ σ : Type} [DecidableEq K]

/-- The machine halts if it does the command `q` with internal state `v` and stacks `L`. -/
def Halts (M : Λ → TM2.Stmt (fun _ : K ↦ A) Λ σ) (q : TM2.Stmt (fun _ : K ↦ A) Λ σ) (v : σ)
    (L : K → List A) : Prop :=
  (StateTransition.eval (TM2.step M) (TM2.stepAux q v L)).Dom

variable {M : Λ → TM2.Stmt (fun _ : K ↦ A) Λ σ}

theorem halts_label (l : Λ) (v : σ) (L : K → List A) :
    Halts M (M l) v L ↔ (StateTransition.eval (TM2.step M) ⟨some l, v, L⟩).Dom := by
  have h : StateTransition.Reaches (TM2.step M) ⟨some l, v, L⟩ (TM2.stepAux (M l) v L) :=
    Relation.ReflTransGen.single rfl
  rw [StateTransition.reaches_eval h]
  rfl

theorem halts_goto (f : σ → Λ) (v : σ) (L : K → List A) :
    Halts M (TM2.Stmt.goto f) v L ↔ Halts M (M (f v)) v L :=
  (halts_label (f v) v L).symm

theorem halts_halt (v : σ) (L : K → List A) : Halts M TM2.Stmt.halt v L :=
  Part.dom_iff_mem.mpr ⟨⟨none, v, L⟩,
    StateTransition.mem_eval.mpr ⟨Relation.ReflTransGen.refl, rfl⟩⟩

omit [DecidableEq K] in
theorem mem_stmts {S : Finset Λ} {l : Λ} (hl : l ∈ S) : some (M l) ∈ TM2.stmts M S := by
  simp only [TM2.stmts, Finset.mem_insertNone, Finset.mem_biUnion, Option.mem_def,
    Option.some.injEq, forall_eq']
  exact ⟨l, hl, TM2.stmts₁_self⟩

end Commands

/-! ## Places -/

/-- The three places that are not commands. -/
inductive Mode
  | load
  | more
  | done

instance : Finite Mode :=
  Finite.of_injective
    (fun | Mode.load => (0 : Fin 3) | Mode.more => 1 | Mode.done => 2) (by
      rintro (_ | _ | _) (_ | _ | _) h <;> first | rfl | exact absurd h (by decide))

section Machine

variable {A K Λ σ : Type} [DecidableEq K]
variable (M : Λ → TM2.Stmt (fun _ : K ↦ A) Λ σ) (S : Finset Λ)

/-- The places: a command that occurs in the machine together with an internal state, or one of the
three modes. -/
abbrev Place : Type :=
  ({q : TM2.Stmt (fun _ : K ↦ A) Λ σ // some q ∈ TM2.stmts M S} × σ) ⊕ Mode

omit [DecidableEq K] in
theorem finite_place [Finite σ] : Finite (Place M S) := by
  have : Finite {q : TM2.Stmt (fun _ : K ↦ A) Λ σ // some q ∈ TM2.stmts M S} :=
    Finite.of_injective (fun q ↦ (⟨some q.1, q.2⟩ : {o // o ∈ TM2.stmts M S})) fun q q' h ↦
      Subtype.ext (Option.some_injective _ (congrArg Subtype.val h))
  infer_instance

variable (k₀ : K) (a₀ : A) (l₀ : Λ) (v₀ : σ)

/-- The machine halts if it starts with `j` more letters `a₀` on the stack `k₀`. -/
def Starts (j : ℕ) (L : K → List A) : Prop :=
  Halts M (M l₀) v₀ (update L k₀ (List.replicate j a₀ ++ L k₀))

/-- The meaning of the places. -/
def Sem : Place M S → ℤ → (K → List A) → Prop
  | .inl (q, v), m, L => m = 0 ∧ Halts M q.1 v L
  | .inr Mode.load, m, L => ∃ j : ℕ, m = 2 ^ j ∧ Starts M k₀ a₀ l₀ v₀ j L
  | .inr Mode.more, m, L => ∃ j : ℕ, m = 2 ^ j ∧ Starts M k₀ a₀ l₀ v₀ (j + 1) L
  | .inr Mode.done, m, _ => m = 0

variable {M S k₀ a₀ l₀ v₀}

theorem starts_zero (L : K → List A) :
    Starts M k₀ a₀ l₀ v₀ 0 L ↔ Halts M (M l₀) v₀ L := by
  have h : update L k₀ (List.replicate 0 a₀ ++ L k₀) = L := by
    rw [List.replicate_zero, List.nil_append, update_eq_self]
  rw [Starts, h]

theorem starts_succ (j : ℕ) (L : K → List A) :
    Starts M k₀ a₀ l₀ v₀ (j + 1) L ↔ Starts M k₀ a₀ l₀ v₀ j (update L k₀ (a₀ :: L k₀)) := by
  have h : update L k₀ (List.replicate (j + 1) a₀ ++ L k₀) =
      update (update L k₀ (a₀ :: L k₀)) k₀
        (List.replicate j a₀ ++ update L k₀ (a₀ :: L k₀) k₀) := by
    rw [update_idem, update_self, List.replicate_succ', List.append_assoc, List.singleton_append]
  rw [Starts, Starts, h]

variable [Fintype A]

variable (M S k₀ a₀ l₀ v₀) in
/-- The set of the points with a meaning. -/
abbrev Points : Set (Place M S × Multiplicative (Option K → ℤ)) :=
  region (Sem M S k₀ a₀ l₀ v₀)

variable (M S k₀ a₀ l₀ v₀) in
/-- Good letters lead from `y` to the place `done` with empty stacks. -/
def Reach (y : Place M S × Multiplicative (Option K → ℤ)) : Prop :=
  Relation.ReflTransGen (Step (Points M S k₀ a₀ l₀ v₀) (bound A)) y
    (point (.inr Mode.done) 0 (fun _ ↦ [] : K → List A))

/-! ## From `done` to empty stacks -/

theorem reach_done [Finite K] (L : K → List A) :
    Reach M S k₀ a₀ l₀ v₀ (point (.inr Mode.done) 0 L) := by
  have := Fintype.ofFinite K
  obtain ⟨n, hn⟩ : ∃ n, ∑ k, (L k).length = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    by_cases h : ∀ k, L k = []
    · rw [show L = fun _ ↦ [] from funext h]
      exact Relation.ReflTransGen.refl
    · obtain ⟨k, hk⟩ := not_forall.mp h
      obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hk
      have h1 : Step (Points M S k₀ a₀ l₀ v₀) (bound A) (point (.inr Mode.done) 0 L)
          (point (.inr Mode.done) 0 (update L k l)) :=
        step_put k (some a) none (fun _ _ ↦ Iff.rfl) 0 hl
      refine Relation.ReflTransGen.head h1 (ih _ ?_ (update L k l) rfl)
      rw [← hn]
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
      · change (update L k l j).length ≤ (L j).length
        by_cases hj : j = k
        · rw [hj, update_self, hl]
          exact Nat.le_succ _
        · rw [update_of_ne hj]
      · change (update L k l k).length < (L k).length
        rw [update_self, hl]
        exact Nat.lt_succ_self _

/-! ## Commands -/

variable (S k₀ a₀ l₀ v₀) in
/-- The next command of the configuration `c`, if there is one, leads to `done`. -/
def GoesOn (c : TM2.Cfg (fun _ : K ↦ A) Λ σ) : Prop :=
  ∀ l (hl : some (M l) ∈ TM2.stmts M S), c.l = some l →
    Reach M S k₀ a₀ l₀ v₀ (point (.inl (⟨M l, hl⟩, c.var)) 0 c.stk)

/-- One command after the other, up to the next jump. -/
theorem reach_command [Finite K] (hS : ∀ l ∈ S, TM2.SupportsStmt S (M l)) (hl₀ : l₀ ∈ S)
    (q : TM2.Stmt (fun _ : K ↦ A) Λ σ) (hq : some q ∈ TM2.stmts M S) (v : σ) (L : K → List A)
    (h : GoesOn S k₀ a₀ l₀ v₀ (M := M) (TM2.stepAux q v L)) :
    Reach M S k₀ a₀ l₀ v₀ (point (.inl (⟨q, hq⟩, v)) 0 L) := by
  classical
  induction q generalizing v L with
  | push k f q ih =>
    have hq' : some q ∈ TM2.stmts M S := by
      refine TM2.stmts_trans ?_ hq
      rw [TM2.stmts₁, Finset.mem_insert]
      exact Or.inr TM2.stmts₁_self
    refine Relation.ReflTransGen.head
      (step_put (p' := (Sum.inl (⟨q, hq'⟩, v) : Place M S))
        k none (some (f v)) (fun _ L ↦ ?_) 0 rfl)
      (ih hq' v _ h)
    refine and_congr_right fun _ ↦ ?_
    rw [show put none (L k) = L k from rfl, update_eq_self]
    exact Iff.rfl
  | peek k f q ih =>
    have hq' : some q ∈ TM2.stmts M S := by
      refine TM2.stmts_trans ?_ hq
      rw [TM2.stmts₁, Finset.mem_insert]
      exact Or.inr TM2.stmts₁_self
    have h' : GoesOn S k₀ a₀ l₀ v₀ (M := M) (TM2.stepAux q (f v (L k).head?) L) := h
    cases hL : L k with
    | nil =>
      rw [hL] at h'
      refine Relation.ReflTransGen.head
        (step_nil (p' := (Sum.inl (⟨q, hq'⟩, f v none) : Place M S))
          k (fun _ L hk ↦ and_congr_right fun _ ↦ ?_)
          0 hL) (ih hq' _ L h')
      exact Iff.of_eq (congrArg (fun l : List A ↦ Halts M q (f v l.head?) L) hk)
    | cons a l =>
      rw [hL] at h'
      have h1 : Step (Points M S k₀ a₀ l₀ v₀) (bound A)
          (point (.inl (⟨TM2.Stmt.peek k f q, hq⟩, v)) 0 L)
          (point (.inl (⟨q, hq'⟩, f v (some a))) 0 (update L k (put (some a) l))) := by
        refine step_put k (some a) (some a) (fun _ L ↦ and_congr_right fun _ ↦ ?_) 0 hL
        change Halts M q (f v (update L k (put (some a) (L k)) k).head?) _ ↔ _
        rw [update_self]
        rfl
      rw [show put (some a) l = L k from hL.symm, update_eq_self] at h1
      exact Relation.ReflTransGen.head h1 (ih hq' _ L h')
  | pop k f q ih =>
    have hq' : some q ∈ TM2.stmts M S := by
      refine TM2.stmts_trans ?_ hq
      rw [TM2.stmts₁, Finset.mem_insert]
      exact Or.inr TM2.stmts₁_self
    have h' : GoesOn S k₀ a₀ l₀ v₀ (M := M)
        (TM2.stepAux q (f v (L k).head?) (update L k (L k).tail)) := h
    cases hL : L k with
    | nil =>
      have h2 : ∀ L : K → List A, L k = [] → update L k (L k).tail = L := fun L hk ↦
        (congrArg (update L k) ((congrArg List.tail hk).trans hk.symm)).trans (update_eq_self k L)
      rw [h2 L hL, hL] at h'
      refine Relation.ReflTransGen.head
        (step_nil (p' := (Sum.inl (⟨q, hq'⟩, f v none) : Place M S))
          k (fun _ L hk ↦ and_congr_right fun _ ↦ ?_)
          0 hL) (ih hq' _ L h')
      change Halts M q (f v (L k).head?) (update L k (L k).tail) ↔ _
      rw [h2 L hk]
      exact Iff.of_eq (congrArg (fun l : List A ↦ Halts M q (f v l.head?) L) hk)
    | cons a l =>
      rw [hL] at h'
      refine Relation.ReflTransGen.head
        (step_put (p' := (Sum.inl (⟨q, hq'⟩, f v (some a)) : Place M S)) k (some a) none
          (fun _ L ↦ and_congr_right fun _ ↦ ?_) 0 hL) (ih hq' _ _ h')
      change Halts M q (f v (update L k (put (some a) (L k)) k).head?)
        (update (update L k (put (some a) (L k))) k
          (update L k (put (some a) (L k)) k).tail) ↔ _
      rw [update_self, update_idem]
      rfl
  | load f q ih =>
    have hq' : some q ∈ TM2.stmts M S := by
      refine TM2.stmts_trans ?_ hq
      rw [TM2.stmts₁, Finset.mem_insert]
      exact Or.inr TM2.stmts₁_self
    have h1 : ∀ (m : ℤ) (L : K → List A),
        Sem M S k₀ a₀ l₀ v₀ (.inl (⟨TM2.Stmt.load f q, hq⟩, v)) m L ↔
          Sem M S k₀ a₀ l₀ v₀ (.inl (⟨q, hq'⟩, f v)) m L :=
      fun _ _ ↦ and_congr_right fun _ ↦ Iff.rfl
    exact Relation.ReflTransGen.head (step_same h1 0 L) (ih hq' (f v) L h)
  | branch f q₁ q₂ ih₁ ih₂ =>
    have hq₁ : some q₁ ∈ TM2.stmts M S := by
      refine TM2.stmts_trans ?_ hq
      rw [TM2.stmts₁, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inl TM2.stmts₁_self)
    have hq₂ : some q₂ ∈ TM2.stmts M S := by
      refine TM2.stmts_trans ?_ hq
      rw [TM2.stmts₁, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inr TM2.stmts₁_self)
    have h' : GoesOn S k₀ a₀ l₀ v₀ (M := M)
        (cond (f v) (TM2.stepAux q₁ v L) (TM2.stepAux q₂ v L)) := h
    cases hf : f v with
    | true =>
      rw [hf] at h'
      refine Relation.ReflTransGen.head
        (step_same (p' := (Sum.inl (⟨q₁, hq₁⟩, v) : Place M S))
          (fun _ L ↦ and_congr_right fun _ ↦ ?_) 0 L)
        (ih₁ hq₁ v L h')
      change (StateTransition.eval (TM2.step M)
        (cond (f v) (TM2.stepAux q₁ v L) (TM2.stepAux q₂ v L))).Dom ↔ _
      rw [hf]
      rfl
    | false =>
      rw [hf] at h'
      refine Relation.ReflTransGen.head
        (step_same (p' := (Sum.inl (⟨q₂, hq₂⟩, v) : Place M S))
          (fun _ L ↦ and_congr_right fun _ ↦ ?_) 0 L)
        (ih₂ hq₂ v L h')
      change (StateTransition.eval (TM2.step M)
        (cond (f v) (TM2.stepAux q₁ v L) (TM2.stepAux q₂ v L))).Dom ↔ _
      rw [hf]
      rfl
  | goto f =>
    let : Inhabited Λ := ⟨l₀⟩
    have h1 : TM2.SupportsStmt S (TM2.Stmt.goto f : TM2.Stmt (fun _ : K ↦ A) Λ σ) :=
      TM2.stmts_supportsStmt (M := M) ⟨hl₀, hS⟩ hq
    have h2 : some (M (f v)) ∈ TM2.stmts M S := mem_stmts (h1 v)
    exact Relation.ReflTransGen.head
      (step_same (p' := (Sum.inl (⟨M (f v), h2⟩, v) : Place M S))
        (fun _ L ↦ and_congr_right fun _ ↦ halts_goto f v L) 0 L) (h (f v) h2 rfl)
  | halt =>
    exact Relation.ReflTransGen.head
      (step_same (p' := (Sum.inr Mode.done : Place M S))
        (fun _ L ↦ and_iff_left (halts_halt v L)) 0 L)
      (reach_done L)

/-- From a command from which the machine halts, good letters lead to `done`. -/
theorem reach_of_halts [Finite K] (hS : ∀ l ∈ S, TM2.SupportsStmt S (M l)) (hl₀ : l₀ ∈ S)
    (q : TM2.Stmt (fun _ : K ↦ A) Λ σ) (hq : some q ∈ TM2.stmts M S) (v : σ) (L : K → List A)
    (h : Halts M q v L) : Reach M S k₀ a₀ l₀ v₀ (point (.inl (⟨q, hq⟩, v)) 0 L) := by
  refine reach_command hS hl₀ q hq v L ?_
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp h
  refine StateTransition.evalInduction hb fun c _ ih ↦ ?_
  intro l hl hc
  obtain ⟨o, v, L⟩ := c
  change o = some l at hc
  subst hc
  exact reach_command hS hl₀ (M l) hl v L (ih _ rfl)

/-! ## Loading -/

omit [Fintype A] in
theorem sem_load_command (hl₀ : l₀ ∈ S) (m : ℤ) (L : K → List A) :
    Sem M S k₀ a₀ l₀ v₀ (.inr Mode.load) (act (1, 1) m) L ↔
      Sem M S k₀ a₀ l₀ v₀ (.inl (⟨M l₀, mem_stmts hl₀⟩, v₀)) (act (0, 0) m) L := by
  have h2 : act (1, 1) m = 2 * m + 1 := by
    simp only [act, Nat.cast_one]
    ring
  rw [act_id, h2]
  change (∃ j : ℕ, 2 * m + 1 = 2 ^ j ∧ Starts M k₀ a₀ l₀ v₀ j L) ↔ m = 0 ∧ Halts M (M l₀) v₀ L
  constructor
  · rintro ⟨j, h3, h4⟩
    cases j with
    | zero =>
      rw [pow_zero] at h3
      exact ⟨by omega, (starts_zero L).mp h4⟩
    | succ j =>
      rw [pow_succ] at h3
      omega
  · rintro ⟨h3, h4⟩
    exact ⟨0, by rw [h3, pow_zero, mul_zero, zero_add], (starts_zero L).mpr h4⟩

omit [Fintype A] in
theorem sem_load_more (m : ℤ) (L : K → List A) :
    Sem M S k₀ a₀ l₀ v₀ (.inr Mode.load) (act (1, 0) m) L ↔
      Sem M S k₀ a₀ l₀ v₀ (.inr Mode.more) (act (0, 0) m) L := by
  have h2 : act (1, 0) m = 2 * m := by
    simp only [act, Nat.cast_one, Nat.cast_zero]
    ring
  rw [act_id, h2]
  change (∃ j : ℕ, 2 * m = 2 ^ j ∧ Starts M k₀ a₀ l₀ v₀ j L) ↔
    ∃ j : ℕ, m = 2 ^ j ∧ Starts M k₀ a₀ l₀ v₀ (j + 1) L
  constructor
  · rintro ⟨j, h3, h4⟩
    cases j with
    | zero =>
      rw [pow_zero] at h3
      omega
    | succ j =>
      rw [pow_succ] at h3
      exact ⟨j, by omega, h4⟩
  · rintro ⟨j, h3, h4⟩
    exact ⟨j + 1, by rw [h3, pow_succ, mul_comm], h4⟩

theorem step_more (m : ℤ) (L : K → List A) :
    Step (Points M S k₀ a₀ l₀ v₀) (bound A) (point (.inr Mode.more) m L)
      (point (.inr Mode.load) m (update L k₀ (a₀ :: L k₀))) := by
  refine step_put k₀ none (some a₀) (fun _ L ↦ ?_) m rfl
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  have h : update L k₀ (put none (L k₀)) = L := update_eq_self k₀ L
  rw [h]
  exact starts_succ i L

/-- From `load`, good letters lead to `done`. -/
theorem reach_load [Finite K] (hS : ∀ l ∈ S, TM2.SupportsStmt S (M l)) (hl₀ : l₀ ∈ S) (j : ℕ)
    (L : K → List A) (h : Starts M k₀ a₀ l₀ v₀ j L) :
    Reach M S k₀ a₀ l₀ v₀ (point (.inr Mode.load) (2 ^ j) L) := by
  induction j generalizing L with
  | zero =>
    have h1 := step_act (1, 1) (0, 0) ⟨Nat.one_lt_two, Nat.one_lt_two⟩ ⟨Nat.two_pos, Nat.two_pos⟩
      (sem_load_command (M := M) (S := S) (k₀ := k₀) (a₀ := a₀) (v₀ := v₀) hl₀) 0 L
    have h2 : act (1, 1) 0 = 2 ^ 0 := by simp [act]
    rw [h2, act_id] at h1
    exact Relation.ReflTransGen.head h1
      (reach_of_halts hS hl₀ _ _ v₀ L ((starts_zero L).mp h))
  | succ j ih =>
    have h1 := step_act (1, 0) (0, 0) ⟨Nat.one_lt_two, Nat.two_pos⟩ ⟨Nat.two_pos, Nat.two_pos⟩
      (sem_load_more (M := M) (S := S) (k₀ := k₀) (a₀ := a₀) (l₀ := l₀) (v₀ := v₀)) (2 ^ j) L
    have h2 : act (1, 0) (2 ^ j) = 2 ^ (j + 1) := by
      simp only [act, Nat.cast_one, Nat.cast_zero, pow_succ]
      ring
    rw [h2, act_id] at h1
    exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head (step_more (2 ^ j) L)
      (ih _ ((starts_succ j L).mp h)))

/-- **Every point of the region leads to one point.** -/
theorem reach [Finite K] (hS : ∀ l ∈ S, TM2.SupportsStmt S (M l)) (hl₀ : l₀ ∈ S)
    (y : Place M S × Multiplicative (Option K → ℤ)) (hy : y ∈ Points M S k₀ a₀ l₀ v₀) :
    Reach M S k₀ a₀ l₀ v₀ y := by
  obtain ⟨p, m, L, rfl, h⟩ := hy
  rcases p with ⟨⟨q, hq⟩, v⟩ | (_ | _ | _)
  · obtain ⟨rfl, h⟩ := h
    exact reach_of_halts hS hl₀ q hq v L h
  · obtain ⟨j, rfl, h⟩ := h
    exact reach_load hS hl₀ j L h
  · obtain ⟨j, rfl, h⟩ := h
    exact Relation.ReflTransGen.head (step_more (2 ^ j) L)
      (reach_load hS hl₀ j _ ((starts_succ j L).mp h))
  · have h0 : m = 0 := h
    rw [h0]
    exact reach_done L

/-! ## The group -/

/-- **A stack machine inside a finitely presented group.**  Take a machine with finitely many
stacks, letters and internal states, and a finite set `S` of labels that contains the first label
`l₀` and that the machine does not leave.  Let `T` be the set of the powers `2 ^ j` such that the
machine halts if it starts with `j` letters `a₀` above the stack `L₀ k₀`.  Then the group `Secret T`
lies in a finitely presented group. -/
theorem exists_overgroup_of_machine [Finite K] [Finite σ]
    (hS : ∀ l ∈ S, TM2.SupportsStmt S (M l)) (hl₀ : l₀ ∈ S) (L₀ : K → List A) (T : Set ℕ)
    (hT : ∀ t : ℕ, t ∈ T ↔ ∃ j : ℕ, t = 2 ^ j ∧ Starts M k₀ a₀ l₀ v₀ j L₀) :
    ∃ (W : Type) (_ : Group W) (_ : Group.IsFinitelyPresented W) (i : Secret T →* W),
      Function.Injective i := by
  have : Finite (Place M S) := finite_place M S
  have : Group.IsFinitelyPresented (Multiplicative (Option K → ℤ)) :=
    isFinitelyPresented_int (Option K)
  obtain ⟨l, hl, hl'⟩ := exists_letters (Points M S k₀ a₀ l₀ v₀) (bound A)
  let e₀ : Multiplicative ℤ →* Multiplicative (Option K → ℤ) :=
    AddMonoidHom.toMultiplicative (AddMonoidHom.single (fun _ : Option K ↦ ℤ) none)
  have he : ∀ n : ℤ, e₀ (Multiplicative.ofAdd n) * Multiplicative.ofAdd (pos 0 L₀) =
      Multiplicative.ofAdd (pos n L₀) := by
    intro n
    refine congrArg Multiplicative.ofAdd
      (a₁ := (Pi.single none n : Option K → ℤ) + pos 0 L₀) (funext fun j ↦ ?_)
    rw [Pi.add_apply]
    cases j with
    | none =>
      rw [Pi.single_eq_same]
      exact add_zero n
    | some k =>
      rw [Pi.single_eq_of_ne (Option.some_ne_none k), zero_add]
      rfl
  have he₀ : Function.Injective e₀ := by
    intro a b h
    have h1 : (Pi.single none (Multiplicative.toAdd a) : Option K → ℤ) none =
        (Pi.single none (Multiplicative.toAdd b) : Option K → ℤ) none :=
      congrArg (fun y ↦ (Multiplicative.toAdd y : Option K → ℤ) none) h
    rw [Pi.single_eq_same, Pi.single_eq_same] at h1
    exact Multiplicative.toAdd.injective h1
  refine exists_overgroup_of_letters (Points M S k₀ a₀ l₀ v₀) l hl
    (point (.inr Mode.done) 0 (fun _ ↦ [] : K → List A)) (point_mem_region.mpr rfl)
    (fun y hy ↦ Relation.ReflTransGen.mono (fun y z h ↦ hl' y z h) _ _ (reach hS hl₀ y hy)) T
    (.inr Mode.load) (Multiplicative.ofAdd (pos 0 L₀)) e₀ he₀ fun n ↦ ?_
  rw [he]
  refine (point_mem_region (Sem := Sem M S k₀ a₀ l₀ v₀) (p := .inr Mode.load)).trans ?_
  change (∃ j : ℕ, n = 2 ^ j ∧ Starts M k₀ a₀ l₀ v₀ j L₀) ↔ _
  constructor
  · rintro ⟨j, h1, h2⟩
    exact ⟨2 ^ j, (hT _).mpr ⟨j, rfl, h2⟩, by rw [h1, Nat.cast_pow, Nat.cast_ofNat]⟩
  · rintro ⟨t, ht, h1⟩
    obtain ⟨j, h2, h3⟩ := (hT t).mp ht
    exact ⟨j, by rw [h1, h2, Nat.cast_pow, Nat.cast_ofNat], h3⟩

end Machine

/-! ## The machine of a partial recursive function -/

section Compiler

open PartrecToTM2

theorem trNum_bit1 (n : Num) : trNum n.bit1 = Γ'.bit1 :: trNum n := by
  cases n <;> rfl

/-- The number `2 ^ j - 1` is written with `j` digits `1`. -/
theorem trNat_pow_sub_one (j : ℕ) : trNat (2 ^ j - 1) = List.replicate j Γ'.bit1 := by
  induction j with
  | zero => exact trNat_zero
  | succ j ih =>
    have h1 : 2 ^ (j + 1) - 1 = (2 ^ j - 1) + (2 ^ j - 1) + 1 := by
      have := Nat.one_le_two_pow (n := j)
      rw [pow_succ]
      omega
    have h2 : ((2 ^ (j + 1) - 1 : ℕ) : Num) = ((2 ^ j - 1 : ℕ) : Num).bit1 := by
      rw [h1, Nat.cast_add, Nat.cast_add, Nat.cast_one, Num.bit1_of_bit1]
    rw [trNat, h2, trNum_bit1, List.replicate_succ, ← ih, trNat]

/-- **Halting problems inside finitely presented groups.**  If `U` is a recursively enumerable set
of powers of two, the group `Secret U` lies in a finitely presented group. -/
theorem exists_overgroup_of_rePred {U : Set ℕ} (hU : REPred fun t ↦ t ∈ U)
    (hp : ∀ t ∈ U, ∃ j, t = 2 ^ j) :
    ∃ (W : Type) (_ : Group W) (_ : Group.IsFinitelyPresented W) (i : Secret U →* W),
      Function.Injective i := by
  -- a partial recursive function that is defined at `n` exactly if `n + 1` is in `U`
  obtain ⟨g, hg, hgU⟩ : ∃ g : ℕ →. ℕ, Partrec g ∧ ∀ n, (g n).Dom ↔ n + 1 ∈ U := by
    refine ⟨fun n ↦ (Part.assert (n + 1 ∈ U) fun _ ↦ Part.some ()).map fun _ ↦ 0,
      (Partrec.comp hU Computable.succ).map (Computable.const 0).to₂, fun n ↦ ?_⟩
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, trivial⟩⟩
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr hg)
  have hcU : ∀ n, (c.eval [n]).Dom ↔ n + 1 ∈ U := by
    intro n
    have h1 : c.eval [n] = pure <$> g n := hc ⟨[n], rfl⟩
    rw [h1]
    exact hgU n
  have hs := tr_supports c Cont'.halt
  have : Finite K' := Finite.of_injective
    (fun | K'.main => (0 : Fin 4) | K'.rev => 1 | K'.aux => 2 | K'.stack => 3) (by
      rintro (_ | _ | _ | _) (_ | _ | _ | _) h <;> first | rfl | exact absurd h (by decide))
  refine exists_overgroup_of_machine (A := Γ') (K := K') (σ := Option Γ') (M := tr)
    (S := codeSupp c Cont'.halt) (k₀ := K'.main) (a₀ := Γ'.bit1) (l₀ := trNormal c Cont'.halt)
    (v₀ := none) hs.2 hs.1 (K'.elim [Γ'.cons] [] [] []) U fun t ↦ ?_
  have key : ∀ j : ℕ, Starts (A := Γ') (K := K') (σ := Option Γ') tr K'.main Γ'.bit1
      (trNormal c Cont'.halt) none j
      (K'.elim [Γ'.cons] [] [] []) ↔ 2 ^ j ∈ U := by
    intro j
    have h1 : update (K'.elim [Γ'.cons] [] [] []) K'.main
        (List.replicate j Γ'.bit1 ++ K'.elim [Γ'.cons] [] [] [] K'.main) =
          K'.elim (trList [2 ^ j - 1]) [] [] [] := by
      rw [K'.elim_update_main, K'.elim_main, trList, trList, trNat_pow_sub_one]
    have h2 := tr_eval c [2 ^ j - 1]
    have h3 : 2 ^ j ∈ U ↔ (c.eval [2 ^ j - 1]).Dom := by
      rw [hcU, Nat.sub_add_cancel Nat.one_le_two_pow]
    have h4 : Starts (A := Γ') (K := K') (σ := Option Γ') tr K'.main Γ'.bit1
        (trNormal c Cont'.halt) none j (K'.elim [Γ'.cons] [] [] []) ↔
          (StateTransition.eval (TM2.step tr) (PartrecToTM2.init c [2 ^ j - 1])).Dom :=
      (halts_label (A := Γ') (K := K') (σ := Option Γ') (M := tr)
        (trNormal c Cont'.halt) none _).trans
          (Iff.of_eq (congrArg (fun L : K' → List Γ' ↦ (StateTransition.eval (TM2.step tr)
            ⟨some (trNormal c Cont'.halt), none, L⟩).Dom) h1))
    exact h4.trans ((Iff.of_eq (congrArg Part.Dom h2)).trans h3.symm)
  constructor
  · intro ht
    obtain ⟨j, rfl⟩ := hp t ht
    exact ⟨j, rfl, (key j).mpr ht⟩
  · rintro ⟨j, rfl, h⟩
    exact (key j).mp h

/-- The group of the halting problem lies in a finitely presented group. -/
theorem exists_overgroup_haltSet :
    ∃ (W : Type) (_ : Group W) (_ : Group.IsFinitelyPresented W)
      (i : Secret Program.haltSet →* W), Function.Injective i := by
  refine exists_overgroup_of_rePred Program.rePred_haltSet ?_
  rintro t ⟨a, _, rfl⟩
  exact ⟨_, rfl⟩

end Compiler

end StackMachine
end FiniteShadows
end ComputableFiniteQuotients
