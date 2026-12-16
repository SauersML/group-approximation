/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ContractingGroup.ManyCopies
public import ContractingGroup.Tree
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Common
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-!
# A group that contains many cheap copies of itself

The group `blockGrp A` acts on words whose letters are the pairs `(i, t)` with `i` in `Fin 5` and `t` in `A`. It is generated
by all `rt q` and `mark q`, where `q` permutes every block of five letters by its own even permutation. It contains
commuting copies of itself, one for every `t` in `A`: the copy at `t` works behind the letter `(0, t)` (`copy_mem`). Running
a generator in all copies at once takes at most nine generators (`short_run`), however large `A` is. So `SelfCopies` holds
as soon as `A` has at least `82 = 9 ^ 2 + 1` elements (`selfCopies_blockGrp`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace ContractingGroup

variable {A : Type}

/-! ### The group -/

/-- The generators that keep the blocks. -/
def blockGens (A : Type) : Set (Perm (List (Fin 5 × A))) := Set.range rt ∪ Set.range mark

/-- The group that they generate. -/
def blockGrp (A : Type) : Subgroup (Perm (List (Fin 5 × A))) := Subgroup.closure (blockGens A)

theorem rt_mem (q : A → Alt5) : rt q ∈ blockGens A := Or.inl ⟨q, rfl⟩

theorem mark_mem (q : A → Alt5) : mark q ∈ blockGens A := Or.inr ⟨q, rfl⟩

/-! ### The generators as elements of the group -/

/-- `rt`, with values in the group. -/
def rtG : (A → Alt5) →* blockGrp A := rt.codRestrict (blockGrp A) fun q => Subgroup.subset_closure (rt_mem q)

/-- `mark`, with values in the group. -/
def markG : (A → Alt5) →* blockGrp A := mark.codRestrict (blockGrp A) fun q => Subgroup.subset_closure (mark_mem q)

/-- All generators of the group, in one family. -/
def gen (A : Type) : (A → Alt5) ⊕ (A → Alt5) → blockGrp A := Sum.elim rtG markG

theorem gen_mem : ∀ i, (gen A i : Perm (List (Fin 5 × A))) ∈ blockGens A
  | Sum.inl q => rt_mem q
  | Sum.inr q => mark_mem q

theorem closure_gen : Subgroup.closure (Set.range (gen A)) = ⊤ := by
  have h : Set.range (gen A) = ((↑) : blockGrp A → Perm (List (Fin 5 × A))) ⁻¹' blockGens A := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact gen_mem i
    · rintro g (⟨q, hq⟩ | ⟨q, hq⟩)
      · exact ⟨Sum.inl q, Subtype.ext hq⟩
      · exact ⟨Sum.inr q, Subtype.ext hq⟩
  rw [h]
  exact Subgroup.closure_closure_coe_preimage (k := blockGens A)

/-! ### The group contains its copies -/

theorem comm_mem {g h : Perm (List (Fin 5 × A))} (hg : g ∈ blockGrp A) (hh : h ∈ blockGrp A) : comm g h ∈ blockGrp A :=
  mul_mem (mul_mem (mul_mem hg hh) (inv_mem hg)) (inv_mem hh)

theorem conj_mem (q : A → Alt5) {g : Perm (List (Fin 5 × A))} (hg : g ∈ blockGrp A) : rt q * g * (rt q)⁻¹ ∈ blockGrp A :=
  mul_mem (mul_mem (rtG q).2 hg) (inv_mem (rtG q).2)

theorem every_rt_mem (q : A → Alt5) : every (rt q) ∈ blockGrp A := by
  obtain ⟨a, b, h⟩ := exists_comm q
  rw [← h, every_rt]
  exact comm_mem (conj_mem _ (markG a).2) (conj_mem _ (markG b).2)

theorem every_mark_mem (q : A → Alt5) : every (mark q) ∈ blockGrp A := by
  obtain ⟨a, b, h⟩ := exists_comm q
  rw [← h, every_mark]
  exact comm_mem (markG a).2 (conj_mem _ (markG b).2)

theorem copy_mem [DecidableEq A] (t : A) {g : Perm (List (Fin 5 × A))} (hg : g ∈ blockGrp A) : copy t g ∈ blockGrp A := by
  have h : blockGrp A ≤ (blockGrp A).comap (copy t) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · show copy t (rt q) ∈ blockGrp A
      obtain ⟨a, b, hab⟩ := exists_comm q
      rw [← hab, map_comm, copy_comm]
      exact comm_mem (every_rt_mem a) (conj_mem _ (every_rt_mem b))
    · show copy t (mark q) ∈ blockGrp A
      obtain ⟨a, b, hab⟩ := exists_comm q
      rw [← hab, map_comm, copy_comm]
      exact comm_mem (every_mark_mem a) (conj_mem _ (every_mark_mem b))
  exact h hg

/-- The work of `k t` behind the letter `(0, t)`, for all `t` at once. -/
def runFun : (A → blockGrp A) →* Perm (List (Fin 5 × A)) :=
  spread.comp (MonoidHom.mk'
    (fun (k : A → blockGrp A) (x : Fin 5 × A) => if x.1 = 0 then (k x.2 : Perm (List (Fin 5 × A))) else 1) (by
      intro k l
      funext x
      show (if x.1 = 0 then (k x.2 : Perm (List (Fin 5 × A))) * (l x.2 : Perm (List (Fin 5 × A))) else 1)
        = (if x.1 = 0 then (k x.2 : Perm (List (Fin 5 × A))) else 1)
          * (if x.1 = 0 then (l x.2 : Perm (List (Fin 5 × A))) else 1)
      by_cases h : x.1 = 0
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, mul_one]))

theorem runFun_single [DecidableEq A] (t : A) (g : blockGrp A) :
    runFun (Pi.mulSingle (M := fun _ : A => blockGrp A) t g) = copy t (g : Perm (List (Fin 5 × A))) := by
  refine congrArg (⇑spread) (funext ?_)
  rintro ⟨i, s⟩
  show (if i = 0 then ((Pi.mulSingle (M := fun _ : A => blockGrp A) t g s : blockGrp A) : Perm (List (Fin 5 × A))) else 1)
    = Pi.mulSingle (M := fun _ : Fin 5 × A => Perm (List (Fin 5 × A))) (0, t) (g : Perm (List (Fin 5 × A))) (i, s)
  by_cases hi : i = 0
  · subst hi
    by_cases hs : s = t
    · subst hs
      rw [ite_eq_left rfl, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [ite_eq_left rfl, Pi.mulSingle_eq_of_ne hs, Pi.mulSingle_eq_of_ne fun h' => hs (Prod.mk.inj h').2]
      rfl
  · rw [ite_eq_right hi, Pi.mulSingle_eq_of_ne fun h' => hi (Prod.mk.inj h').1]

theorem runFun_mem [Finite A] [DecidableEq A] (k : A → blockGrp A) : runFun k ∈ blockGrp A := by
  have h : k ∈ (blockGrp A).comap runFun := by
    refine Subgroup.pi_mem_of_mulSingle_mem k fun t => ?_
    show runFun (Pi.mulSingle (M := fun _ : A => blockGrp A) t (k t)) ∈ blockGrp A
    rw [runFun_single]
    exact copy_mem t (k t).2
  exact h

/-- The group acts on all places at once. -/
def run [Finite A] [DecidableEq A] : (A → blockGrp A) →* blockGrp A := runFun.codRestrict (blockGrp A) runFun_mem

/-! ### Nine generators do the work of one generator at all places -/

/-- Nine generators in a row. -/
def nine (r s a b : A → Alt5) : blockGrp A :=
  rtG r * markG a * rtG (r⁻¹ * s) * markG b * rtG (s⁻¹ * r) * markG a⁻¹ * rtG (r⁻¹ * s) * markG b⁻¹ * rtG s⁻¹

theorem short_nine (r s a b : A → Alt5) : Short (gen A) 9 (nine r s a b) := by
  have h1 : ∀ q : A → Alt5, Short (gen A) 1 (rtG q) := fun q => short_gen (s := gen A) (Sum.inl q)
  have h2 : ∀ q : A → Alt5, Short (gen A) 1 (markG q) := fun q => short_gen (s := gen A) (Sum.inr q)
  exact ((((((((h1 _).mul (h2 _)).mul (h1 _)).mul (h2 _)).mul (h1 _)).mul (h2 _)).mul (h1 _)).mul (h2 _)).mul (h1 _)

/-- They are a commutator of two conjugates of marked copies. -/
theorem nine_eq (r s a b : A → Alt5) : (nine r s a b : Perm (List (Fin 5 × A)))
    = comm (rt r * mark a * (rt r)⁻¹) (rt s * mark b * (rt s)⁻¹) := by
  show rt r * mark a * rt (r⁻¹ * s) * mark b * rt (s⁻¹ * r) * mark a⁻¹ * rt (r⁻¹ * s) * mark b⁻¹ * rt s⁻¹ = _
  simp only [comm, map_mul, map_inv]
  group

theorem short_run [Finite A] [DecidableEq A] : ∀ i, Short (gen A) 9 (run fun _ => gen A i)
  | Sum.inl q => by
    obtain ⟨a, b, h⟩ := exists_comm q
    have h1 : (run fun _ => gen A (Sum.inl q)) = nine (fun _ => turnTwo) (fun _ => turnThree) a b := by
      refine Subtype.ext ?_
      rw [nine_eq]
      show every (rt q) = _
      rw [← h, every_rt]
    rw [h1]
    exact short_nine _ _ _ _
  | Sum.inr q => by
    obtain ⟨a, b, h⟩ := exists_comm q
    have h1 : (run fun _ => gen A (Sum.inr q)) = nine 1 (fun _ => turn) a b := by
      refine Subtype.ext ?_
      rw [nine_eq]
      show every (mark q) = _
      rw [← h, every_mark, map_one, inv_one, one_mul, mul_one]
    rw [h1]
    exact short_nine _ _ _ _

/-- **The group contains enough commuting copies of itself.** -/
theorem selfCopies_blockGrp [Fintype A] [DecidableEq A] (hA : 82 ≤ Fintype.card A) : SelfCopies (gen A) run 9 where
  not_comm := by
    have : Nonempty A := Fintype.card_pos_iff.1 (lt_of_lt_of_le (by norm_num) hA)
    obtain ⟨t⟩ := ‹Nonempty A›
    obtain ⟨a, b, hab⟩ := exists_comm fun _ : A => turnTwo
    refine ⟨rtG a, rtG b, fun h => ?_⟩
    have h1 : rt a * rt b = rt b * rt a := congrArg Subtype.val h
    have h2 : rt (fun _ : A => turnTwo) = 1 := by
      rw [← hab, map_comm, comm, h1]
      group
    have h3 : ((turnTwo : Perm (Fin 5)) 1, t) :: ([] : List (Fin 5 × A)) = (1, t) :: [] :=
      congrArg (fun g : Perm (List (Fin 5 × A)) => g [(1, t)]) h2
    have h4 : (turnTwo : Perm (Fin 5)) 1 = 1 := congrArg Prod.fst (List.cons.inj h3).1
    exact absurd h4 (by decide +kernel)
  isOfFinOrder
    | Sum.inl q => rtG.isOfFinOrder (isOfFinOrder_of_finite q)
    | Sum.inr q => markG.isOfFinOrder (isOfFinOrder_of_finite q)
  generate := closure_gen
  injective := by
    intro t g h hgh
    have h1 : copy t (g : Perm (List (Fin 5 × A))) = copy t (h : Perm (List (Fin 5 × A))) := by
      rw [← runFun_single, ← runFun_single]
      exact congrArg Subtype.val hgh
    have h2 : ∀ (k : Perm (List (Fin 5 × A))) (w : List (Fin 5 × A)), copy t k ((0, t) :: w) = (0, t) :: k w := by
      intro k w
      rw [copy_apply, spread_cons, Pi.mulSingle_eq_same]
    refine Subtype.ext (Equiv.ext fun w => ?_)
    have h3 := h2 g w
    rw [h1, h2] at h3
    exact (List.cons.inj h3).2.symm
  short := short_run
  one_le := by norm_num
  many := lt_of_lt_of_le (by norm_num) hA

end ContractingGroup
