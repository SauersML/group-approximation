/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ContractingConjugacyProblem.Counter
public import ContractingConjugacyProblem.Words
import Mathlib.Computability.Reduce
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Common

/-!
# The contracting group of a function on residues

Let `u` be a function on the residues modulo `P > 1` with `u r * r = 0` for all `r`. There is a contracting group with
generators `q`, `x` and lamps such that `q x ^ n b` and `q x ^ n b'` are conjugate in the group if and only if `next u` halts
at `n` (`exists_group`). If the conjugacy problem is solvable, then it is also solvable for the pairs `q x ^ n b`,
`q x ^ n b'` (`computablePred_powers`), since the words for these elements can be computed from `n`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace ContractingConjugacyProblem

section Word

variable {P : ℕ} [NeZero P]

/-- The element `q x ^ n` as an automorphism of the tree of the letters. -/
noncomputable def wordTree (u : ZMod P → ℕ) (n : ℕ) : TreeAut (Letter P u) :=
  treeGate (qPerm : Perm (Letter P u)) qOut * treeGate (xPerm : Perm (Letter P u)) xOut ^ n

theorem wordTree_val (u : ZMod P → ℕ) (n : ℕ) : (wordTree u n).1 = word u n :=
  (Subgroup.coe_mul _ _ _).trans (congrArg (fun y => qGate u * y) (Subgroup.coe_pow _ _ _))

theorem lift_wordTree (u : ZMod P → ℕ) (F B : Type) [Group B] [MulAction B F] (n : ℕ) :
    lift F (wordTree u n) = ev u F (.q : Gen B) * ev u F (.x : Gen B) ^ n :=
  (map_mul (lift F) (treeGate (qPerm : Perm (Letter P u)) qOut) (treeGate (xPerm : Perm (Letter P u)) xOut ^ n)).trans
    (congrArg (fun y => lift F (treeGate (qPerm : Perm (Letter P u)) qOut) * y)
      (map_pow (lift F) (treeGate (xPerm : Perm (Letter P u)) xOut) n))

end Word

/-- **The contracting group of `u`.** The elements `q x ^ n b` and `q x ^ n b'` are conjugate in it if and only if the
function `next u` halts at `n`. The section of a generator at a letter is a generator. -/
theorem exists_group {P : ℕ} (hP : 1 < P) (u : ZMod P → ℕ) (hu : ∀ r : ZMod P, ((u r : ℕ) : ZMod P) * r = 0) :
    ∃ (X : Type) (_ : Finite X) (k : ℕ) (s : Fin k → Perm (List X)) (q x b b' : Fin k),
      (∀ i y, ∃ j, IsSection (s i) [y] (s j)) ∧ IsContracting (Subgroup.closure (Set.range s)) ∧ ∀ n : ℕ,
        (∃ h ∈ Subgroup.closure (Set.range s), h * (s q * s x ^ n * s b) * h⁻¹ = s q * s x ^ n * s b') ↔
          HaltsAt u n := by
  haveI : NeZero P := ⟨by omega⟩
  haveI : Fact (1 < P) := ⟨hP⟩
  obtain ⟨a, b, hab⟩ := exists_alt5_pair
  obtain ⟨k, s, _, hs⟩ := (finite_gensSet (B := Alt5) (u := u) (F := Fin 5)).fin_param
  have hsome : ∀ g : Gen Alt5, ∃ i, s i = ev u (Fin 5) g := fun g => by
    have h : ev u (Fin 5) g ∈ Set.range s := by
      rw [hs]
      exact ev_mem g
    exact Set.mem_range.1 h
  obtain ⟨iq, hq⟩ := hsome .q
  obtain ⟨ix, hx⟩ := hsome .x
  obtain ⟨ib, hb⟩ := hsome (.b b)
  obtain ⟨ib', hb'⟩ := hsome (.b (a * b * a⁻¹))
  refine ⟨Letter P u × Fin 5, inferInstance, k, s, iq, ix, ib, ib', fun i y => ?_, ?_, fun n => ?_⟩
  · have h1 : s i ∈ gensSet Alt5 u (Fin 5) := by
      rw [← hs]
      exact Set.mem_range_self i
    obtain ⟨g, hg⟩ := Set.mem_range.1 h1
    have hg' : s i = ev u (Fin 5) g := hg.symm
    obtain ⟨h, hh, h2⟩ := ev_letter g y
    rw [← hs] at hh
    obtain ⟨j, rfl⟩ := Set.mem_range.1 hh
    exact ⟨j, by rwa [hg']⟩
  · rw [hs]
    exact isContracting_gens
  · rw [hs, hq, hx, hb, hb']
    have hqH : ev u (Fin 5) (.q : Gen Alt5) ∈ Subgroup.closure (gensSet Alt5 u (Fin 5)) :=
      Subgroup.subset_closure (ev_mem _)
    have hxH : ev u (Fin 5) (.x : Gen Alt5) ∈ Subgroup.closure (gensSet Alt5 u (Fin 5)) :=
      Subgroup.subset_closure (ev_mem _)
    have hg := lift_wordTree u (Fin 5) Alt5 n
    have hgH : lift (Fin 5) (wordTree u n) ∈ Subgroup.closure (gensSet Alt5 u (Fin 5)) := by
      rw [hg]
      exact Subgroup.mul_mem _ hqH (Subgroup.pow_mem _ hxH _)
    have h1 := isConj_iff_exists_period (F := Fin 5) (B := Alt5) alt5_faithful 0 exists_comm_alt5
      (closure_gens_le (B := Alt5) (u := u) (F := Fin 5)) hgH
      (fun b => Subgroup.subset_closure (ev_mem (.b b))) a b hab
    rw [hg, wordTree_val] at h1
    exact h1.trans (fixes_iff_halts hu n)

/-! ### Computable words -/

theorem primrec_repeat {α : Type} [Primcodable α] (a : α) : Primrec fun n : ℕ => (List.range n).map fun _ => a :=
  Primrec.list_map Primrec.list_range (Primrec.const a).to₂

theorem prod_map_const {G A : Type} [Group G] (f : A → G) (a : A) :
    ∀ n : ℕ, (((List.range n).map fun _ => a).map f).prod = f a ^ n
  | 0 => by rw [List.range_zero, List.map_nil, List.map_nil, List.prod_nil, pow_zero]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, List.prod_append, prod_map_const f a n, List.map_cons,
      List.map_nil, List.map_cons, List.map_nil, List.prod_singleton, pow_succ]

/-- An algorithm for the conjugacy problem also decides from `n` whether `q x ^ n b` and `q x ^ n b'` are conjugate. -/
theorem computablePred_powers {X : Type} {k : ℕ} (s : Fin k → Perm (List X)) (q x b b' : Fin k)
    (hs : ComputablePred (ConjugateWords s)) : ComputablePred fun n : ℕ => ∃ h ∈ Subgroup.closure (Set.range s),
      h * (s q * s x ^ n * s b) * h⁻¹ = s q * s x ^ n * s b' := by
  have hw : ∀ d : Fin k, Primrec fun n : ℕ =>
      (q, true) :: ((List.range n).map (fun _ => (x, true)) ++ [(d, true)]) := fun d =>
    Primrec.list_cons.comp (Primrec.const (q, true))
      (Primrec.list_append.comp (primrec_repeat (x, true)) (Primrec.const [(d, true)]))
  have hvalue : ∀ (d : Fin k) (n : ℕ),
      wordValue s ((q, true) :: ((List.range n).map (fun _ => (x, true)) ++ [(d, true)])) = s q * s x ^ n * s d := by
    intro d n
    rw [wordValue, List.map_cons, List.prod_cons, List.map_append, List.prod_append, prod_map_const, List.map_cons,
      List.map_nil, List.prod_singleton]
    exact (mul_assoc (s q) (s x ^ n) (s d)).symm
  refine ComputablePred.computable_of_manyOneReducible (q := ConjugateWords s)
    ⟨_, ((hw b).pair (hw b')).to_comp, fun n => ?_⟩ hs
  show (∃ h ∈ Subgroup.closure (Set.range s), h * (s q * s x ^ n * s b) * h⁻¹ = s q * s x ^ n * s b') ↔
    ∃ h ∈ Subgroup.closure (Set.range s),
      h * wordValue s ((q, true) :: ((List.range n).map (fun _ => (x, true)) ++ [(b, true)])) * h⁻¹ =
        wordValue s ((q, true) :: ((List.range n).map (fun _ => (x, true)) ++ [(b', true)]))
  rw [hvalue b, hvalue b']

end ContractingConjugacyProblem
