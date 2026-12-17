import GroupApproximation.Contracting.ConjugacyStatement
import GroupApproximation.Contracting.Primes
import GroupApproximation.Contracting.Words
import Mathlib.Data.Set.Finite.Lemmas

/-!
# The contracting group of a machine

For every deterministic Minsky machine there is a contracting group with two generators `q`, `x` and lamps, such that
the words `q x ^ n b` and `q x ^ n b'` are conjugate in the group if and only if the machine stops from the
configuration with the code `n` (`exists_group`). So if no algorithm decides from which start configurations the machine
stops, the conjugacy problem of the group is unsolvable (`exists_of_undecidable_machine`).
-/

set_option autoImplicit false

open Equiv

namespace ContractingGroup

namespace Conjugacy

open GroupApproximation.Full.Kharlampovich

/-! ### Computable words -/

theorem primrec_const_pow (a : ℕ) : Primrec fun n : ℕ => a ^ n :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp Primrec.snd (Primrec.const a) :
    Primrec fun q : ℕ × ℕ => q.2 * a).to₂).of_eq fun n => by
      induction n with
      | zero => rfl
      | succ n ih => exact (congrArg (fun y => y * a) ih).trans (pow_succ a n).symm

theorem primrec_repeat {α : Type} [Primcodable α] (a : α) : Primrec fun n : ℕ => (List.range n).map fun _ => a :=
  Primrec.list_map Primrec.list_range (Primrec.const a).to₂

theorem prod_map_const {G A : Type} [Group G] (f : A → G) (a : A) :
    ∀ n : ℕ, (((List.range n).map fun _ => a).map f).prod = f a ^ n
  | 0 => by rw [List.range_zero, List.map_nil, List.map_nil, List.prod_nil, pow_zero]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, List.prod_append, prod_map_const f a n, List.map_cons,
      List.map_nil, List.map_cons, List.map_nil, List.prod_singleton, pow_succ]

/-- The code of a start configuration is `C * D ^ a * E ^ b`. -/
theorem code_init {K N : ℕ} (p : Fin (N + 1) ⊕ Fin K → ℕ) (s : Fin (N + 1)) : ∃ C D E : ℕ, ∀ a b : ℕ,
    code p ⟨s, Minsky.initGlasses K a b⟩ = C * (D ^ a * E ^ b) := by
  refine ⟨p (.inl s), ∏ k : Fin K, (if k.val = 0 then p (.inr k) else 1),
    ∏ k : Fin K, (if k.val = 0 then 1 else if k.val = 1 then p (.inr k) else 1), fun a b => ?_⟩
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine congrArg (fun m => p (.inl s) * m) (Finset.prod_congr rfl fun k _ => ?_)
  show p (.inr k) ^ (if k.val = 0 then a else if k.val = 1 then b else 0) = _
  by_cases h0 : k.val = 0
  · rw [if_pos h0, if_pos h0, if_pos h0, one_pow, mul_one]
  · by_cases h1 : k.val = 1
    · rw [if_neg h0, if_neg h0, if_neg h0, if_pos h1, if_pos h1, one_pow, one_mul]
    · rw [if_neg h0, if_neg h0, if_neg h0, if_neg h1, if_neg h1, one_pow, one_pow, one_mul, pow_zero]

/-! ### The group of the lamps -/

theorem alt5_faithful (b b' : Alt5) (h : ∀ f : Fin 5, b • f = b' • f) : b = b' :=
  Subtype.ext (Equiv.ext fun f => h f)

theorem exists_alt5_pair : ∃ a b : Alt5, b ≠ a * b * a⁻¹ :=
  ⟨turnTwo, turn, fun h => by
    have h0 := congrArg (fun y : Alt5 => (y : Perm (Fin 5))) h
    have h1 : (turn : Perm (Fin 5)) = (turnTwo : Perm (Fin 5)) * (turn : Perm (Fin 5)) * (turnTwo : Perm (Fin 5))⁻¹ :=
      h0
    exact absurd h1 (by decide +kernel)⟩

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

/-- For every deterministic Minsky machine there are a contracting group and a map from numbers to pairs of words, so
that the words for the code of a configuration are conjugate if and only if the machine takes the configuration to the
stop configuration. -/
theorem exists_group {K N : ℕ} (M : Minsky.Machine K N) (hM : M.Deterministic) :
    ∃ (p : Fin (N + 1) ⊕ Fin K → ℕ) (X : Type) (_ : Finite X) (k : ℕ) (s : Fin k → Perm (List X)) (q x b b' : Fin k),
      (∀ i y, ∃ j, IsSection (s i) [y] (s j)) ∧ IsContracting (Subgroup.closure (Set.range s)) ∧ ∀ c : Minsky.Cfg K N,
        (∃ h ∈ Subgroup.closure (Set.range s), h * (s q * s x ^ code p c * s b) * h⁻¹ = s q * s x ^ code p c * s b') ↔
          M.Reaches c (Minsky.stopCfg K N) := by
  obtain ⟨p, hinj, hp⟩ := exists_primes (Fin (N + 1) ⊕ Fin K)
  haveI : NeZero (modulus p) := ⟨(modulus_pos hp).ne'⟩
  haveI : Fact (1 < modulus p) := ⟨one_lt_modulus hp⟩
  obtain ⟨a, b, hab⟩ := exists_alt5_pair
  obtain ⟨k, s, _, hs⟩ := (finite_gensSet (B := Alt5) (u := rate M p) (F := Fin 5)).fin_param
  have hsome : ∀ g : Gen Alt5, ∃ i, s i = ev (rate M p) (Fin 5) g := fun g => by
    have h : ev (rate M p) (Fin 5) g ∈ Set.range s := by
      rw [hs]
      exact ev_mem g
    exact h
  obtain ⟨iq, hq⟩ := hsome .q
  obtain ⟨ix, hx⟩ := hsome .x
  obtain ⟨ib, hb⟩ := hsome (.b b)
  obtain ⟨ib', hb'⟩ := hsome (.b (a * b * a⁻¹))
  refine ⟨p, Letter (modulus p) (rate M p) × Fin 5, inferInstance, k, s, iq, ix, ib, ib', fun i y => ?_, ?_,
    fun c => ?_⟩
  · have h1 : s i ∈ gensSet Alt5 (rate M p) (Fin 5) := by
      rw [← hs]
      exact Set.mem_range_self i
    obtain ⟨g, hg⟩ := h1
    have hg' : s i = ev (rate M p) (Fin 5) g := hg.symm
    obtain ⟨h, hh, h2⟩ := ev_letter g y
    rw [← hs] at hh
    obtain ⟨j, rfl⟩ := hh
    exact ⟨j, by rwa [hg']⟩
  · rw [hs]
    exact isContracting_gens
  · rw [hs, hq, hx, hb, hb']
    have hqH : ev (rate M p) (Fin 5) (.q : Gen Alt5) ∈ Subgroup.closure (gensSet Alt5 (rate M p) (Fin 5)) :=
      Subgroup.subset_closure (ev_mem _)
    have hxH : ev (rate M p) (Fin 5) (.x : Gen Alt5) ∈ Subgroup.closure (gensSet Alt5 (rate M p) (Fin 5)) :=
      Subgroup.subset_closure (ev_mem _)
    have hg := lift_wordTree (rate M p) (Fin 5) Alt5 (code p c)
    have hgH : lift (Fin 5) (wordTree (rate M p) (code p c)) ∈
        Subgroup.closure (gensSet Alt5 (rate M p) (Fin 5)) := by
      rw [hg]
      exact Subgroup.mul_mem _ hqH (Subgroup.pow_mem _ hxH _)
    have h1 := isConj_iff_exists_period (F := Fin 5) (B := Alt5) alt5_faithful 0 exists_comm_alt5
      (closure_gens_le (B := Alt5) (u := rate M p) (F := Fin 5)) hgH
      (fun b => Subgroup.subset_closure (ev_mem (.b b))) a b hab
    rw [hg, wordTree_val] at h1
    exact h1.trans ((fixes_iff_halts (rate_mul_self hinj hp) (code p c)).trans (haltsAt_code_iff hinj hp hM c))

/-- If no algorithm decides whether the machine stops, for all contents of the first two glasses at the start, then
there is a contracting group with unsolvable conjugacy problem. -/
theorem exists_of_undecidable_machine {K N : ℕ} (M : Minsky.Machine K N) (hM : M.Deterministic) (st : Fin (N + 1))
    (hund : ¬ComputablePred fun z : ℕ × ℕ => M.Reaches ⟨st, Minsky.initGlasses K z.1 z.2⟩ (Minsky.stopCfg K N)) :
    ExistsContractingAutomatonGroupWithUnsolvableConjugacyProblem := by
  obtain ⟨p, X, hX, k, s, q, x, b, b', hsec, hs, hconj⟩ := exists_group M hM
  obtain ⟨C, D, E, hcode⟩ := code_init p st
  refine ⟨X, hX, k, s, hsec, hs, fun m t ht hcomp0 => hund ?_⟩
  have hcomp : ComputablePred (ConjugateWords s) := computablePred_of_closure_eq s t ht hcomp0
  have hn : Primrec fun z : ℕ × ℕ => C * (D ^ z.1 * E ^ z.2) :=
    Primrec.nat_mul.comp (Primrec.const C) (Primrec.nat_mul.comp ((primrec_const_pow D).comp Primrec.fst)
      ((primrec_const_pow E).comp Primrec.snd))
  have hw : ∀ d : Fin k, Primrec fun z : ℕ × ℕ =>
      (q, true) :: ((List.range (C * (D ^ z.1 * E ^ z.2))).map (fun _ => (x, true)) ++ [(d, true)]) := fun d =>
    Primrec.list_cons.comp (Primrec.const (q, true))
      (Primrec.list_append.comp ((primrec_repeat (x, true)).comp hn) (Primrec.const [(d, true)]))
  have hvalue : ∀ (d : Fin k) (n : ℕ),
      wordValue s ((q, true) :: ((List.range n).map (fun _ => (x, true)) ++ [(d, true)])) = s q * s x ^ n * s d := by
    intro d n
    rw [wordValue, List.map_cons, List.prod_cons, List.map_append, List.prod_append, prod_map_const, List.map_cons,
      List.map_nil, List.prod_singleton]
    exact (mul_assoc (s q) (s x ^ n) (s d)).symm
  refine ComputablePred.computable_of_manyOneReducible (q := ConjugateWords s)
    ⟨_, ((hw b).pair (hw b')).to_comp, fun z => ?_⟩ hcomp
  have h1 := (hconj ⟨st, Minsky.initGlasses K z.1 z.2⟩).symm
  rw [hcode, ← hvalue b, ← hvalue b'] at h1
  exact h1

end Conjugacy

end ContractingGroup
