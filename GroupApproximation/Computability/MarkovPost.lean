import GroupApproximation.Computability.FiniteMachineWordProblem
import GroupApproximation.Computability.UniversalMachineUndecidable
import GroupApproximation.Computability.TrNatRecurrence

/-!
# Markov--Post, with no literature input

There is a finitely presented monoid whose word problem is undecidable.

The input of the word problem is a word.  So the statement is: there are a finite
alphabet `Fin k`, a finite list `R` of rules and a fixed word `v` such that no
algorithm decides which words `w` are equal to `v` in the monoid of `R`.

Until 2026-12-16 this file stated only that some *sequence* `g` of words has
`mk R (g m) = mk R v` not computable in `m`.  Nothing there asked for `g` to be
computable, so that statement was true for a trivial reason.  The sequence of the
proof is computable, and this is now proved (`computable_startWord`) and used.

Every piece has been assembled elsewhere in this development; this file is the
composition.

* `UniversalMachineUndecidable` gives a Post--Turing machine whose halting on a
  computable family of inputs is undecidable.
* `FiniteMachineWordProblem` turns such a machine into a finite presentation
  with undecidable word problem --- *provided* the states it visits lie in a
  finite set closed under the transition function.
* That last condition is Mathlib's own `TM0.Supports`, and Mathlib proves it
  along the whole translation chain: `PartrecToTM2.tr_supports` on the finite
  set `codeSupp c k`, then `TM2to1.tr_supports`, then `TM1to0.tr_supports`,
  whose conclusion is `TM0.Supports (tr M) ↑(trStmts M S)` --- a `Finset`.
* `TrNatRecurrence` says that the digits of the input are computable.  The word
  for the input `m` is a fixed beginning, the digits of `m`, and a fixed end.

`TM0.Supports M S` unfolds to `default ∈ S` together with closure of `S` under
transitions, which is exactly the hypothesis `not_computablePred_wordProblem_of_finite`
asks for.  So the finiteness that looked like the remaining obstacle was already
in Mathlib, one namespace away from the theorems that produce the machine.

## Noncomputability

The construction is noncomputable, for one reason that does not affect the
statement: the TM0 state type is `Option (TM1.Stmt Γ Λ σ) × σ`, and `TM1.Stmt`
contains function types, so it has no decidable equality.  `restrict` needs to
decide membership in a `Finset` of states, and here that decision is classical.
The monoid is still presented by a finite list of rules --- which is all
"finitely presented" means --- and the undecidability is of its word problem,
not of finding its presentation.
-/

-- Mathlib derives `DecidableEq` and `Inhabited` for the four-stack index type but
-- not `Fintype`, and the tape alphabet's finiteness needs it.
deriving instance Fintype for Turing.PartrecToTM2.K'

namespace GroupApproximation
namespace StringRewriting

/-! ## Other names for the letters -/

section Relabel

variable {α β : Type*}

/-- The same rules, with other names for the letters. -/
def RewriteSystem.relabel (f : α → β) (R : RewriteSystem α) : RewriteSystem β :=
  ⟨R.rules.map fun p => (p.1.map f, p.2.map f)⟩

/-- A derivation stays one when the letters get other names. -/
theorem Derives.relabel (f : α → β) {R : RewriteSystem α} {a b : List α}
    (h : Derives R a b) : Derives (R.relabel f) (a.map f) (b.map f) := by
  induction h with
  | rel x y hxy =>
    cases hxy with
    | intro u v l r hr =>
      simp only [List.map_append]
      exact Relation.EqvGen.rel _ _
        (Step.intro _ _ _ _ (List.mem_map.mpr ⟨(l, r), hr, rfl⟩))
  | refl x => exact Derives.refl _
  | symm x y _ ih => exact Derives.symm ih
  | trans x y z _ _ h1 h2 => exact Derives.trans h1 h2

/-- With a bijection of the alphabets the word problem stays the same. -/
theorem mk_relabel_eq_iff (e : α ≃ β) (R : RewriteSystem α) (a b : List α) :
    mk (R.relabel e) (a.map e) = mk (R.relabel e) (b.map e) ↔ mk R a = mk R b := by
  rw [mk_eq_mk_iff, mk_eq_mk_iff]
  refine ⟨fun h => ?_, fun h => Derives.relabel e h⟩
  have h' := Derives.relabel e.symm h
  have hR : (R.relabel e).relabel e.symm = R := by
    cases R
    simp [RewriteSystem.relabel, Function.comp_def]
  rw [hR] at h'
  simpa using h'

end Relabel

namespace PostMachine

open Turing Turing.PartrecToTM2

/-! ## The alphabet is finite -/

instance finite_hState {Λ : Type} [Finite Λ] : Finite (HState Λ) :=
  Finite.of_injective
    (fun q : HState Λ => (match q with
      | .run q => some (some q)
      | .cleanup => some none
      | .done => none : Option (Option Λ)))
    (by intro a b h; cases a <;> cases b <;> simp_all)

instance finite_letter {Γ Λ : Type} [Finite Γ] [Finite Λ] : Finite (Letter Γ Λ) :=
  Finite.of_injective
    (fun x : Letter Γ Λ => (match x with
      | .tape a => some (some (Sum.inl a))
      | .state q => some (some (Sum.inr q))
      | .endL => some none
      | .endR => none : Option (Option (Γ ⊕ Λ))))
    (by intro a b h; cases a <;> cases b <;> simp_all)

/-! ## The word of the input is computable -/

/-- The digits of `m`, each replaced by an entry of a fixed table, are computable. -/
theorem computable_map_trNat_table {β : Type} [Primcodable β] (g : Γ' → β) :
    Computable fun m : ℕ => (trNat m).map g := by
  have h := Computability.computable_map_trNat fun a => Encodable.encode (g a)
  have hdec : Primrec fun l : List ℕ =>
      l.map fun k => (Encodable.decode (α := β) k).getD (g Γ'.cons) :=
    Primrec.list_map Primrec.id
      (Primrec.option_getD.comp (Primrec.decode.comp Primrec.snd)
        (Primrec.const (g Γ'.cons))).to₂
  refine (hdec.to_comp.comp h).of_eq fun m => ?_
  simp [Function.comp_def]

/-- The first tape of the machine: a fixed symbol, then the digits of the input. -/
theorem trInit_trList_singleton (m : ℕ) :
    TM2to1.trInit K'.main (trList [m]) =
      ((true, Function.update (fun _ => none) K'.main (some Γ'.cons)) ::
        (trNat m).reverse.map fun a =>
          (false, Function.update (fun _ => none) K'.main (some a)) :
        List (TM2to1.Γ' K' fun _ : K' => Γ')) := by
  simp [TM2to1.trInit, trList, List.reverse_append]

/-- **The word of the input is computable.**  For the input `m` the word of the first
configuration is a fixed beginning, the digits of `m`, and a fixed end.  Here `e` reads
the letters in any type `β` whose elements an algorithm can handle, such as `Fin k`. -/
theorem computable_startWord {Λ β : Type} [Inhabited Λ] [Primcodable β]
    (S : Finset Λ) (hdef : (default : Λ) ∈ S)
    (e : Letter (TM2to1.Γ' K' fun _ : K' => Γ') (HState {q // q ∈ S}) → β) :
    Computable fun m : ℕ =>
      (encode (liftCfg
        (restrictedInput S hdef (TM2to1.trInit K'.main (trList [m]))))).map e := by
  have hdigits := computable_map_trNat_table fun a =>
    e (Letter.tape (false, Function.update (fun _ => none) K'.main (some a)))
  have hword := Computable.list_cons.comp (Computable.const (e Letter.endL))
    (Computable.list_cons.comp
      (Computable.const (e (Letter.state (HState.run ⟨default, hdef⟩))))
      (Computable.list_cons.comp
        (Computable.const
          (e (Letter.tape (true, Function.update (fun _ => none) K'.main (some Γ'.cons)))))
        (Computable.list_append.comp (Computable.list_reverse.comp hdigits)
          (Computable.const [e Letter.endR]))))
  refine hword.of_eq fun m => ?_
  rw [trInit_trList_singleton]
  simp [restrictedInput, liftCfg, pre, post, Function.comp_def]

/-- **Markov--Post.**  There are a finite alphabet, a finite list of rules over it and a
fixed word `v` such that no algorithm decides which words are equal to `v` in the
monoid of the rules.

Unconditional: no hypothesis, and no literature input. -/
theorem exists_undecidable_wordProblem :
    ∃ (k : ℕ) (R : RewriteSystem (Fin k)) (v : List (Fin k)),
      ¬ ComputablePred fun w : List (Fin k) =>
        StringRewriting.mk R w = StringRewriting.mk R v := by
  classical
  obtain ⟨c, hc⟩ := Computability.tm0_halting_not_computablePred 0
  letI : Inhabited Λ' := ⟨trNormal c Cont'.halt⟩
  -- Mathlib's support chain: TM2, then TM1, then TM0
  have hs2 : TM2.Supports tr (codeSupp c Cont'.halt) := tr_supports c Cont'.halt
  have hs1 := TM2to1.tr_supports tr hs2
  have hs0 := TM1to0.tr_supports (TM2to1.tr tr) hs1
  set M₀ := TM1to0.tr (TM2to1.tr tr) with hM₀
  set S₀ := TM1to0.trStmts (TM2to1.tr tr) (TM2to1.trSupp tr (codeSupp c Cont'.halt)) with hS₀
  -- `TM0.Supports` is exactly the hypothesis the capstone wants
  have hdef : (default : TM1to0.Λ' (TM2to1.tr tr)) ∈ S₀ := hs0.1
  have hclosed : Closed (ofTM0 M₀) S₀ := by
    intro q hq a q' act hstep
    simp only [ofTM0] at hstep
    cases hM : M₀ q a with
    | none => rw [hM] at hstep; simp at hstep
    | some p =>
      obtain ⟨q'', s⟩ := p
      rw [hM] at hstep
      have hp1 : q'' = q' := congrArg Prod.fst (Option.some.inj hstep)
      have hin := hs0.2 (q' := q'') (s := s) (Option.mem_def.mpr hM) (Finset.mem_coe.mpr hq)
      rw [hp1] at hin
      exact Finset.mem_coe.mp hin
  -- `TM2to1.Γ'` is a def, so instance search will not see through it on its own
  letI : Fintype (TM2to1.Γ' K' (fun _ : K' => Γ')) := TM2to1.Γ'.fintype
  obtain ⟨R, hR⟩ :=
    not_computablePred_wordProblem_of_finite M₀
      (fun m => TM2to1.trInit K'.main (trList [m])) hc hdef hclosed
  -- number the letters
  let e := Finite.equivFin (Letter (TM2to1.Γ' K' (fun _ : K' => Γ')) (HState {q // q ∈ S₀}))
  refine ⟨_, R.relabel e, finalWord.map e, fun h => hR ?_⟩
  exact (MarkovMFConsequences.computablePred_comp h
    (computable_startWord S₀ hdef e)).of_eq fun m => mk_relabel_eq_iff e R _ _

end PostMachine
end StringRewriting
end GroupApproximation
