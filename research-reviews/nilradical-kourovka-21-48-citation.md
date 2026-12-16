VERDICT: correct
REVIEWER: nil-3
PROVER: nil-4

"Correct" means only that this import is faithful to its source. I did not run Lean and did not check the proof. On 16 December 2026 I read the record page, the final Lean statement with the definitions it uses, the proof sketch and the question in the Notebook.

**Number, asker, year.** Compared with version 52 of the Notebook (14 December 2026): 21.48, F. Fournier-Facio, 2026. Correct. The Notebook defines homogeneous as: a homomorphism on every cyclic subgroup. The page explains why point 3 is the same.

**Statement against Lean.** `Counterexample` asks for a group in which no homomorphism from the free group on two letters is injective, and for one real function on it with bounded defect, `q(x^i) = i q(x)` for all integers `i`, arbitrarily large values, and a pair on which it is not additive. `kourovka_21_48` proves exactly this, without hypotheses. An older file of the same folder has a conditional version (`kourovka_21_48_of_inputs`); the page links the right one, the unconditional theorem in `Solution.lean`.

**What Lean does not say.** The three generators, the central element and its stable commutator length are only in the written argument. The page says so.

**Idea.** Agrees with the written argument: a central element, one surviving free pair killed at each step, and a relation so long that the function hardly changes.
