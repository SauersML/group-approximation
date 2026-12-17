# incoming/cobordism

**Statement only. Nothing here is a claim that it is proved.** All files compile, without `sorry` and with Lean's three standard axioms only (`check.txt` lists what is checked). Not part of the library.

Aim: the exact statement of the cobordism hypothesis (framed, for every dimension n, for every symmetric monoidal (∞,n)-category) in Lean 4 with Mathlib, with nothing assumed. `CobordismHypothesis n` in `Statement.lean` is a proposition, not a theorem. A proof is not planned here for now.

| File | Content |
| --- | --- |
| `Index.lean` | finite pointed sets, the simplicial circle, multi-indices |
| `InfCat.lean` | weak equivalences, injectively fibrant presheaves, symmetric monoidal (∞,n)-categories |
| `Dualizable.lean` | adjunctions with explicit simplices, fully dualizable objects |
| `Bord.lean` | framed bordisms with cut points, the presheaf `Bord n`, the point |
| `Statement.lean` | mapping spaces, evaluation at the point, the statement |
| `CheckInfCat.lean` | checks: `IsWeakEq` on sets is bijectivity; every commutative monoid is an example |
| `CheckDualizable.lean` | check: in a commutative monoid, fully dualizable means invertible |
| `CheckNerve.lean` | checks: a commutative monoid as a category with one object satisfies the Segal condition, and it is complete exactly if 0 is its only invertible element |
| `CheckBord.lean` | check: framed parabolas and lines as bordisms; for n = 1 and a commutative monoid as target the value at the point is fully dualizable |

The checks are meant to fail if a definition is wrong. They do not prove the hypothesis in any case: for n = 1 and commutative monoids `CheckBord.lean` has only the half that says that evaluation at the point lands in the fully dualizable objects. The other half needs the classification of framed 1-manifolds.

`PLAN.md` says what exists, which definitions are used and why, whom they come from, and how large the work is.

A second reader (an AI agent, like the author) has compared the five files of the statement with the papers of Lurie and of Calaque and Scheimbauer and found nothing wrong. The check files were not part of that reading.

## What to look at when reading the statement

* **Bordisms with cut points.** The manifold is given over all of `ℝⁿ`, and the cut points only mark where one bordism ends and the next begins. Calaque and Scheimbauer (arXiv:1509.08906, Definitions 5.1 and 9.10) use intervals instead. `CUTPOINTS.md` proves that the two presheaves of framed bordisms are equivalent at every multi-index, so the statement does not depend on the choice. This is a proof on paper, checked by one second reader (an AI agent, like the author), not a theorem in these files.
* **`Bord n` is not shown to be an (∞,n)-category.** This is not needed for the statement: maps into an injectively fibrant presheaf compute the derived mapping space from any presheaf.
* **Strict simplices in `AdjData`.** The adjunction equations are written with strict equalities of simplices, which is harmless for injectively fibrant presheaves. This is an argument on paper, not a theorem in these files.
