VERDICT: correct
REVIEWER: hex-reader-3
PROVER: cite-hex

Scope. "Correct" means that the claim says what the source says. Lean was not run and the proof was not checked.

Compared (16 December 2026), all in github.com/lua-vr/invariant-subsets at commit 878d080521badc354244d03cf5a2959fcb11b9ae: `lean/Challenge.lean`, `lean/Statement.lean`, `lean/Solution.lean`, `lean/README.md`, `lean/NOTICE`, `lean/formalization.yaml`; and the registry entry PALOMAR-2026-12-05-000022, version 1.

- Point 1 is `Statement.AllHypercyclic`: one continuous linear map `T` on `lp (fun _ : ℕ => ℂ) 2`, and for every `x ≠ 0` the set of all `T^n x`, `n ≥ 0`, is dense. Point 2 is `Statement.OnL2`: every closed set that `T` maps into itself is empty, `{0}` or everything. The order of the quantifiers is right in both.
- The three definitions and two theorem statements are word for word the same in `Challenge.lean` and on the side of the proof (compared by a script).
- The remark that the two properties say the same for one operator is right. I checked both directions by hand.
- Title, name, date, commit, axioms, the two proof checkers, the AI reviewer with outcome "neutral", and the quotation "the proof may still change" are as in the sources. The sources name no paper on the result itself.
- "Builds on the same proof" is right: by NOTICE the folder `Minimal/` is taken from the Lean proof of the subspace theorem.
- "Two days later" is right: 5 and 7 December 2026.

Added on 16 December 2026: the page now says who made the Lean proof and who is reviewing the informal proof. I read this sentence; it agrees with `lean/formalization.yaml`, lines 88 to 111.
