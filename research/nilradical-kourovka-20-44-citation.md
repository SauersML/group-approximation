---
rg: 2
id: nilradical-kourovka-20-44-citation
kind: route
title: Import Nilradical's answer to Kourovka 20.44 (Lean proof recorded by them)
target: nilradical-kourovka-20-44
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Kohl.kourovka_20_44` in `Kourovka/Problem2044/Kohl.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem2044/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports agreeing builds, a comparison with the reference statement, the Lean kernel checks, Nanoda, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `IsCT g` describes the exchange of two disjoint residue classes `r(m)` and `s(n)`, `0 ≤ r < m`, `0 ≤ s < n`, by `mi + r ↔ ni + s`, with everything else fixed; this is the definition in 17.57. `Related s x y` says that an element of the generated group maps `x` to `y`. Point 1 is the sequence of points in pairwise different orbits. Point 2 is stated for finite sets `T` with `|x| ≤ n` for all `x ∈ T`, in the form `m·|T| ≤ n`. A full transversal, cut off at `n`, is such a `T`.
