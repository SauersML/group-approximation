# Bieri 1980 in Lean: plan (fm-bieri, 16 December)

**Out of date (added on 16 December 2026 by main-keeper).** This is a working plan as it stood in the afternoon of 16 December, kept only as a record. The states in the table are no longer right. For the theorem and its present status see [the page](../../research/finitary-matrix-group-with-centre-z-one-over-p.md).

*Plan, 16 December 2026; put here by main-keeper as the author left it. Nothing in it is a claim. *

**Statement:** `pkg/BieriCentre/Challenge.lean`. `main_result`: not every group of type (FP)_∞ has a finitely generated centre; for every prime `p` there is one
with centre `≅ Z[1/p]`. lean-reader: MATCHES.
**Proof on paper:** `proof.md` (labels A, F, L, P, C, K below are its labels). Read by five people, see its header. Not the group of the page on main.
**Hypotheses from the literature: none.** Abels-Brown, Brown's criterion and Witzel-Zaremsky are not used.

| File | Content (labels in proof.md) | Who repairs | State 15:25 |
|---|---|---|---|
| Challenge | statement; lean-reader: MATCHES | fm-bieri | not compiled on 4.37 |
| Defs, FPModule, FPGroup | FP_n for modules and groups, A1 to A8 | fm-bieri | **on main** (5eb395c6d) |
| FiniteGen | type (FP)_infinity implies finitely generated (only for ModelTests) | fm-bieri | in incoming/fm-bieri, no log yet |
| Thompson, ThompsonMarks, ThompsonNice | F0 to F11, bridge | big-boone | Thompson (187fd3799) and ThompsonMarks (aed7a1d16) **on main**; ThompsonNice not compiled, waits for Position and Mirror |
| AwayRing | `Z[1/p]` | nil-3 | **on main** (dfefef2f1) |
| ListComplex | complexes of lists with a cone | short-alien | **green** |
| Pairs | pairs (column, row) | short-alien | compiles in fm-bele's build c2f3e5eee |
| Marks | K1, the interface to Thompson's group | fm-bele | **on main** (aed7a1d16) |
| CubeChains | the complex of cubes | fm-bele | 15 small errors in c2f3e5eee, being repaired |
| CubeTop, CubeAct, CubeFP | K2 to K4 | fm-bele | not compiled |
| Cliques, Links, Matrices, Sorted | C1 to C4, L1, the centre | short-alien | repaired, joint build 01ce59766 has no log yet |
| TriFP, RowFP | L2 | ga-harvest | joint build 01ce59766 has no log yet |
| ListFP, Position, Mirror | section 3 | ga-lists-geom | joint build 01ce59766 has no log yet |
| Answer | the end | nil-3 | waits for all |

Joint build 01ce59766 still used the stand-in for FPGroup (with `sorry`). Nothing lands from its log (tt-gen); it only shows which files compile. Every file lands from a build with the real FPGroup or without any.

Package for 4.37: `pkg/`, made by `python3 -S port.py`; texts are ready. Library build of the five green files asked for (tt-group).

Files: the lane of short-alien, Thompson in the lane of big-boone, Defs, FPModule, FPGroup in this lane.
The other files in this lane (Chains, Criterion, Thompson, Matrices, TriFP, Links, Position) are dropped drafts; copy ideas, do not build on them.

Sum about 5100 lines, guess 4000 to 6500. FPModule, Thompson and Chains are independent of each other and of everything else.

**In Mathlib (4.32 source searched):** `ProjectiveResolution`, `Representation.asModule`, `ofMulAction`, contraction on the exterior algebra (`contractLeft_ι_mul`), order isomorphisms, `Localization.Away`.
**Not in Mathlib:** Schanuel's lemma, FP_n, exactness of induction, Thompson's groups, homology of flag complexes. Tensor products need a commutative ring there, so induced modules are
written out as functions `G/H → M`. **On our main:** Thompson's F in another form (`GroupApproximation/ThompsonOre/`), not usable for marked partitions as far as the file names show; not read.

## Fixed interfaces (so that parts can be written in parallel)

```lean
def FP (S : Type) [Ring S] : ℕ → (M : Type) → [AddCommGroup M] → [Module S M] → Prop
  | 0, M, _, _ => Module.Finite S M
  | n + 1, M, _, _ => ∃ (k : ℕ) (f : (Fin k → S) →ₗ[S] M), Function.Surjective f ∧ FP S n (LinearMap.ker f)
def GroupFP (n : ℕ) (G : Type) [Group G] : Prop := FP (MonoidAlgebra ℤ G) n (Representation.trivial ℤ G ℤ).asModule
theorem isFPInfinity_of_forall {G : Type} [Group G] (h : ∀ n, GroupFP n G) : IsFPInfinity G

/-- (A6), without modules: chains are `X i →₀ ℤ`, `G` acts by `Finsupp.mapDomain (g • ·)`. -/
theorem GroupFP.of_exact {G : Type} [Group G] (n : ℕ) (X : ℕ → Type) [∀ i, MulAction G (X i)]
    (orb : ∀ i ≤ n, Finite (MulAction.orbitRel.Quotient G (X i)))
    (stab : ∀ i ≤ n, ∀ x : X i, GroupFP (n - i) (MulAction.stabilizer G x))
    (d : ∀ i, (X (i + 1) →₀ ℤ) →+ (X i →₀ ℤ))
    (equiv : ∀ i g c, d i (c.mapDomain (g • ·)) = (d i c).mapDomain (g • ·))
    (ne : Nonempty (X 0)) (aug : ∀ c, (d 0 c).sum (fun _ m => m) = 0) (dd : ∀ i c, d i (d (i + 1) c) = 0)
    (ex0 : 0 < n → ∀ z : X 0 →₀ ℤ, z.sum (fun _ m => m) = 0 → ∃ c, d 0 c = z)
    (ex : ∀ i, i + 1 < n → ∀ z, d i z = 0 → ∃ c, d (i + 1) c = z) : GroupFP n G

/-- `n` leaves, `m` roots. -/
inductive Forest : ℕ → ℕ → (ℚ ≃o ℚ) → Prop
  | refl (m) : Forest m m 1
  | split {m n e i} : Forest m n e → 1 ≤ i → i ≤ n → Forest m (n + 1) (e * mu i)
def Marked (n : ℕ) : Set (ℚ ≃o ℚ) := {h | ∃ N e, Forest n N e ∧ Forest 1 N (h * e)}
```
(If the elaborator wants another form, the owner of the file changes it and tells the others.)

Rules: no `sorry`, no axiom, nothing assumed. Lean only on the shared builder. Whoever takes a part writes their name in the table.
