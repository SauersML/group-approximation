---
rg: 2
id: boone-higman-conjecture
kind: claim
title: Every finitely generated group with solvable word problem embeds in a finitely presented simple group
root: true
goal: true
distinct_from:
  boone-final-group-finitely-presented: that is one established fact about one constructed group -- the Boone tower's final group has a finite presentation; this is a universal embedding conjecture over all finitely generated groups with solvable word problem, and it requires the target to be SIMPLE, which that tower's final group is not.
  countable-group-embeds-in-two-generator-simple-group: that is Schupp's classical theorem, which is true and imposes no finiteness on the presentation of the envelope; this asks for the envelope to be finitely PRESENTED, which is exactly the part Schupp does not give and which fifty years of work have not supplied.
  simple-sofic-total-mf-radical: that asks for a countable simple sofic group whose MF radical is everything -- an approximation property of one constructed group; this is a universal embedding statement with no approximation content, and neither implies anything about the other.
  literal-word-problem-solvable: that computes the word problem of one specific group E built in this repository; this quantifies over all finitely generated groups with solvable word problem and asserts an envelope exists for each.
  novikov-boone-fp-group-undecidable-word-problem: that exhibits a finitely presented group whose word problem is undecidable, which is the other side of the same dividing line; this is about the groups on the decidable side and where they can be embedded.
artifacts:
  - research/artifacts/boone-higman-lessons-2026-12-17.md
  - research/artifacts/boone-higman-cairn-integration-2026-09-20.md
  - research/artifacts/padded-abstract-rn-manuscript-integration-2026-09-20.md
  - research/artifacts/polynomial-germ-unitriangular-manuscript-2026-09-20.md
  - research/artifacts/beyond-polynomial-germs/beyond_polynomial_germs.md
  - research/artifacts/boone-higman-audit-2026-08-17.md
  - research/artifacts/boone-higman-fiber-product-and-shift-compiler-2026-08-24.md
  - research/artifacts/high-impact-literature-roots-audit-2026-08-31.md
  - research/artifacts/ck-quotient-and-cover-bi-index-obstruction-2026-09-08.md
  - research/artifacts/boone-higman-gpu-pilot-2026-09-08.md
  - research/artifacts/boone-higman-ring-route-repair-2026-09-08.md
  - research/artifacts/boone-higman-steinberg-cover-correction-2026-09-08.md
  - research/artifacts/boone-higman-cover-kernel-dichotomy-2026-09-08.md
  - research/artifacts/boone-higman-lean-preflight-2026-09-08.md
  - research/artifacts/boone-higman-projective-finiteness-gate-2026-09-08.md
  - research/artifacts/boone-higman-zigzag-shift-compiler-2026-09-08.md
  - research/artifacts/boone-higman-finite-ray-compiler-boundary-2026-09-08.md
  - research/artifacts/boone-higman-relative-automorphism-fp-obstruction-2026-09-08.md
  - research/artifacts/boone-higman-wreath-projection-audit-2026-09-08.md
  - research/artifacts/boone-higman-boundary-wreath-germ-construction-2026-09-08.md
  - research/artifacts/boone-higman-finite-state-and-shell-germ-limits-2026-09-08.md
  - research/artifacts/boone-higman-shell-normal-core-criterion-2026-09-08.md
  - research/artifacts/boone-higman-shell-effective-presentation-2026-09-08.md
  - research/artifacts/boone-higman-perfect-shell-route-2026-09-08.md
  - research/artifacts/boone-higman-arithmetic-shell-benchmark-2026-09-08.md
  - research/artifacts/boone-higman-free-shift-presentation-obstruction-2026-09-08.md
  - research/artifacts/boone-higman-arithmetic-odometer-model-2026-09-08.md
  - research/artifacts/boone-higman-terminated-digit-resolution-2026-09-08.md
  - research/artifacts/boone-higman-spatial-overgroup-and-coset-gate-2026-09-08.md
  - research/artifacts/boone-higman-enlarged-digit-fiber-stabilizer-2026-09-08.md
---

For every finitely generated group `G` with solvable word problem there is a
finitely presented simple group `H` and an embedding `G <= H`.

**ESTABLISHED, by OpenAI's proof of 23 September 2026.** It is not a result of this repository. The source is *Finite
algebraic envelopes and the Boone–Higman conjecture* of 23 September 2026
([paper](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Finite-algebraic-envelopes-and-the-Boone-Higman-conjecture-September-23-2026)).

- **Chain in this graph.** `decidable-groups-lie-in-fp-two-transitive-groups`, then `pbh-via-fp-two-transitive-groups`, then
  `boone-higman-via-permutational-boone-higman`. The full proof is written out in the first claim's route and in the nodes that
  route requires. The last step uses Zaremsky's theorem on type (A) actions, which is cited.
- **How far it is checked.** Its authors publish a Lean proof. An outside rerun of it is public:
  a [certificate](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json) in Carlos Toledo's public repository [cert-machine](https://github.com/carlostoledo1891/cert-machine)
  (run of 10 October 2026, entry `BooneHigman`) reports that the Lean kernel and the independent kernel nanoda both
  accept the proof of
  the authors' formal statement. It says itself that this does not compare the formal statement with the paper. So this
  checks the machine proof.
  It is not a reading of the paper by an expert.
  Here, independent AI referees read every step of the written-out proof, one compared it with the source, and the machine part was
  also tested on small cases by computer. They found no gap.
- **Uniform form.** The envelope can be computed from an index of the word problem algorithm:
  `boone-higman-compiler-never-runs-the-decider`.
- **What the older sections are.** Everything below was written while the conjecture was open in this graph. The routes,
  obstructions and restricted theorems keep their own value: explicit hosts, smaller hosts, and limits on particular methods.
  Where a sentence below calls the conjecture itself or its universal hypothesis open, read it as of its date.
- **Looking for an explicit host?** Read [what to check first, and small things that failed](artifacts/boone-higman-lessons-2026-12-17.md).

Open from the 1970s until 2026.  Belk--Bleak--Matucci--Zaremsky, arXiv:2306.16356,
state the two-directional form: "A conjecture of Boone and Higman from the
1970's asserts that a finitely generated group `G` has solvable word problem
if and only if `G` can be embedded into a finitely presented simple group."

Only the direction above was open.  The converse is a theorem and is carried
separately as `simple-envelope-forces-solvable-word-problem`.

## September 20 manuscript integration

The [integration and 43-route audit](artifacts/boone-higman-cairn-integration-2026-09-20.md)
connects two supplied manuscripts to their actual dependencies. The
`padded-abstract-rn-perfect-decidable-nonrecursive-kernel` proposal strengthens
the obstruction to simple-quotient shortcuts; it does not refute this embedding
conjecture. The polynomial-germ proposal supplies a new conditional route for
`q-difference-lamplighter-satisfies-boone-higman` and larger unitriangular-lamp
families. Both retain explicit unreviewed mathematical gates and classical
inputs. Neither is a complete Lean proof or a universal BH solution.

The inverse-diagonal step in two archived stabilizer-engine routes is now
explicitly invalidated by `inverse-diagonal-is-homomorphic-iff-abelian`.
The two identifiers missing from the supplied historical archive audit are
present in this checkout; its counts are not current-tree measurements.

The subsequent [Beyond polynomial germs integration](artifacts/beyond-polynomial-germs/beyond_polynomial_germs.md)
adds proposed observed mapping-torus and recurrence-profile families, together
with a scalar germ finite-presentation classification. The new compact-core
SingFix theorem and its realizations are explicit unresolved prerequisites.
These strengthen restricted targets, not the universal BH conclusion here.

## Why it is a root of this graph

It is an explicit program goal. It was open here until 2026-12-15. Its older embedding
routes originated when an external resolution attempt was audited against
this repository on 2026-08-17 and turned out to land squarely on machinery this repository
already owns: the missing hypothesis of its near-solution is finite normal
generation of a maximal kernel, which by
`fp-quotient-iff-kernel-finitely-normally-generated` is
*equivalent* to finite presentation of the resulting simple quotient — and
the hard half of that equivalence is already formalized here, in
`GroupApproximation/Algebra/FinitePresentationKernel.lean`.  The attempt also
runs its ring lane straight through this repository's Leavitt formalization,
where one tempting route is killed outright and another is left needing a
theorem nobody has.

Soficity, hyperlinearity and MF-ness are not evidence about this claim in
either direction, and no node here pretends otherwise.

The September 8 construction
`boundary-orbit-cyclic-wreath-has-fp-simple-envelope` handles cyclic
lamps on constant-ray orbits of contracting self-similar groups. Its
proof uses `contracting-srn-rational-stabilizers-are-fp` and a finite
germ extension. It supplies an additional positive family, not a
universal route: no reduction from arbitrary solvable-word-problem
inputs to that construction has been established. The attached
artifact explains the residual-finiteness limit on its input family.

There is a stronger limit on finite-state realizations:
`decidable-fp-groups-need-not-embed-in-rational-group` combines an
explicit single-exponential transducer word-problem algorithm with
the Kharlampovich--Myasnikov--Sapir hardness theorem. Some decidable
finitely presented residually finite inputs embed in no rational
homeomorphism group. Thus a universal proof cannot require every
input to act by finite-state Cantor homeomorphisms.

The route `boone-higman-via-shell-germ-stabilizers` retains arbitrary
Cantor shell homeomorphisms and therefore avoids that restriction.
Its universal faithful finite-germ realization is proved; its OPEN
clause is `decidable-inputs-have-fp-shell-stabilizers`, finite
presentation of three explicitly specified one- and two-point
singularity stabilizers for a suitable enumeration of the input.

`virtually-cyclic-inputs-have-fp-shell-stabilizers` closes these clauses
for virtually cyclic inputs. The normal-core criterion used there is
unavailable for every other input, as the prefix-core classification
proves. For arbitrary inputs the germ group instead has the exact
index-two fiber-product description in
`shell-germ-group-has-index-two-fiber-product`. Finite presentation
of that fiber product is necessary for the open shell clauses; neither
the universal presentation nor a lift back to all three stabilizers
has been supplied.

## What a certificate must contain

The shell route has an additional effective consequence:
`shell-recursive-presentations-compute-enumerations` extracts the
regular enumeration from a recursive presentation of its one-point
stabilizer. A successful enumeration must therefore be computable.
The finite-prefix obstruction for shell groups shows why finite point
samples do not certify a successful presentation, even for Z.

The shorter route `boone-higman-via-fp-shell-envelopes` now asks only
for a finitely presented E_nu. Finite generation of its point stabilizers
holds for every enumeration of every finitely generated input, by
`shell-finite-point-stabilizers-are-finitely-generated`. The three
stronger stabilizer presentation clauses remain sufficient, but the
new route does not assume them or finite presentation of the germ group.

There is also the direct route `boone-higman-via-perfect-shell-envelopes`.
An explicit HNN and amalgam construction embeds every finitely
presented decidable input in an infinite perfect one while preserving
decidable word problem. Its shell envelope is simple for every
enumeration. The remaining OPEN task is finite presentation of that
envelope for a suitable enumeration; this route needs no additional
twisted Brin--Thompson construction.

*Proof.*  It suffices to close any one of the live routes.  The shortest
is `boone-higman-via-ck-maximal-kernel`: by
`boone-higman-thompson-simple-envelope` and
`chatterji-kassabov-normal-generator-embedding` one already has, for every
such `G`, a chain

    G  <=  S  <=  Gamma

with `S` finitely generated, computably presented and simple, and `Gamma`
finitely presented with property (T) and normally generated by an element of
`S`.  By `proper-normal-subgroups-miss-the-normally-generating-core` every
proper normal subgroup of `Gamma` meets `S` trivially, so every maximal
proper normal quotient is simple and still contains `G`.  A certificate is
then exactly a finite normal generating set for one maximal proper normal
subgroup of `Gamma`.

Two routes added 2026-08-24 avoid the normal-lattice machinery entirely and
never require any group to be shown simple, because simplicity is produced at
the end by `type-a-action-gives-boone-higman-for-subgroups`.  A certificate
for either is a construction and nothing else:
`universal-fiber-product-data-for-word-problem-groups` asks for a finitely
presented overgroup with a finitely generated normal subgroup having trivial
centralizer, finitely many conjugacy classes and an `F_3` quotient;
`shift-higman-compiler` asks for finite presentability of one explicit
permutation group built from a chosen enumeration.  Both are shown to force
their input to have solvable word problem
(`compilers-cannot-drop-the-decidability-hypothesis`), so neither can be
proved by an argument uniform in a finite presentation.  See
`research/artifacts/boone-higman-fiber-product-and-shift-compiler-2026-08-24.md`.

*Disproof.*  A finitely generated group with solvable word problem together
with a proof that it embeds in no finitely presented simple group.  No
mechanism for the second half is known; see the diagonalization entry below.

## Attempts

Seven lanes were run against this repository's material on 2026-08-17.
The universal-sandwich ring lemma is valid, but its claimed consequence
that the elementary group is finitely presented was withdrawn on September
8: the cited theorem applies to the Steinberg group. The corrected
construction retains a marked cover. Several shortcuts are recorded as
dead routes with named invalidators; the rest remain at identified gaps.
The August audit and the September correction artifacts carry the arguments.

1. **Take a maximal normal quotient of the finitely presented envelope.**
   *Dies* at `fp-quotient-iff-kernel-finitely-normally-generated`:
   a quotient of a finitely presented group need not be finitely presented,
   and Zorn's lemma supplies a maximal kernel and nothing else.  Recorded as
   `boone-higman-via-maximal-quotient-of-the-envelope`.
2. **Zorn on the finitely normally generated proper normal subgroups.**
   *Dies* on chains: the union of an ascending chain of finitely normally
   generated normal subgroups need not be finitely normally generated, so the
   class has no upper bounds and Zorn does not apply.  Finite generation of
   the ambient group gives properness of the union, not stabilization of the
   chain.  What would rescue it is a Max-n condition on the normal lattice,
   and none was found.  Deferred rather than noded: nothing is refuted.
3. **Property (T) as a source of that Max-n condition.**  *Dies as a general
   principle.*  By
   `kazhdan-hyperbolic-continuum-non-fng-maximal-kernels`, one torsion-free
   finitely presented word-hyperbolic property-`(T)` group has continuum many
   maximal normal subgroups that are not finitely normally generated.  Hence
   even those combined hypotheses do not imply normal-lattice Noetherianity.
   The construction-specific possibility that the Chatterji--Kassabov
   elementary-matrix envelope has one specially chosen compact maximal kernel
   remains open.
4. **Make the coefficient ring simple.**  Split in two.  The naive form —
   the one-relation universal sandwich already gives a simple ring — *dies*
   at `one-sided-sandwich-leaves-an-ideal-missing-the-core`, by an explicit
   Toeplitz counterexample; recorded as
   `boone-higman-via-sandwich-ring-simplicity`.  The serious form survives as
   the open route `boone-higman-via-projective-ring-host`. Its predecessor
   `boone-higman-via-finitely-presented-simple-ring-quotient` is invalidated:
   its universal ring premise fails in composite characteristic, and its
   unquotiented elementary group has a nontrivial central involution.
5. **Use this repository's finitely presented strongly simple Leavitt algebra
   as a universal host.**  *Dies* in every characteristic.
   - In characteristic zero at `weyl-algebra-blocks-a-universal-leavitt-host`:
     Bilich--Hazrat--Nam prove the first Weyl algebra does not embed in
     `L_K(1,2)` when `char K = 0`.
   - Over `F_2`, where the Weyl argument fails, at
     `fixed-leavitt-hosts-cannot-be-universal-bh-containers`: a fixed decidable
     host has one word-problem time bound.
   Recorded as `boone-higman-via-universal-leavitt-host`.
6. **Compress the infinite Boone--Higman HNN tower into finitely many
   relators**, by a shift `t_i = z^{-i} t z^i` encoding the enumeration.
   *Deferred at an identified step.*  Encoding the recursive list is
   Higman's theorem and is not the difficulty; the difficulty is that every
   nontrivial element of the *final* group must normally generate it,
   including the new machine and stable letters, and forcing that with extra
   relations endangers the base embedding.  Finite compression that preserves
   simplicity is the conjecture restated, so nothing is invalidated.
7. **Diagonalize for a counterexample.**  *Deferred, no mechanism.*
   Cardinality separates nothing — both the finitely presented simple groups
   and the computably presented finitely generated groups are countable.
   Higman's embedding theorem forbids diagonalizing against all finitely
   presented targets, so simplicity must be used essentially, and finite
   presentations defining *simple* groups are not available as an effective
   list with the semantic guarantees a priority construction needs.  No
   hereditary separating property was found beyond solvable word problem,
   which the candidate has by hypothesis.  Non-uniformity is not a disproof
   either: the conjecture is existential, so incomputability of
   `presentation |-> simple envelope` is consistent with it.

8. **Tits' independence property as the simplicity engine** (heretic lane,
   2026-09-17).
   - *Correction (2026-12-16).* Earlier versions of this attempt, and of the September 18 and 19
     entries below, used two false statements about the hosts `(R ≀ F) *_{R×R} (R ≀ F)`.
     - *Finite presentation.* They said that a host is finitely presented iff `R` is. It is
       finitely presented if `R` is, and also if `R` is finitely generated and contracting, although
       `R` is then not finitely presented. The same holds for some other `R`, such as `R°`. For the
       remaining `R` that are not finitely presented it is open. The lemma
       used for "only if" needs finitely *presented* edge groups.
     - *Simplicity.* They said that the hosts are simple by Tits' theorem. That theorem needs
       independence along infinite paths too, and the hosts have it only at edges. No host below
       whose `H_1(R)` is known is simple.

     The correct statements are in `tree-amalgams-of-self-replicating-groups`. What is said below
     about `R` itself stands. So the kills and design rules are for finitely presented `R`, not for
     finitely presented hosts.
   - *The idea.* The families here share three unstated assumptions:
     - simplicity comes from a Cantor full group, ring units or a maximal kernel;
     - finite presentation is certified on one overgroup through pair-orbit
       finiteness;
     - hardness must be carried by the actor's own stabilizers.

     Denying all three at once gives the following scheme. Take an amalgam
     `A *_C B` of finitely presented groups over a finitely generated `C`. It is
     finitely presented for free. Independence at every edge of its Bass--Serre tree (this is what
     "(P)" means below) gives simplicity when `[C,C]` normally generates `A` and `B`, and the word problem is
     only as hard as membership of `C` in `A` and `B`.
   - *Where the geometric version dies.* By
     `tits-independence-amalgams-force-self-product-edge-groups`, a faithful
     amalgam with (P) and `C ≠ 1` has `C = V × W` with `V ↪ V × V`. So `C`
     contains `Z^k` or `(Z/p)^k` for every `k`. Therefore `C` cannot be finite,
     hyperbolic, proper cocompact CAT(0), or of finite virtual cohomological
     dimension, and neither can any overgroup of `C`. That kills small-cancellation
     and Rips-type vertex groups, where hard membership problems are cheap.
   - *Every independence engine, not only amalgams.* Take a faithful, minimal
     general-type tree action with Tits' (P), or with Banks--Elder--Willis
     `(P_k)`, and some nontrivial edge fixator. By
     `micro-supported-tree-actions-self-embed-rigid-stabilizers`, every
     half-tree rigid stabilizer `R` contains `⊕_N R`. So the same bounded-rank
     classes are excluded for `Γ`, `Γ⁺` and `Γ^{+k}`.
   - *Where the locally finite version reduces.* Take a locally finite tree with
     (P). By `tits-independence-vertex-groups-are-branch-type`, each
     ball fixator is the direct product of the level rigid stabilizers. So vertex
     stabilizers are residually finite branch-type groups, and they are branch
     groups when the local actions are 2-transitive. If `Γ` and its edge
     stabilizers are finitely presented, the vertex stabilizers are finitely
     presented too. With finitely presented edge stabilizers, the locally finite Tits route
     therefore needs a finitely presented branch-type group. No finitely presented branch group is
     known (Bartholdi--Grigorchuk--Šunić). With edge stabilizers that are only finitely generated it
     does not need one. The route also cannot contain an infinite simple Kazhdan input.
   - *What is left.* Edge groups with self-similar direct products, as in Thompson
     groups or branch groups. It was open here whether any finitely presented group acts
     faithfully on a tree with independence at every edge, a nontrivial finitely generated edge
     group, and not both indices 2. The host of `⟨A_5, b⟩` below is one. It is not simple.
   - *The finitary infinite-valence route dies* (heretic lane w3-030,
     2026-09-17). By `finitely-singular-tree-hosts-have-no-fg-stabilizers`, fix
     a core `G ≤ Aut(T)` in which only `1` fixes an edge, and a radius `ρ`. Any
     group of automorphisms that agree with elements of `G` on `ρ`-balls off
     finitely many singular vertices, and that acts minimally without fixed end
     with some nontrivial rigid stabilizer, has no finitely generated vertex,
     edge or rigid stabilizer. This holds in every valence.
     - *Where it fails.* The singular depth `D` is ultrametric on each
       stabilizer, so a finitely generated stabilizer subgroup has bounded
       depth. But every nontrivial deep rigid element has a deep singularity.
     - *What it kills.* Le Boudec-type local-rule groups, their countable-colour
       analogues, and the finitary (P)-closures of free products. None of these
       can host (P) with a nontrivial finitely generated edge group.
     - *What is left.* A host with that property needs elements that are
       infinitely singular over every such core, of automaton or branch type,
       as in `tits-independence-vertex-groups-are-branch-type`.
   - *The section-closed locally finite route has no finitely presented `R` for `A_{d+1}`*
     (prover lane w6-030, 2026-09-18). `fully-self-replicating-tree-groups-give-fg-tits-hosts` builds a
     finitely generated host `(R ≀ A_{d+1}) *_{R×R} (R ≀ A_{d+1})` from a finitely generated fully
     self-replicating `R ≅ R ≀_X A_d`. By
     `self-wreathing-groups-are-not-fp-infinity`, every iterated wreath product of `P`
     is a retract of any `R ≅ R ≀_X P`. So `H_k(R)` contains `H_k(P)^n` for every `n`,
     where `k` is the first nonzero degree of `P`.
     - *Where it fails.* For `d = 3, 4`, `k = 1`, and `R` is not finitely generated.
       For `d ≥ 5`, `k = 2` (Schur multiplier `Z/2`), and `R` is not finitely presented.
       This holds with or without contraction. No `R ≅ R ≀ P` with `P ≠ 1` finite is
       `FP_∞`.
     - *What is left.* For a finitely presented `R`: point stabilizers that are superperfect, such
       as `M_12 ⊃ M_11` or `M_24 ⊃ M_23`, where the argument only rules out `FP_3`, and
       non-split self-branching groups, where `R^X ⊴ R` has no complement.
     - *The host does not need this.* For `d = 5` the contracting group `R = ⟨A_5, b⟩` has a
       finitely presented host. The host is not simple: its abelianization is `Z/15`, and its
       derived subgroup is a finitely presented infinite simple group.
   - *The superperfect escape is open at FP_2, and the non-split escape is empty*
     (prover lane w7-030, 2026-09-18). See `tits-hosts-for-transitive-local-actions`.
     - *What holds.* The Krasner--Kaloujnine cocycle `κ(σ,c) = τ_{σc}^{-1} σ τ_c`
       replaces the `A_{d+1}` parity lemma. So the host
       `(R ≀_C F) *_{R×R} (R ≀_C F)` exists, with independence at every edge, for every transitive
       `F` generated by its point stabilizers. A finitely presented `R` needs a superperfect
       `F_0`. A finitely presented host does not: `F = A_6` has one.
       For `F = M_12`, the group `R = ⟨M_11, b⟩` with `b = (b, α, β, 1, …)` is fully
       self-replicating, checked in GAP. It is bounded, hence contracting, so by Bartholdi's
       theorem `R` is not finitely presented. Its host on `T_12` is finitely presented. The host is
       not simple: its abelianization is `Z/55`, and its derived subgroup is a finitely presented
       infinite simple group.
     - *Where it fails.* For superperfect `F_0`, every congruence quotient and every
       retract `W_n` is superperfect. So no finite-quotient or retract argument can
       reach `FP_2`.
     - *Non-split.* The non-split case cannot occur in a section-closed host, because the
       rooted `F_0` is always a complement there. Without a complement, the transfer
       through `Stab_R(n)` dies: the index `|W_n|` grows exponentially, while the
       available homology `H_k(W_n)` grows only linearly in `n`.
     - *What is left.* Two questions. Is there a non-contracting finitely presented fully
       self-replicating `R` with root image `M_11`, `M_23` or `PSL(2,8)`? This is a case of the open
       finitely presented branch-group question. And which non-contracting `R` have finitely
       presented hosts?
   - *Infinite-order invariants are blind too. The first non-contracting `M_11`
     candidate reduces to one kernel* (prover lane w8-030, 2026-09-18). See
     `self-wreathing-groups-have-full-sigma-invariants` and
     `m11-linear-activity-self-replicating-group`.
     - *What holds, part 1: blindness.* Every finitely generated `R ≅ R ≀_X P` has
       `Σ¹(R) = S(R)`. Characters restrict to `(λ, …, λ)` on `R^X`. Over a field, it has
       full `Σ^n` below degree `|X|`, and `b^{(2)}_j(R) = 0` for `j < |X|`. So
       Bieri--Strebel HNN arguments, BNS/Renz invariants and `L²`/deficiency arguments
       cannot obstruct `FP_2`, just as finite quotients cannot.
     - *What holds, part 2: the candidate.* `R = ⟨M_11, a, b, c⟩`, with
       `a = (a, 1, …) α` an odometer and `c = (c, a, 1, …)`. It is fully
       self-replicating, not contracting, of linear activity, and amenable. Its Tits
       host is a new finitely generated group on `T_12`. It is not simple.
     - *What holds, part 3: the cover.* The canonical L-presentation
       `⟨S | Q_0 | σ⟩` has `Q_0` = the `M_11` relators plus commutators. It presents a cover
       `G ≅ G ≀ M_11` with `b_1(G) ≥ 2`. So `G` is not finitely presented: this is the
       L-presentation signature, obtained without contraction.
     - *Where it stops.* `R = G/K`, where `K ≅ K^X` is the tree-action kernel of the cover.
       - If `K = 1`, `R` is not finitely presented.
       - If `R` is finitely presented, some relator outside the L-presentation has
         nonzero `a`- or `c`-exponent sum.
     - *What is left.* Decide `b_1(R) ∈ {0, 1, 2}`, or equivalently whether `K` kills
       `χ_a` or `χ_c`. If it is `2`, `R` is not finitely presented.
   - *What is left.* A finitely presented host with independence at every edge needs infinite valence, or edge
     stabilizers that are not finitely presented, or a positive answer to the finitely
     presented branch-group question. The second case occurs on locally finite trees: every finitely
     generated contracting `R` as above has a finitely presented host. This is no progress on the
     embedding problem, because a contracting `R` already embeds in Nekrashevych's finitely
     presented group `V_R`. Open are:
     - which non-contracting `R` have finitely presented hosts;
     - whether some finitely presented group acts faithfully and minimally, with no fixed end,
       on a tree of infinite valence with independence at every edge and a nontrivial finitely generated
       edge group. There the ball fixator only contains the restricted product of
       rigid stabilizers, and the branch-type conclusion lapses.
9. **A universal host from rewriting-system dynamics** (reframer lane sw-010,
   2026-09-17).
   - *The idea.* Feed a hard finitely presented group into
     `fp-self-similar-groups-embed-in-fp-simple-groups`. To do that, make it
     self-similar by letting its tree action be read off a canonical
     endomorphism: a generator substitution respecting the relations, or a
     Frobenius-type scaling of the Kharlampovich--Myasnikov--Sapir groups.
   - *Where it dies.* By `virtually-endomorphic-self-similar-actions-have-finite-image`,
     suppose the sections agree, on a finite-index subgroup, with endomorphisms of
     a finite-index normal subgroup `G'`. Then the fully invariant subgroup
     `R_n(G')` is carried into itself by every section, so it acts trivially.
     The action therefore has finite image.
   - *What is left.* Only "division" sections escape: section maps that extend
     to no endomorphism, like the adding machine or Cartier-type digit
     contractions. Whether a Cartier-type virtual endomorphism of a
     Kharlampovich--Myasnikov--Sapir group gives an infinite-state faithful
     action is open.

9. **Just-infinite lattice hosts via the Bader--Shalom normal subgroup theorem**
   (heretic lane c-bhdec1, 2026-09-17).
   - *The idea.* The families here share three further unstated assumptions:
     - finite presentation must be engineered on the host;
     - simplicity is proved element by element in a group with no finite
       quotients;
     - the host is a discrete transformation group built from the input's
       combinatorics.

     Deny them in turn. Finite presentation passes for free to finite-index
     subgroups and retracts. Simplicity can come from global just-infiniteness
     plus one simple subgroup. The host can be a uniform lattice in a product of
     locally compact groups.
   - *Established.* `just-infinite-over-simple-subgroup-gives-fp-simple-host`: a
     finitely generated group that is just-infinite above an infinite simple
     subgroup `S` is virtually `T^k` with `S ↪ T` simple, and `T` is fp iff the
     host is. Hence `boone-higman-iff-fp-just-infinite-hosts`: the conjecture is
     equivalent to embedding every infinite decidable finitely generated group in
     a finitely presented just-infinite group. Also imported:
     `bader-shalom-normal-subgroup-theorem` and
     `product-lattice-fp-iff-factors-compactly-presented`.
   - *The route.* `boone-higman-via-bader-shalom-lattice-hosts` has two independent
     OPEN prerequisites:
     - `decidable-simple-groups-embed-in-bader-shalom-lattices` (P1);
     - `simple-in-bader-shalom-lattice-forces-compact-presentation` (P2).

     P2, the cheaper one, was attacked. It reduces exactly to finite presentability
     of the simple group `T` read off the lattice.
   - *Where it dies.* P1 dies for three classes of factors:
     - linear factors, on either side: the projection is injective, so the host is
       residually finite;
     - two Haagerup factors: the simple Kazhdan probe from
       `fg-groups-have-simple-kazhdan-hosts-of-same-wp-degree` is squeezed into a
       compact set;
     - properly cocompact CAT(0) factors: complexity bound, conditional on the
       unpinned BORS bound of Idea 14 in
       `research/artifacts/ideas-bh-round2-2026-09-14.md`.

     This covers every Burger--Mozes-type and arithmetic example. P1 needs a
     genuinely new lattice in a product of two non-linear, non-Haagerup, non-CAT(0)
     factors.

A ninth non-attempt, recorded because it looks tempting from inside this
program: Schupp's envelope
(`countable-group-embeds-in-two-generator-simple-group`) is two-generator but
not computably presented, so Higman's theorem does not apply to it;
`boone-higman-thompson-simple-envelope` restores computable presentability
but then Higman destroys simplicity.  That route rotates between the
conjecture's two halves without narrowing either.

10. **The hereditary separating property of Attempt 7, named** (heretic lane
    swarm-0917-w4-bh-heretic, 2026-09-17).
    - *Result.* `boone-higman-iff-isolated-hosts-and-local-boone-higman`
      (ESTABLISHED): the conjecture holds iff both
      `every-decidable-group-embeds-in-an-isolated-group` and
      `local-boone-higman-conjecture` hold.
    - *The lemma.* `isolated-embedding-is-one-existential-sentence`: an
      isolated `H` embeds in `S` iff `S` satisfies one existential sentence
      `Σ_H`, built from a finite presentation and a finite discriminating set.
    - *Consequence.* A counterexample is either a decidable group with no
      isolated overgroup, or a finite system `(E, N)` with a decidable model and
      no model in any finitely presented simple group.
    - *Kills.* The other invariant classes in the counterexample brief die as
      forced properties at named steps (`local-boone-higman-conjecture`,
      Attempt 2):
      - torsion-problem undecidability, because `2V` has undecidable torsion
        problem;
      - Dehn functions, killed on main;
      - input finiteness type, because finite groups and `Z ≀ Z` lie in `V`.
    - *Route.* `boone-higman-via-isolated-overgroup-and-local-boone-higman`.

11. **Approximation properties as the separating property of Attempt 7**
    (transplanter lane swarm-0917-w5-pull-z-5, 2026-09-17).
    - *Result.* `hereditary-approximation-disproofs-of-boone-higman`
      (ESTABLISHED). A hereditary class `P` disproves the conjecture iff every
      finitely presented simple group is in `P` and some decidable group is not.
    - *Kill.* Every `P` contained in soficity or in MF-ness dies at the first
      step. The witness is a finitely presented simple nonsofic group, or one
      with full MF radical.
    - *Survivors.* Any survivor contains the Leavitt unit group, so it contains
      a nonsofic group. For hyperlinearity, a disproof needs all of the
      following:
      - no infinite finitely presented simple group is HS stable;
      - `binary-leavitt-unit-group-hyperlinear`;
      - a nonhyperlinear decidable group.
    - A table-defined separator refutes `local-boone-higman-conjecture` with a
      single finite system.

12. **Exactness as the separating property of Attempt 7** (transplanter lane
    c-pz3, swarm-0917, 2026-09-18).
    - *Lemma.* `decidable-residually-finite-non-exact-group-exists`
      (ESTABLISHED, unreviewed). Osajda's recursive residually finite
      non-exact group has solvable word problem: a word of length `≤ n` is
      trivial in `G` iff it is trivial in the finitely presented residually
      finite stage `G_n` (his conditions (C) and (D)), and McKinsey decides
      `G_n` uniformly. With `lef-wp-groups-have-decidable-simple-kazhdan-lef-hosts`
      this gives a non-exact decidable simple Kazhdan LEF group.
    - *Result.* `exactness-separates-boone-higman-iff-fp-simple-groups-exact`
      (ESTABLISHED, unreviewed). (S2) holds for exactness, so exactness
      disproves the conjecture iff every finitely presented simple group is
      exact. If the conjecture holds, `fp-simple-nonexact-group` (OPEN) holds.
    - *Kill.* Invariant: property A. Step: the universal embedding step.
      Every class of exact hosts dies there, even for residually finite
      inputs: linear groups, hyperbolic groups, cocompactly cubulated groups,
      lattices on products of trees, finite asymptotic dimension. Unlike
      Attempt 11, the decidable side is unconditional, since the witness is
      sofic and hyperlinear.
    - *Survivors.* A host class carrying the conjecture must contain
      non-exact groups. The exactness of `V`, `nV`, `SV_G` and `L^x` is not
      settled in this graph.
13. **Følner growth of amenable subgroups as the separating property of
    Attempt 7** (transplanter lane w7-z, swarm-0917, 2026-09-18).
    - *Separators.* `P_U` is the class of groups whose finitely generated
      amenable subgroups `H` all have `F_H ≼ U`.
      `folner-separators-of-boone-higman` (ESTABLISHED, unreviewed) shows that
      `P_U` is hereditary, and that for recursive `U` it separates iff every
      finitely presented simple group lies in `P_U`.
    - *Lemma (decidable side).*
      `decidable-amenable-groups-have-no-recursive-folner-bound` (ESTABLISHED,
      unreviewed). For every recursive `U`, a Brieussel--Zheng diagonal product
      with expander factors chosen against `U` is decidable, elementary
      amenable, and has `F ⋠ U`.
    - *Kill 1.* Invariant: tower height. Step: (S1). Every `U ≼ exp_k` fails,
      because `Z wr (... wr Z)` with `k+2` factors lies in `B_A` and has
      `F ⋠ exp_k` (`iterated-wreath-products-of-z-have-tower-folner-functions`,
      from Erschler's wreath formula).
    - *Kill 2.* Invariant: membership in one c.e. class of amenable
      presentations. Step: the choice of witness. Any proof that no recursive
      `U` works, with witnesses taken from a uniformly computable family of
      amenable subgroups of finite presentations, dies at Cavaleri's uniform
      bound `U_*`. So a proof must use the totality of `U`.
    - *Result.* The conjecture implies
      `fp-simple-amenable-subgroups-beat-every-recursive-folner-bound` (OPEN),
      by `fp-simple-amenable-folner-growth-via-boone-higman`. A single
      recursive `U` above every tower with (S1_U) would disprove the
      conjecture. The live unconditional step is to embed the diagonal
      products in finitely presented simple groups. They are
      locally-finite-by-`Z` and residually finite, but their envelope is an
      unrestricted wreath product, so the `B_A` wreath closure does not
      reach them.
14. **Random-walk invariants as the separating property of Attempt 7**
    (transplanter lane w9-bh-pull, probability-random, swarm-0917,
    2026-09-18).
    - *Separators.* For a family `𝓗` of tested subgroups containing the
      lamplighter `W = Z/2 wr Z^3` (for instance all finitely generated
      amenable subgroups), consider:
      - `Ent_U` (every admissible walk has `H(μ^n) ≼ U`);
      - `Drift_U` (every admissible walk has `E|X_n| ≼ U`);
      - `Liou_∀` and `Liou_∃` (every, respectively some, admissible walk is
        Liouville).
    - *Kill.* `random-walk-separators-of-boone-higman` (ESTABLISHED,
      unreviewed, elementary) shows that none of them separates, for any `U`.
      - Invariant: the position of `U` relative to the linear ceiling `n`.
        Every walk has `H(μ^n) <= n log|supp μ|` and `E|X_n| <= n max|x|`.
      - At or above the ceiling, the class is everything, and (S2) fails.
      - Below it, (S1) fails at one finitely presented simple host `S_W ⊇ W`.
        Here `W ∈ B_A` by the wreath closure. The switch-walk-switch measure on
        `W` has entropy `>= (log 2)γ(n+1)` and drift `>= γ(n+1)/2`, obtained by
        counting fair lamps on the range of the transient base walk. No
        admissible walk on `W` is Liouville: the limiting lamp configuration
        would be a `W`-fixed configuration, and the lamp flip moves every
        configuration.
      - The random-walk tools that exist in the graph for Thompson's group `F`
        (Kaimanovich) do not give this kill, because `F` is not known to be
        amenable.
    - *Survivor: return probabilities.* The ceiling for
      `-log μ^(2n)(e)` is still linear, but the route (item 6) proves
      `-log p_(2n) <= log F_H(r) + 4Ln/r`. So `-log p_(2n) = o(n)` on every
      amenable group, and no amenable group in `B_A` reaches the ceiling. The
      dichotomy therefore breaks at its second case.
      - `Ret_φ` for sublinear `φ` is killed at (S1) exactly where some amenable
        `B_A` group beats `φ`.
      - It is open in the band between the return exponents reached inside
        `B_A` and `o(n)`.
      - Context only, not imported: Pittet--Saloff-Coste give
        `-log p_(2n) ≍ n^(d/(d+2))` for `Z/2 wr Z^d`, and Erschler treats
        iterated wreath products. With these, the band would sit above every
        power `n^(1-ε)` and above the iterated-wreath rates.
      - A return-probability disproof needs the same two ingredients as a
        Følner disproof above towers: a decidable group with return exponent
        in the band, and a proof that every finitely presented simple group
        stays below it.
    - *Side remark (quotient towers).* Let `Γ` be finitely presented and
      `N_1 ≤ N_2 ≤ ...` normal subgroups with `Γ / ∪N_i` finitely presented.
      Then `∪N_i` is finitely normally generated
      (`fp-quotient-iff-kernel-finitely-normally-generated`), so it equals
      some `N_k`. Hence any construction of a finitely presented simple host
      as the limit of an increasing quotient tower of a finitely presented
      group, whose finite stages are never simple, cannot produce a finitely
      presented limit. Random or small-cancellation quotient towers are
      examples. The host must already appear at a finite stage.

**September 17: one decidable host per complexity bound.**  This attempt
decomposes the conjecture as follows.

- *(i)* For every recursive `T`, one decidable `U_T` contains every input
  with word problem in `F(T)`.
- *(ii)* Each `U_T` embeds in a finitely presented simple group.

It is recorded as `boone-higman-via-complexity-graded-universal-inputs`.

*Dies* at (i), for `T(n) = 2^((n+1)^37)`.  The Birget--Ol'shanskii--Rips--Sapir
embedding is computable from the acceptor
(`bors-embedding-is-effective-in-the-machine`).  Feeding it the free-or-abelian
acceptors indexed by halting gives a computable family of finite presentations
`H_e`.  Each has Dehn function `≼ n^18`, and `[x_e, y_e] = 1` in `H_e` iff
`phi_e(0)` halts (`polynomial-dehn-fp-groups-have-nonuniform-word-problem`).

A decidable host of all `H_e` would decide halting by a homomorphism search
(`no-decidable-group-contains-every-polynomial-dehn-fp-group`).  The same
uniform Kuznetsov search rules out computing a finitely presented simple
overgroup from a presentation with polynomial Dehn function, or from an NP
acceptor with unknown constant
(`fp-simple-envelopes-not-computable-from-presentations`).
A constructive proof must consume a total decision procedure of the input, not
a presentation or a complexity grade.

**September 18: the balanced-loop Tits host.**  This attempt is the Tits route through
the fully self-replicating `M_11`-group `R° = ⟨M_11, b, C⟩`
(`m11-balanced-loop-host-has-finite-h1`). Its host is finitely presented if `R°` is. An earlier
version said "iff", and called the host simple. Both came from false lemmas (Attempt 8, correction).
The host is finitely presented and not simple; its derived subgroup is a finitely presented
infinite simple group of index 55.

- The homological screen is now complete in degree 2:
  - a fully self-replicating group of type `FP_2` has odd cyclic `H_1`, over every
    field, including `p = 2` and the primes dividing `|P|`
    (`fully-self-replicating-fp2-groups-have-odd-cyclic-h1`);
  - so no candidate `R` with `b_1 ≥ 1` is finitely presented.
- `R°` passes that screen: `H_1(R°) = Z/55` exactly
  (`m11-balanced-loop-host-h1-is-z55`).
- The degree-2 Nakaoka recursion for `R°` is the identity, so homology cannot decide
  `FP_2`.

*Stuck* at `FP_2` of `R°`. This needs a presentation-level argument, for example an
L-presentation.

**September 18: an L-presentation for the balanced-loop host.**  This continues the
`R°` route, at the presentation level and without homology
(`m11-balanced-loop-host-has-exact-finite-l-presentation`).

- `R°` has an exact finite L-presentation `⟨S | Q_0 | σ⟩` with `σ(s) = s@1`, even though it
  is not contracting. Exactness comes from a letter-weight descent that ends in pure powers.
- The partial groups satisfy `G_n ≅ G_{n-1} ≀ M_11`. So `R°` is finitely presented iff
  `σ(Q_0) ⊆ ⟨⟨Q_0⟩⟩`, iff the explicit epimorphism `G_0 ↠ G_0 ≀ M_11` is injective.
- `R°` embeds in the finitely presented ascending HNN extension `R° *_{ι_1}`.

*Stuck* at the single inclusion `σ(Q_0) ⊆ ⟨⟨Q_0⟩⟩`. `Q_0 ∖ R1` has 48 explicit words.
There are two ways forward:
- derive the `M_11` relations for `ι_1(M_11)` inside `G_0`;
- find a quotient of `G_0` that does not factor through `G_0 ↠ G_0 ≀ M_11`.

**September 18: the balanced-loop group `R°` is not finitely presented.**  This settles `R°`
itself, not its Tits host, which is finitely presented (`m11-balanced-loop-host-is-not-finitely-presented`).

- For a finitely presented self-similar group, the relations have stable sections in a
  finite section-closed set `Q^∞`. For `R°`, weight-preserving section cycles end in pure
  powers, so `Q^∞ ⊆ {b^{55j}, α^{55j}, β^{55j}}`.
- The relations `σ^k(α)^{11}` keep the fixed section `ω_α^{11}` at `1^k`, and it is
  nontrivial in `Z/55 * Z/55`. So `R°` is not finitely presented.
- The explicit inclusion also fails: `σ(R2(C)) ∉ ⟨⟨Q_0⟩⟩`, witnessed by level-3 sections
  mapped to `S_5`. So the L-presentation tower is strictly increasing.

*Dead* for `R°`. The argument is not homological. It shows that the descent which made
the L-presentation exact also forces non-finite presentation. A finitely presented
`R` needs a stable relator that is not a pure power: a relation on
a weight-preserving section cycle that mixes state letters, or state letters with root
permutations.

**September 18: the retract criterion, and pure loops are never finitely presented.** See
`pure-loop-self-replicating-groups-are-not-fp`.

- A fully self-replicating `G` is finitely presented iff it is a retract of the stable
  presentation `F/⟨⟨Q^∞⟩⟩`. The splitting is the section-at-`1^k` map `T_k`.
- `G` is one-ended, so by Kurosh no free splitting of `F` into two factors of proper image
  can carry `Q^∞`.
- For unit-weight recursions whose weight-preserving section cycles are pure loops (a finite
  screen), the stable relators are pure. So `Γ = Γ_st * Γ_rt`, and `G` is not finitely
  presented.

This gives a second proof for `R°`. It is new for the separated-loop host `R'`, which H_1
had left open, and for the decorated-loop host `R_γ`, after a Nielsen move. Whether their
Tits hosts are finitely presented is open. An earlier version said no, from a false lemma
(Attempt 8, correction).

*Dead* for every pure-loop design of a finitely presented `R`. Such an `R` needs stable relators
that mix letters of different root image in every free basis. It would also be a finitely
presented branch group, which is the open Bartholdi–Grigorchuk–Šunić question. So the
Tits route with a finitely presented `R` is at least as hard as that question.

**September 18: same-point loops reduce to loop-graph words.** See
`same-point-loop-recursions-reduce-to-loop-graph-words`.

- Assume (U), and that every weight-preserving section cycle is a self-loop. Then every
  stable relator is a section of a cycle word of a finite loop graph `Γ_1` on `X`.
- So finite presentation is decided by finitely many explicit power relators `Q_E`:
  - a forest, or infinite-order cycle words, gives "not fp";
  - otherwise a Kurosh splitting of `Q_E` into blocks of proper image gives "not fp".
- In a 62,500-member `M_11` family, with two letters looping at the same point and
  generating root permutations, everything is killed except the 472 linear bouquet
  recursions (`R''`-type).

*Dead* for the expectation that such same-point designs break (A') and (C'') in every basis.
In the bouquet case the rooted Nielsen move `s ↦ A s B` puts both root permutations in
`Stab(z)`. What remains there is the ray-loop subgroup at `z^∞`.

**September 19: the 472 linear bouquet recursions by their ray-loop group.** See
`linear-bouquet-recursions-ray-loop-and-contraction`.

- The ray-loop hypotheses hold, and the only loop group is `H = ⟨S, T⟩` at `z^∞`, embedded in
  `B ≀_{X∖z} F` with `B = ⟨α, β, t⟩` contracting.
- Lemma C: `G` is contracting iff `H` is finite. Finite `H` therefore kills `G` (contracting and
  regular branch over itself). This kills 108 recursions: 27 commuting ones with finite
  orders and 81 by an exact presentation certificate of `H`.
- Lemma G (germ character): `b_1(G) = b_1(H) ≤ 1`. The 20 commuting recursions with `S` of
  infinite order have `H ≅ Z × C_k` (fp), `b_1(G) = 1`, and are not `FP_10`. They are amenable
  and not contracting, and no current obstruction decides their finite presentability.

*Open*: 364 recursions (20 commuting survivors, 212 non-commuting with `H` infinite,
132 undecided). No finitely presented member.

**September 19: the linear bouquet recursions split over a finite group, so none is finitely
presented.** See `linear-m11-bouquet-recursions-are-not-finitely-presented`.

- New obstruction (item 1). Let `G` be fully self-replicating. Suppose its stable relators
  lie in two free factors `F_1` and `F_2` of `F` that share a sub-basis `B_0`, and suppose
  `ρ(F(B_0))` is finite. Then the stable presentation is an amalgam over a finite group.
  One-endedness puts the retracted copy of `G` in a vertex group, so `ρ(F_i) = G` for some
  `i`. If neither factor maps onto `G`, then `G` is not finitely presented. This extends
  the free-splitting (Kurosh) obstruction, which is the case `B_0 = ∅`.
- For every two-letter bouquet under (U) and (L1), the stable relators are sections of words
  in `F(S, T)`. Such sections lie in `F(S, T)` or `F(a, e, T)`, and `ord T` is finite
  because `t` is bounded. So none of these recursions is finitely presented.
- This decides the step's case 468, all 20 commuting survivors (`H ≅ Z × C_k`), and the
  remaining 344 open cases. All 472 linear bouquets are therefore not finitely presented.
- The whole 62,500-member M_11 family now has no finitely presented member.

*Design rule*: a finitely presented group `R` of this kind needs one of three
things: three or more state letters, a section of weight at least 2, or a two-letter section
cycle. In each case the aim is that no finite-order loop has a section-closed letter block.

**September 19: the amalgam obstruction extends to infinite edge groups and to polynomial
recursions with any number of letters.** See
`unit-weight-polynomial-recursions-split-over-loop-edges`.

- *Lemma T* replaces one-endedness. Let `G` be fully self-replicating with a perfect,
  transitive root group (such as `M_11`). Then every `G`-tree without inversions has a
  vertex fixed by `G`, or an edge stabilizer that contains a coordinate copy `ι_y(G')`.
- *Tree-of-factors obstruction.* Suppose the stable relators lie, up to conjugacy, in the
  vertex factors of a tree of free factors of `F`, no edge factor maps onto a group
  containing `ι_y(G')`, and no vertex factor maps onto `G`. Then `G` is not finitely
  presented. The edge images may be infinite; the bouquet node needed them finite.
- *Polynomial loop star.* This covers M_11 recursions with unit-weight sections (U) and
  polynomial activity (Poly), with any number of letters and with section cycles such as
  `s → t → s^{-1} → …`. The stable relators live in the lower-degree letters or in the
  loop-graph components. The lower-degree centre maps into `Pol(d − 1)`, so it is proper
  automatically. A component is harmless when its lower loops form a forest and its
  rank is at most 1 (free split), or when its edge is small and its loop group is proper.
- *Screen.* The screen covered 16,384 three-letter M_11 recursions in four families: chain,
  fan, section cycle `s ↔ t`, and signed cycle. It killed 15,011 of them exactly, including
  367 whose edge loops have no finite order `≤ 60` (so the bouquet obstruction cannot touch
  them). The 1373 survivors all fail only (b). Each has a non-free loop component
  containing `s, t, u` whose loops are transitive on levels 1–3, and in the 48 inspected
  cases the level-2 image is full `M_11 ≀ M_11`. These are the first candidates on which the
  amalgam argument genuinely fails, provided the loops generate `G`. The example is chain
  with `(ps, pt, pu) = (a, a, e)` and no decorations.
- Nontrivial loops are never finitary. So the bouquet node's design rule ("no finite-order
  loop with a section-closed letter block") does not describe the obstruction.

*Design rule (replaces the September 19 bouquet rule)*: a finitely presented unit-weight
polynomial group `R` needs a loop-graph component with `rank π_1 ≥ 2`, or a cycle of lower
loops, that contains a top-degree letter and whose loops generate all of `G`. The other
ways out are leaving (U), with a section of weight at least 2, or leaving (Poly), with
exponential activity.

**September 19: the 1373 loop-star survivors are dead, by homology; the loops of the first one do generate G.**
See `m11-loop-star-survivors-are-not-finitely-presented`.

- *The (γ)-case is real.* In the chain survivor with root words `(a, a, e)`, the loops
  `s, t, u` generate all of `G`. The stabilizer sections are all of `G`, and a commutator of
  loops is a coordinate element, so the loop group contains `∏_x ι_x(G')`. It also maps onto
  `Z^{33} ⋊ M_11`. So the loop-star leaf maps onto `G`, and no splitting argument separates
  this recursion.
- *But `H_1(G) = Z^3`.* A new linear descent theorem shows that an exponent-sum functional
  `λ` survives every relation when three conditions hold:
  - `λ(M^p − I)` lies in the span of the functionals already found;
  - `λ` kills the closed loop-graph walks fixed by `M^p`;
  - `λ` restricts to a valid functional on the lower letters.

  The theorem applies to unit-weight polynomial recursions under a mild uniqueness
  condition (T_p). Its key point is that stable relators spell closed walks in the
  loop graph.
- *All survivors.* Exact linear algebra on all 1373 survivors gives `b_1 ≥ 1` in every
  case:
  - `b_1 ≥ 3` for 637 chain survivors;
  - `b_1 ≥ 2` for 673 survivors;
  - `b_1 ≥ 1` for the other 63 (fan, cycle, scycle).

  By `fully-self-replicating-fp2-groups-have-odd-cyclic-h1`, none is `FP_2`. All 16,384 screened
  three-letter M_11 recursions are therefore not finitely presented. This does not decide their
  Tits hosts.

*Design rule (adds to the September 19 loop-star rule)*: a finitely presented unit-weight
polynomial group `R` needs `Λ_S = 0`. Every exponent-sum functional must be killed by closed
loop-graph walks whose letter sums are fixed by `M^p`. This is on top of escaping the
loop-star obstruction. Screen with `descent.py` first; it is cheap.

## A strictly easier subproblem, unsolved

If a maximal proper normal `M <| Gamma` could be chosen *recursively
enumerable as a normal subgroup* relative to a finite presentation of
`Gamma`, then `Gamma/M` would be a finitely generated computably presented
simple group with decidable word problem — not finitely presented, but an
effective simple envelope produced directly from the construction.  The
obvious effective-Zorn attack needs to decide `<<M, x>> ∩ S = 1`, and the
clean criterion of `proper-normal-subgroups-miss-the-normally-generating-core`
(`N` proper iff `N ∩ S = 1`) is not effective in the required direction.

## August 2026 property-(T)-free normalization

`bht-trivial-normal-intersection-envelope`, imported from
Fournier-Facio--Wu--Zaremsky Appendix A, shows that the near-solution does not
intrinsically need the Chatterji--Kassabov property-`(T)` envelope.  Every
finitely generated solvable-word-problem group embeds in a finitely presented
`P` while missing **every** proper normal subgroup of `P`; equivalently every
nontrivial quotient of `P` preserves the input.  Thus the simple-core survival
part is a theorem in a property-`(T)`-free form.  The remaining obstruction is
unchanged and exact: a maximal kernel supplied by Zorn need not be finitely
normally generated, so its simple quotient need not be finitely presented.

## September 8: the canonical coset repair fails for every quotient

`ck-quotient-corner-has-infinite-bi-index` strengthens the direct-corner
obstruction: every nontrivial quotient retains a root subgroup isomorphic
to the additive group of the infinite quotient ring at its elementary
level, and that subgroup supplies distinct simple-core double cosets.
Marked covers inherit infinite bi-index by the surjection of double-coset
sets. Finite-index enlargements of the stabilizer cannot repair it either.

This refutes `ck-quotient-coset-repair` and disables
`boone-higman-via-ck-quotient-cosets`. Other embeddings and infinite
stabilizer enlargements remain candidates. The maximal-simple-quotient
route does not require finite bi-index and remains open.

The GPU pilot is an operational experiment attached to this goal, not a
mathematical prerequisite or a proof of any route. Its artifact records the
$20 spending cap, the provider's GPU-quota rejection, and the prepared neural
proposal/checker pipeline. Positive Lean calibration subsequently passed
on a cached remote CPU runner; the separate preflight artifact records
the exact scope and connects its normalization lemma to the quotient proof.
The dedicated research workflow checks source syntax, the exact `S3`
counterexample used as a negative control, and Cairn's graph structure.

## September 8: the ring route needs a projective target

`ring-simple-envelope-characteristic-obstruction` refutes the unrestricted
finite-fullness premise using `Z/6Z` and characterizes which coefficient
rings admit abstract simple unital envelopes. Integral group rings pass
that test, but the construction supplies no finite presentation.

`rank-four-elementary-center-obstructs-simplicity` shows that `EL_4(L)`
cannot be the proposed simple group whenever `L` contains `Z`: it contains
the proper central subgroup `{I_4,-I_4}`. The repaired conditional route
`boone-higman-via-projective-ring-host` proves the simple core survives
projectivization. Its missing hypothesis explicitly asks for a finitely
presented, simple projective target. That existence problem remains open.

## September 8: finite presentation belongs to the Steinberg cover

`steinberg-finite-presentation-and-kazhdan-theorem` pins the imported
finite-presentation result to `St_4(U)`. It does not make `EL_4(U)`
finitely presented. `finite-marking-normal-generator-cover` proves that
finitely many added relators preserve a finitely presented marking and
force the prescribed normal generator while retaining a map to the matrix
group. Applied to the Steinberg source, this gives
`ck-steinberg-marked-cover`.

The maximal-kernel route remains valid for this finitely presented cover.
The matrix level-ideal screen cannot automatically be applied to its
arbitrary maximal kernels. The quotient-and-cover double-coset obstruction
still applies in its stated scope, independently of finite presentation
of the matrix group. No finite normal generating set for a maximal kernel
has been supplied.

## September 8: a coset repair must come from the covering kernel

`ck-cover-quotient-kernel-dichotomy` settles the scope of quotients that
escape the matrix map. Write `K=ker(Gamma->EL_4(U))`. Any proper quotient
`Gamma/M` in which the inherited core has finite bi-index must satisfy
`Gamma=MK`; equivalently K surjects onto the whole quotient. For maximal
M this is the alternative to containing K and descending to a simple
matrix quotient. No suitable quotient of K has been constructed, and no
finite normal generating set for M follows from this dichotomy.

## September 8: projectivization retains the presentation requirement

`projective-elementary-fp-kernel-criterion` gives an exact version of the
ring host's finite-presentation clause. It requires finite normal
generation of the unstable Steinberg kernel and finite generation of the
elementary center. A finitely generated group with finitely presented
central quotient is itself finitely presented, so passing to the
projective group does not repair failure of elementary-group finite
presentation. The ring-host route now uses the equivalent generating-data
formulation. Projective simplicity also forces the ring itself to be
simple. Neither the required generating data nor a universal host has
been constructed.

## September 8: an explicit positive cyclic shift compiler

`zigzag-cyclic-shift-envelope-is-finitely-presented` identifies a concrete
E_nu(Z) as an index-12 subgroup of E_4. Its finite presentation follows
from the four-ray Houghton group's finiteness theorem. The universal
infinite-input compiler remains open.

The same analysis shows a limit on testing enumerations by finite point
values: for Z every finite prescription extends to both a finitely
presented envelope and a non-finitely-presented one. The positive example
works because a global four-ray rule controls the relations. No analogous
global rule has been supplied for arbitrary decidable inputs.

The finite-ray generalization is now classified by
`finite-ray-shift-envelopes-require-virtually-cyclic-input`: it is possible
exactly for virtually cyclic inputs. In particular, Z^2 cannot be handled
by merely increasing the number of periodic rays. Its regular enumeration
also has unbounded generator displacement, as quantified by
`regular-enumeration-displacement-bounds-growth`. The shift route remains
open with these construction restrictions recorded explicitly.

## September 8: the universal computable-core automorphism upgrade fails

`relative-automorphism-fp-host-reflects-base-presentation` proves that a
finitely presented subgroup of Aut_G(G*F_n) containing the canonical
translation copy of a finitely generated G forces G itself to be finitely
presented. The proof lifts finitely many automorphisms, their inverses,
and their presentation relators using only finitely many base relators.

For MIF simple cores the evaluation action is faithful. Thus its action
image is finitely presented exactly when the core already is. The regular
cyclic twisted Brin--Thompson group supplies an infinite, decidable,
finitely generated simple MIF core which is not finitely presented.
This refutes `bffhz-action-image-is-finitely-presented` as universally
stated here and disables `boone-higman-via-bffhz-action-image`.

The published BFFHZ Question 3.2 assumes a finitely presented core and is
not answered by this counterexample. Selecting special non-MIF cores or
using other actions is not excluded. No proof or disproof of Boone--Higman
follows from this obstruction.

## September 8: a new wreath-product source needs a projection repair

The source audit in
`research/artifacts/boone-higman-wreath-projection-audit-2026-09-08.md`
examines arXiv:2609.01868v1. Its proposed finite-presentation proof appeals
to a coefficient-forgetting projection toward another Cantor full group.
`cantor-prefix-subgroup-detects-every-normal-kernel` rules out a map
which both kills a nonidentity localized coefficient and preserves the
prefix subgroup faithfully. The coefficient projection of an ordinary
wreath product does not supply such a full-group map.

If the intended projection is only on a localized coefficient subgroup,
it exists but cannot detect the exponents of the lamps it kills. The audit
separates these interpretations explicitly.

This is a proof-step obstruction, not a counterexample to Theorem D of
that source. Its finite-presentation conclusion has not been imported as
an established premise. A repair would need to derive cancellation of all
lamp coordinates from the finite relations directly. No such repair has
been supplied here.

## September 8: retain the shell stabilizer in a larger presented group

`shell-coset-induction-preserves-core-freeness` allows an abstract
finitely presented overgroup Gamma of E_nu: keeping H=(E_nu)_p
gives a faithful Gamma/H action with finitely generated point
stabilizers. The remaining type (A) condition is finite bi-index
of H in Gamma. The route `boone-higman-via-shell-stabilizer-overgroups`
therefore permits E_nu itself to remain non-finitely-presented.
Its universal host hypothesis remains OPEN.

Ordinary presentation embedding theorems do not settle that
hypothesis. `shell-finite-biindex-hosts-require-large-intersections`
forces the shell envelope to meet every conjugate infinitely;
proper almost malnormal hosts fail. Separately,
`cantor-prefix-markings-compute-clopen-action` reconstructs an
existing spatial overgroup action from a recursive presentation
and a marked standard V. This supplies an effective action test
once the action exists, not an existence theorem for such a host.

The positive terminated-digit embedding does not supply this
retained-stabilizer host either: `terminated-digit-host-has-infinite-shell-biindex`
constructs infinitely many double cosets in H_(h,r), distinguished
by the number of collapsed fibers met by the image of the fiber
over p. The obstruction persists in larger groups containing that
host, while its finitely presented simple embedding remains valid.

The next construction enlarges the stabilizer in that same digit
host. `terminated-digit-fiber-stabilizer-repairs-shell-action`
proves that the full setwise fiber stabilizer K is finitely
generated and core-free, with exactly h+3 double cosets. Its
intersection with the shell envelope is the original point
stabilizer S, and [K:S] is infinite. Thus the obstruction for S
is bypassed by an actual larger stabilizer in this restricted model.

The route `boone-higman-via-enlarged-shell-stabilizers` permits such
enlargements for arbitrary perfect decidable inputs. Its universal
permutation-extension hypothesis is still OPEN; the arithmetic
example does not make a rational host available for all inputs.

## September 12: Leavitt tensor hosts

`leavitt-tensor-hosts-acyclic-steinberg-and-fp` transfers Khanh's
acyclicity and Steinberg comparison from `L = L_(F_2)(1,2)` to
`B ⊗ L` for every simple `B` with `K_1(B ⊗ L) = K_2(B ⊗ L) = 0`.
- If `B` is finitely presented, the unit group is finitely presented.
- If `B` is central simple, the unit group is simple
  (`central-simple-leavitt-tensor-unit-groups-are-simple`).

Ara--Cortiñas show that `K_*(L ⊗ L)` vanishes. Two results follow.
- `leavitt-square-unit-group-is-fp-simple-and-acyclic`: a second
  finitely presented simple Leavitt unit group.
- `char-two-surface-linear-groups-satisfy-boone-higman`: the finitely
  generated linear groups over characteristic-two fields of
  transcendence degree at most two satisfy the conjecture.

The full characteristic-two linear class is the new root
`char-two-linear-groups-satisfy-boone-higman`, blocked at
`leavitt-tensor-powers-have-trivial-k-theory`.

The same host theorem gives the route
`boone-higman-via-central-simple-leavitt-tensor-host`. Its one open
premise is `decidable-group-algebras-have-fp-central-simple-hosts`:
each decidable group algebra must embed in a finitely presented
central simple algebra whose Leavitt tensor has trivial `K_1` and
`K_2`.

Unlike `boone-higman-via-projective-ring-host`, this route needs no
finite normal generation of a kernel. The Steinberg kernel over
`B ⊗ L` is trivial by Khanh's comparison criterion.
