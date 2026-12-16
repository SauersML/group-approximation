---
rg: 2
id: gottschalk-surjunctivity-conjecture
kind: claim
title: Every group is surjunctive on every finite-alphabet full shift
root: true
goal: true
refuted_by:
  - brin-thompson-2v-nonsurjunctive
  - higman-group-nonsurjunctive
  - kun-thom-wreath-lamp-quotient-nonsurjunctive
  - deligne-triple-cover-nonsurjunctive
  - kun-thom-clifford-cover-nonsurjunctive
  - strict-automaton-on-lattice-in-product-of-trees
  - some-finite-field-leavitt-unit-group-nonsurjunctive
  - projective-ternary-leavitt-group-nonsurjunctive
  - ternary-leavitt-unit-group-nonsurjunctive
  - leavitt-unit-group-nonsurjunctive
  - some-group-is-not-surjunctive
distinct_from:
  gottschalk-surjunctivity-fixed-two-generator-tester: that establishes a reduction to one group; this is the universal conjecture itself, which is false.
  leavitt-unit-group-nonsurjunctive: that seeks one counterexample and would refute this universal positive goal; it is not a positive proof prerequisite.
artifacts:
  - notes/GOTTSCHALK_RESEARCH_2026-09-07.md
  - research/artifacts/gottschalk-information-transport-pinning-control-2026-09-08.md
  - research/artifacts/gottschalk-row-column-deficit-measure-control-2026-09-08.md
  - research/artifacts/gottschalk-injective-image-uniform-gibbs-bridge-2026-09-08.md
  - research/artifacts/gottschalk-quadratic-block-elimination-2026-09-08.md
  - research/artifacts/gottschalk-virtually-abelian-guard-stratification-2026-09-08.md
  - research/artifacts/gottschalk-polycyclic-guard-rank-extension-2026-09-08.md
  - research/artifacts/gottschalk-surjunctive-guard-finite-intersection-proof-2026-09-08.md
  - research/artifacts/gottschalk-off-guard-quadratic-elimination-2026-09-08.md
  - research/artifacts/gottschalk-tarski-common-factor-residual-controls-2026-09-08.md
  - research/artifacts/gottschalk-common-factor-coset-collisions-2026-09-08.md
  - research/artifacts/gottschalk-stable-three-factor-reduction-2026-09-08.md
  - research/artifacts/gottschalk-recipient-affine-normal-form-and-fiber-obstruction-2026-09-08.md
  - research/artifacts/gottschalk-tarski-operand-reversal-exclusions-2026-09-08.md
  - research/artifacts/gottschalk-exact-quadratic-derivative-collision-criterion-2026-09-08.md
  - research/artifacts/gottschalk-central-odd-norm-conjugacy-direct-finiteness-2026-09-08.md
  - research/artifacts/gottschalk-noncentral-order-three-axis-corner-2026-09-08.md
  - research/artifacts/gottschalk-noncentral-norm-feedback-rigidity-and-corner-equivalence-2026-09-08.md
  - research/artifacts/gottschalk-unrestricted-order-three-odd-parity-obstructions-2026-09-08.md
  - research/artifacts/gottschalk-directed-quadratic-intertwiner-rigidity-2026-09-08.md
  - research/artifacts/gottschalk-balanced-invariant-code-finite-exclusion-and-infinite-prefix-control-2026-09-08.md
  - research/artifacts/gottschalk-balanced-triangular-invariant-scalar-code-construction-2026-09-08.md
  - research/artifacts/gottschalk-controlled-symmetry-linear-code-extension-and-complement-collision-2026-09-08.md
  - research/artifacts/gottschalk-finite-support-reversible-completion-of-invariant-code-2026-09-08.md
  - research/artifacts/gottschalk-prefix-symmetry-group-elementary-amenability-2026-09-08.md
  - research/artifacts/rf-lamp-wreath-surjunctivity-2026-09-11.md
---
**REFUTED (2026)** by `some-group-is-not-surjunctive`. The one-sided inverses of Mghirbi and Douglas (OpenAI for `p =
2`) in `F_p[G]` give linear automata that are injective and not surjective. The conjecture fails at every alphabet
size from two on (`one-host-fails-surjunctivity-at-every-alphabet-size`). What remains is which groups are
surjunctive. The named hosts below are still undecided. The text below was written while this was open.

For every group G and every finite nonempty alphabet A, every injective
cellular automaton tau:A^G -> A^G is surjective. An empty alphabet gives
the trivial empty configuration space and causes no additional case.

A cellular automaton means a continuous equivariant self-map of the full
shift, equivalently a map given by a finite memory set and a local rule.
The topology is the product of the discrete alphabet topologies. A proper
invariant subshift cannot replace the full shift in this statement.

This records the positive goal requested on 2026-09-07. Neither the
repository's nonsofic-group constructions nor a completed dependency
reduction settles it. Its negative Leavitt lane remains separate; a
counterexample there would refute this claim.

## Attempts

**Positive permanence beyond soficity (2026-09-11).**
`rf-lamp-wreaths-over-surjunctive-bases-are-surjunctive` proves that
`A wr_X G` is surjunctive for every residually finite lamp `A`, every
`G`-set `X` and every surjunctive `G`. Its proof transplants an injective
automaton to the coset spaces that remember lamp classes at finitely many
marked sites. There the rule is uniform off strata that are right cosets of
point stabilizers. Composing with slicewise inverses in order of cardinality
leaves the identity off finitely many right cosets of one stabilizer
intersection. A coset-region lemma turns that remainder into an automaton over
the intersection, which is a surjunctive subgroup.

Consequences: `kun-thom-nonsofic-wreaths-are-surjunctive`, and the root
`surjunctive-nonsofic-group-exists`, a negative answer to Bowen--Chapman's
question whether surjunctivity characterizes soficity. This is a class
theorem, not the universal goal. The binary Leavitt unit group is not in the
class. Any counterexample must avoid permutational wreath products with
residually finite lamps over a surjunctive base.

The same proof needs only a finitary site structure on a split kernel:
residually finite site projections, translated supports, and stabilizer
invariance (`finitary-split-extension-surjunctivity-permanence`). It
therefore also covers every group double `G *_Gamma G` of a surjunctive `G`
(`doubles-of-surjunctive-groups-are-surjunctive`). In particular the
nonsofic Kun--Thom doubles are surjunctive
(`kun-thom-group-doubles-are-surjunctive`). Counterexamples must also avoid
these doubles. General amalgams, non-split extensions, the Leavitt unit group,
Thompson's `V` and the Fournier--Facio group remain outside the method.

The finite-observable approach now yields the quantitative criterion
split-ca-defects-force-linear-observable-rank: a strict encoder has a
positive defect seed generating a tower of dimension n delta. It does
not furnish an upper bound contradicting that growth.
reversible-xor-has-linear-observable-rank disproves the proposed universal
sublinear bound, even for the unique decoder of a bijective automaton.
Another invariant must distinguish defect growth from reversible growth.

The fixed-test-group route below uses the existing reduction honestly:
surjunctivity of the test group itself remains an open prerequisite.

The second attack proves split-decoders-have-generic-cantor-fibers. A
strict encoder forces every local decoder to erase a finite perturbation
and have a Cantor subset in every transitive output fiber. The new route
therefore asks for a decoder with just one countable transitive fiber.
No such universal countability result has been proved. In particular,
large topological fibers do not force positive conditional entropy for
the measure supported on the chosen section; the artifact gives a
rectangular counterexample to that inference.

The quantum extension attack now has exact obstruction bounds in
split-ca-quantization-has-sharp-defect. Compression by the encoder's
isometry is local and unital completely positive, but a strict encoder
would give it a norm-one multiplicative defect and put its range
projection at distance 1/2 from the quasilocal algebra. The universal
extension to a unital homomorphism on full matrix observables remains
an open prerequisite. Locality alone does not supply multiplicativity.

The information-transport attack's proposed exact row identity is false,
even for a reversible two-track involution. A degree-64 tree parity shear
with fully iid source and output pins has a discontinuous conditional
entropy for an interval of source-pin densities; finite-exhaustion reveal
accounting misses a uniformly positive atomic contribution. The artifact
gives the exact posterior reduction and proof. This rules out eliminating
all singular information mass as the universal positive argument. A
comparison of the missing row and column contributions remains open and
does not establish surjunctivity here.

The singular row and column deficit measures also have no universal
local ordering: the reversible control gives opposite strict signs on
transposed rectangles in the two pin densities. Their total difference
is exactly the still-unproved percolative-entropy lower bound. The new
control excludes assigning each local deficit a favorable sign; it does
not refute a possible global comparison using cancellation or transport.

The Gibbs bridge proves that the image of an injective CA carries a
unique uniform Gibbs measure, finite dependence, and exact completion
counts `N_Y(E,c)=|A|^|I_E| b_E(c)`. The residual integer counts input
boundary assignments. An overlapping-pair encoding gives a proper
image with all these properties when the output alphabet is larger.
At equal alphabet, no argument removes the boundary loss or licenses
replacement by a forbidden output pattern. This bridge therefore
leaves the headline surjunctivity question open.

The quadratic-feedback attack proves positive exclusions for arbitrary
bipartite operand graphs, target-multiplicative systems without same-track
quadratic terms, and nearest-two cyclic feedback of every length. A
generalized two-block lemma supplies the common argument. The artifact
also excludes every scalar two-term selector by explicit collision or
reduction to a finite memory subgroup, and gives mixed-triangle controls, including
a track-shift conjugate with distinct spatial pairs that resists the
specified initial elimination moves. The unrestricted conjecture remains
open; escaping those moves is not an injectivity or strictness proof.

The support-preservation argument now covers every surjunctive guard
subgroup: injectivity forces surjectivity when configurations supported
in unions of its cosets stay in those unions. Only finitely many
intersections of the original mask stabilizers can arise. A finite
poset of their commensurability classes replaces the earlier rank
induction, and Neumann's finite-coset avoidance theorem removes the
amenability restriction in isolation. Uniform local recoverability is
preserved throughout cancellation. It is enough that the subgroup
generated by the guard's finite memory addresses be surjunctive.
This includes free guards as well as the preceding abelian and
polycyclic cases. The unrestricted ambient group is not proved
surjunctive; the general conjecture remains open.
The conditional theorem and its proof route are recorded as
`surjunctive-guard-subgroups-force-surjectivity` and
`finite-coset-intersection-elimination-proves-guard-transfer`.

A separate elimination theorem needs no surjunctivity assumption on
the guard when exactly one operand of each quadratic monomial lies
in it. Finite unions of guard cosets become recipient color blocks
in a compact invariant coefficient space. The block argument keeps
the coloring fixed and proves uniform locality of each inverse.
For `x+x_r x_(rt)+x_s x_(st)`, a strict candidate must consequently
have every one-from-each-pair guard generate the whole memory group.
Satisfying that condition is not an injectivity proof.

The full family `F=x+(1+R_t)R_s(x R_t x)` is now excluded over every
group: injectivity implies surjectivity. Infinite or even-order t
gives a bipartite operand graph; finite odd order gives an explicit
coset collision unless the memory subgroup is abelian. The Tarski
instance passes the earlier mask and coloring controls and still
has a finite collision. This closes that specified nonlinear family,
without asserting surjunctivity of the Tarski group or arbitrary CA.

The common-factor result extends to every outer actor `u` in `<t>`
for `F=x+(1+R_u)R_s(x R_t x)`. In the finite odd-order case,
injectivity forces either `u in <s>` or the memory subgroup `<s,t>`
to be finite abelian. For arbitrary `u`, a five-exclusion coset
witness gives further explicit collisions; it does not prove the
remaining rules injective. This family theorem is recorded in
`common-factor-power-actor-ca-are-surjunctive`.

A universal reduction is now recorded in
`stable-three-factor-reduction-proves-gottschalk`: add identity tracks
and compose with reversible local shears to reduce every finite-alphabet
CA to sums of products of at most three unary lookup factors over
`Z/qZ`. This preserves both injectivity and surjectivity in both
directions. Over finite fields there is also an ordinary cubic
polynomial version. The prerequisite
`three-factor-finite-alphabet-ca-are-surjunctive` is still open;
the existing block elimination theorems do not cover this universal
class. The reduction therefore does not close the headline goal.

The further universal normal form `H(x,u)=(x+u,F(x)-x-u)` puts
every output's nonlinearity on the opposite block while giving it
constant coefficient +1 or -1 on its own recipient track. The exact
fiber identity `H^-1(z,w) ~= F^-1(z+w)` shows that these properties
retain the full problem. Isolating a preserved certificate gives
fibers that are translates of F; none is known bijective independently.
The new prerequisite `recipient-affine-three-factor-ca-are-surjunctive`
is open. The artifact also excludes obtaining an invariant coordinate
fiber by constant linear two-track changes while retaining recipient
affinity for a non-affine rule.

In the conditional Tarski common-factor example, operand reversal
excludes two of the four residual mechanisms. At most two actors
remain for fixed noncommuting s,t, with exact subgroup relations in
the new artifact. They are necessary cases still to be tested, not
injective maps or counterexamples.

The quadratic difference equation now has an exact criterion for
every shared shift t, including orders one, two, and infinity.
For F=x+A(x R_t x) with arbitrary linear CA A, a collision exists
exactly when a configuration q yields nonzero delta=Aq and satisfies
the stated local compatibility and finite-cycle parity conditions.
Orbit recurrences then construct the two inputs. The criterion
also proves that the simplest one-subgroup mask cannot work in one
remaining Tarski case. An admissible nonzero q for either unresolved
case has not been constructed. The proved criterion is recorded in
`quadratic-shift-differences-have-exact-orbit-criterion`.

For each fixed Gamma, surjunctivity of the full family x+A Q_t on
Gamma x C_3, with arbitrary scalar linear A, is exactly equivalent
to direct finiteness of F_2[Gamma]. A local parity-majority involution
and two-block elimination prove sufficiency using only scalar direct
finiteness. The norm subclass proves necessity. This is recorded in
`central-c3-quadratic-surjunctivity-iff-direct-finiteness`;
neither side is established for arbitrary Gamma.

For any odd n>=3, the narrower central norm rules F_B=x+(B-I)E Q_t
on Gamma x C_n are explicitly conjugate to B on the parity coordinate
and identity on the other coordinates. This conjugacy preserves
composition and decoder identities. Finite central blocks also encode
arbitrary matrix rules on enlarged groups. The all-odd-cycle result
is recorded in `central-odd-norm-quadratic-ca-are-conjugate-to-linear`.

For an arbitrary order-three element, the feedback preserving the
invariant triple subspace is surjunctive exactly when the corner
eF_2[G]e, e=1+t+t^2, is directly finite. When <t> is normal, all
linear feedback qualifies and the corner is F_2[G/<t>]. This is
recorded in `order-three-axis-feedback-surjunctivity-iff-corner-finiteness`.
For nonnormal <t>, injectivity on the linear axis alone does not
justify compressing it back to that axis: a finite order-18 control
disproves that intermediate inference. The control itself is
noninjective; the unrestricted nonnormal case remains unresolved.

The nonnormal norm-feedback subclass x+aE Q_t now has an exact
criterion without assuming preservation of the invariant subspace.
Injectivity forces the compressed corner map B=e+eae to be injective.
If B is bijective, a shortest-cycle or finite-path argument forces
the off-axis map (1-e)ae to vanish, making the quadratic rule
conjugate to B plus identity. Consequently any strict injective
norm rule explicitly produces the strict injective scalar linear
rule I+EaE on the same group. This is recorded in
`noncentral-norm-feedback-surjunctivity-iff-corner-finiteness`.
The missing mechanism for unrestricted nonnormal feedback must
involve its additional action on the even-parity subspace.

For unrestricted scalar feedback, the odd-parity subshift now
has an exact collision criterion. If EAE=0, a directed-path
argument forces AE=0 under injectivity, and then proves
surjectivity without any ring hypothesis. On A_4, 2-transitivity
gives an explicit collision for every feedback with (I-E)AE
nonzero. These are recorded in
`unrestricted-zero-compression-feedback-is-surjunctive`.
For arbitrary A, injectivity also forces every fixed-parity
linear map v -> v+A((1+c)R_t^2 v) from ker E into the full
output space to be injective. Compressing those maps back to
one parity component is not justified. No theorem covers the
remaining unrestricted nonnormal feedback.

A direct encoding of the reversible two-track control is now
excluded in `quadratic-intertwiners-cannot-scalarize-triangular-feedback`.
The unbalanced triangular rule moves the unique Q-fixed point with
a singleton preimage fiber. Every injective zero-preserving scalar
binary cellular automaton fixes it, excluding arbitrary nonlinear
Q-preserving conjugacies. The argument also excludes injective
Q-preserving encodings into invariant codes when the transitive
target coordinate action commutes with Q.

For balanced triangular feedback F_A(x,y)=(x+A Q_t(y),y), A1=0,
the condition AE != 0 excludes full Q-preserving scalar conjugacies:
the intrinsic stratum of Q-fixed points with four preimages has a
proper nonempty fixed subset for F_A, while scalar shifts act
transitively on the corresponding target stratum. A separate
finite-source argument excludes arbitrary invariant-code encodings
for every nonzero balanced A: three intrinsically distinguished
Q-fixed points cannot all map to distinct scalar constants. In
contrast, an explicit infinite-source construction for A_4 x Z
with nonzero off-axis component gives a continuous Q-preserving
injection into a proper invariant scalar code over a countable
group Lambda, with reversible dynamics on that code. A separating
orbit of a two-component observable is obtained using prefix
centralizers and component permutations; see
`balanced-triangular-rule-has-an-invariant-scalar-code`.
Adjoining one controlled symmetry gives an enlarged group and an
exact two-term scalar linear-feedback extension, but a tetrahedral
complement collision proves that extension noninjective. This is
not a linear-span claim for the original group. The support group
has at most 192 elements; completing its projected code involution
by the identity on unused blocks now gives a zero-preserving
nonlinear reversible full-shift extension, recorded in
`balanced-invariant-code-has-a-reversible-full-shift-extension`.
An injective extension specifically of the form x+B Q_s remains
open as a reversible-control question. The stronger group audit now
closes the entire current prefix/permutation/controlled-diagonal
construction as a counterexample route: its source symmetry group
is elementary amenable, even when memory generates an infinite
subgroup. Faithful restrictions to finitely many non-u labels embed
each finitely generated subgroup into a known elementary amenable
orthant permutation group; see
`current-prefix-symmetry-group-is-elementary-amenable`.
Thus every finite-alphabet full-shift cellular automaton using
addresses from this group is surjunctive. Other source symmetries
are not classified, and the headline conjecture remains unresolved.
Independently, continuous affine Q-intertwiners only copy triples or make them
constant. Their proper nonempty globally fixed-coordinate set
excludes affine full and invariant-code encodings of the unbalanced
control even for arbitrary equivariant targets, without target
injectivity or zero preservation. Encodings that alter Q and
encodings into non-invariant codes remain outside the stated
obstructions.

Preserving Q is not itself incompatible with nonlinear scalar
reversibility: a conditional triple rotation on C_3 x C_2 is
an explicit countercontrol. However, no nontrivial rule x+A Q
can commute with Q, as the same artifact proves using the
translation stabilizers of its fibers. A proposed nonlinear
encoding therefore still needs a separate argument that its
conjugated rule has the required linear-feedback form.

**Decoder fibers, measured (2026-09-12).** The countable-fiber route is an
exact reformulation, not a weakening. The converse route
`countable-transitive-decoder-fiber-from-gottschalk` makes its prerequisite
equivalent to this goal, and the two routes form a deliberate cycle. The fiber
zero-one law now has an established measure form,
`strict-split-pairs-carry-positive-entropy-flip-lifts`. A strict split pair
carries an invariant factor-of-iid lift of uniform Bernoulli through the
decoder whose identity coordinate has conditional entropy at least
`log 2 / (|A|^|W| |WW^-1|)`. Over amenable groups a Følner average of this
bound recovers surjunctivity. Single-site fiber entropy contradicts nothing by
itself: `xor-lift-of-bernoulli-has-positive-fiber-entropy` refutes
`ca-bernoulli-lifts-have-zero-fiber-entropy` and kills
`gottschalk-via-flip-lift-and-zero-fiber-entropy`. Over `F_2` the
Ornstein--Weiss block map shows that no average works without using the section
`tau`. The missing ingredient is an averaged fiber-entropy bound that uses
`tau` and survives nonamenable boundaries. A cellular marker rule also gives infinitely many cellular sections and an equivariant injection of a decorated subshift into the full shift (`strict-split-decoders-have-infinitely-many-sections`). Over amenable groups that contradicts entropy monotonicity; over general groups no monotone invariant is known. Artifact:
`research/artifacts/decoder-fiber-flip-lifts-2026-09-12.md`.

**Three-factor normal form and the peeling criterion (2026-09-12).** An
independent re-derivation confirms the stable three-factor reduction group by
group and shows it is an equivalence.
`gottschalk-specializes-to-three-factor-class` and
`three-factor-class-specializes-to-recipient-affine` close the cycles, so both
open claims are the conjecture in normal form, not smaller targets.
`controlled-self-linear-feedback-ca-are-surjunctive` proves the peeling
criterion over every group and finite ring. An injective automaton is
surjective once some ordering of its track blocks makes each row, with the
earlier blocks set to zero, linear in its own block under controllers reading
only later blocks, with invertible constant part. This contains the 09-08
bipartite and target-multiplicative theorems. The recipient-affine normal form
fails the criterion under both orderings, so what remains is exactly offsets or
own-block nonlinearity that survive every ordering. Artifact:
`research/artifacts/three-factor-audit-and-controlled-feedback-2026-09-12.md`.

**No permanence route to the tester host (2026-09-12).**
`fixed-host-outside-sofic-permanence-closure` shows that the host `U` of the
fixed tester is not built from sofic groups by subgroups, directed colimits,
finitary split extensions, graph folds or LEF-lamp graph wreaths. `U` contains
the binary Leavitt unit group, a finitely presented simple nonsofic Kazhdan
group, and no member of that class contains such a group. So
`fixed-host-lies-in-sofic-permanence-closure` is refuted and
`fixed-host-surjunctive-via-sofic-permanence` is dead. Every landed
surjunctivity permanence theorem is one of these operations, so iterating them
reaches neither `U` nor the Leavitt unit group. A positive proof on the host has
to handle automata on a simple nonsofic Kazhdan group directly. Subgroup
heredity now has its own node, `surjunctivity-passes-to-subgroups`, and the dead
route names it as a prerequisite. Artifact:
`research/artifacts/fixed-host-permanence-closure-obstruction-2026-09-12.md`.

**Linear case over the Leavitt unit group (2026-09-12).**
`leavitt-inverse-defects-are-visible-or-invisible` proves that every Kaplansky
pair in `F_2[R^x]` is a group-element translate either of a lift of
`(s_0, t_0)` or of a pair in `1 + ker(pi)`, where `pi` is the evaluation onto
the Leavitt algebra. So the linear route into
`leavitt-unit-group-nonsurjunctive` comes down to exactly two lifting problems:
`left-invertible-lift-of-s0-in-leavitt-group-algebra` and
`leavitt-evaluation-kernel-unitization-not-directly-finite`. Killing both
proves `leavitt-unit-group-algebra-is-directly-finite`, and then every
injective `F_2`-linear automaton over `R^x` is surjective. The visible lifting problem is equivalent to finding lifts `a` of `s_0` and `b` of `t_0` with `b a` a unit of `F_2[R^x]`, and `b a - 1` nilpotent suffices. Its positive direction is gated by `binary-leavitt-unit-group-is-f2-linear-sofic`: `F_2`-linear soficity of `R^x` kills both lifting problems.

**Logical form (2026-09-12).** A group is not surjunctive exactly when some
pair of local rules satisfies the decoder identity on the realized forward
rectangle `S x M` and fails the reverse identity on `M x S`
(`surjunctivity-is-axiomatized-by-rectangle-clauses`). The identity passes to
coarser tables and its failure passes to finer ones. So the surjunctive groups
are exactly the models of decidably many universal sentences with equational
premises and conclusions, and existentially closed groups decide the
conjecture. The conjecture itself is the `Pi^0_2` sentence "for every strict
rectangle data `D`, some reverse coincidence follows from the forward relations
of the canonical host `P(D)`". By `surjunctivity-recognition-dichotomy`, either
every group is surjunctive, or surjunctivity of finite presentations is
undecidable and the nonsurjunctive finite presentations are not recursively
enumerable. On one host with decidable word problem the search stays
`Sigma^0_1`. None of this decides the conjecture. Artifact:
`research/artifacts/gottschalk-rectangle-clauses-and-recognition-2026-09-12.md`.

**Canonical table groups (2026-09-12).** A rule pair has a strict realization
in some group exactly when it is strict over the table group `U_E` of some
minimal forward-sufficient partition `E`
(`strict-automata-live-on-canonical-table-groups`). Every realization of `E`
receives a homomorphism from `U_E`, which only coarsens the reverse table, so no
choice of group helps beyond `U_E`. Forward partitions that Tietze-eliminate
triangularly give free table groups and bijective automata
(`triangular-forward-tables-force-surjectivity`). Every one-relator partition is
triangular, so a strict design needs a non-eliminable core of at least two
coincidences, and that core presents a nonsofic group. Artifact:
`research/artifacts/canonical-table-groups-for-automaton-designs-2026-09-12.md`.

**Invariant-output architecture (2026-09-12).** If the memory normalizes the
symmetry, an invariant-output automaton is a strict automaton on the quotient
memory group (`normalizing-invariant-output-descends-to-quotient`). Over `F_2`
the encoder needs a nonzero linear part and an odd number of invariant
monomials, and norm rules die (`invariant-output-rules-need-odd-invariant-monomials`).
A single-site sensitivity profile with a right symmetry of order divisible by the
alphabet size admits no decoder of any degree
(`right-symmetric-sensitivity-profile-admits-no-decoder`). Over `F_3` the
swap-averaging idempotent is a genuine group-algebra idempotent, and the corner
equation `c e b = 1` already holds in `L_(F_3)(1,2)`. Lifting it to
`F_3[L_(F_3)(1,2)^x]` would give an injective linear automaton with
swap-invariant output, hence a counterexample
(`ternary-leavitt-swap-idempotent-is-full`); the ternary Leavitt unit group is
now its own counterexample root, `ternary-leavitt-unit-group-nonsurjunctive`.
Artifact: `research/artifacts/invariant-output-descent-and-sensitivity-2026-09-12.md`.

**The operator-algebraic trace route is closed (2026-09-12).** By
`injective-ca-product-trace-zero-one-law`, for an injective automaton over an
infinite group the image measure either equals the uniform measure or is
singular to it: a strict image is null, because a Garden of Eden has infinitely
many disjoint translates. Every state extending the product trace takes the
encoder's range projection to 0 or 1, and the compression is tracial, or
multiplicative, exactly in the onto case.
`bijective-ca-preserve-uniform-bernoulli-measure` holds over every group. So the
matrix-observable prerequisite `injective-ca-pullbacks-extend-to-matrix-observables`
is the goal restated, and the converse route
`matrix-observable-extension-from-surjunctivity` makes a deliberate cycle. No
trace-level premise in the style of Kaplansky's characteristic-zero proof can be
an intermediate step. The missing count lives at per-site logarithmic scale,
where `strict-automaton-lowers-bernoulli-rokhlin-entropy` and the open
`bernoulli-rokhlin-entropy-maximal-for-every-group` act.

**Corrected tails (2026-09-12).** `surjectivity-reduces-to-offset-corrected-tails`
extends the peeling criterion to rows with surviving offsets, provided the row is
linear in its own block and the linear part is invertible for every value of the
later blocks. Solve the row for zero: the automaton is surjective exactly when
its corrected tail, the later rows evaluated at that solution, is surjective.
Such steps mix with the zero-offset steps. The recipient-affine normal form peels
in one such step to a copy of the original automaton. So offsets are not an
obstruction by themselves. The difficulty sits in the corrected tails, together
with own-block nonlinearity and non-invertible own-linear parts, which this move
does not reach. Artifact: `research/artifacts/offset-corrected-peeling-2026-09-12.md`.

**Rokhlin entropy route (2026-09-12).** A strict injective automaton on `q`
symbols with Garden-of-Eden window `Omega` gives every amplified uniform Bernoulli
shift `(A^k)^G` Rokhlin entropy at most `k(log q - delta/D) + log 3`, where
`delta = -log(1 - q^-|Omega|)` and `D = |Omega Omega^-1|`
(`strict-automaton-lowers-bernoulli-rokhlin-entropy`). The proof is
self-contained: independent markers code the missing pattern, and amplification
pays the marker cost. With Seward's imported per-group formula, the Rokhlin
supremum of a counterexample host is below `(floor(D log 3/delta) + 1) log q`
(`strict-automaton-bounds-rokhlin-supremum`). Maximal Bernoulli entropy passes to
subgroups and up finite index, and a deficit is witnessed by one finite
configuration of translates (`bernoulli-rokhlin-deficit-has-a-finitary-witness`).
So maximality is closed under directed colimits, and the tester host `U` decides
it for every group. `gottschalk-via-maximal-bernoulli-rokhlin-entropy` needs the
open claim `bernoulli-rokhlin-entropy-maximal-for-every-group`, which two routes
make equivalent to `every-group-has-positive-rokhlin-entropy-action`, and
`fixed-tester-surjunctive-via-rokhlin-entropy` needs maximality on `U` only.
Over nonamenable groups window entropy is not an invariant, which kills the naive
image-subshift argument (`gottschalk-via-window-entropy-deficit`). No lower bound
on Bernoulli Rokhlin entropy is known for any nonsofic group.

**Defect windows (2026-09-12).** Placing a Garden-of-Eden window on a
compression defect does not by itself give strictness. Rigid compression defects
lie in the sofic radical, and the surjunctive Kun--Thom graph wreaths carry
nontrivial ones (`surjunctive-groups-carry-invisible-rigid-defects`). Adjoining a
free LEF centralizing factor over any subgroup of any host, the Leavitt unit
group included, leaves surjunctivity unchanged in both directions while creating
nontrivial defects (`free-centralizer-amalgams-are-surjunctivity-inert`). What
remains of the configuration is nesting: the conjugated commuting element lies
inside the compressed Kazhdan subgroup. The nine-leaf Leavitt configuration has
such a nested defect (`leavitt-units-carry-nested-rigid-defect`). Whether nesting
forces nonsurjunctivity is the open claim `nested-rigid-defects-force-nonsurjunctivity`,
routed into `leavitt-unit-group-nonsurjunctive`. Artifact:
`research/artifacts/defect-window-automata-2026-09-12.md`.

**Holonomy normal form and decoder bound (2026-09-12).**
`table-groups-are-memory-holonomy-groups`: eliminating the decoder letters along
a spanning forest of the decoder difference graph gives
`U_E ≅ <memory letters | cycle holonomies> * free`. Restricting the decoder to
the identity component preserves strictness, so a counterexample reduces to a
connected minimal design whose host is generated by the encoder memory, with
decoder addresses as path holonomies. By `amenable-decoder-memory-forces-surjectivity`,
if the decoder's memory group is amenable then the encoder is surjective (the
Garden of Eden theorem plus split decoders). So a strict pair needs a nonsofic
encoder memory group and a nonamenable decoder memory group, and a decoder
memory `{1, a}` is never strict. By
`unicyclic-strict-designs-present-nonsofic-one-relator-groups`, a strict connected
design with one independent cycle presents a nonsofic one-relator group, so under
Pestov 4.10 every strict design needs two independent coincidence cycles.
Artifact: `research/artifacts/table-group-holonomy-normal-form-2026-09-12.md`.

**Ternary split (2026-09-12, corrected).** The central involution `-1` splits
`F_3[L_(F_3)(1,2)^x]` into `F_3[PG]`, where `PG` is the quotient by scalars, and
an anti-central summand `S_-`. There the sign unit `s0 t0 - s1 t1` halves the
swap idempotent, so the corner equation is equivalent to a unital Cohn family.
Both halves suffice for a counterexample. A solution `c e_- b = eps_-` in `S_-`
gives `A = e_- b + eps_+` and `C = c + eps_+` with `CA = 1 != AC` in
`F_3[L_(F_3)(1,2)^x]`, hence a strict linear automaton on the full shift
(`anti-invariant-swap-corner-refutes-ternary-surjunctivity`). An earlier version
of this paragraph said that solution acts only on a proper subshift; that was
false. The Leavitt evaluation sees only the anti-central half
(`ternary-anti-invariant-swap-corner-is-full`). The scalar-quotient half,
fullness of the swap idempotent in `F_3[PG]`, is invisible to it. That fullness
holds in the adjoint image algebra `R (x) R^op` with explicit witnesses, and
witnesses in the span of `g (x) g^-1` are open
(`projective-ternary-swap-idempotent-is-full`). The projective ternary group is
its own counterexample root, `projective-ternary-leavitt-group-nonsurjunctive`. `F_3`-linear soficity of the unit group, which linear soficity of `PG` implies, would kill both halves (gate `projective-ternary-group-is-f3-linear-sofic`).

**F_2-linear-sofic gate for R^x (2026-09-12).** Both Kaplansky lifting problems
sit behind `binary-leavitt-unit-group-is-f2-linear-sofic`, whose negative side is
the rank row `f2-linear-sofic-groups-kill-rigid-compression-defects`. In rank
ultraproducts, fixed right ideals round with no property (T) and compressors
conserve them in every tensor degree
(`rank-ultraproduct-compressors-conserve-fixed-right-ideals`). That layer cannot
kill defects (`linear-scale-rank-conservation-does-not-kill-defects`). The Hamming
normalization proof fails in the rank metric exactly at rounding into expanding
pieces and at one-piece transport, where compressors can rotate multiplicity
coordinates. Every rank model of `R^x` must have the nine-leaf Kazhdan subgroup
fixing exactly what `R^x` fixes (`leavitt-rank-models-kazhdan-fixed-ideals-are-global`).
Property (T) supplies no rank-metric rounding: `EL_3(F_2[t])` has irreducible `F_2`-models with almost-invariant degree truncations in every dimension, expander decompositions of them leak linearly, and the rank ultraproduct has a diffuse relative commutant (`kazhdan-group-rank-models-admit-no-expander-decomposition`, `kazhdan-rank-ultraproducts-can-have-diffuse-commutants`). So the rounding step of the Hamming normalization proof has no rank form from (T), over any finite field. Neither direction of the gate is decided.

**Entropy route, universal form (2026-09-12).** Since a strict automaton lowers
amplified Bernoulli Rokhlin entropy, maximal Bernoulli Rokhlin entropy for every
group (INF, `bernoulli-rokhlin-entropy-maximal-for-every-group`) proves the
conjecture. INF is equivalent to positive Rokhlin entropy for every group
(Seward). It passes to subgroups, is decided by finite witnesses, and reduces to
finitely generated simple Kazhdan hosts
(`rokhlin-maximality-via-fg-simple-kazhdan-hosts`). Every deficit witness folds
on a sofic-invisible element (`sofic-radical-localizes-bernoulli-deficit-witnesses`),
which recovers the sofic case by a direct count and says nothing on simple
nonsofic hosts. Universal preservation of the uniform Bernoulli measure by
injective automata (`every-injective-ca-preserves-uniform-bernoulli-measure`) is
equivalent to the conjecture by two routes. The tree calibration
(`end-fixing-tree-symmetries-carry-strict-automata`) shows that a proof must use
that the index set is a group. No lower bound on Bernoulli Rokhlin entropy is
known for any nonsofic group. The zero side over the Leavitt units is `leavitt-units-have-zero-rokhlin-entropy-supremum`, a measurable target weaker than a strict automaton. Median matching, the one mechanism that sees the nonsoficity of the Leavitt units, has no Bernoulli entropy analogue (`median-matching-has-no-bernoulli-entropy-analogue`); a deficit certificate over them is a square presentation with a code and a homomorphism injective on the points. Artifact:
`research/artifacts/gottschalk-tree-calibration-and-bernoulli-preservation-2026-09-12.md`.

**Ternary host settled as nonsofic (2026-09-12).** The corner homomorphism
`g -> s0 g t0 + s1 t1` meets the scalars only in 1, so `L_k(1,2)^x` embeds in
`L_k(1,2)^x / k^x` (`leavitt-units-embed-in-their-scalar-quotient`). Over every
finite field the quotient is therefore nonsofic
(`projective-leavitt-unit-groups-mod-scalars-are-nonsofic`), and nonsurjunctivity
ascends from the unit group to `PG`. Every element of the adjoint image algebra
fixes the line of 1, which rules out the first image witnesses. The Klein group
generated by the swap and the sign unit gives an expectation that splits as
`delta Psi` with `Psi delta = id`, both fixing 1. Whether that splitting lies in
the span of `Ad(PG)`, or lifts to `F_3[PG]`, is open
(`projective-ternary-klein-idempotent-is-full`).

**Invariant architectures (2026-09-12).** An injective automaton is a measure
conjugacy onto its image measure and a topological conjugacy onto its image, so
every isomorphism invariant of the image action equals that of the Bernoulli
action, and no invariant comparison can certify surjectivity
(`measure-conjugacy-invariants-cannot-certify-surjectivity`). Among invariants
bounded by the Shannon entropy of generating partitions, Rokhlin entropy is the
largest (`rokhlin-entropy-is-the-largest-partition-bounded-invariant`). So every
saturation-plus-deficit architecture needs Bernoulli Rokhlin maximality as its
lower bound. A proof outside these architectures must use coordinate data (window
laws, completion counts, block-code radii) together with the group structure of
the index set, since the end-fixing tree calibration has the first three and a
strict automaton.

**Finite-field Leavitt hosts (2026-09-12).** Every host `F_q[L_(F_q)(1,d)^x]`
splits over the `q - 1` scalar characters, and the evaluation sees only the
identity-character factor `A_iota`. Permutation units of `m`-ary families give an
image-level corner solution on every host. When `m` divides `q - 1`, a diagonal
twist makes `A_iota = M_m(T)`, and fullness becomes an `m`-pair Cohn family in
`T`. The ternary corner is the case `(3,2,2)`, and `F_4` gives the
characteristic-two analogue. The problem is monotone in `q`, so it may be posed
over the colimit of finite fields (`leavitt-visible-cyclic-corner-is-full-on-some-host`).
The family now has its own counterexample root,
`some-finite-field-leavitt-unit-group-nonsurjunctive`.

**Formal identities reduce to Kaplansky (2026-09-12).** A strict pair whose
left-inverse identity is formal for some representatives is a matrix Kaplansky
pair (`formal-polynomial-strict-pairs-need-unstable-linearization`). This covers
low-degree pairs, affine decoders, decoders with disjoint encoder footprints
(`disjoint-footprint-decoders-force-kaplansky-failure`), and every pair over an
infinite field (`infinite-field-polynomial-strict-pairs-need-kaplansky-failure`).
The canonical multilinear defect is not an invariant
(`multilinear-collapse-defect-does-not-obstruct-bijectivity`), so on hosts with
stably finite prime-field algebras a counterexample is exactly a
non-formalizable strict pair. Formalizability on the original alphabet fails (one-track leading-term theorem, marker
involution), so `binary-left-inverse-pairs-are-formalizable` is refuted. The surviving
Kaplansky reduction is stable formalizability with identity ancilla tracks
(`injective-binary-automata-are-stably-formalizable`), which would give
`stable-finiteness-forces-binary-surjunctivity`; the broader target is
`non-surjunctive-group-with-stably-finite-group-algebras`.

**Direct arguments on simple hosts (2026-09-12).** One-site Hilbert hotels are
strict only on stabilizers properly conjugated into themselves, so never on the
regular action (`site-pullbacks-strict-iff-stabilizer-self-compressed`). Host
conjugation, endomorphism transport (the commuting Leavitt copies), composition
and products all preserve strictness
(`strict-automata-closed-under-host-manipulations`), so host structure alone
yields no contradiction. What is needed is a size that drops on proper retracts,
that is, direct finiteness of the automaton monoid
(`surjunctivity-iff-automaton-monoid-directly-finite`). Centralized symmetry
only passes strictness up from central quotients of the memory group
(`surjectivity-descends-to-centralized-coset-quotients`), and invariant-output
symmetries must be core-free (`invariant-output-symmetry-must-be-core-free`).
Artifact: `research/artifacts/simple-host-direct-attack-2026-09-12.md`.

**Low-degree nonlinearity is linear in disguise (2026-09-12).** The general theorem
is `formal-polynomial-strict-pairs-need-unstable-linearization`: a left-inverse
identity that holds formally forces bijectivity once `M_n(k[G])` is directly
finite. Over `F_q^m` with `deg sigma * deg tau < q` the identity is formal, which
gives the low-degree case: unipotent automata are surjective
(`unipotent-automata-over-finite-fields-are-surjective`), and a strict low-degree
automaton forces `C A = I != A C` over `F_q[G]` and over `F_p` at size `mk`
(`low-degree-strict-automata-force-matrix-kaplansky-failure`). Two results need no
formal identity. Low-degree invariant-output designs die when `p | |H|` and
otherwise are matrix corner-fullness equations for the averaging idempotent
(`low-degree-invariant-output-reduces-to-corner-fullness`). Words in square linear
and reversible automata are strict only through a strict linear factor, with no
degree bound (`linear-reversible-words-strict-via-strict-linear-factor`). So on
hosts where `F_p[G]` is stably finite, only designs whose decoder identity uses
`x^q = x` essentially (every binary design) can refute Gottschalk. The cube-root
pair on `F_8` shows the bound is sharp in kind.

**Closure properties (2026-09-12).** Surjunctivity is a commensurability invariant
(`surjunctivity-is-a-commensurability-invariant`); `G x K` is surjunctive for `G`
surjunctive and `K` LEF (`products-with-lef-factors-preserve-surjunctivity`); and
a finite normal subgroup that injects into a finite quotient does not affect
surjunctivity (`separated-finite-normal-subgroups-preserve-surjunctivity`). Binary
product closure, graph product closure and permutational wreath closure are open
and mutually equivalent (`finite-direct-products-of-surjunctive-groups-are-surjunctive`).
The finite-normal-subgroup residue is open, with test instance the center of
Deligne's triple cover of `Sp_4(Z)` (`finite-normal-subgroups-do-not-affect-surjunctivity`).
Quotient closure is equivalent to the conjecture (`surjunctivity-passes-to-quotients`).

**Formalizability by decomposition (2026-09-12).** Words in track shears are
formalizable but bijective (`structurally-reversible-automata-are-formalizable`).
Clean ancillas in a shear dilation are exactly a formalizable left inverse
(`formalizable-left-inverse-iff-clean-shear-dilation`), so decompositions only
re-express the formalizability question. Finite fields never obstruct, since
left-inverse extensions exist over every `F_(2^k)`
(`binary-left-inverse-pairs-extend-over-every-finite-field`), so the open step is a
uniform-degree condition over infinite fields
(`injective-binary-automata-have-formalizable-left-inverses`, since refuted on the original alphabet; the stable form above survives). The
Kaplansky-over-`F_2` payoff needs only some formalizable left inverse. Formalizability depends on the regrouping: the marker involution, not formalizable over `Z`, is formalizable over `4Z` (`subset-stable-marker-flips-are-virtually-formalizable`), while over `Q` no regrouping helps (`marker-involution-over-rationals-is-not-virtually-formalizable`). So the surviving Kaplansky-over-`F_2` route asks for formal pairs after regrouping inside finitely generated groups (`injective-automata-over-fg-groups-are-virtually-formalizable`).

**Formalizability beyond binary (2026-09-12).** A formalizable pair acts on
constant configurations by a polynomial automorphism
(`formalizable-pairs-induce-polynomial-automorphisms-on-constants`), so one-track
non-affine sitewise pairs over `F_q`, `q >= 4`, are not formalizable. Formally
invertible maps induce every permutation of `F_p^n` for `n >= 2`
(`tame-maps-induce-every-permutation-of-prime-field-cubes`), so sitewise pairs over
prime fields are formalizable after one identity track
(`sitewise-pairs-over-prime-fields-are-stably-formalizable`). A formalizable strict
pair certifies non-linear-soficity
(`formalizable-strict-pairs-certify-non-linear-soficity`). Open: stable
formalizability over `F_p` (`prime-field-left-inverse-pairs-are-stably-formalizable`)
would give Kaplansky over `F_p` implies Gottschalk over `p^n` symbols
(`stable-finiteness-forces-prime-power-surjunctivity`). Product closure never
reaches alphabets with two distinct prime factors, so the bridge is ascent
(`strict-rule-pairs-ascend-to-larger-alphabets`, open) or descent; the new route
into the goal is `gottschalk-via-alphabet-ascent`.

**Clifford cover host (2026-09-12).** The Kun--Thom Clifford cover `E_S`, a central
`Z/2` extension of the surjunctive wreath, lies outside finitary permanence and
outside the separated finite-normal theorem. Its linear case is direct finiteness
of a Clifford skew group ring. It is now its own counterexample root,
`kun-thom-clifford-cover-nonsurjunctive`, fed by
`clifford-cover-nonsurjunctive-from-anti-half-df-failure`.

**Clifford covers, orbital localization (2026-09-12).** On a Clifford cover `E_S` over
the Kun--Thom wreath, re-choosing the invariant graph on the finitely many site pairs
a strict pair reads moves the pair, with the same coordinates, to a separated cover,
which is surjunctive. So every counterexample on `E_S` reads a profinitely invisible
adjacency: for the complete graph, two sites in one fibre of `G/Gamma -> G/Gamma-bar`,
forced through a holonomy group, which is the Kun--Thom phase pattern
(`clifford-cover-strict-pairs-read-invisible-adjacency`). The same local embeddings
prove profinitely saturated covers surjunctive, including the cross graph, whose
center lies in the finite residual (`profinitely-saturated-clifford-covers-are-surjunctive`).
That settles one residue instance of `finite-normal-subgroups-do-not-affect-surjunctivity`,
in the predicted direction. Artifact:
`research/artifacts/clifford-cover-orbital-localization-2026-09-12.md`.

**Biased rules certify strictness (2026-09-12).** An unbalanced effective encoder rule
over a forward-sufficient table gives a strict automaton
(`unbalanced-effective-rule-certifies-strictness`). So the conjecture is equivalent to
`unbalanced-forward-tables-identify-memory-letters`: every minimal forward table of an
unbalanced design identifies two memory letters in `U_E`, and reverse hinges never
enter. The equivalence is an intended cycle through
`gottschalk-via-unbalanced-table-memory-collisions` and
`unbalanced-table-memory-collisions-from-gottschalk`. Every sofic quotient of `U_E`
must collide memory letters so that the rule balances. Over `F_2`, an unbalanced
injective rule needs at least four memory elements and is never monotone
(`three-address-binary-injective-rules-are-balanced`,
`monotone-binary-injective-rules-are-copies`).

**Numeric window relations do not force balance (2026-09-12, corrected after
verification).** If the decoder memory is amenable, decoder fiber decay alone forces a
uniform site law. If it is nonamenable, unbalanced measures satisfy every numerical
relation an injective image is known to satisfy (translation invariance, integral
finitely dependent counts, the decoder decay `q^(-|int_N E|)`, a null cylinder, and the
2026-09-08 uniform Gibbs bridge) in three alphabet regimes: iid merge measures when
`q^(1-theta) >= 2`; sitewise projections, the Gibbs bridge included, when `q = r^k` with
`k >= 1/(1-theta)`; and AND measures at `q = 2` when the decoder memory contains a free
radius-2 ball (`numeric-window-relations-do-not-force-balance`, which invalidates
`balance-from-numeric-window-relations`). In those regimes mass transport, local
permutations, cofinal windows and count-level telescoping cannot remove the boundary
factor. Among the inputs examined, those not shown consistent with imbalance are the
pointwise identity `sigma o tau = id` on the group's own coincidence pattern; INF; a
direct lower bound on single-site entropy (`injective-ca-images-have-full-single-site-entropy`);
and a numerical argument at `q = 2` for decoder memories with no free radius-2 ball,
combined with an alphabet descent into that class
(`surjunctivity-failure-descends-to-binary-alphabet`, open). That list classifies the
inputs examined; it is not a theorem. Sections 1-4 passed verification. Artifact:
`research/artifacts/numeric-window-relations-no-go-2026-09-12.md`.

**Lamp quotients of the Kun--Thom wreath (2026-09-12).** `W/U` with `U <= K_even` is
nonsofic with `Rad_sof = K_even/U`. It is surjunctive when `U` is closed under
permutation maps (`residually-permutational-lamp-extensions-are-surjunctive`). A strict
realization must read a nonzero lamp of `U` as a forward coincidence
(`strict-lamp-quotient-realizations-need-lamp-hinges`), so a counterexample needs a
non-closed submodule. The family is now its own counterexample root,
`kun-thom-wreath-lamp-quotient-nonsurjunctive`.

**Random-order decoder transport (2026-09-12).** An injective automaton with decoder
memory `N` sends conditional mutual information from input to output sites under an iid
random order. Its total into one site is `log|A|` over every group
(`injective-ca-random-order-transport-identity`), and on the end-fixing tree it fails
with the modular ratio 2. Domination of that total by the site entropy
(`injective-ca-random-order-transport-is-dominated`) is equivalent to full single-site
entropy, by two routes forming an intended cycle. Per-realization domination fails on
`Z`, so a proof must average over the random order. Amenable decoder memory already gives
domination (`amenable-decoder-memory-forces-surjectivity`). The first open case is
`three-point-decoder-memory-injective-ca-are-surjective`. Exactness transfer, free
subrelations with the f-invariant, and symbol symmetrization die on paper. Artifact:
`research/artifacts/random-order-decoder-transport-2026-09-12.md`, Section 4.

**Higman host (2026-09-12).** Higman's torsion-free perfect group with no finite
quotients splits as `<a,b,c> *_<a,c> <c,d,a> = <b,c,d> *_<b,d> <d,a,b>` over rank-two free
groups with sofic factors (`higman-group-splits-as-amalgams-over-free-subgroups`). The
memory of any strict factor must split over nonabelian free edge groups in both
splittings (`nonsofic-subgroups-of-higman-group-have-free-edge-groups`). Its four
two-to-one copying maps on `H/<x>` are restrictions of right translations, so they carry
no strictness of the full shift. Open root: `higman-group-nonsurjunctive`.

**Amenable extensions and uniform quantitative surjunctivity (2026-09-12,
w5-free-pos-c).** It is open whether a group `G` with a surjunctive normal subgroup `N`
and amenable `G/N` is surjunctive (`surjunctive-by-amenable-extensions-are-surjunctive`).
A yes would cover ascending HNN extensions of surjunctive groups, where no operation of
the permanence closure applies once the directed union of copies of `N` is not
residually finite. Restricted to finitely many `N`-cosets, an automaton over `G` becomes
one over `N`. When the decoder reads inside `N`, plain surjunctivity of `N` forces
surjectivity (`normal-surjunctive-decoder-memory-forces-surjectivity`). A decoder that
reads across cosets leaves a boundary loss, and only a deficit that grows with the
number of subshift tracks pays for it. Verified transfer: if `N` is uniformly
quantitatively surjunctive (UQS), then `G` is surjunctive, and over a two-ended quotient
an asymptotic deficit suffices, which covers ascending HNN extensions
(`amenable-extensions-of-uqs-groups-are-surjunctive`). Maximal Bernoulli Rokhlin entropy
gives UQS with explicit constants (`maximal-bernoulli-rokhlin-entropy-makes-groups-uqs`,
w7-quant-residue), but every group known to have it is sofic. The missing input,
`surjunctive-groups-are-uniformly-quantitatively-surjunctive`, is not known for any
nonsofic group, so no new surjunctive group follows. In the other direction,
`leavitt-units-are-not-quantitatively-surjunctive` (open, no candidate built) asks less
than a strict automaton on the binary Leavitt unit group, and the root
`leavitt-unit-group-nonsurjunctive` implies it with one track and zero margin. It would
force zero Rokhlin supremum there (route
`leavitt-zero-rokhlin-supremum-from-sub-threshold-injection`), refuting
`bernoulli-rokhlin-entropy-maximal-for-every-group`. Artifacts:
`research/artifacts/amenable-extension-surjunctivity-transfer-2026-09-12.md`,
`research/artifacts/quantitative-surjunctivity-rokhlin-markers-2026-09-12.md`.

**Final synthesis of the team region (2026-09-12, wrap-up, w3-strategist-gate).**
`research/artifacts/gottschalk-final-synthesis-2026-09-12.md` records where the team
stopped, root by root for all ten refuted_by roots: what a verifier section passed (with
commits), what is complete on paper and held open, what is dead, the firewalls and what
each rules out, the rank-four gate family (route
`leavitt-el3-triviality-via-rank-four-cuntz-family`), and the verification queue at
wrap-up. It changes no node's status, so the goal and every root stay OPEN. The one
ranked next lead is `four-transvections-and-x23-force-defect-vanishing` (open). It
extends `research/artifacts/gottschalk-region-synthesis-2026-09-12.md`.

**Index lane (sw-001, 2026-09-17).** The lane looked for a Fredholm-type index of an injective
automaton `tau` that is valued in a group with a unique state and that exists over every group. Three
candidates died, each at one step.
- **Homoclinic groupoid.** The homoclinic relation `R` on `X = A^G` (configurations that differ at
  finitely many sites) is AF. So `H_0(R) = H_0(R ⋊ G) = Z[1/|A|]`, identified by the Bernoulli
  measure `mu`, over every `G`. `tau` is not an open map on the unit space when it is not surjective,
  because `tau X` is a proper subshift and so has empty interior. Therefore `tau` is not étale, and
  there is no pushforward: `1_(tau U)` is not in `C_c(X, Z)`. The pullback `f -> f o tau` does act on
  `C(X, Z)`. It descends to `H_0` exactly when `mu(tau^-1 V) - mu(tau^-1 V')` vanishes whenever
  `mu(V) = mu(V')`, that is, when `tau_* mu = mu`. That is already
  `injective-measure-preserving-ca-is-surjective`, which is equivalent to the goal. So the index
  invariant carries no new information.
- **Crossed product `C(X) ⋊ G`.** Here `tau^*` gives a unital endomorphism, and its `K_0` map fixes
  `[1]`. The states are the invariant measures, and `tau_*` acts on that simplex (Poulsen or Bauer) as
  an affine self-map. Such simplices have proper affine injective self-embeddings, so neither a trace
  nor an index can detect non-surjectivity.
- **Von Neumann dimension on local-function modules.** The modules `W_R` of functions reading a
  translate of `B_R` are finitely generated projective over `C[G]`, and `tau^*` maps `W_R` into
  `W_(R+r)`. The `dim_(L G)` count loses exactly the boundary term `W_(R+r) / W_R`, which is the
  amenable counting argument and needs Følner sets.

What survived from the lane is a transplant from the linear case rather than an index. The conditional
expectation `E_H` onto `F[H]` (`a in F[H]` and `ab = 1` give `a E_H(b) = 1`) has a nonlinear analogue:
freeze the input off a subgroup. This gives `surjunctive-decoder-subgroups-force-surjectivity`. Every
strict pair descends to a strict pair over the nonsurjunctive, hence nonsofic, subgroup generated by the
differences of its decoder memory. Consequently the three-point decoder case is closed for sofic and
free `<s,t>`.

**Operator-algebraic dimension lane (sw-003, 2026-09-17).** The seed was a dimension on a crossed
product or groupoid algebra that is monotone under injective automata and strictly drops under
non-surjective ones. As stated it cannot exist.
- **Monotone forces invariant.** For a unital endomorphism, monotonicity applied to `1 - e` forces
  `dim o Phi = dim`. So any finite additive dimension that is monotone under `Phi_tau` is invariant.
- **Diagonal sector.** On `LC(A^G) x| G` the dimension is an invariant measure `mu`, and invariance means
  `tau_* mu = mu`. With `mu` uniform this is the goal-equivalent measure statement.
- **Reframing.** The lane replaced the object with local *-endomorphisms of the full quasi-local
  algebra `(x)_G M_d` (quantum cellular endomorphisms). There the trace is automatically invariant and
  strictness is carried by the relative commutant. `sofic-groups-are-qca-surjunctive` proves three
  things. First, an endomorphism is onto iff its local relative commutant is trivial. Second, sofic
  groups are QCA-surjunctive, by a dimension count on sofic approximations. Third, for every prime `p`,
  the Clifford sector is equivalent to stable finiteness of `F_p[G]`. A strict trace-preserving example
  exists on the end-stabilizer tree.
- **Monomial dictionary (established, relaunch).** `monomial-quantum-automata-are-topological-bernoulli-absorptions`
  proves an equivalence. On the one side, `(x)_G M_d` carries a strict monomial diagonal-preserving automaton: `Z`s
  go to diagonal unitaries, and `X`s go to diagonal-times-permutation unitaries. On the other, there is a
  shift-equivariant homeomorphism `A^G -> A^G x Y` with `|A| = d` and `Y` a nontrivial subshift, a *topological
  Bernoulli absorption*.
  - The diagonal part of the automaton is the decoder `sigma = pr_1 Psi`.
  - Its permutation part is a translation lift `T_e` with `sigma o T_e = sigma + delta_e`.
  - Every absorption yields a strict pair, so classical surjunctivity implies surjunctivity of the monomial quantum
    sector over every group.
  - The Clifford examples `diag(A, B^*)` and the tree rule are monomial.
  - The known chain is: Kaplansky failure implies absorption, absorption is equivalent to a strict monomial automaton,
    and either implies non-surjunctivity.
- **What remains open.** Outside the monomial sector, no implication between QCA-surjunctivity and classical
  surjunctivity is known. A classical strict pair yields only the non-unital `Ad V` of
  `split-ca-quantization-has-sharp-defect`, unless its decoder has a translation lift. The sharp question is
  whether every non-surjunctive group carries a topological Bernoulli absorption. A yes gives the full transfer
  `strict-automata-yield-strict-quantum-endomorphisms`. A no would separate non-surjunctivity from Kaplansky-type
  self-absorption.

**Heretic lane: three unstated assumptions (sw-013, 2026-09-17).** The hot families (finite models,
entropy/measure, group rings, host geometry, quantifier shift) share three assumptions that none of them
states. Each was denied in turn.
- **A1. The alphabet carries at most a field structure.**
  - **Denial.** Give the alphabet the structure of a finite nilpotent group `Q`, and let rules be words with
    constants.
  - **Result.** `nilpotent-polynomial-automata-reduce-to-kaplansky`. An injective `Q`-polynomial automaton
    is bijective whenever `F_p[G]` is directly finite for all `p | |Q|`. Bijectivity is equivalent to the
    exponent-sum vector `alpha` being a unit of `(Z/exp Q^ab)[G]`.
  - **Method.** The automaton is pulled back to the polynomial function group `N`. A central character kills
    the abelian layer, and the unipotent layers of the lower central series then terminate. Over a field
    alphabet the corresponding m-adic filtration stabilizes instead (`x^q = x`).
  - **Consequence.** Every strict automaton over Higman's group or Thompson's `F` is non-polynomial for every
    nilpotent group structure on its alphabet.
  - **Breaks.** For simple `Q`, Maurer–Rhodes makes every rule polynomial: this is the whole conjecture, and
    the lower central series is stuck at a perfect layer. For `S_3` and `A_4` the criterion fails
    computationally.
- **A2. A proof must turn strictness into a size deficit on finite windows and amplify it.**
  - **Denials traced.**
    - Counting on finite `G`-sets or Schreier graphs only reproduces soficity.
    - Counting along iteration time: the monoid `N` is amenable, but the spatial boundary of `S^n` remains.
    - Stone-dual Hopficity is an exact reformulation only.
    - Index and exactness counting die at the mismatch between thin sets and Radon–Nikodym weights.
  - **Dead ends.** All of these.
  - **Positive side.** The nilpotent theorem above is a filtration argument with no counting.
- **A3. The group enters only through local tables plus finite approximation.**
  - **Denial.** Let the rule read an invariant random environment.
  - **Full-support environments.** Absorbing the environment into the alphabet, `sigma' tau' = id` is a
    clopen condition, so it holds everywhere once it holds densely. This is equivalent to the conjecture
    and gives nothing new.
  - **IRS environments.** These give automata on unimodular Schreier networks. A strict one would certify
    an explicit non-sofic unimodular network, which is not known to exist constructively.
  - **Configuration-dependent 2-to-1 index maps.** Mass transport kills them.

The most promising continuation is the first solvable non-nilpotent alphabet, `S_3`. There the non-central
`Z/3` layer is twisted by the sign automaton, and the fibre maps are linear over a twisted crossed product
of `C(2^G, F_3)` rather than a group ring.

- **Heretic A1, second pass: solvable laws cannot stabilize a non-affine binary rule (sw-013, 2026-09-17).**
  Stabilizing `tau` with identity ancilla symbols and encoding `tau x id_B` sitewise as a polynomial automaton over
  a solvable group of order `2|B|` would let the nilpotent and solvable reductions reach arbitrary binary rules.
  `solvable-ancilla-realizations-of-binary-automata-are-affine` kills this: at the first chief factor whose cosets
  cross the data fibres, an abelian factor makes every data flip a configuration-independent translation, so
  `tau` is affine, over every host, ancilla size, encoding and word. Non-affine data always sits above `Sol(Q)`,
  and over `A_5` with `|B| = 30` every rule is realized. Open escapes: several data tracks, non-identity ancilla
  dynamics, regrouping, and realization up to reversible-automaton conjugacy.

**Homogeneity denied: invariant random subgroups (a-gs-heretic, 2026-09-17).** This was a heretic lane.
Artifact `research/artifacts/irs-surjunctivity-heretic-2026-09-17.md`.

The two hot families, entropy-measure and local designs, share three unstated assumptions.

- **A1: invariant accounting.** Denying it is already calibrated dead.
  `end-fixing-tree-symmetries-carry-strict-automata` gives a strict automaton on a non-unimodular space,
  and the transport identity has ratio 2 there.
- **A2: homogeneity.** Every site sees the same forward and reverse table.
- **A3: exactness, forward error zero.** Denying it alone has no content, because on a vertex-transitive
  index set the forward error is 0 or 1.

Denying A2 while keeping A1 replaces groups by Schreier graphs of invariant random subgroups of `F_r`,
with shape-dependent rules. Denying A3 on top of that gives a closed convex inequality.

Proved:

- `atomic-irs-strict-designs-are-nonsurjunctive-quotients`. An atomic ergodic IRS carries a strict design
  iff `N(H)/H` is not surjunctive. So the goal is exactly the atomic case.
- `co-sofic-irs-carry-no-strict-design`. On finite Schreier graphs
  `delta <= (d_R + d_2r |A|^(d_r) ln|A|) eps`, and this inequality passes to weak-* limits.

Open decomposition:

- Route `gottschalk-via-irs-surjunctivity` needs the strengthening
  `free-group-irs-carry-no-strict-design`. Its only hole is
  `non-co-sofic-free-group-irs-carry-no-strict-design`.
- Counterexample program `nonsurjunctive-group-via-irs-strict-design`, into the new program root
  `some-group-is-not-surjunctive`, needs `some-free-group-irs-carries-a-strict-design` and
  `irs-strict-designs-yield-nonsurjunctive-groups`.

Where it dies so far:

- **No finite search.** Any witness must be non-co-sofic, and nonatomic on infinitely generated
  subgroups.
- **No monotone transfer to groups.** iid intersection refines tables and can destroy forward
  sufficiency. Joins coarsen them and can destroy reverse failure.
- **IRS-rigid hosts add nothing.** On hosts such as the binary Leavitt unit group the IRS containing `N`
  are trivial mixtures.

Reach: any argument that uses only root-ball statistics and mass transport should prove the IRS
strengthening. A witness for `some-free-group-irs-carries-a-strict-design` would kill that whole class.

- **Linear shadow on local observables** (swarm-0917-w7-w7-gs-break, group-rings, 2026-09-18). DEAD as a proof
  class. By `strict-pair-linear-shadows-exist-over-z`, a strict pair is equivalent to a surjective, non-injective,
  unital, equivariant algebra endomorphism `τ^*` of the local observables `O`.
  - Over any group with an element of infinite order, there are `K[G]`-linear maps `L, R` on `O` with `R L = id` and
    `L R != id`. They are unital, of finite propagation, graded, monomial and trace-preserving, `L` is an `L^2`
    isometry with `L^* = R`, and both are the identity on one-site observables.
  - The construction slides the second site of `ψ_1(x_g) ψ_1(x_{g t^n})` from `n` to `n+1`.
  - So Kaplansky, `K_0`, von Neumann dimension and module-direct-finiteness transfers die at the extension from the
    finitely generated one-site module to `O`. `O` is an infinite sum of projectives there.
  - Invariant that must be used: multiplicativity of `τσ` as a pullback.
