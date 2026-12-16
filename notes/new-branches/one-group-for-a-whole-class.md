# One group for a whole class

**The picture.** There is one finitely presented simple group that contains every [hyperbolic group](../thin-triangles.md). So a single finite list
of rules knows them all, and one program for the word problem of that one group solves the word problem of every hyperbolic
group. This stops at the first possible place. Hyperbolic groups are the groups in which area grows slower than the square of
the length. The next groups are those with quadratic area, and there is nothing between. For them there is no such group
(given a construction of Wagner).

**What is old and what is new.** Higman's embedding theorem (1961) already gives one finitely presented group that contains
every finitely presented group. Its word problem is unsolvable, and it has to be. If one wants a solvable word problem, one
uses the theorem of Clapham (1967): a finitely generated group with solvable word problem embeds in a finitely presented
group with solvable word problem. From it one gets one such group for every decidable list
(`common-decidable-hosts-iff-uniform-word-problem`). A simple host is old too, if it need not be finitely presented: by
Thompson (1980), a finitely generated group with solvable word problem embeds in a finitely generated simple group with
solvable word problem. New in the list principle below is only that the one group can be simple and finitely presented at the
same time. This comes from OpenAI's proof of the Boone--Higman conjecture.

What decides it is not how hard the groups are, but whether they can be listed. A class can consist of groups that are each
harmless, and still not fit.

## Definition

A **host** for a class of finitely generated groups is one finitely presented simple group that contains a copy of every
group in the class. The class is **hostable** if it has a host.

A **decidable list** is a sequence of finitely generated groups with one algorithm that solves the word problem in all of
them, given the index.

## First theorem

**The list principle** (`one-simple-host-iff-contained-in-a-decidable-list`). *A class is hostable if and only if all its
groups occur in one decidable list.*

The theorem rests on OpenAI's proof of the Boone--Higman conjecture (`boone-higman-conjecture`), which gives a host for each
single group with solvable word problem. The step from one group to a class is short, and its older part goes back to Boone,
Rogers and Miller. For recursively enumerable classes of finite presentations it is in
`common-decidable-hosts-iff-uniform-word-problem`.

| Class | Host? | Why |
|---|---|---|
| hyperbolic groups | yes | they can be listed, and Dehn's algorithm is uniform (`all-hyperbolic-groups-lie-in-one-fp-simple-group`) |
| automatic groups | yes | list the automatic structures |
| one-relator groups | yes | Magnus' algorithm is uniform |
| finitely generated linear groups, over all fields | yes | list tuples of matrices over polynomial rings (`char-zero-linear-groups-embed-in-polynomial-s-integer-groups`, `char-p-linear-groups-embed-in-polynomial-f-p-groups`) |
| finitely presented, solvable of class 3, residually finite | no | their word problems are harder than any fixed bound (`kms-arbitrarily-hard-fp-rf-groups`) |
| finitely presented with Dehn function at most `K n^2`, for any `K` | no, given a construction in a preprint of Wagner | each word problem is in NP, but no list exists (`no-markov-property-is-decidable-at-quadratic-dehn-function`; for `K n^10` no preprint is needed: `adian-rabin-exponent-ten`) |
| finitely generated with word problem solvable in polynomial time | no | already the finitely presented solvable ones of derived length at most 3 with one exponent for all have no list; in each of them the only hidden information is whether a program halts (`no-decidable-group-hosts-all-polytime-groups`) |
| all finitely presented simple groups | no | `no-universal-finitely-presented-simple-group` |

For the automatic and the one-relator groups we rely on textbook algorithms, which we did not read again.

We know several ways to have no host. The difficulty in the class can be unbounded. Or every word problem is in NP, but a
number such as the constant `K` cannot be computed from the presentation. Or every
word problem is solvable in time `O(n^d)` with the same `d`, and a single bit is missing for each group. Or the good presentations have one algorithm, but
nobody can list them: this happens for the groups that have a presentation with Dehn function at most `n^3`, with constant
`1` (same page).

**The order.** Write `S ≤ T` if the finitely presented simple group `S` embeds in `T`. For example, `T ≤ V ≤ 2V` for the
groups of Thompson and Brin. Any two such groups have an upper bound, and none is maximal. This is like the Turing degrees,
but for simple groups. At the end of the order there is a countable simple group `S_∞`. Its finitely generated subgroups are
exactly the finitely generated groups with solvable word problem.

**Gluing fails** (`thompsons-v-cannot-always-be-glued-to-itself`). Two groups with hosts have a common host. But they cannot
always be glued along a common subgroup. There are two embeddings of one finitely generated group `A` in Thompson's group `V`
such that no group with solvable word problem contains two copies of `V` that agree on `A`. So `S_∞` can never be as
symmetric as Hall's universal group for finite groups.

## What one learns about all hyperbolic groups from the one

- A property that passes to subgroups and holds for the host holds for every hyperbolic group. So a host with a good property
  is a theorem about all of them at once.
- For approximation by finite permutations, or by unitary matrices in the normalised Hilbert--Schmidt distance, this cannot
  work with the known hosts. They contain Brin's group `2V`, and `2V` has no such approximations. This is proved in Lean
  (`brinTwoV_not_isHyperlinear` in `GroupApproximation/TwoTapes/Main.lean`; see
  `brin-2v-is-fp-simple-with-trivial-tracial-models`). A host that proves something about finite models has to be of a new
  kind, or not simple.
- A finite system of equations and inequations without constants that has a solution in some hyperbolic group has one in the
  host.

## Open problems

1. **Nonpositive curvature.** Do all CAT(0) groups have a common host? By the list principle this asks whether they all occur
   in one decidable list. The problem behind it is stated in full on the page
   [The wall at exponent two](the-wall-at-exponent-two.md), as problem 1, with what we know. A computable bound for the constant `K`
   would give one algorithm that works if it is promised that the group is CAT(0). This is not yet a host: a promise is not a
   list. For a list one needs a finite certificate for nonpositive curvature, which is the question at the end of that problem.
2. **Easy and residually finite.** Do the finitely presented residually finite groups with word problem solvable in
   polynomial time have a common host? Without "residually finite" the answer is no, by the table. With it, one algorithm
   serves all of them (McKinsey), if it is promised that the group is residually finite. So this asks again whether a
   promise can be turned into a list. Without "polynomial time" the answer is no, because the word problems are too hard.
3. **A small host.** Is Brin's group `2V`, or some `nV`, already a host for all hyperbolic groups? For `nV` this is close to
   a question of Zaremsky (`every-hyperbolic-group-embeds-in-some-brin-thompson-group`). In `2V` one finds all groups that
   are virtually special (`virtually-special-groups-embed-in-brin-thompson-group-2v`).
4. **When can one glue?** Two finitely presented simple groups with a common finitely generated subgroup `A` fit into a third
   one that respects `A`, if membership in `A` is decidable in both. Is there a weaker condition that is also necessary? Is
   there a best choice of `S_∞`, with as many symmetries as decidability allows?
5. **The shape of the order.** Is there a minimal group among the infinite finitely presented simple groups? Are there
   infinitely many such that none embeds in another? For the second question, Kac--Moody groups over different finite fields
   are natural candidates.

## The sister question: hosts that can be imitated

Here the host has a solvable word problem. One can ask instead that the host has finite pictures, or an invariant mean, and that
its relations can be listed by a program. For a class of groups that is closed under direct sums and subgroups the easy half of
the list principle stays: some host in the class has listable relations if and only if a program can list groups of the class,
with their relations, such that every group in question embeds in one of them. (Take the direct sum of the list.) With this
principle some classes fail at once:

- *LEF groups*, whose finite pieces occur in finite groups: no LEF group with listable relations contains all finitely presented
  residually finite groups (`no-universal-lef-group-has-listable-rules`).
- *Amenable groups*: a group with listable relations that contains all amenable groups with listable relations contains a free
  group of rank 2 (`no-universal-amenable-group-has-listable-rules`).
- *Sofic groups*, which finite permutations imitate: open, together with Higman's embedding theorem inside this class
  (`sofic-higman-embedding-theorem`).

For groups with an order the answer is yes. There is a finitely presented left-orderable group that contains all finitely presented
left-orderable groups (Bludov and Glass), and the same holds for locally indicable groups, for groups with unique products, and for
torsion-free groups (Belegradek, Chiodo). The common reason is that these classes are closed under extensions and have axioms that a
program can list (`higman-theorem-for-classes-closed-under-extension`). The groups for the first three classes cannot be imitated by matrices
(`fp-locally-indicable-group-that-is-not-hyperlinear`). For bi-orderable groups we do not know whether there is
such a group.

## Who can use it

- *Computability and complexity.* The class with quadratic Dehn function is a natural example in which every member is in NP
  and the family has no algorithm. Hosts turn "is there one decidable list" into "is there a group".
- *Low-dimensional topology.* If a class of manifolds has fundamental groups in one decidable list, then one simple group
  contains all of these groups. Properties of that group speak about the whole class.
- *Computer algebra.* A host is one fixed rewriting problem for a whole class of inputs.

## What was known

For each single hyperbolic group a host was found by Belk, Bleak, Matucci and Zaremsky,
[arXiv:2309.06224](https://arxiv.org/abs/2309.06224). Boone and Rogers (1966) proved that no single algorithm solves the word
problem in all finitely presented groups with solvable word problem, and Miller (1971) deduced that no group with solvable
word problem contains all these groups. We took these two statements, and those of Higman and Clapham, from C. F. Miller's
survey *Decision problems for groups* (Theorems 2.8, 3.13, Corollaries 2.6, 3.14), and Thompson's theorem from the survey
[arXiv:2306.16356](https://arxiv.org/abs/2306.16356) (Theorem 3.8), not from the original papers. For quadratic Dehn
functions we use the construction of Wagner, [arXiv:2509.17841](https://arxiv.org/abs/2509.17841). On 2026-12-16 we searched
the web and found no earlier statement of one group containing all hyperbolic groups. We claim no priority.
