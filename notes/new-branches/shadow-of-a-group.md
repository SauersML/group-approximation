# The shadow of a group: what finite things can see of it, and what can hide

Programme B, 2026-12-16. Lead ga-nonsofic. Names in `code` are pages in `research/`.

## For a curious person

Think of an infinite group as a machine with a few buttons and an exact list of rules, such as "pressing a then b is the same as b then a". We try to copy the machine with a finite deck of cards: every button becomes a shuffle, and the rules may fail for a few cards, as few as we like.

For some machines this works. For others a part of the machine is lost in *every* such copy: there are button sequences that do something in the machine and nearly nothing in every good finite copy. We call this the **hidden part**. What is left when we ignore it is the **shadow**: the largest part that finite copies can show.

A group with a hidden part used to be called a failure: "it is not sofic". We ask instead: *what can hide, and where?* The first answer is a clear rule. **A piece of a machine that sits inside it symmetrically can always be seen if it has no center and if its own symmetries can be copied. In all other cases some larger machine hides part of it.** For example:

- A free group on two or more letters (finitely many) can never hide: each of its elements except 1 moves the piece itself, and finite copies can show these movements.
- The integers can hide: none of them moves the piece, and there is a larger machine in which some number other than 0 does almost nothing in every good finite copy.

![Left: the letter a moves b to a b a^-1 and on. Right: no integer moves any other integer](../../research/artifacts/shadow/what-can-hide.svg)

## For an expert

**Definition.** Let `P` be a class of groups (finite, sofic, hyperlinear, ...). The *hidden part* `R_P(G)` is the set of elements that every homomorphism from `G` to a group in `P` kills. The *shadow* is `S_P(G) = G / R_P(G)`. Other pages say *radical* or *invisible part* for `R(G)`, and *largest visible quotient* for `S(G)`; it is the same thing. For `P` = sofic groups the shadow is the largest sofic quotient, and `G` is sofic exactly when nothing is hidden (`sofic-radical-soficization`).

**Theorem 1: who can hide** (`when-a-normal-subgroup-can-be-hidden`). Let `N` be a countable group. No element of `N` except 1 is hidden, in any group in which `N` is normal, if and only if

- the center of `N` is trivial, and
- all finitely generated groups of automorphisms of `N` are sofic.

The proof is half a page from known facts; the examples are the harder part. For a group `N` with trivial center the same holds for every class `P`, with this second condition: no countable group of automorphisms of `N` has a hidden part. For sofic and for hyperlinear groups it is enough to test finitely generated groups of automorphisms. For finite groups it is not: let `N = PSL_2(K)`, where `K` is the algebraic closure of a finite field. All finitely generated groups of automorphisms of `N` are residually finite, but `N` is infinite and simple, so all of `N` is hidden from finite groups, already in `G = N`. (Example by ga-questions.)

| Normal subgroup `N` | Can part of it be hidden? | Why |
|---|---|---|
| free group of finite rank at least 2, group of a closed surface of negative Euler characteristic | no | center-free, finitely generated, residually finite |
| any finitely generated residually finite group | at most elements of its center | Baumslag's theorem on automorphisms |
| the integers; a finite cyclic group; every group with a nontrivial center | yes | Deligne's and Hill's extensions, by Thom's theorem |
| the finitary alternating group of a countably infinite set | yes, all of it | `finitary-alternating-group-is-a-whole-hidden-part`, from the theorem of Kun and Thom |
| free group of infinite rank | yes | `free-lamp-radical-is-free`, from the theorem of Kun and Thom |
| a certain finitely generated solvable group of derived length 3, without center | yes, but never all of it | Theorems 2 and 5 |
| a certain finitely generated simple sofic group | yes, all of it | Theorem 4 |

**Theorem 2** (`solvable-group-with-nonsofic-automorphism-group`). There is a finitely generated solvable group of derived length 3, without center, whose automorphism group is not sofic. Length 3 is the least possible. This uses the nonsofic group of Burton and Juschenko.

**Theorem 3: the whole hidden part** (`rf-groups-that-are-whole-hidden-parts`). A finitely generated residually finite group is the whole hidden part of some group if and only if it is abelian. And then the action is free to choose: for example there is a finitely generated group `G` with hidden part `Z^d` on which `G` acts as `SL(d,Z)`.

**Theorem 4: a simple group can vanish** (`fg-simple-sofic-group-is-a-whole-hidden-part`). There is a finitely generated infinite simple sofic group `S` that is the whole hidden part of a finitely generated group `G`, and `G/S` is residually finite. So a group can be easy to imitate when it stands alone and disappear completely as a part of a larger group. This uses the theorem of Burton and Juschenko, and Nekrashevych's theorems on alternating full groups.

**Theorem 5: what can never vanish completely** (`fg-hidden-parts-have-only-abelian-finite-quotients`). If a finitely generated group is the whole hidden part of some group, then all its finite quotients are abelian. So a finitely generated solvable group is a whole hidden part if and only if it is abelian. In Theorem 2 only a part is hidden.

**Theorem 6: finite quotients do not decide it** (`groups-with-amenable-outer-automorphisms-never-hide`). A sofic group with trivial center and amenable outer automorphism group is never hidden, not even partly. An example is the derived subgroup of the topological full group of a Sturmian shift. It is finitely generated, infinite, simple and amenable. Brin's group `2V` is also finitely generated, infinite and simple, and it is its own hidden part. The group of Theorem 4 is even sofic, and it can vanish completely. All three have no finite quotients. For an infinite simple group the symmetries decide: it can vanish in a larger group if and only if its automorphism group contains a finitely generated group that is not sofic.

### How the shadow behaves (sofic case)

The full table, by ga-reduced, is `visible-quotient-permanence-table`: products, free and graph products, wreath products, amalgams, finite index, limits, for sofic and for hyperlinear groups. The lines that we use most:

- *Amenable quotients hide nothing.* If `N` is normal in `G` and `G/N` is amenable, then `G` and `N` have the same hidden part. (The hidden part `H` of `N` is normal in `G`, and `G/H` is sofic-by-amenable.)
- *Products.* The shadow of `G x H` is the product of the shadows, and the shadow of `G * H` is their free product.
- *Gluing along finite groups (row 11).* The shadow of an amalgam or an HNN extension over a finite group is again an amalgam or an HNN extension, of quotients of the pieces. If `F` meets neither hidden part, the shadow of `A *_F B` is the amalgam of the two shadows over `F`. In general the two sides first have to agree on what is left of `F`, and this can hide more than the two hidden parts.
- *Dividing by small normal subgroups (rows 12 to 14).* Finite normal subgroups can be divided out without any other change of the hidden part. For central subgroups this is true for hyperlinear groups and, given the theorem of Burton and Juschenko, false for sofic groups.
- *Safe subgroups.* If `N` is as in Theorem 1 and `G/N` is sofic, then `G` is sofic.
- *Hidden stays hidden nearby.* If `w` is hidden in a finitely generated group `G`, then finitely many relations of `G` already hide it. So `w` is hidden or trivial in every group with the same generators in which these relations hold, in particular in all groups near `G` in the space of marked groups. (This is the compactness argument behind `sofic-radical-linear-action-criterion`.)
- *No algorithm.* No algorithm decides from a finite presentation whether something is hidden: "sofic" passes to subgroups and fails for some finitely presented group, so the Adian--Rabin theorem applies.
- *A shadow for subgroups.* The dominion of a subgroup `H` of `G` (Isbell) is the set of elements of `G` at which two homomorphisms from `G` to groups in `P` agree whenever they agree on `H`. For all groups it is `H` itself. For sofic and for hyperlinear groups it can be larger, even all of `G` (`sofic-groups-have-nonsurjective-epimorphisms`): then finite copies of `H` decide what happens outside `H`.
- *Everything can be hidden.* The typical countable group is simple and has trivial shadow (`typical-countable-group-has-no-shadow`, programme F).

### How much can be read off from inside?

If an element of a finitely presented group is hidden, finitely many relations and one number are the reason. But no algorithm decides whether an element is hidden, and no program lists the elements that are visible. Whether a program can list the hidden ones is open, and not continued by us. It can if and only if some computable list of laws "if these words are 1, then that word is 1" describes exactly the sofic groups. One group with two generators is as hard as all others (`hidden-elements-and-laws-of-sofic-groups`).

### What can be divided out?

Divide a group with good finite models by an amenable normal subgroup. The models can be lost: there is a residually finite group whose quotient by an abelian normal subgroup is not sofic. Which groups arise in this way? For abelian kernels there is one test: write the group as `F/N` with `F` free, and ask whether `F/N'` is sofic (`sofic-mod-abelian-iff-free-mod-n-prime-is-sofic`). We do not know a group that fails the test. For matrix models nothing is lost if the kernel has a mean that is invariant under the whole group (`dividing-by-kernels-with-invariant-mean`).

### The shape of the sofic world

Look at all random subgroups of a free group at once. They form a convex body. Those of infinite index form a Poulsen simplex, a body whose corners are everywhere. The ones that finite actions imitate form a face of it, again a Poulsen simplex, without inside points. So a typical ergodic random subgroup of infinite index cannot be imitated. The finite actions are isolated corners that crowd around this face and nowhere else (`sofic-random-subgroups-form-a-poulsen-face`). For traces and matrices the pair of simplices is the same, but there are no isolated corners (`sofic-and-hyperlinear-worlds-have-one-shape`).

The same is true for networks without any labels. Take a typical infinite random network in which nobody has more than three neighbours: there is a scale at which every finite network looks different from it. Those that finite networks can imitate are again a thin face, and a typical one of these is amenable (`typical-infinite-networks-have-no-finite-models`). *Typical* is meant in the sense of Baire. Erasing the labels does not hide the group when the graph has few symmetries: every finitely generated nonsofic group has a Cayley graph that, even without labels, is not a limit of finite graphs (`rigid-graphs-are-limits-iff-their-group-is-sofic`).

For planar networks it is the other way round: all infinite ones are limits of finite networks. But for a typical one the finite networks cannot be planar, and a typical infinite random tree is not a limit of finite trees (`typical-planar-networks-are-not-planar-limits`).

What does a typical infinite network look like? It has one end, it contains every finite pattern, and one can erase links until hardly more than one link per vertex is left, without cutting it. This holds for the typical ones that finite networks imitate and for the typical ones that they do not. What separates the two kinds is how often the patterns occur (`what-a-typical-infinite-network-looks-like`).

Does a random network have symmetries? In a typical infinite random tree only finite dead ends can be permuted. But in a typical network that finite networks imitate, every vertex can be moved arbitrarily far by exchanging two finite pieces (`symmetries-of-typical-random-networks`).

Can a node be recognized by what it sees? In a typical network that finite networks imitate, never: infinitely many other nodes see exactly the same. And for each finite set of nodes one can cut a single link so that this set falls off in a finite part. In a typical infinite network, if all are admitted, it is the other way round: a positive proportion of the nodes is unique, and a positive proportion cannot be cut off by removing one link (`typical-networks-doubles-or-unique-vertices`). There is a [page with a picture and a full proof](../what-a-typical-infinite-network-looks-like.md).

What is the group of all symmetries of a typical infinite network? It is amenable, in both cases, but for two different reasons: for the networks that finite networks imitate it is an increasing union of compact groups, and among all networks it is compact (`typical-networks-have-amenable-symmetry-groups`). So a network that finite networks cannot imitate may have a group of symmetries that finite groups describe completely.

And the random networks that are used in probability? The uniform infinite planar triangulation has no symmetry. For Kesten's tree, for percolation on a grid and for the limits of sparse random graphs the group of all symmetries is compact and infinite (`symmetries-of-four-well-known-random-networks`). A compact group means a landmark at every scale, and this is a method: a rare pattern that occurs once in a huge ball cannot be moved.

A finitely generated group without centre is a continuous product of prime factors (`spectrum-of-a-group`). Its largest sofic quotient is put together from the largest sofic quotients of the primes. The primes without finite models can sit exactly on the countable unions of closed sets, and every such pattern occurs (`bad-primes-and-radicals-in-the-spectrum`). All primes can be finite except one, at the limit, that is not sofic. But then it does not get this from the finite ones: what is hidden there consists of elements that no other prime sees.

### How strongly is it hidden?

If `w` is hidden, there is a constant `C` such that in every finite copy the part of the cards moved by `w` is at most `C` times the part for which a relation fails. For one word we have an explicit number: `10^128` for permutations (`explicit-forcing-constant-for-one-hidden-word`). Programme G studies this constant (`forcing-constant-is-area-in-dimension-two`, [only-two-reasons.md](only-two-reasons.md)). For words that are trivial in `G` it is at most the area of `w`. For amenable groups with an aspherical finite presentation there is a lower bound at every density of failures (`finite-models-see-area-in-amenable-groups`). It gives a group in which every nearly correct copy is close to a correct one, but only at a very slow rate: `BS(1,m)` is stable and not polynomially stable (`bs1m-is-stable-but-not-polynomially-stable`). This answers Problem 3 of Becker, Lubotzky and Mosheiff, *Testability in group theory*.

## Open problems

1. **Which groups are whole hidden parts?** This is the main question of the programme. For a group with trivial center: is it enough that it is hidden inside some countable group of its own automorphisms? It is necessary. It is enough if the outer part of that group is sofic. Finite quotients alone do not decide it (Theorem 6). The exact statement and the attempts are on `sofic-radicals-are-read-off-automorphisms`.
2. **Finitely generated amenable groups.** Can a finitely generated amenable group without center be the whole hidden part of a group? A solvable one cannot (Theorem 5), and a simple sofic one can (Theorem 4). We do not know whether the group constructed there is amenable.
3. **The same for matrices.** The criterion of Theorem 1 for groups without center holds for hyperlinear groups, too, but Theorem 2 and the examples with center are for sofic groups. Is there a finitely generated amenable group whose automorphism group is not hyperlinear? Which orders can a central element have that is hidden from all matrix models?
4. **A small number.** *First answer (2026-12-16):* in a lamp group the word `(σzσx)^2` of 8 letters is not 1, but unitary matrices of any size that satisfy all relations of length at most 1300 up to `e` move it by at most `10^64 e` (`explicit-forcing-constant-for-one-hidden-word`). This is a proven gap and not yet a test: the number is far from sharp, and the list of relations is far too long to write down. Find a short list of relations with a constant that one could check in practice.

## Who can use this

- *Topology and algebraic geometry.* Finite coverings of a space see only the shadow of its fundamental group for `P` = finite groups. Deligne's example is of this kind. If the group of a fibre is finitely generated, residually finite and without center, it stays visible in finite coverings of the total space, whatever the base is. (It embeds in the group of the total space, because the kernel of the map between the two groups is the image of the second homotopy group of the base, which is central. Then Baumslag's theorem and the form of Theorem 1 for the class of finite groups apply.)
- *Property testing and quantum games.* Permutations model tests of properties, so there `P` is the class of sofic groups. The strategies of players who share a quantum state are matrices, so there `P` is the class of hyperlinear groups. A hidden word is a rule that nobody wrote down and that every nearly perfect finite strategy must follow. Problem 4 asks how nearly.
- *Group theory.* A test for soficity of an extension that looks only at the kernel: center and automorphisms.

## What is already known

The radical is a standard notion, and its finite version is the finite residual. Theorem 1 combines standard steps: conjugation on a center-free normal subgroup, Baumslag's theorem, and gluing along a central element. For split extensions see G. Arzhantseva and S. R. Gal, https://arxiv.org/abs/1312.7682; for minimal nonsofic groups K. Ersoy, https://arxiv.org/abs/2604.19174, Theorem 1.12. Searches on 2026-12-16 (web and this repository; topic words: finite residual, extension, trivial center, automorphism group, sofic, solvable, stability rate) found no statement of Theorem 1 as an equivalence, of Theorems 2 and 3, or of the answer to Problem 3. We read excerpts in most cases and claim no priority.

**Status.** Theorems 1 to 5 and the result on `BS(1,m)` have written proofs, checked by AI agents only. They rest on the cited theorems, some of which are preprints of 2026.
