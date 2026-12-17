VERDICT: correct
REVIEWER: ref-counting
PROVER: info-typical

*The text below is the reader's report on the first draft. The author only added these header lines and this paragraph, and took out one file path, and put in the final page name. The repairs R1, R2, W1 and W2 were made afterwards by the author; the reader then read the changed wording and had no objections.*

# Review: the dimension of the finite groups is at least log M / (4 log(2M-1))

Reader: ref-counting, 16 December 2026. Read: the drafts of `finite-group-dimension-is-near-a-quarter-or-more` and of its proof (21:57), and the notes of the author. I had no part in writing them.

**VERDICT: Theorem 1 and Theorem 2 are correct. The conclusion in the title is too wide (R1).** The theorems speak about one average, over all kill sets in `S_l`. Two better averages give the same kind of upper bound, and nothing here stops them.

## What I checked

- **Step 1.** `h` equations, a forest: right. `l` odd is used: for `2δ = 0` two edges would coincide. A coset has gaps of at most `l/2`, the complement of `I` is longer. So `M^(l-h)` words for each of at most `l^2` pairs. A proper power repeats itself, so good words are no proper powers.
- **Step 2.** `|V| >= M^h/l^2 - 1`: right.
- **Step 3.** Pieces are shorter than `h < l/4`, also for two cyclic conjugates of one relator and for two inverses. Four pieces are shorter than `l`, so `C(5)`. `T(4)` by signs: right.
- **Step 4.** Dehn's algorithm holds for `C'(1/4)`-`T(4)`. A commutator of two generators has length 4, at most `l/2` for `l >= 8`. Torsion-free and elementary means cyclic. Right.
- **Wise.** His paper was not readable for me either. Campbell and Niblo (arXiv:math/0403456, introduction) quote it: every finitely presented `B(4)`-`T(4)` group acts properly and cocompactly on a CAT(0) cube complex; hyperbolicity is asked only for `B(6)`. `C'(1/4)` gives `B(4)`, since two pieces are shorter than half a relator. That is what step 4 needs. From memory: Wise's abstract names `C'(1/4)`-`T(4)` groups as included.
- **Steps 5 and 6.** Right. `Q_R` is in the class of `torsion-free-cubulated-residually-finite-simple`; one finite simple quotient for the whole finite set is what that theorem gives. Residual finiteness enters only there.
- **Theorem 2.** Part 1: at least `2^v - 1` nonempty traces, each with probability at least `|S_l|^-K`; `v >= q^(d'l)` beats `K log |S_l|`. Part 2: Sauer and Shelah, and `1 - 1/q`. Right.
- **Numbers.** 0.1577, 0.1707, 0.1955 and the limit 1/4: right.

## R1. Is "counted by the relators they kill" the right thing to average?

The idea is right: whether a map survives depends only on its trace. But all traces on all of `S_l` are more than one needs.

**(a) Only the random words count.** Look at the proof of Theorem 1 on `dimension-of-a-target-bounds-its-last-map-proof`. It fixes the `2K` drawn words `z` (relators and a second sample) and exchanges the members of the pairs. The number of traces that enters is `N(z)`, the number of kill sets *on these `2K` words*. Only afterwards it is replaced by the worst case `Π(2K)`. Without this last step the same proof gives, for `K >= 8q`,

    P( some map survives )  <=  2 E min( 1, N(z) 2^(-K/(2q)) ).

So it is enough that typical random words have fewer than `2^(cK)` kill sets, with `c < 1/(2q)`. The set `V` cannot be seen there. The expected number of drawn words in `V` is `2K |V|/|S_l|`, and this tends to 0 at all densities in question if `V` is taken of size about `M^h/l^2`. So Theorem 1 does not limit this method. (In learning theory: entropy for the given distribution, in place of the growth function.)

**(b) Only maximal kill sets count.** A map survives exactly when a *maximal* trace contains all relators. So one may average over maximal traces only, and may take the dimension for families of traces that are cofinal *as traces on `S_l`*. The proof does not show that this number is large. The case `R = V` is allowed, so one single map kills all of `V`, and the traces for smaller `R` may lie in larger ones.

**(c) Where the large mean comes from.** All relators lie in `V` with probability `(|V|/|S_l|)^K`, which is about `exp(-c l K)`. If that happens, at least `2^(|V| - K)` traces survive. This alone makes `E[X]` large. It is a very rare event, and it says nothing about the typical group.

So the sentence "Any proof there must use more than an average over traces" in the notes is not right, and the title of the page needs a limit. I do not know whether (a) or (b) works at any density below 1/2; I only say that the two theorems do not exclude it.

**Repair.**
- Title: "The dimension of the finite groups is at least log M / (4 log(2M-1)), so the average over all kill sets of length `l` cannot show that ...".
- After Theorem 2: "it" is this average, and the bound with `v_l`.
- Under "What this does not say" add (a) and (b) in two sentences. (a) is a good open question for the page: *how many subsets of `2K` random words are kill sets of finite simple quotients?*

## R2. One missing sentence

On main the dimension is the minimum over cofinal families. Say why this is `v_l`: the kernel of a map onto a finite simple group is a maximal normal subgroup, so every cofinal family contains all of them.

## Wishes

- W1. In step 1 say that `l` odd makes the `h` edges different.
- W2. In "Sources" say how Wise's theorem is known (through Campbell and Niblo) until somebody has opened it.
- W3. No search for earlier statements was made; the page says so. That is fine for a page about a method.
