# Counted, but not heard: a group must not commute with its own double

A finite set with permutations can imitate an infinite group in two ways. It can get the *counting* right: elements that are not 1 move nearly all points, and the products are right at nearly all points. A group that allows this for each finite part of it is called *sofic*. Or it can get the *tones* right: each sum of group elements, seen as an operator, has nearly the same norm as in the infinite group. A group that allows the second also allows the first, but not the other way round. This page shows a simple reason why it can be impossible.

![Four panels. The six points are the elements of the group S_3. First: the letters a and b multiply from the left, and all six points hang together. Second: their doubles multiply from the right, and again all points hang together. Third: a letter together with its double acts by conjugation, and the points fall into three pieces with 1, 2 and 3 points. Fourth: the tones. For the letters it is 0.75, below the allowed value 0.87. For both at once it is 1.00, which is too loud.](heard-exactly.svg)

**In one sentence.** If finite permutations hear a group exactly, then each nonamenable subgroup must in the end reach every point from every point; and if such a subgroup commutes with a conjugate of itself, there is no room for that.

**Where the swap enters.** Let `F` be a free group with two generators. The argument does not touch `F x F`. There the first factor may act on a finite group `Q` by multiplication from the left and the second one from the right, each through its own map from `F` onto `Q`. Both reach all points, and nothing is wrong so far. But suppose that an element `t` of the group exchanges the two factors. Then the two maps are the same, up to an automorphism `θ` of `Q`. A letter together with its double now acts by `q -> a q θ(a)^(-1)`, in the simplest case by conjugation. These pairs form a nonamenable group again, so they would have to reach all points, too. But conjugation never moves the point 1. (For general `θ` one needs the proofs below.)

## What it means to hear a group

Let `Γ` be a countable group and `λ` its action on `l^2(Γ)` by multiplication from the left. For a finite set `X` let `l^2_0(X)` be the space of the complex functions on `X` with sum 0. (The constant functions are fixed by every permutation. We leave them out.)

Let `X_1, X_2, ...` be finite sets, each with at least two points, and for each `n` let `σ_n` be a map from `Γ` to the permutations of `X_n`. We do not ask that `σ_n` is a homomorphism. Let `p` be a finite sum of products of group elements and their adjoints, with complex coefficients. In it one can replace each group element `g` by the operator `σ_n(g)` on `l^2_0(X_n)`, or by `λ(g)`. We say that the `σ_n` *hear `Γ` exactly* if

    |p(σ_n)|  tends to  |p(λ)|        for each such p.

Here `|...|` is the norm of an operator. One also says that the `σ_n` converge *strongly*. If all `σ_n` are homomorphisms, `Γ` is called *purely permutation field*.

**Lemma 1 (no small mistakes).** Suppose that the `σ_n` hear `Γ` exactly. For all `g`, `h` in `Γ` we have `σ_n(g) σ_n(h) = σ_n(gh)` for all large `n`. If `g` is not 1, then `σ_n(g)` is not 1 for all large `n`.

*Proof.* Let two permutations `P`, `Q` of `X` differ at the point `x`. Let `f` be 1 at `x` and 0 elsewhere, minus the constant `1/|X|`. Then `|f| <= 1`, and `Pf - Qf` is 1 at one point, -1 at another one and 0 elsewhere, so `|P - Q| >= sqrt(2)`. But the norm of `σ_n(g) σ_n(h) - σ_n(gh)` tends to 0. So the two permutations are equal for all large `n`. With `g = h = 1` this gives `σ_n(1) = 1` for all large `n`. If `g` is not 1, then `|λ(g) - λ(1)| >= sqrt(2)`, so `σ_n(g)` and `σ_n(1)` are different for all large `n`. QED

So each finite list of equations and inequalities between group elements holds exactly for all large `n`. For the equations this is much stronger than for sofic groups, where one allows a small share of mistakes. But an imitation that counts must move nearly all points for `g` other than 1, and hearing alone does not give that. (A group that is heard exactly has other finite imitations that count: by Lemma 1 each finite part of it can be copied without mistakes into a finite group, and this group acts on itself.)

**Lemma 2 (one piece).** Suppose that the `σ_n` hear `Γ` exactly, and let `h_1, ..., h_k` generate a subgroup `H` that is not [amenable](small-edges.md). Then for all large `n` the permutations `σ_n(h_1), ..., σ_n(h_k)` generate a *transitive* group: from each point one can reach every other one.

*Proof.* Let `p` be the average of the `2k` elements `h_i` and their adjoints. The space `l^2(Γ)` splits into copies of `l^2(H)`. So by [Kesten's theorem](runs-away.md) the norm of `p(λ)` is a number `ρ < 1`. If the permutations are not transitive, there is a piece `O` of `X_n`, not empty and not everything, which they map to itself. The function that is 1 on `O` and 0 elsewhere, minus its mean, is in `l^2_0(X_n)`, is not 0, and is fixed by `p(σ_n)`. So `|p(σ_n)| >= 1`. This can happen only for finitely many `n`. QED

**Lemma 3 (two commuting groups).** Let `A` and `B` be transitive groups of permutations of a finite set `X`, and let each element of `A` commute with each element of `B`. Then for all points `x`, `y` there is exactly one `a` in `A` with `ax = y`. In particular `|A| = |X|`. The same holds for `B`.

*Proof.* Let `a` fix a point `x`. Then `a` fixes `bx` for each `b` in `B`, since `abx = bax = bx`. So `a` fixes all points, that is, `a = 1`. If `ax = a'x`, then `a^(-1)a'` fixes `x`, so `a = a'`. QED

The proof shows more: *a permutation that commutes with all elements of a transitive group is 1 as soon as it fixes one point.*

## The swap

**Theorem 1.** Let `Γ` be heard exactly by finite permutations. Let `G` be a subgroup that is not amenable, and let `t` in `Γ` satisfy `t^2 = 1`. Then `G` and `tGt^(-1)` do not commute.

*Proof.* Suppose that they commute. An increasing union of amenable groups is amenable. So `G` has a subgroup with finitely many generators that is not amenable, and we may assume that `G` itself is generated by `g_1, ..., g_k`. For `g` in `G` put

    d(g)  =  g · tgt^(-1).

As the two groups commute, `d` is a homomorphism. If `d(g) = 1`, then `g^(-1) = tgt^(-1)` commutes with `G`, so the kernel of `d` is abelian. If the image `d(G)` were amenable, then `G` would be amenable as an extension. So `d(G)` is not amenable.

Now let `n` be large, `X = X_n`, `a_i = σ_n(g_i)` and `s = σ_n(t)`. By Lemma 1 we have `s^2 = 1`, and each `a_i` commutes with each `s a_j s^(-1)`. Let `A` be the group generated by the `a_i`, and `B = sAs^(-1)`. So `A` and `B` commute. By Lemma 2 `A` is transitive, and then so is `B`. By Lemma 3 `|A| = |X|`.

By Lemma 1 and Lemma 2 the permutations `a_i · s a_i s^(-1)` generate a transitive group, too. It consists of all `a · sas^(-1)` with `a` in `A`. Call it `D`. It has at most `|A| = |X|` elements, and it needs `|X|` elements to reach all points from one point. So

> different `a` give different elements `a · sas^(-1)`, and only the identity in `D` has a fixed point.        (1)

As `s^2 = 1`, the permutation `s` commutes with `D`: `s (a · sas^(-1)) s^(-1) = sas^(-1) · a = a · sas^(-1)`.

Take a point `x`. As `A` is transitive, `sx = ax` for some `a` in `A`. So

    x  =  s(sx)  =  s a x  =  (sas^(-1)) s x  =  (sas^(-1)) a x.

So `a · sas^(-1)` fixes `x`. By (1) `a = 1`, and so `sx = x`. Now `s` commutes with the transitive group `D` and has a fixed point, so `s = 1`. But then `B = A`, and `A` commutes with itself. So `A` is abelian for all large `n`, and by Lemma 1 `G` is abelian. But abelian groups are amenable, a contradiction. QED

**Three test tones.** Let `F` be the free group with the generators `a`, `b`, and let `W` be generated by `F` and an element `t` with `t^2 = 1` such that `F` and its double `tFt^(-1)` commute and have only 1 in common. This is the *wreath product* of `F` with the group of order 2. The proof shows: for *every* action of `W` on a finite set `X` with at least two points, at least one of three tones on `l^2_0(X)` is wrong.

- The average of `a`, `b` and their inverses has norm 1 instead of `sqrt(3)/2 = 0.866...`.
- The average of `a·tat^(-1)`, `b·tbt^(-1)` and their inverses has norm 1 instead of `0.866...`.
- `1 - aba^(-1)b^(-1)` has norm 0 instead of 2.

Indeed, if the first two norms are below 1, then `F` and the group of all `g · tgt^(-1)` act transitively, the proof gives that `t` acts as 1, and so `a` and `b` commute on `X`. So the finite actions of `W` do not even come near.

## Any conjugate

**Theorem 2.** Let `Γ` be heard exactly by finite permutations, let `G` be a subgroup that is not amenable, and let `t` be any element of `Γ`. Then `G` and `tGt^(-1)` do not commute.

*Proof.* This needs a deep theorem about finite groups. We begin as before, up to (1); there `t^2 = 1` was not used. So `A` and `B = sAs^(-1)` commute, (1) holds, and by Lemma 3 for each two points exactly one element of `A` takes the first to the second. The same holds for `B`.

*`A` is equal to its commutator group.* The quotient of `G` by its commutator group `[G, G]` is abelian. So `[G, G]` is not amenable, and it contains a subgroup `L` with finitely many generators that is not amenable. Let `l_1, ..., l_m` generate `L`. Each `l_j` is a fixed product of commutators of words in the `g_i`. So by Lemma 1, for all large `n` the permutations `σ_n(l_j)` lie in `[A, A]`, and by Lemma 2 they generate a transitive group. A transitive subgroup of `A` has at least `|X| = |A|` elements. So `[A, A] = A`.

*A map that fixes only 1.* Fix a point `x`. For `a` in `A` let `θ(a)` be the element of `A` with

    sas^(-1) x  =  θ(a)^(-1) x.

This is a homomorphism: `sas^(-1) · sa's^(-1) x = sas^(-1) θ(a')^(-1) x = θ(a')^(-1) sas^(-1) x = θ(a')^(-1) θ(a)^(-1) x = (θ(a) θ(a'))^(-1) x`. If `θ(a) = 1`, then `sas^(-1)` fixes `x`, so `a = 1`. So `θ` is an automorphism of the finite group `A`. If `θ(a) = a`, then `a · sas^(-1) x = a a^(-1) x = x`, so `a = 1` by (1). So `θ` fixes only 1.

P. Rowley (1995) proved, with the classification of the finite simple groups: a finite group with an automorphism that fixes only 1 is solvable. But a solvable group that is equal to its commutator group is trivial. So `A = 1`. As `A` is transitive, `X` has only one point, a contradiction. QED

## What it excludes

No finite permutations hear the groups in this list exactly. Except for some of the wreath products they are all *residually finite*: each element other than 1 survives in some finite quotient. So finite permutations can count them as well as one likes.

- *Wreath products.* Let `G` and `H` be countable, `G` not amenable and `H` not trivial. The *wreath product* of `G` with `H` is generated by `H` and one copy of `G` for each element of `H`; the copies commute, and `H` permutes them in the same way as it permutes its own elements. So it is not heard exactly. If `H` has no element of order 2, this uses Theorem 2. (The wreath product is residually finite exactly if `G` is residually finite and `H` is finite.)
- *Outer automorphisms of free groups.* In `Out(F_n)`, `n >= 3`, let `G` consist of the automorphisms that send `x_3` to `u x_3` and fix the other `x_i`, for all words `u` in `x_1` and `x_2`. Let `t` send `x_3` to its inverse. Then `t^2 = 1`, and `tGt^(-1)` consists of the automorphisms that send `x_3` to `x_3 u`. The two groups commute. They stay free in `Out(F_n)`, since a conjugation that fixes `x_1` and `x_2` is trivial. The same works in `Aut(F_n)`.
- *Mapping class groups* of closed orientable surfaces with at least two handles: `G` is generated by the twists along two curves in the first handle that meet once, and `t` is a rotation of order 2 that exchanges the first two handles. `G` is not amenable, since it maps onto `SL_2(Z)`. With Theorem 2 this also works for surfaces with punctures that may be permuted: with at least two handles, with one handle and at least 4 punctures, and for the sphere with at least 6 punctures ([details](who-is-heard.md)).
- *Braid groups* with at least six strands: `G` is the braid group of the strands 1, 2, 3, and `t` carries them to the strands 4, 5, 6. Again `G` maps onto `SL_2(Z)`. Here Theorem 2 is used.

**Finite index.** The product `F x F` has index 2 in the group `W` above. If `F x F` can be heard exactly by finite permutations, then this property does not pass to larger groups in which the first one has index 2. Whether `F x F` can be heard is a question of M. Magee, and we do not answer it. What a yes or a no would give is on the page [Who is heard?](who-is-heard.md), with a table of known and open cases. Theorem 2 says nothing about it: in `F x F` a nonamenable subgroup never commutes with a conjugate of itself.

*Proof of the last sentence.* Conjugation in `F x F` acts on each of the two projections as a conjugation in `F`. A subgroup with two abelian projections is abelian. So a nonamenable subgroup has a nonabelian projection to one factor, and its conjugate has a nonabelian projection to the same factor. Two nonabelian subgroups of a free group do not commute. QED

**With unitary matrices it is different.** One can also try to hear a group with finite groups of unitary matrices instead of permutations. By the work named below this is possible for `F x F`, and then also for `W`. So permutations are the obstacle here, not finiteness.

## Where it comes from

Lemmas 1 to 3 are standard. M. Magee, *Strong convergence of unitary and permutation representations of discrete groups*, arXiv:2503.21619, Proposition 2.7, used Lemmas 2 and 3 to show that `F x F x F` is not heard exactly by finite permutations; there also is the question about `F x F` (2.8). Gao, Kunnawalkam Elayavalli, Manzoor and Patchell, arXiv:2603.24502, state that the same argument excludes `G x H x K` with `G`, `H` not amenable and `K` not abelian. They show that hearing by finite groups of matrices passes to larger groups with finite index, and say that for permutations this seems open. For wreath products with at least three copies, and for groups that contain `F x F x F`, Magee's argument is enough. We found no earlier statement of Theorems 1 and 2, which need only two commuting groups, nor of what follows for `W`, for `Out(F_3)`, which contains no `F x F x F` (C. Horbez and R. Wade, arXiv:1901.07433), and for groups of finite index. On 16 December 2026 we made five short searches, read the passages on permutations and on larger groups in the first two papers, and searched their full texts, that of R. van Handel's survey and those of four related papers for these groups. Rowley's theorem is in Journal of Algebra 174 (1995), 724-727; we know it from memory and from papers that quote it.

## Who has checked this

The paragraph "Where the swap enters", the sentence on surfaces with punctures and the picture were added later; an AI reader checked the paragraph and the sentence. One AI agent besides the author read the page line by line and tried to break it. It found both theorems and their proofs correct, except for one missing explanation in Theorem 2, and found two sentences around them false and the first computer test empty. These repairs are made. A second AI agent then read the whole page and found the theorems and the repaired sentences correct. A small program went through all permutations `a`, `b` of at most six points and, up to renaming the points, all `t` with `t^2 = 1`, such that `a`, `b` commute with `tat`, `tbt`. There are 743 cases with `t` not 1 in which `a`, `b` generate a transitive group; in 144 of them `a` and `b` do not commute. In none of them do `a·tat`, `b·tbt` generate a transitive group, as the proof says. No human expert has checked the page.
