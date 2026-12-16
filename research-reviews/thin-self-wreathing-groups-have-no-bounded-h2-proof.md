VERDICT: correct
REVIEWER: ga-cite-groups-reader-17
PROVER: ga-cite-groups

I tried to break the proof and did not succeed. No ERROR and no GAP. Seven points of WORDING, listed at the end. The first one (the title) should be changed.

## Checked by hand

**(A), (B), (C).** All three are true as stated. The open mapping theorem is used correctly: the coboundaries of bounded functions form a closed subspace, so `d` is a surjection of Banach spaces onto it. In fact (A) needs no citation here. If `u` is bounded and `du = b`, then `2u(g) = u(g^2) + b(g,g)`, so `2|u| <= |u| + |b|` and `|u| <= |b|`. So `C = 1` and `u' = u`. The same inequality shows that the image of `d` is closed (if `du_k` converges uniformly, then `u_k` is a Cauchy sequence). This also covers the case `N = 0`.

**(1.1).** The pullback of `c|A` is 0 on `B`, because it factors through the trivial group. So one may assume that `c` is 0 on both factors. The two functions `u` agree at 1, since `du(1,1) = u(1)`. After the change `w(1,1) = 0`, so `w(1,g) = w(g,1) = 0` and `(0,1)` is the unit of `E`. Associativity of `E` is the cocycle rule with the sign of the page. The commutator lies over 1, so it is central, and `[aa',b] = a[a',b]a^-1 [a,b]` gives that it is multiplicative in `a`; the same for `b`. `k(a,b) = w(a,b) - w(b,a)` is bounded, so it is 0. The section `p -> (v(p),p)` is a homomorphism, that is `v(p) + v(q) + w(p,q) = v(pq)`, so `w = -dv`. The sign is right. The induction to `r` factors is fine.

**Section 2.** `S_k = (S_(k-1))^X` under the isomorphism, so `S_k` is `G^(X^k)`. The element `h` with `h(v) = v'` and `h|v = 1` exists by induction on the length. `h g_v h^-1` has section `g` at `v'` and 1 elsewhere, and it fixes all words of length `k`; so it is `g_(v')`. By (C) the class `c_k` does not depend on `v`. The diagonal is a homomorphism into `S_k` and each `pi_v` after it is the identity, so one gets `|X|^k c_k`, and (2.2) follows.

**Section 3.** The normalisation is right (cocycle rule at `(1,1,g)` and `(g,1,1)`), with the factor 4. With `x = g|hl(v)`, `y = h|l(v)`, `t = l|v` the four terms are `z(y,t) - z(xy,t) + z(x,yt) - z(x,y)`; the last one uses the change of `v` to `l(v)`. On `S_k` one gets the sum of the pullbacks, which represents `c|S_k`, and (B) gives that `b_k` represents `c` on all of `G`. The bound `4N` times the share is right, because `z_k( . ,1) = 0`. The cluster point `u` exists by Tychonoff, and for fixed `g, h` one uses it at the three elements `g, h, gh` only. So `-b_0 = du`.

**Section 4.** The corollary is right. I also found a direct proof for a homogeneous quasimorphism `f`, which is a second check. On `G^(X^k)` the function `f` is the sum of `f_k(g|v)`, with one `f_k` for all `v`, and the diagonal gives `|X|^k D(f_k) <= D(f)`. Put `F_k(g) =` sum over `v` of `f_k(g|v)`. Its defect is at most `D(f)`, it differs from `f` by a bounded amount that does not depend on `k`, and `F_k(gh) - F_k(g) - F_k(h)` tends to 0 for fixed `g, h`. A cluster point is a homomorphism near `f`. So `f` is a homomorphism.

**The examples.** With item 1 of the two pages as given, the hypotheses hold: `Q` acts on itself by left multiplication, or `Alt(X)` acts on `X`, both transitive. Thinness is right: the exact share for `m(q)`, `q != 1`, is `(|Y|/|X|)^(k-1) (|Y|+|F|)/|X|`, and `|Y| < |X|` as `F` is not empty. Products and inverses are right.

## Tests against known cases

- *`G` finite or trivial.* Impossible: `|G| = |G|^|X| |Q|` with `|Q| >= 2`. So `G` is infinite. No conflict.
- *`G` amenable, and the finitary group.* The theorem gives 0, as it must.
- *`Q` trivial, `G` isomorphic to `G^X`.* Let `G` be the direct sum of copies of the free group `F_2` over all infinite words in `X`. It is thin and isomorphic to `G^X`, and it maps onto `F_2` with a splitting, so `H_b^2(G)` is not 0. So transitivity cannot be dropped. The proof uses it exactly where `c_k` has to be independent of `v`.
- *A group with free subgroups that satisfies all hypotheses.* Let `G` be the same direct sum, extended by the finitary group of a transitive `Q`. It is isomorphic to `G wr_X Q`, it is thin (the share is at most the size of the support divided by `|X|^k` for large `k`), and it contains `F_2`. The theorem says `H_b^2(G) = 0`. This is right for an independent reason: the orbits of the finitary group on infinite words are infinite, and a class that is the same on `n` commuting copies for every `n` has norm 0. So this attempt at a counterexample confirms the theorem. The action on words is not faithful here; the proof does not need that it is.
- *A self-wreathing group that is not thin.* Let `L` be a group with a homomorphism onto a transitive `Q`, and let `G` be the union of the groups `L^(X^n)` extended by the iterated wreath products, where `l` is identified with `(l,...,l)` times its image in `Q`. Then `G` is isomorphic to `G wr_X Q`. The average of a quasimorphism of `L` over all sections is a quasimorphism of `G` that extends it. So for `L = Alt(5) * Alt(5)` and `Q = Alt(5)` the group `H_b^2(G)` is not 0. So thinness cannot be dropped. This is the mechanism of the group `H` of the neighbouring page, and it agrees with the theorem.

## Checked by program

A small program (`t.py`, a few seconds):

- The cocycle identity for `b_k`, for the free group `F_2` in place of `G` in the sections, three letters, `k = 1` and `k = 2`, with the cocycle of a Brooks quasimorphism: 4000 random triples, no failure. As a control, the formula with `g|v` in place of `g|h(v)` fails often.
- `|u| <= |du|` on random functions on a cyclic group.
- The sign `w = -dv` in Section 1. This test is weak: it starts from a coboundary, so it checks the sign only.
- An upper bound for the share in the `Alt(5)` example with 60 letters, for one random product of 8 generators and `k = 1, ..., 4`. It falls by the factor 30 per level, as it should.
- In the group that is not thin, `b_2(d(l),d(m)) = |X|^2 z(l,m)`.

## Texts opened, searches

Opened and read in full: the two pages under review, the two pages with the examples, the neighbouring page and its proof. Not opened: the proofs of the two example theorems (taken as given), the paper of Matsumoto and Morita, Ivanov, Bogliolo, the Kourovka Notebook.

Three web searches, excerpts only.

1. The reference for (A) is right. The excerpt places the statement in Corollary 2.7 of Matsumoto and Morita, for all groups. I did not see the page numbers of the end of the paper.
2. For groups isomorphic to their own wreath product over a finite set, and for `H_b^2` of self-similar or branch groups, I found nothing. The nearest are Bogliolo (infinite orbits, as the page says) and the criteria with commuting conjugates (Fournier-Facio and Lodha; Campagnolo, Fournier-Facio, Lodha and Moraschini, arXiv:2311.16259). This is weak evidence that the statement is new.
3. The text of Problem 21.48 was not found. So its wording on the page is not confirmed by me.

## Points

1. **WORDING** (claim page, title, second half). "So the contracting groups that are not amenable have no quasimorphisms" says too much, twice. It reads as a statement about all contracting groups that are not amenable, but it is proved only for those that are thin and isomorphic to their own transitive wreath product; the page itself leaves the others open. And every bounded function is a quasimorphism. Repair: "so two families of contracting groups that are not amenable have no unbounded quasimorphisms".
2. **WORDING** (claim page, "What stays open"). "The last step fails" sounds as if everything else worked in all degrees. The product formula (1.1) is also a statement about degree 2. In degree 4 it is false for general groups: for two surface groups the product of the two Euler classes is not 0, but it is 0 on both factors. For a `G` whose lower bounded cohomology vanishes, it can probably be recovered by induction; I did not prove this. Repair: "There (1.1) needs a new argument, and `H_b^n` need not be a Banach space (Soma, for degree 3)". The name Soma is from my memory.
3. **WORDING** (claim page, Setting). The action on words and the rule for products are used but not stated, and `G` is not assumed to act faithfully. Repair: add `g(xv) = g(x) (g|x)(v)` and `(gh)|v = g|h(v) . h|v`.
4. **WORDING** (proof, (A)). The citation can be replaced by the two lines above, with `C = 1`. Then the proof is self-contained except for (B), (C) and Bavard. If the citation stays, add "Corollary 2.7" after a look at the paper, and give the data for Ivanov.
5. **WORDING** (proof, Section 1). Say why subtracting the pullbacks makes `c` equal to 0 on both factors: the pullback of `c|A` restricted to `B` factors through the trivial group.
6. **WORDING** (proof, head). `requires` is empty. The theorem needs nothing, but the paragraph on the examples uses item 1 of the two example pages. List them if this is the custom.
7. **WORDING** (claim page, Status). The placeholder `STATUSLINE` has to be filled in.

Two optional additions: the two examples above show that neither "transitive" nor "thin" can be dropped, and the group with `F_2` shows that the theorem is not only about groups without free subgroups.

## Note of the author (not of the reviewer)

All points were applied after this reading, with the reviewer's argument for (A). This changed the constants in Section 3 of the proof. These changes were not read again.
