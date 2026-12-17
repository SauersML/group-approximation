---
rg: 2
id: torsion-comes-off-for-free-proof
kind: route
title: "Proof: lift the free group into every extension of F/R, and use the Magnus embedding"
target: torsion-comes-off-for-free
requires:
  - free-abelianized-cover-is-torsion-free
  - check-finite-groups-keep-the-monster
  - properties-blind-to-soluble-kernels
  - magnus-embedding-f-over-n-prime-into-wreath-product
  - abelianized-cover-locally-indicable-iff-no-perfect
  - ordered-group-with-a-law-not-virtually-soluble
  - amenable-left-orderable-groups-are-locally-indicable
  - left-orderable-groups-with-a-law-are-locally-indicable
  - conradian-only-group-not-residually-finite
---

Notation as in the claim. `M` is one of the covers, and `A` is the kernel of `M -> G`. Two remarks are used all the time.

- `F/R^(k) = F/S'` with `S = R^(k-1)`. So a statement on `F/R'` for all `R` can be applied `k` times.
- *Magnus.* `F/R'` lies in the restricted wreath product `Z^n wr G`. The kernel `R/R'` consists of functions `G -> Z^n` with finite support, and `G` acts on them by translation.

**Line 1.** `free-abelianized-cover-is-torsion-free`, applied to `S`. `P(G)` is a subgroup of `F/R'`.

**Line 2.** `A` is soluble, so it is amenable. It is infinite: `R/R^(k)` maps onto `R/R'`, which is free abelian of rank at least 1. For `P(G)` the kernel is `(R ∩ F')/R'`, and `R/(R ∩ F') = RF'/F' = F/F' = Z^n`, because `G` is perfect. The rank of `R/R'` is infinite if `G` is infinite, and `1 + |G|(n-1) > n` if `G` is finite. So the kernel is infinite. A group with an infinite amenable normal subgroup has `L^2`-Betti numbers 0 (Cheeger and Gromov).

**Line 3.** `A` is amenable, so `M -> G` induces an isometric isomorphism in bounded cohomology with real coefficients (Gromov).

**Line 4.** Let `c` be a class in `H_b^2(M; R)`. By line 3 it comes from a class `c_1` in `H_b^2(G; R)`. Let `e` be the image of `c_1` in the ordinary cohomology `H^2(G; R)`, and let `E` be the central extension of `G` by the additive group of real numbers that belongs to `e`. `F` is free, so `F -> G` lifts to `F -> E`. The image of `R` is in the central subgroup, so `R'` is mapped to 1. So we get a homomorphism `F/R^(k) -> E` over `G`, and one from the subgroup `P(G)`. So the pull-back of the extension to `M` splits, and the image of `e` in `H^2(M; R)` is 0. This is also the image of `c`. A bounded class whose image in ordinary cohomology is 0 comes from a quasimorphism.

*More exactly:* the exact sequence `0 -> Hom(M,R) -> Q(M) -> H_b^2(M;R) -> H^2(M;R)`, where `Q(M)` is the space of homogeneous quasimorphisms, gives `Q(M)/Hom(M,R) = H_b^2(G;R)`.

**Line 5.** Corollary 1 of `check-finite-groups-keep-the-monster`. `P(G)` is a subgroup of `M_1(G)`.

**Lines 6 and 7.** The theorem and Corollary 5 of `abelianized-cover-locally-indicable-iff-no-perfect` say that `M_k(G)` is locally indicable exactly if `G` has no finitely generated perfect subgroup other than 1. Now let `G` have one. Then `M_k(G)` is not locally indicable. Neither is `P(G)`: it is finitely generated, perfect and not 1. If `M` had a left order, it would be locally indicable: for amenable groups by Witte Morris, for groups with a law by `left-orderable-groups-with-a-law-are-locally-indicable`, and for soluble-by-periodic groups by Longobardi, Maj and Rhemtulla (Proc. Amer. Math. Soc. 128 (2000), 637-641; we have seen the abstract). For periodic `G` and `k >= 2` this last theorem is needed; the short proof on the page of the criterion is for abelian kernels.

**Line 8.** Corollary 2 of `check-finite-groups-keep-the-monster`.

**Line 9.** Step 2 in the proof of Theorem 1 on the page `ordered-group-with-a-law-not-virtually-soluble`.

**Lines 10 and 16.** `A` is soluble. Amenable and elementary amenable groups are closed under extensions, quotients and subgroups. A free subgroup of rank 2 of `M` meets `A` in 1, so it embeds in `G`; and one of `G` lifts to `M`. `M` maps onto `G`, so `M` has no law if `G` has none.

**Line 11.** If `w = 1` is a law in `G`, the values of `w` in `F/R'` lie in the abelian group `R/R'`.

**Line 12.** An extension of a group with a left order by a torsion-free abelian group has a left order. Exact groups are closed under extensions and subgroups (Kirchberg and Wassermann).

**Lines 13 to 15.** By Magnus it is enough that the property passes to subgroups and from `G` to `Z^n wr G`. For "residually finite" this is a theorem of Gruenberg, because `Z^n` is abelian and residually finite; for "sofic" and "Haagerup" see the two papers in the table.

**Line 17.** The definition of "blind".

**Line 18.** Let `x, y` be in `M_1(G)`, and `G` periodic. For some `m >= 1` the elements `(xy)^m` and `(yx)^m` lie in the abelian group `R/R'`, so `(xy)^m (yx)^m = (yx)^m (xy)^m`. A left order that is not Conradian gives a free subsemigroup of rank 2. See step 3 on the page `conradian-only-group-not-residually-finite`.

**Line 19.** The lemma in step 4 on the same page: if `F/S'` is residually finite, so is `F/S`. It is used for `S = R^(k-1), ..., R`. With line 13: `M_k(G)` is residually finite exactly if `G` is.

*For `P(G)`* (wiki-sq-2). Let `V = R/R'` and `A = (R ∩ F')/R'`, the kernel of `P(G) -> G`. By the same argument it is enough that no `g` in `P(G)` outside `A` commutes with all of `A`. Suppose that `g` does. Write `V` additively, with `g` acting by conjugation. For `v` in `V` the element `(g-1)v` is in the image of `[F,R]`, so in `A`. So `(g-1)^2 = 0` on `V`. The image of `g` in `G` is not 1.

- If it has infinite order: by Magnus `V` lies in a free module over the group ring of `G`, and there `g-1` is injective. So `V = 0`, but `R != 1`.
- If it has finite order `m`: `1 = g^m = 1 + m(g-1)` on `V`. `V` is torsion-free, so `g` acts trivially on `V`. But `F/R` acts faithfully on `R/R'` (Auslander and Lyndon).

**Line 20** (wiki-sq-2). Let `S = R^(k-1)`, let `Φ` be the free profinite group that is the completion of `F`, and `Σ` the closure of `S` in `Φ`. The profinite completion of `F/S'` is `Φ/[Σ,Σ]`, where `[Σ,Σ]` is the closed commutator subgroup. Closed subgroups of `Φ` are projective, and the abelianization of a projective profinite group is torsion-free. Suppose that `g` in `Φ` has prime order `p` modulo `[Σ,Σ]`. If `g` is in `Σ`, this is against `Σ/[Σ,Σ]` torsion-free. If not, let `P` be the closed subgroup generated by `Σ` and `g`. `P/Σ` has order `p`, so `[P,P] <= Σ`. The image of `g` in the torsion-free group `P/[P,P]` has finite order, so `g` is in `[P,P] <= Σ`, a contradiction. *A limit:* so the machine gives no torsion-free group whose profinite completion has torsion.

## The price

**Never simple.** `A` is a normal subgroup, not 1 and not `M`, because `G != 1` for `P(G)`, and `M_k(G)` maps onto `Z^n`.

**Exponential growth if `G` is infinite.** It is enough to treat `M_1(G)`, a quotient of all `M_k(G)`, and `P(G)`. Fix a finite generating set of `M` and an element `r != 1` of `A`, a function on `G` with finite support. There is a constant `c` such that the translates of `r` by elements of distance at least `c` in `G` have disjoint supports. Take a shortest path of length `m` in `G` (for the images of the generators), and the word `s_1 s_2 ... s_m` along it. After each `c`-th letter put either `r` or nothing. The `2^(m/c)` words that one gets have length at most a constant times `m`. They have the same image in `G`, and they differ by sums of different sets of translates of `r` with disjoint supports. So they are different elements of `M`.

**Never property (T).** `M_k(G)` maps onto `Z^n`. Suppose that `P(G)` has (T). Then `G` has it too. If `G` is finite, `P(G)` is infinite and amenable, a contradiction. So let `G` be infinite, `H = l^2(G)`, and `π` the left regular representation. Its only invariant vector is 0.

- Choose any vectors `h_1, ..., h_n` in `H`. There is exactly one cocycle `b : F -> H` for `π` with `b(x_i) = h_i`. On `R` it is a homomorphism to the additive group of `H`, so it is 0 on `R'`. So `b` gives a cocycle on `P(G) = F'/R'`.
- As `P(G)` has (T), this one is a coboundary `g -> π(g)v - v`. So `b = 0` on `R ∩ F'`, and `b` defines a homomorphism `R/(R ∩ F') -> H`. It is equivariant for `F`. `F` acts trivially on `R/(R ∩ F')`, a subgroup of `F/F'`. So all its values are invariant vectors, that is, 0. So `b = 0` on `R`, and `b` is a cocycle of `G`.
- As `G` has (T), `b` is a coboundary: there is `v` in `H` with `h_i = π(x_i)v - v` for all `i`.

So the map `H -> H^n`, `v -> (π(x_i)v - v)_i`, is onto. It is injective, because `H` has no invariant vectors except 0. It commutes with the right translations by `G`. So `H` and `H^n` have the same dimension over the von Neumann algebra of `G`. But these dimensions are 1 and `n >= 2`. QED
