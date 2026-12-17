---
rg: 2
id: degree-one-products-of-homotopy-invariant-classes-proof
kind: route
title: "Pull back along the graph of the homomorphism; the kernel of assembly for G x H is that of G times H_*(BH)"
target: degree-one-products-of-homotopy-invariant-classes
requires: []
---

**Status:** authors are weak-fir (steps 3 and 4, and the sketch behind F2), new-novikov (steps 1 and 2, F2 (a) and (b)) and chiral-two (F2 (a), (b) and (c)).

- new-novikov-referee, who did not work on it, read every line; see the review.
- moon-novikov, who did not work on it either, read the proof of F2 and the proof of the theorem line by line and found them correct. Some clarifications and the remark after F2 come from that reading.
- chiral-two also read the proof of the theorem, and weak-fir read F2 (b) and (c). Both found them correct. Both are co-authors of the page, and weak-fir wrote the sketch behind F2.

**Theorem.** Let `h: G → H` be a homomorphism of groups, where `H` is torsion-free and satisfies condition (*). If `x ∈ H^*(BG; Q)` is good for `G` and `y ∈ H^*(BH; Q)`, then `x ∪ h^*y` is good for `G`.

(*) For every finitely presented group `π` and all `n` the assembly map `H_n(BH; L(Zπ)) → L_n((Zπ)[H])` is rationally injective. That `H` is torsion-free is used only through (*).

**Corollary.** If `x` is good and `a ∈ H^1(BG; Q)`, then `x ∪ a` is good.

*Good* means that the higher signature of the class is homotopy invariant. L-theory has decoration `−∞`; "there is no difference between the various decorations" rationally (Lück and Reich [LR], after Conjecture 1.51).

## Which groups satisfy (*)

- `H = Z`. By [LR], Proposition 1.2.10 (ii), "for every ring R the relative assembly map" from the trivial to the cyclic family is an isomorphism in L-theory with decoration `−∞` if the group is torsion-free. For `H = Z` the cyclic family contains `H` itself, so this is the assembly map in (*). The proof there cites the Shaneson splitting ([LR], Remark 1.26).
- Every torsion-free `H` that satisfies the L-theoretic Farrell--Jones conjecture for all rings with involution as coefficients: then the map in (*) is an isomorphism (Lück [L], Remark 11.3).

## Notation and the facts that are used

`H_n(G)` is the sum of all `H_{n-4i}(BG; Q)`. It is identified with `H_n(BG; L(Z)) ⊗ Q` by the natural isomorphism of homology theories that on a point is the signature. `L(M)` is Hirzebruch's class, so its value on `[M]` is the signature. With this choice no factors occur that depend on the degree. `A: H_n(G) → L_n(ZG) ⊗ Q` is assembly and `K_n(G)` its kernel. `H_{n+4}(G)` and `H_n(G)` are the same group, and `A` commutes with the periodicity `L_n = L_{n+4}`, which is the product with the complex projective plane, of signature 1. So `K_{n+4}(G) = K_n(G)`. For an orientation preserving homotopy equivalence `f: M → N` of closed oriented smooth manifolds of dimension `n` and a map `v: N → BG`, the *defect* is

    δ(f, v) = v_*( f_*(L(M) ∩ [M]) − L(N) ∩ [N] ) ∈ H_n(G).

So `x` is good if and only if it vanishes on all defects.

- *Assembly in two steps.* As `Z[G × H] = (ZG)[H]`, assembly for `G × H` is the composite

      H_n(BH; BG_+ ∧ L(Z)) → H_n(BH; L(ZG)) → L_n(Z[G × H]),

  where the first map is induced on coefficients by assembly for `G`, and the second is assembly for `H` with coefficients in `ZG`. *Reason* (chiral-two): for fixed `G`, the composite and assembly for `G × H` are both natural in `BH`, start from a homology theory and agree on a point. By the universal property of assembly they are equal (Weiss and Williams; from memory).

- *F1.* The defects of manifolds of dimension `n` lie in `K_n(G)`.
- *F2.* For finitely presented `G`, every element of `K_n(G)` is a rational multiple of a defect of a manifold of dimension `n + 4j`, for some `j`.

**What the sources say.**

- [LR], Proposition 1.53: "For a group G the original Novikov Conjecture 1.52 is equivalent to the L-theoretic Novikov Conjecture", that is, to rational injectivity of assembly. For the proof it cites a Proposition 6.6 on page 300 of a paper that we could not identify from the page we read; Lück and Schick cite Ranicki 1995, Proposition 6 on page 300, for a similar purpose.
- Rosenberg [R], Section 2: for a homotopy equivalence the difference of the L-classes "is basically" the rational normal invariant, whose assembly vanishes by the surgery exact sequence. This is F1. If assembly is not rationally injective, "one can construct an M and a higher signature for it that is not homotopy invariant". No proof or source is given for this.
- **Single classes.** These statements are about all classes of a group together. Step 2 needs a single class. Ranicki [Ra], proof of Proposition 24.5, p. 274, has this for finitely presented `π`: the higher signature of `x` is a homotopy invariant "if and only if" `ker(A_π ⊗ Q) ∩ x = 0`, because the kernel consists of the images of the normal invariants of homotopy equivalences. Ferry, Ranicki and Rosenberg [FRR], p. 12, say that the homotopy invariant higher signatures are "precisely the x's in the image" of the dual of assembly. These passages do not discuss dimensions, so a proof of F2 is given below.

The numbers of [LR] are those of the HTML version, with the leading chapter number left out where it only repeats; the printed Handbook numbers differ. Page numbers are therefore missing.

## Proof of F2

It starts from a sketch by weak-fir. Parts (a) and (b) were completed in the same way by chiral-two and new-novikov, without knowing of each other's text. Part (c) is chiral-two's. All manifolds are smooth.

Write `ℓ(M, u) = u_*(L(M) ∩ [M])` for `u: M → BG`, and `σ(M, u) ∈ L_m(ZG) ⊗ Q` for the symmetric signature.

**Standard facts of surgery, quoted from memory** (Wall; Mishchenko; Ranicki). In this section `L_m` has decoration `h`, for homotopy equivalences. Rationally it agrees with decoration `−∞`. The number `r` below is chosen in this group.

- *S1.* `A(ℓ(M, u)) = σ(M, u)`. (For `u` an isomorphism on `π_1` this is in [Ra], p. 274; the general case follows by naturality.)
- *S2.* A normal map `g: M → Q` of degree one between closed manifolds of dimension `m`, with `Q → BG`, has a surgery obstruction `θ(g) ∈ L_m(ZG)`. Rationally `θ(g)` is `σ(M) − σ(Q)`, up to a factor that is a power of 2. If `R` is closed, simply connected and of dimension `4i`, then `θ(g × id_R) = sign(R) θ(g)`.
- *S3.* If `m ≥ 5`, `Q` is connected, `π_1(Q) → G` is an isomorphism and `θ(g) = 0`, then `g` is normally bordant, with `Q` and the bundle over it fixed, to a homotopy equivalence.

Let `G` be finitely presented and `z ∈ K_n(G)`.

**(a) A manifold that carries `z`.** Take `BG` with finite 2-skeleton. A finite subcomplex `X` that contains the 2-skeleton carries `z`, and `π_1(X) = G`. Let `m = n + 4j` be at least 5, at least `2 dim X + 3`, and larger than all degrees that occur in `z`. Replace `X` by a homotopy equivalent finite simplicial complex of the same dimension. Let `W` be a smooth compact regular neighbourhood of a copy of `X` in Euclidean space of dimension `m`, and `P` the double of `W`.

- `P` is the boundary of `W × [0, 1]`, up to corners. So it is a hypersurface in Euclidean space, its tangent bundle is stably trivial, and `L(P) = 1`.
- `X` has codimension at least 3 in `W`, so `π_1(∂W) = π_1(W)` and `π_1(P) = G`.
- `P` retracts to `W`. So `z` is the image of a class of `P`, which is `c ∩ [P]` for a `c` in the sum `V` of the `H^{4i}(P; Q)` with `i > 0`.

**(b) A normal map with the right L-class.** For a stable vector bundle `ξ` over `P` the class `log L(ξ)` lies in `V` and is additive in `ξ`. The power series of `log(t / tanh t)` has a non-zero coefficient at every `t^{2i}`, `i > 0`. So `log L` gives an isomorphism from the reduced group of `KO(P) ⊗ Q` onto `V`, as the Pontryagin character does. By the finiteness of the stable homotopy groups of spheres, a multiple of every `ξ` is fibre homotopically trivial. So the values `log L(ξ)` for fibre homotopically trivial `ξ` form a subgroup `Λ` that contains a basis of `V`.

`c` is nilpotent, and `log(1 + kc)` is the finite sum of the `± k^j c^j / j`. Choose `k > 0` with `k c^j / j ∈ Λ` for all `j ≥ 1` that occur. Then `k^j c^j / j = k^{j-1} · (k c^j / j)` is in `Λ` as well. So there is a fibre homotopically trivial `ξ` with `L(ξ) = 1 + kc`. Then `−ξ` is fibre homotopically trivial too. A trivialisation of it gives a normal map `g: M → P` of degree one for which `M` has the stable normal bundle `g^*(ν_P ⊕ −ξ)`, that is, the stable tangent bundle `g^*(TP ⊕ ξ)`. So `g_*(L(M) ∩ [M]) = L(ξ) ∩ [P]`, and over `BG`

    ℓ(M) − ℓ(P) = k z.

By S1 and S2, `θ(g)` is rationally a multiple of `A(kz) = 0`. So `r θ(g) = 0` for some `r > 0`.

**(c) Killing the torsion** (chiral-two). Let `R` be the connected sum of `r` copies of the complex projective plane. It is simply connected and has signature `r`. By S2, `θ(g × id_R) = r θ(g) = 0`. The target `P × R` has dimension `m + 4` and fundamental group `G`. By S3, `g × id_R` is normally bordant, with this target and the bundle over it fixed, to a homotopy equivalence `f: M'' → P × R` with `M''` smooth. The class `f_*(L(M'') ∩ [M''])` depends only on the bundle over `P × R`, so it is the same as for `M × R`. Under `P × R → P → BG` the class `L(R) ∩ [R]` goes to its part in degree 0, which is the signature `r`. So over `BG`

    ℓ(M'') − ℓ(P × R) = r (ℓ(M) − ℓ(P)) = r k z.

So `r k z` is a defect of dimension `m + 4`, and `z` is a rational multiple of it. ∎

**Remark** (moon-novikov). F2 holds for every group `G`. Such a `G` is a directed colimit of finitely presented groups `G_i`, and rational homology and L-theory commute with directed colimits. So `z ∈ K_n(G)` is the image of some `z_i ∈ K_n(G_i)`. A non-zero multiple of `z_i` is a defect of `G_i`, and its image is a defect of `G`. With F1: for every group `G`, a class is good if and only if it vanishes on `K_n(G)` for all `n`.

## Proof of the theorem

**Step 1, reduction.** Let `f: M → N` be a homotopy equivalence as in the conjecture, `N` connected, `v: N → BG`, and `π = π_1(N)`. Let `c: N → Bπ` be the classifying map and `u: π → G` the homomorphism of `v`. Then

    ⟨x ∪ h^*y, δ(f, v)⟩ = ⟨u^*x ∪ (hu)^*y, δ(f, c)⟩.

`u^*x` is good for `π`, because its pairing with `δ(g, w)` is that of `x` with `δ(g, Bu∘w)`. So we may replace `G` by `π` and `h` by `hu`, and assume that `G` is finitely presented.

*For the corollary:* `a` becomes a homomorphism `π → Q`. Its image is finitely generated, hence zero or infinite cyclic. In the first case there is nothing to prove. In the second, a non-zero multiple of `a` is `h^*y` for a homomorphism `h: π → Z` and a generator `y` of `H^1(BZ; Q)`.

**Step 2.** As `x` is good, it vanishes on all defects of `G`, so by F2 on `K_n(G)` for all `n`.

**Step 3, the kernel for `G × H`.** Take assembly in two steps, as above. The second map is rationally injective by (*). Rationally, homology with coefficients in a spectrum `E` is the sum of the `H_p(BH; Q) ⊗ π_{n-p}(E)`, naturally in `E`. So the first map is the sum of the maps `id ⊗ A`, and the kernel of rational assembly for `G × H` is the sum over `p` of `K_{n-p}(G) ⊗ H_p(BH; Q)`. By step 2 the class `x × y` vanishes on it.

**Step 4.** Let `z` be a defect of `G`, of dimension `n`. By F1, `z ∈ K_n(G)`. Let `D: G → G × H` be `g ↦ (g, h(g))`. Assembly is natural, so `D_* z` lies in the kernel for `G × H`. As `D^*(x × y) = x ∪ h^*y`,

    ⟨x ∪ h^*y, z⟩ = ⟨x × y, D_* z⟩ = 0.  ∎

## References

- [LR] Lück and Reich, *The Baum--Connes and the Farrell--Jones conjectures in K- and L-theory*, arXiv:math/0402405. HTML version read up to Section 1.3, where it breaks off.
- [L] Lück, *Assembly maps*, arXiv:1805.00226.
- [R] Rosenberg, *Novikov's conjecture*, arXiv:1506.05408.
- [Ra] Ranicki, *Algebraic L-theory and topological manifolds*, full text on the author's page. Pages 272 to 275 read.
- [FRR] Ferry, Ranicki and Rosenberg, *A history and survey of the Novikov conjecture*. Pages 12, 21, 22 and 42 read.
- Not opened: Kaminker and Miller, Proc. AMS 83 (1981) (the site refuses automated reading).
