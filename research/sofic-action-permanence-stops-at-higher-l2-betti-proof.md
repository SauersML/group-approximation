---
rg: 2
id: sofic-action-permanence-stops-at-higher-l2-betti-proof
kind: route
title: The vanishing for all subrelations passes through each operation; the amalgam step uses the Bass-Serre tree and Sauer's dimension theory
target: sofic-action-permanence-stops-at-higher-l2-betti
requires:
  - paunescu-sofic-action-class-permanence
  - paunescu-class-is-measure-equivalence-invariant
  - paunescu-class-closed-under-amenable-extensions
---

All relations are countable, Borel and p.m.p. on standard probability spaces. A restriction to a Borel set of positive measure carries the normalized measure. Statements hold up to null sets.

## 1. Item 1

Amenable groups and amalgams over amenable subgroups: `paunescu-sofic-action-class-permanence`, items 2 and 4. Treeable groups: Paunescu, Proposition 3.8 and the proof of Theorem 3.9; also Alpeev, https://arxiv.org/abs/1706.01864, Theorem 5.1. Subgroups: Alpeev, Theorem 5.2. Measure equivalence and amenable quotients: the other two claims.

**Increasing unions.** Let `G` be the increasing union of `G_n` in `S`, acting on `X`. Fix a countable set in `L^oo(X)`, dense in the 2-norm, that is a *-algebra over the rationals and is `G`-invariant. For each `n` the restricted action of `G_n` has a sofic embedding. Take from it diagonal and permutation matrices that satisfy the first `n` relations and trace conditions among the first `n` elements of the dense set and the first `n` elements of `G` that lie in `G_n`, up to `1/n`. The sequence of these matrices defines a trace-preserving embedding for `G`.

**HNN extensions.** Let `H` be an HNN extension of `G` in `S` over an amenable subgroup. The kernel of the map `H -> Z` that kills `G` and sends the stable letter to `1` is an increasing union of iterated amalgams of copies of `G` over amenable subgroups. So it is in `S`, and `H` is an extension of it with quotient `Z`.

## 2. Facts on L2-Betti numbers

`b_k(R)` is the dimension over the von Neumann algebra `N(R)` of `Tor_k^(CR)(N(R), L^oo(X))`, with `CR` the groupoid ring: Sauer, https://arxiv.org/abs/math/0312411, Definition 5.1. It agrees with Gaboriau's number (Neshveyev and Rustad, https://arxiv.org/abs/0806.0525). [G] is Gaboriau, *Invariants l2 de relations d'equivalence et de groupes*, Publ. Math. IHES 95 (2002).

- (F1) For a free action of `G`, `b_k(R) = b_k(G)`. [G, Corollaire 3.16]
- (F2) If `A` meets almost every class, `b_k(R) = mu(A) b_k(R|A)`. [G, Corollaire 5.5]
- (F3) If `R` is the increasing union of `R_n` and `b_k(R_n) = 0` for all `n`, then `b_k(R) = 0`. [G, Corollaire 5.13]
- (F4) If `R` is treeable, `b_k(R) = 0` for `k >= 2`; if `R` is hyperfinite, `b_k(R) = 0` for `k >= 1`. [G, Corollaire 5.13, for geometric dimension 1 and 0]
- (F5) A subrelation of a treeable relation, restricted to a set of positive measure, is treeable, and the same holds for hyperfinite relations. [Gaboriau, *Cout des relations d'equivalence et des groupes*, Invent. Math. 139 (2000), Theoreme IV.4; extend the subrelation by the identity outside the set]
- (F6) Let `p : Y -> X` be measure preserving, and let the relation `R~` on `Y` map to `R` on `X` so that `p` is a bijection from almost every class onto its image class. Then `b_k(R~) = b_k(R)`.

*Proof of (F6).* Let `Sigma` be a contractible simplicial `R`-complex. Its pullback to `Y` is a contractible `R~`-complex. A fundamental domain pulls back to a fundamental domain. The boundary operators between uniformly locally bounded subcomplexes are matrices over `N(R)`, and those of the pullback are their images under the trace-preserving inclusion of `N(R)` in `N(R~)`. So all dimensions in Gaboriau's formula for `b_k` are the same. QED

**Additivity.** If `A` is the disjoint union of invariant Borel sets `A_i`, their characteristic functions are central in `CT` and `N(T)`, and they cut `Tor_k^(CT)(N(T), L^oo(A))` into the corresponding groups for `T|A_i`. By the local criterion (Sauer, 2.4), `b_k(T) = 0` if and only if `b_k(T|A_i) = 0` for all `i` with `A_i` of positive measure.

**A consequence.** Let `T` be a relation on `A` and let `C_1, C_2, ...` be Borel sets whose union meets almost every class. If `b_k(T|C_i) = 0` for all `i` with `C_i` of positive measure, then `b_k(T) = 0`. Indeed, let `A_i` be the invariant set of points whose class meets `C_i` and no `C_l` with `l < i`. The set `C_i` intersected with `A_i` is an invariant part of `C_i`, so `b_k` of `T` restricted to it is `0` by additivity. By (F2) `b_k(T|A_i) = 0`. Use additivity again. (*)

**Definition.** `G` has property (V) if item 2 of the claim holds for `G`: for every free p.m.p. action, all `T` as there have `b_k(T) = 0` for all `k >= 2`.

**Lifting.** Let `q : X~ -> X` be a factor map between free actions of `G`, and `T` a subrelation of `R_G` on `X`, restricted to `A`. Put `T~ = {(gx, x) : (g q(x), q(x)) in T}` on `q^(-1)(A)`. Then (F6) applies and `b_k(T~) = b_k(T)`. So it is enough to check (V) after replacing `X` by an extension.

(V) implies item 3 for subgroups: apply (V) to `T = R_H`, for `H` acting freely by restriction, and use (F1). For groups measure equivalent to subgroups, use in addition that measure equivalent groups have proportional Betti numbers [G, Section 6.1]. It remains to show that all groups in `S_0` have (V).

## 3. The operations other than amalgams

**Amenable groups.** Their orbit relations are hyperfinite (Ornstein and Weiss). Use (F5) and (F4).

**Treeable groups.** Let `G` act freely on `X`, and let `Z` be a free action with treeable orbit relation. By lifting, replace `X` by `X x Z`. A treeing of `R` on `Z` pulls back to a treeing on `X x Z`. Use (F5) and (F4).

**Subgroups.** Let `H <= G`, let `G` have (V), let `H` act freely on `X`, and let `X~` be the co-induced action of `G`, multiplied by a free p.m.p. action of `G`. As an action of `H` it has `X` as a factor. By lifting, `T` may be replaced by a subrelation `T~` of the orbit relation of `H` on `X~`, which is contained in that of `G`.

**Increasing unions.** If `G` is the union of the `G_n`, then `T` is the increasing union of its intersections with the orbit relations of the `G_n`. Use (F3).

**Measure equivalence.** Let `G` have (V), let `H` act freely on `X`, and let `Omega` be a measure equivalence coupling of `G` and `H`. Multiply `Omega` by a free p.m.p. action of `G` and by `X`, with `G` acting trivially on `X` and `H` acting trivially on the added action of `G`. This is again a coupling, `Omega'`. Let `D_G` and `D_H` be fundamental domains in it for `G` and `H`. `H` acts on `D_G`, identified with `Omega'/G`, with `X` as a factor, and `G` acts freely on `D_H`, identified with `Omega'/H`. By lifting, let `T` be a subrelation of the orbit relation of `H` on a subset `A` of `D_G`. For `c = (g,h)` let `A_c` be the set of `x` in `A` with `cx` in `D_H`. These sets cover `A`, and `x -> cx` is injective and measure preserving on `A_c`. Two points of `D_G` are in one `H`-orbit exactly when they are in one orbit of `G x H` in `Omega'`, and the same holds for `D_H` and `G`. So `T|A_c` is isomorphic to a subrelation of the orbit relation of `G` on `D_H`, restricted to `c A_c`. Its `b_k` vanishes by (V) for `G`. By (*), `b_k(T) = 0`.

**Amenable quotients.** Let `N` be normal in `G`, let `N` have (V) and `Q = G/N` be amenable, and let `G` act freely on `X`. Let `W` be a free p.m.p. action of `Q`. By lifting, replace `X` by `X x W`, with projection `w : X x W -> W`. The orbit relation of `Q` on `W` is the increasing union of relations `E_n` with finite classes. Let `T` be a subrelation on `A`, and `T_n` the set of `(x,y)` in `T` with `(w(x), w(y))` in `E_n`. Then `T` is the increasing union of the `T_n`. Fix `n` and a Borel linear order on `W`. The `T_n`-class of `x` is mapped by `w` into one finite `E_n`-class. Let `C` be the set of `x` in `A` such that `w(x)` is the least element of the image of the `T_n`-class of `x`. `C` meets every `T_n`-class. If `x, y` in `C` are `T_n`-equivalent, then `w(x) = w(y)`, and `y = gx` with `g` in `N`, because `Q` acts freely on `W`. So `T_n|C` is a subrelation of the orbit relation of `N` restricted to `C`, and `b_k(T_n|C) = 0` for `k >= 2` by (V) for `N`. By (F2) `b_k(T_n) = 0`, and by (F3) `b_k(T) = 0`.

## 4. Amalgams and HNN extensions

Let `G` be an amalgamated product or an HNN extension over an amenable subgroup, with vertex groups that have (V). `G` acts without inversions on its Bass-Serre tree, with vertex set `V` and set `E` of oriented geometric edges. The vertex stabilizers are conjugates of the vertex groups and the edge stabilizers are amenable. Let `G` act freely on `X` and let `T` be a subrelation of the orbit relation, restricted to `Y`. For `(z,y)` in `T` let `s(z,y)` be the element of `G` with `z = s(z,y)y`. For `x` in `V` or `E` let `T_x` be the subrelation of the `(z,y)` in `T` with `s(z,y)x = x`. It is contained in the orbit relation of the stabilizer of `x`, restricted to `Y`. So by (V), (F5) and (F4):

(a) `b_k(T_v|B) = 0` for all `v` in `V`, `B` in `Y` of positive measure and `k >= 2`;
(b) `b_j(T_e|B) = 0` for all `e` in `E`, such `B` and `j >= 1`.

Write `L = L^oo(Y)`, `R = CT` and `M = N(T)`. A *dim-isomorphism* is a map of `L`-modules whose kernel and cokernel have dimension `0` over `L`. By the local criterion (Sauer, 2.4), an `L`-module has dimension `0` if for each element `m` there are Borel sets `Y_n` with `mu(Y_n) -> mu(Y)` and `1_(Y_n) m = 0`. We use Sauer's Lemmas 4.8, 4.9 and 4.10. In particular, for an `R`-module of `L`-dimension `0`, all `Tor_j^R(M, -)` have `M`-dimension `0`.

**The modules.** For a countable `G`-set `O` let `P(O)` be the space of bounded Borel functions `f` on `Y x O` for which the number of `o` with `f(y,o) != 0` is bounded in `y`. `R` acts by `(af)(z,o) = sum over y of a(z,y) f(y, s(y,z)o)`. For a one-point set this is the `R`-module `L`.

**The tree.** Consider `0 -> P(E) -> P(V) -> L -> 0` with the boundary map `d` of the tree and the augmentation. The first map is injective, the last is surjective, and the composition is `0`. Let `f` in `P(V)` have augmentation `0`. For each `y`, `f(y,.)` is a finitely supported function with sum `0`, so it is `d h_y` for a unique finitely supported `h_y` on `E`. The value of `h_y` at an edge is, up to sign, the sum of `f(y,.)` over one side of the edge, so `h` is bounded. Let `Y_n` be the set of `y` for which `h_y` has at most `n` edges in its support. Then `1_(Y_n) f = d(1_(Y_n) h)`, with `1_(Y_n)h` in `P(E)`. So `P(E)` maps to the kernel of the augmentation by a dim-isomorphism. With Lemma 4.10 the long exact sequence gives, for `k >= 1`,

`b_k(T) <= dim Tor_k^R(M, P(V)) + dim Tor_(k-1)^R(M, P(E))`.  (1)

**Claim.** Let `j >= 0`, and let `b_j(T_o|B) = 0` for all `o` in `O` and `B` in `Y` of positive measure. Then `dim Tor_j^R(M, P(O)) = 0`.

With the Claim, (a), (b) and (1) give `b_k(T) = 0` for all `k >= 2`, which is (V) for `G`.

*Proof of the Claim.* `T` acts on `Y x O` by `(z,y)(y,o) = (z, s(z,y)o)`. Enumerate `O` as `o_1, o_2, ...` and let `B_i` be the set of `y` such that the orbit of `(y, o_i)` meets no `Y x {o_l}` with `l < i`. The orbits of the sets `B_i x {o_i}` are disjoint for different `i`, and together they are everything. Let `P_i` be the functions in `P(O)` supported on the orbits of `B_i x {o_i}`. For each `y`, only finitely many `i` occur in a given `f`, so by the local criterion the direct sum of the `P_i` maps to `P(O)` by a dim-isomorphism. `Tor` and dimension respect direct sums. So it is enough to treat one `P_i` with `B = B_i` of positive measure. Put `o = o_i`, `T' = T_o|B`, `L' = L^oo(B)` and `p = 1_B`. Note that `CT'` is contained in `pRp`.

(i) *The right `CT'`-module `Rp`.* For `z` in `Y`, two points `y, y'` of `B` that are `T`-equivalent to `z` are `T'`-equivalent exactly when `s(z,y)o = s(z,y')o`. For each `o'` in `O` choose a Borel map from the set of `z` with `(z,o')` in the orbit of `B x {o}` to `B`, sending `z` to a point `y` with `(z,y)` in `T` and `s(z,y)o = o'`. Cut the domains of these maps into countably many pieces on which they are injective. This gives countably many injective partial maps `t_c : D_c -> B`. Let `u_c` in `R` be the characteristic function of the pairs `(z, t_c(z))`. For each `z` and each `T'`-class of points of `B` equivalent to `z`, exactly one `t_c` is defined at `z` with value in this class. So the sum of the right modules `u_c CT'` in `Rp` is direct, and `u_c CT'` is isomorphic to `q_c CT'` with `q_c` the characteristic function of `t_c(D_c)`, which is projective. Let `F` be this direct sum. It is also an `L`-submodule of `Rp`. Each element of `Rp` has a bounded number of nonzero entries in each row `z`, so by the local criterion the inclusion of `F` in `Rp` is a dim-isomorphism. By Lemma 4.9, applied to the ring `CT'` and `L`-`CT'`-bimodules, `Tor_q^(CT')(Rp, L')` has `L`-dimension `0` for `q >= 1`, and `F (x) L' -> Rp (x) L'` over `CT'` is a dim-isomorphism.

(ii) *`Rp (x)_(CT') L'` is `P_i` up to dimension.* Send `a (x) f` to the function `(z,o') -> sum of a(z,y)f(y)` over the `y` in `B` with `s(z,y)o = o'`. This is well defined over `CT'`, because elements of `T'` fix `o`, and it is `R`-linear. On `F (x) L'`, which is the direct sum of the `u_c q_c L'`, it is an isomorphism onto the functions in `P_i` that are supported on finitely many of the sets `D_c x {o'}`, with `o'` the point that belongs to `c`. By the local criterion this is a dim-isomorphism to `P_i`. With (i), `Rp (x) L' -> P_i` is a dim-isomorphism.

(iii) *Conclusion.* Let `K` be a projective resolution of the `CT'`-module `L'`. The modules in `Rp (x)_(CT') K` are projective over `R`. By (i) and (ii) the homology of this complex is `P_i` in degree `0`, up to dimension, and has `L`-dimension `0` in the other degrees. As in the proof of Sauer's Theorem 4.12, Lemma 4.10 and the spectral sequence give

`dim Tor_j^R(M, P_i) = dim_M H_j(Mp (x)_(CT') K)`.

`Mp` is a flat right module over `N' = N(T')`: it is torsionless, since `x -> ax` for `a` in `pM` embeds it in a product of copies of `pMp`, so it is flat over `pMp`; and `pMp` is flat over `N'` by Sauer's Theorem 4.3. So the right side is `dim_M (Mp (x)_(N') Z)` with `Z = Tor_j^(CT')(N', L')`. By assumption `dim_(N') Z = b_j(T') = 0`. For `z` in `Z` there are projections `e_n` in `N'` with `e_n z = 0` and trace tending to that of `p`. For `a` in `M`, `ap (x) z = a(p - e_n) (x) z`. The left support projection of `a(p - e_n)` has trace at most that of `p - e_n`, which tends to `0`, and its complement kills `ap (x) z`. Finite sums are treated in the same way. By the local criterion the dimension is `0`. ∎
