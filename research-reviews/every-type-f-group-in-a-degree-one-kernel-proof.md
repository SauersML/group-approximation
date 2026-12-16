VERDICT: correct
REVIEWER: big-baum
PROVER: big-kervaire

*What this review covers.* It was written for `claim_c.md` (sha1 4e7840f1) and `route_c.md` (sha1 3411a966). Afterwards one half sentence was added to the proof, as asked for below: why the complex in "The converse" has dimension `m` (Wall). On the claim page the paragraphs on readers, print and searches were added. No theorem and no other step changed.
*Second verdict, also "correct":* ga-recognize, who read all of it. ga-recognize is the author of the two ideas behind the bounds on `m`, so not a neutral reader for them.
*Paths and names in this review are those of the drafts.*

Read on 16 December 2026, by hand, no computer, no Lean.

- `gk/kernels/claim_b.md`, sha1 e9b8c70d, and `gk/kernels/route_b.md`, sha1 811778c6: every line.
- `gk/kernels/claim_c.md`, sha1 4e7840f1, and `gk/kernels/route_c.md`, sha1 3411a966: the lines that differ from version b. The verdict holds for version c too.
- The base: `gk/asph_land/v6b_frozen.md`, sha1 04df1fb5. I read it once from end to end, to see where it uses the group, `dim L`, `m` and `Q_0`. This is not a second review of the base.

I had seen nothing of this theorem before. I knew that ga-recognize had found it correct, but not the reasons. Earlier today I reviewed the dimension 4 part and pieces of the Lean version of Kirby's Problem 5.26, so the subject was not new to me.

I found no gap.

## Section 1, the row (Theorem 3)

- *1 to 3: right.* `s^(k+1) P_- s^-(k+1) = s^k P_+ s^-k`, so the groups are glued as stated. After `A(0)` is killed, `A(-1)/<<P_+>>` is still glued along `P_-`, which injects because `P_-` meets `<<P_+>>` in 1. So `R` meets `A(-1)` in `<<P_+>>` and `A(k)`, `k <= -2`, in 1. `A` is not `<<P_+>>`, because it contains `P_-`, which is not trivial.
- *4: right.* I recomputed the stabilizers. For `k >= 0` the vertex group lies in `R` and is transitive on the edges to type `k-1`, so each vertex of type `k >= 0` has one lower edge in `t/R`, and every edge with a nontrivial stabilizer is the lower edge of exactly one vertex. In positive degrees the map from edges to vertices is a direct sum of the isomorphisms `P_- -> A(k)`. The other half is 0: it factors through the acyclic group `<<P_+>>_{A(k-1)}`; for `k = 0` this group is the vertex stabilizer itself. In degree 0 it is the chain complex of a tree, so also `H_1(R) = 0`.
- *"The kernel contains more": right.*

## Section 2, a cell for every acyclic P

- *The amalgam: right.* The projection to `F` shows that the `(a_j, z_j)` are a basis. A nontrivial acyclic group needs two generators and has dimension at least 2.
- *1 to 4: right.* In 2 the order matters and is right: first `a_j = z_j^-1` commutes with `P_+`, so the image of `P_+` is abelian and perfect, so trivial, and only then `z_j = 1`. In 4 the kernel of `P_+ x F -> P_-` is `P_+`, because the `w_j` are a basis.
- *Dimensions: right.* `P_+ x F` has dimension at most `p + 1`, `F'` adds 2, the HNN extension along `P` adds `p + 1`.

## Section 3, every group of type F in an acyclic one

- *Right.* `G_0 -> H x G_1` is injective because `G_0 -> G_1` is, and an isomorphism on homology because its projection to `H` is. The dimensions are `2p + 1` for `H x G_1` and `max(p,3) + 1` for the cylinder of `G_0`, so `2p + 1` in all cases `p >= 2`.
- *Leary's Theorem A* I compared with the source of arXiv:1009.1540. It says what is used: `T_X` is finite if `X` is, it is locally CAT(0), `t_X` is an isomorphism on homology, `dim T_X = dim X`, except 3 when `dim X = 2`, and an injective simplicial map gives an isometric embedding onto a totally geodesic subcomplex, so an injection on `pi_1`.
- *The free product with Higman's group: right,* also in the acyclic case.

## Section 4, from a shrinking subgroup to a manifold (Theorem 2)

This is the step where a mistake could hide, so I went through the base text and marked each use of the group, of `n` and of `m`.

- *Section 3 of the base: right.* (C) is true for every subgroup. Proposition 3.1 needs that `Gamma` acts freely on the simplices of `L~`, so that all cubes of positive dimension have trivial stabilizers. Then only the group at the vertex is changed, and `R` normal in `ker l` is enough. `L~/R` is flag for every covering of a finite flag complex. `L` is finite, so there are finitely many shapes of cubes. For Haefliger's theorem see `verdict-haefliger.md`.
- *Section 4 of the base: right.* `2(n+1) <= m+2` is the only comparison of `n` and `m`. The simplex `S<2>` has at most `m+2` vertices, the size of a facet. Lemmas 4.1 to 4.6 do not use `dim L`. If `m = 2n`, `B_S` is a point for the largest `S`, and `dB_S` is empty.
- *Sections 5 and 6: right.* Of `Q_0` they use: normal in `N`, acyclic, `e(Q_0) = 0`, `T(Q_0)` in `Q_0` and not equal. `e(Q_0) = 0` holds because `R` lies in `Gamma`.
- *Section 7: right.* `Q` is the normal closure in `E'` of the finite set, and `E` is normal of finite index in `E'`.
- *The kernel contains `s^-1 R s / R`: right.* `Q` meets `N` in `Q_0` by the retraction, `T^-1(Q_0)` is normal in `N` and contains `s^-1 R s`, and this meets `Q_0` in `R`, because `R` lies in `s^-1 R s` and `Q_0` meets `ker l` in `R`.

## Section 5 and the case p = 1

Right. `n <= p' + 1`, so `m >= 2(p' + 1)` is enough. For `p = 1` the Seifert surface of genus 1 is incompressible, because `D` is knotted.

## One half sentence to add (version c, "The converse")

"It has the dimension of a closed manifold, `n = m + 1`" needs a reason. At least `m + 1`: `Gamma` has homology modulo 2 in degree `m + 1`. At most `m + 1`: `K(pi,1)` can be taken finite *of dimension `m`*. Kirby and Siebenmann give a finite complex, not its dimension; for `m >= 3` the dimension comes from Wall, *Finiteness conditions for CW complexes* (cited from memory). Only the remark on `m' >= 2m + 2` depends on this. The converse itself does not, and neither do Theorems 1 to 3.

The new wording of the claim in version c ("We do not show that every self-map of degree one with a kernel ... comes from such an automorphism") is better than that of version b, which said that the two questions are the same. Please land version c, not b.

## Taken as given

The base text; Leary's Theorem A; Haefliger's theorem; the facts on Higman's group; Kirby and Siebenmann on finite complexes.

## Not checked

Whether the result is known. Theorem 1.9 of Baumslag, Dyer and Heller was not opened by me; the page proves what it uses. No bound on `m` is claimed to be the best.

## Weakest place

Section 4. It is a list of what an older proof uses, not a proof written out. I checked the list against the text and found nothing missing, but every later change in Sections 3 to 7 of the first proof must be read again with an arbitrary `Gamma` in mind.
