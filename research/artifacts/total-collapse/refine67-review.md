# Refining three Steinberg blocks without centrality

For **any** associative unital ring B and P≥1, expansion gives an isomorphism St₃(M_P(B)) → St_{3P}(B). No semilocality, stability, universality, or field is needed. The local `packet66.md` proof invokes semilocal centrality; the four-index calculation in `gap66-final.md` suggests the following direct replacement.

Write [x,y]=xyx⁻¹y⁻¹ and use left conjugation. Partition the fine coordinates into three blocks. In the block group denote a single-entry block root by X_ij(a), with i and j in distinct blocks. Call two directed edges ij and kl independent if j≠k and i≠l.

**Cross-block edges.** All independent cross-block edges commute. The only case not immediate from block relations is opposite blocks. For i,l in A, j,k in D, i≠l, j≠k, write X_ij(a)=[X_is(a),X_sj(1)] through the third block. X_kl(b) commutes with both inputs by the vanishing matrix products. For composable edges through three different blocks the usual fine product law holds directly.

**Internal edges.** For i≠j in A and s outside A write C_s(a,b)=[X_is(a),X_sj(b)]. Take t in the remaining block. Then

    C_s(a,bc)=C_t(ab,c).

Indeed along i→s→t→j with coefficients a,b,c let x,y,z be the successive roots and d=[x,y], e=[y,z]. Here x commutes with z, and e commutes with both d and z by cross-block independence. Thus conjugating e by x gives [dy,z]=e[d,z], and [x,e]=[d,z]. With b=1 this compares any two middle coordinates in different external blocks, hence all middle coordinates by transitivity. With c=1 it proves C_s(a,b)=X_ij(ab), defining X_ij(u)=C_t(u,1).

**Action of internal edges.** For i,j in A and a cross-block edge kl choose the middle coordinate s outside A distinct from k,l. When kl is independent of ij, both inputs of C_s(a,1) commute with X_kl(b). Such a choice always exists when internal edges occur (P≥2). This proves all mixed independent commutations. In particular X_ij(a) commutes with X_is(a′) for every a′, so expanding [X_is(a)X_is(a′),X_sj(1)] proves additivity of X_ij.

For the mixed product laws fix an external block F and define X_ij(a) through s in the other external block D. The abelian group of column roots from A and D to F is parametrized by stacked block matrices U (the parametrization is injective by projection to elementary matrices). Conjugation by any cross root from A to D or D to A acts by left multiplication by the corresponding elementary matrix on A⊕D, by the block product and commuting laws. On the analogous row roots from F to A and D it acts by right multiplication by the inverse matrix, by the reversed product law. Consequently the bracket defining X_ij(a) acts by the ordinary matrix commutator I+aE_ij on columns and its inverse on rows. Hence for k in F,

    [X_ij(a),X_jk(b)] = X_ik(ab),
    [X_ki(b),X_ij(a)] = X_kj(ba).

This uses faithfulness only on the abelian row and column groups, not on the entire Steinberg group.

**Two internal edges.** For independent edges expand the second through a coordinate outside both involved blocks. The first commutes with both inputs by mixed independence. For distinct i,j,k in A take x=X_ij(a), y=X_js(b), z=X_sk(1) through an external s. Again x commutes with z, d=[x,y]=X_is(ab), e=[y,z]=X_jk(b) commutes with d and z by mixed independence. The same conjugation identity yields [x,e]=[d,z]=X_ik(ab). This exhausts the presentation.

Thus the fine group maps to the block group by these Xs. In reverse, expand each block root as the product of its single-entry fine roots. They commute within one block root, independent block pairs commute entrywise, and for a composable triple the pairwise commutators are the matrix-product summands in the output block, commuting with one another and with both inputs. This proves expansion respects the presentation. The composites fix cross-block roots, which generate both groups (internal fine roots factor through an external coordinate and block roots split additively), giving inverse maps.
