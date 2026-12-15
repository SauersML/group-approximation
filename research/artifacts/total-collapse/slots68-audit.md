# Uneven slots and superperfectness: PASS at n=3

The relevant proof in unstable68-review.md works. The ranges of level arrows, not p and q themselves, are orthogonal. The lifting argument gives a section over the fine presentation, not automatically over its elementary quotient (use St=E separately over F₂).

## Coordinates and refinement

For height h≥20 take b=h mod 5 in {0,…,4}; h≥20+b≥6b. Split into b sixes and the rest fives, identically over each tower. For the resulting bases p and six-bases q≤p put A=pRp, e_0,…,e_4=p=1_A and e_5=q. With v_i=u^i e_i, w_i=e_i u^(−i), the v_i w_i are orthogonal level projections summing to unity. Inserting these range projections gives w_i v_j=δ_ij e_i. Thus r↦(w_i r v_j) and C↦Σ v_i C_ij w_j are inverse unital maps between R and B=diag(e_i) M₆(A) diag(e_i). No centrality of q is needed, and q=0 poses no problem.

Repeat labels in each of n≥3 blocks. Let S be the fine presentation on X_ij(a), i≠j, a∈e_i A e_j with addition, independence (ij,kl commute if j≠k and i≠l), and composition [X_ij(a),X_jk(b)]=X_ik(ab) for distinct i,j,k. Expansion St_n(B)→S respects addition and independence cellwise. For composable blocks the cell commutators are trivial unless the middle labels match; the outputs commute with each other and both input blocks, so they add to the product. Cross cells generate S since an internal edge factors through an external regular slot with coefficients a,e_j.

For the inverse work inside St_n(B). Single-cell cross roots have addition and three-block composition. Independent cross edges commute by block laws and zero products except possibly opposite blocks. In that case factor ij via regular s in a third block with coefficients a,e_j: both factors commute with kl by mismatched cells i≠l, j≠k.

Use [x,y]=xyx⁻¹y⁻¹. When x commutes with z and f=[y,z] commutes with d=[x,y] and z, one has [x,f]=[d,z]: conjugating f by x gives [dy,z]=f[d,z], and f centralizes [d,z].

For i≠j in P and s outside P put C_s(a,b)=[X_is(a),X_sj(b)]. Take t in a third block. On the path i,s,t,j with coefficients a,b,c the identity applies by cross independence: d=X_it(ab), f=X_sj(bc). Thus C_s(a,bc)=C_t(ab,c). For regular s,t take b=1_A and c=e_j to compare definitions X_ij(a)=C_s(a,e_j); regular middles in one block compare via a regular in the other external block. For arbitrary external s choose regular t in that other block and c=e_j, giving C_s(a,b)=X_ij(ab) since b∈e_s A e_j⊆e_s A e_t.

For independent internal ij and cross kl choose regular external s avoiding k,l. Even if kl spans both external blocks each loses only one of five choices. Both defining factors commute with kl by cross independence. Thus mixed independence holds, and expansion of [X_is(a)X_is(a′),X_sj(e_j)] gives internal addition because the second output commutes with the first input.

For k in F≠P take regular s in D outside P,F. Columns from P,D to F form an additive group identified by elementary projection (combine then read both entries). Conjugation by a P,D root of coefficient U sends (V,W) to (V+UW,W); a D,P root of coefficient L sends it to (V,W+LV). On rows from F to P,D the rules are (V,W−VU) and (V−WL,W) by reverse commutation. Thus the defining bracket for X_ij(a) acts by its matrix on columns and by right multiplication by its inverse on rows: single cells U_is=a,L_sj=e_j have LU=0 since j≠i and UL the ij cell a. This gives [X_ij(a),X_jk(b)]=X_ik(ab) and [X_ki(b),X_ij(a)]=X_kj(ba).

Independent internal edges commute by expanding the second through a regular outside both blocks and using mixed independence twice. For distinct i,j,k in P use the identity on X_ij(a),X_js(b),X_sk(e_k) with external regular s. Here x,z commute, d=X_is(ab), f=X_jk(b) commutes with d,z by mixed independence. Thus [x,f]=C_s(ab,e_k)=X_ik(ab). This exhausts the relations and the maps are inverse on generating cross cells.

## Central extensions

In any central extension of S, brackets of lifts are independent of lift choices. For independent edges ij,kl factor ij downstairs through a regular outside i,j,k,l (at least fifteen regular labels). Conjugation by a lift of kl changes each input by a central multiplier, hence fixes their bracket, a lift of ij. Thus independence holds exactly upstairs, including coincident edges.

For distinct i,s,t,j apply the identity to the lifted path i,s,t,j: d,f lift X_it(ab),X_sj(bc) and all required commuting pairs are independent. Therefore C_s(a,bc)=C_t(ab,c) holds for brackets of lifts without block restrictions. Define preferred lifts by C_s(a,e_j) for regular s outside i,j. Compare any two distinct such s,t with b=1_A,c=e_j. For arbitrary middle s take regular t outside i,s,j and c=e_j: the bracket of arbitrary lifts equals the preferred lift of the product. For addition use the product of lifts of X_is(a),X_is(a′) as a lift of their sum. The bracket output for a′ commutes exactly with the first input by independence, so expansion gives the product of preferred lifts, themselves commuting. All relations lift, yielding a section.

Every generator downstairs is a bracket through a fresh regular label, so S is perfect. Its universal central extension splits and has perfect total group, hence trivial central direct factor. Thus S is superperfect. If S→E has central kernel then every central extension of E pulls back to S and splits there; lifts are unique by perfection. Hence S→E is universal under that separate centrality hypothesis.
