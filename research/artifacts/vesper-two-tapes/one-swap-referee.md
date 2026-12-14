# One-swap referee check

I find no fatal flaw in fresh-T-check under the cited simplicity and finite generation of ordinary 2V. Here are details for the paper. Use left actions, rightmost map first, and write σ(E,F) for literal prefix exchange, identity elsewhere.

**Generation before costs.** Take g=σ(D,A). Restrict a row of h to a rectangle U proper in R whose image lies in R or D, using the clopen pullback cut. Then f=g^ε h, ε=0 or 1 respectively, maps U by one row onto V proper in R (shrink further if needed). Extend its inverse V→U to c in K, and U→A to w in K, by matching nonempty complements inside R. Now d=g w c f w⁻¹ g fixes D pointwise, hence lies in K. Thus h=g^ε c⁻¹ w⁻¹ g d g w. This does not work for a whole-half swap, which with K preserves the two-block partition.

**Uniformity.** Start inside R minus A. At each s if a point is moved, shrink around that point to get disjoint image, else the current rectangle is fixed pointwise. Restrict to a single row for each s; previous properties survive. A final proper subrectangle B leaves spare space simultaneously for A∪B and B∪sB: a discarded portion works. Refine each row to the actual B, so s takes B tails to sB tails unchanged.

For a fixed disjoint family of rectangles E inside R, optionally fixing a further disjoint region, assume a nonempty clopen remainder in R. Choose T_b in K taking each E onto E_b (append b to first prefix) by one row and fixing that region. The old and new remainders match. For i=i₁…iᵣ take T_i=T_{i₁}…T_{iᵣ}, last bit acting first: each subsequent insertion is immediately after the original prefix. Thus length ≤r max_b |T_b|_S. Apply with E=B fixing A; separately take T_{s,i} for the pair B,sB, not requiring A fixed. No simultaneous construction across different s is needed.

    q_i=T_i σ(D,B) T_i⁻¹
    q_i g q_i=T_i σ(B,A) T_i⁻¹
    τ_i=T_{s,i} σ(B,sB) T_{s,i}⁻¹.

Conjugation carries the exchanged rectangles forward with tails unchanged. In the middle q_i fixes A and sends D to B_i. In the last s(B_i)=(sB)_i by the restricted row, s⁻¹=s on return. The first fixed swap has finite P-length by generation, the others finite S-length as they fix D. Constants are uniform over finitely many choices of s.

**Energy and optional simplification.** Freeze L with local coefficient 1/2; J bounds ambient P-length on its finite support. Then ‖L^k v−v‖≤k‖(L−I)v‖≤kJ E(v) by contractivity. For u=L^k v, v_i=q_i u let a=C(1+r)e(u), b=C′(1+r+k)E(v). By comparing first to q_i v, ‖v_i−v‖≤b, so ‖x_i=(s−I)v_i‖≤2b+E(v). No control of E(u) by e(u) is required. The g displacement is ‖(q_i g q_i−I)u‖≤a. Stationary s commutes with q_i as it fixes D∪B_i pointwise.

For moving s, τ_i agrees with s on the invariant union B_i∪sB_i, hence commutes with s. The product sτ_i fixes D∪B_i pointwise, so commutes with q_i even though s may not. Put y_i=(τ_i−I)v_i. Then ‖x_i−y_i‖=‖(sτ_i−I)u‖≤a. For j≠i, τ_i commutes with q_j and τ_j by disjoint supports, so ‖(I−τ_i)v_j‖≤a and ‖(I−τ_i)y_j‖≤2a. Since y_i is exactly odd for τ_i,

    2|⟨y_i,y_j⟩|=|⟨y_i,(I−τ_i)y_j⟩|≤2a‖y_i‖.

Thus with b′=2b+E(v)+a, n=2^r, the mean of x_i has norm ≤a+√((b′)²/n+ab′). Equivalently the original split works since (I+τ_i)x_i=(I+τ_i)(x_i−y_i) and (I−τ_i)x_j=(s−I)(I−τ_i)v_j. At k=r, a≤C(1+r)2^(−r)E(v), b′=O((1+r)E(v)). Summing squared bounds over fixed P gives E(Wv)≤C″(1+r)2^(−r/2)E(v), drift ≤b. Freeze r once; iteration converges by summing increments, not by any assertion that L^k converges.

**Local dependency check.** Independent refinements equalize input second and output first depth only. After Y^m and s the full refined output prefix pair precedes the two tails, including the reversed address on the second tape. H^(−m) therefore stays in the correct cell even with repeated first prefixes. X^m puts the reversed address before the entire second tape, and F^(−m) restores it in original order. All maps have fixed intrinsic words. Ambient t^m carries base to zero copy, hence t^(−m) W_i takes i to base. Singleton-minus projections are mutually orthogonal at fixed s; no commutativity across s is needed. For w=R_i* u with u unit, the sum of squares ‖(I−P_is)w‖² over s equals |S|⟨w,(I−M_i)w⟩≤2|S|/p by telescoping. Taking adjoints puts the extra factor on the input side. All other-site operators commute with the whole i-copy. Triangle inequality in the direct sum then Cauchy–Schwarz for the site average gives the stated coefficient. Arbitrarily large individual word bounds are finite at fixed m and paid for by p chosen next. No dimension or trace assumption enters.
