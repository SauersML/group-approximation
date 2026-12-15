# Killing the Laurent defects by a bounded relation

Pass conditional on the arbitrary-ring corner transfer giving a homomorphism ρ:St_m(B)→Q carrying the expanded block marks to the assignment. No semilocal centrality, finiteness, or injectivity is needed in the following step. In particular do not infer that the kernel over E_m(B) is central or that a change of frame induces an automorphism of Q. Use the one-variable Laurent kernel generation at large m and finite field calculation as in `laurent66-check.md`.

Let R=k[X,X⁻¹], T=St_m(B), m=3P. Work first entirely in St_m(R), writing block words in capitals. At any chosen edge let V(X) send phase s to phase t=s+1 with weight X and every other phase to its successor with weight 1. Put i=(1,t), l=(3,s), j=(2,t). In W₁₃(V(X)) the three shears expand into a product of disjoint two-index w words by the matching of phases, the reverse shear using the reversed matching and reciprocal weights. Thus exactly, with h(z)=w(z)w(1)⁻¹,

    H₁₃(V(X)) = h_il(X) H₁₃(V(1)).

The second factor commutes with H₁₂(αI) because they are in the image of St_m(k)=SL_m(k) and their diagonal-block images commute. Moreover H₁₂(αI) is the product of h across equal phases, all but h_ij(α) disjoint from i,l. Therefore

    [H₁₃(V(X)),H₁₂(αI)] = [h_il(X),h_ij(α)] = {X,α}

in the convention of `laurent66-check.md`. These symbols for α∈k* generate ker(St_m(R)→E_m(R)); the triple is arbitrary by renaming indices. In particular there is no Pth power. Evaluation X↦v followed by ρ kills this kernel in the join frame, since [h₁₃(u),h₁₂(α)] is a true relation in G and S of bounded marked length (spell the finitely many constants and their inverses by fixed root polynomials). This is a statement in Q only, not in T.

Let γ_X be a diagonal gauge with powers of X taking the join to the midpoint and γ_v its specialization. It is a Steinberg automorphism by x_ab(c)↦x_ab(d_a c d_b⁻¹), with inverse gauge, and preserves the formal Laurent kernel by compatibility with matrix conjugation. Hence ρ_mid=ρ∘γ_v⁻¹ also kills the evaluated formal kernel, by specialization. Choose d=1 on the initial phases through the midpoint cut source and d=X thereafter in all three blocks, so variable letter coefficients are unchanged. No invariance of ker ρ under gauge is required.

For λ^m=1 in k*, the canonical scalar lift L in T is central directly: in St_m(k) it is the product over a<m of h_{a,m}(λ). On all B-roots conjugation by these words acts by their literal diagonal entries, via the commuting column and row actions and a spare-index bracket for the remaining pair. The net action is trivial. Also γ_X⁻¹(L)L⁻¹, computed first with the constant lift over R, lies in the formal kernel, so ρ_mid(L)=ρ(L).

Now apply the fixed-corridor defect proof of `laurent66-check.md` at r=b′. For a single repeated packet the formal matrix calculation gives λI, hence evaluation gives exactly ρ_mid(L) in Q. Wrap 1 gives L already in T for both a single packet and all packets via k^K. For W=DF⁻¹ the two defects D(v)D(1)⁻¹ and F(v)F(1)⁻¹ therefore agree **after applying ρ_mid** for the single packet, by centrality of L. Each defect is independent of packet data already in T by the wordwise support argument; this passes the equality to all packets. Thus ρ(W_join)=ρ_mid(L)=ρ(L). For G use λ=1. For S use a fixed earlier-clock spelling for each stabilized source scalar, eventually of length ≤3a. Applying this same conclusion to that spelling shows ρ(L)=1 by the assumed short relations, without presupposing this in the defect proof.

Noninjective assignments may first be paired with one injective packet model and projected back: the short relations ensure well-defined prefix evaluation and ball multiplication, and the added coordinate ensures ball injectivity. This does not make the paired target finite; the separate arbitrary-ring transfer and existence of the displayed expanded-root map remain necessary. The proof above also works without pairing whenever that map is available. Nothing here asserts a central quotient classification for arbitrary targets.
