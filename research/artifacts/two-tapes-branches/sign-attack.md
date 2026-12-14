# Adversarial check of `sign-stability.md`

**Verdict.** I found no gap in the complex theorem. The associated graded step does not incur a group-size factor. The proof as written gives 97 for the mean and $d+194\epsilon$ for the supremum. The actual median estimate gives 49 and $d+98\epsilon$. Centering and keeping the quotient, below, give **25** and $d+50\epsilon$ over any infinite splitting field of nonmodular characteristic. These upper bounds are not claims of sharpness.

## Before grading

Use the note's notation, $m>0$, $N=nm$, ordinary ranks. In the second regular comparison multiply the $(g+h,h)$ block difference on the left by $T_{g+h}$ and on the right by $T_g$: it becomes $T_hT_g-T_{g+h}$. This needs the reverse order test only on average. The block differences are supported on a permutation of the fibers, so ranks add. Conjugating $[R_g,F]$ by $C^{-1}$ gives the commutator of that second comparison error with $C^{-1}FC$, of rank at most twice the error. This uses abelianness, not just membership in a regular algebra.

For the doubled action on $X=\operatorname{graph}F$, the distance to its $g$-translate is exactly $2\operatorname{rank}[R_g,F]$. Minimize over **all** subspaces, not just graphs or dimension-$N$ spaces. The objective takes finitely many values. Supermodularity of intersection dimension follows from $(L\cap Y)+(L'\cap Y)\subseteq(L+L')\cap Y$; dimension is modular. Thus a maximal-dimension minimizer $L$ contains every minimizer, and is invariant by permutation of the orbit. Directly,
$$D(L,X)=\mathbb E_g D(L,gX)\le\mathbb E_g D(X,gX)\le4\epsilon N.$$
Write $a=\dim\operatorname{pr}_1 L$, $v=\dim(L\cap(0\oplus M))$. The blockwise graph completion $Y$ has $\dim(Y\cap L)=a$ exactly; it cannot be larger since the projection is injective there. Thus $D(L,Y)=N-a+v\le D(L,X)$. By triangle inequality, $k=\tfrac12D(X,Y)\le4\epsilon N$. No transversality assumption is needed.

The projection matrices, Fourier basis and input entries may be fixed by the derivations. A possibly noncanonical $B$ and rank factorization are matrices of field elements when differentiated, not functions required to be smooth. For $U=\ker Y_0$, $W=\operatorname{im}X_0$ from $F-B=X_0Y_0$, one has $(P_i-B_i)U\subseteq W$ by the matrix product rule; **do not** differentiate a vector in $U$ as if it were fixed. Every linear combination of these errors has rank at most $\operatorname{codim}U+\dim W\le2k$. The rational function field version avoids extending derivations.

## The dimension check

Fix an ordering of Fourier blocks, let $L_j=\bigoplus_{a\le j}M_a$, $L_0=0$, and $q:M\to M/W$. Give $U$ stages $U\cap L_j$, and the quotient stages $qL_j$. Projection to $M_j$ identifies the source grade with $U_j=\operatorname{pr}_j(U\cap L_j)$. The kernel of $M_j\to qL_j/qL_{j-1}$ is
$$M_j\cap(L_{j-1}+W)=\operatorname{pr}_j(W\cap L_j)=W_j.$$
Indeed any representing $w$ in the middle expression must itself lie in $L_j$. Telescoping gives exact identities $u:=\sum_j\operatorname{codim}_{M_j} U_j=\operatorname{codim}_M U$ and $w:=\sum_j\dim W_j=\dim W$. Each is at most $k$; **their sum** is only bounded here by $2k$.

Put $f_i=qB_i|_U=qP_i|_U$. Filteredness follows from the **first** expression, the rank bound from the **second**; one never grades $P_i$ by itself. For $I_j=f_i(U\cap L_j)$, the image dimension in target grade $j$ is
$$\dim I_j-\dim(I_j\cap qL_{j-1})\le \dim I_j-\dim I_{j-1}.$$
Summing gives at most $\operatorname{rank} f_i$, with no strictness assumption on the filtered map. Its grade is $q_j B_i|_{U_j}$ where $q_j:M_j\to M_j/W_j$, because earlier blocks stay earlier. Thus the double sum of graded ranks is at most $\sum_i\operatorname{rank}P_i=N$. For a stress test, a diagonal line in many scalar blocks projects onto every block but contributes just one nonzero $W_j$; replacing $W_j$ by the unrestricted projection would be wrong.

Let $P$ be the direct sum of input projections and $Q$ the sum of section-times-quotient output projections. Then $D(g)=QB(g)P$ and
$$B(g)-D(g)=B(g)(I-P)+(I-Q)B(g)P.$$
This costs $u+w$ once, **after** summing in $i$. Precomposition is surjective onto each source grade and the output section injective, so the atom rank counts are unchanged. In particular $\operatorname{rank}(A_g-D(g))\le 4k$ without assuming the graded exceptions still work for $P_i$.

## Final checks

For an unselected term $v\phi$ of label $i$, subtraction leaves $(i(g)v-H_j(g)v)\phi$, of rank at most one, not two. The selected vectors span all atom outputs, hence $\sum_jp_j\ge\operatorname{rank}D(0)\ge N-4k$, since $A_0=I$ even for non-normalized inputs. The three costs $4k$ (comparison), $4k$ (unselected terms), $4k$ (normalizing $D(0)$) give $12k$. The final comparison is between two block diagonal matrices, **not** between either one and $A_g$ block by block. Dividing their summed ranks by $nm$ and averaging gives $\epsilon+12k/N$. The character twist is a representation, and one fixed block attains at most this mean. Finally, for that repair put $e_g=\operatorname{rank}(T_g-H_g)/m$. Right multiplication by $T_h$ and the identity $H_{g+h}=H_gH_h$ give $e_g\le d+e_{g+h}+e_h$, as needed.

The raw Fourier counterexample checks out over $\mathbb C$ ($I+E_{hh}$ is invertible there). For an infinite splitting field the rational specialization argument uses only finitely many denominators and polynomial identities; vanishing larger minors stay zero. This does not establish finite-field descent. For the Pauli application one must use the uniformized family $S$ of `finite-rank-stability.md`: on its sign subgroup the ordinary mean defect is at most $6\epsilon$, not necessarily $\epsilon$ for the raw restriction.

## Optional strengthening: force $B(0)=I$ and retain the output quotient

Choose one character $b$ and work over the formal rational function field on variables $t_i$ for $i\ne b$. Apply the same median to $F=\sum_{i\ne b} t_iP_i$. For these indices take $B_i=\partial_i B$ as before, and **define** $B_b=I-\sum_{i\ne b} B_i$. The missing error is the negative sum of the others, so the same compression works for every atom, now with $B(0)=I$. This works also for the trivial group (empty sum).

Keep the graded maps $E_{ij}=q_j B_i|_{U_j}:U_j\to M_j/W_j$ rectangular. In each quotient perform the same independent-output selection, giving an exact representation $\bar H_j$ there. Write $r=\sum_{ij}\operatorname{rank} E_{ij}\le N$, $p$ for the total number of selected vectors, $U'=\bigoplus_j U_j$, $W'=\bigoplus_j W_j$, $q'=\bigoplus_j q_j$. Since $\sum_i E_{ij}=q_j|_{U_j}$,
$$p\ge \operatorname{rank}(q'|_{U'})=N-u-\dim(U'\cap W')\ge N-u-w.$$
Lift each quotient representation via a fixed complement, acting trivially on $W_j$. For the resulting $H=\bigoplus_jH_j$, the selected terms cancel in $q'(B(g)-H(g))|_{U'}$ because $q'H(g)=\bar H(g)q'$. Hence
$$\operatorname{rank}(B(g)-H(g))\le u+w+(r-p)\le2(u+w)\le4k.$$
Restoring $A_g$ costs at most $2k$ more. Thus the mean after untwisting is at most $\epsilon+6k/N\le25\epsilon$. Specialize the final representation as in the original note. This refinement is independent of the validity of the original constants.
