# Two tapes, one obstruction

**Proposed theorem.** Ordinary Brin $G=2V$ is neither hyperlinear, sofic nor MF.

Use Brin's simplicity and finite generation. Choose finitely many involutions generating $G$: conjugates of a transposition generate and finitely many suffice. Consider unitary substitutions in varying finite dimensions, with each fixed identity word tending to $I$ in $\|x\|^2=\tau(x^*x)$ (normalized trace). We prove **all generators tend to $I$**. Otherwise pass to a subsequence with one generator separated. Then every fixed nonidentity word stays separated: its conjugates and their inverses express that generator, and equal fixed words differ by $o(1)$.

This suffices. Hyperlinear approximations contradict collapse, as do sofic ones since permutation matrices have squared displacement twice the moved fraction. For MF, take substitutions with errors vanishing in operator norm and some generator separated in that norm. Round each generator spectrally to the nearer sign, at vanishing operator cost by its square relation. Restrict to the span of all minus eigenspaces: its orthogonal complement is fixed pointwise, so restriction preserves unitarity and cannot increase operator errors. In this nonzero span some generator flips at least a $1/r$ fraction of dimensions for $r$ generators, contradicting collapse. Here only the defining necessary approximation conditions are used: approximate multiplication on growing finite sets gives every fixed word relation by telescoping.

### Lists and copies

Treat matrices as Hilbert vectors. Sum squared norms over all free labels, writing $|Z|$ for a list norm. Lists are **bounded** if both $\sum z_i^*z_i,\sum z_i z_i^*\le I$, **full** if both equal $I$. Products use independent labels; mixtures concatenate with square-root weights. These operations preserve each class. Multiplying on either side by a bounded list contracts list norm (isometrically for full), by cycling trace. Bounded lists in aligned coordinates form a convex set by the row and column operator balls. Use formal word expressions: an explicit inverse denotes the inverse of that expression’s lift. Different expressions for one element need only agree up to $o(1)$. Words act on lists by conjugation; thus equal fixed words act within $o(1)$ uniformly on bounded lists, by expanding the difference. This applies to fixed group-algebra identities by linearity, not as an operator estimate on arbitrary vectors.

$G$ acts on two infinite binary tapes by finite rectangular prefix replacements retaining both tails. Let $A,D$ be the groups supported on the two first-bit halves of tape one, in either order. Each is a copy of $G$ by stripping that bit (refine tables to restrict). Give each a fixed involutive generating set $S$ and write $E_A(Z)^2=\sum_{s\in S}|sZ-Z|^2$ for the corresponding energy. A literal $S$-word of length $l$ moves $Z$ by at most $l E_A(Z)$.

Inside half $A$, insert any $m$-bit prefix $i$ on tape one around the action of $s$, extending by identity elsewhere, to get copies $a_i(s)$ commuting across distinct prefixes. For half zero take $U_A=t^{-m}$ where $t:0,10,11\mapsto00,01,1$ on ambient tape one; for half one take $U_A=t^m$. Thus $U_D=U_A^{-1}$ literally, and $U_A$ conjugates the constant-bit copy (repeating the half's bit) to the base. Internal prefix permutations $W_i$ carry any copy to that one.

**Cheap diagonal.** $B_s=\prod_i a_i(s)$ has $S$-length $O(m)$. In internal coordinates refine rows $(p,q)\mapsto(a,b)$ until $|q|=d, |a|=k$ are constant: extend second input and first output independently to the respective maxima, appending the same suffixes on the matching tapes across each row. Let $F(cu,v)=(u,cv)$ for one bit $c$; let $Y,H,X$ apply $F$ on tails inside, respectively, depth-$d$ second strips, refined output rectangles, depth-$k$ first strips. These are fixed maps in $A$. For $j$ the reversal of $i$,
$$
(ipu,qv)\xrightarrow{Y^m}(pu,qjv)\xrightarrow{s}(au,bjv)\xrightarrow{H^{-m}}(aiu,bv)\xrightarrow{X^m}(au,jbv)\xrightarrow{F^{-m}}(iau,bv),
$$
proving the claim.

### Smoothing and transport

For any $\rho>0$ we can fix the same $m$ for both sides and convex averages $L_A$ of conjugations such that for bounded $Z$, $e=E_A(Z)$,
$$ E_A(L_A Z)\le\rho e+o(1),\qquad |L_A Z-U_A Z|\le C e. $$
Use literal internal words for copies, permutations and cheap diagonals. Put $N=2^m$, $A_{is}=a_i(s)$ acting by conjugation, $z_{is}=(A_{is}-I)Z$; then $|(z_{is})|\le C_m e$. For fixed $s$ fix one factor order and form all $2^N$ sign patterns in the products of $(I\pm A_{js})/2$. Applied to any vector they split squared norm exactly by iterated parallelogram. With $Q_{is}$ negative only at $i$ and $P_{is}$ omitting that factor, commuting involutions give in the group algebra
$$ Q_{is}(B_s-I)=P_{is}(A_{is}-I),\qquad |(P_{is}z_{is})_{i,s}|\le |((B_s-I)Z)_s|+o(1)\le O(m)e+o(1). $$
At fixed $i$ let $M$ average the $P_{is}$ over $s$, $R_i=p^{-1}\sum_{k=0}^{p-1} M^k$. Then $\|R_i(I-P_{is})\|_{op}\le2\sqrt{|S|/p}$: for $v=R_i^*u$, $|u|=1$, the mean of $|v-P_{is}^*v|^2$ is at most $2\Re\langle v,(I-M^*)v\rangle\le4/p$ by telescoping. Since $R_i$ uses only other copies, it commutes formally with every $A_{is}$. Hence for $L_A=N^{-1}\sum_i U_A W_i R_i$, intertwining and Cauchy–Schwarz give
$$ E_A(L_A Z)\le N^{-1/2}|(R_i z_{is})_{i,s}|+o(1)\le (O(m)/\sqrt N+C'_m/\sqrt p)e+o(1). $$
Choose $m$ then $p$; drift follows by internal word lengths.

View a list also as a column map. Its covariance $ZZ^*$ on matrix space determines marginals, squared energies and product covariances by expanding the independent sums. Call it symmetric if unchanged by taking entrywise adjoints. **Good** for $A$ means symmetric, full and $E_A\le\alpha$. These covariances form a nonempty compact convex set (positive, trace one, linear constraints; the identity list qualifies).

Fix $n\ge2$. Choose $q_0,\ldots,q_n$ taking half $D$ to disjoint cylinders (match complements by subdividing to equal counts). For $i\ne j$, $(q_i^{-1}q_j)^{-1}D(q_i^{-1}q_j)\subset A$ by support, so
$$ E_D(q_i^{-1}q_j Z)\le C_n E_A(Z)+o(1) $$
by fixed word comparisons. Put $p_i=q_i U_A$. For a symmetric mixture of products of one to three $p_j F$ with $F$ good for $A$, omitting index $i$, its pullback by $p_i^{-1}$ is within $1/n$ of a good opposite list, allowing replacement by representatives of the same covariance. Indeed the pulled-back product is $U_D(\prod_t(q_i^{-1}q_{j_t})U_A F_t)$, with the outer conjugation acting on the whole product. Approximate it by
$$ L_D\left(\prod_t (q_i^{-1}q_{j_t}) L_A F_t\right). $$
The product rule and smoothing give energy for $D$ at most $3C_n\rho^2\alpha+o(1)$, and the two drift bounds give distance $O_{n,m,p}(\alpha)+o(1)$ since $U_D=U_A^{-1}$. The bounds persist on mixing.

Double both lists by adjoining their adjoints with equal weights, preserving target covariance and distance. The doubled approximation $Z$ has equal marginals $M_Z$. For $r=\sqrt{1-\eta}$ complete it to $(rZ,(I-r^2M_Z)^{1/2})$. This symmetric full list moves by squared distance at most $1-|Z|^2+2\eta$ with zero padding. Energy increases by a factor at most $\eta^{-1/2}$: the marginal is 2-Lipschitz by expanding the column Gram difference using operator contractions, and square root above $\eta I$ is $1/(2\sqrt\eta)$-Lipschitz by writing the difference of squares in the two roots' respective left and right eigenbases. Completion respects conjugation. Choose $\eta=1/(128n^2)$, then $3C_n\rho^2<\sqrt\eta/2$, fix smoothing, then choose $\alpha>0$ sufficiently small and the model sufficiently late. This proves the assertion since $|Z|$ approaches one as the distance tends to zero.

Take fixed noncommuting switches of $D$ (e.g. overlapping transpositions of three cylinders) with lifts $H_0,B_0$. Then $(B_0,B_0^*)/\sqrt2$ is good for $A$ by disjoint support. Write $H,B$ for the conjugates by $p_0$. Their commutator $K=HB-BH$ stays separated from zero. Both commute within $1/n$ in list norm with every $p_j F$, $j>0$, $F$ good for $A$: indeed $p_j^{-1}p_0 D p_0^{-1}p_j\subset A$ since $U_A D U_A^{-1}\subset D$, $U_A^{-1} A U_A\subset A$. Again shrink $\alpha$ then take a late model, for both orientations simultaneously. Henceforth take these models along $n\to\infty$.

### Predicting products

For symmetric full $X$ choose orthogonal Hermitian columns $v_h$ by diagonalizing covariance on the real Hermitian space, omitting zeros. Put $a_h=\|v_h\|^2$, $Ru=(uv_h)_h$ (an isometry), and $A_0=\operatorname{diag}(a_h)$ on outputs. Define for input list $D$ (here a matrix list, not a subgroup)
$$ m_X(D)=\min_F\big\{|(R-F)D|^2+\|A_0^{1/2}F\|_{HS}^2\big\}, $$
using all linear maps and ordinary summed Hilbert-space squares. For symmetric full input with analogous columns $d_i$, weights $b_i$, completing scalar squares gives
$$ F_h(d_i)=\frac{b_i}{a_h+b_i}d_i v_h,\qquad m_X(D)=\sum_{i,h}\frac{a_h}{a_h+b_i}\|d_i v_h\|^2, $$
with fit zero off their span. Thus $m_X(D)+m_D(X)=1$ by adjoints and fullness. Consequently the score depends only on covariances, is invariant under simultaneous conjugation, concave in input covariance (infimum of affine functions), convex in the first.

It is 2-Lipschitz in aligned input lists on the unit ball. For optimal residual $G'=R-F$ put $P=(G')^*G'$. The normal equation $G'DD^*=A_0 F$ gives
$$ |PD|^2=\Re\langle PD,R^*G'D\rangle-\operatorname{Tr}(P F^* A_0 F)\le |PD|\,|D| $$
by positivity of the trace and comparison with zero fit. Thus along a segment the derivative $2\Re\langle PD,D'\rangle$ has the required bound (the fit solves a smooth positive definite system and its variation contributes zero by optimality).

In one orientation some good $X$ has $s(X,D)=m_X(D)-1/2\le0$ against every opposite good $D$. Otherwise in the first orientation finitely many tests $D_i$ cover by $s(X,D_i)>0$, open by reciprocity and the affine infimum. Minimize $\sum_i s(X,D_i)_+^2$ on the compact first set by lower semicontinuity. At a minimizer let $w_i$ be the positive parts. Moving toward any $X$ and bounding by linear interpolation of scores, the right derivative of the interpolated sum of squares gives $\sum w_i s(X,D_i)\ge\sum w_i^2>0$. The opposite mixture proportional to $w_i$ therefore wins by reciprocity and convexity.

Mix $X_j=p_j X$, $1\le j\le n$, equally into $Y$. With $Q=(B,B^*)/\sqrt2$ test on
$$ D_*=(Y+Y^2+Y^3+YQY)/4=ZY,\qquad Z=(I+Y+Y^2+YQ)/4 $$
(sums denote mixtures). This is symmetric by reversal. Removing $X_j$ throughout and renormalizing changes aligned lists by at most $3\sqrt{2/n}$ by telescoping. Since $Q$ comes from chart zero, transport at omitted index $j$, simultaneous conjugation and stability thus give $m_{X_j}(D_*)\le1/2+o(1)$ uniformly, hence $m_Y(D_*)\le1/2+o(1)$.

### The Gram contradiction

Now take $v_i,a_i,R,A_0$ for $Y$. Let $F,T$ be the fits on $Y,D_*$ respectively, $L_z$ left multiplication, $J_z=T L_z-L_z F$. Then
$$ m_Y(D_*)-1/2=\sum_{z\in Z}\big(|J_zY|^2+\|A_0^{1/2}J_z\|_{HS}^2\big). $$
Indeed split the objective over $z$ with target $L_zR=RL_z$ on $Y$ and fit $T L_z$; penalties sum correctly by $\sum L_z L_z^*=I$. The optimal fits are $L_z F$ by the normal equation, their costs sum to $1/2$ by $\sum L_z^* L_z=I$, and completing squares proves the identity.

Write $\simeq$ for vanishing summed error, hats for scaling outputs by $A_0^{1/2}$. Taking $z=I,v_l B,v_l$ (fixed weights suppressed) gives $\widehat T\simeq\widehat F$ and
$$ L_{v_l} L_B\widehat F\simeq\widehat T L_{v_l}L_B\simeq L_{v_l}\widehat F L_B. $$
Cancel the stacked isometry $(L_{v_l})_l$. Columns of $\widehat F$ on $v_i/\sqrt{a_i}$ are $\sqrt{a_i a_h}\,v_i v_h/(a_i+a_h)$, zero on the remaining basis. Thus they almost commute with $H$ by the product rule and $|[H,Y]|=o(1)$. So do columns of $\widehat F L_B$ by unitary basis change, hence of $L_B\widehat F$. Subtracting $B$ times the original commutators gives $L_K\widehat F\simeq0$, hence $L_C\widehat T\simeq0$ for $C=K^*K$. Also $|[C,Y^2]|=o(1)$ since both $H,B$ almost commute with $Y$.

For $w=v_l v_j v_i$ the data errors give $T_h(w)\simeq a_i w v_h/(a_i+a_h)$. For fixed $h$,
$$ \sum_{i,j,l:a_l\le a_h}|\langle u,w\rangle|^2\le a_h\sum_{i,j}\|u v_i v_j\|^2=a_h\|u\|^2 $$
by orthogonality in $l$. Thus on these indices the total squared norm of $C T_h(w)$ summed also over $h$ is at most $\|L_C\widehat T\|_{HS}^2=o(1)$. Restrict further to $a_h\le a_i$ so the prediction coefficient is at least half. Moving $C$ through the first two factors costs $o(1)$ even unrestricted. Hence
$$ \sum_{j,\ a_l\le a_h\le a_i}\|v_l v_j C v_i v_h\|^2=o(1). $$
Form the block row $U$ of $K v_i v_h$ for $a_i\ge a_h$, ordered by increasing $a_h$. For row $(j,l)$ and column $(i,h)$ on or above the diagonal, $a_l\le a_h\le a_i$, so the estimate covers the upper triangle of $U^*U$. By symmetry and cycling trace,
$$ \tau(UU^*)^2\le\tau((UU^*)^2)=\sum_{r,s}\|(U^*U)_{rs}\|^2=o(1). $$
Discarded blocks have at most the retained squared mass plus $o(1)$: for $w=v_i v_h$, the sum of absolute differences between $\|Kw\|^2$ and $\|Kw^*\|^2$ is $\sum|\tau([C,w]w^*)|\le |[C,Y^2]|$. Thus the full mass $\|K\|^2$ vanishes, a contradiction.

[Plain-language guide](doorway.md) · [Internal checks on the preceding draft](whole-referee.md)

**Status.** Research argument for review. No missing implication known to the writer; no independent certification claimed.
