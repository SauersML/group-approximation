# Referee check and a five-space proof for all fixed exponents

**Verdict on `odd-masks.md`:** no substantive gap found. The following single sparse proof replaces both the binary and general arguments. It needs no hub, random sums, or matrix congruences. The same five nearly independent spaces suffice for every fixed exponent. In fact only the chosen label $i$ must satisfy $si=0$. Constants may depend on $s$.

## Replacement sparse argument

Use the anti-diagonal in a finite abelian group $K$ (change the sign of the second coordinate if needed). Along a hypothetical near-equality sequence with $d=\dim X>0$ and $p=d/\dim E\to0$ we have:

* For all $a,b\in K$, the spaces $U_b,V_a,W_{a+b}$ have dimension $d/2+o(d)$; each is almost contained in the sum of the other two, and each pair has intersection of dimension $o(d)$, uniformly.
* For any $S$ of dimension $O(d)$, the mean of $\dim(U_b\cap S)$ over $b$ is $o(d)$, uniformly for a fixed bound on $\dim S/d$.

Here $P\lesssim Q$ means $\dim P-\dim(P\cap Q)=o(d)$, and $P\simeq Q$ means this in both directions. One-sided errors add under transitivity, sums, or intersections: e.g. to put $P_1\cap P_2$ inside $Q_1\cap Q_2$ impose the two membership conditions in turn. Also $P\lesssim Q_j$ for finitely many $j$ gives $P\lesssim\bigcap_j Q_j$. At equal dimensions up to $o(d)$, one-sided containment gives $\simeq$.

Start with $U_0,V_0$, then choose $U_i,U_h,U_c$ in turn, each meeting the preceding sum in $o(d)$ dimensions by the mean bound. Shrink these five to independent summands of equal dimension $m=d/2+o(d)$ by successively discarding overlaps and truncating to the minimum. In their direct sum use coordinates $R,T,I,H,C$, in that order. For a scalar column $v$ on those symbols write $[v]=v\otimes F^m$; write $\langle v_1,\ldots,v_k\rangle$ for the sum of such spaces. Intersections are computed on scalar spans and then tensored with $F^m$, by splitting along a basis of $F^m$.

Choose the coordinate identifications so that
$$W_i\simeq[T+I],\quad W_h\simeq[T+H],\quad W_c\simeq[T+C],\qquad V_i\simeq[R+T+I].$$
Indeed each of the first three is almost a graph between the corresponding $U$ and $V_0$. Intersect with the exact model sum, keep a complement of the sum of the two projection kernels, and extend the resulting partial isomorphism to an isomorphism. This costs $o(d)$ since the original pair intersections have dimension $o(d)$ and replacing a space by a $\simeq$-equivalent one changes an intersection dimension by $o(d)$. Fix the parametrization of $T$ first and thereby parametrize $I,H,C$. Finally $V_i$ is almost a graph between $U_0$ and $W_i$ by the triple at $(i,0)$, so parametrize $R$ from $[T+I]$ the same way.

**One step.** Suppose $U_a\simeq[A]$, $W_a\simeq[T+A]$ with $R,T,I,A$ independent. Since $V_a\lesssim U_0+W_a$, the two decompositions of $a+i$ give
$$W_{a+i}\lesssim\langle A,R+T+I\rangle\cap\langle I,R,T+A\rangle=[R+T+A+I].$$
Thus $W_{a+i}\simeq[R+T+A+I]$. First apply this with $a=c$, $A=C$. Then
$$V_c\lesssim (U_0+W_c)\cap(U_i+W_{i+c})\simeq\langle R,T+C\rangle\cap\langle I,R+T+I+C\rangle=[R+T+C],$$
which fixes $V_c$ up to $\simeq$.

Now suppose $R,T,I,A,C$ are independent. Write $b=a+i$. Using successively $U_b+V_c$, $U_c+V_b$, $U_a+V_{i+c}$ gives
$$\begin{aligned}
 W_{b+c}&\lesssim V_0+W_b+V_c\simeq\langle T,R+T+A+I,R+T+C\rangle,\\
 W_{b+c}&\lesssim U_c+U_0+W_b\simeq\langle C,R,R+T+A+I\rangle,\\
 W_{b+c}&\lesssim U_a+U_0+W_{i+c}\simeq\langle A,R,R+T+I+C\rangle.
\end{aligned}$$
In the basis $R,T,I,A,C$, the first condition says the $I,A$ coefficients coincide and the $R$ coefficient is the sum of the $I,C$ coefficients. The second says the $T,I,A$ coefficients coincide; the third says the $T,I,C$ coefficients coincide. Therefore $W_{b+c}\simeq[2R+T+A+I+C]$. Recover
$$U_b\lesssim (V_0+W_b)\cap(V_c+W_{b+c})\simeq\langle T,R+T+A+I\rangle\cap\langle R+T+C,2R+T+A+I+C\rangle=[R+A+I].$$
Indeed cancel the $C$ coefficient on the right. Thus we propagated $U_b\simeq[A']$, $W_b\simeq[T+A']$ with $A'=A+R+I$.

Take $a=h+ri$, $A=H+r(R+I)$ successively for $0\le r<s$. The five **formal** columns stay independent because $A$ has $H$ coefficient one. There is no hypothesis about independence or even distinctness of any new labels. The number of operations is bounded for fixed $s$. Consequently
$$[H]\simeq U_h=U_{h+si}\simeq[H+s(R+I)].$$
These model spaces have zero intersection when $s$ is nonzero in $F$, a contradiction since $m/d\to1/2$. This works in characteristic two for odd $s$: no division by two. One may even assume only that a fixed positive proportion of labels are killed by $s$: choose $i$ from that subset by the mean bound, then $h,c$ unrestricted.

## Original proof audit (line numbers of reviewed version)

* **14–16.** Assume finite-dimensional flags as implicit throughout. The integral agrees with the apartment product by integrating threshold indicators per coordinate. Convex-product and fixed-barycenter reductions are valid. In the auxiliary characteristic-two computation the shadow is a subset of the pivots of $IY$, enough for the bound. A surviving leading monomial remains leading under missing-variable multiplication. Endpoint spaces are invariant since the augmentation ideal raises the power by one. The ratio $b_j/(b_j+b_{j+1})=(j+1)/(m+1)$ and multiplicities sum to $2^{m+1}-1$ before the spare zero. The one-sided reduction requires invertibility as stated.
* **20–26.** The derivative for a layer is $2(n_i p_i-\dim X_i)$; the allowable sign at either endpoint forces equality. Increasing an invariant sublayer gives the stated bound using its preimage. Associated-graded containment has the right direction for a lower bound on child loss. Complementary dualization preserves scalar parent status. Character coordinates need splitting and semisimplicity (automatic for the binary claim off characteristic two); the extension explicitly avoids this.
* **30–34.** $P_D$ maps $\operatorname{Fix}J$ into itself by equivariance. With $w_t,w$ new and old nearest points, the error in the fixed-foot increment is at most $2d(z_t,z)d(w_t,w)$ by quadrilateral Cauchy–Schwarz. The midpoint argument gives descending slope at least $\sqrt{a^2+b^2+2c}/\sqrt{a^2+b^2}$. At zero distance to one fixed locus the other projection segment stays in that locus. Ekeland applies to continuous nonnegative $f$ on a complete space with infimum zero, tolerance $f(z)>0$, radius $R$. Every pair sum is at least $L$, so each pair excess is $o(d)$.
* **36–46.** Deficit and gain traces are $d-\langle x,Q_D\rangle$ and $\operatorname{tr}Q_D-\langle x,Q_D\rangle$. Their squared norms sum to the apartment distance squared. Below fraction $1/2$ the two blocks separate; the dual basis reverses the deficit filtration order. In the halfway estimate $2d(y,z_{1/2})^2+2d(z_{1/2},Q_J)^2$ gives exactly $2s^2 a_D-2s c_{DJ}+a_J$. For the lower bound $d(y,o)^2=L-2sa_D+s^2a_D$ in the apartment containing $x,Q_D$ and the scalar $o$; the quadratic term cancels. Fixed fraction first is a valid order of limits.
* **48–61.** The constant terms in (1) are $dq^2+(n-d)p^2=L$ and linear terms total $-2(a_D+a_J)$. Rounding deficits uses only $d$ coordinates, so Cauchy–Schwarz turns squared $o(d)$ into trace $o(d)$ even if $n/d$ diverges. A quotient gain at the high threshold exceeds $p$ by at least $1/4$. The low threshold is used only with $p$ bounded below. Closeness to $T_D$ gives a uniform translate estimate, not invariance of $U_D$ itself.
* **63–67, 109.** The image of $gX\cap hX$ modulo $X$ lies in the intersection of the images. The kernel is $K_g\cap K_h$. Thus $r(g^{-1}h)=r(g)+r(h)+o(d)$ uniformly across two distinct children. For $c=g^{-1}h$, subsequent applications use $gc=h$ and $hc^{-1}=g$; $r(k^{-1})=r(k)$ by translation. No involution assumption.
* **71–87.** In anti-diagonal conventions $(a,b)-(a+b,0)=(-b,b)$. Each linear automorphism preserves all dimension errors. Expanding variance gives $d+\dim S-2\mathbb E\dim(gX\cap S)\ge d+\dim S-2p\dim S$. For every $a,b$, $\dim(U_b\cap S)\le\dim((a,b)X\cap S)+o(d)$ with error independent of $S,a,b$. Averaging gives the mean bound above even for a test space chosen earlier in the selection. No union bound over the group. For bounded $d$, vanishing integer errors become zero; bounded odd $d$ already contradicts half-size rounding on a subsequence.
* **89–103.** The binary argument uses $l+l=0$ to constrain $V_l$ by $W_0,U_l$. The intersections in line 95 fix the coefficient $2$ on the star for $U_{l+r}$ and zero on coordinate $0$ for $V_{l+r}$. The final system gives $x=y=z=t$ from its last three coordinates and $2x=0$ from its first. No distinctness assumption on derived labels.
* **111–125.** Successive conditional expectations use only jointly uniform tuples. A finite sum of expected losses is $o(d)$, so one deterministic realization works. Use one parametrization per actual label; coincidence within a required independent tuple is eventually impossible by the dimension loss bound. Truncate all singleton choices to common $m$. For a map $P$ of nullity $k$, $\dim(PD\cap PE)\le\dim(D\cap E)+k$ follows by subtracting $\dim P(D+E)$ from $\dim PD+\dim PE$. This justifies the $M_b-M_a$ estimate. After normalization the projected formal intersection itself has dimension at least $m-o(d)$, so the larger true intersection differs by $o(d)$ as needed for (4).
* **127–139.** The $L_a,L_b,L_c$ comparisons give $D\equiv H$, $D\equiv E'H$, $I\equiv E'H$ in that order, without matrix commutation. Multiplication cannot increase a rank error; boundedly many additions preserve $o(d)$. The change $(h,i,c)\mapsto(h+ri,i,c)$ is bijective even for nonunit $r$. Reusing $L_h$ is essential and allowed. Only $s$ applications are made; no exponent-uniform gain claimed.
* **141–145.** The tree iteration follows by choosing a maximal-cost child with unchanged indicator. No inference to arbitrary flags, perturbed actions, or group approximation follows from this audit.
