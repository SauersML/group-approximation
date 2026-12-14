# One scale suffices: localize the reflected paths at the commutator

**Proposed simplification of §§4–7 of `two-tapes-choi-game.md`, for review.** Use just $U=U_1$. No change of scale, tightness theorem, square-root quadrature, or Choi trace distance is needed for the group application. The additional input is already in the charts: **both** the reader $H$ and the unitary $B$ in the transported probe $Q=(B,B^*)/\sqrt2$ almost commute with $Y$ in list norm. Here $B$ denotes the transported unitary, not its preimage in the omitted chart. The same fixed-word estimate in §3 applies to the mark as to the inverter. A vanishing defect forces $[H,B]$ to vanish directly.

## One test

Keep §§4–5 at $k=1$; antisymmetry holds without averaging. In §7 use only the self-adjoint test

$$D_*=(Y^3+Y^2+YQY)/3.$$

The same leave-one-out argument gives $U(Y,D_*)\ge 1/2-o(1)$. Put $M=(Y+QY)/2$ as a channel. By convexity and left monotonicity,

$$U(Y,D_*)\le \tfrac13 U(Y,Y^3)+\tfrac23 U(Y,YM)\le \tfrac13 U(Y,Y^3)+\tfrac23 U(Y,M)\le 1/2.$$

Both $U(Y,Y^3)$ and $U(Y,M)$ must be $1/2-o(1)$. Each is a **left composition** of $Y$, respectively by $Y^2$ and by $(\mathrm{Id}+Q)/2$, so both are covered by the same Jensen formula. The second need not be a self-adjoint target on its own.

## The filtered list

Write $S=S_Y$, choose Hermitian spectral Kraus matrices $v_i$ of squared norms $x_i>0$, and write $u_i=v_i/\sqrt{x_i}$. For each $h$ put $a=x_h$, abbreviate $f_a(t)=t/(a+t)$, and use the operator on $\mathcal H=L^2(M_d,\tau)$

$$F_h(T)=\sqrt a\, R_{v_h} f_a(T),\qquad F_h=F_h(S).$$

All HS norms of such operators use ordinary trace and are summed in squares over free list indices. Since $\sum_{h:x_h=a}R_{v_h}^*R_{v_h}=W_a$, the $aI$ part of (2) for either left composition $T=S_{ZY}$ gives

$$\sum_{h,z}\|F_h(T)L_z-L_zF_h\|_{\rm HS}^2=o(1),\tag{A}$$

where $z$ runs through the actual Kraus list of $Z$. For $T=S_M$ the list includes fixed multiples of $I$ and $B$. Use first the $I$ term and then the $B$ term (right composition by $L_B$ is isometric in HS) to get

$$\sum_h\|[L_B,F_h]\|_{\rm HS}^2=o(1).\tag{B}$$

Viewed as a list of columns in the spectral basis and zero on $\ker S$, $F$ has entries

$$F_h u_i=\frac{\sqrt{a x_i}}{a+x_i}\,v_i v_h.$$

All coefficients are at most $1/2$. Hence this list is sub-bistochastic, and $\sum_h\|(L_H-R_H)F_h\|_{\rm HS}^2=o(1)$ by the product rule and $|[H,Y]|=o(1)$. Right composition by $L_B$ preserves that bound; (B) transfers it to $L_B F_h$. Subtracting $L_B(L_H-R_H)F_h$ yields

$$\sum_h\|L_{[H,B]}F_h\|_{\rm HS}^2=o(1).$$

Set $C=[H,B]^*[H,B]$, positive of norm at most four. Thus $\sum_h\|L_C F_h\|_{\rm HS}^2=o(1)$, and $|[C,Y]|=o(1)$ by the two chart commutator bounds, including adjoints by unitarity.

## Reflect where the commutator lives

Use (A) again for $D=S_{Y^3}$ and $z=v_l v_j$. It gives

$$\sum_h\|L_C F_h(D)\|_{\rm HS}^2=\sum_{h,l,j}\|L_C F_h(D)L_{v_l v_j}\|_{\rm HS}^2=o(1).\tag{C}$$

The equality uses unitality. For the estimate replace $F_h(D)L_z$ by $L_z F_h$, then commute $C$ through $z$: the error is at most $|[C,Y^2]|$ in direct-sum norm by sub-bistochasticity of the columns of $F$. The resulting norm is that of $L_C F$ by trace preservation.

For $w_{lji}=v_l v_j v_i$, the $S$ part of (2) for the same composition, with bounded $L_C$ applied on the left, gives

$$\sum_{h,l,j,i}\|L_C R_{v_h}(f_a(D)-f_a(x_i)I)w_{lji}\|_2^2=o(1).$$

For each $h$, the frame sum of $w_{lji}$ over $x_l\le a$ is at most $aI$ by the unital right-composition formula applied to the spectral truncation of $S$. Therefore the sum of squares of the $f_a(D)$ term on this restriction is bounded by (C). Since $f_a(x_i)\ge 1/2$ when $x_i\ge a$,

$$\sum_{x_i\ge x_h,\ x_l\le x_h}\|C v_l v_j v_i v_h\|_2^2=o(1).\tag{D}$$

Move $C$ to the middle, changing the direct-sum norm by at most $|[C,Y^2]|=o(1)$. The new weights $\|v_l v_j C v_i v_h\|_2^2$ are invariant under reversal by taking adjoints. On the reversal-invariant event $x_i\ge x_h,\ x_j\ge x_l$, at least half the weight has $x_l\le x_h$. Thus the entire weight of that event is $o(1)$. With $P=\sum_{x_i\ge x_h}v_i v_h^2 v_i$, it equals

$$\tau(CPCP)=\tau((C^{1/2}PC^{1/2})^2)\ge \tau(CP)^2.$$

Finally $\tau(CP)=\sum_{x_i\ge x_h}\tau(Cv_i v_h^2 v_i)$ is at least $\tau(C)/2-o(1)$. Indeed all these weights are nonnegative, sum without restriction to $\tau(C)$, and are symmetric in $i,h$ up to total absolute error $o(1)$: for $w=v_i v_h$, the swapped difference is $\tau((Cw-wC)w^*)$, and sum Cauchy–Schwarz costs $|[C,Y^2]|\,|Y^2|$. Consequently $\|[H,B]\|_2^2=\tau(C)=o(1)$, contradicting the separated mark. Ties help in both comparisons.

## Why not simply change the scale in (2)?

I tried moving between scales by resolvent identities. For $B_a=f_a(D)V-V f_a(S)$ one has exactly

$$B_{ka}= k(D+a)(D+ka)^{-1} B_a (S+a)(S+ka)^{-1}.$$

The right factor is harmless, but the left factor can rotate into the measured rows. Even for a bistochastic random unitary map and a weight in its commutant the single-weight zero implication fails. For example in three dimensions take $S=\operatorname{diag}(1,2,3)/6$, $a=1/6$, $e=(1,1,1)/\sqrt3$, and let $U$ be the reflection fixing the plane spanned by $e,(S+aI)^{-1}e$ and negating its orthogonal complement. Take $W=|e\rangle\langle e|$, $V=I/\sqrt2,U/\sqrt2$, $D=(S+USU^*)/2$. At scale $a$, $(D+aI)^{-1}e=(S+aI)^{-1}e$, so both weighted rows vanish. At $2a$ they cannot both vanish: that would force $(S+2aI)^{-1}e$ to be fixed by $U$, but $1,1/(t+a),1/(t+2a)$ are linearly independent on the three eigenvalues (clear denominators). This illustrates the operator-identity obstruction, not a counterexample to a full Choi self-race. Plain telescoping to higher powers has the same problem. I also considered using commutators with the effects, pinching into exact reader sectors, or deducing only a positive fraction of comparable scales from (A) and unweighted reflection then amplifying the reader to detect any such fraction. These approaches would require extra control of the noncommuting weights, perturbations or reader kernel. The localized reflection above avoids those steps and uses neither a special trace law nor exact pinching of the channels. It proves the implication needed by the charts, not the stronger trace-distance statement for arbitrary $Z$.

## Further consolidation: a single Jensen defect (preferred)

In fact there is no need to split the test into two payoffs at all. Use $D=S_{D_*}$ throughout the filtered-list and reflection arguments, including (C) and (D). Since $D_*=ZY$ with $Z=(Y^2+Y+YQ)/3$, (A) holds for the **one** defect $1/2-U(Y,D_*)$. Its Kraus list has three families we use, up to fixed nonzero scalar factors:

$$z=v_l,\qquad v_l B,\qquad v_l v_j.$$

The first family gives $F_h(D)L_{v_l}\simeq L_{v_l}F_h$ in direct-sum HS. Compose on the right with $L_B$ and subtract the second family $F_h(D)L_{v_l}L_B\simeq L_{v_l}L_B F_h$. Thus $L_{v_l}[F_h,L_B]\simeq0$, which is (B) since $\sum_l L_{v_l}^*L_{v_l}=I$. For (C) and the $S$ part leading to (D), keep only the third family; it is unital and trace-preserving after dropping its fixed coefficient. The truncation bound concerns the vectors $v_l v_j v_i$ themselves, not the identity of the full output state. Everything else applies unchanged. Thus one test, one scale, one output state and one Jensen remainder suffice.
