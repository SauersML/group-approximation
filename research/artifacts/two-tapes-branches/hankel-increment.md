# Counterexample to the sharp local Hankel increment: overlapping sheets with Cauchy seams

**The proposed linear law in §8 of `magnetic-volume.md` is false, already for $d=2$, $r=1$.** For every $n\ge 2$ there are four invertible complex matrices of dimension $m=n^3$ whose six prescribed commutator ranks are at most $6n$. Thus the proposed $\Omega(\sqrt m)$ estimate fails. This works for every complex $q$ of infinite multiplicative order.

## Construction and verification

Use $n$ separate sheets, indexed by $0\le t<n$. Sheet $t$ is the integer square $I_t^2$, where $I_t=\{t,\ldots,t+n-1\}$. The basis vectors $v_{t,x,y}$ are distinct even at coinciding coordinates. Define diagonal $X,C$ with eigenvalues $q^x,q^y$ respectively. Write $J_z=\{t:z\in I_t\}$ and set
$$K_{st}=\frac{1}{q^s-q^{t+n}}\qquad(0\le s,t<n).$$
Define $Y=U+W$ and $D=V+Z$. Here $U,V$ are the ordinary positive unit shifts in $x,y$ on each sheet, respectively, sending a vector to zero when it would exit that sheet. The seam maps vanish except on the indicated edges, where
$$Wv_{t,t+n-1,y}=\sum_{s\in J_y}K_{st}v_{s,s,y},\qquad Zv_{t,x,t+n-1}=\sum_{s\in J_x}K_{st}v_{s,x,s}.$$
These seams are invertible from the outgoing edges onto the incoming edges: at every fixed transverse coordinate the map is a square principal submatrix of $K$. A linear dependence of its columns would yield a rational function $\sum_{t\in J} b_t/(z-q^{t+n})$ vanishing on all $q^s$ for $s\in J$, with numerator degree below $|J|$ and poles disjoint from those points. Hence it is zero, so all residues vanish. The ordinary shifts already biject the remaining basis vectors onto the complement of the incoming edges. Thus $Y,D$ are invertible.

Exactly $[X,C]=[X,D]=[C,Y]=0$ since seams preserve the transverse coordinate. Also $XU=qUX$, and at each fixed $y$ the seam block of $XW-qWX$ consists entirely of ones: $(q^s-q^{t+n})K_{st}=1$. Hence
$$\operatorname{rank}(XY-qYX)=\operatorname{rank}(CD-qDC)=2n-1,$$
the number of occupied transverse coordinates.

Finally $[U,V]=0$. For $[V,W]$ only right-edge inputs matter. Discard the $n$ right-top corner inputs. On any remaining right-edge input at height $y$, $VW$ and $WV$ have precisely the same terms indexed by $s$ for which both $y,y+1\in I_s$, with identical coefficients $K_{st}$ independent of height. The extra terms in $WV$ have $y+1=s$, so they land in the span of the $n$ left-bottom corners. Thus $\operatorname{rank}[V,W]\le 2n$, and by symmetry $\operatorname{rank}[U,Z]\le 2n$. Both $WZ$ and $ZW$ have rank at most $n$, because the intermediate edge of one meets the input edge of the other in just one corner per sheet. Consequently
$$\operatorname{rank}[Y,D]\le 6n.$$

## Conversion to the local Hankel question

On $Q_2\subset\mathbb Z^4$ take $L(g)$ to be the ordered word $X^{g_1}Y^{g_2}C^{g_3}D^{g_4}$ times the scalar converting the corresponding twisted-algebra word to $e_g$. Thus $L(0)=I_m$. For $u,v\in Q_1$ at most six adjacent generator swaps suffice to sort the two words, and each swap (including inverse letters) costs rank at most $6n$. The scalar is precisely the prescribed one because the same sorting in the twisted algebra is exact. Hence every $c(u,v)L(u+v)-L(u)L(v)$ has rank at most $36n$. The full Schur complement of the central block has rank at most the sum over the $81^2$ individual block ranks. Therefore
$$l_1-l_0\le 81^2\cdot 36n=o(n^{3/2})=o(\sqrt{l_0}).$$
This is an actual finite matrix function, without any extendibility premise. Its ordered words also violate the sharp patch estimate directly on $Q_1$. The shifts are not monomial and the two plane algebras need not commute: the obstruction is concentrated at the intersections of dense seams, not within either plane separately.

## All dimensions, all matrix sizes, and growing radii

The same construction works for every $d\ge2$. On $n$ separate $d$-cubes $I_t^d$ take the $d$ diagonal operators $q^{x_i}$ and the $d$ positive shifts with the same seam rule: at the positive $i$-face use $K_{st}$ to transfer to the negative $i$-face of every sheet $s$ containing all unchanged coordinates. The active sheet list at each transverse tuple is the same on input and output, so the invertibility argument still applies. Each within-pair defect has rank at most $(2n-1)^{d-1}$, one per transverse tuple. For two different shifts freeze all other $d-2$ coordinates. On the remaining squares the same proof of $6n$ applies with an arbitrary subset of the sheets retained; thus the total rank is at most $6n(2n-1)^{d-2}$. All other commutators vanish. Hence in size $m=n^{d+1}$ we get $O_d(n^{d-1})=O_d(m^{(d-1)/(d+1)})$, beating $m^{(d-1)/d}$.

For arbitrary $m$ take $n=\lfloor m^{1/(d+1)}\rfloor$ and use the construction in the first $n^{d+1}$ coordinates. The leftover $h=O_d(n^d)$ can be handled in rank $O_d(n^{d-1})$: on $k^d$ coordinates with $k=\lfloor h^{1/d}\rfloor\ge1$ take ordinary $d$-fold products of the diagonal $1,q,\dots,q^{k-1}$ and the cyclic shift (one wrap slice per pair), and take identity on the last $h-k^d=O_d(k^{d-1})$ coordinates. Omit this if $h=0$.

Sorting ordered words on $Q_R$ costs $O_d(R^2)$ generator swaps, so the absolute patch upper bound for arbitrary matrices is now
$$a\lesssim_d\min\{m, R m^{1-1/d}, R^2 m^{1-2/(d+1)}\},$$
where the middle estimate is the usual tensor construction. The third term improves the second whenever $R=o(m^{(d-1)/(d(d+1))})$. The size of the full Hankel error array is a separate issue at growing $r$; summing block ranks only gives $O_d((2r+1)^{4d}r^2 m^{1-2/(d+1)})$, already enough for fixed $r$. Combining instead with the wrapping result in §2 of `magnetic-volume.md` at $R=4r$ yields some local $L$ with $l_0\ge m/2$, $l_r-l_0=O_d(r^2 m^{1-2/(d+1)})$ when this last quantity is $o(m)$: indeed both $m-l_0$ and $l_r-l_0$ are nonnegative and have mean $O_d(a)$ there. This growing-radius observation is not needed for the self-contained counterexample.

# Additional observations: successive increments and the transverse obstruction

## The radius-one question is exactly the missing question

Use the conventions of `magnetic-volume.md`: $p=2d$, $Q_i=[-i,i]^p\cap\mathbb Z^p$, $e_x e_y=c(x,y)e_{x+y}$ and $e_xe_y=q^{\omega(x,y)}e_ye_x$, with $q$ of infinite multiplicative order and $\omega$ standard symplectic. Extend a local matrix function $L$ linearly on the available basis elements. Write $l_i(L)=\operatorname{rank}[L(e_u e_v)]_{u,v\in Q_i}$.

For **any** $i,s\ge0$ with $i+s\le r$, take a nonsingular $l_i\times l_i$ minor of the $i$-array. Write $R,C$ for its lists of pairs of lattice points and scalar row/column indices. Define the square $l_i\times l_i$ function
$$B(g)_{(u,a),(v,b)}=L(e_u e_g e_v)_{a,b},\quad (u,a)\in R,\ (v,b)\in C,\quad g\in Q_{2s}.$$
Then $B(0)$ is invertible and
$$l_s(B)\le l_{i+s}(L).$$
Indeed the new array reads $L(e_u e_x e_y e_v)_{a,b}$ for $x,y\in Q_s$; it is obtained by selecting (possibly repeating) rows and columns of the large array, with the separate row and column multipliers $c(u,x)$ and $c(y,v)$. No continuation is involved.

Thus it suffices to show $l_1-l_0\gtrsim_d l_0^{1-1/d}$ for invertible central coefficient only. This would imply **each** $l_{i+1}-l_i\gtrsim_d l_i^{1-1/d}$, hence $l_r-l_0\gtrsim_d r l_0^{1-1/d}$ even without the cap. In fact it gives $l_r^{1/d}\ge l_0^{1/d}+c_d r$ by comparing $(x+c_d)^d-x^d$ to $x^{d-1}$ for $x\ge1$. Applied to the known positive integer radius-one increment it immediately recovers $l_r\ge l_0+r$.

The radius-one assertion is equivalent to $\max_{i<j}\operatorname{rank}(T_i T_j-q^{\omega(i,j)}T_j T_i)\gtrsim_d m^{1-1/d}$ for just $2d$ invertible matrices (write $\omega(i,j)$ for the pairing of the corresponding basis vectors). One direction is the Schur complement at $B(0)=I_m$: each error $c(x,y)B(x+y)-B(x)B(y)$ has rank $\le l_1-m$, opposite steps bound nullities by the same quantity, and each positive coordinate value can be made invertible by changing it in that rank. The converse takes ordered words, including negative powers, on $Q_2$, with scalars from the twisted algebra. Every pair in $Q_1$ costs only boundedly many interchanges (inversion does not change a scalar commutation defect rank), and there are only boundedly many blocks in the Schur complement. This reduction does not require the wrapping argument.

## A necessary intersection of defects in four directions

Write $X,Y,C,D$ for the invertible generators, with intended relations $XY=qYX$, $CD=qDC$, and cross pairs commuting. Write $A=XY-qYX$, $G=CD-qDC$, and $P_Z=[Z,X],Q_Z=[Z,Y]$ for $Z=C,D,C^{-1},D^{-1}$. Write $E=\operatorname{im} A$, $M_Z=\operatorname{im}P_Z+\operatorname{im}Q_Z$, $N_Z=\operatorname{row} P_Z+\operatorname{row} Q_Z$. Let
$$H=M_C+M_D+C M_D+D M_C+C^{-1}M_C+D^{-1}M_D+\operatorname{im}G.$$
At least one of the following intersections is nonzero:

* $E\cap H$;
* $\operatorname{row} A\cap N_Z$ for some $Z=C,D,C^{-1},D^{-1}$.

To prove this, suppose all are zero. For $Z=C,D,C^{-1},D^{-1}$ take $v\in E$. There is $w$ with $Aw=v$ and $P_Zw=Q_Zw=0$ by the row condition. The exact identity
$$[Z,A]=P_Z Y+X Q_Z-qQ_Z X-qY P_Z$$
shows that $Zv\in E+M_Z$. Here $M_{Z^{-1}}=Z^{-1}M_Z$. The projection onto $E$ killing $H$ therefore defines maps $S_Z:E\longrightarrow E$ with $Zv-S_Zv\in M_Z$. Applying $Z^{-1}$ and projecting gives $S_{Z^{-1}}S_Z=I$ for $Z=C,D$. Applying $CD-qDC$ and projecting gives $S_CS_D-qS_DS_C=0$, since all mixed remainders and $\operatorname{im} G$ disappear. But $E\ne0$ by the determinant obstruction for $X,Y$, and invertible $S_C,S_D$ on $E$ violate the same determinant obstruction. This proves the claim. Swapping the planes or dualizing gives further intersection tests.

This is a support-intersection statement for actual subspaces, not a product-of-errors trace estimate. It falls short of the sharp bound: the mixed errors are not known to be transverse, and the presence of a single vector in the relevant intersection cannot by itself charge $m$ against the product of the ranks. In particular the dimensions $O(a)$ of all these spaces do not imply generic position in an $m$-space.
