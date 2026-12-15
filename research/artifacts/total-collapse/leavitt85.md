# A moving eigenvalue forbids cheap Leavitt diagonals

**Result of the attempt.** No direct HS collapse proved. There is an algebraic obstruction even to one successful common-diagonal shortcut, not just an asymptotic bound for the standard binary addresses. It survives arbitrary changes of Leavitt frame, arbitrary finite generating alphabet and weighted word estimates. This is a restriction on the proof method, not on abstract estimates in Hilbert space.

Let $R=L_{\mathbb F_2}(1,2)$, with creation and deletion letters $s_i,t_i$, and $G=EL_r(R)$, $r\ge3$. Let $S$ be a finite generating list. Write $D:G\to G$ for a simultaneous copying homomorphism with $N$ sheets: for matrices $a_i,b_i\in M_r(R)$ satisfying $b_i a_j=\delta_{ij}I$, put

$$D(g)=I+\sum_{i=1}^N a_i(g-I)b_i.$$

Assume its values are in $G$. No exhaustion by the sheets is required. This includes independent inner changes of coordinates on each sheet and simultaneous outer frame conjugacy. For each $s\in S$ choose a spelling of $D(s)$ in the original generators. Count letters, with inverse letters counted positively, in incidence matrix $M$, rows indexed by the input $s$. Then

$$\rho(M)\ge N.$$

In particular the sum of the squared word lengths is at least $N^2$; the transport estimate which needs a cost below $N$ in this sum cannot work. For any fixed weights $w_s>0$, some row has weighted cost at least $Nw_s$. The Euclidean operator norm of any diagonal similarity of $M$ is also at least $N$.

## Proof

Use the algebraic vector space over $k=\mathbb F_2(z)$ with basis the eventually-zero binary rays; $z$ is transcendental. In $\pi_1$, creation prepends a bit, deletion undoes it and vanishes on a mismatch. In $\pi_z$, change just the loop $0^\infty\to0^\infty$ of creation of zero by giving it weight $z$, with inverse weight on deletion. The Leavitt relations still hold, including the sum of the range projections. Extend both actions to columns of height $r$. Then

$$c(g)=\operatorname{rank}_k(\pi_z(g)-\pi_1(g))$$

is finite by addition and product telescoping on the ring letters, symmetric on units by inversion, and subadditive on products of units. Importantly

$$c(g)\ge\dim_k\ker(\pi_z(g)-zI).$$

Indeed $\pi_1(g)-zI$ is injective: multiplying a hypothetical nonzero finite-support vector by a common denominator and comparing highest powers of $z$ proves this even in infinite dimension. On the indicated kernel the difference is consequently injective.

Take $g_*$ the prefix bijection $0,10,11\to00,01,1$ on the first coordinate and identity elsewhere. For an explicit elementary factorization first swap $0,1$, then swap $00,1$, then swap $01,1$: the three original cylinders go to $00,01,1$ respectively. A swap of incomparable cylinders $u,v$ is the product of the shears with differences $s_ut_v,s_vt_u,s_ut_v$, on that coordinate, in characteristic two. Each such shear is elementary after adjoining the second coordinate: commute $x_{12}(s_u)$ and $x_{21}(t_v)$, using $t_v s_u=0$. This gives $I+s_ut_v E_{11}$. The ray $0^\infty$ in coordinate one has eigenvalue $z$ for $\pi_z(g_*)$ by the net one zero prepended.

Now $D(g)a_i=a_i g$, and the images of the $a_i$ are in direct sum even after applying $\pi_z$ by the left inverses. Hence $c(D^j(g_*))\ge N^j$. If $u$ is the row of letter counts of any fixed spelling of $g_*$ and $v$ the column of $c(s)$, iterated substitution, without any free reduction, gives

$$N^j\le u M^j v.$$

Taking $j$th roots proves the claim. The weighted statement follows by bounding the spectral radius by the largest row sum after positive diagonal similarity. The same proof gives $u M_1\cdots M_j v\ge N_1\cdots N_j$ for independently chosen simultaneous copy maps in succession. Even if the spellings vary at every substitution, the final total length for $g_*$ is at least $\prod N_i/\max v$.

## Scope and attempts

* This detector does not use an invariant normalized trace: all ranks are algebraic, the perturbation on the loop has rank one and the representation is infinite dimensional. It cannot be converted directly to an HS obstruction on the modeled group. The marked element $g_*$ need not be among the chosen generators, and none of the chosen generators needs to have a moving eigenvalue.
* The exact finite subgroup tower alone cannot force a contradiction. At depth $m$ the balanced matrix units $s_ut_v$ give the finite core $GL_{r2^m}(\mathbb F_2)$; inclusion to the next depth repeats each sheet twice. Regular representations at the top restrict to multiples of regular at every earlier level, with exactly the Plancherel weights and full joint laws of commuting subgroups. This is stronger than satisfying isolated branching multiplicity equations; see `degree-zero-leavitt-core-finite-model-proof` and `leavitt-rho5-split-multiplicities-are-feasible`. Even extra prescribed conjugacies of subgroups by *independent* transporters can be matched simultaneously: two embeddings of the same finite group into the top group induce free actions on its regular set with the same number of orbits, hence admit a permutation intertwiner. This fails to impose any repeated-word holonomy for the transporters, which is precisely what matters.
* A tempting workaround is to choose the extra $N-1$ sheets separately for each involutive generator, packing many copies of its transposition into one inexpensive swap. This avoids the incidence lemma because there need be no homomorphism $D$. But in the usual smoothed displacement proof the positive pairing is $\sum_s\Re\langle d_s R X,d_s X\rangle\ge\sum_s\|d_s R X\|^2$ where $R$ commutes with $\sum_s d_s^*d_s$, not each $d_s^*d_s$. Transport by a changing chart changes the unsmoothed argument by a different vector for each $s$; there is no common sum. This is not just a technical sign issue. Take two planar reflections with negative lines $e_1$ and $(e_1+e_2)/\sqrt2$, $d_s=s-I$, $R=I-\sum d_s^*d_s/8$. Then $R(1,4)=(-3/4,11/4)$, so already the first pairing is negative. A valid workaround would require controlling these chart-dependent coboundaries or a different positivity identity.
* Selecting a density cutoff in adjoint space does not create a finite normalized reservoir: on regular models of each fixed finite subgroup the invariant fraction is the reciprocal of subgroup order (diagonal left translation on pairs). Small trivial blocks can also dominate the remaining low-rank directions. Entropy losses from throwing out an uncontrolled mass $\ell$ can scale like $\ell\log d$, not $O(\ell)$; the counterexample in `entropy-recycle.md` warns against fixed-register recycling. I did not obtain a dimension-free replacement from multiplicities or from the moving-eigenvalue construction.
