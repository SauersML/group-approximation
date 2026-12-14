# Two tapes and one three-cycle

**Theorem (research proof).** Brin's ordinary $2V$ is not MF. In fact, for any fixed finite presentation there are $C,\delta_0>0$ such that every tuple of unitary matrices satisfying the relators to operator norm error $\delta<\delta_0$ is within $C\delta$ of the trivial tuple, in every dimension.

The idea is to make exponentially many commuting copies of the *same* dynamics at linear word cost. An almost stationary vector, smoothed separately in each copy, cannot move much in any one: the remaining motions add in squares. In finite dimension a square compression has the same least singular value as its adjoint. This reverses the estimate and detects a three-cycle, even on a subspace of arbitrarily small relative rank. No lamps, cohomology, ultraproduct argument, Property (T) or uniform spectral gap is needed.

## 1. Store a prefix on the other tape

Write $C=\{0,1\}^{\mathbb N}$. Elements of $2V$ replace prefix rectangles by prefix rectangles, preserving the two tails separately. We use the classical simplicity and finite presentability of $2V$ (Brin, *On the baker's map and the simplicity of the higher dimensional Thompson groups* and *Presentations of higher dimensional Thompson groups*; alternatively Belk–Zaremsky, [Theorem 3.4 and Theorem D](https://arxiv.org/abs/2001.04579v2), trivial twist on two coordinates). Only finite generation and simplicity are needed for collapse of a fixed finite test below. There is a finite generating list of involutions: conjugates of any nontrivial rectangle transposition generate by simplicity, so a finite sublist suffices.

Use the copy $K$ supported in $R=[0]\times C$, stripping the outside 0 for internal coordinates. Fix a finite involutive generating list $S$ for $K$, including the transposition $h$ of internal first-tape prefixes 01 and 10. Let $b$ cycle 01,10,11; $hbh^{-1}=b^{-1}$. On the ambient first tape let $t$ replace $0,10,11$ by $00,01,1$, respectively. For each word $i$ of length $m\ge 2$, let $a_i$ copy $K$ inside internal $[i]\times C$, fixing the complement. These images commute for distinct $i$ and are conjugate as maps by internal prefix permutations. For the all-zero prefix, $a_0(s)=t^m s t^{-m}$, which commutes with $b$.

**Cheap diagonal.** For fixed $s$, $B_s=\prod_i a_i(s)$ has $S$-length $O_s(m)$. In the table of $s$ refine each row $(pu,qv)\mapsto(au,b'v)$ so that $|q|=d$ and $|a|=k$ are common across rows: extend the input and output second prefixes together, and independently the first prefixes together, to reach the two maxima. Use the baker $F(cu,v)=(u,cv)$ for one bit $c$. Write $F^y_d$ for simultaneous bakers inside all second-tape depth-$d$ strips, $F^x_k$ for first-tape depth-$k$ strips and $H$ for simultaneous bakers inside the refined output rectangles. All act on tails inside their rectangles. With $j$ the reversal of $i$, the following five operations implement $B_s$:

```text
             (i p u, q v)
(F^y_d)^m -> (p u,   q j v)
s         -> (a u,   b' j v)
H^(-m)    -> (a i u, b' v)
(F^x_k)^m -> (a u,   j b' v)
F^(-m)    -> (i a u, b' v).
```

All four baker operations are powers of fixed elements of $K$. This extends the baker special case in `brin-thompson-2v-brick-count-exponential-distortion-proof`. Fix $m$ so large that $D^2=\sum_{s\in S}|B_s|_S^2<N=2^m$. No bound on the lengths of individual copies or conjugators is needed after this choice.

## 2. The finite angle estimate

Represent the named elements by words in a fixed presentation. Each fixed identity below holds up to $O(\delta)$: its defect word is a finite product of conjugates of defining relators and their inverses. Constants may depend on the now fixed words, never on dimension. Use positive tolerances tending to zero. Pass to conjugation on the Hilbert space of matrices with Frobenius norm; this at most doubles operator errors. Write $C_s,A_{is},U$ for the actions of $s,a_i(s),t^m$; words in $S$ are evaluated literally. Define

$$d=(C_s-I)_s,\qquad d_i=(A_{is}-I)_s,\qquad r=\sqrt\delta,\qquad \eta=\sqrt r,\qquad Q=1_{[0,r^2]}(d^*d).$$

For any unit vector $v$ in $Q$'s range every fixed $S$-word moves $v$ by $O(r)$ by telescoping. Smooth separately:

$$R_i=(I+d_i^*d_i/\eta^2)^{-1},\qquad y_i=d_i R_i v.$$

Singular values give $\|(I-R_i)v\|\le\|d_i v\|/\eta=o(1)$, $\|d_iR_i\|\le\eta/2$, $\|y_i\|=O(r)$ and $\Re\langle y_i,d_i v\rangle\ge\|y_i\|^2$.

If an $S$-word $W$ intertwines copies $i,j$ to $O(\delta)$, acting componentwise on tuples, it intertwines $d_iR_i,d_jR_j$ to $O(\delta/\eta)$. Indeed $d_iR_i$ is the lower-left block of $f(M_i)$ for

$$M_i=\begin{pmatrix}0&d_i^*\\d_i&0\end{pmatrix},\qquad f(x)=\tfrac{\eta^2}2\big((x+i\eta)^{-1}+(x-i\eta)^{-1}\big).$$

Here the imaginary unit is denoted by $i$ in the scalar formula. Each resolvent has norm at most $1/\eta$, so the resolvent identity even gives $O(\delta)$. Replacing $Wv$ by $v$ after smoothing costs $O(\eta r)=o(r)$. Thus all $\|y_i\|$ agree up to $o(r)$ by the prefix conjugators, and every other copy fixes $y_i$ up to $o(r)$ by commutation.

In contrast, $y_{is}$ and $(A_{is}-I)v$ are odd under $A_{is}$ to $O(\delta)$ since $A_{is}^2=I+O(\delta)$. An almost-even and an almost-odd vector of size $O(r)$ with parity errors $o(r)$ pair to $o(r^2)$ by unitarity. Thus distinct $y_i$ are orthogonal up to $o(r^2)$. For $Z=((B_s-I)v)_s$ we also have

$$\langle y_i,Z\rangle=\langle y_i,d_i v\rangle+o(r^2).$$

Indeed telescope each product with $i$ last, using the copy identities at cost $O(\delta)$ on $v$. Move each preceding product across the inner product; it fixes $y_{is}$ to $o(r)$ and the displacement it multiplies is $O(r)$. All other terms vanish to the stated precision by parity. Hence, for $Y=\sum_i y_i$,

$$N\|y_0\|^2=\|Y\|^2+o(r^2)\le\Re\langle Y,Z\rangle+o(r^2)\le (\|Y\|^2+D^2r^2)/2+o(r^2).$$

Now $\|dU^*R_0 v\|\le\|y_0\|+O(\delta)$. The spectral cutoff bounds distance to $Q$'s range by displacement divided by $r$. Replace $R_0v$ by $v$ **after** using this bound. Uniformly,

$$\|(1-Q)U^*Q\|\le D/\sqrt N+o(1)<1.$$

The same bound holds with $U$ in place of $U^*$: the two squared leakage norms are one minus the squared least singular value of the square compression $QUQ$ on the range of $Q$ and of its adjoint. If $Q=0$ both vanish.

## 3. A signal that cannot be diluted

In the original matrices round the value of $b$ to a unitary $B$ with $B^3=I$ at cost $O(\delta)$ by the spectral theorem. If $B\ne I$, put $X=B-B^*$, of rank $k>0$ and Frobenius norm $\sqrt{3k}$. The identities in §1 make $X$ odd under $C_h$ and fixed by each $A_{0s}$ to operator error $O(\delta)$. **Each error matrix has rank at most $2k$.** So for $x=X/\sqrt{3k}$ the same errors are $O(\delta)$ in Frobenius norm, whatever the ratio of $k$ to ambient dimension.

Pairing $x$ with any unit vector in the range of $Q$ gives $\|Qx\|\le(r+O(\delta))/2$ by oddness. Yet $\|dU^*x\|=O(\delta)$, hence $\|(1-Q)U^*x\|=o(1)$. Applying $U$ back yields

$$1-o(1)\le\|(1-Q)x\|\le D/\sqrt N+o(1),$$

a contradiction. Thus for all sufficiently small tolerances $B=I$. Simplicity of the ambient group writes each presentation generator as a finite product of conjugates of $b^{\pm1}$; the unrounded $b$ is $O(\delta)$ from identity, so the generators are too. Exact tuples satisfy the conclusion by arbitrarily small positive tolerances. Lifting unitaries of a norm matrix corona by polar correction now proves the non-MF assertion.

This is a direct matrix argument. It does not settle hyperlinearity or the one-tape Thompson group $V$; the storage move uses the second tape essentially. The proof is not Lean-verified.
