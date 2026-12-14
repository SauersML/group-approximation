# Audit: can chart transport destroy the local gain?

**Verdict.** I found no gap or counterexample in §§1–3 of `kazhdan-angle.md`. This is an independent estimate check, not a formal verification. The main risk is confusing ambient and intrinsic lengths: even knowing a finite bound separately for each scale would not suffice. The table synthesis argument resolves this. Below are the quantifiers and two simplifications.

Use $S\subset P$ and $e,E$ as in the proposal for the rigid zero half $K$ and the whole group respectively, $D$ the complementary half. Use arbitrary exact unitary representations, with no restrictions on dimension or vector norm.

## Local calculation

The cheap diagonal from `two-tapes-choi-game.md` §1 has $\sum_s |B_s|_S^2\le A(1+m)^2$ with $A$ independent of $m$. Indeed after refining to common input second depth and output first depth, on row $(p,q)\to(a,c)$ and input $(ipu,qv)$ insert the reversal of $i$ after $q$ from tape one. Applying $s$ then gives $(au,c\operatorname{rev}(i)v)$. The inverse shift inside the output row gives $(aiu,cv)$; shift after $a$ then inverse shift at the root to get $(iau,cv)$. Each of the four shifts uses powers of a fixed map preserving its own branch. Refinements for the two common depths copy independent bits on distinct tapes.

Fix $m$, $N=2^m$. Let $H\ge1$ dominate all selected intertwiner lengths and $(\sum_s |a_i(s)|_S^2)^{1/2}$ for every $i$. No growth bound on $H=H(m)$ is necessary. With $d_i,R_i,y_i,z_i,\epsilon_p$ as in the proposal, functional calculus for $0\le d_i^*d_i\le4|S|I$ gives

$$\|y_i\|^2\le\Re\langle y_i,z_i\rangle,\qquad \|y_i\|,\|z_i\|\le H e(v),\qquad \|d_i R_i\|\le\epsilon_p\to0.$$

An intertwiner $w$ has $wy_i-y_j=d_jR_j(w-I)v$ of norm at most $\eta=H\epsilon_p e(v)$. This includes $j=i$ for generators in other copies. Thus squared norms differ by at most $2H e(v)\eta$. For $i\ne j$ the oddness of $y_{js},z_{js}$ under $a_j(s)$ bounds each pairing against $y_{is}$ by $H e(v)\eta/2$ in absolute value.

Write $Y=\sum_i y_i$, $Z=((B_s-I)v)_s$, $Q=\sum_i\|y_i\|^2$. Pair against $y_{is}$ using the product with copy $i$ rightmost. Every left prefix in the telescoping displacement then moves $y_{is}$ by at most $N\eta$. Summing gives

$$\max\{ |\|Y\|^2-Q|,\ Q-\Re\langle Y,Z\rangle,\ |Q-N\|y_0\|^2|\}\le3|S|N^3 H^2\epsilon_p e(v)^2.$$

Consequently $2\Re\langle Y,Z\rangle\le\|Y\|^2+\|Z\|^2$ implies

$$\|y_0\|^2\le [A(1+m)^2/N+12|S|N^2H^2\epsilon_p]e(v)^2.$$

Choose $m$ for first coefficient $\le1/8$, then $p$ for second $\le1/8$. The zero copy is conjugation by $t^m$, so $L=t^{-m}R_0$ has $e(Lv)\le e(v)/2$. The base of the power defining $R_0$ is half identity plus half the uniform average over copy generators. **Simplification:** if $J$ is the maximum $P$-length in the finite support of $L$, expand $L^k$ as an average of words of length at most $kJ$. Telescoping each on the original vector gives directly

$$e(L^kv)\le2^{-k}E(v),\qquad \|L^kv-v\|\le kJ E(v).$$

No comparison with powers of $t$ is required. The possibly enormous $J$ is fixed before chart scale selection.

## Charts and intrinsic cost

For each generator in turn, if the current open rectangle is not fixed pointwise, shrink about a moved point to make the image disjoint. Finally shrink to one row of every generator, obtaining a proper rectangle $B$. Append each $r$-bit first-tape string $i$ to get $D_i$. A fixed match $q:D\to B$ and two charts $c_b:B\to B_b$ inserting a bit after the first prefix extend globally by matching nonempty clopen complements. Then $q_i=c_{i_1}\cdots c_{i_r}q$ takes $D$ to $D_i$ with $|q_i|_P\le F(1+r)$. Nothing depends on the extensions agreeing elsewhere.

Fix $g\in P$. In the stationary case $q_i^{-1}gq_i$ fixes $D$ pointwise. Otherwise define $\tau_i$ as $g$ on $D_i\cup gD_i$ and identity elsewhere. **Simplification:** since $g^2=1$, this set is $g$-invariant and $g\tau_i=\tau_i g$. Thus just two tests suffice:

$$q_i^{-1}g^{-1}\tau_i q_i,\qquad q_j^{-1}\tau_i q_j\quad(j\ne i).$$

They fix $D$ pointwise by agreement on $D_i$ and disjointness from $D_j$, respectively. The third test in the proposal equals the second.

Depth is the maximum individual prefix length over both tapes and sides. In a composition of depths $h,h^{\prime}$ intersect the intermediate rectangles. Each tape uses the longer prefix when compatible; pulling back adds at most $h^{\prime}$ and pushing forward at most $h$. Hence depth is subadditive. The charts and inverses have depth $O(1+r)$. So do the swaps by the two matched rows and an identity grid on their complement. All tests thus have depth $O(1+r)$. Restricting the domain to $R$ adds at most one level and the images lie in $R$ by bijectivity and pointwise fixing of $D$. Strip the initial zero on both sides.

For internal depth $h$, there are $n\le4^h$ leaves by area. Each side admits recursive bisection: in a nontrivial partition a rectangle spanning the first axis and one spanning the second would intersect. Convert each tree top down to first-tape only. At a processed vertex the cell is $[w]\times C$; transfer the next second bit to the first tail for a second-axis split. Both unconsumed tails remain intact by induction. This takes at most $n-1$ localized maps. Rotate $((a,b),c)\to(a,(b,c))$ until the root left child is a leaf, then repeat in the right subtree. Each rotation reduces the current left leaf count, giving at most $n^2$ moves. Sort the comb by at most $n^2$ adjacent swaps of localized $0,10$ or terminal $0,1$. Undo the output-side conversions. All localizations have depth at most $n$. For nonempty $w$ conjugate the operation at $0$ by a chart $0x\mapsto wx$ built by inserting bits in reverse chronological order and flipping the first bit if needed. This costs $O(1+|w|)$ internally; root operations are fixed. Hence length is $O(n^3)$ and every test has $S$-length $\le C2^{br}$ for fixed $C,b>0$. No undistortion assumption enters.

## Displacements and order of choices

Write $u=L^kv$, $v_i=q_i u$, $x_i=(g-I)v_i$, $d=E(v)$, $a=C2^{br-k}d$, $M=1+2kJ+2F(1+r)$. By comparison to $v$, $\|x_i\|\le Md$. Each test moves $u$ by at most $a$. In the stationary case $\|x_i\|\le a$. Otherwise $\|(\tau_i-g)v_i\|\le a$, $\|(\tau_i-I)v_j\|\le a$ for $j\ne i$. Since $(I+\tau_i)(\tau_i-I)=0$ and $g$ commutes with the swap,

$$\|(I+\tau_i)x_i\|\le2a,\qquad \|(I-\tau_i)x_j\|\le2a.$$

Insert $2I=(I+\tau_i)+(I-\tau_i)$ into the pairing, using self-adjointness, to get $|\langle x_i,x_j\rangle|\le2aMd$ in either case. An error proportional to $a\|v\|$ would defeat uniformity; only displacement norms occur.

For $W=2^{-r}\sum_i q_iL^k$ the diagonal and ordered off-diagonal terms give

$$E(Wv)^2\le |P|(2^{-r}M^2+2CM2^{br-k})d^2,\qquad \|Wv-v\|\le Md.$$

Even $k=\lceil(b+1)r\rceil$ suffices since then $M=O(1+r)$. Alternatively $k=r^2$ avoids knowing $b$. Fix one $r$ with energy coefficient at most $1/4$, independently of representation and vector. Iteration gives increments bounded by $M2^{-l}d$ at step $l$, hence a norm limit fixed by every generator at distance at most $2Md$ from $v$. The limit is the invariant projection since averaging preserves the invariant component. Thus every unit vector perpendicular to the invariants has maximum generator displacement at least $1/(2M\sqrt{|P|})$. The exact angle identity is not used.
