# Short Walsh swaps and a local criterion for strong Hilbert (T) of 2V

**Result.** The chart step of `attack-local.md` works with arbitrary growth prefactor and small uniform positive slope. It needs neither exponentially long intrinsic comparisons nor joint sign-pattern projections. Below is a sufficient **local** precursor, not a proof of that precursor. The slope problem in `strong-check.md` remains local.

## Geometry: leave a spare clopen

Write $X=(\{0,1\}^{\mathbb N})^2$, $G=2V$, $R=[0]\times\{0,1\}^{\mathbb N}$, $D=X\setminus R$, $K=G_R$ the pointwise stabilizer of $D$. Choose finite involutive generating sets $P$ for $G$, $S$ for $K$, with each $g\in P$ fixing a nonempty clopen in $R$ pointwise. This is harmless: by simplicity and finite generation take finitely many conjugates of a proper rectangle swap and split each matched pair into subpairs so small that each subpair misses some of $R$ (refine both sides simultaneously). The resulting involutions generate since their products give the old generators. One may use the same trick for $S$ and include it in $P$. Changing generators costs a fixed rescaling of slope.

Fix a small nonempty clopen $A\subset R$ leaving for each $g$ a nonempty clopen $E_g\subset R\setminus A$ fixed pointwise by $g$. In $D$ choose a proper rectangle $B$ on which every $g$ is a single prefix row, either fixing it pointwise or moving it disjointly. Avoid the boundaries of the finitely many closed fixed sets and shrink. Index first-tape descendants $D_i\subset B$ at relative depth $r$ by $i\in\mathbb F_2^r$. Choose charts $q_i:D\to D_i$ extended to $G$ with support in $D\cup A$, of length $O(1+r)$. Indeed first send $D$ to $B$ and then use fixed insertions $B\to B_b$, $b=0,1$, in reverse bit order. All matches extend within $D\cup A$ since the residual clopens on both sides are nonempty and can be matched by equalizing rectangle counts.

**Compression rule.** If $w$ fixes $D\cup E_g$ pointwise, then $|w|_S\le c|w|_P$. Use a fixed prefix bijection $\phi_g:X\to R$ identical outside $D\cup E_g$, matching $D\cup E_g$ to $E_g$. Conjugation via $\phi_g$ followed by extension by identity gives a homomorphism $G\to K$ that fixes $w$ as a group element. Substitute the finitely many images of generators, taking the maximum over $g$. This is not a general assertion on subgroup distortion.

For a moving $g$, let $\tau_i$ exchange $D_i$ and $gD_i$ via $g$, fixing the rest. These involutions commute with one another and with $g$. For uniform independent $a\in\mathbb F_2^r,b\in\mathbb F_2$ put

$$ f_i=b+a\cdot i,\qquad \epsilon_i=(-1)^{f_i},\qquad T=T_{a,b}=\prod_{i:f_i=1}\tau_i.$$

The signs are pairwise independent and unbiased by rank two on distinct $(1,i),(1,j)$. **Every** $T$ has length $O(1+r)$. Identify $B\sqcup gB$ by the two prefix charts with states $(z,u,v)$ where $z\in\mathbb F_2$ is the sheet, $(u,v)$ are tails, and $g$ just toggles the sheet. Starting with a toggle by $b$, for $j=1,\ldots,r$ use one of two fixed prefix bijections

$$ (z,cu,v)\longmapsto(z+a_j c,u,cv). $$

Then use $r$ inverse transfers with no toggle. Outside the pair everything is the identity. The second tape stores exactly the reversed address and both tails are restored. Individual $\tau_i$ are also short by conjugating a fixed swap with simultaneous child insertions on the two sheets (using a spare clopen in $E_g$ to extend the charts).

The comparisons

$$ w_i=q_i^{-1}g^{f_i}Tq_i \quad\text{(moving)},\qquad w_i=q_i^{-1}gq_i\quad\text{(fixed)} $$

fix $D$ pointwise by construction. They fix $E_g$ pointwise as $gB$ misses $E_g$ and the charts $q_i$ miss it. Hence $|w_i|_S=O(1+r)$ by the compression rule. This also proves the same bound for all the individual comparisons in `attack-local.md` with these choices ($q_i^{-1}g\tau_i q_i$ and $q_i^{-1}\tau_j q_i$ for $j\ne i$).

## Distorted chart estimate

Let $\pi$ be a Hilbert representation with $\|\pi(h)\|\le C e^{s|h|_P}$, $0\le s\le1$, $C\ge1$. Put $e(u)=\max_{h\in S}\|(\pi(h)-I)u\|$, $E$ similarly on $P$, $Q_r=2^{-r}\sum_i q_i$. For some fixed $d\ge1$,

$$ E(\pi(Q_r)u)\le d C^3 e^{d s(1+r)}\left[2^{-r/2}\|u\|+(1+r)e(u)\right].\tag{1} $$

Indeed write $x_i=\pi((g-1)q_i)u$, so $\max_i\|x_i\|\le 2C e^{O(s(1+r))}\|u\|$. In the moving case, commuting $T$ past $g$ gives the exact identity

$$ \pi(T)x_i=\epsilon_i\pi((g-1)q_i)\pi(w_i)u. $$

Telescope the intrinsic word to get $\|(\pi(w_i)-I)u\|\le O(1+r) C e^{O(s(1+r))} e(u)$. Apply $\pi(T^{-1})$ to the mean of the last identity, bounding its norm by $C e^{O(s(1+r))}$. Average the bound over signs. The main term uses only

$$ \mathbb E\big\|2^{-r}\sum_i\epsilon_i x_i\big\|^2=2^{-2r}\sum_i\|x_i\|^2; $$

errors use triangle inequality without any $2^r$ penalty. In the fixed case directly telescope $x_i=\pi(q_i)(\pi(w_i)-I)u$. No unitarity of sign operators was used.

## Quantitative precursor

It suffices that there exist **fixed** $s_0>0$, $A_0\ge0$ finite such that, for every $C\ge1$, for arbitrarily large real $k$ one can choose a finite probability $M=M_{C,k}$ on $G$ satisfying, uniformly for $\|\pi(h)\|\le C e^{s_0|h|_P}$,

$$ \|\pi(M)\|\le e^{A_0 k},\qquad e(\pi(M)v)\le e^{-k}\|v\|.\tag{2} $$

No support radius is needed; in particular a linearly supported local average with exponential decay in the radius suffices. A bounded operator norm depending on $C$ and arbitrary convergence to zero also suffices. Any fixed polynomial blowup in inverse local error is allowed, with its degree independent of $C$; multiplicative constants depending on $C$ can be absorbed by a small enlargement of the degree. Only estimates on **linear** representations are needed.

Choose $L$ with $L(\log 2)/2>A_0+1$, $r=\lceil Lk\rceil$, then fix $0<s_1\le\min(1,s_0)$ with $ds_1 L<1/2$. Equation (1) gives for $W=Q_r M$ that $E(\pi(W)v)\le o_C(1)\|v\|$ at slope $s_1$. This is not yet a relative estimate. Set $s_*=s_1/2$. For a representation at slope $s_*$ and any $v$ with $E(v)>0$, lift to the Hilbert sum with a scalar line via

$$ \widetilde\pi(h)=\begin{pmatrix}\pi(h)&(\pi(h)v-v)/E(v)\\0&1\end{pmatrix}. $$

Its growth is at most $C_1 e^{s_1|h|_P}$ for $C_1=1+C(1+1/(s_1-s_*))$ by telescoping. Choose $W$ for $C_1$ with absolute bound $1/2$ and apply it to $(0,1)$ in this lift. Mass one gives $E(\pi(W)v)\le E(v)/2$ in the original representation, trivially also if $E(v)=0$.

For clarity, the same $W$ need not be symmetric. By finite support, $\|(\pi(W)-I)v\|\le B_C E(v)$ for all representations in the class. Hence $\pi(W)^j$ converges uniformly in norm to a projection $P_\pi$ onto invariant vectors. The contragredient class is the same. Its invariant functionals separate invariant vectors: given a functional nonzero on such a vector, apply the contragredient limit, which preserves its value there. All invariant functionals are unchanged by $P_\pi$ and by $\pi(g)$, proving $P_\pi\pi(g)=P_\pi$. Consequently $P_{\pi^\vee}^*=P_\pi$ (both are two-sided invariant mass-one limits). Symmetrizing the powers by averaging with their reversals gives symmetric probability approximants, defining the central Kazhdan projection in this completion. Taking integer $C\to\infty$ and errors tending to zero diagonally gives one sequence: projections on overlaps agree by two-sided invariance and the mass-one limits. This is the required uniform slope, conditional on (2).

## Limitations

* Separate approximate oddness under $\tau_i$ is not orthogonality in a distorted representation, and a random product of $2^r$ short individual swaps need not be short. Walsh products and their **single** intrinsic comparisons handle both issues. Pairwise independence alone does not provide all exclusive sign-pattern projections: e.g. the product of signs at four distinct addresses summing to zero is always one.
* Pulling the chart argument back to the local stage would require simultaneous control on the complementary copies. The local smoother in `attack-local.md` uses positivity of an involution average and Hilbert adjoints equal to inverses. Neither is available here. Even unitarizing the short Walsh subgroup does not unitarize the noncommuting local generators. The fixed-prefactor ultralimit in `strong-check.md` supplies no uniform $s_0$ in (2).
