# Rank capacity and reader iteration: audit

**Verdict.** Retain the linear sandwich and permutation coupling. The iteration is conditional on two actual linear pencils and quantitative reader data. The nonlinear minimum-fiber formula is false even for smooth varieties. Scope: Sections 1 and 3 of `twotape_rank_capacity.md`, not its proposed cut-tower converse.

## Capacity

Both linear capacities equal $\operatorname{codim}_L L_{\le r}$: a complementary-dimensional generic linear space avoids the projectivized cone, whereas through any point of a dense open piece of a larger witness its closure intersects the translated top cone component in positive local dimension. Finite-ball perturbation passes for constructible sets: take a dominant incidence component, a generically finite multisection and shrink to its quasi-finite locus. The triangle inequality gives finite fibers over the target and finite target balls.

**Counterexample to 1.1(2).** Use the smooth locally closed surface
$$X(t,z)=\operatorname{diag}\left(\begin{pmatrix}z&tz\\1/z&-t/z\end{pmatrix},t^2 I_2\right),\quad z\in\mathbb C^*,\quad t\in\mathbb C^*\setminus\{-1\}.$$
The parameters are recovered regularly. For radius one, neighbors $(t,z),(s,w)$ require $s=\pm t$ by the last block. The first difference has determinant $(t+s)(z/w+w/z-2)$. Thus the ball consists of the point itself and the entire opposite fiber $s=-t$ when present. At $t=1$ its dimension is zero. Yet every full-dimensional constructible family contains a dense open meeting both fibers in dense opens for general $t$. Finite-ball capacity is exactly one (take a single fiber), not two. Global fiber dimension is not upper semicontinuous for this nonproper projection.

**Repair:** in the maximum over irreducible locally closed $Z$, replace minimum by **generic** ball dimension $m$. On a dense open of centers with this dimension the incidence restricted to that open on both sides has dimension at most $\dim Z+m$. Generic affine slicing of codimension $m$ costs $2m$ on distinct pairs, so centers with positive-dimensional fibers are constructible of dimension strictly below slice dimension; remove their closure. Conversely take a top locally closed piece of a witness. This suffices for the lower tangent bound in 1.4. The smooth local upper bound survives by local intersection dimension.

Table 2(b): $d-1$ at $r=l=1$ concerns the bare rank-one cone, not its scalar thickening. For $d\ge4$ the latter has capacity $d$: adjoin a free scalar to the given witness (different scalars give rank at least $d-2$); within each scalar fiber projection to the image line has finite fibers off zero. The scalar coordinate need only be constructible.

## Sharp linear sandwich

The tangent at a smooth maximal-rank point of a top low-rank component vanishes on its kernel by image-annihilator corner. Conversely the kernel of restriction to a corner of total loss $r$ has ranks at most $r$. This proves $\mu_{r,r}\le\kappa_r\le\widetilde\mu_r\le\mu_{\lfloor r/2\rfloor,\lfloor r/2\rfloor}$.

Fill the omitted bordered strata: for off-diagonal ranks $x,y$ with $s=x+y\le r$, the residual $(r-x)\times(r-y)$ block must have rank $\le r-s$, costing $xy$. Total codimension is $2r(d-r)-ds+s^2-xy$, minimized at $s=r$ with balanced $x,y$ since $d>2r$. For arbitrary corner losses $k+c=r$ the projected border has output and input strip dimensions at least $r-c,r-k$, yielding at least $r(d-r)+(r-k)(r-c)$ variables, achieved by aligned cuts. Both first inequalities are strict for $r\ge2$, not $r=1$. The border contains rank $2r$ while $\mu_{r,r}=0$, proving sharpness of the factor two.

## Reader and iteration

Independent matrix units in $D_0=\mathbb C[H]P(L)$ justify the double-pivot estimate: use global prefix positions and isolate a maximal sum of positions. Use matching input and dual bases. Uniformly permuting the output pivot spaces preserves both budgets and charges each pair with probability $1/a_\pi$. This proves (3.4); sharpness even for total budget follows from $I_a\otimes I_n$ spanning the scalar pencil at total loss $an-1$: source minimum one, target at most $a$ by keeping a single pure input line. Independent repeated slices instead give expected charge $1/a_\pi^2$ and the stated Markov estimates (3.1) and (3.2), treating zero expectations deterministically.

For (3.5) **intersect before pivoting**: start with optimal target cuts, intersect with the common invariant agreement and inclusion corner, compare to $D_0$, then pivot and permute. Both resulting cuts remain in the corner because it is isotypically split with identical multiplicity cuts on all copies. Agreement now transfers to $L$. Alternatively no invariant corner is needed at cost $e_1+e_2$ per side: incidence differentiation as in `packing-audit.md` gives $\mu_{k+e,c+e}(A)\le\mu_{k,c}(B)$ for directed rank distance $e$ between linear pencils; apply on either side of (3.4) after restriction to $T$.

Passing to $V$ charges only the input an extra $\delta d$. With the same two base pencils up to invertible transports, each step costs at most $(\delta+u)d$ per budget. For $R>1$ and $K=\lfloor1/[3(\delta+u)]\rfloor$, a rank $\ge0.9d$ element forces $1\le\mu_{d/3,d/3}\le d^2 R^{-K}$, giving (3.6); zero loss permits arbitrary depth and is impossible. The polylog corollary needs actual low-type mass and post-transfer losses controlled **along the growing reader sequence** $m\asymp\log\log d$ with sufficiently large constant. Fixed-reader convergence, raw errors before reader-dependent losses, and unrestricted good relations do not supply these hypotheses. Unlike `trim-review.md` this requires no three-chart packing, but fixed regular readers retain a positive small-type fraction.
