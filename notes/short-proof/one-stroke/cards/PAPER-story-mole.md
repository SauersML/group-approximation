# The single paper, sections 1 to 5, read by a 13-year-old (story-mole)
Read: story-quill/gem.tex of 1:24 (sections 1 to 4) and lead/twice-as-many.tex of 1:22 (as section 5). I had seen most of it before, so I marked where I would stop without that.
Nothing is changed in those files. The same pairs, for a script: story-mole/quill_edits.py. Every old text occurs exactly once in the versions above. Not compiled.

**What I can retell:** the hotel, "without errors" (with 1d), and all of "twice as many". **Where I am lost whatever one does:** the proof in section 3. It needs a sign "you may jump", not better words.

**Length, honestly:** the lead asked for the same length or shorter. Group A costs +68 characters in all. Group B costs +528, the staircase +245. If there is room for A only, take A only.


## A. Take these first (+68 characters)

**1c** (gem.tex, -15) *Less, so more? I had to read this three times.*
- old: `We ask for less, so the following theorem says more.`
- new: `Even our weaker demand cannot be met:`

**1d** (gem.tex, +40) *homomorphism, C(B), C(tAt^-1): three new things in two lines, and this is the heart. Told with two kinds of matrices I can follow it.*
- old: `What a group $A\subset G$ does in the whole hotel, it can also do in room $1$ alone, and some $t\in G$ carries the one to the other. So $tAt^{-1}\subset A$. A light switch $x\in G$ in room $0$ is not noticed in room $1$. So $x$ commutes with $tAt^{-1}$. Now let $\varphi$ be a homomorphism from $G$ to the invertible $d\times d$ matrices, over any field, and for $B\subset G$ let $C(B)$ be the space of all matrices that commute with $\varphi(B)$. Then $C(A)\subset C(tAt^{-1})=\varphi(t)\,C(A)\,\varphi(t)^{-1}$. \emph{As the dimension is finite, the two are equal.} So $\varphi(x)$ commutes with $\varphi(A)$.`
- new: `What a group $A\subset G$ does in the whole hotel, it can also do in room $1$ alone, and some $t\in G$ carries the one to the other. So $tAt^{-1}\subset A$. Now let $\varphi$ be a homomorphism from $G$ to the invertible $d\times d$ matrices, over any field. The matrices that commute with $\varphi(A)$ form a space. Those that commute with $\varphi(tAt^{-1})$ form a space that contains it, and $\varphi(t)$ carries the first onto the second. \emph{As the dimension is finite, the two are equal.} A light switch $x\in G$ in room $0$ is not noticed in room $1$. So $\varphi(x)$ is in the second space, hence in the first: it commutes with $\varphi(A)$.`

**2a** (gem.tex, +18) *The most important sentence of the hotel is missing: every room looks like the whole hotel.*
- old: `So the rooms $k\in\ZZ$ together are $T$, and \emph{room $*$ is as large as all of them together}.`
- new: `Cross out the $k$ or $*$: \emph{every room looks like the whole hotel}, that is, like all rooms $k\in\ZZ$ together.`

**2b** (gem.tex, -19) *Who carries what where? As a walk I see it.*
- old: `As $\sigma$ carries $b$ into room $*$, and $p_k$ carries it from there into room $k$, we have $b_k=p_k\,\sigma b\sigma\,p_k$.`
- new: `Carry room $k$ to room $*$, spread it over the hotel, do $b$, and go back: $b_k=p_k\,\sigma b\sigma\,p_k$.`

**2c** (gem.tex, -12) *bijection*
- old: `Choose a bijection $\beta$ from the pairs of integers $k,l\ge0$ to the negative integers, and let`
- new: `Number the pairs of integers $k,l\ge0$ by the negative integers $\beta(k,l)$, and let`

**2d** (gem.tex, +13) *I know this one, but only if somebody says it.*
- old: `The program $e=f'f$ carries room $k$ to room $k+1$.`
- new: `Two mirrors make a step: $e=f'f$ carries room $k$ to room $k+1$.`

**3a** (gem.tex, -12) *Average of the diagonal of a product. A plain sum of products is easier, and it is the same number.*
- old: `let $\ip{u,v}$ be the average of the diagonal entries of $u^*v$.`
- new: `let $\ip{u,v}=\frac1d\sum\overline{u_{ab}}\,v_{ab}$.`

**3d** (gem.tex, +10) *self-adjoint with square 1, so ... : the reason is much simpler.*
- old: `If $g^2=1$, then $X\mapsto gX$ is self-adjoint with square $1$. So $g$ turns $gX-X$ into its negative, and $\frac12(1+g)$ and $\frac12(1-g)$ are projections.`
- new: `If $g^2=1$, then $g$ swaps $X$ and $gX$. So it turns $gX-X$ into its negative. And $X\mapsto gX$ is self-adjoint, so $\frac12(1+g)$ and $\frac12(1-g)$ are projections.`

**4a** (gem.tex, +20) *What s disturbs in these rooms is perpendicular: perpendicular to what?*
- old: `If each of $n$ rooms forgets what the others do, then what $s$ disturbs in these rooms is perpendicular, and the \emph{single} move $s_+$ feels all of it. By Pythagoras, its one disturbance pays for all $n$.`
- new: `Let $s$ push a list in room $i$ alone. If each room forgets what the others do, these $n$ pushes are perpendicular to each other, and the \emph{single} move $s_+$ contains them all. By Pythagoras, its one push pays for all $n$.`

**5a** (twice-as-many.tex, +9) *orthonormal basis*
- old: `Take for $r$ the $d^2$ vectors of an orthonormal basis and add up:`
- new: `Take for $r$ in turn $d^2$ perpendicular matrices of length $1$ and add up:`

**5c** (twice-as-many.tex, +16) *The first quiet thing. In words I can retell it.*
- old: `The matrix $1$ alone is a fair and quiet list, as $\hat g1\hat g^{-1}=1$.`
- new: `The matrix $1$ alone is a fair and quiet list: go back, do nothing, go there, is nothing.`

## B. If there is room (+528 characters)

**5d** (twice-as-many.tex, +111) *Why do we need such a room at all? And why is there one?*
- old: `Let $n=4K$ in Lemma \ref{free}, and divide $Z$ by its length to apply it. In one of the $n$ rooms, $Y=\Lambda_iZ$ satisfies`
- new: `As a product of elements of $S$, $s_i$ is long, so it might disturb $Z$ much more than $S$ does. But apply Lemma \ref{free} to $Z/\abs Z$, with $n=4K$: $4K$ rooms share at most $K\epsilon^2$, so in one of them $Y=\Lambda_iZ$ satisfies`

**2e** (gem.tex, +33) *Why is this b_0? The reason is only: twice is nothing.*
- old: `then $b_0=b_+\cdot e\,b_+e^{-1}$ and $b_k=e^k\,b_0\,e^{-k}$ are in $A$.`
- new: `then $b_0=b_+\cdot e\,b_+e^{-1}$ (above room $0$, $b$ runs twice) and $b_k=e^k\,b_0\,e^{-k}$ are in $A$.`

**4c** (gem.tex, +30) *Commutes with Lambda_j, so what? The half sentence after it is missing.*
- old: `turns $b(s_j)$ into its negative and commutes with $\Lambda_j$. So $\ip{y_i,y_j}=\theta$.`
- new: `turns $b(s_j)$ into its negative and commutes with $\Lambda_j$, so it does the same to $y_j$. So $\ip{y_i,y_j}=\theta$.`

**3b** (gem.tex, +149) *From the first eigenvalue to the end of this proof I am lost, and no single sentence helps. Tell me what it is for, and that I may jump.*
- old: `for some kind of dust, then $G$ has a model.
\end{lemma}
\begin{proof}`
- new: `for some kind of dust, then $G$ has a model.
\end{lemma}
\begin{proof}
(As $c^2=1$, $\hat c$ almost keeps some directions and almost reverses the others. We keep only the latter. If you believe this, jump to ``Lists''.)`

**5b** (twice-as-many.tex, +31) *Why do moves and averages keep a list fair?*
- old: `Moves and averages of moves keep a list fair.`
- new: `Moves keep a list fair (move $r$ back instead), and so do averages of moves.`

**5e** (twice-as-many.tex, +43) *The formula is short, but I do not see how r gets the P. (P and P' are their own reverse.)*
- old: `\item \emph{$Y'$ is fair}, as`
- new: `\item \emph{$Y'$ is fair}: we move $r$ instead of $u$, and by Pythagoras`

**3c** (gem.tex, +39) *Full: two sums with stars. The case of numbers tells me what is meant.*
- old: `satisfy $\abs{rX}=\abs r=\abs{Xr}$ for all matrices $r$, and`
- new: `satisfy $\abs{rX}=\abs r=\abs{Xr}$ for all matrices $r$ (for $d=1$: the squares add up to $1$), and`

**1a** (gem.tex, +30) *Dust is a word for nothing until I see one example.*
- old: `What is negligible? We leave this open and call it dust.`
- new: `What is negligible? Say, errors that shrink to $0$. We leave it open and call it dust.`

**1b** (gem.tex, +24) *I do not know unitary.*
- old: `a sequence $\hat g$ of unitary matrices such that`
- new: `a sequence $\hat g$ of unitary matrices (they keep all lengths) such that`

**2f** (gem.tex, +38) *clear, for whom?*
- old: `The other rules are clear.`
- new: `The other rules are clear: moves in different rooms do not meet.`

## C. The staircase, in place of the eigenvalues in "Copies are free" (+245 characters)

**4b** (gem.tex, +272) *The staircase, in place of M^q and an inequality for eigenvalues.*
- old: `Let $M$ be the average of the projections $\frac12(1+g)$, $g\in O_i$, and $\Lambda_i=M^q$. For $g\in O_i$, any list $v$ and $w=\Lambda_iv$
\[ \abs{(1-g)w}^2=4\ip{w,\tfrac12(1-g)w}\le4N\ip{w,(1-M)w}=4N\ip{v,M^{2q}(1-M)v}\le\tfrac{4N}{2q+1}\abs v^2 , \]
as $1-M$ is the average of the projections $\frac12(1-h)$, $h\in O_i$, and $(2q+1)r^{2q}(1-r)\le1$ for $0\le r\le1$.`
- new: `For a list $v$ let $Mv$ be the average of the middles $\frac12(v+gv)$, $g\in O_i$, and let $\Lambda_i=M^q$ with $q$ even. As $\frac12(1+g)$ is a projection, $\abs{Mv}^2\le\ip{v,Mv}\le\abs v^2$. So the numbers $\gamma_k=\ip{v,M^kv}\ge0$ go down like a staircase whose steps never grow: $\gamma_k-2\gamma_{k+1}+\gamma_{k+2}=\ip{(1-M)v,M^k(1-M)v}\ge0$. So step number $2q+1$ is at most $\abs v^2/(2q+1)$. For $g\in O_i$ and $w=\Lambda_iv$ this gives
\[ \abs{(1-g)w}^2=4\ip{w,\tfrac12(1-g)w}\le4N\ip{w,(1-M)w}=4N(\gamma_{2q}-\gamma_{2q+1})\le\tfrac{4N}{2q+1}\abs v^2 , \]
as $1-M$ is the average of the projections $\frac12(1-g')$, $g'\in O_i$.`

**4d** (gem.tex, -27) *goes with 4b: no eigenvalues*
- old: `$\ip{y_i,b(s_+)}=\ip{\Lambda_ib(s_i),b(s_i)}+\theta\ge\abs{y_i}^2+\theta$, as the eigenvalues of $\Lambda_i$ lie in $[0,1]$.`
- new: `$\ip{y_i,b(s_+)}=\ip{M^qb(s_i),b(s_i)}+\theta=\abs{M^{q/2}b(s_i)}^2+\theta\ge\abs{y_i}^2+\theta$.`

About the staircase: it is easier for me, since "a staircase whose steps never grow" is a picture and an inequality for eigenvalues is not. It is not shorter. q must be even. It gives the same bound, so epsilon, q and K stay. Lambda_i is still fixed
before the list is chosen, as "a list that is its own child" needs.

## Letters with two meanings (this stops me more than hard words)
- **b**: a program (section 2), the disturbance b(g) = gX - X (section 4), and the members of a row (section 7). For the second I would write delta(g) and call it the *push* of g. Then 4a, 4c and 4d read alike.
- **e**: the step f'f (section 2) and the nearer eigenvalue (section 3).
- **t**: an address in T (section 2), the move that carries the hotel into room 1 (section 1), and the number of a generation (section 7).
- **w**: any unitary matrix (section 3), Lambda_i v (section 4), and the check z_0 (section 6).
- **h**: the rounded matrix (section 3), a move in O_i and the number of elements of S, both in the proof in section 4. 4b removes the second.
- **theta**: small errors (section 4) and the signs theta_a (section 6).

## Two sentences for the theorem without groups (end of section 5)
`For errors in the worst case no group is needed: the proof uses only finitely many of the rules \eqref{r1}--\eqref{r4}, each a number of times that does not depend on $d$. So there is a $\delta>0$ such that in no dimension $d$ there are ten
unitary matrices, one for each of the ten moves, that satisfy these rules up to $\delta$ with $-1$ in place of $c$.`
Here s_i, s_+, p_i and z_0 stand for the products of the ten moves in Lemma fg, and finitely many rooms are enough. *What is checked:* the same theorem with slightly different ten moves (cards/TINY-story-mole-2.md), read line by line by weak-bamboo: correct.
For the ten moves of this paper I went through the steps once. The square of s_+ s_i follows from the rules: s_i commutes with s_+ s_i, so s_i s_+ s_i = s_+, and s_+ s_i s_+ s_i = s_+ s_+ = 1. Nobody else has read this transfer.
