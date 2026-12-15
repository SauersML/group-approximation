# Output trimming: a persistent staircase and a one-edge transfer

**Negative for arbitrary preliminary trimming**, even for coordinate pencils with identity. A stronger positive one-edge transfer below avoids the reader-size blow-up of the output cut. I do not have a contradiction for the full two-diagram hypotheses.

## No preliminary trim can stabilize the prices

Let $d=2^{3n}$, take disjoint output coordinate sets $Y_k$ of size $d/2^k$ for $1\le k\le n$, and partition $Y_k$ into groups of size $2^k$. Assign each input column to one group at each level, evenly ($4^k$ columns per group). Allow all assigned entries as independent variables, and add the scalar identity to obtain $L$. Write $A_C$ for the input principal flag of $f_{L,C}$ as in `packing-audit.md`.

For **any** output dual $C$ of codimension $h=o(d)$, choose $k\to\infty$, $k\le n$, with $2^k h=o(d)$. For each level-$k$ group $Y$ the projected dimension of $C$ onto $Y^*$ is $r_Y$. Since the groups are disjoint, $\sum_Y(2^k-r_Y)\le h$. Thus all but $2^{k+1}h=o(d)$ input columns have $r_Y\ge 2^{k-1}$ at this level. For any $T$, take distinct last pivots of a basis of $T$; each pivot column earns $r_Y$ independent evaluation functionals by its own free variables and triangularity. In particular
$$f_{L,C}(T)\ge 2^{k-1}(\dim T-2^{k+1}h).$$
Applying this to $A_C(2^{k-2})$ shows its dimension is $o(d)$.

Put $j=\lfloor k/3\rfloor$ and intersect $C$ with the annihilator of all $Y_l$ for $l>j$, obtaining $C'$ of codimension at most $h+d2^{-j}=o(d)$. Then $f_{L,C'}(V)\le1+d2^{j+1}$. Since this is the total price, all but $o(d)$ coordinates have price at most $2^{2j}$ after the second cut. Thus in **any** coupling including the intrinsic one, a factor tending to infinity is lost on $1-o(1)$ mass. The same further cut works for any fixed finite list of preliminary trims by taking $h$ their maximum. Its cost can be bounded by a function tending to zero of the initial codimension fraction plus $1/d$.

This also defeats *any* intermediate flags with the two bounds of `packing-audit.md` on the preliminarily trimmed pencil: the upper threshold bound forces high prices on almost all coordinates by the first estimate, whereas the lower bound after the second cut, even with a refined flag and $o(d)$ exceptional dimensions, forces low prices on almost all coordinates by testing the entire good subspace. Arbitrary preliminary input losses $o(d)$ do not change the estimates. A unital algebra variant uses two equal halves, with this pattern (without identity) in the upper-right corner only, plus scalar identity on the whole space. The same argument gives collapse on at least $1/2-o(1)$ mass: the pivot lower bound now discounts also the first half. The radical squares to zero. Neither construction asserts any reader hypotheses.

## Cost-preserving adversarial transfer

Under (3) of `packing-audit.md`, for **any** target dual cut $B$ of codimension $h=o(d)$ there is a source dual cut $A$ of codimension $\le h+o(d)$ with
$$ b(S F_{L,A}, F_{M,B})\le \Pr_V(\dim\pi<R)+2\sqrt{S/R}+o(1),$$
for fixed $S,R>1$, writing $F$ for principal flags and assuming both families contain near-identities. Importantly, the additive error in codimension depends only on the original approximation errors and reader, **not** on $h$. No intersection of the reader translates of $B$ is needed.

Use the same $P,D_0,W$ and invariant agreement and inclusion output dual $C_0$ as in that note (take translates before considering $B$). Put $C=C_0\cap B$ and take the principal flag $G$ on $W$ for $f_{D_0,C}$. It is still invariant: only right stability of $D_0$ is needed. In the reader decomposition $V^*=\bigoplus_\pi E_\pi^*\otimes U_\pi^*$ order all separate rows $(\pi,a)$ of the $E_\pi^*$ factors. Take $C_{\pi a}\le U_\pi^*$ to be the last-pivot spaces of $C$ in these rows (project the prefix intersection onto the final row). Put $A=\bigoplus_{\pi,a} e_{\pi a}^*\otimes C_{\pi a}$. It has dimension $\dim C$ and is contained in $C_0$ since that space is invariant. For invariant $T=\bigoplus E_\pi\otimes T_\pi\le W$,
$$f_{D_0,C}(T)\ge \sum_{\pi,a}(\dim E_\pi) f_{L_\pi,C_{\pi a}}(T_\pi)\ge R f_{L,A}(T).$$
Indeed $D_0$ has independent variables in all matrix positions with entries in $L_\pi$, the projected multiplicity pencil of $P(L)$. Pair lifts of a pivot row with each individual input copy in $T$; the leading output row furnishes the indicated independent evaluations across all input copies, with earlier rows harmless. For the last inequality $L$ agrees with $P(L)$ on $W\times A$ and the restriction dimension of a correlated tuple is bounded by the sum. Reciprocal summation as in the audit now compares $S F_{L,A}$ with $\sqrt{S/R}\,G$ and $G$ with $\sqrt{R/S}\, F_{M,B}$, losing $\sqrt{S/R}$ each time; zero layers cost $o(d)$ by near-identity and the preceding bound. This proves the claim.

If several source charts share the same world reader and are tested against one world cut, the *same* row degeneration works for all, taking a common invariant agreement/inclusion corner before cutting. But pulling this choice back to the base frame gives different cuts, and intersecting them costs a multiplicative chart factor. This is not yet the simultaneous choice needed for packing.
