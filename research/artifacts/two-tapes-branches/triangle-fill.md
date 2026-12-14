# Triangle filling: shared vertex spaces, coordinate covers and a median obstruction

Partial. I checked `quiver-loss.md` and get the same inequalities. In particular the two sums over nonidentity elements there have coefficients $-(n+1)/2$ and $n-1/2$ on $F$, respectively; the split compression bounds the rank of *any* scalar combination by $k$. In the lower bound from the universal test the repeated scalar grid gives the additional factor $1/4$ as stated. For the filling equivalence one must choose the anchors separately **only after** the two cocycles have been obtained, and normalize projective phases before telescoping as in the note. I found no gap. Below $a(A_{ij})\le r$, $b(C_{ijk})\le s$, $C=\delta A$, with the skewness and equivariance in that note. Arrays use simultaneous right substitution on $x,y$ and left multiplication on labels. Write $A_{ij}(x,*)$ for the whole horizontal row.

## A shared-vertex criterion (including the difference lines)

Suppose in each row $x$ there is a common space $U$ of dimension $u$, and in the quotient by $U$ there are spaces $F_i$ of dimension at most $f$ and $E_{ij}=E_{ji}$ of dimension at most $e$. Assume

* $A_{ij}(x,*)$ has image modulo $U$ in $F_i+F_j+E_{ij}$;
* on each triangle of distinct labels its three vertex spaces and three edge spaces sum directly.

Use equivariant spaces and splittings: one may simply choose everything at $x=1$ and transport, as the row action is free. For $n\ge3$ there is an equivariant filling with
$$a(H_{ij})\le u+2f+e,\qquad b(H_{ij})\le 4s.$$

First project into $U$ using a common row projection. Fill this part by the projected $C_{ij,y^{-1}}(x,y)$; the column anchor costs $s$ vertically and the fixed output space costs $u$ horizontally. On the remaining complement decompose the projected $A_{ij}$ as
$$R_{ij}-R_{ji}+Z_{ij},\qquad \operatorname{im}R_{ij}\subset F_i,\quad \operatorname{im}Z_{ij}\subset E_{ij}.$$
The triangle projections of $C_{ijk}$ onto $E_{ij}$ and $F_i$ recover $Z_{ij}$ and $R_{ij}-R_{ik}$. These are rowwise postcompositions, so both have vertical width at most $s$ for fixed distinct labels. Choose $k_i=i t$ with any fixed $t\ne 1$. Use
$$H^*_{ij}=Z_{ij}+(R_{ij}-R_{i k_i})-(R_{ji}-R_{j k_j}).$$
A parenthesis with repeated neighbors is just zero. This subtracts a vertex coboundary and costs at most $3s$ vertically. Add back the first filling. For $n\le2$ all triangles vanish. In particular arbitrary coefficients along $e_i-e_j$ work by taking $F_i=\langle e_i\rangle$, $E_{ij}=0$; one need not project onto the dependent edge lines. No tetrahedron independence is required. Transposition gives the other orientation.

## Sparse dependencies need not be excluded everywhere

If for each $x,i,j$ with $i\ne j$ at least a fraction $p>0$ of all $k$ have
$$\operatorname{im} A_{ij}(x,*)\ \cap\ (\operatorname{im} A_{jk}(x,*)+\operatorname{im} A_{ki}(x,*))=0,$$
then $H=A$ already has $b(H_{ij})\le s/p$. At fixed $i,j,y$, choose a basis of the vertical row space from individual rows, tagged by $x$. Every good $k$ for that $x$ recovers those rows inside the row span of the vertical $C_{ijk}$ by projection. Count basis vectors and average. This also works coordinate by coordinate when different scalar output rows have different sets of witnesses: all that is needed is membership in the vertical row span for a $p$ fraction of witnesses per chosen basis row. No union bound over $x$ is involved.

## Coordinate covers: logarithmic in general, constant for bounded overlap

Suppose the image of every $A_{ij}(x,*)$ is covered by at most $r$ basis coordinates in a common basis for each $x$ (transport from row 1). This is a genuine extra hypothesis; the rank bound alone does not give it. For a coordinate in row $x$ draw the undirected graph of edges whose array uses that coordinate. Call a label heavy there if its degree exceeds $n/4$. In each row each label is heavy on at most $4r$ coordinates by counting incidences. Call a coordinate common if more than half of all labels are heavy there. There are at most $8r$ common coordinates per row. Fill their component by the column anchor as above, costing $s$ vertically. On the remaining coordinates:

1. For each column take a list $k=y^{-1}t_1,\ldots,y^{-1}t_d$. At each coordinate choose the first list entry $k$ that is light there. Set $P_i(x,y)=A_{ik}(x,y)$ on that coordinate if $i$ is heavy and the list succeeded, and zero otherwise. Use $H^*_{ij}=A_{ij}-P_i+P_j$ on these noncommon coordinates. Its horizontal cost is at most $9r$ as the heavy supports are independent of $y$.
2. For each pair of light endpoints, the corresponding scalar output rows of $A_{ij}$ taken over **all** such coordinates have vertical rank at most $2s$: for at least half the $k$ neither incident edge is present there, so the previous counting argument applies. This includes any subset of these rows; allow $A_{ii}=0$.
3. For fixed $i,j,y$ partition the nonfailed rows according to the list position selected. With $k$ selected, a row of $H^*$ is the corresponding row of $C_{ijk}$ plus at most two signed rows of $A_{ik},A_{jk}$ where the respective endpoint is light. Thus each list position costs at most $5s$ vertically by step 2. If $i=k$ or $j=k$ the identity still holds.
4. For a fixed column, the expected number of failed noncommon coordinates across all $x$ that are heavy for at least one label is at most $4n^2r\,2^{-d}$ for independent uniform $t_l$. The count is identical for every column by equivariance. Choose $d=\lceil\log_2(4n^2)\rceil$ and a list with at most $r$ failures. These scalar rows cost at most $r$ in rank. Coordinates with no heavy labels never fail.

Hence $a(H)\le17r$, $b(H)\le(5d+1)s+r$. If every noncommon coordinate has at most $q$ heavy labels, use any $q+1$ distinct entries (or all labels if fewer), with no failures, for a constant bound when $q$ is bounded. Also a constant list suffices if every noncommon coordinate has at most $n^{1-\eta}$ heavy labels for fixed $\eta>0$, by replacing $2^{-d}$ with $n^{-\eta d}$. I do not see how to eliminate the logarithm for arbitrary covers: the rank of a few surviving rows can still exhaust the whole rank bound at each list position.

## Taking medians of anchored fillings can destroy the triangle identity

Even strict majorities for three edges need not fit together. Use six labels $1,\ldots,6$ and scalar skew edge data $a_{12}=1,a_{23}=a_{31}=0$. For $k=4,5,6$ prescribe $(c_{12k},c_{23k},c_{31k})$ to be respectively the three standard basis vectors, where $c=\delta a$. Set $a_{1k}=0$, $a_{2k}=c_{12k}-1$, $a_{3k}=a_{2k}+c_{23k}$; other unassigned edges are zero. For each of the three oriented edges of $123$, four of the six anchored fillings $c_{ijk}$ vanish (two repeated labels and two outside labels), yet $c_{123}=1$. Their graph medians are uniquely horizontal, by strict majority and the distance triangle inequality. They therefore do not fill $c$.

To make this into equivariant arrays identify labels with $C_6$ and set $A_{ij}(x,y)=1_{x=y}a_{xi,xj}$; the same failure occurs at the identity row. Even the largest subspace median of the graphs of the **whole diagonal arrays per edge** splits into coordinates by simultaneous independent scalings of the two copies at each coordinate. On split spaces the objectives add. Tensoring the scalar example with a single channel and padding by exact zeros makes normalized costs small. One can even take $B=-A$ on a trivial kernel (using a positive defect upper bound); this is a failure of this procedure, not a lower bound for repair or a claim about a particular telescoping convention. Taking a median of the entire cochain subject to all affine constraints would require a separate argument. In particular, a single large stack may pay once per edge on one side, and a subspace median need not preserve an affine sum of graph maps.

The shared-space lemma handles some correlated supports exactly, but I have no reduction of general low-dimensional edge spaces to those hypotheses or a uniform equivariant median construction.

**Small optimization of the coordinate bound.** For an integer $d\ge2$ call a coordinate common if more than $n/d$ labels are heavy. There are now at most $4dr$ common coordinates per row, while the failure estimate for a list of length $d$ becomes $4n^2r/d^d$. Taking the least $d$ with $d^d\ge 4n^2$ gives $a(H)\le(4d+9)r$, $b(H)\le(5d+1)s+r$, hence simultaneous loss $O(\log n/\log\log n)$ asymptotically. This still does not give an absolute bound.
