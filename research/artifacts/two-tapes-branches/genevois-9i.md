# Two yes/no questions on one line

[Median Geometry and Applications](https://doi.org/10.4171/OWR/2026/8), Oberwolfach Report 8/2026, p. 532, Problem 9, Fixed-point properties, Genevois, Question i ([PDF](https://ems.press/content/serial-article-files/53603#page=46), SHA256 d74635e06993557b5dfcde6e49425a8a5686875443475acadea4aa60f1fad24f):

> Does 2V admit an action with unbounded orbits on some median graph? Does it satisfy Kazhdan’s property (T)?

Proposed answers, in that order: **no; yes**. The second is exactly [Sauer–Schesler Question 1.3](https://arxiv.org/abs/2610.09524v2), not a separate rigidity theorem. See [the proposed argument](kazhdan-angle.md), [its chart checks](test-T.md) and the shorter [sign-splitting estimate](tiny-geometry.md), which works without word errors in an actual unitary representation. This is a research argument, not an assertion of outside acceptance. Problem 9(ii) concerns other groups and is not answered here.

**Why one implies the other.** A median graph is a connected graph in which any three vertices have a unique vertex on shortest paths between all three pairs. Use the standard median-graph wall theorem (equivalently the partial-cube embedding of median graphs; see Bandelt and Chepoi, *Metric graph theory and geometry: a survey*, 2008). An edge $uv$ splits the vertices into those nearer $u$ and those nearer $v$. Count coincident unordered cuts only once. The number separating $x$ and $y$ equals graph distance: in a hypercube embedding each edge changes just its own coordinate, and isometry forces a shortest path to change each differing coordinate exactly once. Automorphisms preserve these cuts, possibly reversing sides.

Here is the Hilbert encoding without making a choice of side. Take both halfspaces of every cut as coordinates. Write $f_x$ for their membership indicators at $x$, divided by $\sqrt 2$. While $f_x$ need not be square summable, $f_x-f_y$ has finite support and squared norm $d(x,y)$. For a base vertex $o$ put $b(g)=f_{go}-f_o$. Permuting halfspaces defines a unitary action $\pi$ and $b(gh)=b(g)+\pi(g)b(h)$. Thus $v\mapsto\pi(g)v+b(g)$ is an affine isometric action. By the Hilbert fixed point characterization of (T), a fixed vector $w$ exists; hence $d(o,go)=\|w-\pi(g)w\|^2\le4\|w\|^2$. No local finiteness, dimension bound, vertex stabilizer or properness hypothesis is needed. Bounded orbits need not mean a fixed vertex.

This consequence uses the separate exact-representation theorem. There is **no** dependency from the three direct approximation obstructions back to it.
