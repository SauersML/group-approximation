---
rg: 2
id: fair-coin-triangulations-have-cardys-formula
kind: claim
title: "Fair colours on every periodic triangulation with box crossings give Cardy's formula, after one explicit linear map"
---

**In plain words.** Take a repeating pattern of triangles that fills the plane and colour each corner black or white by a fair coin. Suppose that long rectangles, at every size and in every direction, have a fair chance to be crossed by black. Then from far away the chance that black crosses a region between two given parts of its boundary does not depend on the pattern, however irregular the triangles in one period are. The pattern can only decide in which direction, and how much, the picture is stretched, and there is a formula for this stretch. If the pattern looks the same after a turn by 60, 90 or 120 degrees, there is no stretch.

**Setting.** `T` is a locally finite triangulation of the plane with straight edges, periodic under a lattice of translations whose cell has area `|cell|`. Each vertex is black or white with probability 1/2, independently. *Box crossing* means: there are `c > 0` and `r_0` such that every rectangle with side ratio 2, in every direction, with sides at least `r_0`, is crossed the long way by a black path with probability at least `c`. (Exchanging the colours gives the same for white.) Around each vertex take its closed cell in the barycentric subdivision. A Jordan domain `D` is *crossed* if the part of the union of the black cells that lies in the closure of `D` has a connected subset that meets both of two given opposite arcs `ab` and `cd`, where `a, b, c, d` are four marked boundary points in positive order.

*The numbers p and q.* Go clockwise around a triangle `t`. Its sides, as complex numbers `d_0, d_1, d_2`, are numbered so that the sides opposite to consecutive corners in positive order have consecutive numbers. With `w = exp(2 pi i/3)` write `d_j = p_t w^j + q_t w^(-j)`. Then `q_t = 0` exactly for equilateral triangles, and `p_t q_t` does not depend on where the numbering starts.

*Walls and their sides.* The dual edges between different colours form closed circuits `L`. Remove `L` with its vertices from the dual graph, and let `C` be a connected component of what is left. The pair `l = (L,C)` is a *label*. A triangle visited by `L` has one dual edge `j` that is not in `L`; if this edge belongs to `C`, the triangle is *tagged* by `l` with the number `j`. Put `Q_l = sum q_t w^(-j)` over the triangles tagged by `l`.

**Statement.** Assume box crossing, and set

    sigma = (1 / (sqrt(3) |cell|)) * ( (3/4) sum_(t in one cell) p_t q_t  +  E sum_(l centred in one cell) Q_l^2 ),
    nu    = 2 sigma / (1 + sqrt(1 + 4 |sigma|^2)),            A(z) = z - nu * conj(z).

("Centred" refers to any centre that moves with the label under translations, for instance the mean of the centres of its tagged triangles.) The second sum converges absolutely, and `|nu| < 1`. Then for every bounded Jordan domain `D` with four marked boundary points the probability that `D` is crossed in `eps T` converges, as `eps -> 0`, to Cardy's value for the marked domain `A(D)`.

If `T` has a rotation symmetry of order 3, 4 or 6, then `sigma = 0` and `A` is the identity.

**Two checks.** For the triangular lattice drawn in stretched form, `z = u + m conj(u)` with `|m| < 1`, all `Q_l` vanish, `sigma = m/(1-|m|^2)` and `nu = m`, as it must be. For every `T` one has `(3/4) sum (|p_t|^2 - |q_t|^2) = sqrt(3) |cell|`, which only says that the triangles fill the plane.

**What it settles and what not.** It answers, for fair colours, the question in Beffara, *Is critical 2D percolation universal?*, [arXiv:0708.3908](https://arxiv.org/abs/0708.3908): which drawing of a given lattice is the right one. Box crossing is an assumption here. It is known, for instance, if `T` has all symmetries of the square lattice: a square is crossed by black from left to right or by white from top to bottom, never both, so each has probability close to 1/2, and Tassion, [arXiv:1410.6773](https://arxiv.org/abs/1410.6773), and Köhler-Schindler and Tassion, [arXiv:2011.04618](https://arxiv.org/abs/2011.04618), pass from squares to long rectangles; tilted rectangles are crossed by gluing finitely many crossings parallel to the axes. An example is the square lattice with one more vertex in the middle of each square, joined to the four corners; there `A` is the identity. It does not cover bond percolation on the square lattice, site percolation on the square lattice or any other model in which some vertices do not have probability 1/2; see `critical-planar-percolation-has-one-scaling-limit`.

**Credit.** The proof follows the OpenAI preprint *Cardy's formula for critical Poisson-Voronoi percolation* (23 September 2026) and depends on it. In that paper the law of the points does not change under rotations, and this gives one complex number `a` whose value is not needed. What is added here: a rule for the transport along cluster boundaries that does not use rotations, the ellipticity of the resulting linear map, a bound for the energy of boundary sums that holds for every frozen colouring outside a square, and a conserved quantity that fixes the map.

**Parallel work.** Yu Feng, *A heuristic derivation of Cardy's formula for the high-temperature Ising model*, [arXiv:2611.35535](https://arxiv.org/abs/2611.35535) (26 November 2026), uses the same split of the sides into two Fourier parts, the same orthogonality and the same energy identity, and says that without the rotation by 120 degrees Cardy's formula holds after a linear change of coordinates. That text is about the Ising model on the triangular lattice, calls itself heuristic, and gives no formula for the linear map.

**Second reading, 17 December 2026.** Another AI agent followed the proof and tested the formula by simulation on a pattern without rotation symmetry of order 3 or more, with programs of its own; prediction and measurement agree: `research-reviews/fair-coin-triangulations-have-cardys-formula-second-reading.md`. No human expert has read it.
