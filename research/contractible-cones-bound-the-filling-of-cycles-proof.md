---
rg: 2
id: contractible-cones-bound-the-filling-of-cycles-proof
kind: route
title: Prisms over the simplices of a cycle, filled one dimension after the other, all shrink to the same point
target: contractible-cones-bound-the-filling-of-cycles
requires: []
artifacts: []
---
*Spheres.* A k-sphere in a complex Y is a map from a cell structure on S^k to the k-skeleton of Y that sends each open cell homeomorphically to a cell or collapses it into the image of its boundary. Its volume is the number of k-cells that are not collapsed. Its diameter is the largest distance of a vertex from the base point, measured in the 1-skeleton of the sphere itself, where collapsed edges have length 0 and the others length 1. A filling is such a map of a cell structure on the ball whose boundary is the given cell structure on the sphere; volume and diameter are measured in the same way.

*Two complexes.* The spheres of the assumption live in Y, the universal cover of the complex of a finite N-presentation of Γ. The cycles live in X, the universal cover of a simplicial classifying space with finite (N+1)-skeleton. Upward in the dimension j <= N we choose for one simplex c of each orbit a cell structure on c and a map f_c: c -> Y as above that extends the choices on the faces, and translate it by Γ. So the f_c have volume and diameter at most a constant C, and they give a chain map f.

*The cycle.* Let z be a k-cycle in X with integer coefficients and r simplices, counted with multiplicity, 1 <= k <= N. (Counting each simplex once works too.) We treat the connected components of its support separately, all with the same ℓ. So let the support be connected. Its image in Y lies within distance ℓ := Cr(k+1) of a vertex p of the image.

*Prisms.* For each simplex c in the support of z, of any dimension j <= k, we choose a cell structure on c x [0,1] and a map h_c of it to Y such that

1. on c x {0} it is f_c, and on c x {1} it is constant p;
2. on c' x [0,1] it is h_(c'), for every face c' of c;
3. its volume, the number of (j+1)-cells that are not collapsed, and its diameter are at most Q_j(ℓ), where Q_j is a polynomial that depends only on Γ, X, Y and j.

For a vertex c take a shortest path from f_c to p; if they are equal, the path is one collapsed edge. Let j >= 1, and suppose that all prisms over the faces of c are chosen. The bottom f_c, the constant top and the prisms over the j+1 faces of dimension j-1 fit together to a j-sphere, because of 2. All vertices of the top have distance 0 from each other, so it does not matter from which of them we measure. Volume and diameter of the sphere are at most C + (j+1)Q_(j-1)(ℓ). By assumption it has a filling with volume and diameter at most P of these two numbers. This is h_c. (Volume and diameter of the same filling are needed for j < k. For j = k only the volume is used.)

*The end.* Add up the image chains of the prisms over the k-simplices of z, with their coefficients, and call the sum a. The sides cancel, since ∂z = 0 and by 2. The top is constant and gives 0. So, up to sign, ∂a = f(z), and a has at most r Q_k(ℓ) cells, a polynomial in r.

*Back to X.* The cellular chain complexes of X and Y are free over ZΓ, finitely generated up to degree N+1, and exact in the degrees 1 to N. So there are Γ-maps g: C_*(Y) -> C_*(X) and T with ∂T + T∂ = gf - 1 up to degree N, and both enlarge the number of cells by at most a constant factor. Then g(a) - T(z) has boundary z and at most C'(|a| + r) simplices. The bounds for the components add up. ∎

The corollary is proved on the page of the statement.
