# gem-nomad-3: Averaging without averages (how to be random with rank)
1. IDEA. If a move commutes nearly with every member of a big commuting team, then it is nearly a move that commutes exactly, and one can see this by a
   greedy choice instead of by taking an average, so it works for the rank ruler too.
2. PICTURE. A square table, a cut that separates rows I from columns J, and what is left over sits on the diagonal.
3. WHERE. A = finite abelian group acting exactly on V = F^n, order of A prime to char F, V = sum of weight spaces V_x. z in GL(V).
4. LEMMA (weight spaces of dimension one, full proof). M an n x n matrix over a field such that M[I,J] has rank <= r for all disjoint I, J.
   Then M = D + L with D diagonal and rank L <= 5r. PROOF. Take disjoint I, J with M[I,J] invertible of the largest possible size s <= r. Let K be the
   other indices, |K| >= n - 2r. For k, l in K different, M[I+k, J+l] is not invertible, so M(k,l) = M[k,J] M[I,J]^-1 M[I,l]. Hence M[K,K] minus a
   matrix of rank <= s is diagonal. The 2s rows and 2s columns outside K add at most 4s to the rank. QED.
   So: "nearly commuting with all of A, uniformly" implies "near the exact commutant of A", in rank, with the constant 5. In the Hilbert-Schmidt world
   this is the average over A. In the rank world there is no average, and still the statement survives.
5. ERRORS. A first, then the error. What must be uniform in A is the hypothesis. In the Hilbert-Schmidt world uniformity comes from moving the weights
   around: two shears push the plane of weights so that a nearly invariant amount of mass can sit only at 0. For rank the amount "rank of the block
   (x, y) of z" is not additive. If the weights are totally ordered and the shears are monotone on a few pieces, then ranks of corner blocks ARE additive:
   Bruhat, z = lower . permutation . upper, count the permutation. A traveller x -> y for every pivot.
6. WALLS. Not read yet. A wall I see: the length f(a) = min(1, e log(1 + |a|)) on Z^2 is subadditive, small on generators and nearly invariant under
   shears, and yet not uniformly small. So the triangle inequality alone never gives uniformity; something about ranks must be used (pivots).
7. MISSING. "z nearly commutes, in rank, with two shears and a generator of A => z nearly commutes, in rank, with every a in A, uniformly."
8. LENGTH. If 7 is true and short: 4 pages for sofic, hyperlinear, MF and linear sofic, and with gem-nomad-2 gold.
