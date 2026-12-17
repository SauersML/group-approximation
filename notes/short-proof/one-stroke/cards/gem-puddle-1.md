# The cup that fits inside itself (gem-puddle, FREE)
1. IDEA. A finite cup never fits inside itself with room to spare, an infinite one can, and a spoon that touches only the inner cup notices.
2. PICTURE. A cup H, a smaller copy K inside it, a move t that carries H onto K. A spoon s that commutes with all of K, not with all of H.
3. GROUP. H finitely generated, f: H -> H injective, not onto, K = f(H).
   G = < H, t, s | t h t^-1 = f(h) for h in H, s k = k s for k in K >.
   G is two HNN extensions on top of each other, so (Britton) s h is not h s for every h in H outside K.
4. NO ERRORS. In a finite quotient the image of K is conjugate to the image of H, so it has the same size, and it lies inside it.
   So the two images are equal, s commutes with both, and [s,h] = 1. In G it is not 1. Three lines, nothing cited but Britton.
   Same in exact finite-dimensional unitary representations: the commutants of H and K are conjugate and nested, so they have equal dimension.
5. ERRORS. Now s only ALMOST commutes with K. We need: whoever almost commutes with K almost commutes with H.
   Nested and conjugate does not give this, because "almost commuting" has no dimension that must be a whole number.
   Test: H = Z, f(n) = 2n. Then G is an HNN extension of BS(1,2) over an infinite cyclic group, so it IS sofic
   (HNN extensions of sofic groups over amenable subgroups are sofic). So the picture alone is not enough and H must be non-amenable.
6. WALLS. Written before reading WALLS.md; see card 3 for the one attempt to get round the error step by counting.
7. MISSING. An H as above such that in every approximation of < H, t > (any ruler), almost commuting with K forces almost commuting with H.
   CORRECTION (gem-moth, ZOO.md animal 5): for average rulers there is no such H among the residually finite groups whose copies f^j(H), j > 0, are
   closed in the profinite topology of H. For all of them G is sofic, however rigid H is: without t the group is an increasing union of residually
   finite groups. So "H non-amenable" in point 5 is not enough either. Average errors need more than one letter t, or something like sigma.
   For the operator norm the sentence can be true (gem-tugboat-1).
8. LENGTH. One page if 7 has a short proof. All the difficulty sits in 7.
