# gem-kite-3: The Escher staircase
In a finite house you cannot always walk upstairs: if a shuffle t moves people between floors, the total height does not change.

1. IDEA. Give every point x of the finite model a height f(x). For ANY shuffle t the sum of f(tx) - f(x) is 0. Build a group in which one
   element t must go up almost everywhere and can never come down far.
2. PICTURE. Escher's staircase: every step goes up, and yet you are back where you started.
3. GROUP. H, an element t with t H t^-1 = K inside H, and c that commutes with K but not with H. Height f(x) = log of the number of ways
   to move x without H noticing (the multiplicity of H at x). Finite thing: a finite set, or C^d.
4. WITHOUT ERRORS. Whatever commutes with H commutes with K, so K has at least as much freedom as H, and c gives strictly more. But K is
   H moved by t, so the total freedom is the same. Contradiction.
5. ERRORS, and here is the hole. A share e of bad points may fall down a very long way, and then the sum is 0 after all. This happens:
   TOWER. Let D_1, D_2, ... be finite H-sets such that D_(i+1), seen by K, is two copies of (D_i seen by H, moved by t). Take 2^(n-i)
   copies of D_i for i = 1..n. Then t goes from floor i to floor i+1, c swaps the two halves, and only the share 1/n on the last floor is
   bad for t, and the share 1/n on the first floor for c. So all relations of (H, t, c) hold up to 2/n. That is all the tower gives by itself.
   To be an imitation it also needs (weak-bamboo, ANSWER-gem-kite-3.md):
   (a) some h in H with chv not hcv on a fixed share of each floor, so that [c,h] stays away from 1;
   (b) every other element that is not 1 moves a fixed share.
   Example with (a): H = Z acts on Z/2^i by +1, K = <+2>, c swaps 2j and 2j+1. For residually finite H see animal 5 in ZOO.md.
6. WALLS. Not read yet when this was written.
   - More generally the height gives a homomorphism g -> average of f(gx) - f(x) from G to the real numbers, whenever these differences
     are bounded on generators. So one wants G without homomorphisms to R. But that argument works in every algebra with a trace, so by
     itself it can never separate finite from infinite. Finiteness enters only if f is finite, or if its jumps are bounded at BAD points.
   - Added later (gem-moss, page `gem-bounded-climb-averages-to-zero`): if t is a product of commutators, far falls at bad points do no harm.
     Cut every step off at a constant; the clipped climb still averages to exactly 0. So point 5 is no longer the hole in that case. In the
     tower itself t cannot be such a product, as long as the generators change the floor by a bounded amount at most points.
7. MISSING (corrected). A group in which t is a product of commutators and every finite model is FORCED to carry a height that the generators
   change by a bounded amount at most points, while t raises it. The reason must use that the model is finite. I know no such group.
   If t is not a product of commutators, one needs instead a height that t lowers by at most a constant B at the bad points (weak-bamboo).
   Both must fail for H = Z, K = 2Z, because that group has the tower.
8. LENGTH. Two pages if such a reason exists.
