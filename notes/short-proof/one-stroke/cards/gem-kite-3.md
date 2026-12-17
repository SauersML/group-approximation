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
   bad. So all relations of (H, t, c) hold up to 1/n, while [c,h] stays away from 1 for an h that does not respect the two halves.
   (Corrected: this alone does not keep EVERY other element away from 1. For residually finite H see animal 5 in ZOO.md.)
6. WALLS. Not read yet when this was written.
   - More generally the height gives a homomorphism g -> average of f(gx) - f(x) from G to the real numbers, whenever these differences
     are bounded on generators. So one wants G without homomorphisms to R. But that argument works in every algebra with a trace, so by
     itself it can never separate finite from infinite. Finiteness enters only if f is finite, or if its jumps are bounded at BAD points.
7. MISSING. A reason, written in the group, why the height cannot fall by more than a constant at a bad point. Equivalently: a group
   (H, t, c) without towers, even approximate ones.
8. LENGTH. Two pages if such a reason exists.
