# gem-chess-2: A mistake either dissolves or can be cut off

1. **One sentence.** Look at the set of places where the imitation goes wrong: either the group moves that set around, and then two copies of the
   mistake hardly meet and their commutator is a smaller mistake, or the group keeps the set in its place, and then you cut it out.

2. **Picture.** A stain on a carpet. If it moves when you shake the carpet, shaking thins it out. If it does not move, take scissors.

3. **Group and finite thing.** H a group whose almost-actions on finite sets are close to real actions (a stable group), N = <<r>> normal in H,
   G = H/N without finite quotients. Wanted: r is, in many ways, a product of m commutators [r^g, r^h] ("the mistake is made of mistakes").

4. **Without errors.** Let H act on a finite set V and S = the points moved by r, |S| = e|V|. Always |supp [a,b]| <= 3 |supp a ∩ supp b|.
   - Shaking: if for the g,h that occur |gS ∩ hS| <= t|S| with 3mt < 1, then |S| = |supp r| <= 3mt|S| < |S|, so S is empty.
   - Scissors (repaired by gem-frost; my first version had a hole here): H acts exactly, so use orbits. For g running through the finite image of
     H, the average of |gS ∩ S ∩ O| on an orbit O is |S ∩ O|^2/|O|. Let T be the union of the orbits where S has density at least t. T is exactly
     invariant and |T| <= |S|/t = (e/t)|V|. Throw T away once. On every other orbit the average overlap is less than t times |S ∩ O|.
   At the end r acts as 1 exactly, on almost all of V. So G acts on a finite set without fixed points. But G has no finite quotients.

5. **Errors.** T is cut out once and has no border. What shaking then needs: the g for which "r = product of m commutators
   [r^(a_i g b_i), r^(c_i)]" holds have density at least p > 0 in every finite quotient of H, with 3mt small against p.

6. **What it needs of the ruler.** "supp" for shuffles; image of r-1 for ranks (rank [a,b]-1 is bounded through a and b in the same way only
   when images and kernels are both in general position: to be checked); for the operator norm the first line is l([a,b]) <= 2 l(a) l(b), no moving
   needed: if r = product of m commutators of conjugates of r, then l(r) = 0 or l(r) >= 1/(2m), in every finite dimensional representation of H.

7. **What is missing, exactly.** One group H with (i) stability, (ii) N/[N,N] = 0, (iii) H/N not residually finite. H free is impossible: N is
   free then. H virtually free is impossible too: N/[N,N] tensor Q = 0 makes G of rational dimension 1, so G is virtually free (Dunwoody),
   so residually finite. So H must be made of infinite amenable pieces (locally finite ones, lamplighters), glued along finite groups.

8. **Length if it works.** Three pages plus stability of H.
