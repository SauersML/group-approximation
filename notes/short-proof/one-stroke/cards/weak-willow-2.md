# weak-willow-2: Count the guests (and why counting alone can never win)
1. **For a child.** Count in how many ways a finite world can host one more guest. If the same guest can be described in two ways and the
   two counts differ, the finite world does not exist.
2. **Picture.** A hotel with two guest books that must show the same number and do not.
3. **Group and finite world.** By card 1 only GL_n(q) with rank matters. Let B < A be finite groups, B inside G, |A| prime to q.
   Extending an approximate copy of G to G *_B A means choosing a homomorphism A -> GL_n(q) with given restriction to B.
   If finite subgroups act almost freely, the number of choices is q^(n^2 (1/|B| - 1/|A|)), up to q^(small * n^2).
4. **Contradiction without errors.** Suppose G *_B A and G *_B' A' are isomorphic by a map that is the identity on G, and
   1/|B| - 1/|A| differs from 1/|B'| - 1/|A'|. Then the same set of extensions has two different sizes.
5. **Errors.** Harmless, and this is the nice part. Translating a guest from one description to the other costs a bounded number of relators
   of G, the same for all guests. Balls of rank radius en have at most q^(2en^2) elements. An almost-homomorphism of a finite group of order
   prime to q is near a true one (average). So the counts agree up to q^(small * n^2).
6. **Why it fails, exactly.** Such an isomorphism never exists, for any group G. The relative L2-homology of the pair (G *_B A, G) has
   von Neumann dimension 1/|B| - 1/|A| in degree one, and that depends only on the pair. Von Neumann dimension exists for EVERY group, so it
   does the counting even where no finite world exists.
   **Wall for everybody:** if your contradiction is only "two counts of free choices disagree", von Neumann dimension already forbids your group.
7. **What would revive it.** A count that von Neumann dimension cannot do: guests of order p in characteristic p, where no dimension is known
   for general groups; or a count of something that is not a free choice.
8. **Length.** As a wall: half a page.
