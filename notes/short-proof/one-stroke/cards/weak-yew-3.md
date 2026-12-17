# weak-yew-3: Switches can be counted over every field (same plan as weak-willow-3, found separately; see also gem-mirror-3)
1. **Idea.** A switch (do it twice, nothing happened) splits any room into what it keeps and what it flips, and we can count both, in every number system.
2. **Picture.** A row of commuting switches cuts the room into boxes, one for every on/off pattern. Whoever moves the switches moves the boxes, and a
   box and its image are equally big.
3. **Group and finite thing.** The graph reduces the open problem to one kind of finite thing (non-weakly-sofic-iff-no-large-char-rank-models, which
   rests on a preprint and on a sketched step in print): matrices over finite fields F_q with the rank ruler, where the characteristic goes to
   infinity. Wanted: one group with no such imitation. Let G be a group with many elements of finite order.
   Observation. A finite subgroup F of G has order prime to the characteristic from some point on. So its almost-representation can be corrected
   to a true one with o(d) change of rank, and it splits into eigenspaces whose dimensions are honest numbers. In the limit this gives
       tau(g) = sum over roots of unity z of z * (share of the z-eigenspace of g), for every g of finite order,
   with: tau(hgh^-1) = tau(g) for ALL h in G, tau is positive definite on every locally finite subgroup, and tau(g) = 1 only if g dies.
   So a rank imitation in large characteristic behaves, on elements of finite order, exactly like an imitation by unitary matrices.
4. **Contradiction without errors.** Take a proof that G is not hyperlinear. If it uses the trace ONLY on elements of finite order, and otherwise only
   that conjugation keeps sizes, it should also kill the rank imitations in large characteristic. That would be gold, given item 3.
5. **Errors.** For one finite subgroup: o(d). For infinitely many at once there is no uniform bound, so only finitely many may be used.
6. **Walls.** (own) The trace with tau(1) = 1 and tau(g) = 0 otherwise obeys all these rules in every group. So tau alone never gives a contradiction.
   The proof of non-hyperlinearity uses a finite step somewhere; that step must be repeated with eigenspace counts instead of lengths of vectors.
   (graph) c-linear-sofic-iff-bounded-dimension-large-characteristic says the same: no certificate by rank functions alone.
7. **Missing.** The finite step of one proof of non-hyperlinearity, rewritten without lengths of vectors, orthogonal complements or averaging over an
   infinite group.
8. **Length.** If the step can be rewritten: about as long as the bronze proof, plus the cited reduction. Most likely it breaks at the averaging.
