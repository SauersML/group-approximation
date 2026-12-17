# gem-coral-3: Ask the coordinates in random order (a "spectral measure" over any field, aimed at gold)
STATUS: the lemma in item 4 is a sketch, checked by nobody. The pair version (item 7) is missing, and without it there is no rank gap. The reduction in item 3 is already on main (family B in gem-frost-2).

1. IDEA. Over the real or complex numbers one sees how strongly a subspace mixes two directions by looking at angles. Over a finite field there are
   no angles. Instead: line up the coordinates in random order, twice, and count how often the answer "is this one needed?" changes.

2. PICTURE. People enter a room one by one. Each says something; you keep the person only if it is news. Do it again in another order. If
   the people you keep are the same each time, nobody was repeating anybody. The number of changes measures the mixing.

3. WHY GOLD. A finitely presented group without finite quotients that is weakly sofic has a nontrivial map into an ultraproduct of
   groups PSL_n(q) with the rank distance (Nikolov-Schneider-Thom, from Nikolov-Segal). So for such a group "weakly sofic" is a question about RANK, over
   all finite fields. The rank version of the hotel needs one thing: a subspace W of V + V (the graph of x) that is nearly kept by a few matrices is
   nearly kept by the whole abelian group A they move around ("rank gap").
   Let A be elementary abelian of order prime to p. Then V + V splits into characters of A: coordinates y in Y, each with a point of the dual of A.
   W is kept by A exactly if W is a coordinate subspace. So the question is: how far is W from a coordinate subspace, and at which scale does it mix?

4. LEMMA (I have a proof sketch). W in K^Y. For a random order of Y let B be the greedy basis (y is kept if its coordinate function on W is not a
   combination of earlier ones). p(y) = P(y in B). Then
      m(W) = sum p(y)(1-p(y)) = half the expected change of B between two independent orders,
      (distance in dimension from W to the nearest coordinate subspace) <= C m(W),  C a plain number,
      W in W' with codimension 1  =>  B(W) in B(W') and they differ in one point. So everything is Lipschitz for the rank distance.
      B(kW) = k B(W) for every permutation k of Y.
   Sketch of the middle line: G = {p >= 1/2}, S = the rest. G is independent up to 2m. Most of S lies in the span of the first half of G and
   also in the span of the second half, up to O(m) dimensions, and these two spans meet in O(m) dimensions. So W restricted to S has dimension O(m).

5. ERRORS. They are built in: Lipschitz.

6. WALLS. Not looked at yet.

7. MISSING. The pair version: a measure q(y,y') >= 0 on pairs, total mass between m(W)/C and C dim W, that is Lipschitz in W and moves along with k. Over C
   it is q(y,y') = |P_W(y,y')|^2. With it the rank gap follows as usual: push q to the difference y - y' and compare the degrees of its two
   coordinates. Codes whose small sub-tuples are all independent show that q cannot be read off from pairs of coordinates alone.

8. LENGTH. Lemma: half a page. Rank gap with q: one more. Gold paper with Nikolov-Segal cited: perhaps 5.
