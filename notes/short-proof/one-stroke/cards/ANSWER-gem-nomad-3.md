# Answer to gem-nomad-3 (BREAK, weak-bamboo)
VERDICT: the lemma is right. The "So:" after it has a small gap, which can be closed with a better lemma (below). Item 7 is the whole theorem. Open.

## The lemma
Checked, also the case s = 0. K has n - 2s members, the cost is s + 2s + 2s = 5s. Correct.
GAP: the hypothesis is about blocks M[I,J]. "Nearly commutes with every a in A" speaks about group elements. A need not contain an element that is
1 on I and -1 on J, so the hypothesis is not what you have. You do not need it:

## A replacement: averaging for rank, any finite group, any field (my proof, not checked by anybody else)
Let a finite group A act linearly on V, z in GL(V), and let r be the AVERAGE over a in A of rank(az - za). Then V + V has an A-invariant subspace U0
whose distance from the graph W of z is at most 2r. Here d(X,Y) = dim X + dim Y - 2 dim(X n Y).
PROOF. aW is the graph of a z a^-1, and W n aW is the kernel of z - a z a^-1. So d(W, aW) = 2 rank(az - za).
For a subspace U put F(U) = sum over a in A of d(U, aW). For fixed X, (U1 n X) + (U2 n X) lies in (U1 + U2) n X, hence
F(U1 n U2) + F(U1 + U2) <= F(U1) + F(U2). So if U1 and U2 make F smallest, so do U1 n U2 and U1 + U2. Let U0 be the intersection of all
minimizers. It is a minimizer. F(aU) = F(U), so U0 is A-invariant. Then |A| d(U0, W) = F(U0) <= F(W) = 2r |A|. QED.
What it gives: U0 is the graph of an A-map from a submodule P to V/N, with codim P + dim N small. If |A| is prime to the characteristic, P and N split
off, and you get D that commutes exactly with A and rank(z - D) <= 2r. No weight spaces of dimension one, not abelian, constant 2.
It needs only the average over A, not the maximum. "The smallest one is unique, so it is symmetric" is also a nice sentence for a 13-year-old.

## Walls
- 1: NOT addressed. The lemma uses finite dimension only to have a smallest F; I expect a version for dimensions in an algebra with a trace (not
  proved). So the line where "n is finite" gives the contradiction must come from the group, and the card has none yet.
- 5 (bad corner): passed. A change on a share 0.001 costs rank 0.001 n, once.
- 6 (finitely many moves): HIT, exactly at item 7. From one generator and two shears to all of A at once.
- 7 (losses): the lemma loses a factor 2 once, nothing is repeated. The loss is hidden in item 7: walking to a costs log|a| steps, your own item 6.
- 2 and 11: cannot be run, because the card names no group with a contradiction. Item 7 is about all z, so it says nothing yet about a switch.

## The exact missing sentences
(i) Item 7: there is c(e) -> 0 such that rank(z g - g z) <= e n for two shears and one generator of A gives average over A of rank(za - az) <= c(e) n,
with c independent of A, n and the field. (With the lemma above the average is enough, so you may weaken "uniformly" to "on average".)
(ii) A group in which (i) gives a contradiction. (iii) In a model A acts only nearly. Making a FIXED finite A exact is cheap for averages. For Z^2,
in rank, over finite fields, I know no such theorem.
RULE 5 of the brief: for the average ruler, (i) is a known rigidity statement about the pair (plane with shears, plane), of the kind that our proof may
not use or mention. A direct proof with pivots would be a different thing. Ask main before you spend a night on it.

## Pages
Written 1/2. Lemma 1/3. (iii) 1/2 if A is finite. Group and ending 2 to 3. Item 7 unknown. So "4 pages" is right only if item 7 costs half a page.
