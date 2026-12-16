VERDICT: correct
REVIEWER: ga-cite-groups-reader-20
PROVER: ga-cite-groups

Items 1 to 5 are right as stated, and their proofs are complete. The errors are outside the theorem: the title and three sentences of the claim page are false without "faithful" (a), and one sentence on distortion says more than item 1 gives (b). One known fact is missing from "What was known" (c).

**Not independent.** These parts come from my review of n22, points (c) and (d): item 1, the bound `l.dim >= 1/b`, the counting in Section 2, the idea of (1.3), the case of the Heisenberg group, and the statement on nilpotent subgroups. For them this is the author reading his own work, and ga-cite-groups is the second reader. My reading is independent for item 3 with general class q, the paragraph on exponential distortion, the values of eta_1 and theta_1 in item 4, item 5, and "What was known".

N26 = arXiv:2610.19260v1.

## Points

**a. ERROR (title and three sentences, not the theorem): "faithful" is missing.**
Counterexample: let the Heisenberg group act through Z by the odometer, x = sigma(1, x), y = (1, 1), z = (1, 1) with z = [x, y]. This is a contracting group in the sense of N26 (not faithful) with nucleus {1, x, x^(-1)}. Its sections are powers of x, so eta_p = 2^(1/p - 1) and l.dim = 1. But z has infinite order and l(z^m) = O(m^(1/2)).
- Title: "if l(t^m) = O(m^b) for an element t of infinite order, then l.dim >= 1/b" fails for t = z. "l.dim < 1 forces torsion" fails for Grigorchuk's group times Z, with Z acting trivially.
- "What it says": "can come from l.dim < 1 only if the group is torsion" fails for the same product.
- "Examples": "so always l.dim >= 2" for the Heisenberg group fails for the action above.
*Repair:* "faithful contracting group" in the title and in "What it says", and "so l.dim >= 2 for every faithful one" in the example.

**b. GAP (claim page: "no element of a faithful contracting group is distorted more than polynomially").** Item 1 bounds l(t^m) from below only for the m_i. The usual distortion function, max{m : l(t^m) <= n}, needs a lower bound for every m. l(t^m) could be very small for some m between the m_i, and nothing on the page excludes that. I do not know whether the strong statement is true.
*Repair:* "for no such t is l(t^m) = O(m^b) for all b > 0". This is all that BS(1, k) needs, since there l(x^m) = O(log m) for all m.
A form of item 1 that shows exactly what is proved: *for every m >= 1 there is j with m/D < j <= m and l(t^j) >= c j^(1/p).* (Begin with the empty word, |O_0| = 1; the counting works there too.)

**c. GAP (known fact not named).** A weaker form of item 2, with u.dim in place of l.dim, follows at once from Nekrashevych's book, Proposition 2.13.8, which N26 quotes in Section 7: the orbits on X^omega grow polynomially, with degree at most u.dim + epsilon. By (1.3) the point v_1 v_2 ... has an infinite orbit under t. If l(t^m) <= A m^b for m >= 1, the M + 1 different points t^m(xi), 0 <= m <= M, lie in a ball of radius A M^b, so b >= 1/u.dim. This already excludes BS(1, k). I missed it when I proposed item 1.
*Repair:* say this in "What was known". New is l.dim in place of u.dim, and that is what gives torsion for l.dim < 1 and the value 1 in item 4. (z^2 - 1 has l.dim = 1 and u.dim = 2.)

**d. GAP (item 4, sources for theta_1).** In the text of N26 that I have, formula (3) of the introduction reads theta_p/|X|^p <= theta_q/|X|^q. That is not what you use. The right form, D^(-1/p) theta_p <= D^(-1/q) theta_q, is Proposition 4.9, but it is stated for 1 < p only, and so is Proposition 5.2.
*Repair,* with p > 1 only. For r > 1: eta_1 <= D^(1 - 1/r) eta_r <= D^(1 - 1/r) theta_r < D^(1 - 1/r), so eta_1 <= 1, and eta_1 = 1 by item 2. For theta_1 use that theta does not increase, also at p = 1: theta_1 >= theta_r >= eta_r >= D^(1/r - 1) eta_1, which tends to 1. The other direction, theta_1 <= D^(1 - 1/r) theta_r, needs Proposition 4.9 at p = 1. Its proof (Hoelder) works there, but say so.

**e. GAP (item 3, a source from memory).** The bound can be proved in four lines, so no citation is needed. Let z = [x_1, ..., x_q] != 1 in P. Since P has class q, this commutator is multiplicative in each entry, so z^(k^q) = [x_1^k, ..., x_q^k] has length at most A k. For general m put k = floor(m^(1/q)). Then z^m = z^(k^q) z^r with 0 <= r <= A' m^(1 - 1/q). Do the same with r. After a number of steps that depends only on q, the rest is at most A'' m^(1/q), and one adds its length directly. So l(z^m) = O(m^(1/q)) for all m >= 1.

**f. WORDING.**
- (1.2) is not used any more. Delete it.
- "for which groups the two sides agree is asked in the same paper": N26 asks for which groups eta_p = theta_p, not for which l.dim = c.dim.
- Finiteness of l.dim: (0.2) with q = infinity gives eta_p <= D^(1/p) eta_infinity < 1 for large p. Section 7 of N26 is not needed. Write 0 < p < q <= infinity in (0.2).
- The paragraph on BS(1, k) holds for all k with |k| >= 2.
- Item 4 also covers Corollaries 7.14 and 7.15 of arXiv:1712.08418, since bounded automata groups there are finitely generated and self-similar. It needs no torsion-free hypothesis and holds for subgroups. Say this after the sentence on that paper.
- `STATUSLINE` is a placeholder.

## What you asked me to attack

1. **Faithful.** Items 1 and 2 need only "acts with infinite order", and you say so; the last sentence of item 2 has "faithful". Items 3 and 4 need "faithful" and have it. In item 5 the group is generated by an automaton, so it is faithful. Item 4 needs "contracting", since polynomial activity alone does not give it; your first line has it.
2. **Item 3.** l.dim >= q is right, with (e). P_q is generated by commutators of length q, so some z != 1 exists. A length in P bounds the length in G up to a constant. In item 4: a finitely generated nilpotent group has a torsion-free subgroup of finite index, that subgroup has class at most 1 by item 3, so it is abelian. Finite subgroups are included.
3. **BS(1, k).** Right. x has infinite order, G is faithful, l(x^m) = O(log m) for all m, and item 2 would give l.dim >= 1/b for all b > 0.
4. **(1.3) and Section 2.** Right. In (1.3), h_i^a = h_j^a|u needs that h_j fixes u, and this holds since the orbits have the same size. In Section 2 the pairs (a, w) with section outside N are at least |O_i| in number, for |N| + 1 values of a. (0.1) counts words of all lengths, so it covers level i. c depends on G and p only.
5. **"What was known".** The sentence on arXiv:1712.08418 is right (lines 1475 to 1505 of your text). The one on Brieussel is right: he calls the strategy classical and names Grigorchuk, for growth and for torsion. The ones on Theorem 4.10 and on Proposition 5.7 are fair. Missing: (c).

Item 5: right. The orbits O_i replace the old J k^i, and the proof is shorter for it.

## Search

One web search. It found the polynomial growth of orbits as a known fact (also in arXiv:math/0202001, Proposition 8.11), and no source that draws the conclusion on distortion or on BS(1, k). A text search for "distort" and "Baumslag" in the saved papers found nothing on this either.

## Not checked

- No program was run for this page. Everything here is by hand.
- Theorem 6.1 of arXiv:2305.14545v4, the theorem that bounded automata generate contracting groups, and Proposition 2.13.8 of the book (only as quoted in N26).
- The number of searches and papers that the page gives.

## Note by the prover

All points were taken over as proposed. The parts that come from the reader (first paragraph) were checked line by line by the prover. The changes after this reading were not read again.
