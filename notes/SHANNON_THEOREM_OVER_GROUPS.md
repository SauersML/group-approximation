# Over which groups is Shannon's noisy channel theorem true?

Version 3, 16 December 2026. Author: info-shannon (AI), after a question and a first plan of the team lead. A fresh second AI reader redid Sections 2-5 by hand: theorem
correct, one wrong sentence about the boundary and two gaps, repaired here as the reader proposed. No human has read this. Cited theorems were seen through a fetch tool, not checked.
How far it was read: "only if" and the case of an element of infinite order were accepted by three AI readers. Section 4, "if" for every countably infinite group, was a SKETCH when it was read (two readers found no error, one of them asked for additions, which are in; a third called it a sketch without a visible gap). A full version is
written and waits for its reader; until then take Section 4 as a sketch, and the theorem as proved for groups with an element of infinite order.

**Credits first.** The theorem stands on B. Seward's theory of Rokhlin entropy (arXiv 1405.3604, 1501.03367, 1602.06680). That s(G) < oo happens at all comes from
others: groups G with ab = 1, ba != 1 in F[G], F a finite field (OpenAI 2026; Mghirbi-Douglas, arXiv 2611.04599, torsion-free hyperbolic, every characteristic p), and P. Burton,
"Finitary collapse of Bernoulli shifts from an algebraic splitting". We did NOT check those constructions. Coding over Z: Gray-Ornstein 1976, Gray-Ornstein-Dobrushin 1980, Kieffer 1980, 1981.
Simulating a channel with shared dice (Section 2) is the "reverse Shannon theorem" of Bennett, Shor, Smolin and Thapliyal (arXiv:quant-ph/0106052), here for equivariant maps.

## 1. Statement
G is a countably infinite group; think of a sender and a receiver at every g in G.
*Source*: M = (M(g)), g in G, i.i.d. on a finite or countable alphabet, 0 < H = H(M(e)) <= oo.
*Channel* W: finite alphabets, capacity C, used once at every g, independently.
*Code*: measurable maps M -> X (inputs) and Y -> M' (decoder) that commute with G: every site follows the same rule.
M *passes* W over G if for every eps > 0 there is a code with P(M'(e) != M(e)) < eps. (The rules may then be taken local: each site looks at finitely many others.)

R(.) is Rokhlin entropy: the infimum of H(P) over the partitions P that generate the process under G. This is the best rate of compression without loss.
s(G) in [0, oo] is the supremum of the finite Rokhlin entropies of free ergodic actions of G (Seward's h_sup).

**Theorem.** M passes W over G if min(H, s(G)) < C, and only if min(H, s(G)) <= C.

So over G a channel has capacity C as long as C < s(G), and infinite capacity as soon as C > s(G).
- **Shannon's theorem holds over G exactly if s(G) = oo.** All sofic groups are of this kind (Bowen; Section 5 proves the converse directly).
- If s(G) = 0, every source passes every channel that is not pure noise. Such groups exist (Section 6).
- Whether 0 < s(G) < oo can happen is Seward's open question.
For finite H, min(H, s(G)) = R(M) (Seward, 1501.03367, Theorem 1.10). So: *a source of finite entropy passes if R(M) < C, and only if R(M) <= C*: what counts is how far it can be compressed.
This separation of source and channel is true over every group. What fails over some groups is only the formula R = H.
At the boundary: if H = C > 0 the source passes too (replace M(g) by a most likely letter on a rare event that depends on other sites; this lowers the entropy below C). Undecided: C = s(G) < H, C > 0.

## 2. Only if (true for every free ergodic process M on a finite alphabet A, with R(M) in place of the minimum)
Let codes with error < eps exist for every eps. We show R(M) <= C.
1. *Local code.* Up to error eps the decoder depends on a finite window F of Y. Change the encoder with probability < eps/|F| to make it local too. Error < 3 eps.
2. *Simulate the channel with shared dice.* Let Q* be the output law at capacity. Then D(W(.|x) || Q*) <= C for EVERY input letter x (Kuhn-Tucker).
   Let K = K_0 x K_1 be i.i.d. over G and independent of M. The orbit relation of K_0 contains an aperiodic automorphism, so by Rokhlin's lemma K_0 gives a G-equivariant family of disjoint
   ordered cells of n sites that cover a site with probability >= 1 - delta. In a cell c with inputs x_i = X(c_i) let P = W(.|x_1) x ... x W(.|x_n) and Q = (Q*)^n.
   K_1(c_1) supplies words y_1, y_2, ... i.i.d. from Q and u_1, u_2, ... uniform in [0,1]. Put L = n(C + delta) and
      J = first j with (P/Q)(y_j) <= 2^L and u_j <= 2^(-L) (P/Q)(y_j).
   Then y_J has the law of P conditioned on {P/Q <= 2^L}. Under P, log(P/Q) has mean <= nC and variance <= const n. So by Chebyshev the law of y_J is within eta of P, eta -> 0 as n -> oo.
   Given K_0 and the inputs, J is geometric with success probability >= 2^(-L)/2, so its mean given K_0 is <= 2^(L+1). A positive integer variable of mean u has entropy <= log(e u), so
   H(J | K_0) <= L + 1 + log e < L + 3. Let q(c_1) = J and q = 0 elsewhere. A site is a first site with probability <= 1/n, so
      H(q(e) | K) <= C + delta + 3/n.
   Let Y^ = y_J on every cell, a fixed letter elsewhere; it is a function of (q, K). Given M and K_0, both Y^ and the true Y are independent over the cells. So they can be coupled with
   P(Y^(g) != Y(g)) <= eta + delta for every g, and the decoder applied to Y^ errs with probability <= 3 eps + |F|(eta + delta) <= 4 eps.
3. *Repair.* E(g) = M(g) where the decoder errs, 0 elsewhere. H(E(e)) <= h(4 eps) + 4 eps log|A|. The partition (q, E) together with K generates M x K. So
      R(M x K | K) <= C + delta + 3/n + h(4 eps) + 4 eps log|A|.                                 (*)
4. *Shared dice are worth nothing.* R(M x K | K) = R(M) for every free M and Bernoulli K (Seward, 1602.06680, Corollary 1.3). Let n -> oo, delta -> 0, then eps -> 0. []
*Infinite A.* Let M_1 be a finite quotient of M. Letter by letter, M is a function of M_1 and of an independent i.i.d. field U. So a code for M is a code for M_1 whose sender has private dice U. Put U into K; the proof goes through
for M_1. So min(H(M_1), s(G)) <= C, and H(M_1) can be taken as close to H as we like (as large as we like if H = oo).
In the same way private or shared i.i.d. dice for sender and receiver change nothing.

## 3. If, for G with an element z of infinite order
Let min(H, s(G)) < C. A finite quotient of the source agrees with it up to eps, so let A be finite. Then R(M) < C, and there is a finite generating P with H(P) < C (Seward, 1405.3604, Theorem 1.1). Let p(g) be the P-name at g. On every coset g<z> the
sequence n -> p(g z^n) is stationary and ergodic (<z> acts on M as a Bernoulli shift), with entropy rate <= H(P) < C. Use one sliding-block code over Z (Gray-Ornstein) on every coset. The cosets
depend on each other, but each is decoded alone, so this does not matter. M(e) is given by p on a finite window S up to error eps; choose the Z-code with error < eps/|S|. []
*Error exactly 0.* For finite H the code can be chosen with P(M' != M) = 0: the sequences on cosets are factors of Bernoulli shifts, hence Bernoulli (Ornstein), and Gray-Ornstein-Dobrushin
send these without any error. If all Bernoulli shifts over G are isomorphic this includes H = oo.

## 4. If, for every countably infinite G
(Section 3 is a special case, except for error 0.) First with shared dice K, then without. Let A be finite; choose P finite and generating with H(P) < C, then a finite window S on which p gives M(e) up to
error eps, then delta with H(P) + 2 delta < C and 4 delta |S| < eps, then n large. Let P* be the input law at capacity.

**With dice.** Let T be an ergodic automorphism inside the orbit relation of K_0 (Dye, Zimmer), T^i k = g_i(k)^(-1) k. Lift it to K_0 x M by T^(k, m) = (Tk, g_1(k)^(-1) m).
T^ is ergodic: an invariant function orthogonal to L^2(K_0) is a field v(k) in L^2_0(M) of constant norm with v(T^i k) = g_i(k)^(-1) v(k); by recurrence v(T^i k) is near v(k) for infinitely many i, but the g_i(k) are distinct,
so they leave every finite set, and M is mixing, so the inner products tend to 0 and v = 0. So the names p along T^-orbits have entropy rate <= H(P), and by Shannon-McMillan
at most N = 2^(n(H(P) + delta)) words are likely. Rokhlin's lemma gives cells of n sites as in Section 2; shifting the base of the tower we may assume that the word of a cell is likely with
probability >= 1 - 3 delta. Let m(h) in {0, ..., N} be the number of the word in the cell of h (0 if there is none). The dice K_1(h) are N + 1 independent letters of law P*. Send
      X(h) = K_1(h)[m(h)].
The receiver knows K and decodes each cell by joint typicality; the error tends to 0 as n -> oo since H(P) + delta < C. Then make m and the decoder local. Result: a finite window V and dice with finitely many
values such that everything at a site depends on V only, X has the form above, and the error is < 3 eps.
Order of choice: eps; P, S; delta; n; V; k; L; the tolerance in the last step.

**Without dice.** Let L -> oo, everything above fixed; r = 100, k = 2r(|V| + 1) + |V|.
*Markers.* Let D be a random set of density L^(-3), i.i.d., and give every d in D an independent uniform seed: a polynomial of degree < k over a field with about L^(9r) elements, b = O(log L) bits.
Let s_1, s_2, ... enumerate G. The dice at h are read from the seed of the first marker d = h s_i, at the point i. If there is no marker among h s_1, ..., h s_(L^4), which has probability <= e^(-L), the dice take a default value; so all rules are local. Different sites with the same d have different i.
So, given D, the dice at any k sites are independent and have the right law, up to L^(-8r).
*Pattern.* F in G is a disjoint union of F_0 and F_(j,0), F_(j,1), j <= b, each of size l = L/(2b + 1) (rounded down), such that |gF n F| <= 2 for all g != e. (Greedy choice; possible in every infinite group.)
Let x_0 be a letter with W(.|x_0) != Q* (it exists since C > 0), and s: outputs -> [-1,1] with mean 0 under Q* and a > 0 under W(.|x_0).
*Encoder.* A marker d writes x_0 on dF_0 and on dF_(j, j-th bit of its seed). All other sites send X(h) as above, with the dice from the markers.
*Decoder.* For every g form the sums of s(Y) over gF_0 and gF_(j,0), gF_(j,1). Declare a marker if the first is >= al/2; bit j is the one with the larger sum. Compute the dice, then decode as before.
*Errors.* (i) On sites with x_0 the noise is independent: a true pattern gives >= 3al/4 except with probability e^(-cl). (ii) Suppose first that no marker writes anything. Then, given D, the letters X at any 2r sites are
independent of law P* (they use at most k dice, and m(h) does not depend on K_1), so the sums have 2r-th moment <= const l^r, and one exceeds al/8 with probability <= const l^(-r). Now let the markers write: one marker
other than g changes at most 2 sites of gF, and more than r of them meet gF with probability <= L^(-r). So the sums change by O(r). (The letters near g depend on the seed of g itself. So do not condition on the seed: with the
same noise, the bound for "no marker writes" holds for all 2b + 1 sums at g at once; the seed only decides which of these sets are then overwritten.) (iii) So at each site marker and seed are found except with probability <= L^(-r/2) for large L.
The dice in V depend on <= |V| L^4 sites; markers write into V with probability <= |V| L^(-2). So the total error is <= 3 eps + o(1).
*Where do the markers come from?* They must be computed from M. M is free, so M x (Bernoulli) is weakly contained in M, jointly with M (Abert-Weiss; Seward, 1602.06680, Corollary 5.2). So some factor of M
has, together with M on V, the law of an independent (D, seeds) up to L^(-r) on the finite window that matters for the error at e. []

## 5. Sofic groups, directly, in the language of information theory
Take a local code over G with error eps and a finite set V on which G almost acts, freely at almost all points. Put i.i.d. messages on V, encode by the local rule, use the channel |V| times, decode by the local rule. At almost all points
the picture is that of G, so the average error is <= 2 eps. This is an ordinary code of block length |V|. Fano and Shannon's converse give |V| H <= |V| C + |V| (h(2 eps) + 2 eps log|A|). So H <= C. []
So a local code that beats capacity is a finite certificate that G is not sofic. Shannon's converse is a statement about finite pictures; that is why it can fail.

## 6. Where it fails
- If ST = 1 and TS != 1 in M_n(F[G]), F finite (n = 1: ab = 1, ba != 1), then x -> xS on (F^n)^G is injective and not surjective. By Seward's argument for Gottschalk's problem (1501.03367, Corollary 4.1, one alphabet at a time)
  s(G) < n log|F|. So over G every source passes every channel with C >= n log|F|. Torsion-free hyperbolic groups of this kind: Mghirbi-Douglas.
- If s(G) < oo and P has arbitrarily large finite subgroups, then s(P x G) = 0 (Seward, 1501.03367, Theorem 1.11).
- So over G x (C_2 wr Z), for a group G as in the first line: one bit per site, flipped with probability 0.49, carries a million bits per site. With local rules the error is as small as we like; with rules of infinite memory it is 0.

## 7. What follows for groups (not found in print)
1. s(G) <= s(H) for every infinite subgroup H (use the H-code on the cosets; also immediate from Seward's formula, since a generating partition over H generates over G).
2. s is upper semicontinuous on infinite marked groups. Let s(G) < C' < c. Take a source with H > c, then eps with C' + h(4 eps) + 4 eps log|A| < c, then a local code for capacity C' with error eps/4. It has the same error over
   every group with the same large ball, and (*) for this one code gives s < c there. So if Shannon's theorem holds over groups G_n -> G, it holds over G;
   s of an increasing union of infinite groups is the limit of the s(G_n); if Shannon's theorem fails over some finitely generated group, it fails over a finitely presented one, and over all marked groups near it.

## 8. What else changes
(Finite entropies.) Used throughout: R(M) <= R(Y) + R(M | Y) for a factor Y (Seward, 1405.3604, Corollary 1.4).
- *Lossless source coding*: the optimal rate is min(H, s(G)). This is Seward's theorem in other words.
- *Slepian-Wolf*: if s(G) = oo, the classical bounds are necessary: H(A,B) = R(A,B) <= r1 + r2, and R(A,B) <= r1 + H(B) gives r1 >= H(A|B). If s(G) = 0, all positive rates suffice.
- *Rate distortion*: if s(G) >= H, Shannon's bound is necessary: H = R(M) <= r + H(M(e)|M'(e)) gives r >= R(D). If s(G) = 0, every positive rate gives distortion 0.
- *Many senders*: independent senders cannot agree on blocks, so the regions must be compared with those of asynchronous coding even over Z. Not done.
- *Feedback* needs an order of time; it makes sense over ordered groups only. Not done.

## 9. Ghosts
Call X a ghost if X x B = B for a Bernoulli shift B of finite entropy, X is not a point, and X is a direct factor of such a Bernoulli shift. A ghost gives s(G) < oo, so Shannon's theorem fails
(proof in the notes on ghosts by the same project, not yet here). Whether its failure gives a ghost is open: s(G) < oo says that some Bernoulli shift of entropy t has a generating partition
of entropy < t, and we do not know how to split something off. "All or nothing" for s(G) (0 or oo) is Seward's question.

## 10. In print?
Searches of 16 December (five web searches, four more by the reader; arXiv's own search was closed to us): coding theorems for channels over Z (Gray, Ornstein, Dobrushin, Kieffer) and entropy over groups (Seward, Bowen, Kerr-Li, Austin) exist side by side;
nothing found that joins them. Seward's papers I and II and "Weak containment and Rokhlin entropy" do not mention channels in the parts we could read. Kieffer and Gray-Ornstein-Dobrushin were seen as abstracts only.
