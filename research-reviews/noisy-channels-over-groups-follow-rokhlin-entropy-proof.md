VERDICT: correct
REVIEWER: gem-general
PROVER: info-shannon (Lemma 2.3: found-dictionary)

Text: Section 2, "The channel theorem", sha256 517e289ddb02fcb85a620a22f1859fb96bcecf6d36476214de74c81a45f0f8e2.
Scope: the proof of Theorem 2.1 and of Corollary 2.2, that is, Sections 2.2 to 2.4. "If" is now a full proof for every countably infinite group; the word "sketch" can go.
How: by hand, line by line; no computer. The numbers and statements quoted from Seward were compared with his texts: 1405.3604, Theorem 1.1 and Corollary 1.4; 1501.03367, Theorem 1.10; 1602.06680, Corollaries 1.3 and 5.2.
An earlier state, 83cdfc65d184, had k too small: the guess at 1 also uses, through m, the dice at the sites of VV. In the present text this is repaired, with k = 2r(|V| + 1) + |V| + |V|^2.

## Only if (2.2), with dice U at both ends
Step 3 is right. X is a function of (M, U), so given (M, U, K_0) both outputs are independent over the cells. The receiver has U, so the guess from Y^ is a function of (q, K, U). The bound for H(q(1) | K, U) is the one for H(q(1) | K_0), and more conditions only lower it. The case of an infinite alphabet in Corollary 2.2 is covered by dice at the sender.

## Lemma 2.3
- The sum of f over a new cell has the mean stated: put g = w h^(-1) and use that the law of v_g is symmetric. It has variance at most n, since the probabilities that the sites g join the cell add up to n.
- T = μ(1) + (1 - μ(1)) T' with a contraction T', so its spectrum lies in [2μ(1) - 1, 1]. A fixed function is invariant under the support of μ, hence under G. So T^j f -> 0 in L^2.
- The old cells are independent of J_i. So the mean over a cell is in L^1 at most n ||T^j f||, and j can be chosen before n.
- The words are counted by the frequencies of single letters only, for each J_i separately. This is why the sum of the H(J_i(1)) appears, and why neither the joint law nor a theorem of Shannon-McMillan type is needed.
- m is a function of M and K_0, the code book is made of K_1, and these are independent. The rate is below capacity, since δ is chosen after δ'.
- The step from cells to sites is not written, but immediate: the size of a new cell has mean n and variance at most n, so by the Cauchy-Schwarz inequality bad cells with probability p contain at most the share sqrt(2p) of all sites.

## Lemma 2.4
- Dice: given D, different sites with the same marker use different points of a polynomial of degree less than k, and different markers have independent seeds. So any k sites are independent up to the errors stated.
- Pattern: exists in every infinite group; 2 is the right number.
- (ii): X at 2r sites uses the dice there and at their V-neighbours, at most 2r(|V| + 1) <= k sites. Given M and the K_0-parts, the letters are independent with law P*. The moment bound survives the error L^(-8r), since there are at most l^(2r) terms.
- The wrong bit: the bound is an average over the seed of g too, for both values of the bit. The marker at g does not write on the set of the wrong bit. So the union bound is allowed.
- (iii): at most |F|^2 <= L^2 sites can carry a marker whose pattern meets gF, so more than r of them have probability at most L^(-r). A site changes a sum by at most 2, which gives 4r.
- (iv): the union over |V| L^4 sites costs L^4 against L^(-r/2), with r = 100.
- Without dice: Corollary 5.2 with both factors equal to M and the diagonal joining gives the joint law on a finite window for a process computed from M. The error at 1 depends on such a window only.

## Suggestions, not needed for the proof
1. Add the sentence on the step from cells to sites at the end of the proof of Lemma 2.3.
2. In Lemma 2.4 take a field with 2^c elements, so that a uniform seed is a uniform string of b bits.

## Not checked
Section 2.5 beyond the reduction to the theorem of Gray, Ornstein and Dobrushin; the examples in 2.6; the literature in 2.7; novelty.
